// One native call can execute exact preparation and the full arithmetic kernel.
// JSON transport and all native allocations remain inside the measured query.
#include "factoring_geometry.hpp"
#include "factoring_kernel.hpp"
#include <cstdlib>
#include <cstring>
#include <sstream>
#include <functional>
#include <climits>

namespace {
using namespace zf;
std::string quote(const std::string& s) {
    std::string out="\"";
    for(unsigned char c:s) {
        if(c=='"'||c=='\\') { out+='\\'; out+=static_cast<char>(c); }
        else if(c<32) { const char* hex="0123456789abcdef"; out+="\\u00"; out+=hex[c>>4]; out+=hex[c&15]; }
        else out+=static_cast<char>(c);
    }
    return out+'"';
}
Z decimal(const char* s) {
    if(!s || !*s) throw std::invalid_argument("missing integer");
    const char* p=s; if(*p=='-') ++p;
    if(!*p) throw std::invalid_argument("invalid integer");
    for(;*p;++p) if(*p<'0'||*p>'9') throw std::invalid_argument("invalid decimal integer");
    Z value; if(value.set_str(s,10)) throw std::invalid_argument("invalid integer"); return value;
}
void input_n(const Z& n) {
    if(n<2 || bit_length(n)>64) throw std::invalid_argument("N must be in [2,2^64)");
}
std::string work_json(const Work& w) {
    std::ostringstream out; out<<'{'; bool first=true;
    for(const auto& item:w) { if(!first) out<<','; first=false; out<<quote(item.first)<<':'<<item.second; }
    out<<'}'; return out.str();
}
std::string opt_z(const std::optional<Z>& x) { return x?x->get_str():"null"; }
std::string opt_s(const std::optional<std::string>& x) { return x?quote(*x):"null"; }
std::string rows_json(const std::vector<Row>& rows) {
    std::ostringstream out; out<<'['; bool first=true;
    for(const auto& r:rows) { if(!first) out<<','; first=false; out<<'['<<r[0]<<','<<r[1]<<','<<r[2]<<','<<r[3]<<']'; }
    out<<']'; return out.str();
}
std::string panels_json(const Preparation& prep) {
    std::ostringstream out; out<<'['; bool first=true;
    for(const auto& p:prep.panels) {
        if(!first) out<<','; first=false;
        out<<"{\"left\":"<<p.left<<",\"right\":"<<p.right<<",\"kind\":";
        if(p.singleton) out<<"\"singleton\"}";
        else out<<"\"prime_exclusion\",\"normal\":["<<p.a<<','<<p.b<<"],\"lower\":"<<p.lower<<",\"upper\":"<<p.upper<<'}';
    }
    out<<']'; return out.str();
}
struct Prepared {
    Preparation geometry;
    bool terminal=false;
    std::optional<Z> factor;
    std::optional<std::string> reason;
    std::uint64_t small_checks=0,singletons=0;
    Z total=0,retained=0,baby=0,giants=0;
};
Prepared prepare_all(const Z& n,bool screen) {
    input_n(n); Prepared p;
    auto terminal=[&](std::optional<Z> factor,const std::string& reason) { p.terminal=true;p.factor=factor;p.reason=reason; };
    if(mod(n,2)==0) terminal(n>2?std::optional<Z>(Z(2)):std::nullopt,"even");
    else {
        for(unsigned long prime:{3UL,5UL}) {
            ++p.small_checks; Z d=gcdz(n,Z(prime));
            if(d>1) { terminal(d==n?std::nullopt:std::optional<Z>(d),"small_prime");break; }
        }
        if(!p.terminal) { Z root=isqrtz(n); if(root*root==n) terminal(root,"square"); }
    }
    if(!p.terminal) {
        p.geometry=zf::prepare(n,screen);
        for(const auto& panel:p.geometry.panels) if(panel.singleton) ++p.singletons;
        if(p.geometry.singleton_factor) terminal(p.geometry.singleton_factor,"singleton");
        else {
            for(const auto& row:p.geometry.layers) p.total+=row[3];
            for(const auto& row:p.geometry.selected) p.retained+=row[3];
            if(p.retained>0) {
                p.baby=isqrtz(Z(p.retained-1))+1;
                for(const auto& row:p.geometry.selected) p.giants+=floor_div(Z(row[3]+p.baby-1),p.baby);
            }
        }
    }
    for(const char* key:{"width_gauss_steps","width_direction_tests","screen_tests","screen_passes"})
        p.geometry.geometry[key]+=0;
    return p;
}
std::string prepared_json(const Prepared& p) {
    std::ostringstream out;
    out<<"{\"terminal\":"<<(p.terminal?"true":"false")<<",\"factor\":"<<opt_z(p.factor)
       <<",\"reason\":"<<opt_s(p.reason)<<",\"panels\":"<<panels_json(p.geometry)
       <<",\"layers\":"<<rows_json(p.geometry.layers)<<",\"selected\":"<<rows_json(p.geometry.selected)
       <<",\"layout\":"<<(p.terminal?"null":"{\"kind\":\"split\",\"block\":null,\"thresholds\":null}")
       <<",\"work\":{\"small_prime_checks\":"<<p.small_checks<<",\"singleton_checks\":"<<p.singletons
       <<",\"prepared_panels\":"<<p.geometry.layers.size()<<",\"layer_total\":"<<p.total
       <<",\"baby_length\":"<<p.baby<<",\"giant_bound\":"<<p.giants<<",\"list_size\":"<<p.baby+p.giants
       <<",\"used_width_fallback\":false,\"geometry\":"<<work_json(p.geometry.geometry)
       <<",\"layout\":"<<work_json(p.geometry.layout)<<",\"kernel\":{},\"fallback\":{}";
    if(!p.terminal) out<<",\"retained_layer_total\":"<<p.retained;
    out<<"}}"; return out.str();
}
std::string kernel_json(const KernelResult& k) {
    return "{\"status\":"+quote(k.status)+",\"factor\":"+opt_z(k.factor)+",\"reason\":"+opt_s(k.reason)+",\"work\":"+work_json(k.work)+"}";
}
char* invoke(const std::function<std::string()>& f) noexcept {
    std::string out;
    try { out=f(); }
    catch(const std::exception& e) { out="{\"error\":"+quote(e.what())+"}"; }
    catch(...) { out="{\"error\":\"unknown native exception\"}"; }
    auto* buffer=static_cast<char*>(std::malloc(out.size()+1));
    if(buffer) std::memcpy(buffer,out.c_str(),out.size()+1);
    return buffer;
}
}
extern "C" {
void zf_free(void* buffer) { std::free(buffer); }
char* zf_info() {
    return invoke([] { return std::string("{\"abi_version\":1,\"gmp\":")+quote(gmp_version)+",\"compiler\":"+quote(__VERSION__)+",\"ulong_bits\":"+std::to_string(sizeof(unsigned long)*CHAR_BIT)+"}"; });
}
char* zf_prepare(const char* n,int screen) {
    return invoke([&] { if(screen!=0&&screen!=1) throw std::invalid_argument("invalid screen flag"); return prepared_json(prepare_all(decimal(n),screen)); });
}
char* zf_batch(const char* n,const char* encoded,std::uint64_t step,const char* alpha) {
    return invoke([&] {
        Z value=decimal(n); input_n(value);
        if(!encoded) throw std::invalid_argument("missing rows");
        std::istringstream in(encoded); std::string token;
        if(!(in>>token)) throw std::invalid_argument("missing row count");
        std::size_t count=checked_size(decimal(token.c_str()));
        if(count>1000000) throw std::invalid_argument("too many explicit rows");
        std::vector<Row> rows; rows.reserve(count);
        for(std::size_t i=0;i<count;++i) { Row r; for(auto& x:r) { if(!(in>>token)) throw std::invalid_argument("truncated row"); x=decimal(token.c_str()); } rows.push_back(std::move(r)); }
        if(in>>token) throw std::invalid_argument("trailing row data");
        return kernel_json(zf::batch(value,rows,step,decimal(alpha)));
    });
}
char* zf_search(const char* n,int screen) {
    return invoke([&] {
        if(screen!=0&&screen!=1) throw std::invalid_argument("invalid screen flag");
        Z value=decimal(n); auto p=prepare_all(value,screen);
        std::optional<KernelResult> k;
        if(!p.terminal) k=zf::batch(value,p.geometry.selected,12,Z(2));
        return "{\"prepared\":"+prepared_json(p)+",\"outcome\":"+(k?kernel_json(*k):"null")+"}";
    });
}
}

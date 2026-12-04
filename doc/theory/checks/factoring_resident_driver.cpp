// Saved-row diagnostic only. The included arithmetic kernel is unchanged.
#include "native/factoring_kernel.hpp"
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <sstream>
#include <ctime>
#include <climits>
#include <memory>
using namespace zf;
static_assert(sizeof(unsigned long)==8 && sizeof(void*)==8,"64-bit Unix ABI required");
namespace fr {
inline std::uint64_t wall() { return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
inline std::uint64_t cpu() { timespec t{}; if(clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t)) throw std::runtime_error("CPU clock failed"); return std::uint64_t(t.tv_sec)*1000000000+t.tv_nsec; }
struct Profile { bool enabled=false; std::uint64_t times[6]{}; unsigned phase=0; std::uint64_t last=0; };
thread_local Profile* profile=nullptr;
inline void mark(unsigned next) { if(!profile->enabled)return; auto now=wall(); profile->times[profile->phase]+=now-profile->last; profile->phase=next;profile->last=now; }
struct Guard { Guard() { profile->phase=0;if(profile->enabled)profile->last=wall(); } ~Guard() { mark(profile->phase); } };
}
// Generated solely by inserting phase boundaries into the frozen batch body.
#include "factoring_resident_profile.hpp"
namespace {
struct Handle { Z n; std::vector<Row> rows; };
thread_local std::string last_error;
Z decimal(const std::string& s) { if(s.empty() || s=="-") throw std::invalid_argument("empty decimal"); for(std::size_t i=(s[0]=='-');i<s.size();++i) if(s[i]<'0'||s[i]>'9') throw std::invalid_argument("invalid decimal"); Z z;if(z.set_str(s,10))throw std::invalid_argument("bad integer");return z; }
std::string quote(const std::string& s) { std::string o="\"";for(char c:s){if(c=='"'||c=='\\')o+='\\';if(static_cast<unsigned char>(c)<32)throw std::runtime_error("control in diagnostic string");o+=c;}return o+'"'; }
struct Counter { char key[80]{};std::uint64_t value=0; };
struct Snapshot { char status[40]{},reason[80]{};bool reason_present=false,has_factor=false;unsigned long factor=0;Counter work[128]{};std::size_t count=0; };
void copy_string(char* dst,std::size_t cap,const std::string& src){if(src.size()>=cap)throw std::runtime_error("diagnostic string too long");std::memcpy(dst,src.c_str(),src.size()+1);}
void capture(Snapshot& s,const KernelResult& k,const Z& n){
    copy_string(s.status,sizeof s.status,k.status);
    if(k.reason){s.reason_present=true;copy_string(s.reason,sizeof s.reason,*k.reason);}
    if(k.factor){if(k.status!="factor" || *k.factor<=1 || *k.factor>=n || n%*k.factor!=0)throw std::runtime_error("invalid proper factor");s.has_factor=true;s.factor=k.factor->get_ui();}
    else if(k.status=="factor")throw std::runtime_error("missing factor");
    if(k.status!="factor" && k.status!="unresolved" && k.status!="no_prime_factor")throw std::runtime_error("bad status");
    if(k.work.size()>128)throw std::runtime_error("too many counters");
    for(const auto& v:k.work){copy_string(s.work[s.count].key,sizeof s.work[s.count].key,v.first);s.work[s.count].value=v.second;++s.count;}
}
std::string outcome(const Snapshot& s){std::ostringstream o;o<<"{\"status\":"<<quote(s.status)<<",\"factor\":";if(s.has_factor)o<<s.factor;else o<<"null";o<<",\"reason\":"<<(s.reason_present?quote(s.reason):"null")<<",\"work\":{";for(std::size_t i=0;i<s.count;++i){if(i)o<<',';o<<quote(s.work[i].key)<<':'<<s.work[i].value;}o<<"}}";return o.str();}
char* allocated(const std::string& s){char* p=static_cast<char*>(std::malloc(s.size()+1));if(!p)throw std::bad_alloc();std::memcpy(p,s.c_str(),s.size()+1);return p;}
}
extern "C" {
const char* fr_error(){return last_error.c_str();}
void fr_free(void* p){std::free(p);}
void fr_destroy(void* p){delete static_cast<Handle*>(p);}
void* fr_create(const char* n,const char* encoded){
    try { if(!n||!encoded)throw std::invalid_argument("missing input");auto p=std::make_unique<Handle>();p->n=decimal(n);if(p->n<3 || bit_length(p->n)>64)throw std::invalid_argument("N outside kernel range");
        std::istringstream in(encoded);std::string token;if(!(in>>token))throw std::invalid_argument("missing row count");auto count=checked_size(decimal(token));if(count>1000000)throw std::invalid_argument("too many rows");p->rows.reserve(count);
        for(std::size_t i=0;i<count;++i){Row row;for(auto& v:row){if(!(in>>token))throw std::invalid_argument("truncated rows");v=decimal(token);}if((row[0]==0&&row[1]==0)||row[3]<0)throw std::invalid_argument("invalid row");p->rows.push_back(std::move(row));}if(in>>token)throw std::invalid_argument("trailing input");return p.release();
    } catch(const std::exception& e){last_error=e.what();return nullptr;}
}
char* fr_run(void* pointer,int mode){
    try {if(!pointer || mode<0 || mode>3)throw std::invalid_argument("invalid run");auto& h=*static_cast<Handle*>(pointer);Snapshot s;fr::Profile phases;std::uint64_t start=0,cstart=0,elapsed=0,celapsed=0;
        if(mode==1 || mode==2){start=fr::wall();cstart=fr::cpu();}
        { KernelResult k;
          if(mode==2 || mode==3){phases.enabled=mode==2;fr::profile=&phases;k=fr_profile::batch(h.n,h.rows,12,Z(2));fr::profile=nullptr;}
          else k=zf::batch(h.n,h.rows,12,Z(2));
          capture(s,k,h.n);
        } // Includes destruction of returned factor, strings, and Work map.
        if(mode==1 || mode==2){celapsed=fr::cpu()-cstart;elapsed=fr::wall()-start;}
        std::ostringstream o;o<<"{\"kernel\":"<<outcome(s)<<",\"wall_ns\":";if(mode==1 || mode==2)o<<elapsed;else o<<"null";o<<",\"cpu_ns\":";if(mode==1 || mode==2)o<<celapsed;else o<<"null";
        o<<",\"phases_ns\":";if(mode!=2)o<<"null";else{const char* names[]={"precheck","order_table","lookup_prepare","giant_traversal","polynomial","gcd_recovery"};std::uint64_t sum=0;o<<'{';for(unsigned i=0;i<6;++i){if(i)o<<',';o<<quote(names[i])<<':'<<phases.times[i];sum+=phases.times[i];}if(sum>elapsed)throw std::runtime_error("phase sum exceeds total");o<<",\"receipt_check_cleanup\":"<<elapsed-sum<<'}';}o<<'}';return allocated(o.str());
    }catch(const std::exception& e){fr::profile=nullptr;try{return allocated("{\"error\":"+quote(e.what())+"}");}catch(...){return nullptr;}}
}
}

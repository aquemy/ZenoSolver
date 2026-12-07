#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
extern "C" {
void zf_free(void*);
char* zf_info();
char* zf_prepare(const char*,int);
char* zf_batch(const char*,const char*,std::uint64_t,const char*);
char* zf_search(const char*,int);
}
int main() {
    unsigned count=0;
    auto check=[&](char* result,bool error) {
        if(!result) throw std::runtime_error("allocation returned null");
        std::string value(result);
        zf_free(result);
        if((value.find("\"error\"")!=std::string::npos)!=error)
            throw std::runtime_error("unexpected native response: "+value);
        ++count;
    };
    check(zf_info(),false);
    for(const char* n:{"2","3","5","7","17","77","1001","65537","1022117","2147483647"})
        for(int screen:{0,1}) {
            check(zf_prepare(n,screen),false);
            check(zf_search(n,screen),false);
        }
    for(const char* n:{"","x","-1","18446744073709551616"}) {
        check(zf_prepare(n,1),true);
        check(zf_search(n,1),true);
    }
    check(zf_prepare(nullptr,1),true);
    check(zf_search("17",2),true);
    check(zf_batch("77","1\n1 1 18 1",12,"2"),false);
    check(zf_batch("17","1\n1 1 0 9",4,"2"),false);
    check(zf_batch("35","1\n1 1 0 1099511627776",UINT64_MAX,"0"),false);
    check(zf_batch("97","0",12,"2"),false);
    for(const char* rows:{"","-1","1\n1 0 2","1\n0 0 0 1","0\nextra","1000001"})
        check(zf_batch("101",rows,12,"2"),true);
    check(zf_batch("101",nullptr,12,"2"),true);
    check(zf_batch("101","0",0,"2"),true);
    std::cout<<"{\"status\":\"pass\",\"bridge_calls\":"<<count<<"}\n";
}

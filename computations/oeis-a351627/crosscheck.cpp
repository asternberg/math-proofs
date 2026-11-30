#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
using Columns = std::array<int,128>;
int parse_number(const char*& p, const char* end) {
    int n=0;
    auto r=std::from_chars(p,end,n);
    if(r.ec!=std::errc{} || n<=0) throw std::runtime_error("invalid exponent or count");
    p=r.ptr; return n;
}
int main() {
    char line[1024];
    Columns last{};
    std::string lastLine;
    long long index=0, chain=0, lastIndex=0;
    while(std::fgets(line,sizeof(line),stdin)) {
        ++index;
        const char* p=line;
        const char* end=line+std::strlen(line);
        if(p<end && *p=='s') ++p;
        Columns col{}; int lastExponent=0;
        while(p<end) {
            if(*p==' ' || *p=='\t' || *p=='\r' || *p=='\n'){++p;continue;}
            int e;
            if(*p=='^') { e=lastExponent-1; }
            else { e=parse_number(p,end); }
            if(e<=0 || e>=static_cast<int>(col.size())) throw std::runtime_error("invalid exponent");
            int mult=1;
            if(p<end && *p=='^'){++p;mult=parse_number(p,end);}
            for(int j=1;j<=e;++j) col[j]+=mult;
            lastExponent=e;
        }
        if(index==1) { if(col[1]!=0) throw std::runtime_error("bad first record"); }
        if(col[1]<last[1]) continue;
        int increase=0;bool multiple=true;
        for(unsigned i=1;i<col.size() && (col[i]||last[i]);++i) {
            if(col[i]<last[i]) {multiple=false;break;}
            increase+=col[i]-last[i];
        }
        if(!multiple)continue;
        ++chain;
        if(index>1 && increase!=1) {
            std::printf("witness at chain term %lld, HCN %lld -> %lld, Omega ratio %d\n%s%s",chain-1,lastIndex,index,increase,lastLine.c_str(),line);
            return 0;
        }
        last=col;lastLine=line;lastIndex=index;
    }
    std::printf("No witness among %lld HCN records and %lld successive divisibility-chain terms.\n",index,chain);
}

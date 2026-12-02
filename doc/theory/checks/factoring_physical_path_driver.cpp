#include <zeno/plan.hpp>
#include <zeno/reduce.hpp>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

// Witness-only: never constructs a one-plane table or runs a solver DP.
// Input: p t n expectedCost expectedMakespan, n durations, n costs,
// then per plane: parent parentOriginalCity fillerCount fillerOriginalCities...
int main() {
  int p,t,n;
  zeno::Cost expectedCost;
  zeno::Time expectedMakespan;
  while (std::cin >> p >> t >> n >> expectedCost >> expectedMakespan) {
    try {
      if(p<1 || p>1000 || t<p || t>1000000 || n<1 || n>10000)
        throw std::invalid_argument("unsafe dimensions");
      zeno::Instance ins; ins.p=p; ins.t=t;
      ins.d.resize(n); ins.c.resize(n);
      for(auto& d:ins.d) if(!(std::cin>>d)) return 2;
      for(auto& c:ins.c) if(!(std::cin>>c)) return 2;
      ins.dbar=ins.d; ins.validate();
      const auto max=std::numeric_limits<std::int64_t>::max();
      for(auto d:ins.d) if(d>(max-100)/2) throw std::invalid_argument("central-flight overflow risk");
      if(expectedMakespan<0 || expectedMakespan>max/2 || expectedCost<0)
        throw std::invalid_argument("unsafe witness bound");
      // Match the theorem's central table exactly, rather than the library's
      // default sum-plus-100 table. The guards above make these sums safe.
      ins.central=std::vector<std::vector<zeno::Time>>(n,std::vector<zeno::Time>(n,0));
      for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        if(i!=j) (*ins.central)[i][j]=ins.d[i]+ins.d[j];
      const auto reduced=zeno::reduce(ins);
      std::vector<int> rev(n,-1);
      for(int j=0;j<reduced.n();++j) rev.at(reduced.original.at(j))=j;
      zeno::LinkForest forest; forest.planes.resize(p);
      __int128 totalCost=0;
      std::vector<__int128> loads(p,0);
      int totalLandings=0;
      for(int k=0;k<p;++k) {
        int parent,city,count; if(!(std::cin>>parent>>city>>count)) return 2;
        if(parent>=k || parent < -1 || count<1 || count>2*t-p || count%2==0)
          throw std::invalid_argument("invalid forest row");
        auto& node=forest.planes[k];node.parent=parent;
        const auto add=[&](int orig,int plane) {
          if(orig<0 || orig>=n || rev.at(orig)<0) throw std::invalid_argument("missing reduced city");
          loads.at(plane)+=ins.d.at(orig); totalCost+=ins.c.at(orig); ++totalLandings;
          return rev.at(orig);
        };
        if(parent>=0) {
          node.parentCity=add(city,k);
          add(city,parent);
        }
        for(int j=0;j<count;++j) {int orig;if(!(std::cin>>orig))return 2;node.filler.push_back(add(orig,k));}
      }
      if(totalLandings!=2*t-p || totalCost!=expectedCost || totalCost>max)
        throw std::invalid_argument("unsafe or inconsistent total cost/count");
      for(auto load:loads)
        if(2*load!=expectedMakespan || 3*load>max)
          throw std::invalid_argument("unsafe or inconsistent per-plane load");
      const auto plan=zeno::buildPlan(ins,reduced,forest);
      const auto check=zeno::checkPlan(ins,plan);
      if(!check.ok || check.cost!=expectedCost || check.makespan!=expectedMakespan)
        throw std::runtime_error("physical witness failed: "+check.error);
      auto corrupt=plan;corrupt.planes.at(0).at(0).arrive+=1;
      const bool durationRejected=!zeno::checkPlan(ins,corrupt).ok;
      corrupt=plan;
      bool changed=false;
      for(auto& route:corrupt.planes) for(auto& leg:route)
        if(!changed && leg.passenger>=0){leg.passenger=t;changed=true;}
      const bool passengerRejected=changed && !zeno::checkPlan(ins,corrupt).ok;
      if(!durationRejected || !passengerRejected) throw std::runtime_error("negative check failed");
      std::size_t legs=0;for(const auto& route:plan.planes)legs+=route.size();
      std::cout << "{\"ok\":true,\"cost\":" << check.cost
                << ",\"makespan\":" << check.makespan << ",\"legs\":" << legs
                << ",\"duration_mutation_rejected\":true,\"passenger_mutation_rejected\":true,\"routes\":[";
      for(std::size_t k=0;k<plan.planes.size();++k){
        if(k)std::cout<<',';std::cout<<'[';
        for(std::size_t j=0;j<plan.planes[k].size();++j){
          if(j)std::cout<<',';const auto& l=plan.planes[k][j];
          std::cout<<'['<<l.from<<','<<l.to<<','<<l.depart<<','<<l.arrive<<','<<l.passenger<<']';
        }
        std::cout<<']';
      }
      std::cout<<"]}\n"<<std::flush;
    }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
  }
}

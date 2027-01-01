// Enumerate all solutions of a CNF with CaDiCaL, projected to variables 1..P.
// Every solution found is blocked by one clause over its true variables <= P.
// This counts solutions exactly if no projected solution's true set contains
// another's; here each solution has the same number of true x variables.
// usage: allsat in.cnf P solutions.txt blocked.cnf
#include "cadical.hpp"
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <iostream>
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    int P = atoi(argv[2]), nv = 0, nc = 0;
    std::ifstream in(argv[1]);
    std::string line, body; std::getline(in, line);
    if (sscanf(line.c_str(), "p cnf %d %d", &nv, &nc) != 2) return 2;
    CaDiCaL::Solver s;
    s.resize(nv);
    while (std::getline(in, line)) {
        body += line + "\n"; std::istringstream ss(line); int l;
        while (ss >> l) s.add(l);
    }
    std::ofstream sol(argv[3]); std::ostringstream extra; long count = 0;
    int st;
    while ((st = s.solve()) == 10) {
        std::vector<int> tr;
        for (int v = 1; v <= P; v++) if (s.val(v) > 0) tr.push_back(v);
        for (int v : tr) { sol << v << ' '; extra << -v << ' '; }
        sol << "\n"; extra << "0\n";
        for (int v : tr) s.add(-v);
        s.add(0);
        count++;
    }
    std::ofstream out(argv[4]);
    out << "p cnf " << nv << ' ' << nc + count << "\n" << body << extra.str();
    std::cout << "solutions: " << count << ", final status: " << (st == 20 ? "UNSAT (enumeration complete)" : "UNKNOWN") << "\n";
    return st == 20 ? 0 : 1;
}

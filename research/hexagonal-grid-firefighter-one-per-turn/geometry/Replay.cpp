// Replay for the four signed coordinate extents outside an adjacent pair.
// Compile with g++ -std=c++17 -O3 Replay.cpp -o replay
// By default the target is 60. To run a shorter check use -DTARGET=40.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>

#ifndef TARGET
#define TARGET 60
#endif
using Vec = std::array<std::int8_t, 6>;
struct Hash {
    std::size_t operator()(const Vec& h) const {
        std::uint64_t key = 0;
        for (int i : h) key = (key << 7) | i;
        return (key * 11400714819323198485ull) >> 8;
    }
};
using Table = std::unordered_map<Vec, Vec, Hash>;

int main() {
    std::array<int, 64> initial{}, corners{}, population{};
    for (int bits = 0; bits < 64; ++bits) {
        for (int i = 0; i < 6; ++i) {
            int self = 1 << i;
            int next = 1 << ((i + 1) % 6);
            int prev = 1 << ((i + 5) % 6);
            if (i % 2 == 0 && (bits & (self | next | prev))) ++initial[bits];
            if ((bits & self) && (bits & next)) ++corners[bits];
            if (bits & self) ++population[bits];
        }
    }

    Table current;
    current[Vec{}].fill(-3);
    std::uint64_t total = 0;
    for (int t = 1; t <= 122; ++t) {
        int b = t % 2;
        Table after;
        after.reserve(current.size() * 27 / 20 + 100);
        std::uint64_t tried = 0;
        int few = 7, smallW = 999, excess = 999, smallF = 999;
        for (const auto& [old, prior] : current) {
            int eligible = 0;
            Vec m;
            for (int i = 0; i < 6; ++i) {
                m[i] = (old[i] + (i % 2 == 0)) / 2;
                if (old[i] % 2 != b) eligible |= 1 << i;
            }

            // Include the empty mask as well as all nonempty submasks.
            for (int a = eligible; a >= 0; a = a ? (a - 1) & eligible : -1) {
                ++tried;
                Vec g, M, debt;
                for (int i = 0; i < 6; ++i) {
                    g[i] = old[i] + ((a >> i) & 1);
                    int sb = (i % 2 == 0) ? b : -b;
                    M[i] = (2 + g[i] + sb) / 2 - 1;  // floor even at -1/2
                }
                bool possible = true;
                int cost = 0, S = 0, now = 3 + corners[a];
                for (int i = 0; i < 6; ++i) {
                    int n = 0;
                    if ((a >> i) & 1) {
                        int j = (i + 1) % 6, k = (i + 5) % 6;
                        int sum = M[i] - ((i % 2 == 0) ? b : -b);
                        int lo = std::max(-int(M[(j+3)%6]), sum - M[k]);
                        int hi = std::min(int(M[j]), sum + M[(k+3)%6]);
                        n = hi - lo + 1;
                        if (n < 1) { possible = false; break; }
                    }
                    now += m[i] - n;
                    debt[i] = std::max(int(prior[i]), m[i] - n);
                    if (debt[i] >= 0) {
                        cost += debt[i];
                        S |= 1 << i;
                    }
                }
                if (!possible || now > t || cost + initial[S] > t) continue;
                int F = (g[2]+1)/2 + g[3]/2 + (g[4]+1)/2 + g[5]/2;
                smallF = std::min(smallF, F);
                if (F >= TARGET) continue;

                few = std::min(few, population[a]);
                smallW = std::min(smallW, F + (g[0]+1)/2 + g[1]/2);
                int H = g[0]+g[1]+g[2]+g[3]+g[4]+g[5];
                for (int i = 0; i < 3; ++i)
                    excess = std::min(excess, H - g[i] - g[i+3] - 2*t);
                auto [it, fresh] = after.emplace(g, debt);
                if (!fresh) for (int i = 0; i < 6; ++i)
                    it->second[i] = std::min(it->second[i], debt[i]);
            }
        }
        total += tried;
        std::cout << t << ' ' << after.size() << ' ' << tried << ' '
                  << few << ' ' << smallW << ' ' << excess << ' ' << smallF << std::endl;
        if (after.empty()) {
            std::cout << "Certified target " << TARGET << " by turn " << t
                      << " after " << total << " mask checks.\n";
            return 0;
        }
        current.swap(after);
    }
    std::cerr << "Did not empty the state table.\n";
    return 1;
}

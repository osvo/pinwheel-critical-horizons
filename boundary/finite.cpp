// Verify every supplied finite lifetime by exact state recursion.
// C++17. Run in the directory containing data/. See README.md for usage.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Key = std::uint64_t;
using Index = std::uint32_t;
constexpr int limit = 9;
using State = std::array<int, limit>;

void require(bool ok, const std::string &why) {
    if (!ok) throw std::runtime_error(why);
}

// A separate dictionary per prefix size. Hash collisions only affect
// the number of probes. We compare full mixed-radix keys in every lookup.
// Entry numbers are stable when the table grows or the vector reallocates.
class Memo {
    struct Entry { Key key; int value; Index slot; };
    std::vector<Entry> rows{{0, 0, 0}};   // row 0 means empty
    std::vector<Index> slots = std::vector<Index>(4096, 0);

    Index find_slot(Key key) const {
        Key x = (key ^ (key >> 31)) * 0x9e3779b97f4a7c15ULL;
        x ^= x >> 32;
        const auto mask = static_cast<Index>(slots.size() - 1);
        Index i = static_cast<Index>(x) & mask;
        while (slots[i] && rows[slots[i]].key != key)
            i = (i + 1) & mask;
        return i;
    }

public:
    void clear() {
        for (std::size_t i = 1; i < rows.size(); ++i)
            slots[rows[i].slot] = 0;
        rows.resize(1);
    }

    Index locate(Key key) {
        if (3 * rows.size() >= 2 * slots.size()) {
            require(slots.size() < (1u << 29), "dictionary limit");
            slots.assign(2 * slots.size(), 0);
            for (Index j = 1; j < rows.size(); ++j) {
                Index i = find_slot(rows[j].key);
                slots[i] = j;
                rows[j].slot = i;
            }
        }
        Index i = find_slot(key);
        if (!slots[i]) {
            slots[i] = static_cast<Index>(rows.size());
            rows.push_back({key, -1, i});
        }
        return slots[i];
    }

    int &value(Index j) { return rows[j].value; }
    Key size() const { return rows.size() - 1; }
};


// At an unassigned position a directed edge describes a possible distance
// to the next unassigned position, filling every intermediate position
// with a prefix label. Between the same two states only the largest weight
// matters for the suffix. Longer gaps only help minimum spacing constraints.
struct Edge { int distance, target; };
using Row = std::vector<Edge>;
using Graph = std::vector<Row>;

bool longer(Edge a, Edge b) {
    if (a.distance != b.distance) return a.distance > b.distance;
    return a.target < b.target;
}

// Find a simulation preorder. In each row keep its maximal (distance, class)
// pairs, breaking ties by target index. State 0 is all-ready.
Graph simplify(const Graph &graph) {
    int n = int(graph.size());
    std::vector<std::vector<char>> can(n, std::vector<char>(n, 1));
    bool changed;
    do {
        changed = false;
        for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
            if (!can[i][j] || i == j) continue;
            for (auto a : graph[i]) {
                bool matched = false;
                for (auto b : graph[j]) {
                    if (b.distance < a.distance) break;
                    if (can[a.target][b.target]) {
                        matched = true;
                        break;
                    }
                }
                if (!matched) {
                    can[i][j] = 0;
                    changed = true;
                    break;
                }
            }
        }
    } while (changed);

    Graph result(n);
    for (int i = 0; i < n; ++i) {
        for (auto a : graph[i]) {
            bool drop = false;
            for (auto b : graph[i]) {
                if (b.distance < a.distance) break;
                if (!can[a.target][b.target]) continue;
                if (b.distance > a.distance || !can[b.target][a.target] ||
                    b.target < a.target) {
                    drop = true;
                    break;
                }
            }
            if (!drop) result[i].push_back(a);
        }
        require(!result[i].empty(), "empty transition row");
    }
    return result;
}

// Enumerate the prefix directly, by visits. The first recursion builds a
// topological order of states reachable by visits alone. Decrementing
// every clock gives the successor of a hole, which may start a new search.
class Prefix {
    int m, product = 1;
    State p{}, weight{};
    std::vector<std::vector<int>> visits;
    std::vector<int> color, end, order, slots, states;
    void visit(int x) {
        if (color[x] == 2) return;
        require(color[x] == 0, "periodic prefix");
        color[x] = 1;
        int y = x;
        for (int i = 0; i < m; ++i)
            if ((x / weight[i]) % p[i]) y -= weight[i];
        if (slots[y] < 0) {
            slots[y] = int(states.size());
            states.push_back(y);
        }
        end[x] = slots[y];
        for (int i = 0; i < m; ++i) {
            if ((x / weight[i]) % p[i]) continue;
            int z = y + (p[i] - 1) * weight[i];
            visits[x].push_back(z);
            visit(z);
        }
        color[x] = 2;
        order.push_back(x);
    }

public:
    Graph construct(int size, const State &periods) {
        m = size;
        p = periods;
        for (int i = 0; i < m; ++i) {
            weight[i] = product;
            require(p[i] <= 20000 / product, "large prefix");
            product *= p[i];
        }
        visits.resize(product);
        color.assign(product, 0);
        end.assign(product, -1);
        slots.assign(product, -1);
        states.push_back(0);
        slots[0] = 0;
        for (std::size_t i = 0; i < states.size(); ++i) visit(states[i]);

        const int n = int(states.size());
        Graph graph(n);
        std::vector<int> dist(product), row(n);
        for (int i = 0; i < n; ++i) {
            std::fill(dist.begin(), dist.end(), 0);
            std::fill(row.begin(), row.end(), 0);
            dist[states[i]] = 1;
            for (auto it = order.rbegin(); it != order.rend(); ++it) {
                int x = *it;
                if (!dist[x]) continue;
                row[end[x]] = std::max(row[end[x]], dist[x]);
                for (int y : visits[x])
                    dist[y] = std::max(dist[y], dist[x] + 1);
            }
            for (int j = 0; j < n; ++j)
                if (row[j]) graph[i].push_back({row[j], j});
            std::sort(graph[i].begin(), graph[i].end(), longer);
        }
        return simplify(graph);
    }
};

class Solver {
    State p{};
    std::array<Key, limit> weight{};
    std::array<Memo, limit> memo;
    std::map<State, Graph> cache;
    const Graph *graph = nullptr;

    // At a hole, v is a prefix state just after the hole and z records
    // suffix waits measured from this position. Return the greatest possible
    // distance to a final hole, after filling all intermediate positions.
    int remaining(int k, int v, const State &z, Key key, int depth) {
        const auto &row = (*graph)[v];
        if (k == 0) return row.front().distance;
        if (depth >= 48000) throw std::runtime_error("depth limit");
        int j = k - 1;
        if (z[j]) {
            int h = remaining(j, v, z, key - weight[j] * z[j], depth);
            if (h < z[j]) return h;
        }
        Memo &m = memo[j];
        Index id = m.locate(key);
        int known = m.value(id);
        if (known >= 0) return known;
        if (known == -2) throw std::runtime_error("reachable cycle");
        m.value(id) = -2;

        int best = row.front().distance;
        for (auto edge : row) {
            const int w = edge.distance;
            State next{};
            Key code = edge.target;
            for (int i = 0; i < k; ++i) {
                next[i] = std::max(0, z[i] - w);
                code += weight[i] * next[i];
            }
            int previous = 0;
            for (int i = 0; i < k; ++i) {
                // Equal labels that are both available can be exchanged.
                if (next[i] || p[i] == previous) continue;
                previous = p[i];
                next[i] = p[i];
                int r = remaining(k, edge.target, next, code + weight[i] * p[i], depth + 1);
                best = std::max(best, w + r);
                next[i] = 0;
            }
        }
        return m.value(id) = best;
    }

public:
    int first_impossible(int k, const State &periods) {
        require(std::is_sorted(periods.begin(), periods.begin()+k) && periods[0] > 0,
                "malformed period list");
        State prefix{};
        int m = 0, product = 1;
        // Performance choice only. Keep the prefix state space small.
        while (m < k && m < 5 && periods[m] <= (m == 4 ? 3300 : 1300) / product) {
            prefix[m] = periods[m];
            product *= periods[m++];
        }
        auto it = cache.find(prefix);
        if (it == cache.end())
            it = cache.emplace(prefix, Prefix().construct(m, prefix)).first;
        graph = &it->second;
        int suffix = k - m;
        Key radix = graph->size();
        for (int i = 0; i < limit; ++i) {
            memo[i].clear();
            if (i >= suffix) continue;
            p[i] = periods[m+i];
            require(0 < p[i] && p[i] <= 1000000, "bad period");
            weight[i] = radix;
            require(radix <= std::numeric_limits<Key>::max() / (p[i]+1),
                    "mixed-radix overflow");
            radix *= p[i]+1;
        }
        return remaining(suffix, 0, State{}, 0, 0);
    }
    Key states(int k) const {
        Key count = 0;
        for (int i = 0; i < k; ++i) count += memo[i].size();
        return count;
    }
};

int arg(const char *raw) {
    std::string s(raw);
    std::size_t pos = 0;
    int value = std::stoi(s, &pos);
    require(pos == s.size(), "bad numeric argument");
    return value;
}

void run(int k, std::istream &input, const std::string &name, bool evaluate,
         int part, int parts) {
    Solver solver;
    Key total = 0, peak = 0;
    int line = 0, checked = 0, largest = 0;
    std::string text;
    while (std::getline(input, text)) {
        ++line;
        if ((line - 1) % parts != part) continue;
        std::istringstream row(text);
        State p{};
        int expected = 0;
        for (int i = 0; i < k; ++i)
            require(bool(row >> p[i]), "malformed row in " + name);
        if (!evaluate)
            require(bool(row >> expected), "missing lifetime in " + name);
        row >> std::ws;
        require(row.eof(), "extra field in " + name);
        int h = solver.first_impossible(k, p);
        if (evaluate) {
            for (int i = 0; i < k; ++i) std::cout << p[i] << ' ';
            std::cout << h << '\n';
        } else if (h != expected) {
            throw std::runtime_error(name + " line " + std::to_string(line) +
                                     " gives " + std::to_string(h));
        }
        ++checked;
        largest = std::max(largest, h);
        Key count = solver.states(k);
        total += count;
        peak = std::max(peak, count);
        if (checked % 500 == 0) {
            std::cerr << name << " part " << part << " checked " << checked
                      << " max h " << largest << " states " << total
                      << " peak " << peak << std::endl;
            if (evaluate) std::cout.flush();
        }
    }
    require(input.eof() && !input.bad() && line > 0, "empty or unreadable " + name);
    if (evaluate) {
        std::cout.flush();
        require(bool(std::cout), "output error");
    }
    std::cerr << name << " part " << part << '/' << parts
              << " finished " << checked << " of " << line
              << " max h " << largest << " states " << total
              << " peak " << peak << std::endl;
}
}  // namespace

int main(int argc, char **argv) try {
    require(argc == 1 || argc == 3 || argc == 5,
            "usage: finite [FIRST LAST [PART PARTS]] or finite --evaluate K [PART PARTS]");
    bool evaluate = argc > 1 && std::string(argv[1]) == "--evaluate";
    int last = argc > 1 ? arg(argv[2]) : limit;
    int first = evaluate ? last : (argc > 1 ? arg(argv[1]) : 1);
    int part = argc == 5 ? arg(argv[3]) : 0;
    int parts = argc == 5 ? arg(argv[4]) : 1;
    require(1 <= first && first <= last && last <= limit, "bad range");
    require(0 <= part && part < parts, "part must be in [0, parts)");
    if (evaluate) {
        run(last, std::cin, "stdin", true, part, parts);
    } else {
        for (int k = first; k <= last; ++k) {
            for (std::string prefix : {"fail", "next"}) {
                if (prefix == "next" && k < 5) continue;
                std::string name = "data/" + prefix + "-" + std::to_string(k) + ".txt";
                std::ifstream file(name);
                require(bool(file), "cannot open " + name);
                run(k, file, name, false, part, parts);
            }
        }
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << "FAILED: " << e.what() << '\n';
    return 1;
}

// Emits, into lean/ClassicalSchur/TriangleRamseyFour62/:
//   1. OrbitTables.lean: symmetry tables, enumMode1Models and enumMode1Models_eq_shards;
//   2. Models.lean: the shard, chunk and group lists of models (imports only Checker);
//   3. CertN/PartJ.lean: the certificate theorems of consecutive chunks of shard N (imports
//      only Models and Split, so only core Lean);
//   4. Cert0.lean .. Cert5.lean: certsShardN_valid from the chunk theorems of the parts.
// Before emitting, it checks every HTree, and every piece of a split HTree, with a C++ copy of
// the semantics of `checkHTree` (ClassicalSchur.TriangleRamseyFour62.Base) and of `checkHTreeG`
// (ClassicalSchur.TriangleRamseyFour62.Split). The Lean kernel rechecks everything it emits.
//
// Usage: emit_fkr62 <output directory>

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>
#include <vector>

// Size bounds for one `decide +kernel` certificate theorem. One theorem's kernel check needs
// about 5.9 GB plus 115 MB per model plus 20 MB per `HTree` node, and Lake caps a Lean worker
// at 16 GB. A model whose tree has more than NODE_LIMIT nodes is checked in pieces of at most
// NODE_LIMIT nodes each (holes counted as one node).
static constexpr uint64_t NODE_LIMIT = 200;
static constexpr size_t MODEL_LIMIT = 32;
// A chunk of more than GROUP_MODEL_LIMIT models is checked as consecutive groups of at most
// GROUP_MODEL_LIMIT models, one `decide +kernel` theorem each. The peak memory of checking one
// theorem grows with its model count in every kernel: on 2026-12-13, about 0.3 GB per model in
// Lean, 0.29 GB in nanoda and 0.75 GB in con-ron.
static constexpr size_t GROUP_MODEL_LIMIT = 4;
// Consecutive chunks of a shard go into one module CertN/PartJ.lean until its estimated kernel
// time would pass PART_COST_LIMIT_MS, at about 1.1 s per model and 0.05 s per `HTree` node (fitted
// to the 2026-12-13 `leanchecker` times of Cert1 and Cert3). A chunk over the limit is a module
// of its own. This sets only how many modules Lake can build at once, not any theorem's size.
static constexpr uint64_t MODEL_COST_MS = 1100;
static constexpr uint64_t NODE_COST_MS = 50;
static constexpr uint64_t PART_COST_LIMIT_MS = 120000;
// `holeBase` in ClassicalSchur.TriangleRamseyFour62.Split.
static constexpr int HOLE_BASE = 1000;

static constexpr int GG_TABLE[16] = {0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0};
static constexpr uint32_t T16_ROWS[16] = {
    0xaa955000u, 0xa1244690u, 0x28518a44u, 0x48885918u,
    0x12852468u, 0x861211a4u, 0x894a0641u, 0x94a80065u,
    0x25a02911u, 0x6240a185u, 0x5a028419u, 0x14069292u,
    0x50291a06u, 0x406164a2u, 0x015a412au, 0x0514a84au
};

struct Clebsch16 {
    int col[16][16]{};
    uint16_t nbr[3][16]{};
    std::vector<std::array<uint8_t, 16>> aut_fixed;
    std::vector<std::array<uint8_t, 16>> stab0_fixed;
};

static uint64_t pack_perm16(const std::array<uint8_t, 16>& p) {
    uint64_t w = 0;
    for (int i = 0; i < 16; ++i) w |= (uint64_t(p[i] & 0xFu) << (4 * i));
    return w;
}

static Clebsch16 build_tmpl(bool is_u) {
    Clebsch16 g;
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j) {
            if (i == j) g.col[i][j] = -1;
            else {
                int c = is_u ? GG_TABLE[i ^ j] : ((T16_ROWS[i] >> (2 * j)) & 3);
                g.col[i][j] = c;
                g.nbr[c][i] |= (uint16_t)(1u << j);
            }
        }
    std::array<uint8_t, 16> p{};
    uint16_t used = 0;
    auto bt = [&](auto& self, int idx) -> void {
        if (idx == 16) {
            g.aut_fixed.push_back(p);
            if (p[0] == 0) g.stab0_fixed.push_back(p);
            return;
        }
        for (int t = 0; t < 16; ++t) if (!(used & (1 << t))) {
            bool ok = true;
            for (int pr = 0; pr < idx; ++pr) if (g.col[idx][pr] != g.col[t][p[pr]]) { ok = false; break; }
            if (ok) { p[idx] = (uint8_t)t; used |= (1 << t); self(self, idx + 1); used ^= (1 << t); }
        }
    };
    bt(bt, 0);
    return g;
}

struct Oracle {
    Clebsch16 tmpls[2];

    // Same search as `ClassicalSchur.TriangleRamseyFour62.canEmbed16`.
    bool can_embed_ord(int m, const int* ord, const uint8_t sub[16][16]) const {
        if (m > 16) return false;
        if (m <= 1) return true;
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j) if (!sub[ord[i]][ord[j]]) return false;
        if (m == 2) return true;
        for (int ti = 0; ti < 2; ++ti) {
            const auto& T = tmpls[ti];
            auto bt = [&](auto& self, int step, uint16_t used, std::array<uint16_t, 16> cand) -> bool {
                if (step == m) return true;
                int u = ord[step];
                uint16_t cm = cand[step] & ~used;
                while (cm) {
                    int t = __builtin_ctz(cm); cm &= cm - 1;
                    auto nxt = cand; bool wipe = false;
                    for (int s2 = step + 1; s2 < m; ++s2) {
                        int v = ord[s2]; uint8_t al = sub[u][v];
                        if (al == 7) continue;
                        uint16_t mt = ((al&1)?T.nbr[0][t]:0) | ((al&2)?T.nbr[1][t]:0) | ((al&4)?T.nbr[2][t]:0);
                        nxt[s2] &= mt;
                        if (!(nxt[s2] & ~(used | (1 << t)))) { wipe = true; break; }
                    }
                    if (!wipe && self(self, step + 1, used | (1 << t), nxt)) return true;
                }
                return false;
            };
            std::array<uint16_t, 16> ic; ic.fill(0xFFFF); ic[0] = 1;
            if (bt(bt, 0, 0, ic)) return true;
        }
        return false;
    }

    std::vector<uint8_t> shrink_core_verts(const std::vector<int>& verts, const uint8_t sub[16][16]) const {
        int m = (int)verts.size();
        std::vector<int> keep(m);
        for (int i = 0; i < m; ++i) keep[i] = i;
        auto is_unemb = [&](const std::vector<int>& ks) -> bool {
            int mk = (int)ks.size();
            if (mk <= 1) return false;
            uint8_t s2[16][16]{};
            int ord[16], deg[16]{};
            for (int i = 0; i < mk; ++i) {
                ord[i] = i;
                for (int j = 0; j < mk; ++j) if (i != j) {
                    s2[i][j] = sub[ks[i]][ks[j]];
                    if (!s2[i][j]) return true;
                    int p = __builtin_popcount(s2[i][j]);
                    if (p == 1) deg[i] += 4;
                    else if (p == 2) deg[i] += 1;
                }
            }
            std::sort(ord, ord + mk, [&](int a, int b) { return deg[a] > deg[b]; });
            return !can_embed_ord(mk, ord, s2);
        };
        assert(is_unemb(keep));
        for (int i = m - 1; i >= 0; --i) {
            auto tr = keep;
            tr.erase(std::find(tr.begin(), tr.end(), i));
            if (is_unemb(tr)) keep = tr;
        }
        int mk = (int)keep.size();
        std::vector<int> p; p.reserve(mk);
        std::vector<bool> picked(mk, false);
        int best0 = 0, best0_sc = -1;
        for (int i = 0; i < mk; ++i) {
            int sc = 0;
            for (int j = 0; j < mk; ++j) if (i != j) {
                uint8_t a = sub[keep[i]][keep[j]];
                if (!a) sc += 64;
                else if (__builtin_popcount(a) == 1) sc += 4;
                else if (__builtin_popcount(a) == 2) sc += 1;
            }
            if (sc > best0_sc) { best0_sc = sc; best0 = i; }
        }
        p.push_back(best0); picked[best0] = true;
        for (int step = 1; step < mk; ++step) {
            int bn = -1, bsc = -1;
            for (int i = 0; i < mk; ++i) if (!picked[i]) {
                int sc = 0;
                for (int prev : p) {
                    uint8_t a = sub[keep[i]][keep[prev]];
                    if (!a) sc += 256;
                    else if (__builtin_popcount(a) == 1) sc += 16;
                    else if (__builtin_popcount(a) == 2) sc += 4;
                }
                for (int j = 0; j < mk; ++j) if (j != i && !picked[j]) {
                    uint8_t a = sub[keep[i]][keep[j]];
                    if (__builtin_popcount(a) == 1) sc += 1;
                }
                if (sc > bsc) { bsc = sc; bn = i; }
            }
            p.push_back(bn); picked[bn] = true;
        }
        std::vector<uint8_t> res(mk);
        for (int i = 0; i < mk; ++i) res[i] = (uint8_t)verts[keep[p[i]]];
        return res;
    }

    bool check_and_pb(int m, const uint8_t sub[16][16], uint8_t out_u[16][16], bool do_pb) const {
        if (m > 16) return false;
        if (m <= 1) { if (do_pb) std::memcpy(out_u, sub, 256); return true; }
        for (int i = 0; i < m; ++i)
            for (int j = i + 1; j < m; ++j) if (!sub[i][j]) return false;
        if (m == 2) { if (do_pb) std::memcpy(out_u, sub, 256); return true; }
        int ord[16], deg[16]{};
        for (int i = 0; i < m; ++i) {
            ord[i] = i;
            for (int j = 0; j < m; ++j) if (i != j && __builtin_popcount(sub[i][j]) == 1) ++deg[i];
        }
        std::sort(ord, ord + m, [&](int a, int b) { return deg[a] > deg[b]; });
        if (!do_pb) return can_embed_ord(m, ord, sub);
        std::memset(out_u, 0, 256);
        bool any = false;
        for (int ti = 0; ti < 2; ++ti) {
            const auto& T = tmpls[ti];
            int phi[16]{};
            auto bt = [&](auto& self, int step, uint16_t used, std::array<uint16_t, 16> cand) -> bool {
                if (step == m) {
                    any = true;
                    for (int i = 0; i < m; ++i)
                        for (int j = i + 1; j < m; ++j) {
                            uint8_t bit = (uint8_t)(1 << T.col[phi[i]][phi[j]]);
                            out_u[i][j] |= bit; out_u[j][i] |= bit;
                        }
                    for (int i = 0; i < m; ++i)
                        for (int j = i + 1; j < m; ++j) if ((out_u[i][j] & sub[i][j]) != sub[i][j]) return false;
                    return true;
                }
                int u = ord[step]; uint16_t cm = cand[step] & ~used;
                while (cm) {
                    int t = __builtin_ctz(cm); cm &= cm - 1; phi[u] = t;
                    auto nxt = cand; bool wipe = false;
                    for (int s2 = step + 1; s2 < m; ++s2) {
                        int v = ord[s2]; uint8_t al = sub[u][v];
                        if (al == 7) continue;
                        uint16_t mt = ((al&1)?T.nbr[0][t]:0) | ((al&2)?T.nbr[1][t]:0) | ((al&4)?T.nbr[2][t]:0);
                        nxt[s2] &= mt;
                        if (!(nxt[s2] & ~(used | (1 << t)))) { wipe = true; break; }
                    }
                    if (!wipe && self(self, step + 1, used | (1 << t), nxt)) {
                        bool sat = true;
                        for (int i = 0; i < m && sat; ++i)
                            for (int j = i + 1; j < m; ++j) if ((out_u[i][j] & sub[i][j]) != sub[i][j]) sat = false;
                        if (sat) return true;
                    }
                }
                return false;
            };
            std::array<uint16_t, 16> ic; ic.fill(0xFFFF); ic[0] = 1;
            bt(bt, 0, 0, ic);
        }
        return any;
    }
};

struct Dom4 {
    int V = 0;
    uint32_t allow[4][32]{};
    uint8_t exc[32]{}; // 5 = unknown, 0..3 = unique <=14 colour, 4 = all >=15

    inline uint32_t forced(int c, int x) const {
        uint32_t vmask = (1u << V) - 1u;
        uint32_t others = 0;
        for (int c2 = 0; c2 < 4; ++c2) if (c2 != c) others |= allow[c2][x];
        return vmask & ~(1u << x) & allow[c][x] & ~others;
    }
    inline void clear_edge(int c, int a, int b) {
        if (a == b) return;
        allow[c][a] &= ~(1u << b);
        allow[c][b] &= ~(1u << a);
    }
    inline void clear_row_mask(int c, int x, uint32_t mask) {
        for (int y = 0; y < V; ++y) {
            if (y != x && ((mask >> y) & 1u) && ((allow[c][x] >> y) & 1u)) {
                clear_edge(c, x, y);
            }
        }
    }
    inline void pin_edge(int a, int b, int c) {
        for (int c2 = 0; c2 < 4; ++c2) if (c2 != c) clear_edge(c2, a, b);
    }
    inline uint8_t edge_dom(int a, int b) const {
        uint8_t m = 0;
        for (int c = 0; c < 4; ++c) if ((allow[c][a] >> b) & 1u) m |= (uint8_t)(1u << c);
        return m;
    }
};

enum OpKind : uint8_t {
    OP_SKIP = 0,
    LEAF_DEAD_ROW = 1,
    LEAF_DEG_OVER16 = 2,
    LEAF_EXC_OVER14 = 3,
    LEAF_SUBDEG_OVER5 = 4,
    LEAF_FAILEMB_CONTRA = 5,
    STEP_TRI_STAR = 6,
    STEP_DEG16_CLEAR = 7,
    STEP_EXC14_CLEAR = 8,
    STEP_SUBDEG5_CLEAR = 9,
    STEP_FAILEMB_EXC = 10,
    STEP_ERASE_BIT = 11,
    SPLIT_EDGE = 12,
    SPLIT_EXC = 13
};

struct HStep {
    OpKind kind;
    uint8_t x = 0, q = 0, a = 0, b = 0, c = 0;
    std::vector<uint8_t> core;
};

struct HNode {
    HStep op;
    int ch[5]{-1, -1, -1, -1, -1};
};

// One node of `ClassicalSchur.TriangleRamseyFour62.checkHTree`: returns 1 for an accepted leaf,
// 0 for an accepted step (applied to `d`), and -1 for a rejected node.
static int apply_or_verify_step(Dom4& d, const HStep& st, const Oracle& ora) {
    uint32_t vmask = (1u << d.V) - 1u;
    auto has_deg_ge15_witness = [&](int x, int q) -> bool {
        uint32_t fq = d.forced(q, x);
        uint8_t e = d.exc[x];
        return __builtin_popcount(fq) >= 15 || e == 4 || (e < 4 && e != q);
    };
    switch (st.kind) {
        case LEAF_DEAD_ROW: {
            if (st.x >= d.V) return -1;
            uint32_t u = (d.allow[0][st.x] | d.allow[1][st.x] | d.allow[2][st.x] | d.allow[3][st.x] | (1u << st.x)) & vmask;
            return (u != vmask) ? 1 : -1;
        }
        case LEAF_DEG_OVER16: {
            if (st.x >= d.V || st.c >= 4) return -1;
            return (__builtin_popcount(d.forced(st.c, st.x)) > 16) ? 1 : -1;
        }
        case LEAF_EXC_OVER14: {
            if (st.x >= d.V || d.exc[st.x] >= 4) return -1;
            return (__builtin_popcount(d.forced(d.exc[st.x], st.x)) > 14) ? 1 : -1;
        }
        case LEAF_SUBDEG_OVER5: {
            if (st.x >= d.V || st.q >= 4 || st.a >= d.V || st.c >= 4 || st.c == st.q) return -1;
            uint32_t fq = d.forced(st.q, st.x);
            if (!((fq >> st.a) & 1u)) return -1;
            return (__builtin_popcount(d.forced(st.c, st.a) & fq) > 5) ? 1 : -1;
        }
        case STEP_TRI_STAR: {
            if (st.x >= d.V || st.c >= 4) return -1;
            uint32_t fc = d.forced(st.c, st.x);
            for (int u = 0; u < d.V; ++u) {
                if ((fc >> u) & 1u) d.clear_row_mask(st.c, u, fc);
            }
            return 0;
        }
        case STEP_DEG16_CLEAR: {
            if (st.x >= d.V || st.c >= 4) return -1;
            uint32_t fc = d.forced(st.c, st.x);
            if (__builtin_popcount(fc) != 16) return -1;
            d.clear_row_mask(st.c, st.x, vmask & ~fc & ~(1u << st.x));
            return 0;
        }
        case STEP_EXC14_CLEAR: {
            if (st.x >= d.V || d.exc[st.x] >= 4) return -1;
            int e = d.exc[st.x];
            uint32_t fc = d.forced(e, st.x);
            if (__builtin_popcount(fc) != 14) return -1;
            d.clear_row_mask(e, st.x, vmask & ~fc & ~(1u << st.x));
            return 0;
        }
        case STEP_SUBDEG5_CLEAR: {
            if (st.x >= d.V || st.q >= 4 || st.a >= d.V || st.c >= 4 || st.c == st.q) return -1;
            uint32_t fq = d.forced(st.q, st.x);
            uint32_t fc2 = d.forced(st.c, st.a);
            if (!((fq >> st.a) & 1u)) return -1;
            if (__builtin_popcount(fc2 & fq) != 5) return -1;
            d.clear_row_mask(st.c, st.a, fq & ~fc2 & ~(1u << st.a));
            return 0;
        }
        case LEAF_FAILEMB_CONTRA:
        case STEP_FAILEMB_EXC: {
            if (st.x >= d.V || st.q >= 4) return -1;
            int mk = (int)st.core.size();
            if (mk < 2 || mk > 16) return -1;
            uint32_t fq = d.forced(st.q, st.x);
            uint32_t seen = 0;
            for (uint8_t v : st.core) {
                if (v >= d.V || !((fq >> v) & 1u) || ((seen >> v) & 1u)) return -1;
                seen |= (1u << v);
            }
            int pal[3], pi = 0;
            for (int cc = 0; cc < 4; ++cc) if (cc != st.q) pal[pi++] = cc;
            uint8_t sub[16][16]{};
            int ord[16];
            for (int i = 0; i < mk; ++i) {
                ord[i] = i;
                for (int j = i + 1; j < mk; ++j) {
                    uint8_t gd = d.edge_dom(st.core[i], st.core[j]), loc = 0;
                    for (int lc = 0; lc < 3; ++lc) if (gd & (1 << pal[lc])) loc |= (1 << lc);
                    sub[i][j] = sub[j][i] = loc;
                }
            }
            if (ora.can_embed_ord(mk, ord, sub)) return -1;
            if (st.kind == LEAF_FAILEMB_CONTRA) {
                return has_deg_ge15_witness(st.x, st.q) ? 1 : -1;
            } else {
                uint8_t e = d.exc[st.x];
                if (!(e >= 5 || e == st.q)) return -1;
                d.exc[st.x] = st.q;
                return 0;
            }
        }
        case STEP_ERASE_BIT: {
            if (st.x >= d.V || st.q >= 4 || st.a >= d.V || st.b >= d.V || st.a == st.b || st.c >= 4) return -1;
            if (!has_deg_ge15_witness(st.x, st.q)) return -1;
            uint32_t fq = d.forced(st.q, st.x);
            uint32_t valid_v = fq;
            if (st.a == st.x && st.c == st.q) valid_v = fq | (1u << st.b);
            else if (st.b == st.x && st.c == st.q) valid_v = fq | (1u << st.a);
            int mk = (int)st.core.size();
            if (mk < 2 || mk > 16) return -1;
            uint32_t seen = 0;
            for (uint8_t v : st.core) {
                if (v >= d.V || !((valid_v >> v) & 1u) || ((seen >> v) & 1u)) return -1;
                seen |= (1u << v);
            }
            int pal[3], pi = 0;
            for (int cc = 0; cc < 4; ++cc) if (cc != st.q) pal[pi++] = cc;
            uint8_t sub[16][16]{};
            int ord[16];
            for (int i = 0; i < mk; ++i) {
                ord[i] = i;
                for (int j = i + 1; j < mk; ++j) {
                    int u = st.core[i], v = st.core[j];
                    uint8_t gd = ((u == st.a && v == st.b) || (u == st.b && v == st.a))
                        ? (uint8_t)(1u << st.c) : d.edge_dom(u, v);
                    uint8_t loc = 0;
                    for (int lc = 0; lc < 3; ++lc) if (gd & (1 << pal[lc])) loc |= (1 << lc);
                    sub[i][j] = sub[j][i] = loc;
                }
            }
            if (ora.can_embed_ord(mk, ord, sub)) return -1;
            d.clear_edge(st.c, st.a, st.b);
            return 0;
        }
        default: return -1;
    }
}

static bool propagate_record(Dom4& d, const Oracle& ora, std::vector<HStep>& trace, HStep& out_leaf) {
    trace.clear();
    uint32_t vmask = (1u << d.V) - 1u;
    auto check_contradiction = [&](HStep& lf) -> bool {
        for (int x = 0; x < d.V; ++x) {
            uint32_t u = (d.allow[0][x] | d.allow[1][x] | d.allow[2][x] | d.allow[3][x] | (1u << x)) & vmask;
            if (u != vmask) { lf = {LEAF_DEAD_ROW, (uint8_t)x}; return true; }
        }
        for (int x = 0; x < d.V; ++x) {
            if (d.exc[x] < 4 && __builtin_popcount(d.forced(d.exc[x], x)) > 14) {
                lf = {LEAF_EXC_OVER14, (uint8_t)x}; return true;
            }
            for (int c = 0; c < 4; ++c) {
                uint32_t fc = d.forced(c, x);
                if (__builtin_popcount(fc) > 16) { lf = {LEAF_DEG_OVER16, (uint8_t)x, 0, 0, 0, (uint8_t)c}; return true; }
                uint32_t it = fc;
                while (it) {
                    int u = __builtin_ctz(it); it &= it - 1;
                    for (int c2 = 0; c2 < 4; ++c2) if (c2 != c) {
                        if (__builtin_popcount(d.forced(c2, u) & fc) > 5) {
                            lf = {LEAF_SUBDEG_OVER5, (uint8_t)x, (uint8_t)c, (uint8_t)u, 0, (uint8_t)c2};
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    };

    while (true) {
        while (true) {
            if (check_contradiction(out_leaf)) return false;
            bool prog = false;
            int bx = -1, bc = -1, best_cl = 0;
            for (int x = 0; x < d.V; ++x)
                for (int c = 0; c < 4; ++c) {
                    uint32_t fc = d.forced(c, x);
                    if (__builtin_popcount(fc) < 2) continue;
                    int cl = 0;
                    uint32_t it = fc;
                    while (it) {
                        int u = __builtin_ctz(it); it &= it - 1;
                        cl += __builtin_popcount(d.allow[c][u] & fc & ~(1u << u));
                    }
                    if (cl > best_cl) { best_cl = cl; bx = x; bc = c; }
                }
            if (best_cl > 0) {
                HStep st{STEP_TRI_STAR, (uint8_t)bx, 0, 0, 0, (uint8_t)bc};
                int rc = apply_or_verify_step(d, st, ora);
                assert(rc == 0);
                trace.push_back(st);
                continue;
            }
            for (int x = 0; x < d.V && !prog; ++x) {
                if (d.exc[x] < 4) {
                    int c = d.exc[x];
                    uint32_t fc = d.forced(c, x);
                    uint32_t rem = d.allow[c][x] & vmask & ~fc & ~(1u << x);
                    if (__builtin_popcount(fc) == 14 && rem) {
                        HStep st{STEP_EXC14_CLEAR, (uint8_t)x};
                        int rc = apply_or_verify_step(d, st, ora);
                        assert(rc == 0);
                        trace.push_back(st);
                        prog = true; break;
                    }
                }
                for (int c = 0; c < 4 && !prog; ++c) {
                    uint32_t fc = d.forced(c, x);
                    if (__builtin_popcount(fc) == 16 && (d.allow[c][x] & vmask & ~fc & ~(1u << x))) {
                        HStep st{STEP_DEG16_CLEAR, (uint8_t)x, 0, 0, 0, (uint8_t)c};
                        int rc = apply_or_verify_step(d, st, ora);
                        assert(rc == 0);
                        trace.push_back(st);
                        prog = true; break;
                    }
                    uint32_t it = fc;
                    while (it && !prog) {
                        int u = __builtin_ctz(it); it &= it - 1;
                        for (int c2 = 0; c2 < 4; ++c2) if (c2 != c) {
                            uint32_t fc2 = d.forced(c2, u);
                            if (__builtin_popcount(fc2 & fc) == 5 && (d.allow[c2][u] & fc & ~fc2 & ~(1u << u))) {
                                HStep st{STEP_SUBDEG5_CLEAR, (uint8_t)x, (uint8_t)c, (uint8_t)u, 0, (uint8_t)c2};
                                int rc = apply_or_verify_step(d, st, ora);
                                assert(rc == 0);
                                trace.push_back(st);
                                prog = true; break;
                            }
                        }
                    }
                }
            }
            if (!prog) break;
        }

        bool pb = false;
        for (int x = 0; x < d.V && !pb; ++x) {
            for (int q = 0; q < 4 && !pb; ++q) {
                if (d.exc[x] == q) continue;
                uint32_t fq = d.forced(q, x);
                int m = __builtin_popcount(fq);
                if (m <= 2) continue;
                std::vector<int> verts;
                uint32_t it = fq;
                while (it) { verts.push_back(__builtin_ctz(it)); it &= it - 1; }
                int pal[3], pi = 0;
                for (int cc = 0; cc < 4; ++cc) if (cc != q) pal[pi++] = cc;
                uint8_t sub[16][16]{}, du[16][16]{};
                bool emp = false;
                for (int i = 0; i < m; ++i)
                    for (int j = i + 1; j < m; ++j) {
                        uint8_t gd = d.edge_dom(verts[i], verts[j]), loc = 0;
                        for (int lc = 0; lc < 3; ++lc) if (gd & (1 << pal[lc])) loc |= (1 << lc);
                        if (!loc) emp = true;
                        sub[i][j] = sub[j][i] = loc;
                    }
                if (emp || !ora.check_and_pb(m, sub, du, false)) {
                    auto core = ora.shrink_core_verts(verts, sub);
                    if (m >= 15 || d.exc[x] == 4 || (d.exc[x] < 4 && d.exc[x] != q)) {
                        out_leaf = {LEAF_FAILEMB_CONTRA, (uint8_t)x, (uint8_t)q, 0, 0, 0, core};
                        return false;
                    } else {
                        HStep st{STEP_FAILEMB_EXC, (uint8_t)x, (uint8_t)q, 0, 0, 0, core};
                        int rc = apply_or_verify_step(d, st, ora);
                        assert(rc == 0);
                        trace.push_back(st);
                        pb = true; break;
                    }
                }
            }
            if (pb) break;
            for (int q = 0; q < 4 && !pb; ++q) {
                uint32_t fq = d.forced(q, x);
                int m = __builtin_popcount(fq);
                if (m < 3 || !(m >= 15 || d.exc[x] == 4 || (d.exc[x] < 4 && d.exc[x] != q))) continue;
                std::vector<int> verts;
                uint32_t it = fq;
                while (it) { verts.push_back(__builtin_ctz(it)); it &= it - 1; }
                int pal[3], pi = 0;
                for (int cc = 0; cc < 4; ++cc) if (cc != q) pal[pi++] = cc;
                uint8_t sub[16][16]{}, out_u[16][16]{};
                for (int i = 0; i < m; ++i)
                    for (int j = i + 1; j < m; ++j) {
                        uint8_t gd = d.edge_dom(verts[i], verts[j]), loc = 0;
                        for (int lc = 0; lc < 3; ++lc) if (gd & (1 << pal[lc])) loc |= (1 << lc);
                        sub[i][j] = sub[j][i] = loc;
                    }
                if (!ora.check_and_pb(m, sub, out_u, true)) {
                    auto core = ora.shrink_core_verts(verts, sub);
                    out_leaf = {LEAF_FAILEMB_CONTRA, (uint8_t)x, (uint8_t)q, 0, 0, 0, core};
                    return false;
                }
                for (int i = 0; i < m && !pb; ++i)
                    for (int j = i + 1; j < m && !pb; ++j) {
                        uint8_t kl = sub[i][j] & out_u[i][j];
                        if (kl != sub[i][j]) {
                            for (int lc = 0; lc < 3; ++lc)
                                if ((sub[i][j] & (1 << lc)) && !(kl & (1 << lc))) {
                                    uint8_t s2[16][16]{}; std::memcpy(s2, sub, 256);
                                    s2[i][j] = s2[j][i] = (uint8_t)(1u << lc);
                                    auto core = ora.shrink_core_verts(verts, s2);
                                    HStep st{STEP_ERASE_BIT, (uint8_t)x, (uint8_t)q,
                                             (uint8_t)verts[i], (uint8_t)verts[j], (uint8_t)pal[lc], core};
                                    int rc = apply_or_verify_step(d, st, ora);
                                    assert(rc == 0);
                                    trace.push_back(st);
                                    pb = true;
                                }
                        }
                    }
                if (pb) break;
                if (m < 16) {
                    for (int y = 0; y < d.V && !pb; ++y) {
                        if (y == x || ((fq >> y) & 1u) || !((d.allow[q][x] >> y) & 1u)) continue;
                        uint8_t tr[16][16]{}, du[16][16]{}; std::memcpy(tr, sub, 256);
                        bool emp = false;
                        for (int i = 0; i < m; ++i) {
                            uint8_t gd = d.edge_dom(verts[i], y), loc = 0;
                            for (int lc = 0; lc < 3; ++lc) if (gd & (1 << pal[lc])) loc |= (1 << lc);
                            if (!loc) emp = true;
                            tr[i][m] = tr[m][i] = loc;
                        }
                        if (emp || !ora.check_and_pb(m + 1, tr, du, false)) {
                            auto v2 = verts; v2.push_back(y);
                            auto core = ora.shrink_core_verts(v2, tr);
                            HStep st{STEP_ERASE_BIT, (uint8_t)x, (uint8_t)q,
                                     (uint8_t)x, (uint8_t)y, (uint8_t)q, core};
                            int rc = apply_or_verify_step(d, st, ora);
                            assert(rc == 0);
                            trace.push_back(st);
                            pb = true; break;
                        }
                    }
                }
            }
        }
        if (!pb) break;
    }
    return true;
}

static void trim_contradiction_trace(const Dom4& start, std::vector<HStep>& trace, HStep& leaf, const Oracle& ora) {
    auto valid_run = [&](const std::vector<bool>& keep) -> bool {
        Dom4 cur = start;
        for (size_t i = 0; i < trace.size(); ++i) {
            if (!keep[i]) continue;
            if (apply_or_verify_step(cur, trace[i], ora) != 0) return false;
        }
        return apply_or_verify_step(cur, leaf, ora) == 1;
    };
    std::vector<bool> keep(trace.size(), true);
    assert(valid_run(keep));
    for (int i = (int)trace.size() - 1; i >= 0; --i) {
        keep[i] = false;
        if (!valid_run(keep)) keep[i] = true;
    }
    std::vector<HStep> out;
    for (size_t i = 0; i < trace.size(); ++i) if (keep[i]) out.push_back(trace[i]);
    trace.swap(out);
}

static int count_fixed_edges(const Dom4& d) {
    int c = 0;
    for (int a = 0; a < d.V; ++a)
        for (int b = a + 1; b < d.V; ++b) if (__builtin_popcount(d.edge_dom(a, b)) == 1) ++c;
    return c;
}

struct TreeBuilder {
    const Oracle& ora;
    std::vector<HNode> pool;
    uint64_t splits = 0;

    int add(const HNode& nd) { pool.push_back(nd); return (int)pool.size() - 1; }

    int trim_and_wrap(const Dom4& start, std::vector<HStep>& trace, int child_idx) {
        if (trace.empty()) return child_idx;
        std::vector<bool> keep(trace.size(), true);
        auto ok_with = [&](const std::vector<bool>& kp) -> bool {
            Dom4 cur = start;
            for (size_t i = 0; i < trace.size(); ++i) {
                if (!kp[i]) continue;
                if (apply_or_verify_step(cur, trace[i], ora) != 0) return false;
            }
            return verify(cur, child_idx);
        };
        assert(ok_with(keep));
        for (int i = (int)trace.size() - 1; i >= 0; --i) {
            keep[i] = false;
            if (!ok_with(keep)) keep[i] = true;
        }
        int cur = child_idx;
        for (int i = (int)trace.size() - 1; i >= 0; --i) if (keep[i]) {
            HNode nd{}; nd.op = trace[i]; nd.ch[0] = cur;
            cur = add(nd);
        }
        return cur;
    }

    int wrap(const std::vector<HStep>& steps, int child) {
        int cur = child;
        for (int i = (int)steps.size() - 1; i >= 0; --i) {
            HNode nd{}; nd.op = steps[i]; nd.ch[0] = cur;
            cur = add(nd);
        }
        return cur;
    }

    int build(Dom4 d) {
        Dom4 start = d;
        std::vector<HStep> trace;
        HStep leaf{};
        if (!propagate_record(d, ora, trace, leaf)) {
            trim_contradiction_trace(start, trace, leaf, ora);
            HNode lf{}; lf.op = leaf;
            return wrap(trace, add(lf));
        }

        for (int x = 0; x < d.V; ++x) if (d.exc[x] >= 5) {
            int surv = 0;
            for (int e = 0; e < 5; ++e) {
                Dom4 tr = d; tr.exc[x] = (uint8_t)e;
                std::vector<HStep> dt; HStep dl;
                if (propagate_record(tr, ora, dt, dl)) ++surv;
            }
            if (surv <= 1) {
                ++splits;
                HNode sp{}; sp.op.kind = SPLIT_EXC; sp.op.x = (uint8_t)x;
                for (int e = 0; e < 5; ++e) {
                    Dom4 ch = d; ch.exc[x] = (uint8_t)e;
                    sp.ch[e] = build(ch);
                }
                return trim_and_wrap(start, trace, add(sp));
            }
        }
        for (int a = 0; a < d.V; ++a)
            for (int b = a + 1; b < d.V; ++b) {
                uint8_t m = d.edge_dom(a, b);
                int w = __builtin_popcount(m);
                if (w != 2 && !(a <= 1 && w == 3)) continue;
                for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
                    Dom4 tr = d; tr.pin_edge(a, b, c);
                    std::vector<HStep> dt; HStep dl;
                    if (!propagate_record(tr, ora, dt, dl)) {
                        ++splits;
                        HNode sp{}; sp.op.kind = SPLIT_EDGE; sp.op.a = (uint8_t)a; sp.op.b = (uint8_t)b;
                        for (int c2 = 0; c2 < 4; ++c2) {
                            if (m & (1 << c2)) {
                                Dom4 ch = d; ch.pin_edge(a, b, c2);
                                sp.ch[c2] = build(ch);
                            } else {
                                HNode sk{}; sk.op.kind = OP_SKIP;
                                sp.ch[c2] = add(sk);
                            }
                        }
                        return trim_and_wrap(start, trace, add(sp));
                    }
                }
            }

        int base_fx = count_fixed_edges(d);
        int best_kind = -1, ba = -1, bb = -1;
        int64_t best_sc = -1;
        for (int a = 0; a < d.V; ++a)
            for (int b = a + 1; b < d.V; ++b) if (__builtin_popcount(d.edge_dom(a, b)) == 2) {
                uint8_t m = d.edge_dom(a, b);
                int64_t sc = 1;
                for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
                    Dom4 tr = d; tr.pin_edge(a, b, c);
                    std::vector<HStep> dt; HStep dl;
                    bool ok = propagate_record(tr, ora, dt, dl);
                    assert(ok);
                    sc *= (count_fixed_edges(tr) - base_fx + 1);
                }
                if (sc > best_sc) { best_sc = sc; best_kind = 1; ba = a; bb = b; }
            }
        if (best_kind == -1) {
            for (int x = 0; x < d.V; ++x) if (d.exc[x] >= 5) {
                int64_t sc = 1; int surv = 0;
                for (int e = 0; e < 5; ++e) {
                    Dom4 tr = d; tr.exc[x] = (uint8_t)e;
                    std::vector<HStep> dt; HStep dl;
                    if (propagate_record(tr, ora, dt, dl)) { ++surv; sc *= (count_fixed_edges(tr) - base_fx + 2); }
                }
                if (surv <= 2 && sc > best_sc) { best_sc = sc; best_kind = 0; ba = x; }
            }
            for (int a = 0; a < d.V; ++a)
                for (int b = a + 1; b < d.V; ++b) if (__builtin_popcount(d.edge_dom(a, b)) == 3) {
                    uint8_t m = d.edge_dom(a, b);
                    int64_t sc = 1;
                    for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
                        Dom4 tr = d; tr.pin_edge(a, b, c);
                        std::vector<HStep> dt; HStep dl;
                        if (propagate_record(tr, ora, dt, dl)) sc *= (count_fixed_edges(tr) - base_fx + 1);
                    }
                    if (sc > best_sc) { best_sc = sc; best_kind = 1; ba = a; bb = b; }
                }
        }
        assert(best_kind != -1);
        ++splits;
        if (best_kind == 0) {
            HNode sp{}; sp.op.kind = SPLIT_EXC; sp.op.x = (uint8_t)ba;
            for (int e = 0; e < 5; ++e) {
                Dom4 ch = d; ch.exc[ba] = (uint8_t)e;
                sp.ch[e] = build(ch);
            }
            return wrap(trace, add(sp));
        } else {
            uint8_t m = d.edge_dom(ba, bb);
            HNode sp{}; sp.op.kind = SPLIT_EDGE; sp.op.a = (uint8_t)ba; sp.op.b = (uint8_t)bb;
            for (int c = 0; c < 4; ++c) {
                if (m & (1 << c)) {
                    Dom4 ch = d; ch.pin_edge(ba, bb, c);
                    sp.ch[c] = build(ch);
                } else {
                    HNode sk{}; sk.op.kind = OP_SKIP;
                    sp.ch[c] = add(sk);
                }
            }
            return wrap(trace, add(sp));
        }
    }

    bool verify(Dom4 d, int idx) const {
        const HNode& nd = pool[idx];
        OpKind k = nd.op.kind;
        if (k == OP_SKIP) return false;
        if (k >= LEAF_DEAD_ROW && k <= LEAF_FAILEMB_CONTRA) {
            return apply_or_verify_step(d, nd.op, ora) == 1;
        }
        if (k >= STEP_TRI_STAR && k <= STEP_ERASE_BIT) {
            if (apply_or_verify_step(d, nd.op, ora) != 0) return false;
            return verify(d, nd.ch[0]);
        }
        if (k == SPLIT_EDGE) {
            int a = nd.op.a, b = nd.op.b;
            if (!(a < b && b < d.V)) return false;
            uint8_t m = d.edge_dom(a, b);
            for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
                Dom4 ch = d; ch.pin_edge(a, b, c);
                if (!verify(ch, nd.ch[c])) return false;
            }
            return true;
        }
        if (k == SPLIT_EXC) {
            int x = nd.op.x;
            if (x >= d.V) return false;
            uint8_t cur = d.exc[x];
            for (int e = 0; e < 5; ++e) {
                if (cur < 5 && cur != e) continue;
                Dom4 ch = d; ch.exc[x] = (uint8_t)e;
                if (!verify(ch, nd.ch[e])) return false;
            }
            return true;
        }
        return false;
    }
};

static void pack_core6(const std::vector<uint8_t>& core, uint64_t& lo, uint64_t& hi) {
    lo = 0; hi = 0;
    for (size_t i = 0; i < core.size(); ++i) {
        assert(core[i] < 32);
        if (i < 10) lo |= (uint64_t(core[i]) << (6 * i));
        else hi |= (uint64_t(core[i]) << (6 * (i - 10)));
    }
}

static std::string hex64(uint64_t v) {
    if (v == 0) return "0";
    std::ostringstream oss;
    oss << "0x" << std::hex << v;
    return oss.str();
}

// Writing one piece of a split tree: a node `idx != piece_root` with `cut[idx]` set is written as
// the hole `.deadRow (HOLE_BASE + i)` (`holeBase` in Split.lean), where `i` is its position in
// `holes`.
struct HoleCtx {
    const std::vector<char>* cut;
    int piece_root;
    std::vector<int>* holes;
};

static void emit_htree(std::ostream& out, const std::vector<HNode>& pool, int idx,
                       HoleCtx* hc = nullptr) {
    if (hc && idx != hc->piece_root && (*hc->cut)[idx]) {
        out << "(.deadRow " << (HOLE_BASE + (int)hc->holes->size()) << ")";
        hc->holes->push_back(idx);
        return;
    }
    const HNode& nd = pool[idx];
    const HStep& op = nd.op;
    uint64_t lo = 0, hi = 0;
    if (!op.core.empty()) pack_core6(op.core, lo, hi);
    int mk = (int)op.core.size();
    switch (op.kind) {
        case OP_SKIP: out << ".skip"; break;
        case LEAF_DEAD_ROW: out << "(.deadRow " << (int)op.x << ")"; break;
        case LEAF_DEG_OVER16: out << "(.degOver16 " << (int)op.x << " " << (int)op.c << ")"; break;
        case LEAF_EXC_OVER14: out << "(.excOver14 " << (int)op.x << ")"; break;
        case LEAF_SUBDEG_OVER5:
            out << "(.subdegOver5 " << (int)op.x << " " << (int)op.q << " "
                << (int)op.a << " " << (int)op.c << ")";
            break;
        case LEAF_FAILEMB_CONTRA:
            if (mk <= 10)
                out << "(.failContra10 " << (int)op.x << " " << (int)op.q << " " << mk << " " << hex64(lo) << ")";
            else
                out << "(.failContra16 " << (int)op.x << " " << (int)op.q << " " << mk << " " << hex64(lo) << " " << hex64(hi) << ")";
            break;
        case STEP_TRI_STAR:
            out << "(.triStar " << (int)op.x << " " << (int)op.c << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case STEP_DEG16_CLEAR:
            out << "(.deg16Clear " << (int)op.x << " " << (int)op.c << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case STEP_EXC14_CLEAR:
            out << "(.exc14Clear " << (int)op.x << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case STEP_SUBDEG5_CLEAR:
            out << "(.subdeg5Clear " << (int)op.x << " " << (int)op.q << " "
                << (int)op.a << " " << (int)op.c << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case STEP_FAILEMB_EXC:
            if (mk <= 10)
                out << "(.failExc10 " << (int)op.x << " " << (int)op.q << " " << mk << " " << hex64(lo) << " ";
            else
                out << "(.failExc16 " << (int)op.x << " " << (int)op.q << " " << mk << " " << hex64(lo) << " " << hex64(hi) << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case STEP_ERASE_BIT:
            if (mk <= 10)
                out << "(.erase10 " << (int)op.x << " " << (int)op.q << " " << (int)op.a << " "
                    << (int)op.b << " " << (int)op.c << " " << mk << " " << hex64(lo) << " ";
            else
                out << "(.erase16 " << (int)op.x << " " << (int)op.q << " " << (int)op.a << " "
                    << (int)op.b << " " << (int)op.c << " " << mk << " " << hex64(lo) << " " << hex64(hi) << " ";
            emit_htree(out, pool, nd.ch[0], hc);
            out << ")";
            break;
        case SPLIT_EDGE:
            out << "(.splitEdge " << (int)op.a << " " << (int)op.b;
            for (int c = 0; c < 4; ++c) { out << " "; emit_htree(out, pool, nd.ch[c], hc); }
            out << ")";
            break;
        case SPLIT_EXC:
            out << "(.splitExc " << (int)op.x;
            for (int e = 0; e < 5; ++e) { out << " "; emit_htree(out, pool, nd.ch[e], hc); }
            out << ")";
            break;
    }
}

static std::string emit_list_nat(const std::vector<int>& v) {
    std::ostringstream oss;
    oss << "[";
    for (size_t i = 0; i < v.size(); ++i) {
        if (i) oss << ", ";
        oss << v[i];
    }
    oss << "]";
    return oss.str();
}

static void emit_tree_bmp(std::ostream& out, const std::array<uint32_t, 2048>& words, int depth, int target_depth, int off) {
    if (depth == target_depth) {
        out << "(.leaf " << hex64(words[off]) << ")";
        return;
    }
    int half = 1 << (target_depth - 1 - depth);
    out << "(.node ";
    emit_tree_bmp(out, words, depth + 1, target_depth, off);
    out << " ";
    emit_tree_bmp(out, words, depth + 1, target_depth, off + half);
    out << ")";
}

static void emit_tree_wit(std::ostream& out, const std::array<std::array<uint8_t, 32>, 2048>& bytes, int depth, int target_depth, int off) {
    if (depth == target_depth) {
        const auto& arr = bytes[off];
        bool all0 = true;
        for (int b = 0; b < 32; ++b) if (arr[b] != 0) all0 = false;
        if (all0) { out << ".leaf0"; return; }
        out << "(.leaf";
        for (int w = 0; w < 8; ++w) {
            uint32_t word = uint32_t(arr[4 * w]) |
                            (uint32_t(arr[4 * w + 1]) << 8) |
                            (uint32_t(arr[4 * w + 2]) << 16) |
                            (uint32_t(arr[4 * w + 3]) << 24);
            out << " " << hex64(word);
        }
        out << ")";
        return;
    }
    int half = 1 << (target_depth - 1 - depth);
    out << "(.node ";
    emit_tree_wit(out, bytes, depth + 1, target_depth, off);
    out << " ";
    emit_tree_wit(out, bytes, depth + 1, target_depth, off + half);
    out << ")";
}

static int tree_depth(const std::vector<HNode>& pool, int idx) {
    const HNode& nd = pool[idx];
    OpKind k = nd.op.kind;
    if (k == OP_SKIP || (k >= LEAF_DEAD_ROW && k <= LEAF_FAILEMB_CONTRA)) return 1;
    if (k >= STEP_TRI_STAR && k <= STEP_ERASE_BIT) return 1 + tree_depth(pool, nd.ch[0]);
    if (k == SPLIT_EDGE) {
        int md = 0;
        for (int c = 0; c < 4; ++c) md = std::max(md, tree_depth(pool, nd.ch[c]));
        return 1 + md;
    }
    if (k == SPLIT_EXC) {
        int md = 0;
        for (int e = 0; e < 5; ++e) md = std::max(md, tree_depth(pool, nd.ch[e]));
        return 1 + md;
    }
    return 1;
}

static void emit_vec32_u64(std::ostream& out, const std::vector<uint64_t>& vals, size_t offset) {
    auto emit_v4 = [&](size_t base) {
        out << "⟨";
        for (size_t i = 0; i < 4; ++i) {
            if (i) out << ", ";
            uint64_t v = (base + i < vals.size()) ? vals[base + i] : 0;
            out << hex64(v);
        }
        out << "⟩";
    };
    auto emit_v16 = [&](size_t base) {
        out << "⟨⟨";
        for (size_t g = 0; g < 4; ++g) {
            if (g) out << ", ";
            emit_v4(base + 4 * g);
        }
        out << "⟩⟩";
    };
    out << "⟨";
    emit_v16(offset);
    out << ", ";
    emit_v16(offset + 16);
    out << "⟩";
}

// A `Dom4` literal `⟨V, a0, a1, a2, a3, exc⟩`.
static void emit_dom4(std::ostream& out, const Dom4& d) {
    std::vector<uint64_t> v(32);
    out << "⟨" << d.V;
    for (int c = 0; c < 4; ++c) {
        for (int i = 0; i < 32; ++i) v[i] = d.allow[c][i];
        out << ", ";
        emit_vec32_u64(out, v, 0);
    }
    for (int i = 0; i < 32; ++i) v[i] = d.exc[i];
    out << ", ";
    emit_vec32_u64(out, v, 0);
    out << "⟩";
}

static bool dom_eq(const Dom4& a, const Dom4& b) {
    if (a.V != b.V) return false;
    for (int c = 0; c < 4; ++c)
        for (int i = 0; i < 32; ++i) if (a.allow[c][i] != b.allow[c][i]) return false;
    for (int i = 0; i < 32; ++i) if (a.exc[i] != b.exc[i]) return false;
    return true;
}

static int num_children(OpKind k) {
    if (k >= STEP_TRI_STAR && k <= STEP_ERASE_BIT) return 1;
    if (k == SPLIT_EDGE) return 4;
    if (k == SPLIT_EXC) return 5;
    return 0;
}

// Records in `dom_at[idx]` the domain from which `checkHTree`, started at node `idx` from `d`,
// evaluates node `idx`, and the same for every node that this evaluation reaches; sets
// `reached` for those nodes. A node is reached at most once (the trees are not shared).
static void record_domains(const std::vector<HNode>& pool, int idx, Dom4 d, const Oracle& ora,
                           std::vector<Dom4>& dom_at, std::vector<char>& reached) {
    assert(!reached[idx]);
    reached[idx] = 1;
    dom_at[idx] = d;
    const HNode& nd = pool[idx];
    OpKind k = nd.op.kind;
    if (k >= STEP_TRI_STAR && k <= STEP_ERASE_BIT) {
        int rc = apply_or_verify_step(d, nd.op, ora);
        assert(rc == 0);
        (void)rc;
        record_domains(pool, nd.ch[0], d, ora, dom_at, reached);
    } else if (k == SPLIT_EDGE) {
        uint8_t m = d.edge_dom(nd.op.a, nd.op.b);
        for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
            Dom4 ch = d; ch.pin_edge(nd.op.a, nd.op.b, c);
            record_domains(pool, nd.ch[c], ch, ora, dom_at, reached);
        }
    } else if (k == SPLIT_EXC) {
        uint8_t cur = d.exc[nd.op.x];
        for (int e = 0; e < 5; ++e) {
            if (cur < 5 && cur != e) continue;
            Dom4 ch = d; ch.exc[nd.op.x] = (uint8_t)e;
            record_domains(pool, nd.ch[e], ch, ora, dom_at, reached);
        }
    }
}

// Chooses where to cut a tree into pieces of at most NODE_LIMIT nodes: marks in `cut` the nodes
// below `idx` that start a new piece (only reached nodes are cut, largest subtree first), and
// returns the number of nodes that the piece containing `idx` has at and below `idx`, with each
// hole counted as one node.
static uint64_t cut_pieces(const std::vector<HNode>& pool, int idx, const std::vector<char>& reached,
                           std::vector<char>& cut) {
    const HNode& nd = pool[idx];
    int nch = num_children(nd.op.kind);
    uint64_t total = 1;
    std::vector<std::pair<uint64_t, int>> cand;
    for (int i = 0; i < nch; ++i) {
        int c = nd.ch[i];
        uint64_t r = cut_pieces(pool, c, reached, cut);
        total += r;
        if (reached[c] && r > 1) cand.push_back({r, c});
    }
    std::sort(cand.begin(), cand.end(), [](const auto& x, const auto& y) {
        return x.first != y.first ? x.first > y.first : x.second < y.second;
    });
    for (const auto& [r, c] : cand) {
        if (total <= NODE_LIMIT) break;
        cut[c] = 1;
        total -= r - 1;
    }
    return total;
}

// The holes of the piece rooted at `piece_root`, in the order in which `emit_htree` writes them.
static void collect_holes(const std::vector<HNode>& pool, int idx, int piece_root,
                          const std::vector<char>& cut, std::vector<int>& holes) {
    if (idx != piece_root && cut[idx]) { holes.push_back(idx); return; }
    const HNode& nd = pool[idx];
    int nch = num_children(nd.op.kind);
    for (int i = 0; i < nch; ++i) collect_holes(pool, nd.ch[i], piece_root, cut, holes);
}

// Number of nodes of the piece rooted at `piece_root`, holes counted as one node.
static uint64_t piece_size(const std::vector<HNode>& pool, int idx, int piece_root,
                           const std::vector<char>& cut) {
    if (idx != piece_root && cut[idx]) return 1;
    const HNode& nd = pool[idx];
    int nch = num_children(nd.op.kind);
    uint64_t s = 1;
    for (int i = 0; i < nch; ++i) s += piece_size(pool, nd.ch[i], piece_root, cut);
    return s;
}

// C++ copy of `checkHTreeG` (Split.lean) for the piece rooted at `piece_root`: a hole accepts
// exactly the domain recorded for it in `dom_at`.
static bool verify_piece(const std::vector<HNode>& pool, const Oracle& ora, Dom4 d, int idx,
                         int piece_root, const std::vector<char>& cut,
                         const std::vector<Dom4>& dom_at) {
    if (idx != piece_root && cut[idx]) return dom_eq(d, dom_at[idx]);
    const HNode& nd = pool[idx];
    OpKind k = nd.op.kind;
    if (k == OP_SKIP) return false;
    if (k >= LEAF_DEAD_ROW && k <= LEAF_FAILEMB_CONTRA) return apply_or_verify_step(d, nd.op, ora) == 1;
    if (k >= STEP_TRI_STAR && k <= STEP_ERASE_BIT) {
        if (apply_or_verify_step(d, nd.op, ora) != 0) return false;
        return verify_piece(pool, ora, d, nd.ch[0], piece_root, cut, dom_at);
    }
    if (k == SPLIT_EDGE) {
        int a = nd.op.a, b = nd.op.b;
        if (!(a < b && b < d.V)) return false;
        uint8_t m = d.edge_dom(a, b);
        for (int c = 0; c < 4; ++c) if (m & (1 << c)) {
            Dom4 ch = d; ch.pin_edge(a, b, c);
            if (!verify_piece(pool, ora, ch, nd.ch[c], piece_root, cut, dom_at)) return false;
        }
        return true;
    }
    if (k == SPLIT_EXC) {
        int x = nd.op.x;
        if (x >= d.V) return false;
        uint8_t cur = d.exc[x];
        for (int e = 0; e < 5; ++e) {
            if (cur < 5 && cur != e) continue;
            Dom4 ch = d; ch.exc[x] = (uint8_t)e;
            if (!verify_piece(pool, ora, ch, nd.ch[e], piece_root, cut, dom_at)) return false;
        }
        return true;
    }
    return false;
}

// The pieces of one split tree. Piece 0 is rooted at the tree's root; every other piece is
// rooted at a hole of an earlier piece, so emitting the pieces in decreasing order defines every
// piece after the pieces in its holes.
struct SplitTree {
    std::vector<int> roots;               // root node of each piece
    std::vector<std::vector<int>> holes;  // hole nodes of each piece, in emission order
    std::vector<int> piece_of;            // piece rooted at a node, or -1
    std::vector<char> cut;
    std::vector<Dom4> dom_at;
    uint64_t max_piece = 0;
};

static SplitTree split_tree(const std::vector<HNode>& pool, int root, const Dom4& d0,
                            const Oracle& ora) {
    SplitTree st;
    st.dom_at.assign(pool.size(), Dom4{});
    std::vector<char> reached(pool.size(), 0);
    record_domains(pool, root, d0, ora, st.dom_at, reached);
    st.cut.assign(pool.size(), 0);
    uint64_t top = cut_pieces(pool, root, reached, st.cut);
    assert(top <= NODE_LIMIT);
    (void)top;
    st.piece_of.assign(pool.size(), -1);
    st.roots.push_back(root);
    st.piece_of[root] = 0;
    for (size_t p = 0; p < st.roots.size(); ++p) {
        std::vector<int> hs;
        collect_holes(pool, st.roots[p], st.roots[p], st.cut, hs);
        for (int h : hs) {
            assert(reached[h] && st.piece_of[h] == -1);
            st.piece_of[h] = (int)st.roots.size();
            st.roots.push_back(h);
        }
        st.holes.push_back(hs);
        uint64_t sz = piece_size(pool, st.roots[p], st.roots[p], st.cut);
        assert(sz <= NODE_LIMIT);
        st.max_piece = std::max(st.max_piece, sz);
        bool ok = verify_piece(pool, ora, st.dom_at[st.roots[p]], st.roots[p], st.roots[p], st.cut,
                               st.dom_at);
        assert(ok);
        (void)ok;
    }
    return st;
}

// Consecutive ranges of at most GROUP_MODEL_LIMIT models that cover [first, last).
static std::vector<std::pair<size_t, size_t>> model_groups(size_t first, size_t last) {
    std::vector<std::pair<size_t, size_t>> gs;
    for (size_t g = first; g < last; g += GROUP_MODEL_LIMIT)
        gs.push_back({g, std::min(last, g + GROUP_MODEL_LIMIT)});
    return gs;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::fprintf(stderr, "usage: %s <output directory for TriangleRamseyFour62/*.lean>\n", argv[0]);
        return 2;
    }
    Oracle ora;
    ora.tmpls[0] = build_tmpl(false);
    ora.tmpls[1] = build_tmpl(true);
    assert(ora.tmpls[0].aut_fixed.size() == 32);
    assert(ora.tmpls[1].aut_fixed.size() == 160);
    assert(ora.tmpls[0].stab0_fixed.size() == 2);
    assert(ora.tmpls[1].stab0_fixed.size() == 10);

    for (int iu = 0; iu < 2; ++iu) {
        std::printf("%sRowVec : Vec16 ℕ := ⟨⟨", iu ? "u16" : "t16");
        for (int g = 0; g < 4; ++g) {
            if (g) std::printf(", ");
            std::printf("⟨");
            for (int r = 0; r < 4; ++r) {
                if (r) std::printf(", ");
                int i = 4 * g + r;
                uint32_t row = 0;
                for (int j = 0; j < 16; ++j) if (i != j) row |= (uint32_t(ora.tmpls[iu].col[i][j]) << (2 * j));
                std::printf("0x%x", row);
            }
            std::printf("⟩");
        }
        std::printf("⟩⟩\n");
    }

    struct OrbitData {
        std::array<std::vector<uint16_t>, 17> reps;
        std::array<uint32_t, 2048> bmp{};
        std::array<std::array<uint8_t, 32>, 2048> wit{};
        std::vector<uint64_t> packed_auts;
        std::vector<uint64_t> packed_stab0;
    } odata[2];

    for (int iu = 0; iu < 2; ++iu) {
        const auto& T = ora.tmpls[iu];
        for (const auto& a : T.aut_fixed) odata[iu].packed_auts.push_back(pack_perm16(a));
        for (const auto& s : T.stab0_fixed) odata[iu].packed_stab0.push_back(pack_perm16(s));

        std::vector<bool> vis(1 << 16, false);
        for (int mask = 1; mask < (1 << 16); ++mask) {
            int pop = __builtin_popcount(mask);
            if (pop < 4 || pop > 14) continue;
            if (vis[mask]) continue;
            uint16_t mm = (uint16_t)mask;
            for (const auto& aut : T.aut_fixed) {
                uint16_t img = 0;
                for (int b = 0; b < 16; ++b) if (mask & (1 << b)) img |= (1 << aut[b]);
                vis[img] = true;
                if (img < mm) mm = img;
            }
            odata[iu].reps[pop].push_back(mm);
            odata[iu].bmp[mm >> 5] |= (1u << (mm & 31));
        }
        // Canonicalizer witness index for every 16-bit mask with 4 <= pop <= 14.
        for (int mask = 0; mask < (1 << 16); ++mask) {
            int pop = __builtin_popcount(mask);
            if (pop < 4 || pop > 14) continue;
            int found = -1;
            for (size_t ai = 0; ai < T.aut_fixed.size(); ++ai) {
                const auto& aut = T.aut_fixed[ai];
                uint16_t img = 0;
                for (int b = 0; b < 16; ++b) if (mask & (1 << b)) img |= (1 << aut[b]);
                if ((odata[iu].bmp[img >> 5] >> (img & 31)) & 1u) { found = (int)ai; break; }
            }
            assert(found >= 0);
            odata[iu].wit[mask >> 5][mask & 31] = (uint8_t)found;
        }
    }

    struct Model { int k, iu, iv; std::vector<int> au, av; };
    std::vector<Model> models;
    for (int iu = 0; iu < 2; ++iu) {
        const auto& Tu = ora.tmpls[iu];
        for (int iv = iu; iv < 2; ++iv) {
            const auto& Tv = ora.tmpls[iv];
            for (int k = 4; k <= 14; ++k) {
                for (uint16_t mu : odata[iu].reps[k]) {
                    std::vector<int> au;
                    for (int b = 0; b < 16; ++b) if (mu & (1 << b)) au.push_back(b);
                    std::vector<int> av(k, 0); av[0] = 0;
                    auto bt = [&](auto& self, int idx, uint16_t uv) -> void {
                        if (idx == k) {
                            bool is_min = true;
                            for (const auto& beta : Tv.stab0_fixed) {
                                for (int i = 0; i < k; ++i) {
                                    int bv = beta[av[i]];
                                    if (bv < av[i]) { is_min = false; break; }
                                    if (bv > av[i]) break;
                                }
                                if (!is_min) break;
                            }
                            if (is_min) models.push_back({k, iu, iv, au, av});
                            return;
                        }
                        for (int tv = 1; tv < 16; ++tv) if (!(uv & (1 << tv))) {
                            bool ok = true;
                            for (int pr = 0; pr < idx; ++pr) if (Tu.col[au[idx]][au[pr]] != Tv.col[tv][av[pr]]) { ok = false; break; }
                            if (ok) { av[idx] = tv; self(self, idx + 1, uv | (1 << tv)); }
                        }
                    };
                    bt(bt, 1, 1);
                }
            }
        }
    }
    assert(models.size() == 4148);

    std::vector<std::vector<HNode>> all_pools(models.size());
    std::vector<int> all_roots(models.size());
    std::vector<Dom4> all_root_doms(models.size());
    uint64_t tot_nodes = 0, tot_splits = 0, c10 = 0, c16 = 0;
    for (size_t idx = 0; idx < models.size(); ++idx) {
        const auto& m = models[idx];
        Dom4 d; d.V = 34 - m.k;
        std::memset(d.exc, 5, sizeof(d.exc));
        uint32_t vmask = (1u << d.V) - 1u;
        for (int c = 0; c < 4; ++c)
            for (int x = 0; x < d.V; ++x) d.allow[c][x] = vmask & ~(1u << x);
        d.pin_edge(0, 1, 2);
        std::array<int, 16> mu{}, mv{}; std::array<bool, 16> iau{}, iav{};
        for (int i = 0; i < m.k; ++i) { mu[m.au[i]] = 2+i; iau[m.au[i]] = true; mv[m.av[i]] = 2+i; iav[m.av[i]] = true; }
        int pu = 2+m.k; for (int x = 0; x < 16; ++x) if (!iau[x]) mu[x] = pu++;
        int pv = 18;    for (int y = 0; y < 16; ++y) if (!iav[y]) mv[y] = pv++;
        for (int x = 0; x < 16; ++x) {
            d.pin_edge(0, mu[x], 3);
            for (int x2 = x + 1; x2 < 16; ++x2) d.pin_edge(mu[x], mu[x2], ora.tmpls[m.iu].col[x][x2]);
        }
        for (int y = 0; y < 16; ++y) {
            d.pin_edge(1, mv[y], 3);
            for (int y2 = y + 1; y2 < 16; ++y2) d.pin_edge(mv[y], mv[y2], ora.tmpls[m.iv].col[y][y2]);
        }
        for (int hz = 18; hz < d.V; ++hz) d.clear_edge(3, 0, hz);
        for (int hx = 2+m.k; hx < 18; ++hx) d.clear_edge(3, 1, hx);

        TreeBuilder tb{ora, {}, 0};
        int root = tb.build(d);
        bool ok = tb.verify(d, root);
        assert(ok);
        tot_nodes += tb.pool.size();
        tot_splits += tb.splits;
        for (const auto& nd : tb.pool) if (!nd.op.core.empty()) {
            if (nd.op.core.size() <= 10) ++c10; else ++c16;
        }
        all_pools[idx] = std::move(tb.pool);
        all_roots[idx] = root;
        all_root_doms[idx] = d;
    }
    size_t max_sz = 0;
    int max_dep = 0;
    for (size_t idx = 0; idx < models.size(); ++idx) {
        max_sz = std::max(max_sz, all_pools[idx].size());
        max_dep = std::max(max_dep, tree_depth(all_pools[idx], all_roots[idx]));
    }
    std::printf("Built & verified all %zu models: splits=%llu nodes=%llu (<=10 cores=%llu, >10 cores=%llu, max_sz=%zu, max_dep=%d)\n",
                models.size(), (unsigned long long)tot_splits, (unsigned long long)tot_nodes,
                (unsigned long long)c10, (unsigned long long)c16, max_sz, max_dep);

    // Six shards of about equal total node count.
    std::array<size_t, 7> bounds{};
    bounds[0] = 0;
    bounds[6] = models.size();
    uint64_t cur_cum = 0;
    int next_s = 1;
    for (size_t i = 0; i < models.size(); ++i) {
        cur_cum += all_pools[i].size();
        if (next_s < 6 && cur_cum >= (tot_nodes * next_s) / 6) {
            bounds[next_s++] = i + 1;
        }
    }
    while (next_s < 6) bounds[next_s++] = models.size();

    // Chunks of consecutive models of a shard, one certificate theorem each: at most MODEL_LIMIT
    // models and NODE_LIMIT nodes. A model with more than NODE_LIMIT nodes is a chunk of its own
    // and is split into pieces (`split_tree`).
    std::array<std::vector<std::pair<size_t, size_t>>, 6> shard_chunks;
    // Largest estimated kernel cost (MB above the base) of an unsplit chunk theorem.
    uint64_t max_chunk_cost = 0;
    size_t max_cost_models = 0;
    uint64_t max_cost_nodes = 0;
    for (int s = 0; s < 6; ++s) {
        size_t cs = bounds[s];
        while (cs < bounds[s + 1]) {
            size_t ce = cs;
            uint64_t cnodes = 0;
            while (ce < bounds[s + 1] && (ce - cs) < MODEL_LIMIT &&
                   (ce == cs || cnodes + all_pools[ce].size() <= NODE_LIMIT)) {
                cnodes += all_pools[ce].size();
                ++ce;
            }
            shard_chunks[s].push_back({cs, ce});
            if (cnodes <= NODE_LIMIT) {
                uint64_t cost = 115 * (ce - cs) + 20 * cnodes;
                if (cost > max_chunk_cost) {
                    max_chunk_cost = cost;
                    max_cost_models = ce - cs;
                    max_cost_nodes = cnodes;
                }
            }
            cs = ce;
        }
    }
    std::printf("Largest unsplit chunk by estimated kernel cost: %zu models, %llu nodes "
                "(about %llu MB above the base)\n",
                max_cost_models, (unsigned long long)max_cost_nodes,
                (unsigned long long)max_chunk_cost);

    // Modules CertN/PartJ.lean: ranges of consecutive chunks of shard N, cut by estimated
    // kernel time (PART_COST_LIMIT_MS).
    std::array<std::vector<std::pair<size_t, size_t>>, 6> shard_parts;
    std::array<std::vector<size_t>, 6> part_of_chunk;
    for (int s = 0; s < 6; ++s) {
        const auto& chs = shard_chunks[s];
        part_of_chunk[s].assign(chs.size(), 0);
        size_t ps = 0;
        while (ps < chs.size()) {
            size_t pe = ps;
            uint64_t cost = 0;
            while (pe < chs.size()) {
                uint64_t cc = 0;
                for (size_t i = chs[pe].first; i < chs[pe].second; ++i)
                    cc += MODEL_COST_MS + NODE_COST_MS * all_pools[i].size();
                if (pe > ps && cost + cc > PART_COST_LIMIT_MS) break;
                cost += cc;
                part_of_chunk[s][pe] = shard_parts[s].size();
                ++pe;
            }
            shard_parts[s].push_back({ps, pe});
            ps = pe;
        }
    }

    std::vector<SplitTree> split_trees(models.size());
    std::vector<char> is_split(models.size(), 0);
    {
        size_t n_split = 0, n_pieces = 0;
        uint64_t max_piece = 0;
        for (size_t i = 0; i < models.size(); ++i) {
            if (all_pools[i].size() <= NODE_LIMIT) continue;
            is_split[i] = 1;
            split_trees[i] = split_tree(all_pools[i], all_roots[i], all_root_doms[i], ora);
            ++n_split;
            n_pieces += split_trees[i].roots.size();
            max_piece = std::max(max_piece, split_trees[i].max_piece);
            std::printf("  model %zu: %zu nodes, %zu pieces\n", i, all_pools[i].size(),
                        split_trees[i].roots.size());
        }
        std::printf("Split %zu models with more than %llu nodes into %zu pieces (largest piece: %llu nodes)\n",
                    n_split, (unsigned long long)NODE_LIMIT, n_pieces,
                    (unsigned long long)max_piece);
    }

    std::string dir = argv[1];

    // Emit OrbitTables.lean
    {
        std::ofstream out(dir + "/OrbitTables.lean");
        // Docstrings. Lean ends a comment at the first `-/` and opens a nested comment at `/-`, so
        // the text of a docstring may contain neither. `pub` writes the docstring of a public
        // declaration directly before its header, `ctor` that of a constructor before its line,
        // and `aux_doc` returns the docstring of a `let rec` helper, which Lean reads after the
        // `let rec` keyword (the helper's name then starts the next line).
        size_t n_pub_docs = 0, n_aux_docs = 0, n_ctor_docs = 0;
        auto check_doc = [](const std::string& text) {
            if (text.find("-/") != std::string::npos || text.find("/-") != std::string::npos) {
                std::fprintf(stderr, "emit_fkr62: comment delimiter in docstring: %s\n", text.c_str());
                std::exit(1);
            }
        };
        auto pub = [&](const std::string& doc, const std::string& header) {
            check_doc(doc);
            out << "/-- " << doc << " -/\n" << header;
            ++n_pub_docs;
        };
        auto ctor = [&](const std::string& doc, const std::string& line) {
            check_doc(doc);
            out << "  /-- " << doc << " -/\n" << line;
            ++n_ctor_docs;
        };
        auto aux_doc = [&](const std::string& doc) {
            check_doc(doc);
            ++n_aux_docs;
            return "/-- " + doc + " -/";
        };
        const std::string module_doc = R"DOC(
This module is written by `emit_fkr62.cpp`, together with
`Models.lean` and the certificate modules `Cert0.lean`, …, `Cert5.lean`. It holds the symmetry
tables of the triangle-free 3-colourings `clebschT16` and `clebschU16` of `K_16`, the list
`enumMode1Models` of canonical Mode-1 models computed in Lean from these tables, and the proof
that this list is the concatenation of the shards of `Models.lean` that the certificate modules
refute. The proof of `R_4(3) ≤ 62` in
`ClassicalSchur.TriangleRamseyFour62` uses it. The bound is due to Fettes, Kramer and
Radziszowski (2004); the proof does not use their tables or counts.

## Mode-1 models

Let `f` be a symmetric triangle-free 4-colouring of `K_62` (`SymTriangleFree4`).
`exists_overlap_pair_62` gives a copy of `f` with the colours permuted, again written `f`, and
two vertices `u ≠ v` with `f u v = 2`, colour-`3` degree `16` at both (`degCol4`), and `k`
common colour-`3` neighbours, `4 ≤ k ≤ 14`. On the colour-`3` neighbourhood of a vertex of
colour-`3` degree `16`, `f` is a triangle-free 3-colouring of `K_16`, and
`clebsch16_classification` relabels the neighbourhood so that its colours are those of
`clebschT16` (template `0`) or `clebschU16` (template `1`), read with `tmplCol`.

A Mode-1 model is a `ModelSpec` `⟨k, iu, iv, au, av⟩` that describes such a pair: `iu` and `iv`
are the templates of the colour-`3` neighbourhoods of `u` and `v`, and `au` and `av` list the
`k` common neighbours as vertices of the two templates, `au[i]` and `av[i]` being the same
vertex of `K_62`. `initModelDom` turns a model into a `Dom4` on `34 - k` vertices: `0` is `u`,
`1` is `v`, `2, …, k + 1` are the common neighbours, `k + 2, …, 17` the other colour-`3`
neighbours of `u`, and `18, …, 33 - k` those of `v`. It pins the edge `0 1` to colour `2`, pins
both neighbourhoods to their templates, and removes colour `3` from the edges from each of `0`
and `1` to the colour-`3` neighbours of the other that are not common neighbours.

`enumMode1Models` lists the canonical models, those with

* `(iu, iv)` equal to `(0, 0)`, `(0, 1)` or `(1, 1)`;
* `au = listOfMask16 mask` for a mask with `k` set bits that is marked in `t16CanonBmp` (when
  `iu = 0`) or `u16CanonBmp` (when `iu = 1`);
* `av` starting with `0`, with distinct entries below `16`, with
  `tmplCol (iu == 1) au[i] au[j] = tmplCol (iv == 1) av[i] av[j]` for `j < i`, and
  lexicographically no larger than its image under each permutation in `t16Stab0` (when
  `iv = 0`) or `u16Stab0` (when `iv = 1`) (`enumAvForAu`, `isLexMinStab0`).

`exists_mode1_embedding` shows that every pair `u`, `v` as above gives a model in
`enumMode1Models` and an injective map of its `34 - k` vertices into `K_62` that satisfies
`initModelDom`, and `mode1_models_refuted` refutes every model of the list with the
certificates of `Cert0.lean`, …, `Cert5.lean`; these three theorems are private to
`ClassicalSchur.TriangleRamseyFour62`. The reduction uses the facts checked here: each listed
permutation is a colour-preserving automorphism of its template (`t16Auts_valid`,
`u16Auts_valid`); every 16-bit mask with `4` to `14` set bits is mapped by one of them to a mask
marked in the bitmap (`t16_orbits_complete`, `u16_orbits_complete`, read through the soundness
lemma for `checkOrbitsWalk` in `ClassicalSchur.TriangleRamseyFour62`); and each stabiliser list
contains the identity, consists of automorphisms that fix vertex `0`, and is closed under
composition (`stab0_valid_and_closed`). No Lean statement says that the automorphism lists are
complete or that a bitmap marks one mask per orbit, and the reduction does not need either.

## Shards and chunks

`Models.lean` defines `modelsShardN` (`N < 6`) as the concatenation of the chunks
`modelsShardN_cK`. The modules `CertN/PartJ.lean` check each chunk with `checkModelList`, and
`CertN.lean` proves `certsShardN_valid` for the shard. `enumMode1Models_eq_shards` proves
`enumMode1Models = modelsShard0 ++ … ++ modelsShard5` by kernel evaluation of
`enumMode1Models`, so the emitted chunks are not trusted: chunks that differ from the list
computed in Lean make that proof fail.

## Encodings

* A packed permutation of `Fin 16` is a natural number whose hexadecimal digit `i`
  (`permAt p i`) is the image of `i`.
* A complete `Tree11` of depth 11 stores a bitmap of `2 ^ 16` bits as `2048` words of `32` bits
  (`isCanonMask`). A complete `WitTree11` of depth 11 stores one byte for each 16-bit mask
  (`witLeafByte`).
)DOC";
        check_doc(module_doc);
        out << "/-\nCopyright (c) 2026 Adam McKenna. All rights reserved.\n"
            << "Released under Apache 2.0 license as described in the file LICENSE.\n"
            << "Authors: Adam McKenna\n-/\n"
            << "import ClassicalSchur.TriangleRamseyFour62.Base\n"
            << "import ClassicalSchur.TriangleRamseyFour62.Models\n\n"
            << "/-!\n# Automorphism orbit tables and canonical Mode-1 model enumeration for `R_4(3) ≤ 62`\n"
            << module_doc << "-/\n\n"
            << "namespace ClassicalSchur.TriangleRamseyFour62\n\n"
            << "open ClassicalSchur.Clebsch16\n\n";
        pub(R"D(A binary tree with a natural number at each leaf. A complete tree of depth 11 stores a bitmap of
`2 ^ 16` bits as `2048` words of `32` bits: the leaf of word `i < 2048` is reached from the root
by going right at depth `j` when bit `10 - j` of `i` is set and left when it is clear
(`lookupTree11`), and bit `b` of that word is bit `32 * i + b` of the bitmap (`isCanonMask`).)D",
            "inductive Tree11 where\n");
        ctor("A leaf holding the word `w`.", "  | leaf (w : ℕ) : Tree11\n");
        ctor("An inner node with left subtree `l` and right subtree `r`.",
             "  | node (l r : Tree11) : Tree11\n\n");
        pub(R"D(`lookupTree11 t bit idx` is the word at the leaf of `t` reached from the root by going to the
right subtree when bit `bit` of `idx` is set and to the left subtree otherwise, with `bit`
replaced by `bit - 1` (truncated at `0`) at each step.)D",
            "@[inline] def lookupTree11 : Tree11 → ℕ → ℕ → ℕ\n");
        out << "  | .leaf w, _, _ => w\n"
            << "  | .node l r, bit, idx =>\n"
            << "    if kTestBit idx bit then lookupTree11 r (bit - 1) idx\n"
            << "    else lookupTree11 l (bit - 1) idx\n\n";
        pub(R"D(Bit `mask % 32` (`kAnd mask 31`) of the word `lookupTree11 bmp 10 (mask / 32)` (`kShr mask 5`).
For a complete depth-11 tree `bmp` and `mask < 2 ^ 16`, this is bit `mask` of the bitmap that
`bmp` stores: whether `bmp` marks `mask`.)D",
            "@[inline] def isCanonMask (bmp : Tree11) (mask : ℕ) : Bool :=\n");
        out << "  kTestBit (lookupTree11 bmp 10 (kShr mask 5)) (kAnd mask 31)\n\n";
        pub(R"D(A binary tree whose leaves hold `32` bytes each. A complete tree of depth 11 stores one byte for
each 16-bit mask: the byte of `mask` is byte `mask % 32` of the leaf of index `mask / 32`, with
leaves indexed as in `Tree11` (`checkOrbitsWalk`).)D",
            "inductive WitTree11 where\n");
        ctor("A leaf whose `32` bytes are all `0`.", "  | leaf0 : WitTree11\n");
        ctor("A leaf whose byte `b < 32` is `witLeafByte w0 w1 w2 w3 w4 w5 w6 w7 b`.",
             "  | leaf (w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : WitTree11\n");
        ctor("An inner node with left subtree `l` and right subtree `r`.",
             "  | node (l r : WitTree11) : WitTree11\n\n");
        pub(R"D(Byte `b % 4` (bits `8 * (b % 4)` to `8 * (b % 4) + 7`) of the word among `w0`, …, `w7` with
index `b / 4`, where every index `b / 4 ≥ 7` selects `w7`. For `b < 32` this is byte `b` of the
words `w0`, …, `w7` read in order, least significant byte first.)D",
            "@[inline] def witLeafByte (w0 w1 w2 w3 w4 w5 w6 w7 b : ℕ) : ℕ :=\n");
        out << "  let w := match b / 4 with\n"
            << "    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3\n"
            << "    | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7\n"
            << "  (w / (2 ^ (8 * (b % 4)))) % 256\n\n";
        pub(R"D(Hexadecimal digit `i` of `p`, `(p / 2 ^ (4 * i)) % 16`. A packed permutation of `Fin 16` stores
the image of `i` in this digit.)D",
            "@[inline] def permAt (p : ℕ) (i : ℕ) : ℕ := (p / (2 ^ (4 * i))) % 16\n\n");
        pub(R"D(The packed word whose digit `i < 16` is `permAt p1 (permAt p2 i)`: the permutation that applies
`p2` first and then `p1`.)D",
            "def compPackedPerm (p1 p2 : ℕ) : ℕ :=\n");
        out << "  (List.range 16).foldl (fun acc i => kOr acc (kShl (permAt p1 (permAt p2 i)) (4 * i))) 0\n\n";
        pub(R"D(The image of the 16-bit mask `mask` under the packed permutation `p`: the mask with bit
`permAt p b` set for each `b < 16` with bit `b` of `mask` set.)D",
            "def applyPackedPermMask (p mask : ℕ) : ℕ :=\n");
        out << "  let rec "
            << aux_doc("Sets bit `permAt p j` in `acc` for the set bits `j ∈ [b, b + rem)` of `mask`.")
            << "\n    loop (b rem acc : ℕ) : ℕ :=\n"
            << "    match rem with\n"
            << "    | 0 => acc\n"
            << "    | r + 1 =>\n"
            << "      let acc' := if kTestBit mask b then kOr acc (kShl 1 (permAt p b)) else acc\n"
            << "      loop (b + 1) r acc'\n"
            << "  loop 0 16 0\n\n";
        pub(R"D(Whether `p` is a packed colour-preserving automorphism of `clebschU16` (when `isU`) or
`clebschT16`: the digits `permAt p 0`, …, `permAt p 15` take every value below `16`, and
`tmplCol isU (permAt p i) (permAt p j) = tmplCol isU i j` for all `i ≠ j < 16`.)D",
            "def isValidPackedAut (isU : Bool) (p : ℕ) : Bool :=\n");
        out << "  let seen := (List.range 16).foldl (fun acc i => kOr acc (kShl 1 (permAt p i))) 0\n"
            << "  seen == 0xFFFF &&\n"
            << "  (List.range 16).all fun i =>\n"
            << "    (List.range 16).all fun j =>\n"
            << "      if i == j then true\n"
            << "      else tmplCol isU (permAt p i) (permAt p j) == tmplCol isU i j\n\n";

        pub("Packed colour-preserving automorphisms of `clebschT16` (`" +
                std::to_string(odata[0].packed_auts.size()) +
                "` entries, as the generator lists\nthem), read by `getPackedAut false`. "
                "`t16Auts_valid` checks that each entry is such an\nautomorphism; Lean does not "
                "check that the list is complete.",
            "def t16AutVec : Vec32 ℕ := ");
        emit_vec32_u64(out, odata[0].packed_auts, 0);
        out << "\n\n";

        for (int blk = 0; blk < 5; ++blk) {
            pub("Entries `" + std::to_string(blk * 32) + "` to `" + std::to_string(blk * 32 + 31) +
                    "` of the packed colour-preserving automorphisms of `clebschU16`\n(`" +
                    std::to_string(odata[1].packed_auts.size()) + "` entries, as the generator lists "
                    "them), read by `getPackedAut true`. `u16Auts_valid` checks\neach entry; Lean "
                    "does not check that the list is complete.",
                "def u16AutVec" + std::to_string(blk) + " : Vec32 ℕ := ");
            emit_vec32_u64(out, odata[1].packed_auts, blk * 32);
            out << "\n\n";
        }
        pub(R"D(Entry `idx` of the packed automorphism list of a template: `t16AutVec.get idx` when `isU` is
`false`; when `isU` is `true`, entry `idx % 32` of `u16AutVec0`, …, `u16AutVec4` selected by
`idx / 32`, with `u16AutVec4` for every `idx / 32 ≥ 4`.)D",
            "@[inline] def getPackedAut (isU : Bool) (idx : ℕ) : ℕ :=\n");
        out << "  if !isU then t16AutVec.get idx\n"
            << "  else match idx / 32 with\n"
            << "    | 0 => u16AutVec0.get (idx % 32)\n"
            << "    | 1 => u16AutVec1.get (idx % 32)\n"
            << "    | 2 => u16AutVec2.get (idx % 32)\n"
            << "    | 3 => u16AutVec3.get (idx % 32)\n"
            << "    | _ => u16AutVec4.get (idx % 32)\n\n";

        pub("Packed colour-preserving automorphisms of `clebschT16` that fix vertex `0` (`" +
                std::to_string(odata[0].packed_stab0.size()) + "` entries, as\n"
                "the generator lists them). `stab0_valid_and_closed false` checks that the list "
                "contains\n`idPackedPerm`, that each entry fixes `0` and is a colour-preserving "
                "automorphism, and that the\nlist is closed under `compPackedPerm`.",
            "def t16Stab0 : List ℕ := [");
        for (size_t i = 0; i < odata[0].packed_stab0.size(); ++i) {
            if (i) out << ", ";
            out << hex64(odata[0].packed_stab0[i]);
        }
        out << "]\n\n";

        pub("Packed colour-preserving automorphisms of `clebschU16` that fix vertex `0` (`" +
                std::to_string(odata[1].packed_stab0.size()) + "` entries, as\n"
                "the generator lists them). `stab0_valid_and_closed true` checks that the list "
                "contains\n`idPackedPerm`, that each entry fixes `0` and is a colour-preserving "
                "automorphism, and that the\nlist is closed under `compPackedPerm`.",
            "def u16Stab0 : List ℕ := [");
        for (size_t i = 0; i < odata[1].packed_stab0.size(); ++i) {
            if (i) out << ", ";
            out << hex64(odata[1].packed_stab0[i]);
        }
        out << "]\n\n";

        auto emit_octant_bmp = [&](const char* prefix, const char* full_name, const std::array<uint32_t, 2048>& bmp,
                                   const std::string& doc) {
            for (int q = 0; q < 8; ++q) {
                out << "private def " << prefix << q << " : Tree11 :=\n  ";
                emit_tree_bmp(out, bmp, 0, 8, q * 256);
                out << "\n\n";
            }
            pub(doc, std::string("def ") + full_name + " : Tree11 :=\n");
            out << "  .node (.node (.node " << prefix << "0 " << prefix << "1) (.node " << prefix << "2 " << prefix << "3))\n"
                << "        (.node (.node " << prefix << "4 " << prefix << "5) (.node " << prefix << "6 " << prefix << "7))\n\n";
        };

        auto emit_32slice_wit = [&](const char* prefix, const char* full_name, const std::array<std::array<uint8_t, 32>, 2048>& wit,
                                    const std::string& doc) {
            for (int s = 0; s < 32; ++s) {
                out << "private def " << prefix << s << " : WitTree11 :=\n  ";
                emit_tree_wit(out, wit, 0, 6, s * 64);
                out << "\n\n";
            }
            auto rec_node = [&](auto& self, int d, int off) -> void {
                if (d == 5) {
                    out << prefix << off;
                    return;
                }
                int half = 1 << (4 - d);
                out << "(.node ";
                self(self, d + 1, off);
                out << " ";
                self(self, d + 1, off + half);
                out << ")";
            };
            pub(doc, std::string("def ") + full_name + " : WitTree11 :=\n  ");
            rec_node(rec_node, 0, 0);
            out << "\n\n";
        };

        emit_octant_bmp("t16BmpOct", "t16CanonBmp", odata[0].bmp,
            R"D(Bitmap of the canonical masks for `clebschT16`, a complete depth-11 `Tree11` assembled from
eight private subtrees of depth 8. The generator marks each 16-bit mask with `4` to `14` set
bits that is the smallest of its images under the `32` automorphisms of `t16AutVec`; Lean does
not check this choice. `t16_orbits_complete` checks that every mask with `4` to `14` set bits is
mapped to a marked mask by some listed automorphism.)D");
        emit_octant_bmp("u16BmpOct", "u16CanonBmp", odata[1].bmp,
            R"D(Bitmap of the canonical masks for `clebschU16`, a complete depth-11 `Tree11` assembled from
eight private subtrees of depth 8. The generator marks each 16-bit mask with `4` to `14` set
bits that is the smallest of its images under the `160` automorphisms of `u16AutVec0`, …,
`u16AutVec4`; Lean does not check this choice. `u16_orbits_complete` checks that every mask
with `4` to `14` set bits is mapped to a marked mask by some listed automorphism.)D");
        emit_32slice_wit("t16WitSlice", "t16WitnessTree", odata[0].wit,
            R"D(Witness bytes for `t16_orbits_complete`, a complete depth-11 `WitTree11` assembled from `32`
private subtrees of depth 6. For a 16-bit mask with `4` to `14` set bits, its byte is an index
`aidx` such that `t16CanonBmp` marks `applyPackedPermMask (getPackedAut false aidx) mask` (the
generator stores the least such index); the bytes of the other masks are `0` and are not
checked.)D");
        emit_32slice_wit("u16WitSlice", "u16WitnessTree", odata[1].wit,
            R"D(Witness bytes for `u16_orbits_complete`, a complete depth-11 `WitTree11` assembled from `32`
private subtrees of depth 6. For a 16-bit mask with `4` to `14` set bits, its byte is an index
`aidx` such that `u16CanonBmp` marks `applyPackedPermMask (getPackedAut true aidx) mask` (the
generator stores the least such index); the bytes of the other masks are `0` and are not
checked.)D");

        pub(R"D(`(List.range 32).all (fun i => isValidPackedAut false (getPackedAut false i)) = true`: each
entry of `t16AutVec` is a packed colour-preserving automorphism of `clebschT16`.)D",
            "theorem t16Auts_valid : (List.range 32).all (fun i => isValidPackedAut false (getPackedAut false i)) = true := by\n");
        out << "  decide +kernel\n\n";
        pub(R"D(`(List.range 160).all (fun i => isValidPackedAut true (getPackedAut true i)) = true`: each
entry of `u16AutVec0`, …, `u16AutVec4` is a packed colour-preserving automorphism of
`clebschU16`.)D",
            "theorem u16Auts_valid : (List.range 160).all (fun i => isValidPackedAut true (getPackedAut true i)) = true := by\n");
        out << "  decide +kernel\n\n";
        pub("The identity permutation of `Fin 16` in packed form: digit `i` is `i` for `i < 16`.",
            "def idPackedPerm : ℕ := 0xfedcba9876543210\n\n");
        pub(R"D(For `st` the list `u16Stab0` (when `isU`) or `t16Stab0`: `idPackedPerm ∈ st`; every `p ∈ st`
has `permAt p 0 = 0` and `isValidPackedAut isU p = true`; and `compPackedPerm p1 p2 ∈ st` for all
`p1, p2 ∈ st`. The last two parts are stated as `List.all` checks.)D",
            "theorem stab0_valid_and_closed (isU : Bool) :\n");
        out << "    let st := if isU then u16Stab0 else t16Stab0\n"
            << "    (idPackedPerm ∈ st) ∧\n"
            << "    (st.all (fun p => permAt p 0 == 0 && isValidPackedAut isU p) = true) ∧\n"
            << "    (st.all (fun p1 => st.all (fun p2 => decide (compPackedPerm p1 p2 ∈ st))) = true) := by\n"
            << "  revert isU; decide +kernel\n\n";
        pub(R"D(Checks the `32` masks `mask = pref * 32 + b` (`kOr (kShl pref 5) b`), `b < 32`, of one witness
leaf with words `w0`, …, `w7`. A mask with `4 ≤ pop32 mask ≤ 14` passes when its witness byte
`aidx = witLeafByte w0 w1 w2 w3 w4 w5 w6 w7 b` satisfies `aidx < numAuts` and
`isCanonMask bmpRoot (applyPackedPermMask (getPackedAut isU aidx) mask) = true`; the other masks
pass unchecked. The result is `true` when all `32` masks pass.)D",
            "def checkOrbitsLeaf (isU : Bool) (bmpRoot : Tree11) (numAuts pref w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : Bool :=\n");
        out << "  let rec "
            << aux_doc("Checks the masks `pref * 32 + j`, `j ∈ [b, b + rem)`, as in `checkOrbitsLeaf`.")
            << "\n    loop (b rem : ℕ) : Bool :=\n"
            << "    match rem with\n"
            << "    | 0 => true\n"
            << "    | r + 1 =>\n"
            << "      let mask := kOr (kShl pref 5) b\n"
            << "      let pop := pop32 mask\n"
            << "      let ok :=\n"
            << "        if 4 <= pop && pop <= 14 then\n"
            << "          let aidx := witLeafByte w0 w1 w2 w3 w4 w5 w6 w7 b\n"
            << "          aidx < numAuts && isCanonMask bmpRoot (applyPackedPermMask (getPackedAut isU aidx) mask)\n"
            << "        else true\n"
            << "      ok && loop (b + 1) r\n"
            << "  loop 0 32\n\n";
        pub(R"D(`checkOrbitsWalk isU bmpRoot numAuts d pref wt` is `true` when `wt` is a complete tree of depth
`d` and `checkOrbitsLeaf isU bmpRoot numAuts` passes on each leaf (a `leaf0` with eight zero
words), where the leaf gets the prefix `pref` with bit `d - 1 - j` set for each depth `j` at
which its path goes right. A tree of another shape gives `false`. With `d = 11` and `pref = 0`
the leaf of index `i` gets the prefix `i`, so the check covers every 16-bit mask.)D",
            "def checkOrbitsWalk (isU : Bool) (bmpRoot : Tree11) (numAuts : ℕ) :\n");
        out << "    ℕ → ℕ → WitTree11 → Bool\n"
            << "  | 0, pref, .leaf0 => checkOrbitsLeaf isU bmpRoot numAuts pref 0 0 0 0 0 0 0 0\n"
            << "  | 0, pref, .leaf w0 w1 w2 w3 w4 w5 w6 w7 =>\n"
            << "    checkOrbitsLeaf isU bmpRoot numAuts pref w0 w1 w2 w3 w4 w5 w6 w7\n"
            << "  | d + 1, pref, .node wl wr =>\n"
            << "    checkOrbitsWalk isU bmpRoot numAuts d pref wl &&\n"
            << "    checkOrbitsWalk isU bmpRoot numAuts d (kOr pref (kShl 1 d)) wr\n"
            << "  | _, _, _ => false\n\n"
            << "private theorem checkOrbitsWalk_node {isU : Bool} {bmp : Tree11} {n d p : ℕ} {l r : WitTree11}\n"
            << "    (hl : checkOrbitsWalk isU bmp n d p l = true)\n"
            << "    (hr : checkOrbitsWalk isU bmp n d (kOr p (kShl 1 d)) r = true) :\n"
            << "    checkOrbitsWalk isU bmp n (d + 1) p (.node l r) = true := by\n"
            << "  unfold checkOrbitsWalk; rw [hl, hr]; rfl\n\n";

        auto emit_orbit_proof = [&](const char* thm_prefix, const char* full_thm, const char* isU_str,
                                    const char* bmp_name, int numAuts, const char* slice_prefix, const char* wit_name) {
            for (int s = 0; s < 32; ++s) {
                out << "private theorem " << thm_prefix << s << " :\n"
                    << "    checkOrbitsWalk " << isU_str << " " << bmp_name << " " << numAuts
                    << " 6 " << (s * 64) << " " << slice_prefix << s << " = true := by\n"
                    << "  decide +kernel\n\n";
            }
            auto rec_prf = [&](auto& self, int d, int off) -> void {
                if (d == 5) {
                    out << thm_prefix << off;
                    return;
                }
                int half = 1 << (4 - d);
                out << "(checkOrbitsWalk_node ";
                self(self, d + 1, off);
                out << " ";
                self(self, d + 1, off + half);
                out << ")";
            };
            const std::string na = std::to_string(numAuts);
            pub("`checkOrbitsWalk " + std::string(isU_str) + " " + bmp_name + " " + na + " 11 0 " +
                    wit_name + " = true`, assembled with the\n"
                    "private lemma `checkOrbitsWalk_node` from `32` private `decide +kernel` checks, "
                    "one per depth-6\nsubtree. The private soundness lemma for `checkOrbitsWalk` in "
                    "`ClassicalSchur.TriangleRamseyFour62`\nturns it into: for every "
                    "`mask < 2 ^ 16` with `4 ≤ pop32 mask ≤ 14` there is `aidx < " + na + "` with\n"
                    "`isCanonMask " + bmp_name + " (applyPackedPermMask (getPackedAut " + isU_str +
                    " aidx) mask) = true`.",
                std::string("theorem ") + full_thm + " : checkOrbitsWalk " + isU_str + " " + bmp_name +
                    " " + na + " 11 0 " + wit_name + " = true :=\n  ");
            rec_prf(rec_prf, 0, 0);
            out << "\n\n";
        };

        emit_orbit_proof("t16_orb_", "t16_orbits_complete", "false", "t16CanonBmp", 32, "t16WitSlice", "t16WitnessTree");
        emit_orbit_proof("u16_orb_", "u16_orbits_complete", "true", "u16CanonBmp", 160, "u16WitSlice", "u16WitnessTree");

        pub("The bit positions `b < 16` set in `mask`, in increasing order.",
            "def listOfMask16 (mask : ℕ) : List ℕ :=\n");
        out << "  (List.range 16).filter fun b => mask.testBit b\n\n";
        pub(R"D(The masks marked in the bitmap tree `bmp`, grouped by population. For a complete depth-11 tree,
entry `k` with `4 ≤ k ≤ 14` lists `listOfMask16 mask` for every `mask < 2 ^ 16` with `k` set bits
that `bmp` marks (`isCanonMask`), in increasing order of `mask`; marked masks with fewer than `4`
or more than `14` set bits are skipped, so the other entries are `[]`.)D",
            "def collectCanonMasksByPop (bmp : Tree11) : Vec16 (List (List ℕ)) :=\n");
        out << "  let rec "
            << aux_doc("Runs `loop` on the leaves of a tree of the given depth, in increasing leaf index.")
            << "\n    walk : ℕ → ℕ → Tree11 → Vec16 (List (List ℕ)) → Vec16 (List (List ℕ))\n"
            << "    | 0, pref, .leaf w, acc =>\n"
            << "      let rec "
            << aux_doc("For each set bit `j ∈ [b, b + rem)` of `w`, with `mask = pref * 32 + j`:\n"
                       "        prepends `listOfMask16 mask` to entry `pop32 mask` of `a` if "
                       "`4 ≤ pop32 mask ≤ 14`.")
            << "\n        loop (b rem : ℕ) (a : Vec16 (List (List ℕ))) : Vec16 (List (List ℕ)) :=\n"
            << "        match rem with\n"
            << "        | 0 => a\n"
            << "        | r + 1 =>\n"
            << "          let a' :=\n"
            << "            if kTestBit w b then\n"
            << "              let mask := kOr (kShl pref 5) b\n"
            << "              let pop := pop32 mask\n"
            << "              if 4 <= pop && pop <= 14 then\n"
            << "                a.set pop (listOfMask16 mask :: a.get pop)\n"
            << "              else a\n"
            << "            else a\n"
            << "          loop (b + 1) r a'\n"
            << "      loop 0 32 acc\n"
            << "    | d + 1, pref, .node l r, acc =>\n"
            << "      let acc1 := walk d pref l acc\n"
            << "      walk d (kOr pref (kShl 1 d)) r acc1\n"
            << "    | _, _, _, acc => acc\n"
            << "  let raw := walk 11 0 bmp (Vec16.replicate [])\n"
            << "  Vec16.ofFn fun i => (raw.get i.val).reverse\n\n";

        // `collectCanonMasksByPop` lists the canonical masks in increasing order, whereas
        // `odata[iu].reps[k]` is in order of first orbit discovery. The lists emitted below are
        // sorted, so that they are the lists `collectCanonMasksByPop` computes.
        std::array<std::array<std::vector<std::vector<int>>, 16>, 2> sorted_masks;
        for (int iu = 0; iu < 2; ++iu) {
            for (int mask = 0; mask < (1 << 16); ++mask) {
                if ((odata[iu].bmp[mask >> 5] >> (mask & 31)) & 1u) {
                    int pop = __builtin_popcount(mask);
                    if (4 <= pop && pop <= 14) {
                        std::vector<int> lst;
                        for (int b = 0; b < 16; ++b) if (mask & (1 << b)) lst.push_back(b);
                        sorted_masks[iu][pop].push_back(std::move(lst));
                    }
                }
            }
        }

        auto emit_canon_bypop = [&](int iu, const char* pop_pref, const char* vec_name,
                                    const char* bmp_name, const char* eq_thm) {
            for (int k = 4; k <= 14; ++k) {
                const auto& v = sorted_masks[iu][k];
                size_t nch = (v.size() + 31) / 32;
                if (nch == 0) nch = 1;
                for (size_t c = 0; c < nch; ++c) {
                    size_t cs = c * 32, ce = std::min(v.size(), cs + 32);
                    out << "private def " << pop_pref << k << "_c" << c << " : List (List ℕ) := [";
                    for (size_t i = cs; i < ce; ++i) {
                        if (i > cs) out << ", ";
                        out << emit_list_nat(v[i]);
                    }
                    out << "]\n\n";
                }
                out << "private def " << pop_pref << k << " : List (List ℕ) :=\n  ";
                for (size_t c = 0; c < nch; ++c) {
                    if (c) out << " ++ ";
                    out << pop_pref << k << "_c" << c;
                }
                out << "\n\n";
            }
            const std::string pp(pop_pref), bn(bmp_name);
            pub("Value of `collectCanonMasksByPop " + bn + "` (`" + eq_thm + "`): entries `4` to `14` "
                    "are\nthe private lists `" + pp + "4`, …, `" + pp + "14`, entry `k` holding the "
                    "masks with `k` set bits\nmarked in `" + bn + "` as `listOfMask16` lists in "
                    "increasing order; the other entries are\n`[]`.",
                std::string("def ") + vec_name + " : Vec16 (List (List ℕ)) :=\n");
            out << "  ⟨⟨⟨[], [], [], []⟩, ⟨" << pop_pref << "4, " << pop_pref << "5, " << pop_pref << "6, " << pop_pref << "7⟩,\n"
                << "    ⟨" << pop_pref << "8, " << pop_pref << "9, " << pop_pref << "10, " << pop_pref << "11⟩,\n"
                << "    ⟨" << pop_pref << "12, " << pop_pref << "13, " << pop_pref << "14, []⟩⟩⟩\n\n";
            pub("`collectCanonMasksByPop " + bn + " = " + vec_name + "`, by `decide +kernel`.",
                std::string("theorem ") + eq_thm + " : collectCanonMasksByPop " + bmp_name + " = " +
                    vec_name + " := by\n");
            out << "  decide +kernel\n\n";
            for (int k = 4; k <= 14; ++k) {
                out << "private theorem " << pop_pref << "get_" << k << " : "
                    << vec_name << ".get " << k << " = " << pop_pref << k << " := rfl\n";
            }
            out << "\n";
        };

        emit_canon_bypop(0, "t16Pop_", "t16CanonByPop", "t16CanonBmp", "t16CanonByPop_eq");
        emit_canon_bypop(1, "u16Pop_", "u16CanonByPop", "u16CanonBmp", "u16CanonByPop_eq");

        pub(R"D(Lexicographic order on lists of natural numbers: `lexLeList xs ys` is `true` when `xs` is a
prefix of `ys` or, at the first position where they differ, the entry of `xs` is the smaller.)D",
            "def lexLeList : List ℕ → List ℕ → Bool\n");
        out << "  | [], _ => true\n"
            << "  | _ :: _, [] => false\n"
            << "  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLeList as bs\n\n";
        pub(R"D(Whether `lexLeList av (av.map (permAt p))` holds for every `p` in `u16Stab0` (when `isU`) or
`t16Stab0`: `av` is lexicographically no larger than its image under each listed stabiliser
permutation.)D",
            "def isLexMinStab0 (isU : Bool) (av : List ℕ) : Bool :=\n");
        out << "  let st := if isU then u16Stab0 else t16Stab0\n"
            << "  st.all fun p => lexLeList av (av.map (permAt p))\n\n";
        pub(R"D(For `au = u0 :: urest`, the lists `av` of the length of `au` with first entry `0`, distinct
entries below `16`, `tmplCol (iu == 1) au[i] au[j] = tmplCol (iv == 1) av[i] av[j]` for all
`j < i`, and `isLexMinStab0 (iv == 1) av`, in lexicographic order; they are found by
backtracking over the values of each entry in increasing order. `enumAvForAu iu iv []` is `[]`.)D",
            "def enumAvForAu (iu iv : ℕ) (au : List ℕ) : List (List ℕ) :=\n");
        out << "  match au with\n"
            << "  | [] => []\n"
            << "  | u0 :: urest =>\n"
            << "    let rec "
            << aux_doc("Lists the completions of the partial lists `placedU`, `placedV` (newest first) over\n"
                       "      `remAu`, with values outside `usedMask`, as described for `enumAvForAu`.")
            << "\n      bt (remAu : List ℕ) (placedU placedV : List ℕ) (usedMask : ℕ) : List (List ℕ) :=\n"
            << "      match remAu with\n"
            << "      | [] =>\n"
            << "        let av := placedV.reverse\n"
            << "        if isLexMinStab0 (iv == 1) av then [av] else []\n"
            << "      | ux :: uxs =>\n"
            << "        (List.range 16).flatMap fun tv =>\n"
            << "          if tv == 0 || kTestBit usedMask tv then []\n"
            << "          else\n"
            << "            let ok := (placedU.zip placedV).all fun (pu, pv) =>\n"
            << "              tmplCol (iu == 1) ux pu == tmplCol (iv == 1) tv pv\n"
            << "            if ok then bt uxs (ux :: placedU) (tv :: placedV) (kOr usedMask (kShl 1 tv))\n"
            << "            else []\n"
            << "    bt urest [u0] [0] 1\n\n";
        pub(R"D(The canonical Mode-1 models: for `(iu, iv)` in `[(0, 0), (0, 1), (1, 1)]`, then `k` from `4` to
`14`, then `au` in entry `k` of `collectCanonMasksByPop` of `u16CanonBmp` (when `iu = 1`) or of
`t16CanonBmp` (otherwise), every `⟨k, iu, iv, au, av⟩` with `av ∈ enumAvForAu iu iv au`, in this
order. `enumMode1Models_eq_shards` proves it equal to `modelsShard0 ++ … ++ modelsShard5`.)D",
            "def enumMode1Models : List ModelSpec :=\n");
        out << "  let tMasks := collectCanonMasksByPop t16CanonBmp\n"
            << "  let uMasks := collectCanonMasksByPop u16CanonBmp\n"
            << "  [(0, 0), (0, 1), (1, 1)].flatMap fun (iu, iv) =>\n"
            << "    let byPop := if iu == 1 then uMasks else tMasks\n"
            << "    (List.range 11).flatMap fun dk =>\n"
            << "      let k := 4 + dk\n"
            << "      (byPop.get k).flatMap fun au =>\n"
            << "        (enumAvForAu iu iv au).map fun av => ⟨k, iu, iv, au, av⟩\n\n";

        // Per-(iu, iv, k, c) chunk enumeration lemmas and per-(iu, iv, k) slice lemmas.
        std::vector<std::string> enum_slice_thms;
        for (int iu = 0; iu < 2; ++iu) {
            const auto& Tu = ora.tmpls[iu];
            const char* pop_pref = (iu == 1) ? "u16Pop_" : "t16Pop_";
            for (int iv = iu; iv < 2; ++iv) {
                const auto& Tv = ora.tmpls[iv];
                for (int k = 4; k <= 14; ++k) {
                    const auto& v = sorted_masks[iu][k];
                    size_t nch = (v.size() + 31) / 32;
                    if (nch == 0) nch = 1;
                    std::vector<std::string> c_outs, c_thms;
                    for (size_t c = 0; c < nch; ++c) {
                        size_t cs = c * 32, ce = std::min(v.size(), cs + 32);
                        std::vector<Model> out_ms;
                        for (size_t mi = cs; mi < ce; ++mi) {
                            const auto& au = v[mi];
                            std::vector<int> av(k, 0); av[0] = 0;
                            // Same order as `enumAvForAu`.
                            auto bt = [&](auto& self, int idx, uint16_t uv) -> void {
                                if (idx == k) {
                                    bool is_min = true;
                                    for (const auto& beta : Tv.stab0_fixed) {
                                        for (int i = 0; i < k; ++i) {
                                            int bv = beta[av[i]];
                                            if (bv < av[i]) { is_min = false; break; }
                                            if (bv > av[i]) break;
                                        }
                                        if (!is_min) break;
                                    }
                                    if (is_min) out_ms.push_back({k, iu, iv, au, av});
                                    return;
                                }
                                for (int tv = 1; tv < 16; ++tv) if (!(uv & (1 << tv))) {
                                    bool ok = true;
                                    for (int pr = 0; pr < idx; ++pr)
                                        if (Tu.col[au[idx]][au[pr]] != Tv.col[tv][av[pr]]) { ok = false; break; }
                                    if (ok) { av[idx] = tv; self(self, idx + 1, uv | (1 << tv)); }
                                }
                            };
                            bt(bt, 1, 1);
                        }
                        std::string base = "enumOut_" + std::to_string(iu) + "_" + std::to_string(iv) + "_" + std::to_string(k) + "_" + std::to_string(c);
                        std::string thm = "enumChunk_" + std::to_string(iu) + "_" + std::to_string(iv) + "_" + std::to_string(k) + "_" + std::to_string(c);
                        out << "private def " << base << " : List ModelSpec := [\n";
                        for (size_t oi = 0; oi < out_ms.size(); ++oi) {
                            const auto& m = out_ms[oi];
                            out << "  ⟨" << m.k << ", " << m.iu << ", " << m.iv << ", "
                                << emit_list_nat(m.au) << ", " << emit_list_nat(m.av) << "⟩";
                            if (oi + 1 < out_ms.size()) out << ",";
                            out << "\n";
                        }
                        out << "]\n\n"
                            << "private theorem " << thm << " :\n"
                            << "    (" << pop_pref << k << "_c" << c << ".flatMap fun au =>\n"
                            << "      (enumAvForAu " << iu << " " << iv << " au).map fun av => ⟨" << k << ", " << iu << ", " << iv << ", au, av⟩) = " << base << " := by\n"
                            << "  decide +kernel\n\n";
                        c_outs.push_back(base);
                        c_thms.push_back(thm);
                    }
                    std::string sthm = "enumSlice_" + std::to_string(iu) + "_" + std::to_string(iv) + "_" + std::to_string(k);
                    out << "private theorem " << sthm << " :\n"
                        << "    (" << pop_pref << k << ".flatMap fun au =>\n"
                        << "      (enumAvForAu " << iu << " " << iv << " au).map fun av => ⟨" << k << ", " << iu << ", " << iv << ", au, av⟩) =\n    ";
                    for (size_t c = 0; c < nch; ++c) {
                        if (c) out << " ++ ";
                        out << c_outs[c];
                    }
                    out << " := by\n";
                    if (nch == 1) {
                        out << "  exact " << c_thms[0] << "\n\n";
                    } else {
                        out << "  dsimp only [" << pop_pref << k << "]\n"
                            << "  simp only [List.flatMap_append]\n"
                            << "  rw [";
                        for (size_t c = 0; c < nch; ++c) {
                            if (c) out << ", ";
                            out << c_thms[c];
                        }
                        out << "]\n\n";
                    }
                    enum_slice_thms.push_back(sthm);
                }
            }
        }

        out << "private theorem range11_eq : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl\n"
            << "private theorem ite_0_eq (a b : Vec16 (List (List ℕ))) : (if (0 : ℕ) == 1 then a else b) = b := rfl\n"
            << "private theorem ite_1_eq (a b : Vec16 (List (List ℕ))) : (if (1 : ℕ) == 1 then a else b) = a := rfl\n";
        for (int dk = 0; dk < 11; ++dk) {
            out << "private theorem add4_" << dk << " : 4 + " << dk << " = " << (4 + dk) << " := rfl\n";
        }
        out << "\n";
        pub(R"D(`enumMode1Models = modelsShard0 ++ … ++ modelsShard5`. The proof computes each `(iu, iv, k)`
slice of `enumMode1Models` by `decide +kernel`, in pieces of at most `32` masks `au`, as private
explicit lists, and checks by `decide +kernel` that their concatenation is the concatenation of
the shards; the emitted shard and chunk lists are therefore checked, not trusted.)D",
            "theorem enumMode1Models_eq_shards :\n");
        out << "    enumMode1Models =\n"
            << "      modelsShard0 ++ modelsShard1 ++ modelsShard2 ++\n"
            << "      modelsShard3 ++ modelsShard4 ++ modelsShard5 := by\n"
            << "  unfold enumMode1Models\n"
            << "  rw [t16CanonByPop_eq, u16CanonByPop_eq, range11_eq]\n"
            << "  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,\n"
            << "    ite_0_eq, ite_1_eq,\n"
            << "    add4_0, add4_1, add4_2, add4_3, add4_4, add4_5, add4_6, add4_7, add4_8, add4_9, add4_10,\n"
            << "    t16Pop_get_4, t16Pop_get_5, t16Pop_get_6, t16Pop_get_7, t16Pop_get_8, t16Pop_get_9,\n"
            << "    t16Pop_get_10, t16Pop_get_11, t16Pop_get_12, t16Pop_get_13, t16Pop_get_14,\n"
            << "    u16Pop_get_4, u16Pop_get_5, u16Pop_get_6, u16Pop_get_7, u16Pop_get_8, u16Pop_get_9,\n"
            << "    u16Pop_get_10, u16Pop_get_11, u16Pop_get_12, u16Pop_get_13, u16Pop_get_14]\n"
            << "  rw [";
        for (size_t i = 0; i < enum_slice_thms.size(); ++i) {
            if (i) out << ", ";
            if (i % 6 == 0) out << "\n      ";
            out << enum_slice_thms[i];
        }
        out << "]\n"
            << "  decide +kernel\n\n"
            << "end ClassicalSchur.TriangleRamseyFour62\n";
        std::printf("OrbitTables.lean: docstrings on %zu public declarations, "
                    "%zu let rec helpers and %zu constructors\n",
                    n_pub_docs, n_aux_docs, n_ctor_docs);
    }

    const std::string copyright =
        "/-\nCopyright (c) 2026 Adam McKenna. All rights reserved.\n"
        "Released under Apache 2.0 license as described in the file LICENSE.\n"
        "Authors: Adam McKenna\n-/\n";
    auto no_delims = [](const std::string& text) {
        if (text.find("-/") != std::string::npos || text.find("/-") != std::string::npos) {
            std::fprintf(stderr, "emit_fkr62: comment delimiter in docstring: %s\n", text.c_str());
            std::exit(1);
        }
    };
    auto entries = [](size_t first, size_t last_excl) {
        const size_t n = last_excl - first;
        if (n == 1) return "entry `" + std::to_string(first) + "` of `enumMode1Models` (`1` model)";
        return "entries `" + std::to_string(first) + "` to `" + std::to_string(last_excl - 1) +
               "` of `enumMode1Models` (`" + std::to_string(n) + "` models)";
    };
    auto emit_model = [&](std::ostream& out, size_t i) {
        const auto& m = models[i];
        out << "  ⟨" << m.k << ", " << m.iu << ", " << m.iv << ", "
            << emit_list_nat(m.au) << ", " << emit_list_nat(m.av) << "⟩";
    };
    auto part_file = [](int s, size_t pj) {
        return "Cert" + std::to_string(s) + "/Part" + std::to_string(pj) + ".lean";
    };

    // Emit Models.lean
    {
        std::ofstream out(dir + "/Models.lean");
        size_t n_docs = 0;
        auto pub = [&](const std::string& doc, const std::string& header) {
            no_delims(doc);
            out << "/-- " << doc << " -/\n" << header;
            ++n_docs;
        };
        const std::string gl = std::to_string(GROUP_MODEL_LIMIT);
        out << copyright
            << "import ClassicalSchur.TriangleRamseyFour62.Checker\n\n"
            << "/-!\n# The Mode-1 models of `R_4(3) ≤ 62`: shards, chunks and groups\n\n"
            << "This module is written by `emit_fkr62.cpp`. It lists "
               "the\n`" << models.size() << "` canonical Mode-1 models (`ModelSpec`) of the proof of "
               "`R_4(3) ≤ 62` as six shards\n`modelsShardN`, each the concatenation of chunks "
               "`modelsShardN_cK`; a chunk of more than `" << gl << "`\nmodels is the concatenation "
               "of groups `modelsShardN_cK_gJ` of at most `" << gl << "` models.\n"
               "`enumMode1Models_eq_shards` in `ClassicalSchur.TriangleRamseyFour62.OrbitTables` "
               "proves that the\nlist `enumMode1Models` computed in Lean is the concatenation of "
               "the shards, so these lists are\nchecked, not trusted. Each chunk is refuted by the "
               "theorem `certsShardN_cK_ok` of a module\n`CertN/PartJ.lean`, with one `decide "
               "+kernel` theorem per group. This module imports only\n"
               "`ClassicalSchur.TriangleRamseyFour62.Checker`, which imports only core Lean.\n-/\n\n"
            << "namespace ClassicalSchur.TriangleRamseyFour62\n\n";
        for (int s = 0; s < 6; ++s) {
            const auto& chs = shard_chunks[s];
            const std::string sn = std::to_string(s);
            for (size_t c = 0; c < chs.size(); ++c) {
                const std::string cn = std::to_string(c);
                const std::string chunk = "modelsShard" + sn + "_c" + cn;
                const std::string checked_by =
                    "The theorem `certsShard" + sn + "_c" + cn + "_ok` in `" +
                    part_file(s, part_of_chunk[s][c]) + "` checks it with `checkModelList`.";
                const auto gs = model_groups(chs[c].first, chs[c].second);
                if (gs.size() == 1) {
                    pub("Chunk `" + cn + "` of `modelsShard" + sn + "`: " +
                            entries(chs[c].first, chs[c].second) + ".\n" + checked_by,
                        "def " + chunk + " : List ModelSpec := [\n");
                    for (size_t i = chs[c].first; i < chs[c].second; ++i) {
                        emit_model(out, i);
                        out << (i + 1 < chs[c].second ? ",\n" : "\n");
                    }
                    out << "]\n\n";
                    continue;
                }
                for (size_t g = 0; g < gs.size(); ++g) {
                    pub("Group `" + std::to_string(g) + "` of `" + chunk + "`: " +
                            entries(gs[g].first, gs[g].second) + ".",
                        "def " + chunk + "_g" + std::to_string(g) + " : List ModelSpec := [\n");
                    for (size_t i = gs[g].first; i < gs[g].second; ++i) {
                        emit_model(out, i);
                        out << (i + 1 < gs[g].second ? ",\n" : "\n");
                    }
                    out << "]\n\n";
                }
                pub("Chunk `" + cn + "` of `modelsShard" + sn + "`: " +
                        entries(chs[c].first, chs[c].second) + ", in the `" +
                        std::to_string(gs.size()) + "` groups `" + chunk + "_g0 ++ … ++ " + chunk +
                        "_g" + std::to_string(gs.size() - 1) + "`.\n" + checked_by,
                    "def " + chunk + " : List ModelSpec :=\n  ");
                for (size_t g = 0; g < gs.size(); ++g) {
                    if (g) out << " ++ ";
                    out << chunk << "_g" << g;
                }
                out << "\n\n";
            }
            const std::string concat = chs.size() == 1
                ? "the chunk `modelsShard" + sn + "_c0`"
                : "the `" + std::to_string(chs.size()) + "` chunks `modelsShard" + sn +
                      "_c0 ++ … ++ modelsShard" + sn + "_c" + std::to_string(chs.size() - 1) + "`";
            pub("Shard `" + sn + "` of the model list: " + entries(bounds[s], bounds[s + 1]) +
                    ",\nin " + concat + "; `certsShard" + sn + "_valid` in\n`Cert" + sn +
                    ".lean` proves `∃ ts, checkModelList modelsShard" + sn + " ts = true`.",
                "def modelsShard" + sn + " : List ModelSpec :=\n  ");
            for (size_t c = 0; c < chs.size(); ++c) {
                if (c) out << " ++ ";
                out << "modelsShard" << s << "_c" << c;
            }
            out << "\n\n";
        }
        out << "end ClassicalSchur.TriangleRamseyFour62\n";
        std::printf("Models.lean: docstrings on %zu public declarations\n", n_docs);
    }

    // Emit CertN/PartJ.lean and CertN.lean
    for (int s = 0; s < 6; ++s) {
        const auto& chs = shard_chunks[s];
        const auto& parts = shard_parts[s];
        const std::string sn = std::to_string(s);
        std::filesystem::create_directories(dir + "/Cert" + sn);
        size_t n_group_thms = 0;
        for (size_t pj = 0; pj < parts.size(); ++pj) {
            std::ofstream out(dir + "/" + part_file(s, pj));
            size_t pm = 0;
            uint64_t pnodes = 0;
            for (size_t c = parts[pj].first; c < parts[pj].second; ++c)
                for (size_t i = chs[c].first; i < chs[c].second; ++i) {
                    ++pm;
                    pnodes += all_pools[i].size();
                }
            const std::string chunk_range =
                parts[pj].second == parts[pj].first + 1
                    ? "chunk " + std::to_string(parts[pj].first)
                    : "chunks " + std::to_string(parts[pj].first) + " to " +
                          std::to_string(parts[pj].second - 1);
            out << copyright
                << "import ClassicalSchur.TriangleRamseyFour62.Models\n"
                << "import ClassicalSchur.TriangleRamseyFour62.Split\n\n"
                << "/-!\n# Mode-1 refutation certificates, shard " << s << ", part " << pj << " ("
                << chunk_range << ", " << pm << " models, " << pnodes << " `HTree` nodes)\n\n"
                << "Each theorem `certsShard" << s << "_cK_ok` checks the models of `modelsShard" << s
                << "_cK` with `checkModelList`.\n"
                << "A `decide +kernel` proof here checks at most " << GROUP_MODEL_LIMIT
                << " models (one chunk, or one group\n`modelsShard" << s << "_cK_gJ` of a chunk) and at most "
                << NODE_LIMIT << " `HTree` nodes.\n"
                << "The tree of a model with more than " << NODE_LIMIT << " nodes is checked in pieces "
                << "(`ClassicalSchur.TriangleRamseyFour62.Split`):\n"
                << "for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` "
                << "the hole list, `…_Gp` the\n"
                << "`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the "
                << "grafted subtree by `checkHTree`.\n"
                << "The imports `Models` and `Split` import only `Checker`, which imports only core Lean.\n"
                << "-/\n\n"
                << "namespace ClassicalSchur.TriangleRamseyFour62\n\n";
            for (size_t c = parts[pj].first; c < parts[pj].second; ++c) {
                const std::string chunk_thm = "certsShard" + sn + "_c" + std::to_string(c) + "_ok";
                const std::string chunk_models = "modelsShard" + sn + "_c" + std::to_string(c);
                const std::string chunk_doc =
                    "/-- Every model of `" + chunk_models + "` is refuted: some list of trees is "
                    "accepted by\n`checkModelList`. -/\n";
                const size_t i0 = chs[c].first;
                if (chs[c].second == i0 + 1 && is_split[i0]) {
                    const SplitTree& st = split_trees[i0];
                    const auto& pool = all_pools[i0];
                    const std::string pre = "certsShard" + sn + "_c" + std::to_string(c) + "_";
                    auto name = [&](const char* kind, int p) { return pre + kind + std::to_string(p); };
                    auto holes_ok = [&](int p) {
                        const auto& hs = st.holes[p];
                        if (hs.empty()) return std::string("trivial");
                        std::string r = "⟨";
                        for (int h : hs) r += name("ok", st.piece_of[h]) + ", ";
                        return r + "trivial⟩";
                    };
                    for (int p = (int)st.roots.size() - 1; p >= 0; --p) {
                        const int r = st.roots[p];
                        if (p > 0) {
                            out << "private def " << name("D", p) << " : Dom4 :=\n  ";
                            emit_dom4(out, st.dom_at[r]);
                            out << "\n\n";
                        }
                        out << "private def " << name("T", p) << " : HTree :=\n  ";
                        std::vector<int> written;
                        HoleCtx hc{&st.cut, r, &written};
                        emit_htree(out, pool, r, &hc);
                        assert(written == st.holes[p]);
                        out << "\n\n";
                        out << "private def " << name("H", p) << " : List (Dom4 × HTree) :=\n  [";
                        for (size_t j = 0; j < st.holes[p].size(); ++j) {
                            int q = st.piece_of[st.holes[p][j]];
                            if (j) out << ",\n   ";
                            out << "(" << name("D", q) << ", graft " << name("H", q) << " "
                                << name("T", q) << ")";
                        }
                        out << "]\n\n";
                        out << "private theorem " << name("G", p) << " :\n    checkHTreeG " << name("H", p);
                        if (p > 0) {
                            out << " " << name("D", p);
                        } else {
                            const auto& m = models[i0];
                            out << "\n      (initModelDomK ⟨" << m.k << ", " << m.iu << ", " << m.iv << ", "
                                << emit_list_nat(m.au) << ", " << emit_list_nat(m.av) << "⟩)";
                        }
                        out << " " << name("T", p) << " = true := by\n  decide +kernel\n\n";
                        if (p > 0) {
                            out << "private theorem " << name("ok", p) << " :\n    checkHTree "
                                << name("D", p) << " (graft " << name("H", p) << " " << name("T", p)
                                << ") = true :=\n  checkHTreeG_graft (holes := " << name("H", p) << ") "
                                << holes_ok(p) << " _ _ " << name("G", p) << "\n\n";
                        }
                    }
                    out << chunk_doc << "theorem " << chunk_thm << " :\n"
                        << "    ∃ ts, checkModelList " << chunk_models << " ts = true :=\n"
                        << "  ⟨[graft " << name("H", 0) << " " << name("T", 0) << "],\n"
                        << "    checkModelList_singleton_graft (holes := " << name("H", 0)
                        << ") (top := " << name("T", 0) << ") " << name("G", 0) << "\n      "
                        << holes_ok(0) << "⟩\n\n";
                    continue;
                }
                uint64_t cnodes = 0;
                for (size_t i = chs[c].first; i < chs[c].second; ++i) cnodes += all_pools[i].size();
                assert(cnodes <= NODE_LIMIT && chs[c].second - chs[c].first <= MODEL_LIMIT);
                auto emit_trees = [&](size_t first, size_t last) {
                    out << "  ⟨[\n";
                    for (size_t i = first; i < last; ++i) {
                        out << "    ";
                        emit_htree(out, all_pools[i], all_roots[i]);
                        if (i + 1 < last) out << ",";
                        out << "\n";
                    }
                    out << "  ], by decide +kernel⟩\n\n";
                };
                const auto gs = model_groups(chs[c].first, chs[c].second);
                if (gs.size() == 1) {
                    out << chunk_doc << "theorem " << chunk_thm << " :\n"
                        << "    ∃ ts, checkModelList " << chunk_models << " ts = true :=\n";
                    emit_trees(chs[c].first, chs[c].second);
                    ++n_group_thms;
                    continue;
                }
                for (size_t g = 0; g < gs.size(); ++g) {
                    out << "private theorem " << chunk_thm.substr(0, chunk_thm.size() - 3) << "_g" << g
                        << "_ok :\n    ∃ ts, checkModelList " << chunk_models << "_g" << g
                        << " ts = true :=\n";
                    emit_trees(gs[g].first, gs[g].second);
                    ++n_group_thms;
                }
                out << chunk_doc << "theorem " << chunk_thm << " :\n"
                    << "    ∃ ts, checkModelList " << chunk_models << " ts = true :=\n  ";
                for (size_t g = 1; g < gs.size(); ++g) out << "checkModelList_exists_append (";
                const std::string gpre = chunk_thm.substr(0, chunk_thm.size() - 3);
                out << gpre << "_g0_ok";
                for (size_t g = 1; g < gs.size(); ++g) out << ") " << gpre << "_g" << g << "_ok";
                out << "\n\n";
            }
            out << "end ClassicalSchur.TriangleRamseyFour62\n";
        }

        std::ofstream out(dir + "/Cert" + sn + ".lean");
        uint64_t shard_nodes = 0;
        for (size_t i = bounds[s]; i < bounds[s + 1]; ++i) shard_nodes += all_pools[i].size();
        out << copyright;
        for (size_t pj = 0; pj < parts.size(); ++pj)
            out << "import ClassicalSchur.TriangleRamseyFour62.Cert" << s << ".Part" << pj << "\n";
        out << "\n/-!\n# Mode-1 refutation certificates, shard " << s << " ("
            << (bounds[s + 1] - bounds[s]) << " models, " << shard_nodes << " `HTree` nodes)\n\n"
            << "`certsShard" << s << "_valid` combines the theorems `certsShard" << s
            << "_cK_ok` of the " << parts.size() << " modules\n`Cert" << s << "/Part0.lean`, …, `Cert"
            << s << "/Part" << (parts.size() - 1) << ".lean`, one for each chunk `modelsShard" << s
            << "_cK`.\n-/\n\n"
            << "namespace ClassicalSchur.TriangleRamseyFour62\n\n";
        out << "/-- Every model of `modelsShard" << s << "` is refuted: some list of trees is accepted "
            << "by `checkModelList`. -/\n";
        out << "theorem certsShard" << s << "_valid :\n"
            << "    ∃ ts, checkModelList modelsShard" << s << " ts = true :=\n  ";
        for (size_t c = 1; c < chs.size(); ++c) {
            out << "checkModelList_exists_append (";
        }
        out << "certsShard" << s << "_c0_ok";
        for (size_t c = 1; c < chs.size(); ++c) {
            out << ") certsShard" << s << "_c" << c << "_ok";
        }
        out << "\n\nend ClassicalSchur.TriangleRamseyFour62\n";
        std::printf("  Shard %d: models [%zu, %zu) (%zu models, %zu chunks, %zu parts, %zu group "
                    "theorems, %llu AST nodes)\n",
                    s, bounds[s], bounds[s + 1], bounds[s + 1] - bounds[s], chs.size(), parts.size(),
                    n_group_thms, (unsigned long long)shard_nodes);
    }
    return 0;
}

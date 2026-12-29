"""Draw every figure of the paper as a vector PDF in figures/.

usage: figures.py [NAME ...]      (needs matplotlib, numpy and scipy; default: all figures)
Inputs: data/, landscape.json and align.json (written by landscape.py and align.py).
"""
import json
import subprocess
import sys
from math import gcd

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.collections import PatchCollection
from matplotlib.colors import LogNorm, LinearSegmentedColormap
from matplotlib.patches import Arc, FancyArrowPatch, Rectangle
from scipy.optimize import linear_sum_assignment

from tables import common_pattern, family_names
from words import DATA, HERE, canonical, dilate, load, modular_sums, proper_prefix, splits, violations

INK, SOFT, FAINT, PAPER = "#191919", "#666666", "#d9d9d9", "#ffffff"
HUES = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17"]
RAMP = ["#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]
WIDTH = 6.5
OUT = HERE / "figures"


def style():
    for face in ("Regular", "Bold", "Italic"):
        path = subprocess.run(["kpsewhich", f"LibertinusSans-{face}.otf"],
                              capture_output=True, text=True, check=True).stdout.strip()
        font_manager.fontManager.addfont(path)
    plt.rcParams.update({
        "font.family": "Libertinus Sans", "font.size": 8.5, "text.color": INK,
        "axes.edgecolor": SOFT, "axes.labelcolor": INK, "axes.linewidth": 0.6,
        "axes.spines.top": False, "axes.spines.right": False,
        "xtick.color": SOFT, "ytick.color": SOFT, "xtick.labelcolor": INK, "ytick.labelcolor": INK,
        "xtick.major.width": 0.6, "ytick.major.width": 0.6, "xtick.major.size": 3,
        "ytick.major.size": 3, "xtick.labelsize": 8, "ytick.labelsize": 8,
        "mathtext.fontset": "custom", "mathtext.rm": "Libertinus Sans",
        "mathtext.it": "Libertinus Sans:italic", "pdf.fonttype": 3,
    })


def save(fig, name):
    fig.savefig(OUT / f"{name}.pdf", metadata={"CreationDate": None})
    plt.close(fig)


def by_depth(c, m):
    """Rename the colours 1..6 from the outermost to the innermost class."""
    n = len(c) - 1
    depth = {a: np.mean([min(x, m - x) for x in range(1, n + 1) if c[x] == a]) for a in set(c[1:])}
    rank = {a: k + 1 for k, a in enumerate(sorted(depth, key=depth.get))}
    return (0,) + tuple(rank[a] for a in c[1:])


def runs(c):
    start = 1
    for i in range(2, len(c) + 1):
        if i == len(c) or c[i] != c[start]:
            yield start, i - start, c[start]
            start = i


def lanes(ax, c, m, tick=0.8):
    """One lane per colour 1..6, positions measured from m/2; ticks mark the split pairs."""
    for a in range(1, 7):
        ax.add_patch(Rectangle((-m / 2 + .5, a - .5), m - 1, 1, fc="#f6f6f6" if a % 2 else PAPER, ec="none"))
        bars = [Rectangle((s - .5 - m / 2, k - .42), w, .84) for s, w, k in runs(c) if k == a]
        ax.add_collection(PatchCollection(bars, facecolor=HUES[a - 1], edgecolor="none"))
    ends = [z for x in splits(c, m) for z in (x, m - x)]
    ax.vlines([z - m / 2 for z in ends], 6.75, 6.75 + tick, color=INK, lw=0.7)
    ax.set_xlim(-274, 274)
    ax.set_ylim(7.9, 0.3)
    ax.set_yticks([])
    for side in ("left", "bottom"):
        ax.spines[side].set_visible(False)
    ax.tick_params(axis="x", length=0)
    return len(ends) // 2


def records():
    """The record partitions, one lane per class, aligned at the mirror centre."""
    W = load()
    rows = [("fs536", 537, "536", "Fredricksen, Sweet", "2000"),
            ("czl537", 538, "537", "Chen, Zhu, Long", "October 2026"),
            ("mck538", 539, "538", "Theorem 1", "November 2026"),
            ("eser545", 546, "545", "Eşer", "December 2026"),
            ("goyal545", 546, "545", "Goyal", "December 2026")]
    fig, axes = plt.subplots(len(rows), 1, figsize=(WIDTH, 6.2), sharex=True)
    fig.subplots_adjust(left=0.185, right=0.995, top=0.995, bottom=0.055, hspace=0.12)
    for ax, (key, m, length, who, when) in zip(axes, rows):
        n = lanes(ax, by_depth(W[key], m), m)
        side = dict(transform=ax.transAxes, ha="right", va="center")
        ax.text(-0.012, 0.80, length, fontsize=15, **side)
        ax.text(-0.012, 0.56, who, **side)
        ax.text(-0.012, 0.40, when, color=SOFT, **side)
        ax.text(-0.012, 0.09, f"{n} split pair{'s' * (n != 1)}", **side)
    centre_axis(axes[-1])
    save(fig, "records")


def centre_axis(ax):
    ax.spines["bottom"].set_visible(True)
    ax.tick_params(axis="x", length=3)
    ax.set_xticks([-250, -150, -50, 0, 50, 150, 250],
                  ["−250", "−150", "−50", "centre", "50", "150", "250"])


def nested():
    """The three 545-words after a dilation that gathers one colour in the middle."""
    A = json.loads((HERE / "align.json").read_text())
    W = load()
    ref = tuple([0] + [int(a) for a in A["nested"]["stored"]["word"]])
    depth = by_depth(ref, 546)
    rename = {a: b for a, b in zip(ref[1:], depth[1:])}
    fig, axes = plt.subplots(3, 1, figsize=(WIDTH, 3.85), sharex=True)
    fig.subplots_adjust(left=0.185, right=0.995, top=0.995, bottom=0.085, hspace=0.12)
    for ax, (key, who) in zip(axes, (("eser545", "Eşer"), ("goyal545", "Goyal"), ("stored", "our search word"))):
        d = A["nested"][key]
        c = (0,) + tuple(rename[int(a)] for a in d["word"])
        n = lanes(ax, c, 546)
        assert c.index(6) == 158 and d["prefix"] == proper_prefix(c)
        ax.vlines(d["prefix"] + .5 - 273, .5, 6.5, color=INK, lw=1.1)
        side = dict(transform=ax.transAxes, ha="right", va="center")
        ax.text(-0.012, 0.80, who, fontsize=10.5, **side)
        ax.text(-0.012, 0.60, f"dilate by u = {A['nested_unit'][key]}", color=SOFT, **side)
        ax.text(-0.012, 0.42, f"proper to {d['prefix']}", **side)
        ax.text(-0.012, 0.09, f"{n} split pairs", **side)
        for z, ha, shift in ((158, "right", -4), (388, "left", 4)):
            ax.text(z - 273 + shift, 6.05, z, ha=ha, va="center", fontsize=7.5)
    centre_axis(axes[-1])
    save(fig, "nested")


def cells(ax, c, m, half, height, numbers=False, gap=0.0):
    """Folded view: x on the upper row, m - x on the lower row."""
    split = set(splits(c, m))
    for a in range(1, 7):
        boxes = []
        for x in range(1, half + 1):
            for y, z in ((0, x), (1, m - x)):
                if c[z] == a:
                    boxes.append(Rectangle((x - .5 + gap / 2, y * height + gap / 2), 1 - gap, height - gap))
        alpha = 1
        ax.add_collection(PatchCollection(boxes, facecolor=HUES[a - 1], edgecolor="none", alpha=alpha))
    return split


def page(tall):
    """A figure of panels that are placed in inches from the top edge, with its drawing helpers."""
    fig = plt.figure(figsize=(WIDTH, tall))

    def axes(left, down, width, x0, x1):
        """Axes from `down` inches below the top edge up to it, with the same scale in both directions."""
        ax = fig.add_axes([left, 1 - down / tall, width, down / tall])
        height = (x1 - x0) * down / (WIDTH * width)
        ax.set_xlim(x0, x1)
        ax.set_ylim(0, height)
        ax.axis("off")
        return ax

    def cell(ax, x, y, a, h=.8, pale=False, edge=None):
        ax.add_patch(Rectangle((x - .44, y), .88, h, fc=HUES[a - 1], ec="none", alpha=.35 if pale else 1))
        if edge:
            ax.add_patch(Rectangle((x - .44, y), .88, h, fill=False, ec=INK, zorder=4, lw=1.1 if edge == "wraps" else 1.8,
                                   ls=(0, (2.5, 1.8)) if edge == "wraps" else "-"))
        ax.text(x, y + h / 2, a, ha="center", va="center", fontsize=9, zorder=5,
                color=PAPER if a == 1 and not pale else INK)

    def title(down, letter, text, x=.012):
        y = 1 - down / tall
        fig.text(x, y, f"({letter})", fontweight="bold", fontsize=9.5, va="center")
        fig.text(x + .038, y, text, fontsize=9.5, va="center")

    return fig, axes, cell, title


def definitions():
    """The terms of the definition on one word of length 9 (M = 10): pairs, mirror, modular sum, dilate."""
    m, u = 10, 3
    c, mirror = (0, 1, 2, 2, 1, 3, 3, 2, 2, 3), (0, 1, 2, 2, 1, 3, 1, 2, 2, 1)
    d = dilate(c, u, m)
    assert splits(c, m) == [1, 4] and modular_sums(c, m) == [(6, 9)] and proper_prefix(c) == 9
    assert splits(mirror, m) == [] == modular_sums(mirror, m) and proper_prefix(mirror) == 9
    assert [i for i in range(1, m) if c[i] != mirror[i]] == [6, 9]
    assert (u * 2 % m, u * 3 % m, u * 5 % m) == (6, 9, 5) and d[2] == d[3] == d[5] == 3 and proper_prefix(d) == 4
    tall = 7.2
    fig, axes, cell, title = page(tall)

    # (a) and (b): the pairs {x, 10 - x} as arcs
    for left, word, letter, text in ((.0, c, "a", "Split and matched pairs"), (.51, mirror, "b", "A mirror: every pair is matched")):
        title(.12, letter, text, left + .012)
        ax = axes(left, 1.42, .49, -.05, 10.05)
        for i in range(1, m):
            cell(ax, i, .95, word[i])
            ax.text(i, .72, i, ha="center", va="center", fontsize=8, color=SOFT)
        for x in range(1, 5):
            split = word[x] != word[m - x]
            ax.add_patch(Arc((5, 1.8), 2 * (5 - x), 1.32 * (5 - x) ** .62, theta1=0, theta2=180, lw=1.5,
                             color=INK if split else HUES[word[x] - 1], ls=(0, (3.2, 2)) if split else "-"))
        ax.text(5, .22, "split: {1, 9} and {4, 6} (dashed)    matched: {2, 8} and {3, 7}" if left == 0
                else "the word of (a) with 6 and 9 recoloured", ha="center", va="center", fontsize=8)

    # (c): the residues written twice; the sum of 6 and 9 passes 10
    title(1.64, "c", "A modular sum: 6 + 9 = 15 is past the end of the word, but modulo 10 it is 5")
    ax = axes(0, 2.85, 1, -.35, 20.35)
    for i in range(1, 2 * m):
        if i == m:
            ax.plot([m, m], [.62, 2.35], color=SOFT, lw=.8, ls=(0, (4, 3)))
            ax.text(m, .42, "10", ha="center", va="center", fontsize=8, color=SOFT)
            continue
        cell(ax, i, 1.0, c[i % m], pale=i > m, edge="wraps" if i in (5, 6, 9, 15) else None)
        ax.text(i, .74, i, ha="center", va="center", fontsize=8, color=INK if i in (5, 6, 9, 15) else SOFT)
    ax.add_patch(FancyArrowPatch((6, 1.86), (15, 1.86), connectionstyle="arc3,rad=-.2", arrowstyle="-|>",
                                 mutation_scale=9, lw=1.2, color=INK, shrinkA=1, shrinkB=1))
    ax.text(10.5, 2.98, "+ 9", ha="center", va="center", fontsize=9)
    ax.add_patch(FancyArrowPatch((15, .58), (5, .58), connectionstyle="arc3,rad=-.09", arrowstyle="-|>",
                                 mutation_scale=9, lw=1, color=SOFT, ls=(0, (3, 2)), shrinkA=1, shrinkB=1))
    ax.text(10, -.02, "15 is 5 modulo 10", ha="center", va="center", fontsize=8, color=SOFT,
            bbox=dict(fc=PAPER, ec="none", pad=1.5), zorder=4)
    ax.text(4.95, 2.45, "the word: positions 1 to 9", ha="center", va="center", fontsize=8)
    ax.text(16.4, 2.45, "the word repeated, shifted by 10", ha="center", va="center", fontsize=8)

    # (d): multiples of a unit reach every position once; multiples of 2 do not
    title(3.13, "d", "Units modulo 10: 1, 3, 7 and 9, the numbers without a common factor with 10")
    assert [v for v in range(1, m) if gcd(v, m) == 1] == [1, 3, 7, 9]
    for k, (v, verdict) in enumerate(((3, "each once"), (2, "repeats"))):
        multiples = [v * i % m for i in range(1, m)]
        assert (sorted(multiples) == list(range(1, m))) == (verdict == "each once")
        ax = axes(.5 * k, 3.68, .5, -1.9, 12.6)
        ax.text(.25, .8, f"{v}i mod 10", ha="right", va="center", fontsize=8.5)
        ax.text(.25, .1, "i", ha="right", va="center", fontsize=7, color=SOFT)
        for i, r in enumerate(multiples, 1):
            fresh = r and r not in multiples[:i - 1]
            ax.add_patch(Rectangle((i - .44, .4), .88, .8, fc=FAINT if fresh else PAPER, ec="none" if fresh else SOFT,
                                   lw=.6, ls="-" if fresh else (0, (2, 2))))
            ax.text(i, .8, r, ha="center", va="center", fontsize=9, color=INK if fresh else SOFT)
            ax.text(i, .1, i, ha="center", va="center", fontsize=7, color=SOFT)
        ax.text(9.75, .8, verdict, ha="left", va="center", fontsize=8.5)

    # (e): the dilate by 3
    title(3.92, "e", "A dilate, u = 3: position i of the new word takes the colour at the remainder of 3i")
    ax = axes(0, 6.21, 1, -3.1, 11.75)
    top, low = 3.55, 1.75
    ax.text(.2, top + .4, "the word c", ha="right", va="center", fontsize=9)
    ax.text(.2, low + .4, "its dilate by 3", ha="right", va="center", fontsize=9)
    for y, text in ((low - .28, "position i"), (low - .70, "3i"), (low - 1.12, "remainder of 3i")):
        ax.text(.2, y, text, ha="right", va="center", fontsize=8, color=SOFT)
    for i in range(1, m):
        r = u * i % m
        key = r in (5, 6, 9)
        cell(ax, i, top, c[i], edge="wraps" if i in (5, 6, 9) else None)
        cell(ax, i, low, d[i], edge=key)
        ax.text(i, top + 1.05, i, ha="center", va="center", fontsize=8, color=INK if i in (5, 6, 9) else SOFT)
        for y, value in ((low - .28, i), (low - .70, u * i), (low - 1.12, r)):
            ax.text(i, y, value, ha="center", va="center", fontsize=8, color=INK if key else SOFT)
        ax.add_patch(FancyArrowPatch((r, top - .03), (i, low + .83), arrowstyle="-|>", mutation_scale=8,
                                     lw=2 if key else .9, color=HUES[c[r] - 1], alpha=1 if key else .55,
                                     shrinkA=0, shrinkB=0, zorder=3 if key else 2))
    ax.text(9.75, top + .4, "6 + 9 passes 10:\nc is proper", ha="left", va="center", fontsize=8)
    ax.text(9.75, low + .4, "2 + 3 = 5:\nnot proper", ha="left", va="center", fontsize=8)

    # (f): the dilates by all four units; only a true sum in one colour is outlined
    title(6.18, "f", "All dilates of c: two of the four are proper")
    for k, (v, verdict) in enumerate(((1, "proper"), (3, "2 + 3 = 5"), (7, "proper"), (9, "1 + 4 = 5"))):
        w = dilate(c, v, m)
        inverse = pow(v, -1, m)
        assert (proper_prefix(w) == 9) == (verdict == "proper")
        ax = axes(.5 * (k % 2), 6.70 + .46 * (k // 2), .5, -1.9, 12.6)
        ax.text(.25, .8, f"u = {v}", ha="right", va="center", fontsize=8.5)
        for i in range(1, m):
            cell(ax, i, .4, w[i], edge=verdict != "proper" and i in {x * inverse % m for x in (5, 6, 9)})
            ax.text(i, .1, i, ha="center", va="center", fontsize=7, color=SOFT)
        ax.text(9.75, .8, verdict, ha="left", va="center", fontsize=8.5)
    save(fig, "definitions")


def positions():
    """Sections 4.4 to 4.7 on small words: split pairs, blocking pairs, punctured mirror, upper half."""
    m, c, mirror = 10, (0, 1, 2, 2, 1, 3, 3, 2, 2, 3), (0, 1, 2, 2, 1, 3, 1, 2, 2, 1)
    fig, axes, cell, title = page(7.2)

    def number(ax, x, y, value, strong=False):
        ax.text(x, y, value, ha="center", va="center", fontsize=8, color=INK if strong else SOFT)

    # (a): the modular sum of c in the folded view, and the reason why its summands are in split pairs
    assert modular_sums(c, m) == [(6, 9)] and splits(c, m) == [1, 4]
    changed = c[:4] + (3,) + c[5:]
    assert violations(changed, 9) == [(4, 5)]
    title(.12, "a", "Section 4.4: the summands 6 and 9 of a modular sum lie in split pairs")
    ax = axes(0, 1.42, .42, -1.2, 8.4)
    for x in range(1, 5):
        cell(ax, x, 1.75, c[x], h=.88)
        cell(ax, x, .72, c[m - x], h=.88, edge="wraps" if m - x in (6, 9) else None)
        number(ax, x, 2.85, x)
        number(ax, x, .45, m - x, m - x in (6, 9))
        if c[x] != c[m - x]:
            ax.text(x, .02, "split", ha="center", va="center", fontsize=8)
    cell(ax, 5.4, 1.23, c[5], h=.88, edge="wraps")
    number(ax, 5.4, .96, 5, True)
    ax.text(6.15, 1.67, "6 + 9 = 15,\nwhich is 5\nmodulo 10", ha="left", va="center", fontsize=8)
    ax = axes(.44, 1.42, .56, -.1, 10.9)
    ax.text(5, 2.62, "If {4, 6} were matched, 4 would have colour 3 as well:", ha="center", va="center", fontsize=8)
    for i in range(1, m):
        cell(ax, i, 1.25, changed[i], edge=i in (4, 5, 9))
        number(ax, i, 1.0, i, i in (4, 5, 9))
    ax.text(5, .42, "4 + 5 = 9 is a true sum, so the word is not proper", ha="center", va="center", fontsize=8)

    # (b): which colours are blocked at 10
    title(1.74, "b", "Section 4.5: a pair x + y = 10 in one colour blocks that colour at 10")
    for left, word, free, verdict in ((.0, mirror, [], "a mirror: no colour is left, so it stops at 9"),
                                      (.51, c, [1], "both pairs of colour 1 are split: 10 can have colour 1")):
        block = {a: [x for x in range(1, 6) if word[x] == word[m - x] == a] for a in (1, 2, 3)}
        assert [a for a in block if not block[a]] == free == [a for a in (1, 2, 3) if proper_prefix(word + (a,)) == 10]
        ax = axes(left, 3.22, .49, -.05, 11.0)
        for i in range(1, m):
            cell(ax, i, 1.25, word[i])
            number(ax, i, 1.0, i)
        number(ax, 10.3, 1.0, 10, True)
        if free:
            cell(ax, 10.3, 1.25, free[0])
        else:
            ax.add_patch(Rectangle((9.86, 1.25), .88, .8, fc=PAPER, ec=SOFT, lw=.8, ls=(0, (2, 2))))
            ax.text(10.3, 1.65, "–", ha="center", va="center", color=SOFT)
        for x in range(1, 5):
            if word[x] == word[m - x]:
                ax.add_patch(Arc((5, 2.1), 2 * (5 - x), 1.2 * (5 - x) ** .62, theta1=0, theta2=180, lw=1.5,
                                 color=HUES[word[x] - 1]))
        text = "    ".join(f"{a}: " + (", ".join(f"{x}+{m - x}" for x in block[a]) or "free") for a in block)
        ax.text(5.4, .52, text, ha="center", va="center", fontsize=8)
        ax.text(5.4, .05, verdict, ha="center", va="center", fontsize=8)

    # (c): a word with centre 12 and its punctured mirror
    m, h = 12, 5
    c = canonical("12331221321")
    hole = [0] + [0 if x in (4, 8) else c[min(x, m - x)] for x in range(1, m)]
    assert proper_prefix(c) == 11 and splits(c, m) == [4, 5]
    assert not [(x, y) for x in range(1, m) for y in range(x, m) if hole[x] and hole[x] == hole[y] == hole[(x + y) % m]]
    assert [x for x in range(1, m) if hole[x] and hole[x] != c[x]] == [7]
    title(3.56, "c", "Section 4.6: a proper word for M = 12 and its punctured mirror")
    ax = axes(0, 4.71, 1, -3.4, 16.6)
    ax.text(.3, 2.0, "the word", ha="right", va="center", fontsize=9)
    ax.text(.3, .75, "punctured mirror", ha="right", va="center", fontsize=9)
    for i in range(1, m):
        cell(ax, i, 1.6, c[i])
        number(ax, i, 2.6, i)
        if hole[i]:
            cell(ax, i, .35, hole[i])
        else:
            ax.add_patch(Rectangle((i - .44, .35), .88, .8, fc=PAPER, ec=SOFT, lw=.8, ls=(0, (2, 2))))
    ax.add_patch(FancyArrowPatch((7, 1.6), (7, 1.13), arrowstyle="-|>", mutation_scale=9, lw=1.4, color=INK,
                                 shrinkA=0, shrinkB=0))
    ax.plot([6, 6], [-.05, .3], color=SOFT, lw=.8)
    ax.text(3.2, .06, "copied", ha="center", va="center", fontsize=8, color=SOFT)
    ax.text(9.2, .06, "reflected", ha="center", va="center", fontsize=8, color=SOFT)
    ax.text(11.8, 2.0, "split: {4, 8} and {5, 7}", ha="left", va="center", fontsize=8)
    ax.text(11.8, .75, "4 and 8 blank; 7 changes\nto the colour of 5", ha="left", va="center", fontsize=8)

    # (d): the lists of the upper half, one row per colour, and the pairs that exclude each other
    n = 11
    lists = {z: [a for a in (1, 2, 3) if not any(c[x] == c[z - x] == a for x in range(z - h, z // 2 + 1))]
             for z in range(h + 1, n + 1)}
    clash = [(z, y, c[y - z]) for z in lists for y in lists
             if 0 < y - z <= h and c[y - z] in lists[z] and c[y - z] in lists[y]]
    assert list(lists.values()) == [[2], [1, 2], [1, 2], [1, 2, 3], [2, 3], [1, 2, 3]]
    assert clash == [(6, 8, 2), (7, 8, 1), (7, 9, 2), (8, 9, 1), (8, 10, 2), (9, 11, 2)]
    assert all(c[z] in lists[z] for z in lists) and not any(c[z] == c[y] == a for z, y, a in clash)
    title(4.98, "d", "Section 4.7: with positions 1 to 5 fixed, the colours that are left for 6 to 11")
    ax = axes(0, 7.2, 1, -3.4, 16.6)
    rows = {1: 5.0, 2: 3.3, 3: 2.0}
    for i in range(1, h + 1):
        cell(ax, i, rows[2], c[i])
        number(ax, i, rows[2] - .25, i)
    ax.text(3, rows[2] + 1.1, "fixed", ha="center", va="center", fontsize=8, color=SOFT)
    for a, y in rows.items():
        for z in lists:
            if a in lists[z]:
                cell(ax, z + .6, y, a)
            else:
                ax.text(z + .6, y + .4, "×", ha="center", va="center", fontsize=9, color=SOFT)
    for z in lists:
        number(ax, z + .6, 1.72, z)
        cell(ax, z + .6, .3, c[z])
    for z, y, a in clash:
        ax.add_patch(Arc(((z + y) / 2 + .6, rows[a] + .83), y - z, .62 if y - z == 1 else .85, theta1=0, theta2=180,
                         lw=1.3, color=INK))
    for y, text in ((rows[1], "arcs at distance 1, because\nposition 1 has colour 1"),
                    (rows[2], "arcs at distance 2, because\nposition 2 has colour 2"),
                    (rows[3], "no arcs"), (.3, "a choice without both ends\nof an arc: the word of (c)")):
        ax.text(12.3, y + .4, text, ha="left", va="center", fontsize=8)
    save(fig, "positions")


def folded():
    """Two proper four-colourings of 1..44, folded about 45. They differ at 33."""
    words = [canonical("12131322444434141213233231214343444422313121"),
             canonical("12131322444434141213233231214343244422313121")]
    assert [splits(c, 45) for c in words] == [[15], [12, 15]]
    assert [modular_sums(c, 45) for c in words] == [[], [(33, 33)]]
    assert all(proper_prefix(c) == 44 for c in words)
    fig = plt.figure(figsize=(WIDTH, 2.62))
    for k, c in enumerate(words):
        ax = fig.add_axes([0.03, 0.535 - 0.50 * k, 0.965, 0.44])
        cells(ax, c, 45, 22, 1, gap=0.07)
        for x in range(1, 23):
            for y, z in ((0, x), (1, 45 - x)):
                ax.text(x, y + .5, z, ha="center", va="center", fontsize=8.5,
                        color=INK if c[z] in (2, 3, 4) else PAPER)
        for x in splits(c, 45):
            ax.add_patch(Rectangle((x - .53, -.06), 1.06, 2.12, fill=False, ec=INK, lw=1.3))
        ax.text(15, 2.20, "15 + 15 = 30", ha="center", va="top")
        if k:
            ax.text(12, 2.20, "33 + 33 = 45 + 21", ha="center", va="top")
        ax.text(-.02, 1, "(a)" if k == 0 else "(b)", ha="center", va="center")
        ax.set_xlim(-.3, 22.55)
        ax.set_ylim(2.72, -.12)
        ax.axis("off")
    save(fig, "folded")


def dilation():
    """How the two modular sums of the stored word move under every unit."""
    c = load()["stored"]
    m = 546
    sums = modular_sums(c, m)
    assert sums == [(171, 364), (375, 375)]
    units = [u for u in range(1, m) if gcd(u, m) == 1]
    fig = plt.figure(figsize=(WIDTH, 4.1))
    ax = fig.add_axes([0.075, 0.475, 0.915, 0.475])
    reach = {}
    for u in units:
        v = pow(u, -1, m)
        fall = [(x + y) * v % m for x, y in sums if x * v % m + y * v % m < m]
        reach[u] = min(fall) - 1 if fall else m - 1
        assert reach[u] == proper_prefix(dilate(c, u, m))
    good = [u for u in units if reach[u] == m - 1]
    order = sorted(units, key=lambda u: (-reach[u], u != 103, u))
    ax.bar(range(1, len(order) + 1), [reach[u] for u in order], width=.72,
           color=[HUES[0] if u in good else RAMP[1] for u in order])
    assert order[0] == 103 and order.index(1) >= len(good)
    ax.axhline(545, color=SOFT, lw=0.6, ls=(0, (4, 3)), zorder=0)
    ax.annotate("multiplier 103", (1, 548), (1, 610), ha="left", va="center",
                arrowprops=dict(arrowstyle="-", color=INK, lw=.6, shrinkA=1, shrinkB=1, relpos=(0.03, 0)))
    k = order.index(1) + 1
    ax.annotate("multiplier 1, the word as stored: stops at 534", (k, 537), (k + 12, 610), ha="left", va="center",
                arrowprops=dict(arrowstyle="-", color=INK, lw=.6, shrinkA=1, shrinkB=1, relpos=(0, .5)))
    ax.text(144.5, 555, f"dark: the {len(good)} of {len(units)} that reach 545", ha="right", va="bottom")
    ax.set_xlim(0, 145)
    ax.set_ylim(0, 640)
    ax.set_yticks([0, 100, 200, 300, 400, 545])
    ax.set_xticks([1, 12, 50, 100, 144])
    ax.set_xlabel("the 144 multipliers, sorted from best to worst", labelpad=1)
    ax.set_ylabel("proper up to position")
    ax = fig.add_axes([0.075, 0.075, 0.915, 0.27])
    y = 0
    for u in (1, 103):
        v = pow(u, -1, m)
        for x, w in sums:
            p, q = x * v % m, w * v % m
            wraps = p + q > m
            ax.add_patch(Rectangle((0, y), p - 1, .62, fc=RAMP[3], ec="none"))
            ax.add_patch(Rectangle((p + 1, y), q - 1, .62, fc=RAMP[1], ec="none"))
            ax.text(9, y + .31, p, va="center", color=PAPER)
            ax.text(p + 10, y + .31, q, va="center")
            total = p + q
            note = f"{total}, past 546: harmless" if wraps else f"{total}, before 546: breaks the word at {total}"
            ax.text(max(total, m) + 10, y + .31, note, va="center",
                    color=INK, fontweight="normal" if wraps else "bold")
            y += .8
        ax.text(-10, y - 1.29 + .4, f"× {u}" if u > 1 else "stored", ha="right", va="center")
        y += .35
    ax.axvline(m, color=INK, lw=.9)
    ax.text(m, -.12, "546", ha="center", va="bottom")
    ax.set_xlim(0, 1290)
    ax.set_ylim(y - .3, -.15)
    ax.axis("off")
    save(fig, "dilation")
    return good


def landscape():
    """Split pairs against wrapped sums over the public list of 545-words."""
    D = json.loads((HERE / "known.json").read_text())
    W = load()
    M, B = 60, 59                                   # the families reach 59 split pairs and 56 modular sums
    grid = np.full((B + 1, M + 1), np.nan)
    for m, b, n in D["m_b"]:
        grid[b, m] = n
    fig = plt.figure(figsize=(WIDTH, 3.6))
    ax = fig.add_axes([0.075, 0.125, 0.775, 0.85])
    ramp = LinearSegmentedColormap.from_list("blue", RAMP)
    im = ax.pcolormesh(np.arange(M + 2) - .5, np.arange(B + 2) - .5, grid, cmap=ramp,
                       norm=LogNorm(1, np.nanmax(grid)), edgecolors=PAPER, linewidth=.6)
    xs = np.arange(0, 11)
    ax.step(xs + .5, xs * (xs + 1) / 2 + .5, where="pre", color=INK, lw=.9)
    ax.fill_between(xs + .5, xs * (xs + 1) / 2 + .5, B + .5, step="pre", color="#e9e9e9", lw=0, zorder=1.5)
    ax.fill_between([-.5, .5], [.5, .5], B + .5, color="#e9e9e9", lw=0, zorder=1.5)
    top = [[int(v) for v in r.split()] for r in (DATA / "family-splits.txt").read_text().split("\n") if r and r[0] != "#"]
    ax.stairs([b + .5 for _, b, _ in top], [m - .5 for m, _, _ in top] + [top[-1][0] + .5], baseline=None, color=HUES[1], lw=1.2, zorder=3)
    ax.text(42.5, 54.8, "largest number in the 23 families", va="top", ha="center", color=INK)
    ax.text(3.0, 27, "no proper word", va="center", ha="center", rotation=90)
    for key, name, dx, dy, ha in (("eser545", "Eşer’s word", 1.6, -2.7, "left"), ("goyal545", "Goyal’s word", 2.0, 3.0, "left"),
                                  ("ours545", "our word", 1.6, -2.7, "left")):
        m, b = len(splits(W[key], 546)), len(modular_sums(W[key], 546))
        ax.plot([m], [b], "o", ms=7.5, mfc=HUES[1], mec=PAPER, mew=1.2, zorder=5)
        ax.annotate(name, (m, b), (m + dx, b + dy), ha=ha, va="center",
                    arrowprops=dict(arrowstyle="-", color=INK, lw=.6, shrinkA=1, shrinkB=4), zorder=6)
    ax.set_xlim(-.5, M + .5)
    ax.set_ylim(-2, B + .5)
    ax.set_xlabel("number of split pairs (0 = exact mirror)", labelpad=2)
    ax.set_yticks(range(0, 60, 10))
    ax.set_ylabel("number of modular sums", labelpad=2)
    cax = fig.add_axes([0.87, 0.125, 0.018, 0.85])
    bar = fig.colorbar(im, cax=cax)
    bar.outline.set_visible(False)
    bar.set_ticks([1, 10, 100, 1000, 10000, 100000], labels=["1", "10", "100", "1,000", "10,000", "100,000"])
    bar.ax.minorticks_off()
    bar.set_label("known words in the square", labelpad=2)
    save(fig, "landscape")


def patterns():
    """The 23 locked patterns laid over each other in six lanes, and one product of partitions."""
    A = json.loads((HERE / "align.json").read_text())
    ref = tuple([0] + [int(a) for a in A["nested"]["stored"]["word"]])
    rename = {a: b for a, b in zip(ref[1:], by_depth(ref, 546)[1:])}
    count = np.zeros((7, 546), int)                 # count[a, i]: patterns with colour a at i; row 0: free
    for p in A["patterns"]:
        for i, a in enumerate(p["row"], 1):
            count[rename[int(a)] if a != "0" else 0, i] += 1
    assert (count[:, 1:].sum(0) == 23).all()
    sites = [""] + (DATA / "public/box.txt").read_text().split()
    assert len(sites) == 546 and [sum(len(t) == k for t in sites) for k in (1, 2, 3)] == [455, 88, 2]
    allowed = [""] + [sites[A["box_unit"] * i % 546] for i in range(1, 546)]
    table = np.zeros((6, 6), int)
    for i in range(1, 546):
        if len(allowed[i]) == 1:
            table[int(allowed[i]) - 1, ref[i] - 1] += 1
    _, to = linear_sum_assignment(-table)

    def tint(a, share):
        rgb = np.array([int(HUES[a - 1][k:k + 2], 16) for k in (1, 3, 5)]) / 255
        return tuple(1 - share * (1 - rgb))

    def bed(ax):
        for a in range(1, 7):
            ax.add_patch(Rectangle((-272.5, a - .5), 545, 1, fc="#f6f6f6" if a % 2 else PAPER, ec="none"))
        ax.set_xlim(-274, 274)
        ax.set_yticks([])
        for side in ("left", "bottom"):
            ax.spines[side].set_visible(False)
        ax.tick_params(axis="x", length=0)

    fig = plt.figure(figsize=(WIDTH, 4.1))
    top = fig.add_axes([0.185, 0.590, 0.81, 0.405])
    mid = fig.add_axes([0.185, 0.430, 0.81, 0.135], sharex=top)
    low = fig.add_axes([0.185, 0.075, 0.81, 0.310], sharex=top)
    bed(top)
    for a in range(1, 7):
        for i in np.flatnonzero(count[a]):
            top.add_patch(Rectangle((i - 273.5, a - .42), 1, .84, fc=tint(a, .15 + .85 * count[a, i] / 23), ec="none"))
    top.set_ylim(6.6, .4)
    mid.bar(np.arange(1, 546) - 273, count[0, 1:], width=1, color=SOFT, linewidth=0)
    mid.set_ylim(0, 23)
    mid.spines["left"].set_visible(False)
    mid.tick_params(axis="x", length=0)
    mid.set_yticks([])
    mid.axhline(23, color=FAINT, lw=.6)
    bed(low)
    for i in range(1, 546):
        for ch in allowed[i]:
            a = rename[int(to[int(ch) - 1]) + 1]
            single = len(allowed[i]) == 1
            low.add_patch(Rectangle((i - 273.5, a - .42), 1, .84, fc=tint(a, .38 if single else 1), ec="none"))
    low.set_ylim(6.6, .4)
    for ax, lines in ((top, ("23 patterns", "strong: the colour is", "fixed in all of them,", "pale: only in some")),
                      (mid, ("free", "number of the 23 that", "leave the position free")),
                      (low, ("one product", "pale: 455 positions", "with one colour,", "strong: 90 positions", "with a choice"))):
        h = ax.get_position().height * 4.1 * 72
        for k, t in enumerate(lines):
            ax.text(-0.012, 1 - (7 + 12 * k + (1 if k else 0)) / h, t, transform=ax.transAxes, ha="right", va="center",
                    fontsize=10.5 if not k else 8, color=INK if not k else SOFT)
    centre_axis(low)
    plt.setp(top.get_xticklabels() + mid.get_xticklabels(), visible=False)
    save(fig, "patterns")


def families():
    """One 545-word of each family, drawn as in nested(): aligned by a dilation and a renaming."""
    A = json.loads((HERE / "align.json").read_text())
    ref = tuple([0] + [int(a) for a in A["nested"]["stored"]["word"]])
    depth = {a: b for a, b in zip(ref[1:], by_depth(ref, 546)[1:])}
    rows = [line.split("\t") for line in (DATA / "family-paintings.tsv").read_text().split("\n") if line[:1].isdigit()]
    assert [int(r[0]) for r in rows] == list(range(1, 24))
    fig, axes = plt.subplots(23, 1, figsize=(WIDTH, 8.05), sharex=True)
    fig.subplots_adjust(left=0.185, right=0.995, top=0.998, bottom=0.028, hspace=0.10)
    for ax, r, core in zip(axes, rows, A["patterns"]):
        word = canonical(r[5])
        assert len(word) == 546 and proper_prefix(word) == 545
        d = dilate(word, core["unit"], 546)
        table = np.zeros((6, 6), int)
        np.add.at(table, (np.array(d[1:]) - 1, np.array(ref[1:]) - 1), 1)
        _, to = linear_sum_assignment(-table)
        # the renaming must be the one of the pattern in align.json at its fixed positions
        named = [int(to[a - 1]) + 1 for a in d[1:]]
        assert all(q == "0" or int(q) == a for q, a in zip(core["row"], named))
        n = lanes(ax, (0,) + tuple(depth[a] for a in named), 546, tick=1.5)
        ax.set_ylim(8.4, 0.3)
        side = dict(transform=ax.transAxes, ha="right", va="center")
        ax.text(-0.200, 0.70, r[0], color=SOFT, fontsize=8, **side)
        ax.text(-0.190, 0.70, r[1], transform=ax.transAxes, va="center", fontsize=8 if "," in r[1] else 9)
        ax.text(-0.190, 0.28, f"u = {core['unit']}, {n} split pairs", transform=ax.transAxes, va="center", color=SOFT, fontsize=7)
    centre_axis(axes[-1])
    save(fig, "family-paintings")


def common():
    """The 23 patterns as raster rows: in their own order, and with the multiplier of each family undone."""
    cores = json.loads((HERE / "landscape.json").read_text())["cores"]
    K, units = common_pattern()
    names = family_names(cores, units)
    ref = [int(a) for a in json.loads((HERE / "align.json").read_text())["nested"]["stored"]["word"]]
    depth = {a: b for a, b in zip(ref, by_depth(tuple([0] + ref), 546)[1:])}
    gather = lambda c, u: [c[107 * pow(u, -1, 546) * i % 546 - 1] for i in range(1, 546)]
    base = gather(K, 1)
    if sum(a == "." for a in base[158:388]) < 60:
        raise SystemExit("the free positions of K are not gathered")
    votes = np.zeros((7, 7), int)
    for a, b in zip(base, ref):
        if a != ".":
            votes[int(a), depth[b]] += 1
    colour = {str(a): int(votes[a].argmax()) for a in range(1, 7)}
    assert sorted(colour.values()) == [1, 2, 3, 4, 5, 6]
    rgb = lambda h: [int(h[k:k + 2], 16) / 255 for k in (1, 3, 5)]
    paint = lambda c, to: [rgb(HUES[to[a] - 1]) if a != "." else [1, 1, 1] for a in c]
    order = sorted(range(23), key=lambda k: (units[k], names[k]))
    left, right, dots = [], [], []
    for k in order:
        back = gather(cores[k], units[k])
        to = {b: colour[a] for a, b in zip(base, back) if a != "." != b}
        assert len(set(to.values())) == 6 and all(b == "." or to[b] == colour[a] for a, b in zip(base, back) if a != ".")
        left.append(paint(cores[k], to))
        right.append(paint(back, to))
        dots.append([back[x - 1] != "." != back[545 - x] != back[x - 1] for x in (181, 171)])
    assert [sum(d) for d in zip(*dots)] == [10, 11]
    fig = plt.figure(figsize=(WIDTH, 4.05))
    y0, h, step = .070, .83, .83 / 23
    boxes = ((.150, "(a) each pattern in its own order", left), (.535, "(b) the same patterns, multiplier undone", right))
    for x0, title, rows in boxes:
        ax = fig.add_axes([x0, y0, .365, h])
        ax.imshow(rows, aspect="auto", interpolation="nearest", extent=(.5, 545.5, 23, 0))
        ax.hlines(range(1, 23), .5, 545.5, color=PAPER, lw=1.1)
        ax.set_yticks([])
        ax.set_xticks([])
        for side in ("left", "bottom"):
            ax.spines[side].set_visible(False)
        ax.set_title(title, fontsize=9, loc="left", pad=4)
        if rows is left:
            for r, k in enumerate(order):
                ax.text(-10, r + .5, names[k], ha="right", va="center", fontsize=8)
    ax = fig.add_axes([.535, y0 - 1.75 * step, .365, step * 1.1])
    ax.imshow([paint(base, colour)], aspect="auto", interpolation="nearest", extent=(.5, 545.5, 1, 0))
    ax.axis("off")
    ax.text(-10, .5, "K, the part common to all:", ha="right", va="center", fontsize=9)
    ax = fig.add_axes([.905, y0, .09, h])
    ax.set_xlim(0, 2)
    ax.set_ylim(23, 0)
    ax.axis("off")
    for x, text in ((.5, "257"), (1.5, "267")):
        ax.text(x, -.25, text, ha="center", va="bottom", fontsize=8)
    ax.text(1, -1.12, "split pair", ha="center", va="bottom", fontsize=8)
    for r, two in enumerate(dots):
        for x, on in zip((.5, 1.5), two):
            ax.plot([x], [r + .5], "o", ms=4.2, mfc=INK if on else PAPER, mec=INK if on else FAINT, mew=.6)
    save(fig, "common")


def frontier():
    """Which numbers of split pairs remain possible at 546, over the splits of known 545-words."""
    D = json.loads((HERE / "known.json").read_text())
    fig = plt.figure(figsize=(WIDTH, 2.75))
    ax = fig.add_axes([0.105, 0.15, 0.885, 0.50])
    lim = (-.6, 54)
    for m, n in D["m_hist"]:
        ax.add_patch(Rectangle((m - .41, .7), .82, n - .7, fc=HUES[0], ec="none"))
    ax.set_yscale("log")
    ax.set_ylim(.7, 3e6)
    ax.set_xlim(*lim)
    ax.set_yticks([1, 100, 10000, 1000000], ["1", "100", "10,000", "1,000,000"])
    ax.minorticks_off()
    ax.set_xticks([0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50])
    ax.set_xlabel("split pairs about 546", labelpad=2)
    ax.set_ylabel("545-words", labelpad=2)
    top = fig.add_axes([0.105, 0.70, 0.885, 0.28])
    top.set_xlim(*lim)
    top.set_ylim(0, 1)
    top.axis("off")
    bands = [(-.5, 3.5, SOFT, "none"), (3.5, 4.5, "#a3a3a3", "none"), (4.5, 5.5, PAPER, "////"),
             (5.5, 54, "#fde3d6", "none")]
    for a, b, colour, hatch in bands:
        top.add_patch(Rectangle((a + .05, .04), b - a - .1, .34, fc=colour, ec=SOFT if hatch != "none" else "none",
                                hatch=None if hatch == "none" else hatch, lw=.5))
    top.text(27, .21, "open: 6 to 272 split pairs", ha="center", va="center")
    for x, dx, level, text in ((1.5, 0, .90, "0–3: excluded in Lean"),
                               (4, 1.1, .72, "4: excluded in Lean, given S(5) ≤ 160"),
                               (5, 1.8, .54, "5: excluded by computation, given S(5) ≤ 160; audit open")):
        top.plot([x, x, x + dx + .5], [.40, level, level], color=SOFT, lw=.6, solid_capstyle="butt")
        top.text(x + dx + .8, level, text, va="center", fontsize=8)
    save(fig, "frontier")


FIGURES = [records, definitions, folded, nested, dilation, positions, landscape, patterns, common, families, frontier]

if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    style()
    for f in FIGURES:
        if not sys.argv[1:] or f.__name__ in sys.argv[1:]:
            print(f.__name__, f() or "")

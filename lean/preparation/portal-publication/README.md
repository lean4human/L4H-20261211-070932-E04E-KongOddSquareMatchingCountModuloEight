# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kong’s modulo eight conjecture for near-perfect matchings of odd square grids

## Original statement

    Let $k$ be a nonnegative integer. The square grid has $(2k+1)\times(2k+1)$ cells, with an edge between any two cells sharing a side. A near-perfect matching is a set of edges that covers every vertex exactly once except for a single unmatched vertex. Write $a(2k+1)$ for the total number of near-perfect matchings of the grid, with every possible position of the unmatched vertex included.
    
    For every $k\geq 0$, is there a nonnegative integer $c_k$ such that
    $$
    a(2k+1)=2^k c_k \qquad\text{and}\qquad c_k\equiv 1\pmod{8}?
    $$

## Source or original work

    Seok Hyun Byun and Wayne Goddard, A Note on One-Hole Domino Tilings of Squares and Rectangles, arXiv:2502.05918v2, 3 June 2025. Section Two, page Four, Conjecture One, attributed there to Yong Kong.

## Definitions and assumptions

    Let $k$ be a nonnegative integer. The square grid has $(2k+1)\times(2k+1)$ cells, with an edge between any two cells sharing a side. A near-perfect matching is a set of edges that covers every vertex exactly once except for a single unmatched vertex. Write $a(2k+1)$ for the total number of near-perfect matchings of the grid, with every possible position of the unmatched vertex included.

## Source attribution

Authors: Seok Hyun Byun, Wayne Goddard

Location: Section Two, page four, Conjecture One of the June 2025 arXiv revision, where Byun and Goddard explicitly formulate the modulo-eight statement as a consequence of Yong Kong’s stronger conjecture.

Yong Kong posed the stronger modulo-twenty-four conjecture in 2006. Byun and Goddard explicitly formulated the weaker modulo-eight statement as Conjecture One, established oddness and gave the reduction in Theorem Three. Qihang Wang proved the additional fixed-hole divisibility and its implication for the weaker congruence.

Previous manuscript commit: `012b806fd6ae4d853dd11cf0535eee1767a1105d`

## 中文题面

设 $k$ 为非负整数。正方形网格有 $(2k+1)\times(2k+1)$ 个格子，以格子为顶点，共边的格子之间连边。近完美匹配是一组边，恰有一个顶点未被覆盖，其余每个顶点恰被覆盖一次。记 $a(2k+1)$ 为该网格的近完美匹配总数，计入未匹配顶点位于任意格子的所有匹配。

对每个 $k\geq 0$，是否都存在非负整数 $c_k$，使得
$$
a(2k+1)=2^k c_k ,\qquad c_k\equiv 1\pmod{8}
$$

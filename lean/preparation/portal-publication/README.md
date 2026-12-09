# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benjamini–Kozma–Tzalik Question 10 on the largest perfect subset of the integer lattice

## Original statement

    For each integer $d\ge 2$, determine the largest cardinality $m(d)$ of a perfect subset of $\mathbb Z^d$.
    
    A set $A\subseteq\mathbb Z^d$ tiles $\mathbb Z^d$ by translations if there is a set of translation vectors $T\subseteq\mathbb Z^d$ such that the translates $A+t$, for $t\in T$, are pairwise disjoint and have union $\mathbb Z^d$. A set $S\subseteq\mathbb Z^d$ is perfect if every nonempty subset $A\subseteq S$ tiles $\mathbb Z^d$ by translations.
    
    Determine $m(d)$ by establishing that every perfect set has cardinality at most $m(d)$ and that some perfect set has cardinality exactly $m(d)$.

## Source or original work

    Itai Benjamini, Gady Kozma, and Elad Tzalik, The number of tiles of ℤᵈ, arXiv:2303.07956v2 (8 July 2026), §3, Question 10, p. 6. The tiling definition is in §1, p. 1.

## Definitions and assumptions

    The dimension $d$ is an integer with $d\ge 2$. The subsets $S$ and $A$ and the translation set $T$ are arbitrary sets of lattice points. Each nonempty $A$ may have its own $T$. An infinite set of lattice points has countably infinite cardinality, represented by $\top$ in Lean's extended natural numbers.

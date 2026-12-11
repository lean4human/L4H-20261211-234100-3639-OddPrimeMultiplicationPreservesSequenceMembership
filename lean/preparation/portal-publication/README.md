# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ianakiev’s conjecture on closure of the sequence A319927 under multiplication by odd primes

## Original statement

    For a positive integer $m$, let
    $$
    D(m)=\{d\in\mathbb{Z}_{>0}: d\mid m,\ \gcd(d,m/d)>1\}
    $$
    be its set of non-unitary divisors. Define the square sums
    $$
    S(m)=\sum_{d\in D(m)}d^2,\qquad
    O(m)=\sum_{\substack{d\in D(m)\\ d\text{ odd}}}d^2.
    $$
    A positive integer $m$ is a term of A319927 exactly when $O(m)>0$ and $O(m)\mid S(m)$.
    
    Ianakiev conjectured that for every term $m$ of A319927 and every odd prime $q$, the product $qm$ is also a term of A319927.

## Source or original work

    Ivan N. Ianakiev, third comment in the Comments section of OEIS entry A319927, dated September 11, 2022.

## Definitions and assumptions

    The sequence starts at index one. The positivity condition on the odd square sum implements the nonzero test in Michel Marcus’s PARI program.

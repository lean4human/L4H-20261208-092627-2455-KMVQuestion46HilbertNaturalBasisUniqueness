# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Natural orthonormal basis uniqueness in dense-square Hilbert evolution algebras (Kaygorodov–Martín González–Viruel, Question 46)

## Original statement

    Let $K=\mathbb R$ or $K=\mathbb C$, and let $A$ be a Hilbert evolution algebra over $K$. Write $A^2=\operatorname{span}_K\{xy:x,y\in A\}$ and suppose $\overline{A^2}=A$ in the Hilbert norm.
    
    For every pair of natural orthonormal bases $(e_i)_{i\in I}$ and $(f_j)_{j\in J}$ of the same algebra, must there be a bijection $\sigma:J\to I$ and a family $(c_j)_{j\in J}$ in $K$ such that
    $$
    |c_j|=1,\qquad f_j=c_j e_{\sigma(j)}\qquad(j\in J)?
    $$
    The target asserts this for both scalar fields.

## Source or original work

    Kaygorodov, Martín González and Viruel, arXiv:2610.22248v1 (2026), §2.2.8, p. 26, Question 46, first sentence. The Hilbert evolution algebra convention comes from §1.8 and reference [118], Definition 2.2.

## Definitions and assumptions

    The underlying inner product space $A$ is complete and separable. Its multiplication is defined on all of $A\times A$, is commutative and $K$-bilinear, and has bounded left multiplication. For every $v\in A$ there is a constant $M_v>0$ such that $\|vw\|\le M_v\|w\|$ for every $w\in A$. A natural orthonormal basis is an orthonormal family whose closed linear span is $A$ and which satisfies $e_i e_{i'}=0$ whenever $i\ne i'$. Its index set is at most countable, including the finite-dimensional case.

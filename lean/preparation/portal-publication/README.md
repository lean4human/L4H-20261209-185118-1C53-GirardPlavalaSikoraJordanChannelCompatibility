# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Girard–Plávala–Sikora conjecture on Jordan compatibility of equal-dimensional quantum channels

## Original statement

    Prove or disprove the following claim. For every positive integer $d$, every compatible pair of quantum channels $\Phi,\Psi\colon M_d(\mathbb C)\to M_d(\mathbb C)$ is Jordan compatible in the sense of Definition 27.

## Source or original work

    Mark Girard, Martin Plávala and Jamie Sikora, Jordan products of quantum channels and their compatibility, arXiv:2009.03279v1 (2020). Journal version in Nature Communications 12, 2129 (2021), DOI 10.1038/s41467-021-22275-0. arXiv:2009.03279v1, §5.4, printed and PDF p. 29, final paragraph after Theorem 30, for the pair in C(X) × C(X). Restated in §9, p. 42, under “Open problems.”

## Definitions and assumptions

    A quantum channel is a complex-linear, completely positive and trace-preserving map. Put $X=X_1=X_2=Y_1=Y_2=\mathbb C^d$, where $X_1,X_2$ denote the two input copies of $X$, and $Y_1,Y_2$ are the output spaces of $\Phi,\Psi$, respectively.
    
    The pair is compatible if there is a channel $\Gamma\colon M_d(\mathbb C)\to M_{d^2}(\mathbb C)$ with output on $Y_1\otimes Y_2$ such that $\operatorname{Tr}_{Y_2}(\Gamma(R))=\Phi(R)$ and $\operatorname{Tr}_{Y_1}(\Gamma(R))=\Psi(R)$ for every $R\in M_d(\mathbb C)$.
    
    The pair is Jordan compatible if there exists a Hermitian operator $A$ on $X\otimes X_1\otimes X_2$ satisfying
    $$
    \operatorname{Tr}_{X_1}(A)=\operatorname{Tr}_{X_2}(A)
    =J(\operatorname{id}_{M_d(\mathbb C)})=\sum_{i,j=1}^{d}E_{ij}\otimes E_{ij}
    $$
    and
    $$
    (\operatorname{id}_{M_d(\mathbb C)}\otimes\Phi\otimes\Psi)(A)\succeq 0.
    $$
    Here $E_{ij}$ are the matrix units, $J$ is the unnormalized Choi representation, and $\succeq 0$ denotes positive semidefiniteness.

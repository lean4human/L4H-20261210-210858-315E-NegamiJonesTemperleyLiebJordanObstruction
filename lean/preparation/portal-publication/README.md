# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Negami’s Jordan obstruction for Jones–Temperley–Lieb endpoint sectors

## Original statement

    For every $n\ge 3$, every level $\ell\ge 4$, and every Jones–Temperley–Lieb endpoint sector $V$ of dimension at least two, consider the seed and the ambient Long–Moody operator $S_1$ defined below. Prove that the sum of local fixed spaces is trivial,
    $$K=\bigoplus_{j=1}^n\ker(g_j-I)=0,$$
    and that $S_1$ has a Jordan chain of length two at $b=-\alpha_\ell^{-3}$. That is, prove there exists $w\in V^{\oplus n}$ with
    $$(S_1-bI)^2w=0,\qquad (S_1-bI)w\ne 0.$$

## Source or original work

    Haru Negami (2026), Quantum gates from the middle convolution of twisted Burau representations, arXiv:2610.00293v1. Problem 6.8, final sentence, p. 29, with Remark 6.7(b), pp. 28–29, and Eq. (2), p. 3.

## Definitions and assumptions

    Fix an endpoint $t\in\{1,\ldots,\ell-1\}$. The orthonormal basis of $V$ consists of paths $p=(p_0,\ldots,p_{n+1})$ on the graph $A_{\ell-1}$ with $p_0=1$, $p_{n+1}=t$ and $|p_{k+1}-p_k|=1$. Write $\mu_c=\sin(c\pi/\ell)$ for each vertex $c$.
    
    For $0\le j<n$, the matrix entry $(E_j)_{p,u}$ is zero unless $p$ and $u$ agree at all positions except possibly $j+1$ and $p_j=p_{j+2}$. In that case the entry is
    $$\frac{\sqrt{\mu_{p_{j+1}}\mu_{u_{j+1}}}}{\mu_{p_j}}.$$
    Use $\alpha_\ell=i\exp(-\pi i/(2\ell))$ and $\rho_j=\alpha_\ell I+\alpha_\ell^{-1}E_j$. The restricted seed has $s_i=\rho_i$ for $1\le i<n$, $g_1=\rho_0^2$, and $g_{j+1}=s_jg_js_j^{-1}$ for $1\le j<n$.
    
    On $V^{\oplus n}$, the ambient operator from Eq. (2) acts by
    $$S_1(v_1,\ldots,v_n)=\bigl(s_1g_1v_2,\ s_1(v_1+(I-g_2)v_2),\ s_1v_3,\ldots,s_1v_n\bigr).$$
    
    Remark 6.7(b) tests $n=3$ at $\ell\in\{4,5,6,7,8,10,12,16\}$ and $n=4$ at $\ell\in\{5,7\}$. The formulation above seeks the obstruction uniformly in the rank and level.

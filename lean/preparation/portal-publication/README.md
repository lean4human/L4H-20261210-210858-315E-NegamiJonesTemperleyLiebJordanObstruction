# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Negami’s Jones–Temperley–Lieb Jordan obstruction for the ten tested parameter pairs

## Original statement

    For each of the ten tested rank and level pairs ($n=3$ with $\ell\in\{4,5,6,7,8,10,12,16\}$, or $n=4$ with $\ell\in\{5,7\}$), consider every Jones–Temperley–Lieb endpoint sector $V$ of dimension at least two. Take the seed and the ambient Long–Moody operator $S_1$ defined below. Assume that the direct sum of local fixed spaces vanishes,
    $$K=\bigoplus_{j=1}^n\ker(g_j-I)=0.$$
    Prove that $S_1$ has a Jordan chain of length two. In other words, prove that there exist $z\in\mathbb{C}$ and $w\in V^{\oplus n}$ such that
    $$(S_1-zI)^2w=0,\qquad (S_1-zI)w\ne 0.$$

## Source or original work

    Haru Negami (2026), Quantum gates from the middle convolution of twisted Burau representations, arXiv:2610.00293v1. Closing sentence of Problem Six point Eight on page twenty-nine, with Remark Six point Seven, part b, on pages twenty-eight and twenty-nine, the Jones–Temperley–Lieb row of Table Two on page ten, and Equation Two on page three.

## Definitions and assumptions

    Fix an endpoint $t\in\{1,\ldots,\ell-1\}$. The orthonormal basis of $V$ consists of paths $p=(p_0,\ldots,p_{n+1})$ on the graph $A_{\ell-1}$ with $p_0=1$, $p_{n+1}=t$ and $|p_{k+1}-p_k|=1$. Write $\mu_c=\sin(c\pi/\ell)$ for each vertex $c$.
    
    For $0\le j<n$, the matrix entry $(E_j)_{p,u}$ is zero unless $p$ and $u$ agree at all positions except possibly $j+1$ and $p_j=p_{j+2}$. In that case the entry is
    $$\frac{\sqrt{\mu_{p_{j+1}}\mu_{u_{j+1}}}}{\mu_{p_j}}.$$
    Use $\alpha_\ell=i\exp(-\pi i/(2\ell))$ and $\rho_j=\alpha_\ell I+\alpha_\ell^{-1}E_j$. The restricted seed has $s_i=\rho_i$ for $1\le i<n$, $g_1=\rho_0^2$, and $g_{j+1}=s_jg_js_j^{-1}$ for $1\le j<n$.
    
    On $V^{\oplus n}$, the ambient operator from Equation Two acts by
    $$S_1(v_1,\ldots,v_n)=\bigl(s_1g_1v_2,\ s_1(v_1+(I-g_2)v_2),\ s_1v_3,\ldots,s_1v_n\bigr).$$
    
    The paper tests the ambient matrices in sectors whose numerical kernel test gives zero. The fixed Trureturing theorem proves that $K=0$ and exhibits a chain at $z=-\alpha_\ell^{-3}$ for every sector of dimension at least two with $n\ge 3$ and $\ell\ge 4$.

## Source attribution

Authors: Haru Negami

Location: Closing sentence of Problem Six point Eight on page twenty-nine, with Remark Six point Seven, part b, on pages twenty-eight and twenty-nine, the Jones–Temperley–Lieb row of Table Two on page ten, and Equation Two on page three

Haru Negami posed the Jordan obstruction for the endpoint-sector seeds discussed in the source and reported computational observations for ten rank and level pairs. The paper cites Aharonov, Jones and Landau, Jones, and Wenzl for the path-model representations. The Trureturing dossier records the team’s uniform formulation. The concluding theorem of the fixed Lean development proves that all local fixed spaces are trivial, identifies the eigenvalue and gives a Jordan chain throughout the enlarged range. Specialization yields the obstruction in all ten tested cases.

Previous manuscript commit: `6e1b3a6f120365ad827f06af09c0b8ef8c6a4240`

## 中文题名

Negami 的 Jones–Temperley–Lieb Jordan 障碍（十组测试参数）

## 中文题面

对十组测试秩与层级中的每一组（$n=3$ 且 $\ell\in\{4,5,6,7,8,10,12,16\}$，或 $n=4$ 且 $\ell\in\{5,7\}$），考虑每个维数至少为二的 Jones–Temperley–Lieb 端点扇区 $V$。取下文定义的种子及环境 Long–Moody 算子 $S_1$。假设各局部不动子空间的直和为零，
$$K=\bigoplus_{j=1}^n\ker(g_j-I)=0.$$
证明 $S_1$ 有一条长度为二的 Jordan 链。也就是说，证明存在 $z\in\mathbb{C}$ 及 $w\in V^{\oplus n}$，使得
$$(S_1-zI)^2w=0,\qquad (S_1-zI)w\ne 0.$$

## 中文假设

固定端点 $t\in\{1,\ldots,\ell-1\}$。空间 $V$ 的标准正交基由图 $A_{\ell-1}$ 上的路径 $p=(p_0,\ldots,p_{n+1})$ 构成，其中 $p_0=1$、$p_{n+1}=t$ 且 $|p_{k+1}-p_k|=1$。对每个顶点 $c$，记 $\mu_c=\sin(c\pi/\ell)$。

对 $0\le j<n$，若路径 $p$ 与 $u$ 在位置 $j+1$ 之外均相同，且 $p_j=p_{j+2}$，则矩阵元 $(E_j)_{p,u}$ 为
$$\frac{\sqrt{\mu_{p_{j+1}}\mu_{u_{j+1}}}}{\mu_{p_j}}.$$
其余矩阵元为零。令 $\alpha_\ell=i\exp(-\pi i/(2\ell))$、$\rho_j=\alpha_\ell I+\alpha_\ell^{-1}E_j$。限制所得的种子满足 $s_i=\rho_i$（$1\le i<n$）、$g_1=\rho_0^2$，以及 $g_{j+1}=s_jg_js_j^{-1}$（$1\le j<n$）。

论文公式二 给出的环境算子在 $V^{\oplus n}$ 上作用为
$$S_1(v_1,\ldots,v_n)=\bigl(s_1g_1v_2,\ s_1(v_1+(I-g_2)v_2),\ s_1v_3,\ldots,s_1v_n\bigr).$$

论文在数值检验判定核空间为零的扇区上测试环境矩阵。Trureturing 的固定定理证明，对 $n\ge 3$、$\ell\ge 4$ 且维数至少为二的每个端点扇区，均有 $K=0$，并在 $z=-\alpha_\ell^{-3}$ 处给出一条 Jordan 链。

## 中文来源说明

Haru Negami (2026), Quantum gates from the middle convolution of twisted Burau representations, arXiv:2610.00293v1。第二十九页问题六点八末句，参见第二十八至二十九页评注六点七的第二部分、第十页表二的 Jones–Temperley–Lieb 端点扇区条目及第三页公式二。

## Mathematical value

An exact Jordan chain establishes non-semisimplicity of the first ambient braid operator in the endpoint sectors covered by the question.

## 中文价值说明

精确的 Jordan 链表明，原题所考察的端点扇区上的第一个环境辫群算子存在非半单性。

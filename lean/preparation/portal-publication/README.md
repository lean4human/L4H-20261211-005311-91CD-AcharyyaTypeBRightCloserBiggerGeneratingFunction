# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Acharyya’s generating function for the right-closer-bigger statistic on standard type B partitions

## Original statement

    For all nonnegative integers $n,k$, does the following identity hold as a polynomial in the indeterminate $q$?
    $$
    \sum_{\pi\in S_B(\langle n\rangle,k)} q^{\operatorname{rcb}_B(\pi)}
    = q^{k(k-1)} S_B[n,k].
    $$

## Source or original work

    Amrita Acharyya. Type B Set partitions, an analogue of restricted growth functions. arXiv:2404.14439v1, 2024. Section 2, page 8, the displayed generating-function equality immediately following Conjecture 20. Acharyya states the equality as a consequence of her pointwise conjecture.

## Definitions and assumptions

    Write $\langle n\rangle=\{-n,-n+1,\ldots,n\}$. The set $S_B(\langle n\rangle,k)$ consists of standard type B partitions $\pi=S_0/S_1/\cdots/S_{2k}$ of $\langle n\rangle$. The blocks are nonempty, pairwise disjoint and cover $\langle n\rangle$. The zero block satisfies $0\in S_0$ and $S_0=-S_0$. For $1\le r\le k$, the blocks satisfy $S_{2r}=-S_{2r-1}$ and $m_{2r}\in S_{2r}$, where $-S=\{-s\mid s\in S\}$ and $m_j=\min_{s\in S_j}|s|$. The standard order is $0=m_0<m_2<\cdots<m_{2k}$.
    
    For each block write $M_j=\max_{s\in S_j}|s|$. The statistic in Definition 12, item 4, is
    $$
    \operatorname{rcb}_B(\pi)=\#\bigl\{(s,j)\mid 0\le j\le 2k,\ \exists\,i<j\ \text{with}\ s\in S_i,\ 0<s\le M_j\bigr\},
    $$
    where $i$ is a nonnegative block index. Each pair counts a strictly positive signed letter and a block strictly to its right whose maximum absolute value is at least that letter.
    
    The polynomials $S_B[n,k]$ are the type B $q$-Stirling numbers of the second kind from Definition 6. Set $[m]_q=\sum_{a=0}^{m-1}q^a$ for positive $m$. The initial and boundary values are $S_B[0,k]=\delta_{0,k}$ and $S_B[n,-1]=0$, where $\delta_{0,k}$ is one when $k=0$ and zero otherwise. For $n\ge 1$ and $k\ge 0$, the recurrence is
    $$
    S_B[n,k]=S_B[n-1,k-1]+[2k+1]_q\,S_B[n-1,k].
    $$

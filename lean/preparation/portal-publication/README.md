# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Odd components of zero eigenvectors in io-decomposable Bell-type Riordan graphs

## Original statement

    Let $n\ge 2$ and let $G_n(g,zg)$ be a singular io-decomposable Riordan graph of Bell type, in the setting of Theorem Seven dot Five. Write $A_n$ for its adjacency matrix. Prove or disprove the following conjecture: every nonzero real zero eigenvector $x=(x_1,\ldots,x_n)^T$ satisfies
    $$A_n x=0\ \Longrightarrow\ x_{2r-1}=0\quad\text{for all }1\le r\le\lceil n/2\rceil.$$
    
    The authors give an equivalent formulation in Conjecture Seven dot Nine. With $B$ the odd-to-even adjacency block defined below, this formulation is
    $$\eta(G_n)=\eta(B).$$
    Here $\eta$ denotes nullity.

## Source or original work

    Gi-Sang Cheon, Ji-Hwan Jung, Sergey Kitaev and Seyed Ahmad Mojallal, Riordan graphs II: Spectral properties, first arXiv version, 2018. Section Seven, Conjectures Seven dot Seven and Seven dot Nine, printed pages twenty-eight and twenty-nine, with their equivalence in Theorem Seven dot Eight.

## Definitions and assumptions

    The graph has vertex labels $1,\ldots,n$, and $g(z)=\sum_{k\ge 0}g_kz^k\in\mathbb Z[[z]]$ is an integer formal power series. Put $f(z)=zg(z)$. The real symmetric adjacency matrix is defined by $A_{ii}=0$ and, for $1\le j<i\le n$, by
    $$A_{ij}=A_{ji}\in\{0,1\},\qquad A_{ij}\equiv[z^{i-2}]g(z)f(z)^{j-1}\pmod 2.$$
    Here $[z^m]$ takes the coefficient of $z^m$, and each entry is the unique binary residue.
    
    The Bell-type graph is proper, so $g_0\equiv 1\pmod 2$. In Definition Two dot Nine, io-decomposability means that the induced graph on the odd labels is isomorphic to $G_{\lceil n/2\rceil}(g,zg)$ and the induced graph on the even labels has no edges. For the proper Bell-type graph, Lemma Two dot Eleven gives the equivalent generating-series criterion
    $$g_{2k+1}\equiv g_k\pmod 2\quad\text{for every }k\ge 0.$$
    
    Singularity means $\det A_n=0$. Ordering the odd labels and then the even labels in increasing order gives the off-diagonal block
    $$B=(A_{2r-1,2s})_{1\le r\le\lceil n/2\rceil,\;1\le s\le\lfloor n/2\rfloor}.$$
    For a real matrix $M$, $\eta(M)=\dim_{\mathbb R}\ker M$, and $\eta(G_n)=\eta(A_n)$. The conjecture ranges over all such orders, series, and zero eigenvectors.

# Can a tensor probe detect the Goldbach Type II correlation?

**Independent mathematical review · 16 December 2026**

I do not have a proof of the uniform estimate. There is a concrete obstruction to two natural implementations of the proposed probe. The obstruction uses the actual Möbius coefficients. It holds before any bound on the price or height of a probe is imposed.

- **One perturbation for all prime components.** The matrix of the split logarithmic weights contains a negative identity submatrix of order $\gg N^{4/5}/(\log N)^2$ for infinitely many even $N$. A rank-one correction of the shared character matrix cannot reproduce it. This remains true for every positive integer power of the pairing, even if the power grows with $N$.
- **One perturbation for the aggregate.** High-order vanishing forces a root of specified multiplicity in a univariate polynomial. For universal pairing formulas with a single extra coordinate, §3.3 shows that the quoted Archimedean bound loses its entire potential saving after normalization.
- **Discarding the signs after splitting.** Even after combining all factorizations of each $k$, the absolute sum over reflected primes is $\gg N$ along an infinite sequence. Individual GRH-size character bounds have a separate obstruction in §5.

These are paper proofs. I have not checked the Lean declarations cited in the question or rerun a formalization. I use the hypotheses stated in Part II and specify where an extra hypothesis enters.

## 1. Which matrix must be represented?

Let $X=N/2$, $U=\lfloor N^{1/5}\rfloor$, and $a_m=\sum_{d\mid m,\ d>U}\mu(d)$. Write

$$
c_k=\sum_{\substack{mn=k\\m,n>U}}a_m\Lambda(n),\qquad
T_{\rm II}(N)=\sum_{k<X} c_k\Lambda(N-k).
$$

Let $\Phi=\varphi(N)$ and $K=\operatorname{diag}_{\chi\bmod N}(\chi(-1))$. We include the conjugation in the second vector, so all pairings below use ordinary transpose. For primes $q,p$ put

$$
x_q(\chi)=\sum_{\substack{\nu\ge1,\ q^\nu>U\\m>U,\ m q^\nu<X}}a_m\chi(mq^\nu),
\qquad
y_p(\chi)=\sum_{\substack{\beta\ge1\\ X<p^\beta<N}}\overline{\chi(p^\beta)}.
$$

The original vectors are $D=\sum_q(\log q)x_q$ and $\overline{P}=\sum_p(\log p)y_p$. The coefficients of the split expression are

$$
M_{qp}=\Phi^{-1}x_q^{\mathsf{T}}K y_p
=\sum_{\substack{\nu,\beta\ge1,\ q^\nu>U,\ m>U\\
 mq^\nu+p^\beta=N,\ X<p^\beta<N\\(p,N)=1}}a_m .
\tag{1}
$$

Indeed, the two arguments of the characters must be units and must add to a multiple of $N$. The size restrictions leave only $N$. The matrix $M$ has integer entries, although the vectors in its factorization have cyclotomic entries.

Write $T^\times$ for the Type II sum restricted to $(k,N)=1$. Then $T^\times=\sum_{q,p}M_{qp}\log q\log p$ exactly. The omitted part is $O_\varepsilon(N^\varepsilon)$, since a nonunit $N-k$ with nonzero weight must be a power of a prime dividing $N$. There are $O(\log^2 N)$ possibilities, and $|c_k|\le \tau(k)^2\log N$. In the even/odd projection of the unweighted character sum $\sum_\chi D_\chi\overline{P_\chi}$, the exact two values are $+\Phi T^\times/2$ and $-\Phi T^\times/2$. The unreflected term is zero by the disjoint half-intervals.

## 2. A rank lower bound from actual incidences

**Proposition 1.** For arbitrarily large even $N$, the matrix in (1) contains $-I_L$ with

$$
L\gg \frac{N^{4/5}}{(\log N)^2}.
\tag{2}
$$

The submatrix can be chosen using only primes $p>X$ for its columns and primes $q>\sqrt N$ for its rows.

**Proof.** Take a large integer $Y$. Choose three primes independently in the ranges

$$
3Y\le r\le4Y,\qquad Y^4\le q\le 2Y^4,\qquad 10Y^5\le p\le11Y^5.
$$

The integer $N=rq+p$ is even, belongs to $[13Y^5,19Y^5]$, and satisfies $p>rq$. Also $U<2Y<r$ and $q^2>N$. The prime number theorem gives $\gg Y^{10}/(\log Y)^3$ triples. Some single $N$ therefore has $\gg Y^5/(\log Y)^3$ triples. For this $N$ and a fixed $q$, choosing $r$ fixes $p$, so at most $O(Y/\log Y)$ triples have that $q$. There are $\gg Y^4/(\log Y)^2$ distinct $q$'s.

Choose one triple for each such $q_i$. The $p_i$ are distinct by unique factorization and the disjoint factor ranges. In column $p_i$ the only possible $q_j$ dividing $N-p_i=r_iq_i$ is $q_i$. No higher power of either large prime occurs. Finally $a_{r_i}=\mu(r_i)=-1$. Thus $M_{q_jp_i}=-\delta_{ij}$, proving (2). $\square$

A small check is $N=112$, $U=2$. Rows $(11,13,17)$ and columns $(79,73,61)$ give $-I_3$, since the three complements are $3\cdot11$, $3\cdot13$ and $3\cdot17$.

**Stability.** On this submatrix every matrix $R$ of rank at most $h<L$ satisfies

$$
\|{-I_L}-R\|_F^2\ge L-h.
$$

Restrict the squared Frobenius norm to an orthonormal basis of $\ker R$. Thus a relative Frobenius error at most $\eta<1$ requires $h\ge(1-\eta^2)L$. This bound applies to approximation of the matrix itself. It does not bound the error of a single weighted scalar contraction.

## 3. What the perturbation family forces

Write $J_j(a,b)=[z^j]F(a+zb)$ for the Taylor coefficient, over a characteristic-zero field. Suppose the vanishing hypothesis is

$$
J_i(a-e,b+t e)=0\quad(0\le i\le R)
\tag{3}
$$

for every scalar $t$, or at least $R+1$ distinct values. In the question one should take $R=\lfloor\theta'n\rfloor$ with the stated inclusive convention.

**Lemma 2.** For $j\le R$ the polynomial $h_j(u)=J_j(a+u e,b)$ satisfies

$$
(1+u)^{R+1-j}\mid h_j(u).
\tag{4}
$$

**Proof.** Write $F(a-e+zb+w e)=\sum_{i,k}d_{ik}z^i w^k$. Substitute $w=zt$. For each $s\le R$ the coefficient of $z^s$ is the zero polynomial $\sum_{k=0}^s d_{s-k,k}t^k$. Therefore $d_{ik}=0$ for $i+k\le R$. Setting $w=1+u$ proves (4). Conversely, divisibility for each $j\le R$ gives the same zero coefficients by expanding around $u=-1$, hence (3). $\square$

Only the degree **in the direction $e$** matters. If $\deg h_j\le R-j$ then $J_j(a,b)=0$. In particular, an affine dependence at order $j=1$ is impossible for a nonzero target once $R\ge2$. For $R=1$ a nonzero affine function is possible and must equal $h_1(0)(1+u)$.

### 3.1 Exact probes of the shared character matrix

For an order $j\le R$, suppose a common matrix correction $E$ acts in the $K$ slot, and along that line the proposed coefficient has the identity

$$
h_{j,qp}(u)=C_{qp}
 \left(\Phi^{-1}x_q^{\mathsf{T}}(K+uE)y_p\right)^\ell,
\qquad \ell\ge1,\quad C_{qp}\ne0.
\tag{5}
$$

Here $\ell$ denotes a positive integer power. The identity need only hold at $u=0,-1$ for the following rank argument. The assumption is that the construction works on **all** the indicated pairs, including the off-diagonal zeros. We do not assume that the entire form has degree $\ell$.

Vanishing at $u=-1$ implies $M_{qp}=\Phi^{-1}x_q^{\mathsf{T}}E y_p$ for each pair. The latter matrix has rank at most $\operatorname{rank}E$. Proposition 1 forces $\operatorname{rank}E\ge L$. In particular a single rank-one correction, or even a sum of $o(N^{4/5}/\log^2 N)$ such corrections uniformly in $N$, fails. For this conclusion (3) at $t=0$ suffices. With the full line identity and the full family, (4) further forces $R+1-j\le\ell$ at every nonzero entry.

A related argument covers corrections to the two vectors that depend separately on their indices. Write $\mathcal X$ for the matrix with rows $x_q^{\mathsf{T}}$, and $\mathcal Y$ for the matrix with columns $y_p$. If

$$
(\mathcal X-A)K(\mathcal Y-B)=0,
$$

then $\Phi M=A K\mathcal Y+(\mathcal X-A)K B$, so $\operatorname{rank} A+\operatorname{rank} B\ge L$. A separate unrestricted correction for every pair falls outside the argument.

The word “rank-one” must be checked against the actual encoding. A one-parameter direction $e$ in an arbitrary vector space need not have matrix rank one after decoding. The rank obstruction requires the indicated rank bound in the decoded slots. Lemma 2 requires no matrix structure at all.

### 3.2 A single aggregate and the cost of adapting to it

Put $x=D$, $y=\overline{P}$. If (5) is required only for these vectors, the condition at $u=-1$ reads $x^{\mathsf{T}}E y=x^{\mathsf{T}}K y$. Over $\mathbb C$, for $x,y\ne0$,

$$
\min_{\operatorname{rank}E\le1,\ x^{\mathsf{T}}E y=x^{\mathsf{T}}K y}
\|E\|_F
=\frac{|x^{\mathsf{T}}K y|}{\|x\|_2\|y\|_2}.
\tag{6}
$$

Cauchy–Schwarz gives the lower bound. Equality holds for
$E=(x^{\mathsf{T}}K y)\overline{x}\,\overline{y}^{\mathsf{T}}/(\|x\|_2^2\|y\|_2^2)$.
Thus even allowing arbitrary complex entries, a Frobenius budget $o(\Phi N/(\|x\|_2\|y\|_2))$ for such a correction already requires the desired cancellation. The displayed optimizer uses the unknown correlation. It provides no independent estimate and may fail every arithmetic price constraint. This calculation is specific to the stated norm.

**A stronger conditional statement.** Suppose $E$ has algebraic entries, and assume that the logarithms of distinct primes are algebraically independent over $\overline{\mathbb Q}$. This is the logarithm result reported in [the family 382 scope statement](https://github.com/openai/math/blob/main/lean/docs/382.md). Only independence of the quadratic monomials is needed. Rational linear independence of the logarithms follows from unique factorization.

Under this additional input the scalar equation $D^{\mathsf{T}}(K-E)\overline{P}=0$ already forces the same matrix identity on the submatrix of Proposition 1. Expand the equation as a quadratic polynomial in the prime logarithms. For $p>X$ there is no $x_p$ term since the left prime power is $<X$. Hence the coefficient of $(\log q)(\log p)$ is exactly $x_q^{\mathsf{T}}(K-E)y_p$, with no reversed term. It must vanish. This excludes even a single rank-one aggregate correction with algebraic entries in that model. It does not exclude transcendental corrections or merely approximate vanishing. The split result in §2 and §3.1 uses no logarithmic independence hypothesis.

### 3.3 A single extra coordinate can force vanishing, at a calculable cost

For $F(w,x,y)=w^s x^{\mathsf{T}}K y$, take $a=(\delta,x,0)$, $b=(0,0,y)$ and $e=(\delta,0,0)$ with $\delta\ne0$. Then

$$
F(a+zb)=z\delta^s x^{\mathsf{T}}K y,\qquad
F(a-e+z(b+t e))=z^{s+1}t^s\delta^s x^{\mathsf{T}}K y.
$$

The first coefficient represents the pairing, and the perturbed family vanishes through order $s$. Shrinking the extra coordinate multiplies the desired coefficient by exactly the same small factor. The following argument covers all homogeneous forms with this single extra coordinate and a universal readout.

**Proposition 3 (cost in the stated Archimedean estimate).** Let $F$ be a degree-$d$ form on the coordinates $(w,x,y)$ in the ordered-coefficient convention of Part II. Assume, for some positive integer $k$ and constant $C\ne0$, the polynomial identity

$$
[z^k]F(\delta,x,zy)=C(x^{\mathsf{T}}K y)^k
$$

for all $x,y$ at this one fixed $\delta\ne0$. Require (3) only at the actual input, with the pure coordinate shift above, and suppose the desired pairing there is nonzero. Take $k\le\theta d$, $R=\lfloor\theta'd\rfloor$, $\theta'\ge\theta$. Use the natural log budgets

$$
D_0\ge\log |I|,\quad dF_0\ge\log\max_i |f(i)|,\quad
e^H\ge\max\{|\delta|,\|x\|_\infty,\|y\|_\infty\},\quad
|\delta|\le e^{H-P}.
$$

Then applying the displayed Archimedean estimate of §II.4 alone to this coefficient, taking the $k$-th root and undoing the normalization, gives an upper bound on $|x^{\mathsf{T}}K y|/\Phi$ **at least as large as $e^{2H}$**. Directly bounding each term already gives $e^{2H}$.

**Proof.** Homogeneity fixes the coefficient for every $w$. Rescale all variables by $w/\delta$ and use the assumed polynomial identity to obtain

$$
[z^k]F(w,x,zy)=C(w/\delta)^s(x^{\mathsf{T}}K y)^k,\qquad s=d-2k\ge0.
$$

Consequently $h_k(u)=h_k(0)(1+u)^s$. By (4),
$s\ge R+1-k\ge\Delta$, where $\Delta=(\theta'-\theta)d$. The sum of absolute values of the ordinary monomial coefficients of $(x^{\mathsf{T}}K y)^k$ equals $\Phi^k$ by the multinomial theorem, since $K$ is diagonal with signs. Combining ordered coefficients into monomials can only decrease the sum of their absolute values. Hence

$$
\exp(d(D_0+F_0))\ \ge\ |I|^d\max_i |f(i)|
\ \ge\ |C|\,|\delta|^{-s}\Phi^k .
$$

Write $\mathcal B=d(D_0+F_0+4+H)-\Delta P$ for the quoted log upper bound. Since $P\le H-\log|\delta|$,

$$
\begin{aligned}
\mathcal B-\log|C|-k\log\Phi
&\ge 4d+2kH+(s-\Delta)(H-\log|\delta|)\\
&\ge 4d+2kH.
\end{aligned}
$$

The normalized bound is $\exp((\mathcal B-\log|C|)/k)/\Phi$, proving the claim. $\square$

This argument compares the **numerical right side of the estimate** with the trivial bound. It gives no lower bound for the correlation. The proof allows extra monomials in $F$. It assumes a single coordinate outside the two vectors and a pure shift of that coordinate. Several interacting extra coordinates, a different encoding or a sharper estimate require a separate analysis.

## 4. Absolute summation still fails after grouping the left side

**Proposition 4.** Unconditionally, for infinitely many even $N$,

$$
\sum_{\substack{X<p<N\\p\ {\rm prime}}}|c_{N-p}|\log p\gg N .
\tag{7}
$$

**Proof.** Choose a large $Z$ and primes $Z^{1/4}<r<Z^{1/3}$, $Z/r<q<2Z/r$, $3Z<p<4Z$. Put $N=rq+p\in(4Z,6Z)$. For large $Z$, both $r,q>U$ and $p>N/2$. The only contributing factorizations of $rq$ give $c_{rq}=-\log q-\log r=-\log(rq)$. The prime number theorem and partial summation give

$$
\#\{(r,q,p)\}\gg \frac{Z^2}{(\log Z)^2}
\sum_{\substack{Z^{1/4}<r<Z^{1/3}\\ r\ {\rm prime}}}\frac1r
\gg\frac{Z^2}{(\log Z)^2},
$$

since the reciprocal sum tends to $\log(4/3)$. For given $N,p$ the smaller factor $r$ and larger factor $q$ are unique. Each triple contributes $\gg(\log Z)^2$ to the sum of the left side of (7) over $N$. Averaging proves the claim. $\square$

Consequently, even a perfect evaluation of every inner sum at a fixed reflected prime, followed by a triangle inequality over those primes, cannot yield uniform $o(N)$. This proves a lower bound adequate for that obstruction without assuming the empirical $0.13N\log N$ law.

## 5. Testing the information supplied by individual character bounds

**Proposition 5 (under Dirichlet GRH).** Keep the actual $c_k$ and $D_\chi$. For every sufficiently large even $N$ there are real weights $w_j$ supported on units in $X<j<N$ with

$$
\begin{aligned}
0\le w_j&\le\log j,\qquad |\operatorname{supp}w|\asymp N/\log N,\\
\sum_j w_j&=P_{\chi_0},\qquad
\left|\sum_jw_j\chi(j)\right|\ll\sqrt N\log^2N\quad(\chi\ne\chi_0),\\
\sum_{k<X}c_k w_{N-k}&\le -cN\log N
\end{aligned}
\tag{8}
$$

for some absolute $c>0$. The weights are synthetic. In particular no claim of prime support in the $j$ variable is made.

**Construction.** Fix a nonzero smooth function $0\le f\le1$ compactly supported in $(1,2)$. Take all dyadic $A=2^a$ in $[N^{1/4},N^{1/3}]$ and put $B_A=N/(10A)$. At $j=N-rq$ for primes $r,q$ coprime to $N$, put

$$
v_j=\frac{\log r\log q}{\log N}\, f(r/A)f(q/B_A)
$$

on each box, and zero elsewhere. Nonzero entries have $N/10<rq<2N/5$, with $U<r<q$. The disjoint dyadic intervals for the smaller prime and unique factorization prevent double counting. Also $v_j\le(\log N)/4$. By the prime number theorem, writing $I=\int f(t)\,dt$,

$$
V=\sum_j v_j=\left(\frac{I^2}{120\log 2}+o(1)\right)N .
$$

Indeed, each box contributes $(I^2+o(1))N/(10\log N)$, and the number of boxes is $\log N/(12\log 2)+O(1)$. Omitting primes dividing $N$ costs at most $\log N$ in either prime factor sum.

For any nonprincipal character modulo $N$ we use

$$
\sum_{\ell\ {\rm prime}}(\log\ell) f(\ell/L)\chi(\ell)
\ll_f \sqrt L\log N
\tag{9}
$$

at the box scales. To see this, apply the smoothed explicit formula to the inducing primitive character. The nontrivial zeros on GRH contribute $\sqrt L$ times a sum of rapidly decaying Mellin weights, bounded by $O_f(\log N)$ by the unit-interval zero count $O(\log(N(2+|t|)))$. The remaining terms, the prime powers and the primes removed on passing to the imprimitive character fit this bound. By $\chi(N-rq)=\chi(-1)\chi(r)\chi(q)$, (9) bounds a single box by $O_f(\sqrt N\log N)$ after division by $\log N$. Summing the boxes gives the required bound.

To obtain the exact principal mass, let $u_{N-\ell}=\log\ell$ for primes $\ell<X$ coprime to $N$, zero elsewhere. Its mass $L_0$ and $P_{\chi_0}$ are both $(1/2+o(1))N$. Set

$$
w=v+\frac{P_{\chi_0}-V}{L_0}u.
$$

The multiplier lies in $(0,1)$ for large $N$. The two supports are disjoint. On the second support $\ell<N-\ell$, and the ordinary GRH prime sum estimate gives the required nonprincipal bound. The number of semiprimes per box is $O(N/\log^2 N)$, so both the support claim and the pointwise bound follow. Finally $c_\ell=0$ for primes and $c_{rq}=-\log(rq)$ on the first support. Hence the correlation equals $-V\log N+O(V)$, as required. $\square$

Replacing $v$ by $v/2$ and adjusting the multiplier again gives the same principal mass and a difference of order $N\log N$ in the two correlations. Their principal contributions are identical, so the discrepancy survives projection onto nonprincipal characters. This rules out proofs that use the right vector only through the support interval, nonnegativity, size, sparsity, principal mass and individual bounds in (8). It leaves open proofs using the actual prime support, additional identities between characters, or correlations across different moduli.

## 6. What follows for the original sum

Under the GRH reduction, for the full convolution $G(N)=\sum_{k=1}^{N-1}\Lambda(k)\Lambda(N-k)$,

$$
G(N)-N\mathfrak S(N)=2T_{\rm II}(N)+O_\varepsilon(N^{9/10+\varepsilon}).
\tag{10}
$$

The central term is $\Lambda(N/2)^2=O(\log^2 N)$. Thus the requested conclusion is equivalent, under that reduction, to an **additive** $o(N)$ error. A relative asymptotic alone need not give this precision because $\mathfrak S(N)$ is unbounded.

There is a quantitative substitute with exceptions. Taking Theorem 1.1 of [Zhou, Zou, Yang, Miao and Yang](https://hexagonmath.org/2612.01454v1) as input, under Dirichlet GRH the sum of $|G(N)-N\mathfrak S(N)|^2$ over $Z<N\le2Z$ is $\ll_\varepsilon Z^{19/8+\varepsilon}$. For any fixed $A>0$, (10) therefore gives

$$
\#\{Z<N\le2Z:\ 2\mid N,\ |T_{\rm II}(N)|>N/(\log N)^A\}
\ll_{A,\varepsilon} Z^{3/8+\varepsilon}.
$$

Indeed the error in (10) is smaller than the threshold for large $Z$. Divide the mean square by $(Z/(\log Z)^A)^2$ and absorb the logarithms. This uses the preprint as an external input. Its authors flag pending human review. It leaves individual exceptional integers uncontrolled.

The [form-factor paper](https://hexagonmath.org/2612.01049v1) needs finer information about the zeros than the leading term. [Li and Liu](https://hexagonmath.org/2612.01076v1) introduce a further spectral hypothesis. Neither provides the uniform bound sought here by the statements cited.

### Check of the reduction

For completeness, a short derivation of (10) follows. A subscript $\le U$ or $>U$ truncates a function by its argument, $*$ denotes Dirichlet convolution, and $\mathbf{1}$ is the constant function. Vaughan's identity in this normalization is

$$
\Lambda=\Lambda_{\le U}+\mu_{\le U}*\log
-\mu_{\le U}*\Lambda_{\le U}*\mathbf{1}
+(\mu_{>U}*\mathbf{1})*\Lambda_{>U}.
$$

The last term is exactly the given Type II term. The first term costs $O(U\log^2 N)$. In the next two terms, apply the GRH prime number theorem in progressions of moduli $d$ and $d\ell$, respectively. Here $d,\ell\le U$, and $\ell$ can be any prime power. Partial summation handles the logarithm. The combined errors are $O(\sqrt N U^2\log^C N)$ for an absolute $C$. For nonreduced progressions every contributing reflected integer is a power of a prime dividing $N$, costing only a power of $\log N$ per progression. The two main terms are

$$
X\sum_{\substack{d\le U\\(d,N)=1}}\frac{\mu(d)}{\varphi(d)}
\left(\log(X/d)-1\right)
-
X\sum_{\substack{d,\ell\le U\\(d\ell,N)=1}}
\frac{\mu(d)\Lambda(\ell)}{\varphi(d\ell)} .
\tag{11}
$$

For the logarithm the integral from $d$ to $X$ gives an extra $d/\varphi(d)$ per reduced modulus, covered by the errors above.

To evaluate (11), put

$$
A_N(s)=\sum_{(d,N)=1}\frac{\mu(d)}{\varphi(d)d^s}
=\frac{G_N(s)}{\zeta(1+s)},\qquad
G_N(s)=
\prod_{p\mid N}(1-p^{-1-s})^{-1}
\prod_{p\nmid N}\frac{1-p^{-s}/(p-1)}{1-p^{-1-s}} .
$$

At zero $G_N(0)=\mathfrak S(N)$ by the usual even Goldbach product. Thus $A_N(0)=0$ and $A_N'(0)=\mathfrak S(N)$. For $\ell=p^a$ coprime to $N$ use
$\varphi(d\ell)^{-1}=(1-\mathbf{1}_{p\mid d}/p)/(\varphi(d)\varphi(\ell))$.
This changes just the local factor at $p$ in $G_N$ to $1$, so the modified $A_N$ still vanishes at zero.

Here is the uniform tail justification. If $g_N$ denotes the Dirichlet coefficients of either version of $G_N$, then for every small $\eta>0$,

$$
\sum_{v\ge1}|g_N(v)|v^{1/2-\eta}\ll_\eta N^\eta .
$$

At $p\nmid N$ the absolute local excess is $O_\eta(p^{-3/2-\eta})$, and the product at $p\mid N$ is $\ll_\eta N^\eta$ since for all sufficiently large $p$ the factor is at most $p^\eta$. Under RH the classical Mertens bound and partial summation give $\sum_{u>t}\mu(u)/u\ll_\eta t^{-1/2+\eta}$ for $t\ge1$, with the same estimate up to a logarithm for the log-weighted tail. Convolve with $g_N(v)$, using the full value for $v>U$. The tails at $U$ for $A_N(0)$ and its derivative are $O_\varepsilon(N^\varepsilon U^{-1/2})$ after decreasing $\eta$ to absorb all logarithms. This is uniform in the modified prime. Since $\sum_{\ell\le U}\Lambda(\ell)/\varphi(\ell)\ll\log^2(2U)$, (11) equals $X\mathfrak S(N)+O_\varepsilon(N^{1+\varepsilon}U^{-1/2})$. Both errors have exponent $9/10$ for the prescribed $U$, which proves (10).

## 7. Recommendation

Keep character orthogonality as an exact accounting identity. For a proposed auxiliary form, first write the actual polynomial $h_j(u)$ and the factor by which its value must be divided. Then test (4), and state whether the correction is common to the split prime components and what rank it has after decoding. The negative identity submatrix is a concrete test for the latter claim.

A construction that mixes the variables nonlinearly, changes support away from the target, or encodes the two logarithmic weights jointly could evade these tests. It would still need an independent arithmetic estimate after normalization. I see no such estimate in the two stated tensor results. None of the obstructions above proves that all uses of arithmetic tensor geometry must fail.

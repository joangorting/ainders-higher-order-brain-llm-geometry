# Pairwise Geometry and O-Information Cannot Identify Interaction Order: A Formally Verified Five-Party Framework and Eight-Confound Audit of Macroscopic Human Brains and Language Models

**Anders Houlberg and Ainders Math Lab** · Ainders  
Ainders Math Lab · 15 December 2026 · Version 1.0.1  
[Software and numerical records](https://github.com/joangorting/ainders-higher-order-brain-llm-geometry) · [Verification guide](README.md) · [Contributions](AUTHORS.md)

[92 standalone Lean v4.34.1 files](lean) · [111 unique unconditional standard-axiom theorems](receipts/lean_111_unconditional.stdout) · [41/41 kernel checks](receipts/leanchecker.stdout) · [20/20 empirical JSON receipts](python/verify_empirical_receipts.py)

## Abstract

Can knowledge of every pair distribution and one multivariate entropy statistic determine whether five variables interact irreducibly? We construct two strictly positive laws with identical ten pair marginals and zero O-information. One factors over pairs. The other has a nonzero fifth-order log-linear contrast. The ambiguity extends throughout the attainable full-support range of two geometric summaries, a normalized four-point defect and a parity gap between five-point tours. We prove the full-support result on paper. In Lean we characterize the closed metric range and realize every point with ten independent binary sources, each visible at one or two sites. A maximum-entropy fit to all four-site marginals supplies the missing comparison. The difference between its O-information and that of the data equals three times the fifth-order Kullback–Leibler divergence. A cyclic ternary kernel across all 120 orders sees at most six of 32 directions. Axis reversals can recover all 32 under a nonvanishing Walsh condition. Linear and quadratic entropy bounds certify fitting accuracy independently of convergence.

Four human cohorts contributed 257 participants. In propofol EEG, both reference-specific median intervals lay within the chosen materiality band. Resting EEG depended on preprocessing, clinical differences appeared in pair fits and pooled fMRI showed no detectable fifth-order phase excess. We audit eight confounds in interpreting these observations and language-model activations. A stationary counterexample has zero instantaneous fifth-order divergence despite persistent fifth-order autocorrelation. The v1.0.1 audit samples one fixed position per article from 28,230 distinct eligible WikiText-103 paragraphs. Token-frequency conditioning attenuates all four headline pooled binary e-values under a common training tilt in 44 of 44 paired comparisons. Separate tilts retain evidence for Qwen norms in 7 of 11 overlapping splits at the threshold of 20. These tests establish neither a causal mechanism nor a distinction between brains and language models.

## 1. What is identified?

Let $V=\{0,1,2,3,4\}$ and write $H_A=H(X_A)$ and $-i=V\setminus\{i\}$. With a consistent logarithm base, define

$$
\Omega(P)=3H_V+\sum_{i\in V}H_i-\sum_{i\in V}H_{-i},
\qquad d_{ij}=2H_{ij}-H_i-H_j.
$$

The first quantity is O-information [1], the difference between total correlation $\sum_i H_i-H_V$ and dual total correlation $\sum_i H_{-i}-4H_V$. The second is variation of information (VI) for discrete variables. It is the sum of two conditional entropies. We use bits for geometric constructions and nats for fits and divergences. A change of entropy units scales all VI lengths by a common factor.

For a positive law on a finite product alphabet, **order at most $k$** means that $\log P(x)$ is a sum of functions of at most $k$ coordinates, including a constant. A pairwise factorization has order at most two. An irreducible fifth-order interaction excludes every representation of order at most four. The definition concerns the observed variables. Latent inputs, nonlinear transformations and mixing can all change the order of the observed law.

The connected-information hierarchy [2] asks how much entropy is lost when successively larger marginals are fixed. Pairwise fits have long been studied in neural populations [3] and resting-state imaging [4]. O-information, partial entropy decomposition and measures of information dynamics answer different questions [1,5–10]. In particular, evidence of synergy in a decomposition need not imply a nonzero fifth-order log potential. The same distinction matters in work on anaesthesia [11,12] and on learning in language models [13].

We ask three questions in sequence.

1. Which pairs of geometric scores can a metric produce, even with no source shared among more than two sites?
2. Can **all** pair distributions and $\Omega$ agree across two different interaction orders when every cell is positive?
3. Which apparent fifth-order effects survive changes to the observation, reference law, sampling unit and input distribution?

Sections 2–3 give the population results. Section 4 derives the projection identity called `theorem5` or `thm5` in the numerical records and studies what signed kernels, axis choices and fit certificates identify. Section 4.7 distinguishes a phase comparison from a finite-sample test. Sections 5–9 apply these distinctions to recordings and model outputs. Appendix A separates the tensor results and a secondary visibility calculation from biological interpretation. Appendices B–C specify the formal and numerical checks.

**Eight-confound summary.** We use “confound” for a source of misleading interpretation, including limitations of a statistic or computation. The first six concern what is measured and how it is compared. The last two concern which observations can be treated as independent and which populations have been pooled.

| # | Confound | What the control shows | Paper |
| ---: | --- | --- | --- |
| 1 | Lower-order structure in pair geometry and O-information | Identical pairs and $\Omega=0$ permit different orders. Matching all four-site marginals isolates $I_5$. | §§2–4.3 |
| 2 | Reference, filtering and spatial mixing | EEG changes depend on the reference and band. Pair fits already capture much of the observed shift. | §§5–7 |
| 3 | Probe choice, axis signs and discretization | A signed kernel can miss entire directions. Reversing a PC or changing the number of bins can change the conclusion. | §§4.4–4.5, 8.1–8.2 |
| 4 | Incomplete maximum-entropy fits | Feasibility and entropy bounds distinguish a measured increment from residual fitting error. Several ternary fits miss tolerance. | §§4.6, 6.3, Appendix C |
| 5 | Marginal distributions in phase surrogates | Rank Gaussianization removes the shared across-layer PC1 divergence detections. | §8.3 |
| 6 | Token order and segment boundaries | Shuffling preserves some excesses. Dropping first positions removes the shared raw PC1 detections. | §§8.1–8.4 |
| 7 | Temporal fifth-order autocorrelation | Persistent five-vector dependence can drive extreme phase ranks with $I_5=0$ at each time. Use independent sampling units. | §4.7 |
| 8 | Input-level common-cause mixing | Token-frequency strata weaken all four large pooled binary results under a common tilt. Qwen norms retain evidence with separate tilts. | §8.5 |

## 2. Five-point geometry

### 2.1 Tours and quartets

For a symmetric real array $d$ and a permutation $\pi$ of $V$, set $L_d(\pi)=\sum_{j=0}^4d_{\pi(j),\pi(j+1\bmod 5)}$. Both rotation and reversal preserve permutation parity. Each of the two classes therefore has six undirected tours. Write

$$
E=\max_{\pi\ \mathrm{even}}L_d(\pi),\quad O=\max_{\pi\ \mathrm{odd}}L_d(\pi),
\quad M=\max(E,O),\quad m=|E-O|,\quad s=1-\frac{\min(E,O)}{M}=\frac mM \quad(M>0).
$$

We reserve $P$ for a probability law and use $M$ for the peak called `peak` in Lean. Odd relabeling exchanges $E$ and $O$. The absolute gap and $s$ are invariant. The code name `pentagramSynergy` denotes this geometric score. We make no inference of information-theoretic synergy from its value.

For each quartet form the three sums of distances along opposite edges. Subtract the second largest from the largest, counting ties. Let $Q$ be the maximum of the five gaps and $D$ the diameter. For a metric, set $t=Q/D$. Normalized Gromov hyperbolicity in the structural comparison is $\delta/D=t/2$. The unsubscripted $Q$ is a length. Below, $Q_k$ denotes a probability law.

**Theorem 1 (quartet budget, Lean).** Suppose $d$ is symmetric and $\Delta_i\ge0$. For every $a,b,c,e$ different from $i$, repetitions permitted, assume

$$
d_{ab}+d_{ce}\le\max(d_{ac}+d_{be},d_{ae}+d_{bc})+\Delta_i.
$$

Then $5m\le2\sum_i\Delta_i$. For the wire distance of a five-party spectral point over any field, the strengthened conclusion is

$$
5m\le\min\left\{(3-\sqrt5)M,\ 2\sum_i\Delta_i\right\}.
$$

*Proof outline.* Orient a winning tour. On any four consecutive sites, one alternative pairing gives the length change of an adjacent swap. The swapped tour has opposite parity. If that branch supplies the four-point bound, the loss is at most the corresponding slack. If two consecutive comparisons both take the other branch, adding them bounds the loss by the two slacks using a third opposite-parity swap. Summing the five consecutive bounds charges each slack twice. The spectral branch uses the two comparison inequalities between opposite tours in the companion formalization [29]. Both bounds apply to the same point. $\square$

A symmetric array satisfying the Buneman condition [16] has $\Delta_i=0$ everywhere. Both $m$ and, for $M>0$, $s$ vanish. The same zero conclusions hold for symmetric ultrametrics and line distances. For a metric one may use the actual gap off each omitted site, since repeated indices add no violation. The spectral ceiling for $M>0$ is $g_{\ast}=(3-\sqrt5)/5$. The CAT(0) comparison background is [17,18]. Passing a single inequality does not establish an embedding.

For the cyclic array with perimeter $d_1$ and chord $d_2$, $0<d_1<d_2$, enumeration gives

$$
E=2d_1+3d_2,\qquad O=5d_2,\qquad
s=\frac25(1-d_1/d_2)>0,\qquad
s\le g_{\ast}\ \Longleftrightarrow\ d_2/d_1\le\varphi=\frac{1+\sqrt5}{2}.
$$

The regular Euclidean pentagon with $d_1=1,d_2=\varphi$ attains $g_{\ast}$. The graph cycle with $d_1=1,d_2=2$ attains $1/5$. The array formula itself needs no triangle hypothesis. The ratio test alone is not a classification of curvature.

### 2.2 The sharp joint range

**Theorem 2 (metric range and source realization, Lean).** For a metric on five distinct labeled points, the feasible pairs are precisely

$$
0\le t\le 1,\qquad 0\le s\le F(t),\qquad
F(t)=\min\left\{\frac{t}{1+3t},\frac{2-t}{8-t},\frac{4-3t}{16-8t}\right\}.
$$

The active branches change at $1/2$ and $4/5$, in the order displayed. The maximum of $F$ is $1/5$, attained only at $t=1/2$, and $F(1)=1/8$. Every pair in this region occurs at diameter one for the VI metric of five classical observations with $\Omega=0$. Ten independent Bernoulli sources suffice. Each source is read by one or two sites.

*Upper bound.* Relabel so that $01234$ is a winning tour. On $0123$ put $U=d_{01}+d_{23}$, $V'=d_{02}+d_{13}$, $W=d_{03}+d_{12}$. The adjacent swap gives $U-V'\ge m$, also at each rotation. If $m>Q$, the competing sum must obey $U-W\le Q$. Adding the latter inequalities at offsets two and three bounds $U-V'$ at offset zero by $2Q$. Thus $m\le 2Q$ in either case.

The remaining inequalities, certified by `localFaces` and its rotations in [Bound62](lean/astra62/Bound62.lean), are

$$
Q\le D,\qquad 2D+3m\le M,\qquad 4m+2Q\le M,\qquad
3m+2Q\le4D,\qquad 2m+3Q\le4D.
$$

In each rotation $V'\le U$ leaves only $U$ or $W$ as a largest sum. The two cases use the triangle inequalities and the six opposite-tour upper bounds. Bounding $d_{01}$ and $d_{02}$ by $(M-3m)/2$ and rotating covers the diameter. Now $m/M\le m/(2D+3m)$ gives the first branch with $m\le2Q$. For $Q>0$, use $m/M\le m/(4m+2Q)$ with the last two upper bounds on $m$ to obtain the other branches. At $Q=0$ the gap vanishes. Direct comparison gives the two knots and the maximum.

*Attainment.* A cut $A$ contributes its weight to $d_{ij}$ exactly when one of $i,j$ lies in $A$. Here are the six weight vectors used in [Realize62](lean/astra62/Realize62.lean). A string such as 02 denotes the set $\{0,2\}$.

| Point | 0 | 1 | 2 | 3 | 02 | 03 | 12 | 13 | 14 | 24 | $t$ | $M$ | $m$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| B | 0 | 0 | 0 | 0 | 1/4 | 1/4 | 0 | 1/4 | 1/4 | 1/4 | 1/2 | 5 | 1 |
| C | 0 | 0 | 0 | 0 | 1/5 | 2/5 | 0 | 1/5 | 1/5 | 1/5 | 4/5 | 24/5 | 4/5 |
| D | 0 | 0 | 0 | 0 | 1/4 | 1/2 | 0 | 1/4 | 0 | 0 | 1 | 4 | 1/2 |
| L | 1/2 | 1/2 | 1/2 | 1/2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| R | 0 | 0 | 0 | 0 | 1/4 | 1/4 | 1/4 | 1/4 | 0 | 0 | 1 | 7/2 | 0 |

All satisfy a common system of linear inequalities. Edge 01 witnesses diameter one, quartet 0123 realizes the gap, and tours 01234 and 01432 witness the two parity maxima. Interpolate consecutively along A–B–C–D for the upper boundary and L–R for the lower. At fixed $t>0$ the lower peak is $z=4-t/2$. Give the upper witness of peak $M$ and gap $m$ weight $u=sz/(m-sM+sz)$ and the lower witness weight $1-u$. The new ratio is $um/(uM+(1-u)z)=s$. Every distance is at least $t/4$. Use L at zero because A alone is degenerate.

*Information realization.* Each nonnegative weight is at most one since it enters some distance. By continuity, a Bernoulli variable can have exactly that entropy in bits. Take the ten variables independent and let each site read its incident variables. A subset sees each visible source once. Its observed cell probability is the product of the visible bit probabilities, and its entropy is their entropy sum. VI then equals the weighted cut distance. The coefficients in $\Omega$ are $3+1-4=0$ for a private bit and $3+2-5=0$ for a bit shared by two sites. This proves attainment. The metric bound supplies the reverse implication. $\square$

The construction matches the **two scores** of any prescribed metric. It need not match all ten distances of that metric. The source space has $2^{10}$ words, some possibly of zero mass. Exact copies can constrain the support of the observed variables. Section 3 removes that constraint.

### 2.3 A Gaussian comparison

For a positive-correlation tree parameterized by $r_{ij}=\exp(-d^{\rm tree}_{ij})$, the transformation $-\log r_{ij}$ recovers the given distance. Lean checks the log–exp identity and the two zero conclusions assuming symmetry, the Buneman condition and a positive peak. This does not imply that VI or every other transform of a tree-structured law is additive on a tree.

For the unit-variance Gaussian chain with $\Sigma_{ij}=\rho^{|i-j|}$ and $0<\rho<1$, the innovation representation gives determinant $(1-\rho^2)^4$. Deleting an endpoint leaves $(1-\rho^2)^3$. Deleting an interior point replaces two single steps by one two-step transition, giving $(1-\rho^2)^2(1-\rho^4)$. Substitution into the Gaussian entropy formula yields

$$
\Omega_{\rm G}=\tfrac12\left(3\log\det\Sigma-\sum_i\log\det\Sigma_{-i}\right)
=\tfrac32\log\frac{1}{1-\rho^4}>0.
$$

The distances $|i-j|(-\log\rho)$ lie on a line, so $m=s=0$. The determinant derivation is on paper. Lean simplifies the specified log expression and proves positivity and both zeros. A positive O-information value can thus accompany a pairwise chain.

## 3. Positive laws with matching pair marginals and O-information

This section gives paper proofs. The finite sign and ring checks in [controls.py](python/controls.py) use rational arithmetic. The continuity and small-entropy arguments extend beyond those checks.

### 3.1 An explicit binary example

**Theorem 3 (matched positive laws, paper proof).** There exist strictly positive binary five-site laws $I$ and $B$ such that $I$ is a product, $B$ has an irreducible fifth-order interaction, every pair marginal agrees and $\Omega(I)=\Omega(B)=0$.

*Proof.* Take $p=1/256$ and $I=\mathrm{Bernoulli}(p)^{\otimes5}$. Define $R$ by its mass **per word** of Hamming weight $w$,

$$
R(x)=\begin{cases}
(1-p)(1-4p)&w=0,\\
p(1-p)&w=1,\\
p^2&w=5,\\
0&\text{otherwise}.
\end{cases}
$$

The masses sum to one. Each bit has success probability $p$ and each pair has joint success probability $p^2$. Thus $B_\lambda=(1-\lambda)I+\lambda R$ matches all ten pair tables of $I$, and every cell is positive for $0<\lambda<1$.

The following signs are certified with rational intervals of width below $10^{-24}$ nats. Only the displayed entropy approximations are rounded.

| $\lambda$ | $\Omega(B_\lambda)$ in nats | Certified sign |
|---:|---:|:---:|
| 0.1705277346 | $-7.632513066464\times10^{-16}$ | $-$ |
| 0.1705277347 | $+2.265440656276\times10^{-15}$ | $+$ |

For each logarithm, scale by powers of two to $x\in[1,2]$ and put $u=(x-1)/(x+1)$. Integrating the geometric series bounds $\log x$ below by $2\sum_{j=0}^{25}u^{2j+1}/(2j+1)$ and bounds the remaining tail above by $2u^{53}/(53(1-u^2))$. Round the endpoints outwards on a grid of spacing $10^{-30}$ before combining terms. Continuity supplies an interior root $\lambda_{\ast}$, with no uniqueness or rationality assumption.

Consider the alternating log contrast $C(P)=\sum_x(-1)^{w(x)+1}\log P(x)$. Every function of a proper subset cancels by summation over a missing coordinate. Write $c=\lambda/(1-\lambda)$. Removing the product law and a constant gives

$$
C(B_\lambda)=\log(1+c p^{-3})+5\log(1+c(1-p)^{-3})
-\log\left(1+c\frac{1-4p}{(1-p)^4}\right)>0.
$$

Indeed $p^{-3}>(1-4p)/(1-p)^4$ and the middle term is positive. Take $B=B_{\lambda_{\ast}}$. The contrast excludes every order-four representation while the matched pair tables fix all pair-derived distances. $\square$

### 3.2 A positive ring above the geometric ceiling for spectral points

Place five independent links around a cycle. On each, send a fair bit through a binary symmetric channel with crossover $1/32$. Each site observes its incoming noisy bit and its outgoing bit. All $4^5$ joint cells have positive mass and each site is uniform on four symbols. The density factors over edges. Componentwise additivity gives $\Omega=0$ because each component occupies at most two sites. The exact enumeration also cancels the coefficients of $\log 2$ and $\log 31$ separately.

For binary entropy $h$ in bits the two VI distances are $2+2h(1/32)$ and $4$. Hence

$$
s=\frac{1-h(1/32)}5\in(0.15987553,0.15987554).
$$

Append the independent block $I$ or the interacting block $B$ from Theorem 3 independently of the links. Each off-diagonal VI increases by $2h(p)$. Both laws have eight symbols per site with nonuniform marginals, identical pair laws and zero O-information. Their common score satisfies

$$
s=\frac{1-h(1/32)}{5(1+h(p)/2)}\in(0.15698123,0.15698124).
$$

Both intervals lie strictly above $g_{\ast}$. A pairwise model alone can cross this geometric threshold. Fixing every link coordinate exposes the fifth-order log contrast in the other law.

### 3.3 The full-support range

**Theorem 4 (strict range, paper proof).** Among five nonconstant finite variables of full joint support, the possible VI score pairs are exactly

$$
\{(0,0)\}\ \cup\ \{(t,s):0<t<1,\ 0\le s<F(t)\}.
$$

Every such pair occurs for two positive laws with identical ten pair distributions and $\Omega=0$, one pairwise and one with an irreducible fifth-order interaction. At most 32 symbols per site suffice. Alphabet sizes and marginal probabilities may vary with the target.

*Necessity.* The triangle slack $d(X,Y)+d(Y,Z)-d(X,Z)$ equals $2H(Y\mid X,Z)+2I(X;Z\mid Y)$. Full support and nonconstancy make the first term positive. Subtract a sufficiently small $\epsilon>0$ from every off-diagonal length. The result remains a metric with diameter $D-\epsilon$, peak $M-5\epsilon$ and unchanged $m,Q$. Applying the inequalities of §2 gives $Q<D$, $M>2D+3m$ and $M>4m+2Q$. For $m>0$ this makes each of the three ratio bounds strict. For $m=0$ and $t>0$ use $F(t)>0$. If $t=0$, Theorem 1 forces $m=0$.

*Introducing private entropy.* For a strict target with $t>0$, choose $\rho<1$ sufficiently close to one that $t'=t/\rho<1$. Scale the upper and lower cut witnesses at $t'$ by $\rho$, then add a singleton cut of weight $(1-\rho)/2$ at **each** site. This adds $1-\rho$ to every off-diagonal length. The resulting diameter is one and the quartet gap is $t$. The lower score remains zero and the upper tends to $F(t)$ as $\rho$ tends to one. Choose $\rho$ so the latter exceeds $s$. Interpolating the two witnesses preserves the maximizing quartet and tours, so the ratio passes through $s$. All private weights lie strictly between zero and one and every edge weight is below one. At the origin use five singleton weights of $1/2$.

*An auxiliary block of arbitrarily small entropy.* We need the binary construction at arbitrarily small $p$. For $n=4,5$, the projection $R_n$ has masses $(1-p)(1-(n-1)p)$, $p(1-p)$ on each singleton, and $p^2$ on the all-ones word. Expanding the finite entropy in nats gives

$$
H(R_n)=np\log(1/p)+np+(2-n)p^2\log(1/p)+O(p^2).
$$

Thus $\Omega(R)=p^2\log(1/p)+O(p^2)>0$ for small $p$. Write $I_n$ for the corresponding product law and $D_n(\lambda)=D_{\rm KL}((1-\lambda)I_n+\lambda R_n\Vert I_n)$. Fixed one-site marginals imply $\Omega(B_\lambda)=-3D_5(\lambda)+5D_4(\lambda)$. Both divergences and their first derivatives vanish at zero. Twice differentiating gives

$$
D_n''(0)=\sum_x\frac{R_n(x)^2}{I_n(x)}-1
=(1-p)^{2-n}(1-(n-1)p)^2+np(1-p)^{3-n}+p^{4-n}-1.
$$

Here $D_5''(0)\sim1/p$ whereas $D_4''(0)$ stays bounded. Hence $\Omega(B_\lambda)$ is negative immediately to the right of zero for sufficiently small $p$ and positive at one. Continuity gives a positive full-support root mixture. The contrast proof in §3.1 still applies. Both auxiliary laws contribute the same arbitrarily small singleton entropy $h(p)$ in bits.

*Positive pair factors.* Reserve $h(p)$ at each site from its private weight, leaving positive slack. For each positive edge weight $w$, choose equal binary marginals with entropy $w+\eta<1$, taking all $\eta>0$ small enough to fit the private budgets at both endpoints. Mix perfect copying with independent sampling of those marginals. Mutual information varies continuously from $w+\eta$ to zero, so an interior mixture has information exactly $w$ and full support. The link contributes $2\eta$ to VI between its endpoints and $w+\eta$ between an endpoint and an outside site. This realizes its doubleton cut plus a singleton cut of weight $\eta$ at each endpoint.

Make the links independent, skip zero weights and fill each remaining private weight with an independent binary variable. Append either reserved block. Entropies add across independent components and both blocks are pairwise independent, so both models have the same pair laws, VI matrix and zero O-information. Fixing all other coordinates recovers the nonzero log contrast of the interacting block. No site has more than three incident weighted links, one private bit and one auxiliary bit. All joint outcomes in these product alphabets have positive mass. $\square$

## 4. What four-site matching adds

### 4.1 An order-specific entropy comparison

Let $Q_k$ maximize entropy subject to all $k$-site marginals of a positive finite law $P$. The feasible set is compact and contains $P$. Strict concavity gives uniqueness. A boundary maximizer would gain entropy on moving a short distance toward $P$ because of the infinite one-sided derivative at zero. At an interior maximum the entropy gradient is orthogonal to the kernel of the marginal map. Its row space consists of sums of functions on the specified subsets, so $\log Q_k$ has order at most $k$. In particular $Q_1$ is the product of the one-site laws and $Q_5=P$.

**Theorem 5 (projection identity, paper proof).** If $Q_4$ is positive, matches the five four-site marginals of $P$ and has log density of order at most four, then

$$
\boxed{\Omega(Q_4)-\Omega(P)=3[H(Q_4)-H(P)]=3D_{\rm KL}(P\Vert Q_4).}
$$

*Proof.* Every one-site and four-site term cancels in the first difference. Each summand of $\log Q_4$ has equal expectation under the two laws, so $-\mathbb E_P\log Q_4=H(Q_4)$. Subtract $H(P)$. $\square$

The connected increments $I_k=H(Q_{k-1})-H(Q_k)$ for $k=2,\ldots,5$ sum to total correlation. In exact arithmetic $I_5=D_{\rm KL}(P\Vert Q_4)$, denoted $K_5$ below and `KL5` in most files. The bridge file indexes divergences by fitted order, so its `KL4_irreducible_5way` is the same quantity. It vanishes exactly for order at most four. The matched laws of §3 cannot also agree on all four-site marginals, since they would then share a projection and a value of $\Omega$, forcing both divergences to vanish.

### 4.2 Signed contrasts and bounds

For a fixed score $g$ on the joint alphabet define $z=\sum_x(P-Q_4)(x)g(x)$. This is a linear contrast against the fitted law. At $K$ symbols per site the subspace with zero four-site marginals has dimension $(K-1)^5$ by taking the tensor product of the zero-sum subspaces. Thus one direction can miss a residual at $K=3$. For $K=2$ this subspace is one-dimensional and the parity product spans it.

The following finite inequalities specify what the formalization supplies.

- **Matched perturbations.** For a finite outcome set let the control columns $A_c$ include the constant one. If $\sum p=1$, $\sum w A_c=0$ for every $c$, $\sum wg>0$, $\epsilon>0$ and $|\epsilon w(x)|<p(x)$ everywhere, then $p\pm\epsilon w$ are positive probability laws agreeing on the control expectations. The plus law has strictly larger score expectation. This linear lemma does not impose the nonlinear $\Omega$ constraint.
- **Common quartet budget.** For symmetric outcome arrays satisfying Theorem 1 pointwise, put $b(x)=\sum_i\Delta_i(x)$. Nonnegative weights $p,q$ with $\sum pb=\sum qb$ satisfy $5|\sum(p-q)m|\le2\sum pb$. Both weighted gaps lie between zero and the same upper bound.
- **Residual variation.** For arbitrary real weights, if $\sum(p-q)g=\sum(p-q)r$ and $2|r(x)|\le R$ everywhere, then $2|\sum(p-q)g|\le R\sum|p-q|$. With probability laws, remove any matched nuisance and center the remaining score at its midrange to obtain $|z|\le R\,\mathrm{TV}$.
- **Entropy cost.** Given $|z|\le R\,\mathrm{TV}$, Pinsker's $2\,\mathrm{TV}^2\le K_5$ in nats and the identity $\Omega(Q_4)-\Omega(P)=3K_5$, Lean derives $6z^2\le R^2[\Omega(Q_4)-\Omega(P)]$. The last two premises are inputs to `Brain.entropy_cost`.

### 4.3 The binary numerical bridge

[The bridge](python/verify_astra62_ipf_bridge.py) uses $\lambda=0.170527734625$ inside the certified bracket. It fits $Q_2,Q_3,Q_4$ by iterative proportional fitting (IPF) from uniform mass. Each update multiplies a cell by the target-to-current marginal ratio. The maximum absolute discrepancy is tested after each sweep against $10^{-14}$, with a limit of 5,000 sweeps. The [recorded maximum absolute difference](results/astra62_ipf_bridge.json) over the ten input pair tables was 1.1102230246251565e-16. The exact root comes from Theorem 3. A finite decimal and floating-point entropy evaluations cannot certify equality to zero.

| Quantity | Product $I$ | Mixture at the interior decimal |
| --- | ---: | ---: |
| $\Omega(P)$ | -5.551115123125783e-17 | 2.0816681711721685e-16 |
| $\Omega(Q_2)$ | -5.551115123125783e-17 | 1.1102230246251565e-16 |
| $\Omega(Q_4)$ | -5.551115123125783e-17 | 5.110342778114063e-08 |
| $D_{\rm KL}(P\Vert Q_2)$ | 0.0 | 3.8459198813191535e-05 |
| $D_{\rm KL}(P\Vert Q_3)$ | 0.0 | 9.14762746385756e-07 |
| $K_5$ | 0.0 | 1.7034474514285994e-08 |
| $e_\Omega$ | 0.0 | 4.030115834198238e-15 |
| $\Gamma_{\rm diff}$ | 0.0 | 1.1810841205051048e-07 |
| Logged contrast | 2.842170943040401e-14 | -15.81157944240124 |
| $Q_4$ marginal error | 0.0 | 8.407676900506661e-15 |
| $Q_4$ sweeps | 1 | 38 |
| Minimum input mass | 9.094947017729282e-13 | 1.9237216080966846e-10 |

In this table $\Gamma_{\rm diff}$ is the change from $Q_4$ to $P$ in the expectation of $\prod_i(2x_i-1)$. The program subtracts the positive-parity log sum from the negative-parity log sum. With five factors its logged contrast is therefore **$-C(P)$** in our convention. The product law has exact contrast zero. The tiny numerical remainder is roundoff. The separation is in the projection residual and parity contrast. The pairwise pentagram score necessarily agrees on these two laws.

### 4.4 What all 120 channel orders can miss

A cyclic **state kernel** is a function $g$ on the 243 ternary outcomes invariant under cyclic shifts of the sites. It acts on a signed table $r$ by $\langle r,g\rangle=\sum_x r(x)g(x)$. Here $r$ has zero line sums, equivalently zero four-site marginals, as for $P-Q_4$. This is a different operation from evaluating the tour gap on one pair-distance matrix in §2.

**Theorem 6 (cyclic rank obstruction).** For any fixed cyclic $g$, the 120 functionals $r\mapsto\sum_x r(x)g(x\circ\sigma)$ span at most **6 of 32** independent directions. Subtracting the pooled mean leaves at most **5**. No reflection symmetry is required.

*Derivation from the Lean identities.* For $b\in\{0,1\}^5$ put $e_b=\bigotimes_i(\delta_{b_i}-\delta_2)$. These tables evaluate to the coordinate vectors on binary cells. A zero line sum determines the entry at symbol 2 from those at 0 and 1. Applying this successively gives $r=\sum_b r(b)e_b$ (`Ternary.coordinates`). A traversal and its star, obtained by stepping by twos, have an order-independent score sum $C$ (`Ternary.complement`). Thus the orbit mean is $C/2$. By `Ternary.six` each score is one of the six representatives starting with $01$ or $C$ minus one of them. The sums over even and odd permutations of the last three labels agree (`Ternary.alternating`). Centering preserves that relation and turns complementary scores into negatives. At most five centered representatives are independent, with at most one more direction from the mean. $\square$

The obstruction persists even if **every** cyclic kernel is available. Write $S=\sum_i x_i\bmod 3$, $h_i(x)=\mathbf1\{S+x_i\equiv0\bmod 3\}$ and $P_t=(1+t(h_0-h_1))/243$ for $0<t<1$. Each $h_i$ sums to one along each line. Cyclic transitivity makes their scores equal under every reordering. Hence $P_t$ is strictly positive, has uniform proper marginals and agrees with uniform on all these scores (`Ternary.invisible`). Uniform maximizes entropy on this fiber, yet `Ternary.divergence` gives

$$
I^{(5)}(P_t)=I_5(P_t)=\frac{2}{9}\big[(1+t)\log(1+t)+(1-t)\log(1-t)\big]>0.
$$

[Integer elimination](receipts/astra63_exact.stdout) attains ranks 6 and 5 for the cyclic average of the Cambridge kernel and its centered orbit. The literal binary64 array has rank 27 over the rationals. It differs from its cyclic average by at most $14/5629499534213120$ per cell. Those extra directions depend on roundoff.

### 4.5 Uncorrelated axes, parity and Walsh recovery

**Theorem 7 (lifting and orientation in arbitrary dimension $n$).** Let $P$ be strictly positive on $\{0,1,2\}^n$ with each one-site marginal uniform. For **any** positive diagonal covariance $D$, `Axes.lift` constructs centered real variables with covariance $D$ whose coordinate thresholds recover $P$ exactly.

In a cell of probability $p$, multiply the codes $(-1,0,1)$ by a common random factor equal to $(2-p)/p$ with conditional probability $p/(4-3p)$ and $1/2$ otherwise. Its first two conditional moments are $1$ and $1/p$. Balance centers the variables, and the second moment cancels the cell weight in every cross-product. Positive coordinate rescaling gives the prescribed variances while preserving separated bins. Distinct descending variances make these population principal components. The Gaussian covariance formula then gives $\Omega_{\rm G}=0$ identically, with higher-order ternary dependence unrestricted within the stated class.

In the next two identities, $r$ is a signed table whose $(n-1)$-site marginals all vanish. Each line sums to zero.

**Binary axes.** A binary table with zero line sums is exactly $r(x)=r(0)(-1)^{\sum_i x_i}$ (`Axes.binary`). For any fixed linear score $\Gamma$, permuting sites preserves the score and reversing a subset $s$ multiplies it by $(-1)^{|s|}$ (`Axes.binaryOrbit`). In particular one axis reversal negates it. A binary linear score cannot distinguish different cycle orders.

**Ternary axes.** Let $T_s$ swap $0$ and $2$ on the axes indicated by $s\in\{0,1\}^n$. Put $\Gamma_s=\langle r,g\circ T_s\rangle$ and $a_s=r(2s)$. For binary $m$ let $\phi_m$ be the product of $(1,-2,1)$ at zeros of $m$ and $(1,0,-1)$ at ones. Set $d_m=\langle\phi_m,g\rangle$ and $W_{ms}=(-1)^{m\cdot s}$. The Walsh transform diagonalizes these scores, $(W\Gamma)_m=(Wa)_m d_m$. If every $d_m\ne0$, `Axes.recovery` and `Axes.energy` give

$$
2^n r=\sum_m\frac{(W\Gamma)_m}{d_m}\phi_m,\qquad
4^n\lVert r\rVert_2^2=\sum_m\lVert\phi_m\rVert_2^2
  \left(\frac{(W\Gamma)_m}{d_m}\right)^2.
$$

All $2^n$ orientations therefore recover the entire $2^n$-dimensional residual. Averaging retains only the all-even direction when $d_0\ne0$, since $\sum_s\Gamma_s=(-1)^n r(1,\ldots,1)d_0$ (`Axes.average`). The [Cambridge calculation](receipts/astra64_verify.stdout) finds all 32 coefficients nonzero, condition number between 82 and 83 and only **0.02208%** of squared fifth-order kernel norm in that direction. Reversing symbols and permuting channels probe different subspaces. These statements concern the scores before surrogate adjustment. A PC sign change induces the stated reversal under symmetric binning without ambiguous ties.

### 4.6 Entropy and fit certificates without a convergence assumption

**Theorem 8 (linear and quadratic bounds).** For five ternary sites let $y$ share the proper marginals of $P$. Any strictly positive trial law $q$, even one missing the target marginals, gives the weak-duality bound (`Ternary.certificate`)

$$
H(y)-H(P)\le D_{\rm KL}(P\Vert q)+2\varepsilon,\qquad
\varepsilon=\max_b|\langle e_b,\log q\rangle|.
$$

For $n$ ternary sites, feasibility means matching the prescribed $(n-1)$-site marginals. Let $F$ be any **strictly positive feasible** law, and take $L$ with the same top product contrasts as $\log F$. The minimum-norm choice is $L=\Pi\log F$, where $\Pi$ projects orthogonally onto the zero-line-sum space. For every feasible $y$, `Axes.regret` and `Axes.stability` yield

$$
\begin{aligned}
2^{n+1}[H(y)-H(F)]&\le\lVert L\rVert_2^2,\\
4^n\lVert y-F\rVert_2^2&\le4\lVert L\rVert_2^2\quad\text{when }H(y)\ge H(F).
\end{aligned}
$$

Indeed $2^n\lVert y-F\rVert_2^2\le\lVert y-F\rVert_1^2\le2D_{\rm KL}(y\Vert F)$. Writing $u=y-F$ gives $2[H(y)-H(F)]\le-2\langle u,L\rangle-2^n\lVert u\rVert_2^2$. Completing the square gives the first bound. If the gain is nonnegative, Cauchy–Schwarz gives the second. For $n=5$ the entropy regret is at most $\lVert L\rVert_2^2/64$ and the distance to $Q_4$ at most $\lVert L\rVert_2/16$. The certificate checks the proposed table independently of how the optimizer stopped.

*Sharpness for $n\ge2$ (paper argument).* Let $q$ have independent coordinates with masses $((1-b)/2,b,(1-b)/2)$, $0<b<1$. Write $A=((1-b)/2)^n$, $w=(1,0,-1)^{\otimes n}$ and $F=q+tw$ for $0<t<A$. The perturbation preserves every proper marginal. For fixed $b$, as $t\downarrow0$, additivity gives $\Pi\log q=0$, so $\Pi\log F=(t/A)w+O(t^2)$ and $H(q)-H(F)\sim2^nt^2/(2A)$. Take $y=q$ for regret and $y=q-tw$ for stability. The latter permutes the entries of $F$ and has equal entropy. The ratios of left to right sides approach $2^n A$ and $(2^n A)^2$, respectively, both tending to one as $b\downarrow0$. This proves sharpness for the stated classes, leaving optimal stability for maximizers alone open. [Integer intervals](receipts/astra64_sharp.stdout) put both ratios and the corresponding KL ratio above $0.999999$ in a positive five-site example.

### 4.7 Temporal fifth-order autocorrelation and finite-sample held-out e-values

**Confound 7.** A process can have independent coordinates at each time yet carry memory in products involving all five coordinates. The [formalization of temporal dependence](lean/astra65) gives a finite example and a test for independent groups of observations. An e-value is a nonnegative statistic with expectation at most one under the null. We then derive a different test for one binary tuple per independent article.

**A stationary counterexample.** On five trits let a hidden state consist of signs $s_i\in\{-1,1\}$ with any fixed joint law and an independent flag $B$ with $\Pr(B=1)=1/3$. Start at this law. Each step retains the state with probability $\rho$ and otherwise redraws it independently. Conditional on the path, emit independent vectors with

$$
d_s(x)=3\,\mathbf 1\!\left\{\sum_i s_i x_i\equiv0\pmod{3}\right\}-1,\qquad
P(x\mid s,B)=\frac{1+c_B d_s(x)}{243},\qquad
c_1=1,\quad c_0=-\tfrac12 .
$$

Each four-coordinate cell has probability $1/81$ even given the state. Averaging over the flag makes each five-vector uniform, hence $I_5=0$ (`Ghost.channel`, `Ghost.one`, `Ghost.marginal`). The transition after $h$ steps has retention probability $\rho^h$ (`Ghost.chain`). Any nine distinct channel-time coordinates are independent since at most one time can involve all five channels (`Ghost.nine`). Splitting middle trits with independent fair coins gives uniform binary sign patterns conditional on every state (`Ghost.binary`).

Yet for $K(x,y)=\prod_i(3\mathbf 1\{x_i=y_i\}-1)$, `Ghost.two` gives $\mathbb E K(X_t,X_{t+h})=\rho^h$ for $h>0$. At lag zero its two emissions are conditionally independent copies. A vector paired with itself gives 32. Summing the diagonal and off-diagonal terms (`Ghost.power`) yields

$$
J=T^{-1}\sum_{t,u=1}^T K(X_t,X_u),\qquad
\mathbb E J=32+2\sum_{h=1}^{T-1}(1-h/T)\rho^h.
$$

The kernel is the product of the five one-site Gram kernels for the two centered orthonormal contrasts under the uniform trit law. Thus $J$ measures the energy of the 32 top-order empirical contrasts in population tertiles. It shares the local quadratic term of $2T\widehat I_5$ around uniformity. The two statistics need not agree in a finite sample. At $T=15{,}872$ and $\rho=37/38$ the expectation is 105.8228 versus 32 under independence. Persistence was chosen to approach the scale of a Qwen statistic. In [four synthetic runs](receipts/astra65_certify.stdout) ternary normal-score phase ranks were 1, 1, 1 and 2 out of 500, versus 431, 110, 79 and 446 under the generating mechanism. These examples show why a phase rank alone cannot test instantaneous order. They do not estimate the frequency of this mechanism in activations.

**Independent bags (Lean).** For $n>0$ independent finite-valued documents let $A_i$ be a random probability table per document, allowing arbitrary internal dependence and different document laws. Put $\widehat P=n^{-1}\sum_i A_i$ and $q=\mathbb E\widehat P$. Freeze the observation map and positive predictive law $R$ on separate data. Under the null $q>0$ has order at most four. Let $F$ be any probability law matching the four-site marginals of $\widehat P$, possibly chosen from the held-out sample. Then

$$
E_{\rm bag}=\exp\{n[H(F)+\langle\widehat P,\log R\rangle]\},\qquad
\mathbb E E_{\rm bag}\le1,\qquad \log E_{\rm bag}\le n I_5(\widehat P).
$$

Indeed $H(F)\le-\langle F,\log q\rangle=-\langle\widehat P,\log q\rangle$ by `Bags.gibbs` and `Bags.proper`. Jensen bounds the e-value by $\prod_i\langle A_i,R/q\rangle$. Independence factors its expectation and the individual expectations average to one. The arithmetic–geometric mean inequality completes `Bags.valid`. Thus $\Pr(E_{\rm bag}\ge1/\alpha)\le\alpha$ (`Bags.threshold`). `Bags.ceiling` bounds the log by $n[H(F)-H(\widehat P)]$, giving the stated ceiling by entropy maximization. The [duplication control](receipts/astra65_controls.stdout) shows how counting one random source 810 times defeats calibration.

**Exact binary conditioning (paper derivation).** Now assume one tuple per independently and identically distributed unit, conditional on training, with common positive cell law $p$. This multinomial assumption is stronger than the bag assumptions. For counts $n_x$ on $\{0,1\}^5$, let $s_x=(-1)^{\sum_i x_i}$. For two tables matching all five four-site margins, their difference sums to zero along every binary coordinate line. Adjacent entries therefore have opposite values (`Axes.binary`). The entire integer set of feasible tables is

$$
n_x(k)=n_x+k s_x,\qquad
-\min_{s_x=1}n_x\le k\le\min_{s_x=-1}n_x,\quad k\in\mathbb Z .
$$

The observed table has $k=0$. In the multinomial mass the only $k$-dependent factor involving $p$ is $\exp(k\psi)$ with $\psi=\sum_x s_x\log p_x$. Under order at most four $\psi=0$. Conversely this removes the sole degree-five Walsh coefficient of $\log p$. Thus conditioning eliminates all $\sum_{j=1}^4\binom5j=30$ lower-order parameters without a nuisance estimation penalty. Write

$$
w(k)=\prod_x\frac1{n_x(k)!},\qquad
Z(a)=\sum_k w(k)e^{ak},\qquad
f_a(k)=w(k)e^{ak}/Z(a).
$$

The two-sided Fisher probability sums conditional masses no larger than the observed mass. A training-only tilt $\widehat\psi=\sum_x s_x\log(n_x^{\rm train}+1/2)$ gives the held-out likelihood ratio

$$
p_F=\sum_{k:f_0(k)\le f_0(0)}f_0(k),\qquad
E_{\rm cond}=\frac{f_{\widehat\psi}(0)}{f_0(0)}
=\frac{Z(0)}{Z(\widehat\psi)} .
$$

The half-count affects only the predictor. Using any common origin on the line, the null expectation of the likelihood ratio conditional on training and margins is $\sum_k f_{\widehat\psi}(k)=1$. Recentering at the observed table leaves that ratio unchanged. A singleton gives $p_F=E_{\rm cond}=1$. For a fixed predicted null tilt $a$, replace $f_0$ by $f_a$. Independent strata allow multiplication of the ratios conditional on stratum sizes and margins. Conditioning can sharply reduce the remaining variation. Neither the [numerical enumeration](python/verify_empirical_receipts.py) nor this conditional likelihood argument is among the `Bags` proofs.

## 5. Measurement and inference

### 5.1 Three comparisons with different targets

| Comparison | Quantities held fixed | Interpretation |
|---|---|---|
| Population counterexample | All pair marginals and $\Omega$ | Tests identifiability of interaction order |
| Maximum-entropy projection | All four-site marginals of the encoded law | Measures the departure from order at most four |
| Prichard–Theiler (PT) surrogates [14,15] | Fourier cross-periodograms under common rotations | Tests sensitivity to phase structure beyond this null |

Multiplying the multichannel coefficient $X_f$ at a frequency by the same $e^{i\theta_f}$ leaves $X_f X_f^*$ unchanged. This preserves the circular second-order structure of the signals subjected to rotation. Local power, rank bins, nonstationary events and the marginals of a nonlinear encoding can change. Each surrogate needs its own projection. A positive PT excess can result from a mixed nonlinear source. A small excess is compatible with a nonzero population divergence.

We distinguish the nonnegative divergence $K_5$ from a signed probe, labeled $\Gamma$ in the comparative records, and from the calibrated statistic $Z$ below. We use the reported signed statistics within each run. The records do not specify a common normalization or orientation for all $\Gamma$ probes. In particular, changing a principal component's sign can change a signed statistic. The binary bridge uses explicit parity. Its code does not compute a geometric tour on a pair-distance matrix.

The four human cohorts comprise $19+100+88+50=257$ participants. There is no pooled 257-person test. Only the Chennu primary contrast has the local prespecification described below. Other comparisons are exploratory, with nominal probabilities across many probes and no family-wide adjustment implied. The reported $z$ values standardize against a surrogate ensemble. Empirical tail counts determine the phase probabilities even when $z$ is extreme.

### 5.2 Cambridge propofol EEG

We reanalyzed resting EEG from Chennu and colleagues [11] at baseline, mild sedation, moderate sedation and recovery. The outcome concerns a change during sedation. Responsiveness and drug exposure can dissociate. Individual loss of consciousness was not the inclusion criterion. Participant 02 was used for development and excluded at all levels. The remaining 19 participants formed the held-out analysis set. The analysis plan was recorded locally without an external registry or trusted timestamp.

[The driver](python/brain_study.py) takes the central 24 retained 10-second epochs per recording, each at 250 Hz with 91 channels. It recomputes the common average reference (CAR), extracts Fz, C3, O1, O2 and C4 in that order, then repeats the analysis after subtraction of Cz. For each epoch it retains Fourier bins 80 through 120 (8–12 Hz), synthesizes the complex signal at samples $250+25j$, $0\le j<80$, and ranks squared magnitudes within channel and epoch. With zero-based midrank $r$, put

$$
u=0.05+0.9(r+0.5)/80,\qquad w(u)=((1-u)^2,2u(1-u),u^2).
$$

Average the product of the five weight vectors over the $24\times80$ samples to form a positive law on $3^5$ states. For an outcome $x$, place site $j$ at $x_j e^{2\pi i j/5}$ in the plane and let $g(x)$ be the **raw** tour gap $m$ in Euclidean distance. The fitted statistic is

$$
Z=\frac{\mathbb E_Pg-\mathbb E_{Q_4}g}{c},\qquad
c=-3\,[2\sin(2\pi/5)-2\sin(\pi/5)]\,2(0.225)^5.
$$

This calibration is negative. It gives unit response to the specified rank modulation and is unrelated to a standard deviation. The recorded $c$ is -0.0025137661954797983. Subtracting the uniform mean in each coordinate successively leaves a residual of range 0.5023983810211085. Averaging $g$ over outcomes with the same sorted multiset defines the pooled comparator $\bar Z$. The difference $Z-\bar Z$ tests sensitivity to the arrangement of labels.

For each participant and level, 999 PT draws share phase rotations across channels and the two references within each frequency and epoch. Draw zero is the recorded signal. The generator is PCG64 seeded by $[413729,\text{participant},\text{level}]$. Let $L_{urj}$ be moderate minus baseline $Z$ for participant $u$, reference $r$ and draw $j$. For each candidate index form

$$
A_{urj}=L_{urj}-\frac1{999}\sum_{h\ne j}L_{urh},\qquad
T_{rj}=\left|\operatorname{median}_u A_{urj}\right|.
$$

The phase probability is the fraction of all 1,000 indices with $T_{rj}\ge T_{r0}-10^{-12}$. Its conditional interpretation requires exchangeability under common phase rotations. The primary interval uses ordered changes 5 and 15 of 19. A material result required both intervals beyond the same side of the $\pm0.10$ band and both two-sided phase probabilities at most 0.025. Both intervals strictly inside the band give the decision `bounded`. All other outcomes are inconclusive. The margin is on the calibration scale and has no clinical interpretation.

### 5.3 Reference order and primary result

**Reference key correction.** [The primary record](results/main.json) uses the code order, index 0 for CAR and index 1 for Cz. In [the order ladder](results/order_ladder.json) and [the O-information comparison](results/oinfo_head2head.json) the literal keys `Ref0_Cz` and `Ref1_CAR` have reversed suffixes. [The driver](python/brain_study.py) subtracts the all-channel mean before creating the first option and subtracts Cz for the second. Its source hash matches the main record. The saved law and score arrays reproduce the indices, level medians and participant contrasts. We retain the original records and apply the index mapping throughout.

| Index and reference | Median change | Lower | Upper | Phase $p$ |
| --- | ---: | ---: | ---: | ---: |
| 0 · CAR | -0.001114748442948843 | -0.05202383615773908 | 0.03806307939169869 | 0.938 |
| 1 · Cz | -0.008757923007725415 | -0.03539165963248403 | 0.023837636655294616 | 0.561 |

For independent, identically distributed continuous changes, the primary $(5,15)$ median interval has marginal coverage $1-2\Pr\{\operatorname{Bin}(19,1/2)\le4\}=0.9807891845703125$ (**98.079%**). The wider $(4,16)$ interval has coverage $1-2\Pr\{\operatorname{Bin}(19,1/2)\le3\}=0.995574951171875$ (**99.5575%**). Sorting the 19 rows of `participant_changes` column by column gives the following sensitivity check for the same $Z$ endpoint.

| Array index | Reference | 4th change | 16th change |
| --- | --- | ---: | ---: |
| 0 | CAR | −0.0557723 | +0.0479417 |
| 1 | Cz | −0.0400963 | +0.0359627 |

The [independent replay](receipts/astra63_audit.stdout) prints these endpoints in array order. Both primary intervals and both wider intervals are contained in the band. This supports a bounded median change for this statistic. The result does not establish that fifth-order interaction is absent. The following diagnostics retain the same order. The interval for $Z-\bar Z$ uses ordered values 4 and 16. Drift is the median absolute difference in means of the first 499 and last 500 surrogate changes.

| Phase-corrected level or diagnostic | CAR | Cz |
| --- | ---: | ---: |
| Baseline | -0.009802069497498206 | -0.006440917845369341 |
| Mild | -0.005879474180139635 | 0.019004510262828678 |
| Moderate | -0.017295004237287016 | -0.006392088361461906 |
| Recovery | -0.00043498021085368885 | -0.00786683331232068 |
| Pooled change $\bar Z$ | 0.0015944965354123507 | -0.010128666367251453 |
| Change in $Z-\bar Z$ | -0.0008182791275334889 | -0.00025633356156980897 |
| Order statistic 4 | -0.001465958806025396 | -0.0021579887052254206 |
| Order statistic 16 | 0.0002145879960757627 | 0.0018164028537264521 |
| Phase $p$ for $Z-\bar Z$ | 0.13 | 0.683 |
| Drift | 0.0025973113297105103 | 0.0018953257755071375 |
| Hit loss, Spearman $\rho$ | 0.30843632870630944 | 0.3796139430231501 |
| Dose, Spearman $\rho$ | 0.20210927522065858 | 0.41300591023351974 |

The correlations use 19 finite pairs per reference. Hit loss is baseline minus moderate correct responses and dose is the moderate plasma concentration. Neither the arrangement-specific intervals nor the phase tests establish an added effect of label order.

### 5.4 Order decomposition and reference sensitivity

The next table gives baseline median fractions of total correlation, medians of the within-person moderate-minus-baseline changes in nats, and paired Wilcoxon probabilities. Fractions are medians of individual ratios and need not sum to one.

| Ref. | Term | Baseline fraction | Change | Moderate vs baseline $p$ | Recovery vs moderate $p$ |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 · CAR | $I_2$ | 0.9870821730575254 | -0.021018316931964875 | 0.104156494140625 | 0.05457305908203125 |
| 0 · CAR | $I_3$ | 0.012122080869056678 | -0.00027829475051710517 | 0.040130615234375 | 0.12318801879882812 |
| 0 · CAR | $I_4$ | 0.00084830110001311 | -1.1114680343204952e-05 | 0.4653167724609375 | 0.37359619140625 |
| 0 · CAR | $I_5$ | 4.837350423764572e-05 | 3.241925172758897e-07 | 0.48996734619140625 | 0.5152778625488281 |
| 0 · CAR | $\Omega(Q_2)$ | — | -0.004963542981514024 | 0.104156494140625 | 0.044559478759765625 |
| 0 · CAR | $\Omega(Q_3)$ | — | -0.004659886075423003 | 0.104156494140625 | 0.06628799438476562 |
| 0 · CAR | $\Omega(Q_4)$ | — | -0.004541794966147705 | 0.104156494140625 | 0.06628799438476562 |
| 0 · CAR | $\Omega(Q_5)$ | — | -0.004579869718895679 | 0.104156494140625 | 0.06628799438476562 |
| 1 · Cz | $I_2$ | 0.9880894168771795 | 0.016277863251015212 | 0.044559478759765625 | 0.015972137451171875 |
| 1 · Cz | $I_3$ | 0.009922658887939775 | -0.00016162990411494604 | 0.060207366943359375 | 0.76800537109375 |
| 1 · Cz | $I_4$ | 0.0011441967720853229 | -7.761358312485811e-06 | 0.25792694091796875 | 0.5152778625488281 |
| 1 · Cz | $I_5$ | 8.471208376973198e-05 | -2.3226197942705085e-06 | 0.044559478759765625 | 0.76800537109375 |
| 1 · Cz | $\Omega(Q_2)$ | — | 0.0028976110685619005 | 0.025821685791015625 | 0.03234100341796875 |
| 1 · Cz | $\Omega(Q_3)$ | — | 0.002937235023821927 | 0.02298736572265625 | 0.025821685791015625 |
| 1 · Cz | $\Omega(Q_4)$ | — | 0.002866224622316338 | 0.02298736572265625 | 0.0289306640625 |
| 1 · Cz | $\Omega(Q_5)$ | — | 0.0028780801718681914 | 0.02298736572265625 | 0.03234100341796875 |

The corresponding entropy and PT-adjusted contrasts use the separate head-to-head record. The two records compute related values independently, so the last digits can differ.

| Ref. | Term | Median change | Moderate vs baseline $p$ | Recovery vs moderate $p$ |
| --- | --- | ---: | ---: | ---: |
| 0 · CAR | $\Omega(P)$ | -0.004579869718894791 | 0.104156494140625 | 0.06628799438476562 |
| 0 · CAR | $\Omega(Q_4)$ | -0.00454179496615037 | 0.104156494140625 | 0.06628799438476562 |
| 0 · CAR | $3K_5$ | 9.725775534430457e-07 | 0.48996734619140625 | 0.5152778625488281 |
| 0 · CAR | $K_5$ minus PT | 8.499014701079748e-07 | 0.5677604675292969 | 0.5677604675292969 |
| 0 · CAR | Total correlation | -0.021195353091902014 | 0.104156494140625 | 0.05457305908203125 |
| 0 · CAR | Dual total correlation | -0.01580875256184555 | 0.104156494140625 | 0.06628799438476562 |
| 0 · CAR | Quartet bound | -0.006046619701439604 | 0.14468765258789062 | 0.1956329345703125 |
| 0 · CAR | Total variation | -2.9752538837587474e-06 | 0.7380905151367188 | 0.4413337707519531 |
| 0 · CAR | $Z$ minus PT | -0.0011147484429488465 | 0.5948867797851562 | 0.22532272338867188 |
| 1 · Cz | $\Omega(P)$ | 0.002878080171866415 | 0.02298736572265625 | 0.03234100341796875 |
| 1 · Cz | $\Omega(Q_4)$ | 0.002866224622316338 | 0.02298736572265625 | 0.0289306640625 |
| 1 · Cz | $3K_5$ | -6.9678593782747085e-06 | 0.044559478759765625 | 0.76800537109375 |
| 1 · Cz | $K_5$ minus PT | -2.111588038878161e-06 | 0.06628799438476562 | 0.6794281005859375 |
| 1 · Cz | Total correlation | 0.016105165292092494 | 0.049365997314453125 | 0.012359619140625 |
| 1 · Cz | Dual total correlation | 0.014058506908902757 | 0.05457305908203125 | 0.0180816650390625 |
| 1 · Cz | Quartet bound | 0.012474267456700328 | 0.060207366943359375 | 0.025821685791015625 |
| 1 · Cz | Total variation | -0.0001474316390301136 | 0.007144927978515625 | 0.6225624084472656 |
| 1 · Cz | $Z$ minus PT | -0.008757923007725411 | 0.5677604675292969 | 0.3524589538574219 |

At both references the order-two term accounts for most baseline total correlation. Under Cz, the full $\Omega$ change and the change in $\Omega(Q_2)$ point in the same direction. The unadjusted fifth-order change has nominal $p=0.044559478759765625$ at Cz, while its PT-adjusted counterpart has $p=0.06628799438476562$. At CAR the full $\Omega$ change points in the opposite direction. These secondary results illustrate why a single reference or a single unadjusted order would give an incomplete account.

**Independent paired replay.** Let $\Delta$ denote moderate minus baseline. For each of the 19 participants define $A=\Delta\Omega(P)$, $B=\Delta\Omega(Q_2)$ and $R=A-B$. The [independent replay](receipts/astra63_audit.stdout) uses the legacy reference suffixes. Its decomposition headed `CAR` is **index 1, Cz** (`Ref1_CAR`) in the driver. Means add exactly, so the two shares below use the same denominator $\overline A$. The probabilities are exact two-sided signed-rank tests on paired changes.

| Index 1 · Cz | Mean change (nats) | Share of observed mean | Unadjusted $p$ |
| --- | ---: | ---: | ---: |
| Observed $A$ | +0.00477982 | 100% | 0.02299 |
| Pairwise fit $B$ | +0.00457878 | 95.794% | 0.02582 |
| Residual $R$ | +0.00020104 | 4.206% | 0.00945 |

The residual includes all changes beyond the pair fit. These shares describe a decomposition of paired means and have no causal interpretation. Under joint sign symmetry an exploratory test synchronizes participant signs across 12 contrasts (two references, two transitions and $A,B,R$). Enumerating $2^{18}$ patterns modulo global reversal and taking the maximum of $|\sum_u x_u|/\sqrt{\sum_u x_u^2}$ gives **$p=0.07884$** for the Cz residual. The two transitions are moderate minus baseline and recovery minus moderate. This uses a different statistic from the signed-rank test. The mean observed change at index 0 (CAR) is $-0.00432450$ nats.

[Integer bounds](receipts/astra63_bounds.stdout) put $I_5/\mathrm{TC}$ above **0.01% in 40/152 tables**, comprising 16/76 at index 0 and 24/76 at index 1. The other 112 fall strictly below. Pooling conditions within each reference gives medians of 0.00472% and 0.00698%, respectively. These 152 repeated observations come from 19 participants.

## 6. Resting and clinical scalp EEG

### 6.1 Eyes open and closed

The [EEGMMIDB analysis](results/eegmmidb_n100_exact.json) uses 100 participants from the PhysioNet motor movement/imagery collection [19], 64-channel CAR and 99 surrogates in the main comparison. The alpha envelope has 2,400 time points and the broadband series 9,600. EO and EC denote eyes open and eyes closed. The change column uses the recorded paired summary. Subtracting the two marginal medians would give a different statistic.

| Signal | Statistic | EO | EC | EC minus EO | Paired $p$ |
| --- | --- | ---: | ---: | ---: | ---: |
| 8–12 Hz envelope | $\Omega_{\rm G}$ | 0.10929223215428929 | 0.2413303840260963 | 0.13103385489243374 | 2.1653096484327378e-11 |
| 8–12 Hz envelope | $I_2$ | 0.2822713791969105 | 0.5631750133745039 | 0.23521487167611577 | 1.0521265456623128e-14 |
| 8–12 Hz envelope | $I_3$ | 0.045040374045048015 | 0.054339774065287116 | 0.01043319762093553 | 4.725246164325415e-07 |
| 8–12 Hz envelope | $I_4$ | 0.03447347667203715 | 0.03592122414042764 | 3.015973586784071e-05 | 0.6229452589763704 |
| 8–12 Hz envelope | $I_5$ | 0.010438544705404507 | 0.007431660667856832 | -0.0034639068914055215 | 8.625500594289316e-09 |
| 8–12 Hz envelope | $\Omega(Q_2)$ | 0.05038401370103962 | 0.1534832483264008 | 0.07818949578533818 | 2.0598723963699128e-14 |
| 8–12 Hz envelope | $\Omega(Q_3)$ | 0.008107094808154969 | 0.10238263056453967 | 0.07572215797332049 | 7.010908510760051e-13 |
| 8–12 Hz envelope | $\Omega(Q_4)$ | -0.060362126275903094 | 0.01955591676711066 | 0.08483814654975141 | 5.5634556953558915e-12 |
| 8–12 Hz envelope | $\Omega(Q_5)$ | -0.09433724631601237 | -0.003444085965861987 | 0.09520107922479859 | 2.7466217414808055e-12 |
| 8–12 Hz envelope | $\Gamma$ | -7.53251356085898e-05 | -0.000158065045848129 | 0.0001324523795145382 | 0.3374113464376355 |
| 1–40 Hz raw | $\Omega_{\rm G}$ | 0.21888860568791335 | 0.24063697419947605 | 0.009202355609323698 | 0.35144711435544207 |
| 1–40 Hz raw | $I_2$ | 0.5083875721212996 | 0.5610289425441866 | 0.058920384935647 | 0.00013723330210865516 |
| 1–40 Hz raw | $I_3$ | 0.01126190823564377 | 0.008383387598422498 | -0.0024061541788644725 | 1.1928664494909583e-08 |
| 1–40 Hz raw | $I_4$ | 0.0062042075314217016 | 0.005306620483467306 | -0.0008481913497750959 | 9.110989609422744e-07 |
| 1–40 Hz raw | $I_5$ | 0.0018831774009688829 | 0.0018418638024098044 | -7.523550254351363e-05 | 0.17882391733984515 |
| 1–40 Hz raw | $\Omega(Q_2)$ | 0.10660400006911175 | 0.13808379201767984 | 0.040161397721480085 | 1.6057045258895547e-07 |
| 1–40 Hz raw | $\Omega(Q_3)$ | 0.09686833744996903 | 0.13063592369845445 | 0.0400008187156331 | 7.408209240190812e-08 |
| 1–40 Hz raw | $\Omega(Q_4)$ | 0.08636658818164022 | 0.11967899358604406 | 0.04062725023648994 | 2.9804775851484396e-08 |
| 1–40 Hz raw | $\Omega(Q_5)$ | 0.08027758597864754 | 0.11403055329393652 | 0.04179423308708863 | 3.09982469603015e-08 |
| 1–40 Hz raw | $\Gamma$ | -6.294273458105647e-05 | -3.911582402739971e-05 | 3.41502490573575e-05 | 0.9862837441089826 |

The alpha-envelope fifth-order term decreases with eye closure, yet its median excess over PT is negative in both conditions. Broadband EO has a positive excess. The two findings differ in the input transform and the null comparison.

| Main $K_5$ minus PT | EO | EO $p$ | EC | EC $p$ |
| --- | ---: | ---: | ---: | ---: |
| 8–12 Hz envelope | -0.0011118123340730915 | 0.015791283450949926 | -0.0011459973120638337 | 1.6149164377890813e-06 |
| 1–40 Hz raw | 0.00021038460776578516 | 0.00031830761767283447 | -6.386294604291505e-05 | 0.3408860574680771 |

**Sensitivity to ocular masking, frequency and reference.** The next two panels report the median fifth-order excess and the condition-specific and paired probabilities from the [masking](results/eegmmidb_blink_controls.json) and [posterior](results/eegmmidb_posterior_mechanism.json) runs. They are separate fits. The first uses canonical and posterior selections. The second compares CAR with a Hjorth surface Laplacian, a current source density (CSD) approximation.

| Selection | EO | EO $p$ | EC | EC $p$ | EC minus EO $p$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Canonical 1–40 Hz | 0.000212261452062035 | 0.0005086744921633146 | -8.339066185974586e-05 | 0.36040459525358004 | 0.0010124697245583302 |
| Canonical 1–40 Hz, EOG masked | 8.551341042947736e-05 | 0.005524786781215275 | -2.816938063964912e-05 | 0.44527966341666914 | 0.007945269782797876 |
| Canonical 4–40 Hz | -7.30086940299693e-05 | 0.23417989735759404 | -1.2100142312617876e-05 | 0.6673479673381713 | 0.20576253719593485 |
| Canonical 13–30 Hz | -6.456499438783165e-05 | 0.23963200276016683 | 9.254325853828686e-05 | 0.0563562911131693 | 0.0338842516508269 |
| Posterior 1–40 Hz | 0.00028585096025943814 | 4.730222391025183e-06 | 1.3501065341012567e-05 | 0.44939054842060555 | 0.013173940802528346 |
| Posterior 4–40 Hz | 0.00013896771321578004 | 0.013173940802528346 | 0.000128397044869425 | 0.00044146600791140206 | 0.8338723094405576 |
| Posterior 13–30 Hz | 1.6268084740587432e-05 | 0.16066558919960083 | -7.733008574784981e-06 | 0.5091522042708133 | 0.259416834386872 |

| Posterior | EO | EO $p$ | EC | EC $p$ | EC minus EO $p$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| CAR 4–40 Hz | 0.00011518933960031789 | 0.016091773477038905 | 0.00012782735240363704 | 0.0005285945569802442 | 0.7806252551793645 |
| CAR 8–12 Hz raw | 0.00013293371252770598 | 0.003790745713286818 | 0.00013268322795931395 | 0.0004832018361438229 | 0.7103849915044168 |
| CAR 8–25 Hz | 3.308948408948029e-05 | 0.09269672784481875 | 7.8786878700257e-05 | 0.022225841007635964 | 0.8231532975996094 |
| CAR 4–8 Hz | 0.00027582501031878386 | 2.429682258778116e-06 | 7.199062177448381e-05 | 0.2864775738440115 | 0.0029380046692335415 |
| CSD 4–40 Hz | -8.473184775539518e-05 | 0.26823314456410174 | 6.911356669344313e-05 | 0.07775544419099599 | 0.04428110904184587 |
| CSD 8–12 Hz raw | -0.00011716172573302897 | 0.3305304748161958 | -8.660301833218103e-05 | 0.9862837441089826 | 0.3305304748161958 |
| CSD 8–25 Hz | -4.9834089173604926e-05 | 0.687475023529822 | -4.649061654226662e-05 | 0.7206533187202941 | 0.45352287270111424 |
| CSD 13–30 Hz | -1.2389615278493972e-06 | 0.7806252551793645 | -7.260163062852026e-05 | 0.21451884959596101 | 0.7543660885045383 |

Ocular masking attenuates the canonical broadband EO excess. Removing frequencies below 4 Hz leaves no comparable canonical effect in that run. Posterior 4–40 Hz and raw alpha excesses are positive under CAR in both conditions. Under CSD neither condition has a nominal within-state detection in these bands. The paired posterior CSD 4–40 Hz comparison nevertheless has $p=0.04428110904184587$. The posterior CAR theta comparison also varies with eye state. A change in the reference changes the measured variables themselves. These comparisons support sensitivity to low frequencies and spatial mixing, without uniquely assigning an ocular or neural cause.

### 6.2 Clinical groups and cognition

The eyes-closed [OpenNeuro ds004504 analysis](results/ds004504_n88_results.json) covers 36 participants with Alzheimer's disease (A), 23 with frontotemporal dementia (F) and 29 healthy controls (C) [20]. The record specifies 60,000 input samples, 30,000 broadband points, 12,000 alpha-envelope points and 99 surrogates. MMSE denotes the Mini-Mental State Examination. The tables give group medians and the reported group probabilities. MMSE associations are across the cohort and can reflect group composition.

**4–40 Hz raw**

| Statistic | C | A | F | A vs C $p$ | F vs C $p$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\Omega_{\rm G}$ | 0.3782756678963173 | 0.12327702259475304 | 0.18576344439990944 | 8.265064358955689e-07 | 8.053948331124105e-05 |
| $\Omega(Q_2)$ | 0.22218070994095385 | 0.10214641619430509 | 0.12622202510527103 | 5.45984448425048e-06 | 0.00010924138165659776 |
| $\Omega(P)$ | 0.2128507640655144 | 0.08881600208699147 | 0.11316025278477326 | 4.815050468054414e-06 | 0.0001269799180109949 |
| $I_2$ | 0.7925044223070268 | 0.6105294134868062 | 0.6517633736373618 | 0.000531893657765176 | 0.0036023805878587795 |
| $I_3$ | 0.005911343260393664 | 0.004847296025603409 | 0.004813348981841159 | 0.09503925864264096 | 0.00714648216770395 |
| $I_4$ | 0.0020345720373420306 | 0.002135232690253286 | 0.0017839490276125858 | 0.7464518264141798 | 0.006395397731158663 |
| $K_5$ | 0.0005640596691200983 | 0.0006432186731659684 | 0.0006588303632861781 | 0.03306591078772903 | 0.10494606437485345 |
| $K_5$ minus PT | -2.623960772727698e-05 | 6.094630851966856e-06 | 3.4021985253319216e-06 | 0.11785985184196177 | 0.23833770600585713 |
| $\Gamma$ minus PT | 4.5970050019652484e-05 | -1.861187977601277e-05 | -3.624569879138261e-05 | 0.40203274889444707 | 0.13560372375696822 |

**8–12 Hz envelope**

| Statistic | C | A | F | A vs C $p$ | F vs C $p$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\Omega_{\rm G}$ | 0.3332961924626838 | 0.10240402045245789 | 0.15295209791234088 | 1.6417764936466683e-05 | 0.0006532446498998462 |
| $\Omega(Q_2)$ | 0.21917592804457087 | 0.05491910933244171 | 0.08432653102557808 | 1.9605972719252953e-06 | 0.0006532446498998462 |
| $\Omega(P)$ | 0.1477509734173239 | -0.022183790439688877 | 0.00405671437134103 | 2.5429346448887287e-06 | 0.00049734391528565 |
| $I_2$ | 0.661007605839611 | 0.3090541652794072 | 0.4040552739292371 | 3.7373915376874122e-06 | 0.0007472275913316926 |
| $I_3$ | 0.041810064571842886 | 0.02980914176056615 | 0.03675624253269749 | 0.0025658368058109242 | 0.37649980125963944 |
| $I_4$ | 0.017632465109663542 | 0.015891980037011866 | 0.01637293630183123 | 0.012860992283434118 | 0.4611406414966047 |
| $K_5$ | 0.004731395948924799 | 0.005483642208568895 | 0.004445224231510281 | 0.26479514071762933 | 0.4954304530817656 |
| $K_5$ minus PT | -0.00018574918754062347 | 0.00065044106549139 | -0.0003547517570784099 | 0.20284403143260055 | 1.0 |
| $\Gamma$ minus PT | -0.00011859865254144199 | -0.00022982362591597886 | -0.0001871108513686345 | 0.7564661780493781 | 0.5190252513873392 |

**MMSE associations and overall excess**

| Statistic | Broadband $\rho$ | Broadband $p$ | Alpha $\rho$ | Alpha $p$ |
| --- | ---: | ---: | ---: | ---: |
| $\Omega_{\rm G}$ | 0.4744588880587604 | 3.012403992587105e-06 | 0.4319128662431696 | 2.6479064895991164e-05 |
| $\Omega(Q_2)$ | 0.40812999151930934 | 7.90769392779823e-05 | 0.47456703299877023 | 2.994671127901493e-06 |
| $\Omega(P)$ | 0.4138706854181721 | 6.117888679540758e-05 | 0.465843341171299 | 4.790751350360639e-06 |
| $I_2$ | 0.26281022838090623 | 0.013369233564664379 | 0.4485401507697031 | 1.1720308998775558e-05 |
| $I_3$ | 0.1548094816242784 | 0.14981783605502372 | 0.25918737289057203 | 0.014750244296103882 |
| $I_4$ | 0.00030641066336159424 | 0.99773936662107 | 0.18007033719494162 | 0.0931891284205333 |
| $K_5$ | -0.18097154502835805 | 0.09153549452875893 | -0.11109188962524623 | 0.3028094911947595 |
| $K_5$ minus PT | -0.1210862844978347 | 0.2611023127881438 | -0.10209783544775004 | 0.3438708341770077 |
| $\Gamma$ minus PT | 0.11905856687264768 | 0.26923142214567547 | -0.05274769448986504 | 0.6254916068053085 |

| Signal | All-group median $K_5$ minus PT | Reported $p$ |
| --- | ---: | ---: |
| 4–40 Hz raw | -8.898069243786888e-06 | 0.9237590952840486 |
| 8–12 Hz envelope | 3.850443065809249e-05 | 0.8222233974046556 |

The broadband Gaussian and pairwise maximum-entropy O-information values are both lower in the two clinical groups. Their positive MMSE associations are already present without a fitted fifth-order term. The unadjusted broadband $K_5$ comparison for A versus C yields $p=0.03306591078772903$. Its PT-adjusted counterpart yields $p=0.11785985184196177$. The corresponding F versus C adjusted probability is 0.23833770600585713. The aggregate PT excesses give no evidence of a common positive shift across the 88 records. These are exploratory associations with group and cognition, with no individual diagnostic assessment.

### 6.3 Independent binary and ternary EEG fits

A second analysis uses five channels (Fz, C3, O1, O2, C4), a common average reference and empirical frequency tables from equal-rank bins. With zero-based rank $r$ in a series of length $T$, the code is $\lfloor Kr/T\rfloor$. The tables are unsmoothed and can have zero cells. In this case the fits are numerical estimates, and §4's interior argument cannot be applied without checking support. These runs change preprocessing as well as the solver. They provide a sensitivity analysis of the pairwise comparison, with no repeat of the PT tests.

For [EEGMMIDB](results/eegmmidb_n100_exact_ipf_certified.json), the first 9,600 samples at 160 Hz in runs R01 and R02 are filtered at 1–40 Hz or at 8–12 Hz followed by the Hilbert magnitude. Both signals lose 320 samples at each end. The table gives paired mean EC-minus-EO changes, the ratio of the pair-fit mean to the full mean, and paired Wilcoxon probabilities.

| Signal | $K$ | Mean $\Delta\Omega(P)$ | Mean $\Delta\Omega(Q_2)$ | Ratio | Full $p$ | Pair fit $p$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Alpha | 3 | 0.15230668593020216 | 0.149451558583356 | 0.9812540905252538 | 8.579921301659199e-12 | 2.7619723166512822e-14 |
| Alpha | 2 | 0.09771148135897906 | 0.09998277286431645 | 1.0232448784293113 | 4.0036276189848793e-14 | 8.944837342702533e-15 |
| Broadband | 3 | 0.07239222131686676 | 0.06864076762863443 | 0.9481787736307757 | 1.3178543058175353e-09 | 1.0566691493217935e-08 |
| Broadband | 2 | 0.04577926606691863 | 0.04545744874212439 | 0.9929702384410484 | 1.974672307577129e-09 | 2.825544372763888e-09 |

The pair fit reproduces the direction of all four changes. The ratio can exceed one because the difference between $\Omega(P)$ and $\Omega(Q_2)$ can have either sign. It cannot be interpreted as a proportion of variance or a causal fraction.

For [ds004504](results/ds004504_n88_exact_ipf_certified.json), the second analysis uses up to 120 seconds of the eyes-closed derivatives, 4–40 Hz or the 8–12 Hz envelope, every second sample for 500 Hz input and trimming of 250 samples per end. The table reports medians, Mann–Whitney probabilities for A versus C and cohort-wide Spearman associations. No separate F versus C test is stored in this refit.

| Signal | $K$ | Statistic | C | A | A vs C $p$ | MMSE $\rho$ | MMSE $p$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Broadband | 3 | $\Omega(P)$ | 0.18490695987098027 | 0.09576656605084954 | 9.12135231045658e-05 | 0.3308784560388509 | 0.0016398315605094143 |
| Broadband | 3 | $\Omega(Q_2)$ | 0.19608877553081516 | 0.10854004145853224 | 0.0001196387630256287 | 0.32858938814197314 | 0.0017741604617426915 |
| Broadband | 2 | $\Omega(P)$ | 0.11635082287525256 | 0.06659912073923002 | 0.00019293339339628438 | 0.30980821689357424 | 0.0033104333519648112 |
| Broadband | 2 | $\Omega(Q_2)$ | 0.11784692835904176 | 0.06811718055790683 | 0.00019293339339628438 | 0.311493475542063 | 0.003135233656754078 |
| Alpha | 3 | $\Omega(P)$ | 0.2155406302157501 | 0.011694423694094791 | 0.0008216782260495115 | 0.30874479165014285 | 0.003425445504189316 |
| Alpha | 3 | $\Omega(Q_2)$ | 0.2947872689898112 | 0.11296898572384118 | 0.0003950945724641678 | 0.3249755447299732 | 0.002006545277879191 |
| Alpha | 2 | $\Omega(P)$ | 0.15798365620959376 | 0.048297250667771685 | 0.0008616533204048856 | 0.30994339806858673 | 0.0032960634781213543 |
| Alpha | 2 | $\Omega(Q_2)$ | 0.16709412815703262 | 0.06309559273223442 | 0.0005865373806287464 | 0.31650419109585853 | 0.0026623036134728797 |

Both codings and both signals retain lower O-information in A than C and positive MMSE associations for the observed and pair-fitted laws. These directions persist when we restrict attention to the binary fits that reach the four-site marginal tolerance. This stability concerns the O-information comparisons. It does not certify the earlier fifth-order surrogate ranks.


## 7. Movie-watching BOLD fMRI

The Richardson development dataset [21] supplies a complementary measurement without the electrical volume conduction through the skull that affects scalp EEG. Spatial averaging, common stimuli, vascular dynamics and hemodynamic filtering remain. The analysis reduces the 39-region MSDL atlas to five large-scale cortical networks. It pools 8,400 time points from 50 participants. A pooled phase comparison is a test of a composite series, with no claim of 8,400 independent participants or of homogeneous individual effects.

The [initial run](results/fmri_and_llm_results.json) reports 39 children and 11 adults. The respective median Gaussian O-information values are 0.040933134826336204 and -0.021887608676310566, with $p=0.007076174196053268$. This exploratory age comparison concerns a covariance functional. It is separate from the pooled test. The initial pooled order-two fraction was 0.9463472814164822. Its fifth-order divergence gave $p=0.685$ and the signed probe gave $p=0.995$.

The [dynamic IPF analysis](results/qwen25_and_sensitivity_exact_ipf.json) reports the following results with 499 surrogates. $K$ denotes symbols per site. The first probability is upper-tailed for $K_5$, the second two-sided for $\Gamma$.

| Measure | $K=3$ | $K=2$ |
| --- | ---: | ---: |
| Total correlation | 0.0692098470134761 | 0.032471902108336614 |
| Order-two fraction | 0.7462048969365124 | 0.9016666181297197 |
| Order-three fraction | 0.14659806033101833 | 0.08797300139857288 |
| Order-four fraction | 0.082865514754254 | 0.008587707694678275 |
| Order-five fraction | 0.024331527978215216 | 0.0017726727770292002 |
| $\Omega(P)$ | -0.02731010231106268 | -0.004677825574193051 |
| $\Omega(Q_2)$ | -0.0010747579503300742 | -0.000878185177146662 |
| $\Omega(Q_4)$ | -0.022258158324131472 | -0.004505139403535807 |
| $K_5$ | 0.0016839813289763884 | 5.756205688580541e-05 |
| PT mean divergence | 0.0019302300429658611 | 5.881518068095724e-05 |
| Divergence $z$ | -0.49373311763698585 | -0.013516755644466938 |
| Upper $p$ | 0.666 | 0.3 |
| $\Gamma$ | 0.004563633525740806 | 0.010345232158586203 |
| PT mean $\Gamma$ | 5.880372268605872e-05 | -0.0004009815971890981 |
| $\Gamma$ $z$ | 1.2537643803851024 | 1.0245089601611426 |
| Two-sided $p$ | 0.206 | 0.29 |

Both codings give a divergence below the surrogate mean and a signed statistic within the sampled null distribution. The observed and maximum surrogate marginal errors are all below $10^{-13}$. The initial and sensitivity files have different fitted summaries, including different order-two fractions. Treat them as distinct analyses. The records do not establish that only the convergence rule changed.

## 8. Language-model controls

GPT-2 has 12 layers and uses LayerNorm, GELU and multi-head attention. Qwen2.5-0.5B has 24 layers and uses rotary positional embeddings, SwiGLU, RMS normalization and grouped-query attention. The initial model comparisons use 15,872 positions per series. Sections 8.1–8.4 report descriptive phase comparisons. Section 8.5 changes the sampling unit to the article and tests both pooled and stratified laws. The five variables are summaries of hidden activations. Depth PC1 and core PC1 use leading principal components across selected layers. Norms and top five PCs are within-layer probes. These choices do not have a one-to-one anatomical correspondence with the five human sites.

### 8.1 Training, token order and the choice of probe

The [first GPT-2 control run](results/llm_trained_vs_untrained.json) compares pretrained weights on ordered (P) and shuffled (S) tokens with random initialization on ordered tokens (U). The subsequent [sensitivity run](results/qwen25_and_sensitivity_exact_ipf.json) contains the second GPT-2 text sample, identified as WikiText by the verifier, and the Qwen2.5-0.5B comparisons. The first corpus is unnamed in the distributed summaries. The design has 499 PT draws in the controlled comparisons. The initial screening series in Appendix C are kept separate. The records do not supply a fully crossed model-by-corpus-by-coding-by-shuffle experiment.

For every row below $p_K$ is the upper-tail divergence probability and $p_\Gamma$ the two-sided signed-probe probability. The $z$ columns refer to the respective surrogate distributions. A zero count of more extreme surrogates gives the Monte Carlo floor $1/500=0.002$ with the observed draw included. The tables use the recorded precision.

**GPT-2, first corpus, ternary controls**

| Condition and probe | $K$ | $K_5$ | $z_K$ | $p_K$ | $\Gamma$ | $z_\Gamma$ | $p_\Gamma$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| P · Depth PC1 | 3 | 0.0009832449775225966 | 4.982949664903244 | 0.002 | -0.0006179450587413415 | -5.051491949628749 | 0.002 |
| P · Core PC1 | 3 | 0.0008503313272348707 | 8.661878967773069 | 0.002 | 5.6892666403456896e-05 | 8.634391842129213 | 0.002 |
| P · L6 norms | 3 | 0.002103003601034126 | 3.7077310817007203 | 0.004 | 0.0015430327614572622 | 3.3766771138567626 | 0.002 |
| P · L6 top five | 3 | 0.0007977421356473597 | -1.1490505325007279 | 0.896 | -0.0001005259004935369 | -0.24198251849474062 | 0.854 |
| S · Depth PC1 | 3 | 0.000809872824844362 | 3.054079912477247 | 0.016 | 0.0001481364830215816 | 6.07867297197912 | 0.002 |
| S · Core PC1 | 3 | 0.0006884187238937467 | 8.12602542344733 | 0.002 | 3.997970950641176e-05 | 2.4998705235755776 | 0.014 |
| S · L6 norms | 3 | 0.001957619702975695 | 3.682256644895445 | 0.008 | 0.000647036584945429 | 1.393887694408216 | 0.168 |
| S · L6 top five | 3 | 0.0015412365228827023 | 1.7930643824281434 | 0.05 | 0.00019981905277718665 | 0.4000256593902601 | 0.702 |
| U · Depth PC1 | 3 | 0.0001443842533955843 | 0.6853970963175883 | 0.192 | 5.489455522358695e-05 | 2.5394811184421235 | 0.014 |
| U · Core PC1 | 3 | 0.00012093238034563025 | 0.7407165639926594 | 0.184 | 1.5225838391712558e-05 | 1.4754327397094367 | 0.12 |
| U · L6 norms | 3 | 0.0013636670656862475 | 1.3866758674815107 | 0.094 | -0.001110368128009305 | -1.5720601167359474 | 0.106 |
| U · L6 top five | 3 | 0.0022652677998372213 | 5.168865480928562 | 0.002 | 0.0012985657948391817 | 2.0745526283375386 | 0.044 |

Depth and middle-core PC1 have excess divergence in the pretrained model. Shuffling tokens leaves both detectable and reverses the observed depth $\Gamma$ sign. The random-initialization depth probe has $p_\Gamma=0.014$ despite $p_K=0.192$. The untrained layer-6 top-five-PC probe has **$p_K=0.002$ and $p_\Gamma=0.044$** while its pretrained ordered counterpart gives 0.896 and 0.854. Training is therefore insufficient as a general explanation across probes.

**GPT-2, second corpus, binary and ternary sensitivity**

| Condition and probe | $K$ | $K_5$ | $z_K$ | $p_K$ | $\Gamma$ | $z_\Gamma$ | $p_\Gamma$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| P · Depth PC1 | 3 | 0.001422946969321548 | 7.016313960563394 | 0.002 | -0.0021230320789601635 | -15.689116798455759 | 0.002 |
| P · Depth PC1 | 2 | 7.203578909151953e-05 | 0.7525900275980391 | 0.152 | 0.009833368715464558 | 7.376226951068599 | 0.002 |
| P · Core PC1 | 3 | 0.0005952221929704539 | 6.524123719887267 | 0.002 | 5.0185056684896694e-05 | 1.9201102968435566 | 0.066 |
| P · Core PC1 | 2 | 4.174343317732144e-06 | -0.5857679998075932 | 0.6 | -0.001448409948880569 | -2.0740871002136463 | 0.046 |
| U · Depth PC1 | 3 | 0.00010827851689617759 | -0.2524355246694152 | 0.506 | -2.2717833867071102e-05 | -0.2786060643572472 | 0.748 |
| U · Depth PC1 | 2 | 2.7510603581376217e-05 | -0.1288461090651827 | 0.362 | 0.0028224982712421187 | 1.5788904372989683 | 0.104 |
| U · Core PC1 | 3 | 5.540468062104447e-05 | -0.3775662786009371 | 0.536 | -4.527093880669908e-05 | -0.5703507875073263 | 0.548 |
| U · Core PC1 | 2 | 5.900463628492502e-07 | -0.6973964330122703 | 0.922 | -0.00034558252803656986 | -0.15388564103849234 | 0.904 |

Both pretrained ternary PC1 divergence tests attain the floor. Binary coding gives 0.152 and 0.6. The binary signed depth contrast remains detectable, whereas the ternary signed middle-core probability is 0.066. The untrained PC1 rows show no nominal detection for either statistic.

**Qwen2.5-0.5B, binary and ternary sensitivity**

| Condition and probe | $K$ | $K_5$ | $z_K$ | $p_K$ | $\Gamma$ | $z_\Gamma$ | $p_\Gamma$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| P · Depth PC1 | 3 | 0.001294183323981691 | 57.48104537082216 | 0.002 | 0.0008069545007059458 | 174.06061769261083 | 0.002 |
| P · Depth PC1 | 2 | 1.9484911059121447e-06 | -0.28192106395157207 | 0.164 | -0.0015665104573518648 | -5.377508901340534 | 0.004 |
| P · Core PC1 | 3 | 0.0006862169504207192 | 21.227725647167922 | 0.002 | 0.0008908504991554968 | 238.0929774526502 | 0.002 |
| P · Core PC1 | 2 | 1.899822563931587e-08 | -0.11346313651341007 | 0.398 | -0.00014016289690803319 | -1.6721678597644254 | 0.022 |
| P · Mid norms | 3 | 0.003050927048503038 | 38.49865919759887 | 0.002 | 0.011624983031051028 | 134.193261814698 | 0.002 |
| P · Mid top five | 3 | 0.003317052781603922 | 9.365382335028803 | 0.002 | 0.0003794750189574439 | 0.12702069012100908 | 0.914 |
| S · Depth PC1 | 3 | 0.0008698915558346119 | 12571.059976438397 | 0.002 | -0.0030873812299906395 | -183114.97142572832 | 0.002 |
| S · Depth PC1 | 2 | 2.9276081132175938e-05 | 0.5877196822698473 | 0.048 | 0.006074982873744424 | 37.747896311704224 | 0.002 |
| S · Core PC1 | 3 | 0.0011986683693665859 | 42783.51739898629 | 0.002 | -0.0010016233684305119 | -179879.7358386599 | 0.002 |
| S · Core PC1 | 2 | 4.3342471774178106e-05 | 3.03871159877376 | 0.006 | -0.006654253973819704 | -127.9048294044581 | 0.002 |
| S · Mid norms | 3 | 0.00107958048133062 | 13.306109878502276 | 0.002 | 0.00300773783294234 | 36.33518918385634 | 0.002 |
| S · Mid top five | 3 | 0.0015370288028617144 | 2.121295471503911 | 0.03 | -0.00011946807769496609 | -0.01940898308695133 | 0.988 |
| U · Depth PC1 | 3 | 0.000508099464560428 | 1.2203921604515204 | 0.12 | -0.00023851436778520377 | -1.4849337935114169 | 0.142 |
| U · Depth PC1 | 2 | 1.2385457551367004e-05 | -0.5583027204002493 | 0.704 | -0.0012665266357212712 | -0.31457242491589005 | 0.69 |
| U · Core PC1 | 3 | 0.000299383019925703 | 1.0181717182790841 | 0.132 | -0.00010820455858884942 | -0.9979545566691055 | 0.326 |
| U · Core PC1 | 2 | 0.00012660505123582685 | 0.5264815604088736 | 0.19 | -0.002325112868096779 | -0.9041206778049923 | 0.358 |
| U · Mid norms | 3 | 0.0010531090154470748 | -0.12373327299842503 | 0.51 | -0.0010202884156257797 | -0.40063851548529866 | 0.706 |
| U · Mid top five | 3 | 0.012697031914211721 | 0.29047463919057287 | 0.334 | -0.0011214004406924077 | -0.038430078116980494 | 0.97 |

All four pretrained ordered ternary probes attain $p_K=0.002$. The top-five-PC direction has $p_\Gamma=0.914$. All six random-initialization rows have both probabilities above 0.10. Ordered binary depth and core divergence give 0.164 and 0.398, respectively. Their signed probabilities are 0.004 and 0.022. The ternary depth and core $\Gamma$ signs switch from positive to negative after shuffling. Shuffling also preserves substantial divergence, including in the within-layer norms. These comparisons do not isolate syntax. Changing token order alters context, and principal-component signs require a shared orientation to support a directional interpretation.

### 8.2 What survives a change of coding?

For raw phase surrogates with all positions included, the repeated across-architecture difference is concentrated in **ternary, across-layer PC1 divergence**. Both pretrained architectures and both GPT-2 text samples show it relative to their own phase ensembles. The binary PC1 divergence comparisons on ordered text do not. Within-layer Qwen norms supply a well-converged positive case and the random-initialization norms a well-converged comparison without a detection. The shuffled norms remain positive. No claim follows that the effect requires coherent text.

Very large standardized differences occur for shuffled Qwen PC1 probes with very small surrogate standard deviations. For example, the ternary depth $\Gamma$ standard deviation is 1.686033678945642e-08. A large standardized ratio conveys neither a population significance level beyond the finite Monte Carlo resolution nor numerical robustness. Appendix C reports the residuals for these same rows.

### 8.3 Changing the surrogate and removing the first position

The [additional 199-surrogate analysis](results/llm_copula_pt_decisive.json) asks whether the across-layer findings survive a change of null or omission of the first position in each input segment. The input comprises the first 62 blocks of 256 tokens from the concatenation of the first 1,200 WikiText-2 raw training lines longer than 60 stripped characters. Each model uses its own tokenizer. The models run in evaluation mode. The position control drops the first output vector of each block **after** the forward pass, leaving 15,810 positions. Thus the remaining tokens retain their original context.

For GPT-2 the depth layers are $(1,3,6,9,12)$ and the core layers $(4,5,6,7,8)$. For Qwen they are $(2,7,12,17,22)$ and $(8,10,12,14,16)$. The within-layer probes use layers 6 and 12 respectively. PC scores use the right singular vectors of centered activations. Norms use five consecutive feature blocks of width $\lfloor d/5\rfloor$ for hidden dimension $d$. The observed law uses ternary equal-rank bins. With $a=(-1,0,1)$ the signed score in **this** run is

$$
\Gamma=\sum_x(P-\widehat Q_4)(x)\prod_i a_{x_i}.
$$

Raw PT rotates the original probe series. Copula PT first maps zero-based ranks to $\Phi^{-1}((r+1/2)/T)$ with $\Phi$ the standard normal distribution function, then rotates the transformed series. Both use a shared phase across the five variables at each frequency, fixing the DC and Nyquist bins. The transformation preserves marginal ordering but changes the cross-spectrum on which the null conditions. It can substantially change the reference distribution. For Qwen's pretrained core, the mean absolute off-diagonal correlation changes from 0.9999903118293293 to 0.5637540123554554.

Entries are upper-tail probabilities for $K_5$. P retains all positions, P− removes the first per block and U is the untrained model with all positions. Each surrogate ensemble has a probability floor of 0.005. No weight update or additional training is involved.

| Model | Probe | P raw | P copula | P− raw | P− copula | U raw | U copula |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen | Depth PC1 | 0.005 | 0.18 | 0.145 | 0.345 | 0.1 | 0.16 |
| Qwen | Core PC1 | 0.005 | 0.94 | 0.11 | 0.085 | 0.14 | 0.135 |
| Qwen | Mid norms | 0.005 | 0.005 | 0.005 | 0.005 | 0.49 | 0.505 |
| Qwen | Mid top five | 0.005 | 0.005 | 0.005 | 0.005 | 0.36 | 0.25 |
| GPT-2 | Depth PC1 | 0.005 | 0.085 | 0.195 | 0.16 | 0.55 | 0.895 |
| GPT-2 | Core PC1 | 0.005 | 0.265 | 0.295 | 0.61 | 0.51 | 0.69 |
| GPT-2 | Mid norms | 0.01 | 0.98 | 1.0 | 0.995 | 0.755 | 0.715 |
| GPT-2 | Mid top five | 0.52 | 0.13 | 0.07 | 0.1 | 0.09 | 0.155 |

The across-layer result depends on the control. With all positions, both models have raw PT probabilities of 0.005 for both PC1 probes. All four probabilities exceed 0.05 after rank Gaussianization. Dropping first positions also removes these nominal raw PT detections. The two pretrained within-layer Qwen probes retain $p_K=0.005$ under both nulls with or without the first position. For its norms, the signed probe also retains $p_\Gamma=0.005$ in all four comparisons. For its top five PCs the signed probabilities all exceed 0.05. No analogous GPT-2 fifth-order detection persists across these controls. This restricts the shared PC1 finding to raw PT with all positions. Appendix C gives convergence diagnostics and additional order tests.

### 8.4 Exploratory replication in a third architecture

The [replication](results/llm_3rd_arch_smollm2_copula_pt.json) compares layer 12 of Qwen2.5-0.5B with layer 16 of SmolLM2-360M, a 32-layer Llama-style model. **MidSubspaceNorms** takes the nonnegative $L_2$ norm of each of five fixed blocks of centered features. A sign reversal within any block leaves its norm and its rank unchanged. Ordering binary bins from low to high therefore avoids the arbitrary PC orientation in `Axes.binaryOrbit`. Deliberately exchanging the two bin labels would still negate the signed score.

Both pretrained norm probes show an excess with **binary $K=2$, NoPos0 and rank-Gaussianized Copula-PT**. All rows use 15,810 retained positions and 199 draws. `KL5` and its surrogate mean are in nats. The last two columns give the one-sided divergence result and the two-sided signed result.

| Model and weights | Probe | $K$ | KL5 | Null mean | $z_K$ ($p_K$) | $z_\Gamma$ ($p_\Gamma$) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Qwen pretrained | Norms | 2 | 0.00225 | 0.00003 | +56.35 (0.005) | +8.47 (0.005) |
| Qwen untrained | Norms | 2 | 0.00001 | 0.00005 | −0.52 (0.625) | −0.39 (0.665) |
| SmolLM2 pretrained | Norms | 2 | 0.00074 | 0.00003 | +15.58 (0.005) | +4.87 (0.005) |
| SmolLM2 untrained | Norms | 2 | 0.00002 | 0.00014 | −0.59 (0.755) | +0.41 (0.695) |
| SmolLM2 pretrained | Top5PCs | 3 | 0.00339 | 0.00103 | +9.42 (0.005) | −0.76 (0.505) |
| SmolLM2 untrained | Top5PCs | 3 | 0.01077 | 0.01395 | −0.86 (0.785) | +0.18 (0.835) |

For the pretrained ternary `Top5PCs` probe in SmolLM2, the $I^{(3)}$ and $I^{(4)}$ scores have $z=+534.6$ and $+49.3$, both with $p=0.005$. **Both ternary top-five observed fits miss tolerance** ($e_4=1.96\times10^{-7}$ pretrained and $2.64\times10^{-6}$ untrained against $10^{-12}$). The four binary norm rows meet both observed and surrogate tolerances. Appendix C.5 gives all eleven comparisons, including a nominal ternary norm result with random weights. The probability floor is $1/200$. These are within-run comparisons with a surrogate ensemble, without independent training replicates.

Theorem 7 explains why orthogonality alone cannot rule out these signals. For example, pretrained Qwen's ternary `MidTop5PCs` in §8.3 has mean absolute raw correlation $4.90\times10^{-16}$ ($0.00$ rounded) after first-position removal. Its Copula-PT $z$ values at orders three, four and five are $+752.82$, $+37.36$ and $+4.25$. The lifting theorem establishes compatibility with diagonal covariance. It makes no prediction about how a transformer produces its activations.

### 8.5 Article-level audit and token-frequency conditioning

The article-level design replaces consecutive positions with one observation per article. This addresses temporal replication (§4.7) and exposes **Confound 8, input-level common-cause mixing**. Even if each conditional law has low order, the log of a mixture is generally not a sum of low-order terms. Common inputs can generate higher-order correlations in neural population models, as shown by Amari et al. [30] and Macke, Opper and Bethge [31]. Here we ask whether the binary evidence persists within groups determined by a measured input alone.

**Sampling and prediction.** The [v1.0.1 primary audit](results/llm_v101_clean_dedup.json) uses the [WikiText-103 raw training split](https://huggingface.co/datasets/Salesforce/wikitext). The parser requires blank lines around top-level headings and preserves internal equals signs, as in `= E = MC ² ( Mariah Carey album ) =`. It takes the first eligible paragraph of at least 160 characters. Before splitting, it removes repeats of either the normalized title (trimmed and lowercased) or the trimmed opening paragraph. Of 28,471 eligible records, 241 repeated a title and none of the remaining paragraphs repeated, leaving **28,230 strictly distinct eligible opening paragraphs**.

For each tokenizer we retain paragraphs that reach zero-based position 32 and sample that position alone. Conservative 33-token-prefix deduplication retains the first occurrence in corpus order. The three tokenizers share **28,205 articles**. For the primary split, each model follows the same seeded permutation of the full corpus (seed 20261215), restricted to its retained rows. Pretrained and untrained weights use the same split.

| Model | Layer | Retained | Train | Evaluation |
| --- | ---: | ---: | ---: | ---: |
| GPT-2 | 6 | 28,212 | 14,106 | 14,106 |
| Qwen2.5-0.5B | 12 | 28,218 | 14,109 | 14,109 |
| SmolLM2-360M | 16 | 28,217 | 14,108 | 14,109 |

**Correction from v1.0.0.** The previous heading regex admitted 486 table lines as headings. The extraction included 248 duplicate articles among 28,954 paragraph records. These audit counts describe the old extraction. Changing the heading boundaries also changes paragraph selection. The v1.0.0 JSON remains unchanged in [the results archive](results). In v1.0.1, `gamma_train` and `gamma_eval` use even-minus-odd parity (`+PARITY_SIGNS`), matching `gamma_lc`.

The [generator](python/run_llm_v101_clean.py) records the corpus order in [the row manifest](receipts/ordered_row_hashes_28230.txt). Each line gives the zero-based index, the first 16 hexadecimal digits of SHA-256 over the title, newline and paragraph, and the title. The JSON includes the full SHA-256 digest of the ordered list of these prefixes.

Training determines the centering vector, PC directions (largest absolute loading positive), coordinate quantiles, stratum cutpoints and tilts. P denotes pretrained weights and U denotes untrained weights (initialization seed 999). The norm probe uses `CenteredSubspaceNorms`, the five consecutive block norms of the centered hidden vector. The PC probe uses `MidTop5PCs`. The binary and ternary encodings use training medians and tertiles respectively. The exact calibration in §4.7 assumes iid article tuples conditional on training, or iid draws within each stratum for the stratified test. Shared topics, sources and editorial conventions can induce dependence across distinct articles. One paragraph per article removes repeated positions within articles without guaranteeing independence between them.

**Unstratified results.** Entries are held out except for the column marked “all”, which reuses training observations and is descriptive. Binary $I_5$ is in nats. The SD is the conditional null standard deviation of $k$ in counts, and $z=-\mathbb E_0 k/\mathrm{SD}_0(k)$ uses the observed origin. The exact two-sided $p_F$ and the predictive $E_{\rm cond}$ answer different questions. The last column gives the unstratified ternary likelihood statistic $G^2=2n\widehat I_5$ with an asymptotic $\chi^2_{32}$ tail. The detailed tables use five significant digits. The four headline comparisons below retain the JSON precision.

| Model · probe | Binary $I_5$ | SD | $z$ | $p_F$ | $E_{\rm cond}$ | $p_F$ all | Ternary $G^2$ ($p$) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 P · norms | 0.00025729 | 1.8917 | 2.7035 | 0.008803 | 33.372 | 0.00078137 | 7.53 (1) |
| GPT-2 P · PCs | 0.00073265 | 1.8179 | -4.9911 | 5.8015e-06 | 34262 | 1.3109e-11 | 92.097 (9.9582e-08) |
| GPT-2 U · norms | 1.2742e-06 | 3.3557 | 0.18887 | 0.88182 | 0.77043 | 0.83359 | 40.861 (0.13546) |
| GPT-2 U · PCs | 4.123e-05 | 3.5934 | 1.0788 | 0.32878 | 1.3668 | 0.32646 | 33.768 (0.38202) |
| Qwen P · norms | 0.001205 | 2.9455 | -5.8286 | 8.1676e-09 | 1.2598e+07 | 2.0823e-19 | 64.183 (0.00062728) |
| Qwen P · PCs | 0.0001343 | 2.7319 | 1.9498 | 0.066239 | 6.6601 | 0.0087124 | 65.995 (0.00037727) |
| Qwen U · norms | 4.0006e-05 | 3.5034 | -1.0612 | 0.31772 | 1.6867 | 0.1057 | 23.343 (0.86722) |
| Qwen U · PCs | 0.00027997 | 3.6183 | -2.8095 | 0.0057655 | 51.556 | 0.00013792 | 36.21 (0.27848) |
| SmolLM2 P · norms | 0.0010946 | 2.7744 | -5.5608 | 5.4674e-08 | 4.7363e+06 | 4.4543e-14 | 80.142 (5.2209e-06) |
| SmolLM2 P · PCs | 0.0017177 | 2.8078 | 6.9428 | 8.9899e-12 | 2.6499e+09 | 3.4917e-16 | 86.333 (6.9467e-07) |
| SmolLM2 U · norms | 0.00016203 | 3.0285 | -2.1269 | 0.046602 | 2.3614 | 0.081537 | 35.564 (0.30408) |
| SmolLM2 U · PCs | 0.00072027 | 3.5489 | -4.5094 | 1.173e-05 | 16582 | 1.4894e-08 | 61.078 (0.0014625) |

Five pretrained probes exceed the single-test threshold of 20 at 5%, including GPT-2 norms. Two untrained PC probes also exceed it (Qwen and SmolLM2). The four headline probes are those highlighted in v1.0.0. We keep that set fixed across splits. The held-out GPT-2 pretrained ternary norm fit has four-site error 4.4129e-09 after 8,000 sweeps against a target of $10^{-14}$. Sparse tables limit the chi-square approximation. The receipt contains no stratified ternary test.

**Stratification and conditional variation.** Within stratum $s$ let $d_s=-\mathbb E_0 k_s$ and $v_s=\operatorname{Var}_0 k_s$. The receipt combines exact conditional moments in a Mantel–Haenszel score and combines conditional likelihood ratios on the log scale,

$$
D=\sum_s d_s,\qquad \mathrm{tot\_sd}=\sqrt{\sum_s v_s},\qquad
z_{\rm MH}=D/\mathrm{tot\_sd},\qquad
\log E_g=\sum_s\log\frac{Z_s(0)}{Z_s(\widehat\psi)}.
$$

The two-sided MH tail $2\Phi(-|z_{\rm MH}|)$ is a normal approximation. The conditional products use finite sums. $E_g$ applies the single pooled training tilt to every stratum. $E_s$ below denotes the **product** using separate training tilts $\widehat\psi_s$ instead. Both test order at most four within every stratum, with different alternatives. A small $E_g$ can reflect an unsuitable common direction. SD measures how much conditional variation remains for a shift test. Power also depends on the alternative.

**Token frequency alone (`tok_freq_quintiles_5`).** Count each token ID at position 32 on the training half. Assign evaluation tokens their frozen counts (zero for unseen IDs), then apply training quintile cutpoints. Ties need not give equal groups. No hidden states enter this stratifier. The shifts compare the pooled numerator with $D$ after conditioning. The table shows the four headline comparisons at full precision. The next table includes all controls.

| Pretrained probe | $p_F$ | Pooled $E$ | Token MH $z$ | MH $p$ | Token $E_g$ | Token $E_s$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 PCs | 5.8015150036936765e-06 | 34262.04844270069 | -1.0313075575830188 | 0.3023966153727544 | 1.1681359622155487 | 1.2079163713470624 |
| Qwen norms | 8.167610977884427e-09 | 12597893.127773067 | -1.868499341626752 | 0.061692501812120534 | 0.002225007345666794 | 44.79194257165796 |
| SmolLM2 norms | 5.467357356338697e-08 | 4736275.911306459 | -2.5125524329009483 | 0.011986129199961984 | 3.98986176840895 | 2.0320748022718194 |
| SmolLM2 PCs | 8.989912539504736e-12 | 2649855626.4689794 | 0.757981901473279 | 0.4484618175424465 | 0.6650175773213491 | 0.32437021066892396 |

| Model · probe | Shift before | Shift after | SD | $z_{\rm MH}$ | $p$ | $E_g$ | $E_s$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 P · norms | 5.1143 | 3.4331 | 1.7734 | 1.9359 | 0.05288 | 6.3619 | 0.0063255 |
| GPT-2 P · PCs | -9.0735 | -0.92025 | 0.89232 | -1.0313 | 0.3024 | 1.1681 | 1.2079 |
| GPT-2 U · norms | 0.63379 | 2.8583 | 3.2292 | 0.88516 | 0.37607 | 0.53849 | 0.042363 |
| GPT-2 U · PCs | 3.8765 | 3.1487 | 3.0495 | 1.0325 | 0.30183 | 1.296 | 0.67111 |
| Qwen P · norms | -17.168 | -4.6175 | 2.4712 | -1.8685 | 0.061693 | 0.002225 | 44.792 |
| Qwen P · PCs | 5.3268 | 2.4619 | 1.2006 | 2.0505 | 0.040312 | 4.2296 | 0.40303 |
| Qwen U · norms | -3.7178 | -3.558 | 3.4944 | -1.0182 | 0.30858 | 1.5938 | 0.40329 |
| Qwen U · PCs | -10.166 | -9.9424 | 3.5858 | -2.7727 | 0.0055589 | 46.572 | 104.16 |
| SmolLM2 P · norms | -15.428 | -5.902 | 2.349 | -2.5126 | 0.011986 | 3.9899 | 2.0321 |
| SmolLM2 P · PCs | 19.494 | 0.8287 | 1.0933 | 0.75798 | 0.44846 | 0.66502 | 0.32437 |
| SmolLM2 U · norms | -6.4414 | -6.5094 | 3.0065 | -2.1652 | 0.030376 | 2.389 | 0.070825 |
| SmolLM2 U · PCs | -16.004 | -15.351 | 3.5083 | -4.3755 | 1.2116e-05 | 9929.3 | 27945 |

Strict deduplication preserves the three main findings. The four headline probes yield large pooled e-values. Token-frequency conditioning attenuates all four under the global tilt (Confound #8), and Qwen norms retain evidence under separate tilts. In the primary split, all four $E_g$ fall below 20 and two remain above one. For Qwen norms, the highest-frequency bin contributes 5.172 to $\log E_s=3.802$. The other bins together contribute a negative log ratio. This concentration suggests heterogeneity across bins. It does not identify a causal mechanism.

**Paired split sensitivity.** For seeds 20261215 through 20261225 we refit the four headline pretrained probes on matched splits of the 28,205 common articles (14,102 training and 14,103 evaluation). Token-frequency conditioning gave $E_g < E_{\rm pooled}$ in **44/44** comparisons. Pooled $E\ge20$ in **40/44**, compared with $E_g\ge20$ in **4/44**. For Qwen norms, separate tilts gave $E_s\ge20$ in **7/11** splits. Only **1/11** splits had all four $E_g<1$. These overlapping resplits measure sensitivity to the split rather than independent population replication.

**Norm and joint strata.** `norm_deciles_10` uses ten training deciles of the total centered norm. `joint_norm5_x_tok3_15` crosses norm quintiles with token-frequency tertiles. The rule requiring at least 20 held-out observations leaves 14 joint strata for pretrained GPT-2 (11 training and 12 held-out observations excluded) and 15 elsewhere.

| Model · probe | Norm SD | Norm $E_g$ | Norm $E_s$ | Joint SD | Joint $E_g$ | Joint $E_s$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 P · norms | 0 | 1 | 1 | 1.491 | 10.467 | 3.3515 |
| GPT-2 P · PCs | 0.30716 | 43.431 | 162.08 | 0.4516 | 2.7255 | 1.8362 |
| GPT-2 U · norms | 0.17332 | 1.0048 | 0.15058 | 0.29597 | 1.0151 | 1.0581 |
| GPT-2 U · PCs | 3.4581 | 1.5516 | 1.1893 | 3.1101 | 0.83723 | 0.085694 |
| Qwen P · norms | 0.29628 | 1.0096 | 0.76156 | 0.86997 | 16.216 | 3.2254 |
| Qwen P · PCs | 1.8074 | 0.050747 | 26.063 | 1.0611 | 0.36673 | 2.811 |
| Qwen U · norms | 0.28632 | 1.024 | 0.34391 | 0.38922 | 1.3505 | 1.3357 |
| Qwen U · PCs | 3.2218 | 6.0851 | 1.4997 | 3.2065 | 5.1634 | 13.3 |
| SmolLM2 P · norms | 0.075879 | 1.0049 | 0.91937 | 0.75149 | 2.0402 | 0.41732 |
| SmolLM2 P · PCs | 1.1424 | 13.456 | 4.6547 | 0.87972 | 14.455 | 0.27282 |
| SmolLM2 U · norms | 0 | 1 | 1 | 0.61459 | 1.0654 | 0.81736 |
| SmolLM2 U · PCs | 2.4496 | 183.02 | 0.011098 | 2.497 | 334.17 | 6.8808 |

For centered vector $h$ with five blocks $h_j$ and unused tail $r$, Pythagoras gives

$$
\sum_{j=1}^5\lVert h_j\rVert^2+\lVert r\rVert^2=\lVert h\rVert^2 .
$$

Block width is $\lfloor d/5\rfloor$. The five squares sum exactly to the full squared norm for SmolLM2 ($d=960$). Qwen ($896$) and GPT-2 ($768$) leave one and three coordinates respectively. Narrow total-norm bins constrain the same quantities being tested, often leaving few feasible parity moves. The small conditional SDs for Qwen and SmolLM2 norms limit the interpretation of attenuation under norm stratification. The PC probes can retain evidence under this design. For comparison, the historical v1.0.0 SmolLM2 pretrained PC global product under norm deciles rounds to 22.96.

**Latent-class comparison.** Fit a mixture of $M=2$ or $3$ independent Bernoulli products by EM on training counts only, using 20 deterministic restarts per fit,

$$
P_M(x)=\sum_{c=1}^M\pi_c\prod_{j=1}^5\theta_{cj}^{x_j}(1-\theta_{cj})^{1-x_j}.
$$

The fitted law predicts $I_5^{(M)}$ in nats and $\psi_M=\sum_x s_x\log P_M(x)$. The evaluation tilt uses the half-count convention. Each $p_M$ column below gives the exact conditional Fisher probability for the frozen prediction $\psi=\psi_M$, a test of that one contrast. It does not test the entire mixture family or global optimality of the EM fit.

| Model · probe | Eval $I_5$ | Eval $\widehat\psi$ | $I_5^{(2)}$ | $\psi_2$ | $p_2$ | $I_5^{(3)}$ | $\psi_3$ | $p_3$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| GPT-2 P · norms | 0.00025729 | 1.4243 | 0.00068968 | -3.0345 | 8.4078e-17 | 0.00021637 | 1.2853 | 0.7969 |
| GPT-2 P · PCs | 0.00073265 | -2.1809 | 1.041e-08 | 0.0053333 | 5.524e-06 | 7.3571e-07 | -0.050757 | 9.2078e-06 |
| GPT-2 U · norms | 1.2742e-06 | 0.056258 | 3.1975e-06 | -0.089361 | 0.65555 | 2.2443e-05 | -0.2349 | 0.3706 |
| GPT-2 U · PCs | 4.123e-05 | 0.30018 | 1.9181e-11 | -0.00020062 | 0.32877 | 5.7502e-06 | -0.11103 | 0.1633 |
| Qwen P · norms | 0.001205 | -1.9791 | 5.405e-05 | -0.41428 | 5.1289e-06 | 0.00034754 | -1.0784 | 0.010676 |
| Qwen P · PCs | 0.0001343 | 0.71323 | 1.9192e-07 | -0.021454 | 0.065684 | 1.4864e-05 | -0.20542 | 0.016828 |
| Qwen U · norms | 4.0006e-05 | -0.30289 | 9.3673e-06 | -0.14732 | 0.66757 | 3.3978e-05 | -0.27975 | 1 |
| Qwen U · PCs | 0.00027997 | -0.77645 | 1.2219e-08 | 0.0050742 | 0.0056921 | 6.2542e-07 | -0.036439 | 0.0086848 |
| SmolLM2 P · norms | 0.0010946 | -2.0003 | 5.1797e-05 | 0.43509 | 2.2824e-11 | 1.1864e-05 | 0.20737 | 2.1509e-09 |
| SmolLM2 P · PCs | 0.0017177 | 2.483 | 0.00011421 | -0.51529 | 1.1133e-16 | 0.00041091 | 1.0226 | 8.1257e-05 |
| SmolLM2 U · norms | 0.00016203 | -0.70356 | 0.0013609 | -2.0612 | 6.1174e-05 | 1.9898e-05 | -0.24446 | 0.18639 |
| SmolLM2 U · PCs | 0.00072027 | -1.2691 | 7.8808e-12 | -0.00012977 | 1.173e-05 | 6.1824e-05 | -0.36502 | 0.0018876 |

The fitted mixtures restrict each class to independent coordinates. Frequency stratification allows arbitrary lower-order structure within groups. These comparisons cannot identify a unique cause or test a continuous-frequency model.

**Why random weights are limited controls.** Exact simultaneous bit-flip symmetry $p(x)=p(1-x)$ forces $\psi=0$ for a positive binary law because complementary cells have opposite parity on five sites. Approximate symmetry away from zero can thus give small $I_5$ in random-weight models. Median balance alone does not imply this symmetry, especially for norms. The untrained rows give a useful baseline, but training can change sensitivity to lexical frequency. They cannot exclude input mixing in a trained representation.

The [verifier](python/verify_empirical_receipts.py) enumerates the pooled and within-stratum binary tables, checks both products and reconstructs the fitted mixture predictions. It recomputes sensitivity counters from the per-seed e-values. The receipt omits resplit counts and ternary cell tables. Repeating extraction requires the source corpus and models. All comparisons are exploratory across probes, strata and prediction rules.

## 9. Structural controls and interpretation

### 9.1 Static connectomes

The structural experiments ask whether observed graph geometry differs from rewiring, weight permutation or left–right reassignment. They contain no activity series. Work on metric structural connectomes [22] motivates examining a distance statistic separately from a dynamical information measure.

For the White reconstruction [23], we [sum synapse counts](python/celegans_hoi_pilot.py) over both directions, discard self-loops and nonpositive weights and retain the largest connected component. An edge of weight $w$ has length $1/\log(1+w)$. Distances are shortest-path lengths. The [paired comparison](receipts/celegans_vs_gromov_delta.stdout) evaluates $s$ and $\delta/D$ on the same 30,000 sampled quintets in each graph. The [driver](python/celegans_vs_gromov_delta.py) uses 50 Maslov–Sneppen rewirings (MS) and 50 fixed-topology weight shuffles (WS), with 5,000 sampled quintets per null graph. Rewiring uses six attempted swaps per edge and retains the largest connected component, which can be smaller than the input graph. The [weight control](python/celegans_structural_controls.py) permutes the observed edge weights without moving edges. A single random stream seeded with 20261214 drives graph and quintet sampling. The Pearson coefficient compares the two statistics within the real graph. The reported $z$ values compare graph means to the null ensembles.

| Edges | Nodes/edges | $r$ | Measure | Mean | MS mean ± SD | MS $z$ | WS mean ± SD | WS $z$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| all | 309/2511 | 0.5268 | $s$ | 0.01274 | 0.01844 ± 0.00061 | -9.40 | 0.01790 ± 0.00045 | -11.52 |
| all | 309/2511 | 0.5268 | $\delta/D$ | 0.07514 | 0.10780 ± 0.00303 | -10.79 | 0.09768 ± 0.00274 | -8.22 |
| chemical | 281/2075 | 0.5159 | $s$ | 0.01417 | 0.01837 ± 0.00060 | -6.97 | 0.01961 ± 0.00042 | -12.89 |
| chemical | 281/2075 | 0.5159 | $\delta/D$ | 0.09075 | 0.10755 ± 0.00364 | -4.62 | 0.11169 ± 0.00220 | -9.53 |
| electrical | 274/566 | 0.5410 | $s$ | 0.01229 | 0.01492 ± 0.00134 | -1.96 | 0.01420 ± 0.00051 | -3.75 |
| electrical | 274/566 | 0.5410 | $\delta/D$ | 0.06862 | 0.08979 ± 0.00746 | -2.84 | 0.07640 ± 0.00251 | -3.10 |

The two scores correlate positively in each graph and both observed means lie below both null means. The tests reuse vertices and edges. These descriptive differences cannot establish an interaction order.

**Historical parity error.** The [earlier structural output](receipts/celegans_structural_controls.stdout) used a cycle list with repeated undirected tours and a parity misassignment. For example, 02431 duplicates 01342 up to reversal and 03214 is odd. The earlier all-edge mean 0.01956 and the paired comparison's 0.01274 are different outputs. We exclude the earlier tour means, threshold crossings and associated null statistics from inference. Its binary topology controls are unaffected by tour parity. The transitivity $z$ values are +36.22, +21.07 and +18.18 for all, chemical and electrical edges, with rich-club $z$ values +0.35, -1.20 and +0.18. The supplied kernel enumerates tours by permutation parity and checks invariance under relabeling. Both structural outputs were replayed against the same source graph. The historical output matches exactly under Python 3.9. Under Python 3.13 only the three spanning-tree controls differ, all below $10^{-16}$. The corrected paired output matches exactly under Python 3.13.

For the Cook reconstruction [24], [the orientation experiment](results/worm.json) selects ten bilateral classes (AVA, AVB, AVD, AVE, PVC, RIM, AIB, AIY, AIZ and RIA) and compares the Euclidean distances between square roots of normalized outgoing chemical profiles over 454 targets. It averages over the 252 five-class subsets and pairs every side assignment with its complement. The recorded mean is 0.006224904973105521 versus 0.006487064453367785 across all assignments. Using a tie tolerance of $10^{-12}$, exactly 700 of 1,024 assignments meet the upper-tail comparison, $p=0.68359375$. This orientation control does not select the anatomical assignment as unusually large.

### 9.2 Limits of the comparison

The population counterexample and the empirical contrast have different logical status. Even perfect estimation of pairs and O-information leaves the two laws of Theorem 4 indistinguishable. Four-site matching resolves that ambiguity for a positive population law. A finite, discretized estimate of the resulting divergence still depends on the chosen variables, sampling, smoothing and null ensemble.

Our human evidence is limited to **macroscopic scalp EEG and whole-cortex BOLD fMRI summaries**. It places no bound on single-neuron microcircuits, intracellular dynamics or behavior outside the observed conditions. A reference change, a hemodynamic low-pass filter and a hidden-layer projection each define a different observation of a system. The model tests use either consecutive positions or distinct articles and a small set of weight realizations, without independent training replicates. Neither comparing nominal probabilities nor subtracting surrogate $z$ scores constitutes a direct between-system test. A stronger comparison would match record lengths, sampling and probe definitions and estimate variation over people, texts and independently trained models.

Sections 4.7 and 8.5 identify two distinct problems. Counting temporally dependent positions can make an instantaneous order claim look compelling under a phase comparison. Moving to one observation per article addresses that problem. It still leaves the distribution of words being pooled. In the article audit, token-frequency conditioning attenuates the four headline pooled e-values under the same training tilts. Separate tilts retain evidence for Qwen norms. These findings are compatible with common inputs and heterogeneous conditional structure.

An order claim therefore needs a specified observation map, sampling unit, conditioning variables and reference law. An irreducible term in the observed distribution does not identify a five-part computational mechanism, synergy in an information decomposition or a boundary between biological and artificial systems.

## Appendix A. Related formal results and scope

### A.1 Finite parity sums and grouping

For symmetric edge weights define $Z_E(w),Z_O(w)$ as sums over the six tours of each parity, with a tour contributing the product of its five edge weights. These are unrelated to the calibrated EEG statistic $Z$. If $w_{ij}=u_i u_j c_{\pi(i),\pi(j)}$ off the diagonal, $c$ is symmetric and $\pi:V\to V$ is noninjective, then $Z_E(w)=Z_O(w)$. The common factor is $(\prod_i u_i)^2$. Exchanging two labels with the same image pairs the remaining products.

For any symmetric Buneman array $d$ and real $q>0$ the two sums agree for $w_{ij}=q^{d_{ij}}$. To see the reduction, subtract $d_{i0}+d_{j0}$ from $d_{ij}$ and choose an off-diagonal minimizing pair in the resulting array. The four-point inequalities force these two rows to agree at every other column. Collapse the pair and restore the endpoint factors. This proves equality at finite $q$, stronger than the equality of maxima alone.

Over a field $k$, let $S_q,T_q$ be the respective direct sums of cycle tensors, each cycle the tensor product of its five dimension-$q$ wires. A spectral point $F$ evaluates these sums by the two partition functions for its wire distance. For a positive integer $q$, a Buneman wire distance implies equal real spectral values. A separate theorem gives equality for the companion `S_C5` and `T_C5` whenever $d_F(a,b)=0$ for some $a\ne b$ and $q\ge1$.

The grouping result has an additional hypothesis. Fix $q\ge2$ and `OAI.Hierarchy.HasSpectralFlat k 2`. Let natural coefficient arrays $c,d$ on a common finite support $A\subset\mathbb N^2$ differ somewhere on $A$ but agree in the sums over every total degree. Evaluate their polynomials in the restriction classes of $S_q,T_q$. The resulting classes differ, yet any score determined by the collection of classes after all surjective noninjective groupings is equal on them. No linearity assumption is needed. This concerns tensor restriction [25,26] and the formal definitions in [27]. It supplies no theorem about physiological integration or transition probabilities.

### A.2 A quantitative barrier for claims of macroscopic coherence

The following comparisons concern specified mathematical models. None of the EEG or BOLD analyses measures branch visibility, rank or overlap. Applying these bounds to a proposed physical mechanism would first require an independently justified encoding and measurements of the premises.

**Visibility.** In `Brain.visibility` take $0\le v\le1$, gain $\gamma>0$, $f\le1$, $h\le D_0$ and real $a,b$. If

$$
(D_0+\gamma)[v+(1-v)(a^2+b^2)]\le vf+(1-v)(a^2+b^2)h,
$$

then $\gamma(1-v)(a+b)^2\le2v(1-D_0-\gamma)$. The key inequality is $(a+b)^2\le2(a^2+b^2)$. In the separate two-wire example in [visibility_check.py](python/visibility_check.py), with probabilities $(2/3,1/3)$ and total branch power $17/9$, the conditional fidelity is

$$
F_v=\frac{v+(1-v)41/81}{v+(1-v)17/9}.
$$

Cross multiplication gives $F_v>2/3$ exactly when $v>61/88$. This threshold belongs to that example. The Lean statement is the general implication above.

**Finite scalar comparison.** The conclusion of `Brain.finite_2048` is exactly

$$
\frac{75273}{100000}<\frac{3163380}{2050^2},\qquad
\left(\sqrt{1-\frac{1104841}{2050^2}}+\frac{2}{2048}\right)^2<\frac{73878}{100000}.
$$

[The integer certificate](python/finite_certificate.py) recomputes capacities and counts separately for $(m,\ell)=(1024,128),(2048,280)$ in the notation of the transversal-cut calculation [25]. This $m$ is a size parameter. Lean checks the displayed scalar comparison, independently of the counting algorithm.

**Harmonic target.** Set $N=2^{1024}$, $H=\sum_{i=0}^{N-1}1/(i+1)$ and $u_{ij}=1/\sqrt{(i+1)(j+1)}$. Complex matrices $A,B$ have rows and columns indexed by pairs in $\{0,\ldots,N-1\}^2$, hence size $N^2\times N^2$. Define $B^\Gamma_{(i,j),(k,l)}=B_{(i,l),(k,j)}$ and

$$
f=\left|\sum_{i,j}\frac{u_{ij}}{H}(A+B)_{(i,j),(i,j)}\right|^2,\qquad
L=\|A\|_F+\|B\|_F.
$$

Under $\operatorname{rank}A\le N$, $\operatorname{rank}B^\Gamma\le N$ and $\|A+B\|_F=1$, Lean proves both $L\le2^{128}\Rightarrow f\le7184155/10000000$ and $L\le2^{136}\Rightarrow f\le7300795/10000000$. The superscript here denotes partial transpose, independent of the empirical $\Gamma$. These are upper bounds for the stated target, with no neural parameter estimates.

## Appendix B. Formal verification inventory

The 92 standalone Lean v4.34.1 files comprise 51 [companion dependencies](lean/deps) and 41 Track B modules. Four core files and nine [source geometry modules](lean/astra62) contribute 44 checks. Nine [ternary contrasts modules](lean/astra63) add 17, ten [parity and stability modules](lean/astra64) add 21 and nine [memory and document tests modules](lean/astra65) add 29 (10 `Bags` and 19 `Ghost`). All [111 unique unconditional standard-axiom theorems](receipts/lean_111_unconditional.stdout), including supporting lemmas, list exactly `[propext, Classical.choice, Quot.sound]`. Mathematical hypotheses remain explicit in the statements. No proof placeholders or extra axioms are required.

Compilation treated warnings as errors using Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and the OpenAI project [27]. [Independent kernel replay](receipts/leanchecker.stdout) covers **41/41 `leanchecker` core modules**, including files that only define proof targets. The [Ternary contrasts](receipts/astra63_lean_17.stdout), [Parity and stability](receipts/astra64_lean_21.stdout) and [Memory and document tests](receipts/astra65_lean_29.stdout) control logs record rejection of 16, 24 and 30 deliberately altered target types, respectively. These checks test whether the proofs match the intended statements. The rank bounds follow by linear algebra from the checked identities. The sharpness limits in §4.6 and numerical applications are separate arguments.

| Source | Checked declaration | Content |
|---|---|---|
| [Gate0](lean/Gate0.lean) | `Gate0.pentagram_quartet_bound` | Quartet bound for symmetric arrays with the stated envelope |
| [Gate0](lean/Gate0.lean) | `Gate0.spectral_joint_bound` | Minimum of quartet and golden bounds on a wire distance |
| [Gate0](lean/Gate0.lean) | `Gate0.matched_pair` | Positive balanced perturbations preserve linear controls |
| [Brain](lean/Brain.lean) | `Brain.spectral_tree` | Equality of spectral values on Buneman wires |
| [Brain](lean/Brain.lean) | `Brain.pendant_collapse` | Noninjective endpoint factorization equates parity sums |
| [Brain](lean/Brain.lean) | `Brain.buneman_partition_function` | Equal finite parity sums for $q^{d_{ij}}$, $q>0$ |
| [Brain](lean/Brain.lean) | `Brain.finite_2048` | Two scalar inequalities at size parameter 2048 |
| [Brain](lean/Brain.lean) | `Brain.entropy_cost` | Conditional quadratic cost in §4.2 |
| [Brain](lean/Brain.lean) | `Brain.grouped_score` | Distinct classes with equal grouped scores under the flatness hypothesis |
| [Brain](lean/Brain.lean) | `Brain.visibility` | General two-branch inequality in Appendix A |
| [Brain](lean/Brain.lean) | `Brain.matched_budget` | One shared quartet budget bounds the response |
| [Brain](lean/Brain.lean) | `Brain.residual_tv` | Centered residual bounds the weighted difference |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.tree_zero_pentagram_synergy` | Both gaps vanish on symmetric Buneman arrays with positive peak |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.ultrametric_zero_pentagram_synergy` | Both vanish on symmetric ultrametrics with positive peak |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.line_zero_pentagram_synergy` | Both vanish for line placements with positive peak |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.cat0_spectral_synergy_le_goldCap` | $0\le s\le g_*$ for spectral wires with positive peak |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.regular_pentagon_synergy_eq_goldCap` | Regular pentagon peaks and equality to $g_*$ |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.merger_blind_pentagram_spectral_value` | A zero-distance pair gives equal spectral values |
| [QuantumPhiBlindness](lean/QuantumPhiBlindness.lean) | `TrackBConsciousness.quantum_coherence_cancellation_gap_2pow1024` | Two harmonic-target implications in Appendix A |
| [ClassicalHOIGeometry](lean/ClassicalHOIGeometry.lean) | `ClassicalHOI.gaussian_markov_tree_zero_pentagram_synergy` | Tree log-correlation substitution preserves both zeros |
| [ClassicalHOIGeometry](lean/ClassicalHOIGeometry.lean) | `ClassicalHOI.markov_chain_oinfo_strictly_positive_while_pentagram_zero` | Positive chain log expression and both geometric zeros |
| [ClassicalHOIGeometry](lean/ClassicalHOIGeometry.lean) | `ClassicalHOI.cyclic_ring_exact_pentagram_synergy` | Ring maxima, score formula and strict positivity |
| [ClassicalHOIGeometry](lean/ClassicalHOIGeometry.lean) | `ClassicalHOI.cyclic_ring_cat0_phase_transition` | Ring ceiling equivalent to the chord ratio inequality |
| [Orient62](lean/astra62/Orient62.lean) | `Five.Best.shift` | Rotation preserves the parameters of `Best` |
| [Orient62](lean/astra62/Orient62.lean) | `Five.orient` | A metric admits the orientation in §2.2 |
| [Bound62](lean/astra62/Bound62.lean) | `Five.bounds` | Five inequalities for $m,D,Q,M$ in §2.2 |
| [Bound62](lean/astra62/Bound62.lean) | `Five.ratio_eq` | Ratio identity for any two real peaks with positive maximum |
| [Bound62](lean/astra62/Bound62.lean) | `Five.upper` | Every metric lies in the stated region |
| [Interpolate62](lean/astra62/Interpolate62.lean) | `Five.bself` | Blending equal arguments returns that argument |
| [Interpolate62](lean/astra62/Interpolate62.lean) | `Five.interpolate` | Convex blending preserves `Cert` |
| [Realize62](lean/astra62/Realize62.lean) | `Five.lowEdge` | For $0\le t\le1$, `Cert` at $(t,4-t/2,0)$ |
| [Realize62](lean/astra62/Realize62.lean) | `Five.highEdge` | For $0<t\le1$, `Cert` with $M,m>0$ and $F(t)\le m/M$ |
| [Realize62](lean/astra62/Realize62.lean) | `Five.realize` | Realization by nonnegative cuts at diameter one |
| [Realize62](lean/astra62/Realize62.lean) | `Five.sharp` | Equivalence between the region and cut realization |
| [Entropy62](lean/astra62/Entropy62.lean) | `Five.normalized` | Mass sums to one for any real bias array |
| [Entropy62](lean/astra62/Entropy62.lean) | `Five.cell_eq` | Cell mass equals the product over visible bits |
| [Entropy62](lean/astra62/Entropy62.lean) | `Five.shannon_eq` | Expected surprisal of the observed cell equals the sum of visible bit entropies |
| [Entropy62](lean/astra62/Entropy62.lean) | `Five.bitSurj` | Binary entropy in bits covers $[0,1]$ for biases in $[0,1]$ |
| [Source62](lean/astra62/Source62.lean) | `Five.zero` | The owner table has zero O-information for all weights |
| [Source62](lean/astra62/Source62.lean) | `Five.bridge` | The VI array of the table equals the specified cut array |
| [Source62](lean/astra62/Source62.lean) | `Five.sourceRange` | Region equivalent to the probability and entropy realization in §2.2 |
| [Consequences62](lean/astra62/Consequences62.lean) | `Five.matching` | Match both normalized scores of any metric with such a source |
| [Consequences62](lean/astra62/Consequences62.lean) | `Five.branches` | Explicit active branches of the ceiling on $[0,1]$ |
| [Consequences62](lean/astra62/Consequences62.lean) | `Five.maximum` | Ceiling at most $1/5$, with equality exactly at $t=1/2$ |
| [Basis63](lean/astra63/Basis63.lean) | `Ternary.basis_line` | Each binary anchor basis table has zero line sums |
| [Basis63](lean/astra63/Basis63.lean) | `Ternary.basis_at` | Evaluation at binary cells gives the Kronecker delta |
| [Basis63](lean/astra63/Basis63.lean) | `Ternary.synth` | Every linear combination of the basis tables has zero line sums |
| [Basis63](lean/astra63/Basis63.lean) | `Ternary.coordinates` | Zero line sums are equivalent to expansion from the 32 binary cells |
| [Orbit63](lean/astra63/Orbit63.lean) | `Ternary.cube_perm` | Reordering the kernel permutes the corresponding anchor contrast |
| [Orbit63](lean/astra63/Orbit63.lean) | `Ternary.expand_score` | Pair a residual with a kernel by summing anchor values times contrasts |
| [Orbit63](lean/astra63/Orbit63.lean) | `Ternary.complement` | The score sum for a cycle and its star is independent of order for cyclic kernels |
| [Rank63](lean/astra63/Rank63.lean) | `Ternary.six` | Every ordering gives one of six representatives or its complement, uniformly in the residual and cyclic kernel |
| [Rank63](lean/astra63/Rank63.lean) | `Ternary.alternating` | Even and odd permutations of the final three labels give equal score sums |
| [Invisible63](lean/astra63/Invisible63.lean) | `Ternary.hit_line` | Each modular indicator sums to one along every line |
| [Invisible63](lean/astra63/Invisible63.lean) | `Ternary.transitive` | All distinguished sites give equal indicator scores under any reordering of a cyclic kernel |
| [Invisible63](lean/astra63/Invisible63.lean) | `Ternary.score_model` | The model score is the uniform score plus the scaled indicator difference |
| [Invisible63](lean/astra63/Invisible63.lean) | `Ternary.invisible` | A positive nonuniform family with uniform proper marginals matches every reordered cyclic score |
| [KL63](lean/astra63/KL63.lean) | `Ternary.divergence` | Exact strictly positive divergence of the invisible family from uniform for $0<t<1$ |
| [Cert63](lean/astra63/Cert63.lean) | `Ternary.divergence_nonneg` | Nonnegative KL divergence to a positive law |
| [Cert63](lean/astra63/Cert63.lean) | `Ternary.kl_entropy` | KL equals negative entropy minus the expected log trial density |
| [Cert63](lean/astra63/Cert63.lean) | `Ternary.certificate` | Upper bound on feasible entropy gain by trial KL plus twice the log contrast defect |
| [Lift64](lean/astra64/Lift64.lean) | `Axes.lift` | Two atoms per ternary cell realize balanced positive laws with zero means and prescribed positive diagonal covariance |
| [Basis64](lean/astra64/Basis64.lean) | `Axes.orthogonal` | Walsh character inner products equal $2^n$ on the diagonal and zero elsewhere |
| [Basis64](lean/astra64/Basis64.lean) | `Axes.symmetric` | The character matrix is symmetric |
| [Basis64](lean/astra64/Basis64.lean) | `Axes.inversion` | Applying the unnormalized Walsh transform twice gives $2^n$ times the input |
| [Basis64](lean/astra64/Basis64.lean) | `Axes.lines` | Every ternary product contrast has zero line sums |
| [Basis64](lean/astra64/Basis64.lean) | `Axes.expansion` | Walsh coefficients of extreme cells expand $2^n r$ in product contrasts |
| [Sign64](lean/astra64/Sign64.lean) | `Axes.dot_sum` | Pairing the expansion with a kernel gives $2^n\langle r,g\rangle$ |
| [Sign64](lean/astra64/Sign64.lean) | `Axes.diagonal` | Each transformed orientation score factors into an extreme-cell coefficient and $d_m$ |
| [Sign64](lean/astra64/Sign64.lean) | `Axes.recovery` | Nonzero $d_m$ for every mask permit recovery of the full residual |
| [Sign64](lean/astra64/Sign64.lean) | `Axes.average` | Sum over orientations equals $(-1)^n r(1,\ldots,1)d_0$ |
| [Energy64](lean/astra64/Energy64.lean) | `Axes.gram` | Orthogonal product contrasts have squared norms given by factors 6 and 2 |
| [Energy64](lean/astra64/Energy64.lean) | `Axes.coefficient` | Extreme-cell Walsh coefficients equal scaled orthogonal projection coefficients |
| [Energy64](lean/astra64/Energy64.lean) | `Axes.energy` | Exact squared residual norm from all oriented scores when every $d_m$ is nonzero |
| [Spread64](lean/astra64/Spread64.lean) | `Axes.max_cell` | Each absolute entry of a residual is at most $2^{-n}\lVert r\rVert_1$ |
| [Spread64](lean/astra64/Spread64.lean) | `Axes.spread` | Zero line sums imply $2^n\lVert r\rVert_2^2\le\lVert r\rVert_1^2$ |
| [KL64](lean/astra64/KL64.lean) | `Axes.finite_kl` | Finite Pinsker inequality in nats with a positive reference law |
| [KL64](lean/astra64/KL64.lean) | `Axes.strong` | Matched proper marginals give $2^n\lVert p-q\rVert_2^2\le2D_{\rm KL}(p\Vert q)$ for positive $q$ |
| [KL64](lean/astra64/KL64.lean) | `Axes.regret` | Entropy gain over a positive feasible fit is at most $2^{-(n+1)}\lVert L\rVert_2^2$ |
| [KL64](lean/astra64/KL64.lean) | `Axes.stability` | For feasible laws with at least the fit entropy, $4^n\lVert y-F\rVert_2^2\le4\lVert L\rVert_2^2$ |
| [Binary64](lean/astra64/Binary64.lean) | `Axes.binary` | Zero binary line sums are equivalent to a scalar multiple of parity |
| [Binary64](lean/astra64/Binary64.lean) | `Axes.binaryOrbit` | Permuting binary sites preserves the score and axis reversals multiply it by mask parity |
| [Test65](lean/astra65/Test65.lean) | `Bags.gibbs` | Expected log reference mass is at most negative entropy |
| [Test65](lean/astra65/Test65.lean) | `Bags.jensen` | The weighted geometric mean of positive values is bounded by the arithmetic mean |
| [Test65](lean/astra65/Test65.lean) | `Bags.pointwise` | The bag score is bounded by a product of within-bag mean likelihood ratios |
| [Test65](lean/astra65/Test65.lean) | `Bags.budget` | The expected ratio factors sum to the number of bags |
| [Test65](lean/astra65/Test65.lean) | `Bags.valid` | Under the pooled null, the score has expectation at most one for independent bags |
| [Test65](lean/astra65/Test65.lean) | `Bags.threshold` | For a nonnegative score of mean at most one the tail at positive $t$ is at most $1/t$ |
| [Test65](lean/astra65/Test65.lean) | `Bags.ceiling` | The bag score is bounded by the exponential of $n$ times the entropy gain |
| [Line65](lean/astra65/Line65.lean) | `Bags.eliminate` | Vanishing sums on one family of lines imply zero total sum |
| [Line65](lean/astra65/Line65.lean) | `Bags.orth` | Zero line sums imply orthogonality to functions ignoring that coordinate |
| [Line65](lean/astra65/Line65.lean) | `Bags.proper` | Equal four-site margins imply equal pairings with every lower-order potential |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.vanish` | Each coordinate line of the signed modular contrast sums to zero |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.zero` | The modular contrast sums to zero on the full cube |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.size` | The five-trit space has 243 elements |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.channel` | Every conditional emission is a law with four-coordinate masses $1/81$ |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.one` | Mixing the flag in proportions one to two gives the uniform law at fixed orientation |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.blind` | For tests missing a coordinate, each emission agrees in expectation with the uniform law |
| [Memory65](lean/astra65/Memory65.lean) | `Ghost.nine` | Path test functions factor when at most one time sees all five coordinates and the one-time laws are uniform |
| [Lag65](lean/astra65/Lag65.lean) | `Ghost.shift` | A common additive shift of the factors leaves their product pairing with the contrast unchanged |
| [Lag65](lean/astra65/Lag65.lean) | `Ghost.reproduce` | Pairing the kernel with the modular contrast gives 243 times the contrast |
| [Lag65](lean/astra65/Lag65.lean) | `Ghost.centered` | Each row of the kernel sums to zero |
| [Lag65](lean/astra65/Lag65.lean) | `Ghost.lag` | The kernel paired with the specified two-emission mixture equals its coefficient |
| [Lag65](lean/astra65/Lag65.lean) | `Ghost.power` | Expected summed kernel equals $32n$ plus the specified off-diagonal means |
| [Sign65](lean/astra65/Sign65.lean) | `Ghost.even` | Simultaneous negation preserves the modular contrast |
| [Sign65](lean/astra65/Sign65.lean) | `Ghost.odd` | The signed product of middle-coded trits pairs to zero with the contrast |
| [Sign65](lean/astra65/Sign65.lean) | `Ghost.binary` | Each randomized median pattern has conditional mass $1/32$ |
| [Chain65](lean/astra65/Chain65.lean) | `Ghost.stationary` | The orientation and flag weights define a probability law |
| [Chain65](lean/astra65/Chain65.lean) | `Ghost.chain` | The redraw kernel preserves that law and its $n$-step retention is $a^n$ |
| [Chain65](lean/astra65/Chain65.lean) | `Ghost.marginal` | The stationary mixture of emissions is uniform |
| [Chain65](lean/astra65/Chain65.lean) | `Ghost.two` | For two emissions with the given transition the kernel mean is $a^n$ |

<details>
<summary>Memory and document tests · all 29 Lean declaration signatures</summary>

The headers below reproduce the source binders and result types with proofs omitted. The named propositions expand in [TestGoal65](lean/astra65/TestGoal65.lean), [MemoryGoal65](lean/astra65/MemoryGoal65.lean) and [ChainGoal65](lean/astra65/ChainGoal65.lean).

**[Test65](lean/astra65/Test65.lean)**

```lean
namespace Bags
open Finset Real
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem gibbs (p q : X → ℝ) (hp : law p) (hq : law q) (pos : ∀ x, 0 < q x) :
    dot p (log ∘ q) ≤ -entropy p
theorem jensen (p r : X → ℝ) (hp : law p) (hr : ∀ x, 0 < r x) :
    exp (dot p (log ∘ r)) ≤ dot p r
theorem pointwise (a : Fin n → Y → X → ℝ) (q r : X → ℝ)
    (W : (X → ℝ) → Prop) (F : (Fin n → Y) → X → ℝ)
    (ha : ∀ i y, law (a i y)) (hq : law q) (pq : ∀ x, 0 < q x)
    (hw : W (log ∘ q)) (pr : ∀ x, 0 < r x) (hf : agrees W a F)
    (y : Fin n → Y) :
    score a F r y ≤ ∏ i, dot (a i (y i)) (r/q)
theorem budget (p : Fin n → Y → ℝ) (a : Fin n → Y → X → ℝ) (q r : X → ℝ)
    (h : pooled p a q) (pq : ∀ x, 0 < q x) (hr : law r) :
    (∑ i, ∑ y, p i y * dot (a i y) (r/q)) = n
theorem valid : Valid
theorem threshold : Threshold
theorem ceiling : Ceiling
end Bags
```

**[Line65](lean/astra65/Line65.lean)**

```lean
namespace Bags
open Finset

theorem eliminate {A : Type} [Fintype A] (i : Fin 5) (f : (Fin 5 → A) → ℝ)
    (h : ∀ x, (∑ b, f (Function.update x i b)) = 0) : ∑ x, f x = 0
theorem orth {A : Type} [Fintype A] (i : Fin 5) (f g : (Fin 5 → A) → ℝ)
    (h : ∀ x, (∑ b, f (Function.update x i b)) = 0)
    (hg : ∀ x b, g (Function.update x i b) = g x) :
    (∑ x, f x * g x) = 0
theorem proper : Proper
end Bags
```

**[Memory65](lean/astra65/Memory65.lean)**

```lean
namespace Ghost
open Finset

theorem vanish (s : S) (i : Fin 5) (x : X) :
    (∑ b, d s (Function.update x i b)) = 0
theorem zero (s : S) : ∑ x, d s x = 0
theorem size : Fintype.card X = 243
theorem channel : Channel
theorem one : One
theorem blind (h : State) (g : X → ℝ)
    (miss : ∃ i, ∀ x b, g (Function.update x i b) = g x) :
    (∑ x, emit h x * g x) = ∑ x, u x * g x
theorem nine : Nine
end Ghost
```

**[Lag65](lean/astra65/Lag65.lean)**

```lean
namespace Ghost
open Finset

theorem shift (s : S) (f : Fin 5 → T → ℝ) (a : ℝ) :
    (∑ x, d s x * ∏ i, (f i (x i) + a)) =
    ∑ x, d s x * ∏ i, f i (x i)
theorem reproduce (s : S) (x : X) :
    (∑ y, d s y * K x y) = 243 * d s x
theorem centered (x : X) : ∑ y, K x y = 0
theorem lag : Lag
theorem power : Power
end Ghost
```

**[Sign65](lean/astra65/Sign65.lean)**

```lean
namespace Ghost
open Finset

theorem even (s : S) (x : X) : d s (-x) = d s x
theorem odd (s b : S) : (∑ x, d s x * ∏ i, mid (twist (b i) (x i))) = 0
theorem binary : Binary
end Ghost
```

**[Chain65](lean/astra65/Chain65.lean)**

```lean
namespace Ghost
open Finset

theorem stationary (w : S → ℝ) (hw : Bags.law w) : Bags.law (π w)
theorem chain : Chain
theorem marginal (w : S → ℝ) (hw : Bags.law w) (x : X) :
    ∑ h, π w h * emit h x = u x
theorem two : Two
end Ghost
```

</details>

In the table, `Best` records metricity, diameter, quartet gap, a specified tour length, the opposite maximum and a nonnegative difference. `Cert` means existence of nonnegative cut weights satisfying the linear inequalities in [Interpolate62](lean/astra62/Interpolate62.lean). These predicates keep the interpolation argument valid at degenerate auxiliary endpoints. Only genuine metrics enter the range statement.

[The independent finite check](python/verify.py) reconstructs the parity classes from 120 permutations and checks the ten triangles, five quartets, ten cuts and twelve tours against the source definitions. Among $3^{10}=59,049$ arrays with entries in $\{1,2,3\}$, 23,352 are metrics and 12 attain $s=1/5$. It constructs 2,121 rational targets, including both knots and the endpoint $t=1$. The finite checks complement the proofs over real metrics. The full-support extension in §3, the proof of Theorem 5, the conditional enumeration argument of §4.7 and empirical measurements remain outside the Lean claim.

[Exact rational controls](receipts/astra64_controls.stdout) check six ternary lifts (2,916 atoms), 32 interaction directions and 122,880 binary permutation and sign entries. For binary sites every feasible fit is $P+\delta\,\mathrm{parity}$. At an interior maximum the products over even and odd cells agree by differentiating entropy. [Integer bisection](python/astra64/binary.py) brackets the root and a tangent bounds the remaining entropy gain. The tests cover 64 known fits, 64 perturbed brackets, a singleton feasible set and ambiguous or tied surrogate ranks.

## Appendix C. Numerical audit

The [empirical verifier](python/verify_empirical_receipts.py) checks **20/20 empirical JSON receipts**. For §8.5 it checks integer counts and cellwise train-plus-evaluation totals, evaluates log factorials by `math.lgamma`, enumerates the feasible binary tables and solves the binary entropy projection by bisection. Recomputed values must agree with the archived floating-point calculation to absolute error below $10^{-10}$. This tolerance measures agreement between floating-point implementations. The accuracy of the underlying e-value requires a separate check. The clean stratified replay starts from integer cell counts. The historical replay starts from saved conditional moments and log ratios. Fitted latent-class parameters are inputs to the prediction checks. The separate GPU transform check in `results/check.json` is outside the empirical count.

For the historical v1.0.0 receipt, we independently checked the binary calculations starting from the exact integer multinomial coefficient $W(0)=n!w(0)$ and stepping to adjacent tables with

$$
W(k+1)=W(k)\frac{\prod_{s_x=-1}n_x(k)}{\prod_{s_x=1}(n_x(k)+1)}.
$$

Exchanging the parity classes gives the backward step. These exact integer weights are proportional to $w(k)$. We used the ratio of products of $2n_x^{\rm train}+1$ over even and odd cells to evaluate the tilt factor at 55 decimal digits. Across 24 binary tables the largest absolute Fisher probability difference was below $1.1\times10^{-12}$. Across 12 held-out e-values the largest relative difference was below $2.9\times10^{-12}$, corresponding to absolute differences up to $0.00057$ on the original scale.

For v1.0.1 we repeated the integer-weight check on the primary split. Across 24 pooled binary tables (evaluation and combined), the largest absolute Fisher probability difference was below $1.14\times10^{-12}$. Across 12 held-out e-values, the largest relative difference was below $5.57\times10^{-12}$ and the largest absolute difference was about 0.00413. Exponentiation can amplify a small log-scale error on the original scale. These comparisons use 55-digit arithmetic for the tilt and differ from the binary64 replay criterion above.

### C.1 What the diagnostics measure

For a fitted table $\widehat Q_k$ the maximum marginal discrepancy $e_k$ is the largest absolute cell discrepancy across the fitted $k$-site marginals. The identity residual in nats is

$$
e_\Omega=\left|\Omega(\widehat Q_4)-\Omega(P)-3D_{\rm KL}(P\Vert\widehat Q_4)\right|.
$$

These diagnostics measure different aspects of the fit. A small scalar discrepancy alone cannot certify every marginal or provide an error bound on a surrogate rank. The word `exact` in filenames denotes a numerical procedure or record name. Only the rational controls and mathematical identities assert exact arithmetic.

**Bridge and Chennu.** The bridge table in §4.3 reports all saved fit diagnostics for the two laws. [The main Chennu run](results/main.json) records maxima of 16 sweeps, 1.9949319973733282e-16 for the four-site marginal error and 1.4398204850607499e-15 for the highest-order component of the fitted log law. Its solver checks every eight sweeps through 1,024, requiring marginal discrepancy below $10^{-13}$ and dual residual below $10^{-10}$. The [order ladder](results/order_ladder.json) reports maximum $e_2=9.739431483524186\times10^{-14}$ and $e_3=9.948986079422184\times10^{-14}$. The separate [head-to-head record](results/oinfo_head2head.json) gives maximum $e_\Omega=7.89486206444201\times10^{-15}$.

The [independent four-site refit](results/chennu_exact_ipf.json) covers $19\times4\times2=152$ observed laws with at most 15 sweeps. It checks every five sweeps with tolerance $10^{-14}$ and a limit of 1,000. The maximum marginal discrepancy is 9.898332153923661e-15, the maximum identity residual is 7.731852267808814e-15 nats and the maximum absolute cell difference from the saved fit is 3.198049464137043e-14. The [GPU control run](results/check.json) and main run give a Gram error of 9.094947017729283e-16 and a probability-table error of 6.938893903907228e-18. The CPU [orientation record](results/worm.json) has the same Gram error and a table error of 5.204170427930421e-18. These last two controls check transforms, independently of IPF.

**Independent Cambridge certificates.** The [Newton replay](receipts/astra63_audit.stdout) fitted 50, 130 and 210 product moments for $Q_2,Q_3,Q_4$. Each maximum moment discrepancy was below $2\times10^{-15}$. It reproduced all 16 order-ladder rows and both empirical $\Omega$ rows, using the stored calibration and surrogate scores. It did not repeat acquisition or phase generation. In these receipts the printed reference names follow the legacy keys. Read the arrays by index as in §5.3.

Starting from normalized dyadic weights, [the linear certificate](receipts/astra63_bounds.stdout) encloses all 152 increments to widths below $2\times10^{-14}$ nats. Perturbing each input in both directions along $h_0-h_1$ from §4.4 by half its smallest affected mass preserves the proper marginals and all exactly cyclic scores. In all 304 **synthetic** alternatives $I_5$ increases by more than 0.003 nats and by more than 146 times its original value.

[The quadratic certificate](python/astra64/certificate.py) repairs each trial by $F=P+\Pi(q-P)$ and checks positivity and every line exactly. It bounds $\lVert\Pi\log F\rVert_2^2$ by enclosing 32 scalar contrasts. Both certificates use 38 terms of the series for $2\operatorname{atanh}(z)$ after range reduction to $0\le z\le1/3$, with outward rounding in units of $2^{-112}$ nats. The [maximum bracket width](receipts/astra64_verify.stdout) is $1578868967\cdot2^{-112}<3.05\times10^{-25}$ nats over **152/152** tables. [Separate Newton refits](receipts/astra64_stress.stdout) starting from $P$ alone agree by interval overlap on every table.

For each orientation, the repaired score magnitude exceeds the stability radius times $\lVert\Pi g\rVert_2$. Cauchy–Schwarz thus certifies **4,864/4,864** signs for the exact fit. All **152/152** tables attain both $\Gamma$ signs and **133/152** change sign when all five axes reverse together. These are uncalibrated Cambridge state scores. The bounds concern fitting error for the supplied numbers and leave sampling uncertainty and PT ranks separate.

**Earlier fixed-step EEG analyses.** The following order fractions of total correlation are reported separately for each signal. Summary fractions need not sum to one.

| Cohort | Signal | Group | Order 2 | Order 3 | Order 4 | Order 5 |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| EEGMMIDB | Alpha envelope | EO | 0.7483012096564674 | 0.12954061093751043 | 0.09329268858962365 | 0.029827141382154726 |
| EEGMMIDB | Alpha envelope | EC | 0.8391485405917006 | 0.08557093676011268 | 0.06009160961832259 | 0.010538715626862465 |
| EEGMMIDB | Broadband | EO | 0.96439338704971 | 0.021942312715206427 | 0.010900416630697556 | 0.003529690895562209 |
| EEGMMIDB | Broadband | EC | 0.9728629195218821 | 0.014247215660896928 | 0.00919646763985044 | 0.0032264631180276646 |
| ds004504 | Broadband | All | 0.9883730992448482 | 0.007542561163215302 | 0.003039431880702707 | 0.0009446402316596937 |
| ds004504 | Alpha envelope | All | 0.8767016136151699 | 0.07815204249782097 | 0.03376085290955498 | 0.010556575040480838 |

The only reported convergence diagnostic in these files is the maximum identity discrepancy. It measures the error in the entropy identity, which differs from the marginal discrepancy.

| Cohort | Signal | Maximum $e_\Omega$ |
| --- | --- | ---: |
| EEGMMIDB | 8–12 Hz envelope | 0.0035861146794577466 |
| EEGMMIDB | 1–40 Hz raw | 3.712503509473251e-05 |
| ds004504 | 4–40 Hz raw | 2.343444491355556e-05 |
| ds004504 | 8–12 Hz envelope | 0.00029308514893873483 |

Neither EEGMMIDB sensitivity panel supplies further convergence fields. A residual of this size can matter for small contrasts, especially in the alpha-envelope records. We retain the reported ranks and probabilities as descriptive results. The Gaussian statistics are computed without IPF and the order-two comparisons do not depend on the order-four fit. No independent bound on order-two error follows from this table.

**EEG refits in §6.3.** Both analyses test maximum marginal discrepancy every ten sweeps at $10^{-13}$ with a 5,000-sweep limit. A dash means the maximum was not recorded. All four binary $Q_4$ fits meet the marginal tolerance. All four ternary maxima miss it. The largest $e_\Omega$ is smaller in each ternary refit than in the corresponding fixed-step run.

| Cohort | Signal | $K$ | Maximum $e_2$ | Maximum $e_4$ | Maximum $Q_4$ sweeps | Maximum $e_\Omega$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| EEGMMIDB | Alpha | 3 | 9.323097849289752e-14 | 4.840649231773256e-07 | 5000 | 5.833498758585527e-05 |
| EEGMMIDB | Alpha | 2 | 9.331424521974441e-14 | 9.055950433989324e-14 | 80 | 3.640071235969447e-13 |
| EEGMMIDB | Broadband | 3 | 9.681144774731365e-14 | 4.1134322617260126e-08 | 5000 | 3.4839172419094677e-06 |
| EEGMMIDB | Broadband | 2 | 8.093525849517391e-14 | 9.408793189003006e-14 | 50 | 1.515043380464695e-13 |
| ds004504 | Broadband | 3 | — | 2.095662239185933e-08 | 5000 | 1.4316654669850994e-06 |
| ds004504 | Broadband | 2 | — | 9.037909309839165e-14 | 100 | 6.563324916105534e-14 |
| ds004504 | Alpha | 3 | — | 2.0141003043844252e-07 | 5000 | 1.3325551439860583e-05 |
| ds004504 | Alpha | 2 | — | 9.250933352689117e-14 | 50 | 1.0764371165261633e-13 |

**Independent bounds on ternary entropy increments.** The [additional numerical certificate](results/astra63_duality_cert_eeg_cohorts.json) concerns the empirical counts of §6.3. It applies `Ternary.certificate` from §4.6. Put $e_b=\bigotimes_i(\delta_{b_i}-\delta_2)$ for binary $b$ and unit masses $\delta_j$. A difference $r$ with zero four-site marginals equals $\sum_b r(b)e_b$. The identity holds on binary cells, and the zero line sums determine every entry involving symbol 2. For any positive trial $q$, let $\eta=\max_b|\langle e_b,\log q\rangle|$. Every feasible law $y$ satisfies

$$
H(y)-H(P)=D_{\rm KL}(P\Vert q)-D_{\rm KL}(y\Vert q)-\langle y-P,\log q\rangle
\le D_{\rm KL}(P\Vert q)+2\eta.
$$

The last step uses $\sum_b|y(b)-P(b)|\le2$. If $P+\sum_b(q(b)-P(b))e_b$ is nonnegative it gives a feasible lower comparison. Otherwise use zero as a lower bound on the maximum entropy increment. The trial uses a pseudocount of $10^{-9}$ per cell and up to 500 IPF sweeps. The bounds use the original unsmoothed counts and integer logarithm enclosures in units of $2^{-112}$ nats. The following summaries report interval widths and upper endpoints in nats. Lean checks the inequality. The numerical summaries record its application to these cohorts.

| Cohort | Signal | Feasible/total | Median width | Max width | Median upper | Max upper |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| EEGMMIDB | Broadband | 137/200 | 2.184384994246861e-14 | 0.0031711433540880956 | 0.002083315577586561 | 0.0033787935669982246 |
| EEGMMIDB | Alpha | 86/200 | 0.0023468098140215733 | 0.01927021918190779 | 0.009138843132633087 | 0.01927021918190779 |
| ds004504 | Broadband | 69/88 | 1.6975910469531133e-14 | 0.0008778884990234797 | 0.0006583610106572246 | 0.0010389883000606723 |
| ds004504 | Alpha | 47/88 | 2.5919677944894206e-14 | 0.006086525856743798 | 0.00489331177800142 | 0.007996971189232956 |

The EEGMMIDB alpha-envelope lower comparison is feasible for fewer than half the tables. Narrow median widths in the other panels coexist with wider worst cases. Neither the medians nor the upper bounds imply uniformly precise subject-level estimates.


### C.2 Initial pooled fMRI and GPT-2 screen

The [screening record](results/fmri_and_llm_results.json) reports the following observed divergences, signed contrasts, standardized differences, empirical probabilities and identity discrepancies. It gives no marginal-error or iteration fields. Use `KL5_obs` for the fitted divergence. In a finite fit it need not equal the entropy subtraction stored in `I_conn`. For example, the layer-1 top-five-PC values are 8.350805210229264e-05 and 0.00027852101543146546, respectively. The [first GPT-2 control record](results/llm_trained_vs_untrained.json) gives no explicit convergence diagnostics. Its results in §8 have their own surrogate summaries.

| Series | $K_5$ | $z_K$ | $p_K$ | $\Gamma$ | $z_\Gamma$ | $p_\Gamma$ | $e_\Omega$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pooled BOLD | 0.0016807376810714883 | -0.5875232581403971 | 0.685 | -7.91621652005553e-06 | 0.02889792071704413 | 0.995 | 1.5092094240998222e-16 |
| Depth PC1 | 0.0009832449775225897 | 5.014761218097258 | 0.005 | -0.000617945058741352 | -4.707362443593281 | 0.005 | 3.983358781711743e-15 |
| L4–8 core PC1 | 0.0008503375466356821 | 8.385358814081117 | 0.005 | 5.686179838785936e-05 | 9.663999294712083 | 0.005 | 2.3202997943452645e-06 |
| L6 top five | 0.0007977421356473417 | -1.088522777802632 | 0.87 | -0.0001005259004935356 | -0.2731964509306256 | 0.91 | 1.1848161340921592e-15 |
| L1 top five | 8.350805210229264e-05 | -2.7342372750797623 | 1.0 | -1.2742533887746723e-06 | -0.12120753462693909 | 1.0 | 0.0005332628778378449 |
| L12 top five | 0.001485118026976348 | 2.0120119953847513 | 0.04 | 0.00035678724946506396 | 0.5546281263455184 | 0.59 | 2.3685129378614445e-11 |
| L6 norms | 0.0021030036010341166 | 3.4870795385709346 | 0.005 | 0.001543032761457279 | 2.9746160540296147 | 0.01 | 1.8153881176097286e-15 |

### C.3 Dynamic fits for all 28 sensitivity rows

[The sensitivity file](results/qwen25_and_sensitivity_exact_ipf.json) gives `ipf_tol` of $10^{-13}$ for every row. Each entry below gives the reported discrepancy followed in parentheses by the number of sweeps. PT gives the maximum surrogate discrepancy and maximum sweep count, which need not refer to the same draw. P, S and U have the meanings in §8. The final column is in nats.

**Pooled fMRI**

| Probe | $K$ | $e_2$ | $e_3$ | $e_4$ | PT maximum | $e_\Omega$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| MSDL | 3 | 5.551115123125783e-17 (20) | 2.0816681711721685e-17 (20) | 6.938893903907228e-18 (20) | 5.342948306008566e-16 (20) | 2.041769531224702e-15 |
| MSDL | 2 | 5.551115123125783e-17 (20) | 5.551115123125783e-17 (20) | 1.1102230246251565e-15 (10) | 3.852473895449293e-14 (10) | 1.7265919596831658e-16 |

**GPT-2**

| Probe | $K$ | $e_2$ | $e_3$ | $e_4$ | PT maximum | $e_\Omega$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| P · Depth PC1 | 3 | 2.7755575615628914e-16 (40) | 2.914335439641036e-16 (40) | 1.0096090630185017e-14 (30) | 1.532450398245011e-07 (2000) | 1.1213252548714081e-14 |
| P · Depth PC1 | 2 | 2.220446049250313e-16 (30) | 8.326672684688674e-17 (30) | 1.6514567491299204e-15 (20) | 6.050800060064705e-08 (2000) | 1.7143946852427039e-15 |
| P · Core PC1 | 3 | 6.078471059822732e-15 (100) | 1.6736612096224235e-14 (70) | 3.9249386057865844e-14 (70) | 9.257880306595342e-08 (2000) | 1.76632992086867e-12 |
| P · Core PC1 | 2 | 3.169686735304822e-14 (70) | 1.5126788710517758e-14 (60) | 1.6653345369377348e-16 (30) | 9.506812196507803e-08 (2000) | 1.946224214774417e-15 |
| U · Depth PC1 | 3 | 8.087974734394265e-14 (240) | 1.1934897514720433e-14 (110) | 1.7725839410436678e-08 (2000) | 3.750702881361468e-08 (2000) | 4.2388658637239774e-07 |
| U · Depth PC1 | 2 | 1.426636586643326e-14 (130) | 1.740274591099933e-14 (90) | 1.9925033845069606e-14 (40) | 8.911968385483249e-14 (190) | 1.0762522600557545e-14 |
| U · Core PC1 | 3 | 2.8310687127941492e-14 (140) | 9.56367146934256e-14 (270) | 6.913182663761927e-14 (40) | 5.638859620546704e-08 (2000) | 2.847377525818165e-12 |
| U · Core PC1 | 2 | 4.907185768843192e-14 (120) | 6.571826416390536e-14 (90) | 9.835882108788496e-16 (40) | 3.7248416157042996e-14 (60) | 1.4260595877996565e-15 |

**Qwen2.5-0.5B**

| Probe | $K$ | $e_2$ | $e_3$ | $e_4$ | PT maximum | $e_\Omega$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| P · Depth PC1 | 3 | 5.9396931817445875e-15 (40) | 1.1102230246251565e-15 (50) | 4.145989107584569e-16 (40) | 9.834540281444815e-08 (2000) | 3.739196452468008e-15 |
| P · Depth PC1 | 2 | 5.723199691942682e-14 (30) | 6.61415366920437e-14 (30) | 2.7755575615628914e-17 (30) | 8.719502015824008e-08 (2000) | 7.9091870856459745e-16 |
| P · Core PC1 | 3 | 2.708944180085382e-14 (40) | 3.934005898820203e-14 (30) | 1.9942381079829374e-14 (20) | 8.109577998775645e-08 (2000) | 9.341485918135106e-16 |
| P · Core PC1 | 2 | 1.3877787807814457e-16 (40) | 6.661338147750939e-16 (30) | 5.551115123125783e-17 (20) | 5.952018899621492e-08 (2000) | 2.2804490162008605e-15 |
| P · Mid norms | 3 | 1.7208456881689926e-15 (30) | 4.0994985184283905e-14 (30) | 1.27675647831893e-15 (30) | 3.7902512292720076e-14 (40) | 5.655198531684391e-16 |
| P · Mid top five | 3 | 4.163336342344337e-17 (30) | 1.2923689896027213e-14 (100) | 4.799936489940926e-14 (110) | 2.3037127760972e-15 (10) | 2.418724942554462e-14 |
| S · Depth PC1 | 3 | 3.2307490016592055e-14 (30) | 3.7470027081099033e-16 (40) | 2.5517782331618832e-15 (40) | 7.413712799914096e-08 (2000) | 6.107093997176349e-15 |
| S · Depth PC1 | 2 | 5.551115123125783e-17 (30) | 1.27675647831893e-15 (30) | 2.7755575615628914e-17 (30) | 7.643254038093073e-08 (2000) | 1.7588469743146096e-16 |
| S · Core PC1 | 3 | 2.220446049250313e-16 (50) | 9.748452045599265e-14 (40) | 1.9116652705264414e-15 (40) | 4.4323097932213095e-08 (2000) | 3.892719480091955e-15 |
| S · Core PC1 | 2 | 1.1102230246251565e-16 (40) | 2.310651670001107e-15 (30) | 2.3592239273284576e-16 (20) | 6.901354639548001e-08 (2000) | 1.002372013517161e-15 |
| S · Mid norms | 3 | 5.551115123125783e-17 (40) | 8.134812268245639e-14 (30) | 2.7755575615628914e-17 (30) | 1.2920678358950545e-14 (30) | 6.934557095217286e-16 |
| S · Mid top five | 3 | 4.565792188770956e-15 (30) | 5.022371407648052e-14 (130) | 4.4722905934158064e-14 (180) | 2.2620794126737565e-15 (10) | 6.155319309808505e-14 |
| U · Depth PC1 | 3 | 2.711719737646945e-14 (150) | 8.93628404640464e-08 (2000) | 1.781972420646788e-07 (2000) | 3.4053338907893103e-07 (2000) | 6.308598864085066e-06 |
| U · Depth PC1 | 2 | 3.941291737419306e-14 (100) | 1.0602629885170245e-14 (100) | 7.86627707416443e-14 (90) | 8.897570180632641e-14 (470) | 1.2202492163417011e-13 |
| U · Core PC1 | 3 | 2.270406085358445e-14 (170) | 7.658235686558825e-08 (2000) | 4.472245674750778e-14 (90) | 2.5674223084071884e-07 (2000) | 1.2584042965654851e-12 |
| U · Core PC1 | 2 | 4.8405723873656825e-14 (250) | 5.755118603900655e-14 (230) | 6.91183221768199e-14 (100) | 1.8090856865945072e-07 (2000) | 1.795623654106404e-13 |
| U · Mid norms | 3 | 5.551115123125783e-17 (30) | 1.457167719820518e-15 (20) | 2.0816681711721685e-17 (20) | 5.1616697027689895e-15 (20) | 3.582203977892107e-15 |
| U · Mid top five | 3 | 7.216449660063518e-16 (30) | 2.110117636178188e-14 (100) | 9.357792318809288e-14 (1630) | 9.600480133098444e-14 (110) | 1.0000333894311098e-13 |

All 28 $Q_2$ fits reach the stated tolerance. Two $Q_3$ and two $Q_4$ observed fits miss it. The latter are untrained ternary depth PC1 for both models. In 17 rows the maximum PT discrepancy exceeds tolerance, with 2,000 sweeps recorded. The [summary replay](receipts/astra64_reports.stdout) flags 8 of 12 rows with $p_K\le0.05$, including 6 of 9 at $p_K=0.002$. A batch maximum alone cannot establish a change in rank. Thus the difficult PC1 fits extend from order $10^{-8}$ into $10^{-7}$, with a maximum PT discrepancy of 3.4053338907893103e-07. The pretrained ordered Qwen norm probe has observed $e_4=1.27675647831893\times10^{-15}$ and $e_\Omega=5.655198531684391\times10^{-16}$. The study design associates difficult fits with nearly diagonal tables at $r>0.98$ and smoothing $\epsilon=10^{-12}$. The 499-surrogate summaries lack per-probe correlations and smoothing parameters. The separate 199-surrogate run documents both and shows substantial variation by probe. Smoothing and stopping tolerance have different meanings.

For both statistics $X$ in all 28 rows, the stored standardized score is reproduced by $(X-\mu_{\rm PT})/(\sigma_{\rm PT}+10^{-15})$. The initial screen uses $\sigma_{\rm PT}$ without that adjustment. The first GPT-2 control file lacks the standard deviations needed for this check.

**Sensitivity of the conclusions.** Excluding capped fits and earlier fixed-step EEG results leaves the population proofs, the binary bridge, the bounded Chennu decision, the two pooled fMRI non-detections and the Qwen norm contrast intact. Those observations suffice to distinguish non-identification from a measurable departure under some probes. The full across-architecture PC1 pattern uses capped surrogate fits. Its numerical invariance, and that of every fixed-step EEG probability, cannot be certified without refitting the affected tables and recomputing the ranks. The displayed probabilities describe the saved runs.

### C.4 Rank and position controls

The 199-surrogate analysis adds $10^{-12}$ to each probability cell before normalization, checks every 20 sweeps and uses observed tolerance $10^{-12}$ with limit 1,000 and surrogate tolerance $10^{-11}$ with limit 500. The table gives all reported four-site marginal discrepancies and, for surrogates, sweep counts in parentheses. Five observed fits, 13 raw PT batches and ten copula PT batches missed their respective targets. No identity discrepancy was stored for this run.

| Condition and probe | Observed $e_4$ | Raw PT | Copula PT |
| --- | ---: | ---: | ---: |
| Qwen P · Depth PC1 | 4.163336342344337e-16 | 3.1445298193794047e-07 (500) | 2.2774837571404305e-13 (20) |
| Qwen P · Core PC1 | 1.4377388168895777e-14 | 2.2267231537169505e-07 (500) | 5.551115123125783e-17 (40) |
| Qwen P · Mid norms | 2.7755575615628914e-17 | 9.492406860545088e-15 (40) | 3.159798811491754e-15 (20) |
| Qwen P · Mid top five | 3.736334158732646e-13 | 1.0408340855860843e-17 (20) | 1.734723475976807e-17 (20) |
| Qwen P− · Depth PC1 | 6.552174167812064e-13 | 4.566555562579566e-07 (500) | 6.898098847219012e-07 (500) |
| Qwen P− · Core PC1 | 2.371453727834094e-13 | 5.054737878262827e-12 (160) | 5.277419126703542e-13 (60) |
| Qwen P− · Mid norms | 1.0777490011548707e-13 | 3.502536802257872e-14 (20) | 2.757342965065135e-15 (20) |
| Qwen P− · Mid top five | 4.1464661565404626e-14 | 1.0408340855860843e-17 (20) | 1.3877787807814457e-17 (20) |
| Qwen U · Depth PC1 | 3.570650124601338e-07 | 1.3804135380159413e-06 (500) | 7.204540841618257e-07 (500) |
| Qwen U · Core PC1 | 1.4121126143407103e-13 | 8.740757971889383e-07 (500) | 4.923868747334968e-08 (500) |
| Qwen U · Mid norms | 1.214306433183765e-17 | 1.919471526168337e-15 (20) | 2.053045233818551e-15 (20) |
| Qwen U · Mid top five | 6.627977854056777e-11 | 4.919536999992147e-13 (100) | 7.12277459236077e-13 (80) |
| GPT-2 P · Depth PC1 | 2.0816681711721685e-17 | 6.077675618124112e-07 (500) | 2.7755575615628914e-17 (40) |
| GPT-2 P · Core PC1 | 5.927197751706692e-13 | 3.066567828276072e-07 (500) | 4.5505569891998547e-07 (500) |
| GPT-2 P · Mid norms | 5.28842377875427e-14 | 5.549357830977181e-06 (500) | 9.778193788649299e-08 (500) |
| GPT-2 P · Mid top five | 6.409924674377621e-13 | 2.212074273755249e-12 (40) | 1.3877787807814457e-16 (40) |
| GPT-2 P− · Depth PC1 | 6.357752865837618e-13 | 7.1643321889912e-07 (500) | 4.661223309936069e-07 (500) |
| GPT-2 P− · Core PC1 | 1.0104864059867422e-07 | 7.647193834562282e-07 (500) | 2.997004861945941e-07 (500) |
| GPT-2 P− · Mid norms | 2.98282920945897e-08 | 1.4605037897493954e-07 (500) | 2.1619299364990978e-07 (500) |
| GPT-2 P− · Mid top five | 5.484050713544519e-13 | 4.923318697169776e-13 (40) | 1.3877787807814457e-17 (40) |
| GPT-2 U · Depth PC1 | 3.5490419546995236e-08 | 1.1186196423470206e-07 (500) | 3.500692872366283e-07 (500) |
| GPT-2 U · Core PC1 | 6.924778652277806e-14 | 2.0912259332772588e-07 (500) | 2.6144989636239574e-07 (500) |
| GPT-2 U · Mid norms | 2.7755575615628914e-17 | 4.163336342344337e-17 (20) | 4.163336342344337e-17 (20) |
| GPT-2 U · Mid top five | 7.008109370598703e-14 | 1.0408340855860843e-17 (20) | 1.0408340855860843e-17 (20) |

The well-converged within-layer Qwen comparisons provide the clearest evidence of persistence under these controls. A comparison involving a capped fit remains descriptive. In the following tables $z$ uses the sample surrogate standard deviation plus $10^{-15}$. The divergence and order tests use the upper tail. The signed test uses absolute deviations from the surrogate mean. Each probability counts the observed assignment once. The additional increments are the nonnegative parts of consecutive differences of the fitted divergences to $Q_2,Q_3,Q_4$. Lower-order excess occurs in several untrained probes as well.

<details>
<summary>Full standardized comparisons and nominal probabilities for the 199-surrogate runs</summary>

The peak absolute $z$ below is the largest absolute centered input divided by its channel standard deviation plus $10^{-12}$. It diagnoses spikes in the original series. The correlations are mean absolute off-diagonal entries before and after the rank transform. All other $z$ columns compare fitted statistics to surrogate ensembles.

| Condition and probe | Peak absolute $z$ | Raw correlation | Copula correlation | $K_5$ | $\Gamma$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Qwen P · Depth PC1 | 17.35038333854513 | 0.3842335736629032 | 0.2095338581916078 | 0.0012941833239815703 | 0.0008069545007059599 |
| Qwen P · Core PC1 | 17.350067585423538 | 0.9999903118293293 | 0.5637540123554554 | 0.0007028955484589979 | 0.0008542145512036633 |
| Qwen P · Mid norms | 17.51723347841499 | 0.9894490165805259 | 0.33929922916345606 | 0.003050927048503274 | 0.011624983031048607 |
| Qwen P · Mid top five | 17.346174663878635 | 3.026970058558518e-14 | 0.07995679658282864 | 0.0033170527816038737 | 0.0003794750183156335 |
| Qwen P− · Depth PC1 | 4.5382796166852755 | 0.6081663254291405 | 0.60718271323462 | 0.0004720261883426796 | 0.00018280652822104144 |
| Qwen P− · Core PC1 | 2.8681337230041377 | 0.9630327282659141 | 0.9607746062050209 | 0.0001836848820275237 | -5.988747030628573e-05 |
| Qwen P− · Mid norms | 4.78013572262196 | 0.3730935099803704 | 0.37509744709166065 | 0.0027994740589506926 | 0.009835629314186653 |
| Qwen P− · Mid top five | 3.7748546362728828 | 4.902449704386231e-16 | 0.03158305592697556 | 0.0022482886933515274 | -0.0015631655867046658 |
| Qwen U · Depth PC1 | 3.9961427666613956 | 0.8413191994922935 | 0.8394406131195916 | 0.0005161714323427044 | -0.00024049849785130948 |
| Qwen U · Core PC1 | 3.764680928009173 | 0.949557701364238 | 0.9473067010025291 | 0.0002993830199566189 | -0.00010820455851728034 |
| Qwen U · Mid norms | 7.228062909920621 | 0.3483310863302319 | 0.3138831173702147 | 0.0010614216733051878 | -0.000991210778341873 |
| Qwen U · Mid top five | 3.218793119324458 | 8.015585857376818e-16 | 0.01798389391258224 | 0.012686859068954398 | -0.00112490387313792 |
| GPT-2 P · Depth PC1 | 16.197571990788123 | 0.36235689339861765 | 0.2273770110794358 | 0.0014229469693213838 | -0.00212303207894811 |
| GPT-2 P · Core PC1 | 16.198850228254393 | 0.9996343365015372 | 0.7956220839030562 | 0.0005952221929871539 | 5.0185056399349554e-05 |
| GPT-2 P · Mid norms | 16.323361078343943 | 0.38523787071425186 | 0.7134985228400547 | 0.0006205434446940703 | 0.0005318524888534763 |
| GPT-2 P · Mid top five | 16.193827360321638 | 6.658209778369803e-16 | 0.04815782074774116 | 0.0013624930065584656 | -0.001456996147492261 |
| GPT-2 P− · Depth PC1 | 8.683391336006455 | 0.47128961386746954 | 0.4604734397307949 | 0.00040361424074811497 | -2.8206745950053084e-05 |
| GPT-2 P− · Core PC1 | 4.304986274588653 | 0.8394991320031246 | 0.8241812042294967 | 8.333249445655175e-05 | 3.166750599318407e-05 |
| GPT-2 P− · Mid norms | 6.336427317875826 | 0.7868378551787113 | 0.7796367397273395 | 0.000460869572822683 | -0.00033579633628972574 |
| GPT-2 P− · Mid top five | 4.322862783235768 | 2.387850489837344e-16 | 0.013035387413356764 | 0.0020209768931661676 | -0.0009223655892485042 |
| GPT-2 U · Depth PC1 | 4.754734773307098 | 0.5869381630479985 | 0.6468210654537068 | 0.00010829628460680917 | -2.2700158209838293e-05 |
| GPT-2 U · Core PC1 | 4.56222756510148 | 0.9087824436073895 | 0.9088782846074308 | 5.530350727601906e-05 | -4.516747846629326e-05 |
| GPT-2 U · Mid norms | 8.46966592921186 | 0.46703402680738737 | 0.34004288591821114 | 0.0008668820074315743 | 0.003976694846632419 |
| GPT-2 U · Mid top five | 4.840805703864395 | 5.161074543972948e-16 | 0.035257253735901946 | 0.001365458046185057 | 0.00023081734559423392 |

| Condition and probe | Null | $z_K$ | $p_K$ | $z_\Gamma$ | $p_\Gamma$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Qwen P · Depth PC1 | RawPT | 66.22350753260132 | 0.005 | 170.8161634481771 | 0.005 |
| Qwen P · Depth PC1 | CopulaPT | 0.9293640172017942 | 0.18 | 0.47722848042683313 | 0.605 |
| Qwen P · Core PC1 | RawPT | 24.236922713916385 | 0.005 | 231.9728867390718 | 0.005 |
| Qwen P · Core PC1 | CopulaPT | -1.4429399562767442 | 0.94 | 0.9677585530420091 | 0.32 |
| Qwen P · Mid norms | RawPT | 37.07007768866421 | 0.005 | 135.25422592006902 | 0.005 |
| Qwen P · Mid norms | CopulaPT | 7.179541975745149 | 0.005 | 6.64430666583329 | 0.005 |
| Qwen P · Mid top five | RawPT | 10.192807369295235 | 0.005 | 0.14146181853123463 | 0.89 |
| Qwen P · Mid top five | CopulaPT | 9.47024723737077 | 0.005 | 0.2931233706494343 | 0.76 |
| Qwen P− · Depth PC1 | RawPT | 1.0082822678578738 | 0.145 | 0.7268478188100456 | 0.45 |
| Qwen P− · Depth PC1 | CopulaPT | 0.2825432162325288 | 0.345 | 0.679716864185162 | 0.495 |
| Qwen P− · Core PC1 | RawPT | 1.306194444595016 | 0.11 | -1.0070643489221003 | 0.33 |
| Qwen P− · Core PC1 | CopulaPT | 1.4995180332841291 | 0.085 | -0.7992142124034882 | 0.465 |
| Qwen P− · Mid norms | RawPT | 6.4536120525464415 | 0.005 | 6.4590924649858 | 0.005 |
| Qwen P− · Mid norms | CopulaPT | 7.114828484228444 | 0.005 | 6.023245122747871 | 0.005 |
| Qwen P− · Mid top five | RawPT | 5.42330528402236 | 0.005 | -0.5544986320961603 | 0.61 |
| Qwen P− · Mid top five | CopulaPT | 4.250620681332826 | 0.005 | -0.529303171977236 | 0.64 |
| Qwen U · Depth PC1 | RawPT | 1.365574328472844 | 0.1 | -1.4135308583446786 | 0.14 |
| Qwen U · Depth PC1 | CopulaPT | 1.1189529350743657 | 0.16 | -1.2364097253748592 | 0.205 |
| Qwen U · Core PC1 | RawPT | 1.0138171292800147 | 0.14 | -0.9363800702881574 | 0.355 |
| Qwen U · Core PC1 | CopulaPT | 1.2846967797787094 | 0.135 | -0.8952254926988213 | 0.37 |
| Qwen U · Mid norms | RawPT | -0.10049193994679861 | 0.49 | -0.33323281050323567 | 0.755 |
| Qwen U · Mid norms | CopulaPT | -0.12787449365914327 | 0.505 | -0.2066841168440275 | 0.865 |
| Qwen U · Mid top five | RawPT | 0.25426285053182907 | 0.36 | -0.04668867102335228 | 0.955 |
| Qwen U · Mid top five | CopulaPT | 0.6945267461228556 | 0.25 | -0.053840427055572744 | 0.945 |
| GPT-2 P · Depth PC1 | RawPT | 6.626293682688641 | 0.005 | -15.529464047290107 | 0.005 |
| GPT-2 P · Depth PC1 | CopulaPT | 1.4709730970194377 | 0.085 | -1.346809386796324 | 0.155 |
| GPT-2 P · Core PC1 | RawPT | 6.18869114114664 | 0.005 | 1.6741648589439124 | 0.1 |
| GPT-2 P · Core PC1 | CopulaPT | 0.5637614649646561 | 0.265 | 0.226965536072385 | 0.875 |
| GPT-2 P · Mid norms | RawPT | 3.5081539498689787 | 0.01 | 8.90423295046164 | 0.005 |
| GPT-2 P · Mid norms | CopulaPT | -1.7415364069813932 | 0.98 | 1.157344276270749 | 0.23 |
| GPT-2 P · Mid top five | RawPT | -0.10553325480854332 | 0.52 | -0.38490033914490984 | 0.705 |
| GPT-2 P · Mid top five | CopulaPT | 1.1380963349878452 | 0.13 | -0.523515710505087 | 0.67 |
| GPT-2 P− · Depth PC1 | RawPT | 0.7773958202535933 | 0.195 | -0.348101557759246 | 0.72 |
| GPT-2 P− · Depth PC1 | CopulaPT | 0.9400670611230929 | 0.16 | 0.039742326547415906 | 0.965 |
| GPT-2 P− · Core PC1 | RawPT | 0.21228073038540082 | 0.295 | 1.1586422655783437 | 0.26 |
| GPT-2 P− · Core PC1 | CopulaPT | -0.45991698954784455 | 0.61 | 0.27036698455771035 | 0.78 |
| GPT-2 P− · Mid norms | RawPT | -2.0924724681012887 | 1.0 | -0.8641723599312594 | 0.4 |
| GPT-2 P− · Mid norms | CopulaPT | -2.286071948981534 | 0.995 | -0.8399721093193832 | 0.43 |
| GPT-2 P− · Mid top five | RawPT | 1.5560560468935298 | 0.07 | -0.37116158728891574 | 0.79 |
| GPT-2 P− · Mid top five | CopulaPT | 1.223355540036518 | 0.1 | -0.3173199756059229 | 0.765 |
| GPT-2 U · Depth PC1 | RawPT | -0.26910969199699475 | 0.55 | -0.18409031906066936 | 0.82 |
| GPT-2 U · Depth PC1 | CopulaPT | -1.1200821104454635 | 0.895 | -0.06658744251431305 | 0.94 |
| GPT-2 U · Core PC1 | RawPT | -0.3339354850487502 | 0.51 | -0.619802404525453 | 0.525 |
| GPT-2 U · Core PC1 | CopulaPT | -0.6649850394577029 | 0.69 | -0.44707637402356276 | 0.65 |
| GPT-2 U · Mid norms | RawPT | -0.6815798186400623 | 0.755 | 2.257775554761334 | 0.03 |
| GPT-2 U · Mid norms | CopulaPT | -0.6179305559539131 | 0.715 | 1.732652543349258 | 0.08 |
| GPT-2 U · Mid top five | RawPT | 1.3521442472047143 | 0.09 | 0.0779702138904082 | 0.96 |
| GPT-2 U · Mid top five | CopulaPT | 1.156272542799065 | 0.155 | 0.017205689305650147 | 0.98 |

| Condition and probe | Null | $z_3$ | $p_3$ | $z_4$ | $p_4$ |
| --- | --- | ---: | ---: | ---: | ---: |
| Qwen P · Depth PC1 | RawPT | 51.78914193976448 | 0.005 | 10.959201018488042 | 0.005 |
| Qwen P · Depth PC1 | CopulaPT | 43.59894580494289 | 0.005 | 5.910873513385599 | 0.005 |
| Qwen P · Core PC1 | RawPT | 10.445153593922504 | 0.005 | 2.5780389433649504 | 0.015 |
| Qwen P · Core PC1 | CopulaPT | 2.6390915762160585 | 0.025 | -0.8322452317066779 | 0.795 |
| Qwen P · Mid norms | RawPT | 71.25331456813952 | 0.005 | 0.9921114533900952 | 0.165 |
| Qwen P · Mid norms | CopulaPT | 84.65491299558033 | 0.005 | 26.811420952514354 | 0.005 |
| Qwen P · Mid top five | RawPT | 513.8092078868315 | 0.005 | 30.58031826268939 | 0.005 |
| Qwen P · Mid top five | CopulaPT | 545.5473309813391 | 0.005 | 32.272340857383185 | 0.005 |
| Qwen P− · Depth PC1 | RawPT | 16.110131074255655 | 0.005 | 2.237205200624634 | 0.02 |
| Qwen P− · Depth PC1 | CopulaPT | 17.074629321596934 | 0.005 | 1.2737373827720104 | 0.105 |
| Qwen P− · Core PC1 | RawPT | 6.2156136406995115 | 0.005 | 0.48334254010541966 | 0.305 |
| Qwen P− · Core PC1 | CopulaPT | 4.45217129858109 | 0.005 | -0.45497384984808975 | 0.675 |
| Qwen P− · Mid norms | RawPT | 72.3484763520395 | 0.005 | 29.476824737795663 | 0.005 |
| Qwen P− · Mid norms | CopulaPT | 74.69952897315052 | 0.005 | 30.20672675115404 | 0.005 |
| Qwen P− · Mid top five | RawPT | 753.5931699182407 | 0.005 | 39.157563752020685 | 0.005 |
| Qwen P− · Mid top five | CopulaPT | 752.8233036170989 | 0.005 | 37.36484500245107 | 0.005 |
| Qwen U · Depth PC1 | RawPT | 0.5666799658089998 | 0.275 | 3.1565774217807534 | 0.01 |
| Qwen U · Depth PC1 | CopulaPT | 0.5675705757189241 | 0.27 | 2.899159269685025 | 0.02 |
| Qwen U · Core PC1 | RawPT | 5.8951488753013175 | 0.005 | -0.3825752473068744 | 0.61 |
| Qwen U · Core PC1 | CopulaPT | 5.2652926803536895 | 0.005 | -0.689906094731551 | 0.745 |
| Qwen U · Mid norms | RawPT | 9.755966206178234 | 0.005 | 7.1457339807466695 | 0.005 |
| Qwen U · Mid norms | CopulaPT | 9.659378686998275 | 0.005 | 6.579524310516298 | 0.005 |
| Qwen U · Mid top five | RawPT | 10.505543282030677 | 0.005 | 11.087529947763368 | 0.005 |
| Qwen U · Mid top five | CopulaPT | 11.398414148238587 | 0.005 | 13.187772007824558 | 0.005 |
| GPT-2 P · Depth PC1 | RawPT | 2.6833703844030516 | 0.025 | 3.394532235246414 | 0.005 |
| GPT-2 P · Depth PC1 | CopulaPT | 9.453299402006314 | 0.005 | -0.2789112023733882 | 0.61 |
| GPT-2 P · Core PC1 | RawPT | 17.120410513159108 | 0.005 | -0.2958571508609201 | 0.6 |
| GPT-2 P · Core PC1 | CopulaPT | 1.69404508829699 | 0.06 | 1.6544441449365652 | 0.065 |
| GPT-2 P · Mid norms | RawPT | 13.292208044346804 | 0.005 | 8.4965976796109 | 0.005 |
| GPT-2 P · Mid norms | CopulaPT | 5.125959648355941 | 0.005 | 2.2475592740162376 | 0.015 |
| GPT-2 P · Mid top five | RawPT | 10.01045792204797 | 0.005 | 0.6242737654721203 | 0.255 |
| GPT-2 P · Mid top five | CopulaPT | 13.282049632278769 | 0.005 | 2.8546446290462724 | 0.015 |
| GPT-2 P− · Depth PC1 | RawPT | 11.52306077323941 | 0.005 | 0.9280895638896015 | 0.185 |
| GPT-2 P− · Depth PC1 | CopulaPT | 7.211234764296985 | 0.005 | 1.2111299650254752 | 0.115 |
| GPT-2 P− · Core PC1 | RawPT | 4.16138183971301 | 0.005 | 0.18431936819825792 | 0.435 |
| GPT-2 P− · Core PC1 | CopulaPT | 3.403487670790733 | 0.005 | -0.988079177606868 | 0.835 |
| GPT-2 P− · Mid norms | RawPT | -1.912041057840649 | 0.975 | -0.2015095356759751 | 0.56 |
| GPT-2 P− · Mid norms | CopulaPT | -1.7538829423179625 | 0.965 | -0.084876753058612 | 0.535 |
| GPT-2 P− · Mid top five | RawPT | 16.276486345232076 | 0.005 | 7.554861051241374 | 0.005 |
| GPT-2 P− · Mid top five | CopulaPT | 18.6887273626468 | 0.005 | 8.53584012307051 | 0.005 |
| GPT-2 U · Depth PC1 | RawPT | 10.618124151529116 | 0.005 | 2.9308612602536077 | 0.015 |
| GPT-2 U · Depth PC1 | CopulaPT | 7.6846405274124745 | 0.005 | -0.4980234515720293 | 0.725 |
| GPT-2 U · Core PC1 | RawPT | 5.140413219500875 | 0.005 | 1.5067624378858684 | 0.07 |
| GPT-2 U · Core PC1 | CopulaPT | 4.228097644163126 | 0.005 | 1.370736029009948 | 0.085 |
| GPT-2 U · Mid norms | RawPT | 7.141642762050713 | 0.005 | 5.634525331888802 | 0.005 |
| GPT-2 U · Mid norms | CopulaPT | 12.717789556583025 | 0.005 | 6.538285331302074 | 0.005 |
| GPT-2 U · Mid top five | RawPT | 33.32322918564816 | 0.005 | 23.23422441061896 | 0.005 |
| GPT-2 U · Mid top five | CopulaPT | 29.587857479472447 | 0.005 | 20.336541401782085 | 0.005 |

</details>


### C.5 Exploratory binary and third-model controls

The [additional experiment](results/llm_3rd_arch_smollm2_copula_pt.json) repeats the layer-12 Qwen comparison with two symbols and examines layer 16 of SmolLM2-360M with both codings. It uses the same text selection, 62 blocks, 15,810 retained positions and 199 copula PT draws as the position control in §8.3. P− and U− both omit the first position of each block, with pretrained and random weights respectively. The signed score uses $a=(-1,1)$ for binary coding. The solver settings and probability conventions are those of Appendix C.4. No identity discrepancy was recorded.

The binary Qwen norms give $p_K=0.005$ with pretrained weights and 0.625 with random weights. Its pretrained binary top-five probe gives 0.31. For SmolLM2 the pretrained binary norms also give 0.005, while the pretrained ternary norms give 0.05 and the untrained ternary norms give 0.02. Both ternary SmolLM2 top-five observed fits miss tolerance. The large raw input peaks in SmolLM2 remain after first-position removal. These results reinforce the dependence on probe, coding and model. They do not establish training as a necessary condition.

| Condition and probe | $K$ | $K_5$ | $z_K$ | $p_K$ | $\Gamma$ | $z_\Gamma$ | $p_\Gamma$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Qwen P− · norms | 2 | 0.0022470581849685905 | 56.35449731262708 | 0.005 | 0.05456973407838874 | 8.465164089115929 | 0.005 |
| Qwen P− · top five | 2 | 3.21859727229749e-05 | -0.029270834648648963 | 0.31 | 0.005951248928689578 | 0.6165683219549344 | 0.52 |
| Qwen U− · norms | 2 | 1.1184275726540795e-05 | -0.5188498135244902 | 0.625 | -0.00430997343001507 | -0.39018489018824887 | 0.665 |
| SmolLM2 P− · norms | 3 | 0.0014859000173963973 | 1.863432082524188 | 0.05 | 0.0027830199134907373 | 1.9356183002386809 | 0.055 |
| SmolLM2 P− · top five | 3 | 0.003388755907150728 | 9.420659952834951 | 0.005 | -0.0012581406935301934 | -0.7575775633548085 | 0.505 |
| SmolLM2 U− · norms | 3 | 0.004013625881102092 | 2.717472668063857 | 0.02 | 0.003423812278104322 | 0.668888761957318 | 0.465 |
| SmolLM2 U− · top five | 3 | 0.010772834357863161 | -0.8610679338303199 | 0.785 | 0.003027731507102853 | 0.18232323369401374 | 0.835 |
| SmolLM2 P− · norms | 2 | 0.0007390043537394074 | 15.57668865614196 | 0.005 | 0.029915156984275076 | 4.871935451093179 | 0.005 |
| SmolLM2 P− · top five | 2 | 6.751485791705195e-05 | 0.5825111038528533 | 0.195 | -0.007331098382617617 | -0.98489424124203 | 0.34 |
| SmolLM2 U− · norms | 2 | 1.7865619717628254e-05 | -0.5902631281123514 | 0.755 | 0.005274249929273438 | 0.40801242991733594 | 0.695 |
| SmolLM2 U− · top five | 2 | 0.0008343372970358863 | -0.05133273158234388 | 0.34 | -0.033906021775408385 | -0.9245010349935867 | 0.34 |

| Condition and probe | $K$ | Peak absolute $z$ | Observed $e_4$ | PT maximum $e_4$ |
| --- | ---: | ---: | ---: | ---: |
| Qwen P− · norms | 2 | 4.78013572262196 | 5.551115123125783e-17 | 1.1102230246251565e-16 |
| Qwen P− · top five | 2 | 3.7748546362728828 | 3.5041414214731503e-15 | 4.163336342344337e-17 |
| Qwen U− · norms | 2 | 6.997266098541891 | 1.3877787807814457e-17 | 8.326672684688674e-17 |
| SmolLM2 P− · norms | 3 | 123.61835189310833 | 2.0816681711721685e-17 | 2.1866189414687653e-14 |
| SmolLM2 P− · top five | 3 | 122.45941921373162 | 1.9574354760795894e-07 | 1.734723475976807e-17 |
| SmolLM2 U− · norms | 3 | 6.000729733479322 | 7.28583859910259e-17 | 3.0184188481996443e-16 |
| SmolLM2 U− · top five | 3 | 3.1926902466182927 | 2.6441274570635637e-06 | 3.7338257485863835e-12 |
| SmolLM2 P− · norms | 2 | 123.61835189310833 | 5.551115123125783e-17 | 1.3877787807814457e-16 |
| SmolLM2 P− · top five | 2 | 122.45941921373162 | 5.753661436180835e-13 | 6.786238238021269e-15 |
| SmolLM2 U− · norms | 2 | 6.000729733479322 | 1.3877787807814457e-17 | 8.326672684688674e-17 |
| SmolLM2 U− · top five | 2 | 3.1926902466182927 | 1.6653345369377348e-16 | 3.083505673018294e-13 |

| Condition and probe | $K$ | $z_3$ | $p_3$ | $z_4$ | $p_4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Qwen P− · norms | 2 | 109.27430049269104 | 0.005 | 21.557035322851547 | 0.005 |
| Qwen P− · top five | 2 | 778.9639886048789 | 0.005 | 11.124029928393899 | 0.005 |
| Qwen U− · norms | 2 | 5.738511251264251 | 0.005 | 5.5492633907438895 | 0.005 |
| SmolLM2 P− · norms | 3 | 69.992396585202 | 0.005 | 16.880053707104963 | 0.005 |
| SmolLM2 P− · top five | 3 | 534.6153590209759 | 0.005 | 49.31134252926649 | 0.005 |
| SmolLM2 U− · norms | 3 | 5.693094016296993 | 0.005 | 8.98194163294354 | 0.005 |
| SmolLM2 U− · top five | 3 | 16.167598205372666 | 0.005 | 16.299211698650694 | 0.005 |
| SmolLM2 P− · norms | 2 | 121.08918098592792 | 0.005 | 2.9990802662671943 | 0.005 |
| SmolLM2 P− · top five | 2 | 624.2676381889719 | 0.005 | 78.2729569343868 | 0.005 |
| SmolLM2 U− · norms | 2 | 2.671581360879342 | 0.015 | 3.7257363458279373 | 0.01 |
| SmolLM2 U− · top five | 2 | -0.7149184509317237 | 0.74 | 14.23665524799814 | 0.005 |

## Data, software and attribution

This study reuses existing data and model outputs. The Cambridge transformations comprise rereferencing, spectral selection, within-epoch ranking, soft encoding, projection and phase randomization. Credit for the source recordings belongs to Chennu, O'Connor, Adapa, Menon and Bekinschtein [11]. Data sources for the other analyses are listed in [19–24]. No participant-level signals, model weights or raw activations are distributed here. The [verification guide](README.md) distinguishes replayable computations from checks of summary records.

The published companion series includes Paper 1 [28], Paper 2 [25], Paper 3 [26] and Paper 4 [29]. Paper 4 supplies the five-party spectral results used in §2 and Appendix A.

The software is available under MIT and the paper under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE) and [AUTHORS.md](AUTHORS.md).


## References

1. Rosas FE et al. (2019). [Quantifying high-order interdependencies via multivariate extensions of the mutual information](https://doi.org/10.1103/PhysRevE.100.032305). *Physical Review E*.
2. Schneidman E et al. (2003). [Network Information and Connected Correlations](https://doi.org/10.1103/PhysRevLett.91.238701). *Physical Review Letters*.
3. Schneidman E et al. (2006). [Weak pairwise correlations imply strongly correlated network states in a neural population](https://doi.org/10.1038/nature04701). *Nature*.
4. Watanabe T et al. (2013). [A pairwise maximum entropy model accurately describes resting-state human brain networks](https://doi.org/10.1038/ncomms2388). *Nature Communications*.
5. Luppi AI et al. (2022). [A synergistic core for human brain evolution and cognition](https://doi.org/10.1038/s41593-022-01070-0). *Nature Neuroscience*.
6. Luppi AI et al. (2024). [A synergistic workspace for human consciousness revealed by Integrated Information Decomposition](https://doi.org/10.7554/elife.88173.4). *eLife*, version 4.
7. Luppi AI et al. (2024). [Information decomposition and the informational architecture of the brain](https://doi.org/10.1016/j.tics.2023.11.005). *Trends in Cognitive Sciences*.
8. Luppi AI et al. (2024). [Unravelling consciousness and brain function through the lens of time, space, and information](https://doi.org/10.1016/j.tins.2024.05.007). *Trends in Neurosciences*.
9. Varley TF et al. (2023). [Partial entropy decomposition reveals higher-order information structures in human brain activity](https://doi.org/10.1073/pnas.2300888120). *Proceedings of the National Academy of Sciences*.
10. Varley TF et al. (2023). [Multivariate information theory uncovers synergistic subsystems of the human cerebral cortex](https://doi.org/10.1038/s42003-023-04843-w). *Communications Biology*.
11. Chennu S et al. (2016). [Brain Connectivity Dissociates Responsiveness from Drug Exposure during Propofol-Induced Transitions of Consciousness](https://doi.org/10.1371/journal.pcbi.1004669). *PLOS Computational Biology*. Chennu S et al. (2015). [Research data supporting “Brain connectivity during propofol sedation”](https://doi.org/10.17863/cam.68959). Apollo, University of Cambridge.
12. Espinosa-Curilem C et al. (2026). [High-order brain interactions distinguish wakefulness, anaesthesia, and recovery induced by deep brain stimulation](https://doi.org/10.64898/2026.06.01.728390). bioRxiv preprint.
13. Urbina-Rodriguez P, Fountas Z, Rosas FE et al. (2026). [A Brain-like Synergistic Core in LLMs Drives Behaviour and Learning](https://arxiv.org/abs/2601.06851). arXiv:2601.06851.
14. Prichard D and Theiler J (1994). [Generating surrogate data for time series with several simultaneously measured variables](https://doi.org/10.1103/PhysRevLett.73.951). *Physical Review Letters*.
15. Schreiber T and Schmitz A (2000). [Surrogate time series](https://doi.org/10.1016/s0167-2789(00)00043-9). *Physica D*.
16. Buneman P (1971). [The Recovery of Trees from Measures of Dissimilarity](https://www.research.ed.ac.uk/en/publications/the-recovery-of-trees-from-measures-of-dissimilarity/). Edinburgh University Press, pp. 387–395.
17. Berg ID and Nikolaev IG (2008). [Quasilinearization and curvature of Aleksandrov spaces](https://experts.illinois.edu/en/publications/quasilinearization-and-curvature-of-aleksandrov-spaces/). *Geometriae Dedicata* 133, 195–218.
18. Toyoda T (2020). [An Intrinsic Characterization of Five Points in a CAT(0) Space](https://doi.org/10.1515/agms-2020-0111). *Analysis and Geometry in Metric Spaces*.
19. Schalk G et al. (2004). BCI2000, a general-purpose brain–computer interface system. *IEEE Transactions on Biomedical Engineering*. [EEG Motor Movement/Imagery Dataset](https://physionet.org/content/eegmmidb/1.0.0/), PhysioNet.
20. Miltiadous A et al. (2023). [EEG recordings from participants with Alzheimer's disease, frontotemporal dementia and healthy controls](https://openneuro.org/datasets/ds004504). OpenNeuro ds004504.
21. Richardson H, Lisandrelli G, Riobueno-Naylor A and Saxe R (2018). Development of the social brain from age three to twelve years. *Nature Communications*. [Nilearn development fMRI dataset](https://nilearn.github.io/stable/modules/description/development_fmri.html).
22. Bobyleva A et al. (2025). [Metric structural human connectomes: Localization and multifractality of eigenmodes](https://doi.org/10.1162/netn_a_00439). *Network Neuroscience*.
23. White JG et al. (1986). [The structure of the nervous system of the nematode Caenorhabditis elegans](https://openworm.org/ConnectomeToolbox/White_1986/). *Philosophical Transactions of the Royal Society B*.
24. Cook SJ et al. (2019). [Whole-animal connectomes of both Caenorhabditis elegans sexes](https://pubmed.ncbi.nlm.nih.gov/31270481/). *Nature*. Chemical adjacency matrix from the corrected July 2020 supplementary workbook.
25. Houlberg A, Ainders Math Lab (2026). [Approximation by sums across transversal cuts](https://doi.org/10.5281/zenodo.25212221). Zenodo.
26. Houlberg A, Ainders Math Lab (2026). [The Projective Geometry of Four-Party Wire Prices and Exact Tensor Restriction Rates](https://doi.org/10.5281/zenodo.25212492). Zenodo.
27. OpenAI. [openai/math, Lean sources at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
28. Houlberg A, Ainders Math Lab (2026). [Four-party tensors indistinguishable under every proper grouping have limiting asymptotic conversion rate 13/14](https://doi.org/10.5281/zenodo.25205987). Zenodo. [Updated release](https://zenodo.org/records/25212836).
29. Houlberg A, Ainders Math Lab (2026). [Five-Party Golden-Ratio Pentagram Law, Metric-Tree Blindness, and Free Semiring Generation in Tensor Restriction](https://doi.org/10.5281/zenodo.25213404). Zenodo.
30. Amari S, Nakahara H, Wu S and Sakai Y (2003). [Synchronous Firing and Higher-Order Interactions in Neuron Pool](https://doi.org/10.1162/089976603321043720). *Neural Computation* 15(1), 127–142. [PubMed](https://pubmed.ncbi.nlm.nih.gov/12590822/).
31. Macke JH, Opper M and Bethge M (2011). [Common Input Explains Higher-Order Correlations and Entropy in a Simple Model of Neural Population Activity](https://doi.org/10.1103/PhysRevLett.106.208102). *Physical Review Letters* 106, 208102.

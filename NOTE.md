# A Counterexample to Conjecture 1.12 of Frederickson and Yepremyan: The Punctured Binary $3$-Cube Is Not Sidorenko

**Author:** Linh V. H. Le  
**Date:** November 2026  
**MSC 2020:** 05D10, 11B30, 05B35, 05C65

> **Author & AI Disclosure:** The author is not a professional mathematician. Both the counterexample search and this exposition (`NOTE.md`) were developed using AI tools and mechanically verified unconditionally against the 51-line formal problem specification in Lean 4 (`FredericksonYepremyan/Statement.lean`).

---

## Abstract

Frederickson and Yepremyan (*Quart. J. Math.* **76**(1), 2025, 77–94, Conjecture 1.12; restated in `arXiv:2610.02177`, Section 1.2) conjectured that every affine configuration over $\mathbb{F}_2$ is Sidorenko. We disprove this conjecture using the $7$-point punctured $3$-cube $B_7 = \mathbb{F}_2^3 \setminus \{p^*\}$ ($\mathrm{rank}_{\mathrm{aff}}(B_7) = 4$, dual Fano matroid $F_7^*$). For any nondegenerate quadratic form $q$ on $\mathbb{F}_2^{2m}$ ($N = 4^m$) with character bias $e = \mathbb{E}_x[(-1)^{q(x)}] = \pm 2^{-m}$ and zero set $Q = \{q = 0\}$ of density $\alpha = (1 + e)/2$, degree-$2$ cube closure forces the $8$th vertex of any affine $3$-cube onto $Q$ whenever the other $7$ lie in $Q$, yielding the exact formula
$$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = N^4 \cdot 2^{-7}\bigl(1 + 8e + 35e^2 + 56e^3 + 28e^4\bigr).$$
When $q$ is elliptic ($e = -2^{-m}$) and $m \ge 4$, this satisfies $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) < \alpha^7 N^4$; at $2m = 8$, $|Q| = 120$ gives $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = 20{,}920{,}320 < 120^7 / 2^{24} = 21{,}357{,}421.875$. We further prove that every affine configuration $B \subseteq \mathbb{F}_2^m$ with $|B| \le 6$ is Sidorenko, so $|B_7| = 7$ is minimum possible, and that every punctured hypercube $\mathbb{F}_2^d \setminus \{0\}$ ($d \ge 3$) fails to be Sidorenko. Both the disproof of Conjecture 1.12 and the $|B| \le 6$ minimality theorem are formally verified in Lean 4.

---

## 1. Introduction and Main Results

Let $\mathbb{F}_2^n$ denote the $n$-dimensional vector space over the two-element field $\mathbb{F}_2$, and put $N := 2^n$. Following Frederickson and Yepremyan [FY25, Sections 1–2], an *affine configuration* is a finite subset $B \subseteq \mathbb{F}_2^m$. An *affine relation* on $B$ is a relation $\sum_{i=1}^k \lambda_i x_i = 0$ ($x_i \in B$, $\lambda_i \in \mathbb{F}_2$) with $\sum_{i=1}^k \lambda_i = 0$, i.e., an even-sized subset of $B$ summing to $0$. The *affine rank* $\mathrm{rank}_{\mathrm{aff}}(B)$ is the maximum size of a subset of $B$ with no nontrivial affine relation ($0$ if $B = \emptyset$, and $1 + \dim\mathrm{span}\{b - b' : b, b' \in B\}$ otherwise).

An *affine homomorphism* $\varphi : B \to A$ into $A \subseteq \mathbb{F}_2^n$ is a map preserving all affine relations on $B$—equivalently, the restriction to $B$ of an affine map $f : \mathbb{F}_2^m \to \mathbb{F}_2^n$ satisfying $f(B) \subseteq A$. Writing $\mathrm{hom}_{\mathrm{aff}}(B, A)$ for the number of affine homomorphisms $B \to A$, the configuration $B$ is called **$C$-weakly Sidorenko** if
$$\mathrm{hom}_{\mathrm{aff}}(B, A) \ge \alpha^C N^{\mathrm{rank}_{\mathrm{aff}}(B)}$$
for every $n \ge 0$ and every $A \subseteq \mathbb{F}_2^n$ of density $\alpha := |A|/N$, and **Sidorenko** when $C = |B|$. Over fields $\mathbb{F}_q$ with $q > 2$, even $\mathbb{F}_q^1$ fails to be Sidorenko, and several non-Sidorenko families are known [FPZ21, KLM22, Alt23]. Over $\mathbb{F}_2$, however, affinely independent sets, even circuits $C_{2k}$ [SW17, FPZ21], tree-like configurations [KLM22], Cartesian products such as $\mathbb{F}_2^t$ [FY25, Theorem 1.11], and reflections [FKLV25] are all Sidorenko, and standard local Fourier obstructions vanish identically in characteristic $2$. This led Frederickson and Yepremyan to pose the following vector-space analogue of Sidorenko's conjecture [FY25, Conjecture 1.12; restated in FY26, Section 1.2]:

> **Conjecture 1.1 ([FY25, Conjecture 1.12]).** *Every affine configuration over $\mathbb{F}_2$ is Sidorenko.*

Equivalently, in the language of simple translation-invariant linear systems over $\mathbb{F}_2$ [FY26, Section 1.2], Conjecture 1.1 asserts that for every simple system of $r$ independent linear equations in $k$ variables over $\mathbb{F}_2$ whose row sums vanish modulo $2$, every subset $A \subseteq \mathbb{F}_2^n$ of density $\alpha = |A|/N$ contains at least $\alpha^k N^{k-r}$ solutions.

Our main theorem disproves Conjecture 1.1 via the $7$-point punctured $3$-cube
$$B_7 := \mathbb{F}_2^3 \setminus \{p^*\} \qquad \bigl(|B_7| = 7,\; \mathrm{rank}_{\mathrm{aff}}(B_7) = 4\bigr),$$
corresponding to the dual Fano matroid $F_7^*$ (and in equation form to the $3$-equation system $x_1 + x_2 + x_3 + x_5 = x_1 + x_2 + x_4 + x_6 = x_1 + x_3 + x_4 + x_7 = 0$).

**Theorem 1.2 (Quadric Count and Disproof of Conjecture 1.12).** *Let $q : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ ($m \ge 1$, $N = 4^m$) be a nondegenerate quadratic form with character bias $e := \mathbb{E}_{x \in \mathbb{F}_2^{2m}}[(-1)^{q(x)}] = \pm 2^{-m}$ ($+$ hyperbolic, $-$ elliptic), and let $Q := \{x \in \mathbb{F}_2^{2m} : q(x) = 0\}$ have density $\alpha = (1 + e)/2$. Then:*
1. $$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = N^4 \cdot 2^{-7}\bigl(1 + 8e + 35e^2 + 56e^3 + 28e^4\bigr).$$
2. *If $q$ is elliptic ($e = -2^{-m}$) and $m \ge 4$, then $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) < \alpha^7 N^4$. In particular, for $m = 4$ ($2m = 8$, $N = 256$) and $q(x) = x_0 + x_1 + x_0 x_1 + x_2 x_3 + x_4 x_5 + x_6 x_7$, we have $|Q| = 120$ and*
   $$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = 20{,}920{,}320 < \frac{120^7}{2^{24}} = 21{,}357{,}421.875,$$
   *so $B_7$ is not Sidorenko.*

*(Replacing $q$ by $q + 1$ shows identically that the complement $\{q_+ = 1\}$ of a hyperbolic quadric $q_+$ violates the bound for all $m \ge 4$.)*

We also show that $B_7$ has the minimum possible cardinality among all counterexamples over $\mathbb{F}_2$:

**Theorem 1.3 (Sharp Size-Minimality).** *Every affine configuration $B \subseteq \mathbb{F}_2^m$ with $|B| \le 6$ is Sidorenko.*

*(In fact, among the six nonempty affine isomorphism classes of cardinality $7$ over $\mathbb{F}_2$, the other five are graphic matroids and satisfy the Sidorenko property, making $B_7 = F_7^*$ the unique $7$-point counterexample up to affine isomorphism.)*

### Corollaries

**1. Non-Sidorenko $3$-uniform hypergraph ($K_{2,2,2}^{(3)} \setminus \{e\}$).** For an $r$-partite $r$-uniform hypergraph $H$ on $k$ vertices, let $\mathrm{Vec}_2[H] := \{\sum_{j=1}^r e_{i_j} : \{v_{i_1}, \dots, v_{i_r}\} \in E(H)\} \subseteq \mathbb{F}_2^k$. Cho, Conlon, Lee, Skokan, and Versteegen [CCLSV24, Section 9; quoted as Theorem 1.16 in FY26] observed that if $H$ is Sidorenko, then $\mathrm{Vec}_2[H]$ is Sidorenko. Let $H = K_{2,2,2}^{(3)} \setminus \{e\}$ be the $3$-partite octahedron $3$-graph on parts $\{u_0, u_1\}, \{v_0, v_1\}, \{w_0, w_1\}$ with one $3$-edge removed. Sending $(u_\alpha, v_\beta, w_\gamma) \mapsto (\alpha, \beta, \gamma) \in \mathbb{F}_2^3$ identifies $\mathrm{Vec}_2[H]$ up to affine isomorphism with $B_7$ (every even-sized zero-sum subset of $E(H)$ in $\mathbb{F}_2^6$ corresponds to an even-sized subset of $\{0,1\}^3 \setminus \{(1,1,1)\}$ with XOR $0$). Hence Theorem 1.2 implies:

**Corollary 1.4.** *The $3$-partite $3$-uniform hypergraph $K_{2,2,2}^{(3)} \setminus \{e\}$ ($6$ vertices, $7$ edges) is not Sidorenko.*

**2. Separation of commonness and the Sidorenko property over $\mathbb{F}_2$.** Versteegen [Ver23, Theorem 1.6] proved that $B_7$ (the $3$-cube with one missing vertex) is *common* in every finite Abelian group $G$ ($\mathrm{hom}_{\mathrm{aff}}(B_7, A) + \mathrm{hom}_{\mathrm{aff}}(B_7, G \setminus A) \ge 2 \cdot 2^{-7}|G|^4$ for $G = \mathbb{F}_2^n$), because in the two-coloring sum the odd-degree $k = 7$ Fourier term cancels identically between $A$ and $G \setminus A$. Combining [Ver23, Theorem 1.6] with Theorem 1.2 yields:

**Corollary 1.5.** *The punctured $3$-cube $B_7 \subseteq \mathbb{F}_2^3$ is common in $\mathbb{F}_2^n$ for all $n \ge 1$, yet is not Sidorenko.*

---

## 2. Proof of Theorem 1.2

### 2.1 Four-Point Parametrization

Fix $p^* = (1,1,1) \in \mathbb{F}_2^3$ and choose the affine basis $p_0 = (0,0,0)$, $p_1 = (1,0,0)$, $p_2 = (0,1,0)$, $p_3 = (0,0,1) \in B_7$. Since $p_1 - p_0, p_2 - p_0, p_3 - p_0$ span $\mathbb{F}_2^3$, $\{p_0, p_1, p_2, p_3\}$ is affinely independent and maximal (as $\mathbb{F}_2^3$ has dimension $3$), so $\mathrm{rank}_{\mathrm{aff}}(B_7) = 4$.

The remaining three points of $B_7$ are
$$p_{12} = p_0 + p_1 + p_2, \qquad p_{13} = p_0 + p_1 + p_3, \qquad p_{23} = p_0 + p_2 + p_3.$$
Over $\mathbb{F}_2$, every affine map $f : \mathbb{F}_2^3 \to \mathbb{F}_2^n$ ($f(v) = L(v) + c$ with $L$ linear) satisfies $f(a + b + d) = f(a) + f(b) + f(d)$ because $3c = c$ in characteristic $2$. Conversely, any tuple $(y_0, y_1, y_2, y_3) \in (\mathbb{F}_2^n)^4$ defines a unique affine map $f : \mathbb{F}_2^3 \to \mathbb{F}_2^n$ via $f(p_r) = y_r$ ($0 \le r \le 3$), sending the $8$ vertices $w \in C := \mathbb{F}_2^3$ to
$$\mathrm{pt}_w(y) = \Bigl(y_0,\; y_1,\; y_2,\; y_3,\; y_0+y_1+y_2,\; y_0+y_1+y_3,\; y_0+y_2+y_3,\; y_1+y_2+y_3\Bigr).$$
Restricting to $B_7 = C \setminus \{p^*\}$ gives a bijection between affine homomorphisms $\varphi : B_7 \to A$ and $4$-tuples $y = (y_0, y_1, y_2, y_3) \in (\mathbb{F}_2^n)^4$ such that $\mathrm{pt}_w(y) \in A$ for all $w \in B_7$.

### 2.2 Character Expansion on Nondegenerate Quadrics

Let $q : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ be a nondegenerate quadratic form with bilinear polar form $B(u, v) := q(u + v) + q(u) + q(v)$, character $\chi(x) := (-1)^{q(x)}$, and bias $e := \mathbb{E}_x[\chi(x)] = \pm 2^{-m}$. Since $\mathbf{1}_Q(z) = (1 + \chi(z))/2$ for $Q = \{q = 0\}$, taking $y = (y_0, y_1, y_2, y_3)$ uniformly at random in $(\mathbb{F}_2^{2m})^4$ gives
$$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = N^4 \cdot 2^{-7} \sum_{S \subseteq B_7} \mathbb{E}_y\Bigl[\prod_{w \in S} \chi(\mathrm{pt}_w(y))\Bigr].$$

Notice that $y \mapsto (\mathrm{pt}_w(y))_{w \in C}$ is the uniform random affine image $w \mapsto x + w_1 a + w_2 b + w_3 c$ of the full cube $C = \mathbb{F}_2^3$ (under the invertible change of variables $x = y_0$, $a = y_0 + y_1$, $b = y_0 + y_2$, $c = y_0 + y_3$). We evaluate $\mathbb{E}[\prod_{w \in S} \chi(\mathrm{pt}_w(y))]$ across all $2^7 = 128$ subsets $S \subseteq B_7$ using three elementary observations:

1. **Cube closure:** Because $\deg(q) = 2 < 3$, expanding $q(x + w_1 a + w_2 b + w_3 c)$ via $q(u + v) = q(u) + q(v) + B(u, v)$ shows that every term depends on at most two of $(w_1, w_2, w_3)$ and therefore sums to $0 \pmod 2$ over $w \in \mathbb{F}_2^3$:
   $$\sum_{w \in C} q(\mathrm{pt}_w(y)) = 0 \implies \prod_{w \in S} \chi(\mathrm{pt}_w(y)) = \prod_{w \in C \setminus S} \chi(\mathrm{pt}_w(y)).$$
2. **Affinely independent subsets:** If $T \subseteq C$ is affinely independent, the random vectors $(\mathrm{pt}_w(y))_{w \in T}$ are mutually independent and uniform on $\mathbb{F}_2^{2m}$, so $\mathbb{E}[\prod_{w \in T} \chi(\mathrm{pt}_w(y))] = e^{|T|}$. Every subset $T \subseteq C$ of size $|T| \le 3$ is affinely independent, and a $4$-subset of $C$ is affinely independent if and only if its XOR sum is nonzero (i.e., it is not an affine $2$-plane).
3. **Affine $2$-planes:** For any $4$-point affine plane $P = \{x, x + a, x + b, x + a + b\}$, we have $q(x) + q(x+a) + q(x+b) + q(x+a+b) = B(a, b)$, so $\prod_{w \in P} \chi(\mathrm{pt}_w(y)) = (-1)^{B(a, b)}$. Because the polar form $B$ is nondegenerate on $\mathbb{F}_2^{2m}$, for independent uniform $a, b \in \mathbb{F}_2^{2m}$ we have
   $$\mathbb{E}_{a, b}\bigl[(-1)^{B(a, b)}\bigr] = \mathbb{P}_a[a = 0] = \frac{1}{N} = 4^{-m} = e^2.$$

Of the $\binom{8}{4} = 70$ four-element subsets of $C$, there are $14$ affine $2$-planes ($7$ passing through $p^*$ and $7$ contained in $B_7$), leaving $\binom{7}{4} - 7 = 28$ affinely independent $4$-subsets of $B_7$. Applying (2) for $|S| \le 3$, (2)–(3) for $|S| = 4$, and (1) followed by (2) on $C \setminus S$ (which has size $8 - |S| \le 3$) for $|S| \ge 5$:

| $|S|$ | $0$ | $1$ | $2$ | $3$ | $4$ ($7$ planes) | $4$ ($28$ indep.) | $5$ | $6$ | $7$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\#S$ | $1$ | $7$ | $21$ | $35$ | $7$ | $28$ | $21$ | $7$ | $1$ |
| $\mathbb{E}[\prod_{w \in S} \chi]$ | $1$ | $e$ | $e^2$ | $e^3$ | $e^2$ | $e^4$ | $e^3$ | $e^2$ | $e$ |

Summing the $128$ terms gives $(1) + (7 + 1)e + (21 + 7 + 7)e^2 + (35 + 21)e^3 + 28e^4 = 1 + 8e + 35e^2 + 56e^3 + 28e^4$, proving Theorem 1.2(1).

### 2.3 Comparison With the Sidorenko Bound

Since $\alpha = (1 + e)/2$, we have $\alpha^7 N^4 = N^4 \cdot 2^{-7}(1 + e)^7$, and
$$(1 + 8e + 35e^2 + 56e^3 + 28e^4) - (1 + e)^7 = e + 14e^2 + 21e^3 - 7e^4 - 21e^5 - 7e^6 - e^7.$$
For $q$ elliptic, set $e = -t$ with $t := 2^{-m}$. Whenever $m \ge 4$, we have $0 < t \le 1/16$, so $1 - 14t \ge 1/8 > 0$ and
$$-t(1 - 14t) - 21t^3(1 - t^2) - 7t^4 - t^6(7 - t) < 0.$$
Thus $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) < \alpha^7 N^4$ for all $m \ge 4$. (For $m = 1, 2, 3$, the ratio $\mathrm{hom}_{\mathrm{aff}}(B_7, Q)/(\alpha^7 N^4)$ equals $64$, $3.160\dots$, and $1.131\dots$, respectively.) At $m = 4$ ($N = 256$, $e = -1/16$), $|Q| = 256 \cdot 15/32 = 120$ and
$$\begin{aligned}
\mathrm{hom}_{\mathrm{aff}}(B_7, Q) &= 2^{25}\Bigl(1 - \frac{8}{16} + \frac{35}{16^2} - \frac{56}{16^3} + \frac{28}{16^4}\Bigr) \\
&= 20{,}920{,}320 < \frac{120^7}{2^{24}} = 21{,}357{,}421.875,
\end{aligned}$$
completing the proof of Theorem 1.2. $\blacksquare$

### 2.4 Elementary Character-Free Proof at $2m = 8$

One can also verify $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = 20{,}920{,}320$ at $2m = 8$ directly without Fourier analysis. For $a, c \in \mathbb{F}_2^8$, set $T(a, c) := \#\{x \in Q : x+a, x+c, x+a+c \in Q\}$. Writing a homomorphism via $y_r = \varphi(p_r)$ and setting $a = y_0 + y_1$, $c = y_0 + y_3$, the identity $q(x+a+c) = q(x+a) + q(x+c) + q(x) + B(a, c)$ applied to the $4$-point face $\{y_0, y_1, y_3, y_0+y_1+y_3\} \subseteq Q$ forces $B(a, c) = 0$, and then applied to $\{y_2, y_0+y_1+y_2, y_0+y_2+y_3, y_1+y_2+y_3\}$ forces $y_1+y_2+y_3 \in Q$. Hence $\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = \sum_{a, c \in \mathbb{F}_2^8} T(a, c)^2$, with $T(a, c) = 0$ whenever $B(a, c) = 1$.

For any $v \neq 0$, the involution $x \mapsto x + v$ bijects $\{x : q(x) = 0, q(x+v) = 1\}$ onto $\{x : q(x) = 1, q(x+v) = 0\}$ inside the $128$-point affine hyperplane $\{x : B(x, v) = q(v) + 1\}$, so $\#\{x \in Q : x + v \notin Q\} = 64$ and $|Q \cap (Q + v)| = 120 - 64 = 56$. When $B(a, c) = 0$ with $a, c, a+c \neq 0$, for $x \in Q$ we have $q(x+a+c) = q(x+a) + q(x+c)$; summing $2\mathbf{1}_{q(x+a)=q(x+c)=0} + \mathbf{1}_{q(x+a)=1} + \mathbf{1}_{q(x+c)=1} + \mathbf{1}_{q(x+a+c)=1} = 2$ over $x \in Q$ gives $2T(a, c) + 3 \cdot 64 = 240$, so $T(a, c) = 24$. Counting pairs $(a, c)$ by $\dim\mathrm{span}\{a, c\} \in \{0, 1, 2\}$ ($1$ zero pair; $3 \cdot 255 = 765$ rank-$1$ pairs; $255 \cdot 126 = 32{,}130$ orthogonal rank-$2$ pairs) yields
$$\mathrm{hom}_{\mathrm{aff}}(B_7, Q) = 120^2 + 765 \cdot 56^2 + 32{,}130 \cdot 24^2 = 20{,}920{,}320.$$

---

## 3. Sharp Size-Minimality ($|B| \le 6$) and Higher-Dimensional Punctured Cubes

### 3.1 Proof Sketch of Theorem 1.3 (`MinSizeProof.lean`)

Let $B \subseteq \mathbb{F}_2^m$ satisfy $|B| \le 6$. If $B = \emptyset$, $\mathrm{hom}_{\mathrm{aff}}(\emptyset, A) = 1 = \alpha^0 N^0$. Otherwise, translating $B$ so that $0 \in B$ and restricting to $W = \mathrm{span}(B) \cong \mathbb{F}_2^d$ ($d = \mathrm{rank}_{\mathrm{aff}}(B) - 1$, $1 \le |B| \le \min(6, 2^d)$) leaves both $|B|$, $\mathrm{rank}_{\mathrm{aff}}(B)$, and $\mathrm{hom}_{\mathrm{aff}}(B, A)$ unchanged. Let $s_0 := |B \setminus \{0\}| = |B| - 1 \ge d$:

1. **Affinely independent case ($s_0 = d$, i.e. $|B| = \mathrm{rank}_{\mathrm{aff}}(B)$):** Every map $B \to A$ extends uniquely to $W$, so $\mathrm{hom}_{\mathrm{aff}}(B, A) = |A|^{|B|} = \alpha^{|B|} N^{|B|}$.
2. **Single-circuit corank-$1$ case ($s_0 = d + 1$, $d \le 4$):** The unique nontrivial linear relation on $B \setminus \{0\}$ has even support in $B$, making $B$ isomorphic to an even circuit $C_{2k}$ ($k \in \{2, 3\}$) together with $|B| - 2k$ coloops. Writing $r_k(s) := \#\{(x_1, \dots, x_k) \in A^k : x_1 + \dots + x_k = s\}$, Cauchy–Schwarz gives $\sum_{s \in \mathbb{F}_2^n} r_k(s)^2 \ge (\sum_s r_k(s))^2 / N = |A|^{2k} / N$, and multiplying by $|A|^{|B| - 2k}$ yields $\mathrm{hom}_{\mathrm{aff}}(B, A) \ge |A|^{|B|} / N = \alpha^{|B|} N^{|B|-1}$.
3. **Corank-$2$ case ($s_0 \ge d + 2$):** Since $|B| \le 6$ and $|B| \le 2^d$, this forces $d = 3$ and $|B| = 6$, so $B = \mathbb{F}_2^3 \setminus \{u, v\}$ for two nonzero vectors $u \neq v$. Up to $\mathrm{GL}_3(\mathbb{F}_2)$ (and translation within $B$), every $6$-subset of $\mathbb{F}_2^3$ is affinely isomorphic to $B_6 = \mathbb{F}_2^3 \setminus \{0, (1,1,1)\}$ ($M(K_{2,3})$, three $2$-sums sharing a common sum $s \in \mathbb{F}_2^n$), for which Hölder's inequality gives
   $$\mathrm{hom}_{\mathrm{aff}}(B_6, A) = \sum_{s \in \mathbb{F}_2^n} r_2(s)^3 \ge \frac{\bigl(\sum_s r_2(s)\bigr)^3}{N^2} = \frac{|A|^6}{N^2} = \alpha^6 N^4.$$

Every case is formalized unconditionally in `FredericksonYepremyan/MinSizeProof.lean`. $\blacksquare$

### 3.2 Punctured Hypercubes $\mathbb{F}_2^d \setminus \{0\}$ for All $d \ge 3$

Degree-$2$ quadrics do not refute $B_{15} = \mathbb{F}_2^4 \setminus \{0\}$ (where the ratio approaches $16$), because $4$-cube closure holds for degree $\le 3$. Instead, for any $d \ge 3$, set $U := \mathbb{F}_2^{d-1}$, $h(u_1, \dots, u_{d-1}) := u_1 \cdots u_{d-1}$ ($\theta := \mathbb{E}[(-1)^h] = 1 - 2^{2-d} \in [1/2, 1)$), and consider the separable degree-$(d-1)$ hypersurface
$$A_m := \Bigl\{(x^{(1)}, \dots, x^{(m)}) \in U^m : \sum_{j=1}^m h(x^{(j)}) = 1\Bigr\} \subseteq \mathbb{F}_2^{(d-1)m}$$
of density $\alpha_m = (1 - \theta^m)/2$. Since $\deg(h) = d - 1 < d$, every affine $d$-cube has zero total sum, and because $2^d - 1$ is odd, $2^d - 1$ points in $A_m$ force the $2^d$-th point into $A_m$: $\mathrm{hom}_{\mathrm{aff}}(B_{2^d-1}, A_m) = \mathrm{hom}_{\mathrm{aff}}(\mathbb{F}_2^d, A_m)$. In the $1$-block subset expansion $2^{-2^d}\sum_{S \subseteq \mathbb{F}_2^d} (-1)^{|S|} \mu(S)^m$, singletons and co-singletons contribute $-2 \cdot 2^d \cdot 2^{-2^d} \theta^m$, whereas $|\mu(S)| < \theta$ for all $2 \le |S| \le 2^d - 2$, giving
$$\frac{\mathrm{hom}_{\mathrm{aff}}(B_{2^d-1}, A_m)}{\alpha_m^{2^d-1} N^{d+1}} = \frac{1 - 2^d \theta^m + o(\theta^m)}{(1 - \theta^m)^{2^d - 1}} = 1 - \theta^m + o(\theta^m) < 1$$
for all sufficiently large $m$ (for $d = 4$, $m = 7$ in $\mathbb{F}_2^{21}$ already achieves ratio $0.96926 < 1$). Thus $\mathbb{F}_2^d \setminus \{0\}$ is not Sidorenko for any $d \ge 3$.

---

## 4. Open Questions

1. **Minimum host dimension for $B_7$:** Exhaustive enumeration rules out counterexamples in $\mathbb{F}_2^n$ for $n \le 4$, and stochastic local search ($>3 \times 10^7$ evaluations) found no counterexample for $n \in \{5, 6, 7\}$. Is $n = 8$ the minimum ambient dimension admitting $A \subseteq \mathbb{F}_2^n$ with $\mathrm{hom}_{\mathrm{aff}}(B_7, A) < \alpha^7 N^4$?
2. **Exact weak-Sidorenko exponent of $B_7$:** Tensor powers of the $m = 5$ elliptic quadric $Q_5 \subseteq \mathbb{F}_2^{10}$ ($|Q_5| = 496$, $\mathrm{hom}_{\mathrm{aff}}(B_7, Q_5) = 6{,}721{,}601{,}536$) show that $B_7$ is not $C$-weakly Sidorenko for $C < 7 + \log(6721601536 / 2^{40}) / \log(496 / 1024) \approx 7.03176$, while $B_7 \subseteq \mathbb{F}_2^3$ implies $B_7$ is $8$-weakly Sidorenko [FY25]. What is the infimum $s(B_7) \in [7.03176, 8]$ of $C$ such that $B_7$ is $C$-weakly Sidorenko?

---

## References

- **[Alt23]** D. Altman, *On a local version of Sidorenko's conjecture for linear homogeneous equations*, Combin. Probab. Comput. **32** (2023), `arXiv:2210.17493`.
- **[CCLSV24]** D. Cho, D. Conlon, J. Lee, J. Skokan, and L. Versteegen, *Norming linear configurations*, `arXiv:2411.18389` (2024).
- **[FKLV25]** B. Frederickson, N. Kamčev, A. Liebenau, and G. Van de Voorde, *A new family of Sidorenko linear configurations*, in *2023 MATRIX Annals*, Springer (2025), 711–716.
- **[FPZ21]** J. Fox, H. T. Pham, and Y. Zhao, *Common and Sidorenko linear equations*, Quart. J. Math. **72**(4) (2021), 1223–1234, `arXiv:1910.06436`.
- **[FY25]** B. Frederickson and L. Yepremyan, *Vector space Ramsey numbers and weakly Sidorenko affine configurations*, Quart. J. Math. **76**(1) (2025), 77–94, `doi:10.1093/qmath/haae060`, `arXiv:2308.13489`.
- **[FY26]** B. Frederickson and L. Yepremyan, *Generic solutions to symmetric linear equations*, `arXiv:2610.02177` (2026).
- **[KLM22]** N. Kamčev, A. Liebenau, and N. Morrison, *Towards a characterization of Sidorenko systems*, Quart. J. Math. **74**(3) (2023), 957–974, `arXiv:2107.14413`.
- **[SW17]** A. Saad and J. Wolf, *Ramsey multiplicity of linear patterns in certain finite abelian groups*, Quart. J. Math. **68**(1) (2017), 125–140.
- **[Ver23]** L. Versteegen, *Linear configurations containing 4-term arithmetic progressions are uncommon*, J. Combin. Theory Ser. A **200** (2023), Art. 105792, `arXiv:2106.06846`.

# When the binary method is optimal, with relatively small witnesses

Neill Clift, with assistance from OpenAI Codex · 16 December 2026

Write $\ell(n)$ for the least number of additions in an ordinary chain from 1, $\lambda(n)=\lfloor\log_2 n\rfloor$, $v(n)$ for the number of ones, and $s(n)=\ell(n)-\lambda(n)$. All logarithms below are to base two.

## The result

Set

$$
L_1=0,\quad L_2=1,\quad L_3=2,\qquad L_j=3\cdot2^{j-3}-2\quad(j\ge4).
$$

For each $w\ge1$ put

$$
x_w=\sum_{j=1}^w 2^{L_w-L_j}.
$$

Equivalently start with $1,3,7,29$, then use

$$
x_w=2^{3\cdot 2^{w-4}}x_{w-1}+1\qquad(w\ge5).
$$

**Theorem.** For every $w\ge1$ and $b\ge0$,

$$
v(2^b x_w)=w,\qquad \ell(2^b x_w)=b+L_w+w-1.
$$

In particular, for every $L\ge L_w$ the binade with $\lambda=L$ contains a number of weight $w$ attaining the binary upper bound. The binary chain is shortest among all ordinary addition chains, and the examples are stable under doubling. No restriction is placed on carries, intermediate weights or the use of earlier operands.

| $w$ | $x_w$ or its description | Bits | $\ell(x_w)$ |
|---:|---:|---:|---:|
| 4 | 29 | 5 | 7 |
| 5 | 1,857 | 11 | 14 |
| 6 | 7,606,273 | 23 | 27 |
| 7 | 127,612,085,075,969 | 47 | 52 |
| 8 | 35,919,608,674,756,626,383,491,825,665 | 95 | 101 |
| 9 | $2^{96}x_8+1$ | 191 | 198 |
| 10 | $2^{192}x_9+1$ | 383 | 391 |
| 20 | $2^{196608}x_{19}+1$ | 393,215 | 393,233 |

One can write down the ten-one example by putting ones at positions $382,381,380,378,372,360,336,288,192,0$. [All 392 entries of a shortest chain](weight10.txt).

What makes the construction work is to protect **all earlier prefixes at once**. If a short chain for a number starting with these bits contains several additions with tiny second operands, dropping those operands costs too little numerically and saves too many instructions. Conversely, a path that carries the low bit through the computation needs a considerable amount of growth at just such additions. We make these two requirements incompatible.

## 1. The induction statement

Let $p_j=x_j/2^{L_j}=\sum_{i=1}^j2^{-L_i}$ and $\eta_j=\log p_j$. The $p_j$ increase from 1 and stay below 2. Also

$$
 (x_j-1)2^{-L_j}=p_{j-1},\qquad
 p_j/p_{j-1}=x_j/(x_j-1)\quad(j\ge2).
$$

For each $j\ge2$ we will prove the stronger assertion

$$
 (x_j-1)2^b<n<(x_j+1)2^b
 \quad\Longrightarrow\quad
 \ell(n)\ge L_j+b+j-1 \qquad(b\ge0).                 \tag{1}
$$

Here $b$ and $n$ are integers. The whole open interval has $\lambda(n)=L_j+b$, and $q=\operatorname{ord}_2(n)\le b$ because its ends are consecutive multiples of $2^{b+1}$. Each interval lies inside every earlier prefix interval at the corresponding scale. In fact the lower endpoints increase after normalization and the normalized upper endpoints $p_j+2^{-L_j}$ are nonincreasing.

The first case $j=2$ holds since there is no power of two strictly between $2\cdot2^b$ and $4\cdot2^b$. For $j=3$, a chain of at most $b+3$ additions would have to reach more than $3\cdot2^{b+1}$. If it ever fails to double the current maximum, the first such failure costs a factor at most $3/4$ relative to repeated doubling. Pure doubling gives a power of two, also impossible. This proves (1) for $j=3$.

## 2. Deleting several additions together

Fix a strictly increasing chain of $r$ additions ending at $n$. Select parents at each step. At a step $c=u+v$ with $u\le v$ write

$$
 t=\log(c/v),\qquad R=c/u=(1-2^{-t})^{-1}.
$$

Thus $0<t\le1$ and $R\ge2$. A large $R$ means a small second contribution. These definitions include doublings.

Bypass any $k$ selected additions by copying their originally larger parent, even if the new order of the parents changes. Leave other instructions in place. The new output satisfies

$$
 n\,2^{-\sum_{\rm selected}t}\ \le n'\le n.
$$

Indeed after each instruction, every value computed so far is at least its original value times the product of the retained fractions $2^{-t}$ for bypasses so far. An ordinary sum preserves the common lower factor. A bypass introduces exactly the factor used in this estimate. This argument also handles shared parents. After removing copies and dead operations, sorting and merging equal positive values gives an ordinary chain to $n'$ with at most $r-k$ additions.

Suppose now $n$ is in the interval for $w$, with $L=\lambda(n)$, $N=n/2^L$ and $r\le L+s$ where $s=w-2$. Assume (1) for the earlier prefixes. Sort all $r$ values of $t$ in increasing order. For $1\le k\le s$, deleting the first $k$ leaves at most $L+(w-k)-2$ additions. The output cannot lie in the interval for $w-k$ by (1). It is already below the upper endpoint, so

$$
 n'\le 2^L p_{w-k-1},\qquad
 \sum_{i=1}^k t_i\ge \log(N/p_{w-k-1}).                       \tag{2}
$$

For $s<k\le r$, the simpler estimate $n'\le 2^{r-k}$ gives

$$
 \sum_{i=1}^k t_i\ge k-s+\log N.                              \tag{3}
$$

The statements about counts here use only the existence of a numerical chain after deletion. They do not require an optimal prefix of the original chain.

## 3. A path inequality

For any chain with the notation of §2, put

$$
 C(R)=\max\{1,R^3/[8(R-1)^2]\}.
$$

We claim

$$
 \boxed{\,n^5\le 2^q16^r \prod_{i=1}^r C(R_i)\,},\qquad q=\operatorname{ord}_2(n).    \tag{4}
$$

We will also use a special case with a better constant. If every $R_i\le7$, then

$$
 n\le 2^q3^{(r-q)/2}.                                        \tag{5}
$$

Follow parents backwards from $n$, each time choosing a parent of smaller 2-adic valuation, with ties broken arbitrarily. Read this path forwards. The valuation never decreases and rises at most $q$ times. On an edge with no rise the other parent has strictly higher valuation.

Partition the path into blocks. Start a block whenever the index gap in the **full** chain is $d\ge2$ or the valuation rises. The first edge always qualifies. Include the following $a$ edges of gap one with unchanged valuation. If the block starts at $u$ and the first edge leads to $v$, let $B$ be the ratio of the final block value to $u$, and put $D=2^{d-1}$. Each of the $a$ later additions uses a second parent preceding $v$, because all entries from $v$ to the current path value have that same valuation. Each such second parent is therefore at most $Du$ and less than $v$. With $R$ from the first addition, $v/u\le\min(R,1+D)$, since $u$ may be either parent. Consequently

$$
 B\le\min(R,1+D)+a\min(R,D).                                 \tag{6}
$$

**Gap one.** Here $B\le2+a\le 2(3/2)^a$, so $B^5\le 2\cdot16^{1+a}$ and $B\le2\cdot3^{a/2}$. There are at most $q$ such blocks because each starts with a valuation rise.

**Small ratios or short gaps.** For $d=2,3$, (6) gives $B\le3+2a,5+4a$ respectively. For $d\ge4$ and $R\le7$, it gives $B\le7(1+a)$. All three bounds are at most $3^{(d+a)/2}$, as is seen at $a=0,1$ and then by a ratio of at most $3/2$ for each new term. This also gives $B^5\le16^{d+a}$ since $3^5<16^2$. Multiplying the special estimates over the blocks proves (5).

**Remaining case $d\ge4$, $R>7$.** We need $B^5\le16^{d+a}C(R)$. For $a=0$ or $a\ge2$ we have $(1+a)^5\le16^a$ by the checks at 0 and 2 and the successive ratios. Since $D\ge R-1$ need not hold for the original $R$, first replace it by $R'=\min(R,D+1)$ in (6). The right side of (6) is unchanged and $C(R')\le C(R)$ because $R'>7$ and $C$ is nondecreasing there. Now $B\le (1+a)R'$ and

$$
 (R')^5\le 16D^4\,\frac{(R')^3}{8(R'-1)^2}
$$

because $R'\le D+1$, $R'-1\le D$ and $(D+1)^2\le2D^2$. This proves the required estimate for these $a$.

For $a=1$, write $U=R'$. The function $(U+\min(U,D))^5/D^4$ decreases as $D$ increases from $U-1$ onwards. On $D\le U$ its logarithmic derivative has the sign of $D-4U$ and afterwards only the denominator increases. Thus it suffices to use $D=U-1$ and prove

$$
 (2U-1)^5\le32 U^3(U-1)^2 .
$$

Set $z=1/(2U)<1/10$. Then $(1-z)^5\le1-5z+10z^2\le1-4z\le(1-2z)^2$, as required. This proves the block estimate. Multiply over the blocks and use $C\ge1$ on the remaining steps to obtain (4). The block gains telescope to $n$ and all the index gaps sum to $r$.

## 4. The four-one case

For $w=4$, suppose $28\cdot2^b<n<30\cdot2^b$ and $r\le b+6$. Deleting any one addition leaves a number at most $24\cdot2^b$ by (1) for 7. Hence $1-1/R\le24/28$ at every addition, so $R\le7$. By (5),

$$
 n\le2^q3^{(r-q)/2}\le2^b3^3=27\cdot2^b,
$$

a contradiction. This proves (1) for 29 and its entire scaled interval.

## 5. Combine the deletion and path estimates

Let $w\ge5$ and assume (1) at all earlier weights. Continue with the proposed short chain from §2. Define an increasing list of comparison values

$$
 y_i=\begin{cases}
 \log(p_{w-i}/p_{w-i-1}) & 1\le i\le s,\\
 1 & s<i\le r.
 \end{cases}
$$

In the first line these are $\log(x_j/(x_j-1))$ for $j=w-1,\ldots,2$. Because $N>p_{w-1}$, (2) and (3) show that **every initial sum** of the sorted $t_i$ is at least the corresponding initial sum of the $y_i$.

The function

$$
 G(t)=\log C((1-2^{-t})^{-1})
     =\max\{0,-\log(1-2^{-t})+2t-3\}
$$

is convex and nonincreasing for $0<t\le1$. Indeed the inner expression has derivative $3-R$, increasing in $t$. It decreases up to $R=3$, then rises to zero at $t=1$. Taking its positive part gives the stated properties.

It follows that $\sum G(t_i)\le\sum G(y_i)$. To see this directly, for any real $c$,

$$
 \sum_i (c-t_i)_+=\max_{0\le k\le r}\left(kc-\sum_{i=1}^k t_i\right)
 \le \sum_i (c-y_i)_+.
$$

Linear interpolation of $G$ at the finitely many arguments and at 1 is a constant plus a nonnegative combination of the functions $\max\{c-t,0\}$, by the successive increases of slope. This proves the comparison.

The terms for $t=1$ and $x_2=3$ vanish. For $j\ge3$ the terms at $x_j\ge7$ are positive, so

$$
 \sum G(t_i)\le
 \sum_{j=3}^{w-1}\big(L_j+\eta_j-3\big)+2(\eta_{w-1}-\eta_2).      \tag{7}
$$

This is the telescoping step. The special shape of the list $y_i$ removes a separate penalty for each deletion.

Take logarithms in (4). Since $q\le b$, $L=L_w+b$, $r\le L+s$ and $N>p_{w-1}$, it implies

$$
 L_w<4(w-2)-5\eta_{w-1}+\sum G(t_i).
$$

But $\sum_{j=3}^{w-1}L_j=L_w+6-2w$ and $\eta_j\le\eta_{w-1}$. Substituting (7) gives

$$
 0<7-w+(w-6)\eta_{w-1}-2\eta_2 .
$$

For $w=5$ the right side is negative because $(29/16)(3/2)^2=261/64>4$. For $w\ge6$ it is at most $1-2\eta_2<0$ because $\eta_{w-1}<1$ and $(3/2)^2>2$. This completes the induction.

At the centre $n=2^b x_w$ of each interval the binary method attains the lower bound. The case $w=1$ is pure doubling. This proves the theorem. ∎

## 6. One infinite chain

Begin with 1. From $x_w$, double $L_{w+1}-L_w$ times, then add the initial 1 to reach $x_{w+1}$. The chain begins

$$
1,2,3,6,7,14,28,29,58,116,232,464,928,1856,1857,3714,\ldots
$$

Every intermediate term has the form $2^b x_w$, at index $L_w+w-1+b$, counting from zero. The theorem says its index is precisely its minimum chain length. Each stage has $w-1$ small steps so far, and all later stages have at least that many. Thus **every prefix is shortest and the number of small steps tends to infinity**.

This gives an unbounded minimal chain in [Flammenkamp’s terminology](https://wwwhomes.uni-bielefeld.de/achim/infinite.html). His definition only requires an infinite subsequence of shortest prefixes with unbounded small-step counts. The two bit patterns proposed at the end of that page use fixed low bit positions and insert successively higher ones. Our pattern retains the high binary prefix and appends a new low one. The proof does not establish those two particular patterns.

## 7. Size, sources and scope

The bit length is $3\cdot2^{w-3}-1$ for $w\ge4$. The *integer* still grows doubly exponentially. No optimal size claim is intended.

Walter Hansen's 1957 thesis [German original, pp. 15–16 and 21–23](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=21) proves a stronger realization result about prescribed derivatives in Satz 17. Taking the derivative $1,2,\ldots,w$ gives the upper-bound sharpness in question. The present proof addresses the lengths and does not require his general realization theorem.

**Scope of Hansen's result.** [Page 2](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=2) distinguishes ordinary chains in (1) from Brauer chains in (8). The adjective *schlicht* in [Satz 17](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=21) restricts the formal chain prescribed as the derivative. The [lower bound in Satz 15, remark 2](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=19) applies to the ordinary minimum. At the end of the [proof on p. 23](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=23) Hansen sandwiches $\ell(n)$ between $c(n)+f$ and the constructed length, also $c(n)+f$. In his notation $c(n)=\lambda(n)$ and $q(n)=v(n)$. The separate [Satz 18 on p. 24](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=24) has different spacing conditions and concerns the star minimum $\ell^*(n)$.

For a direct comparison, in [Hansen's equation (23), p. 22](https://wwwhomes.uni-bielefeld.de/achim/HansenThesis.pdf#page=22) put $f=w-1$, $f_0=f/(1-\log\varphi)$, $F_0=2^{f_0}-w$, with $\varphi$ the golden ratio. The direct chain uses all $f$ shifts, and the sufficient condition there is

$$
 h_r\ge(f_0-(f-r)+2)\left(F_0+\sum_{x>r}(x-r)h_x\right),\qquad 1\le r\le f.
$$

Even replacing each $x-r$ by 1 gives a factor greater than $2f$ at every stage since $f_0>3f$ (use $\varphi^3>4$). Thus $F_0$ plus the running sum of the shifts increases by a factor greater than $1+2f$ at each stage. At $w=10$ the coefficient in the inequality for each $h_r$ exceeds 20 and $F_0>2^{27}-10$. The bit length exceeds $(21^9-1)(2^{27}-10)>10^{20}$. This estimate concerns only that sufficient construction.

[Flammenkamp's table](https://wwwhomes.uni-bielefeld.de/achim/addition_chain.html) reports least examples through weight eight. In particular 465 is smaller than 1,857 at weight five. Neill's [numerical-chain discussion](https://www.additionchains.com/nmc.html) explains the connection with many optimal chains. Both sites were consulted 16 December 2026.

## 8. Formal verification and finite checks

[BinaryUpperBound.lean](BinaryUpperBound.lean) proves the interval, finite and infinite statements. Here is how the arithmetic in the written proof corresponds to Lean.

* [Delete](Delete.lean) retains the original parents when computing the ratios, even after earlier bypasses. [Normalize](Normalize.lean) handles the scaled intervals.
* [Block](Block.lean) and [Path](Path.lean) use rational inequalities and divisibility by powers of two. The hypothesis $2^{b+1}\nmid n$ suffices in place of knowing the exact trailing-zero count.
* [Major](Major.lean) implements the comparison without taking logarithms. For two ratios $a\le x\le b$ it sets $u=ab/x$. The product is unchanged, and $x+u\le a+b$ gives $(x-1)(u-1)\ge(a-1)(b-1)$. This is the elementary transfer behind the convexity argument. [Compare](Compare.lean) applies it to the deletion estimates.
* [Numeric](Numeric.lean) uses the product version of the last inequality. In the notation above put $C_j=C(x_j)$ and $T_w=16^{w-2}\prod_{j=2}^{w-1} C_j/(2^{L_w}p_{w-1}^5)$. The base $T_5<1$ is a rational comparison. For $w\ge5$ the recurrence gives $T_{w+1}/T_w=p_{w-1}^3/(2p_w^2)<1$.
* [Small](Small.lean) treats the initial weights. [Finish](Finish.lean) proves the induction step. [Witness](Witness.lean) constructs the chains and the infinite sequence.

[Arithmetic checks](check.py) · [Size comparison](sizes.csv) · [First occurrences](table/README.md). The optional Python checks generate the family through weight 21, verify the final inequality through weight 17, test the block inequalities and check the path estimate on every increasing parent-labelled chain through nine additions. The numerical comparison with Hansen rounds the prescribed gaps at two working precisions. The theorem does not depend on those computations. No claim of priority is made.

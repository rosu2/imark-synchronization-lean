# Synchronization in i-Mark with two divisors and sharp bounds for eight games

**Research preprint · 24 December 2026**

**Takashi Yamashita** · Project lead, Japan

The project was directed by Takashi Yamashita. AI systems including Codex and Dot developed the mathematical arguments, prepared the Lean proofs, checked the results and drafted the text. Independent checks described below were separate AI-assisted checks. This manuscript has not undergone journal peer review. No claim of priority is made. The technical appendix below is part of the proof.

**Abstract.** In the i-Mark guess process, division uses true Grundy values while subtraction uses earlier guesses. For subtraction by one and divisors $2\le u<d$, we prove that every nonnegative seed gives the correct values from offset $4u+2$ onwards, independently of the larger divisor. The least common bounds for $u=2$ and $u=3$ are ten and fourteen respectively. We prove eight individual optima, including three games with subtraction by two or three. Nivasch and Rubinstein reported all eight numbers experimentally. Lean proofs cover the two ranges of the general bound separately and all eight individual results.

## 1. The question

For a fixed positive subtraction $a$ and a finite set $D$ of divisors at least two, let $G(m)$ be the Sprague–Grundy value at heap size $m$. Its options are $m-a$ if $m\ge a$, and $m/d$ if $m>0$, $d\in D$, and $d\mid m$. The value is the least nonnegative integer absent from the option values (mex); in particular, $G(0)=0$. A positive heap smaller than $a$ may still have a division move.

We use the guess process of Nivasch and Rubinstein [NR, §2]. At a start $n\ge0$ choose a vector $p=(p_0,\ldots,p_{a-1})$ and set $X(n+i)=p_i$, $0\le i<a$. At every $m\ge n+a$ compute

$$
X(m)=\operatorname{mex}\bigl(\{X(m-a)\}\cup\{G(m/d):d\in D,\ d\mid m\}\bigr).
$$

Even when a quotient belongs to the guessed segment, **its true value** is used. A legal seed has $0\le p_i\le\deg(n+i)$; degree counts the available moves, with degree zero at heap zero. Counting distinct destinations instead of moves when two coincide would not affect our results: the upper bounds allow arbitrary nonnegative seeds, and the witnesses below are legal on either convention.

Let $U(c)$ mean that $c\ge a$ and that at every start any two legal guesses agree at **all $a$ consecutive positions** $n+c,\ldots,n+c+a-1$. This is a position offset, not the number of updates within one residue class. Agreement at any position persists in its own class modulo $a$; agreement on a window of length $a$ therefore persists everywhere thereafter. The guess started with the true seed is the true sequence. Write $C_*=\min\{c:U(c)\}$ when it exists.

| Subtraction $a$ | Divisors $D$ | Previous experiment / proved upper bound [NR, Table 1] | $C_*$ | Start of a sharpness witness |
|---:|---|---|---:|---:|
| 1 | 2, 3 | 10 / 64 | 10 | 564 [NR, Fig. 1] |
| 1 | 2, 5 | 10 / 23 | 10 | 46 |
| 1 | 2, 4 | 5 / 19 | 5 | 4 |
| 1 | 3, 4 | 14 / 149 | 14 | 795 |
| 1 | 2, 3, 5 | 12 / — | 12 | 28066 |
| 2 | 2, 3 | 14 / — | 14 | 2 |
| 2 | 3, 4 | 18 / — | 18 | 3 |
| 3 | 2, 3 | 24 / — | 24 | 4357 |

The previous experiment tested starting positions through $10^6$; a dash means that the cited table supplied no proved bound, not that no related theorem exists. In particular [NR, Thm. 2] proves convergence for subtraction by **one and two divisors**; [NR, Lemma 6] gives $4d+3$ for the pair $2,d$, $d\ge4$, and Lemma 8 gives 64 for $d=3$. [NR, Lemma 7] gives $u^2d^2+d+1$ for $3\le u<d$, hence 149 for the pair (3,4). Numbering follows arXiv v1. The four dashed entries are outside [NR, Thm. 2]’s scope. Adding a move changes the underlying $G$, so convergence constants cannot simply be transferred by inclusion.

## 2. A bound independent of the larger divisor

At a positive position call it a *hit* ($H$) if some division follower has true value zero, and *clear* ($C$) otherwise. A clear position may have division followers. Write $Z(m)$ for $G(m)=0$. For $m\ge a$,

$$
Z(m)\quad\Longleftrightarrow\quad \neg Z(m-a)\ \text{and}\ C(m).
$$

Consequently two zeroes cannot occur a distance $a$ apart. At an updated hit every guess is nonzero; at the next update in that lane, if clear, every guess is zero. One hit followed by any later clear in that lane thus suffices: the first clear following the hit gives an adjacent $HC$ pair. Both must be updates, not arbitrary seed values. The bottleneck reset of [NR, §3] is the case where the second position has no division moves.

### 2.1. Smaller divisor two

**Theorem 1.** Fix $a=1$. For every integer $d\ge3$, every start $n\ge0$, and every nonnegative seed for $D=\{2,d\}$, the guess agrees with $G$ at every $n+t$ with $t\ge10$. Ten is the least bound common to this family, even with seeds restricted to legal values. It is also the individual optimum for $d=3$ and $d=5$; it is not the individual optimum for every $d$.

*Proof.* Three successive hits are impossible. If $d$ is even, every odd position is clear: neither divisor divides it. If $d$ is odd, consider the parities of a putative triple of hits. For odd–even–odd, both odd positions would have to be multiples of $d$, yet differ by two. For even–odd–even, the middle is a multiple of $d$. Neither neighbor is, so each is a hit only through division by two. Their halves are consecutive and cannot both have value zero.

Four consecutive nonzero true values are therefore impossible: at each of the last three positions, the preceding value and the mex are nonzero, forcing a zero among the division followers. Nor can eight consecutive updates be clear. They include four even positions whose halves are consecutive; all four halves would have to be nonzero. Finally, a string with no adjacent $HC$ consists of a clear prefix and a hit suffix. These have lengths at most seven and two respectively, so every ten updates contain $HC$. This proves the upper bound. For $d=3$, [FN, Thm. 5] already established the four-position zero-gap fact and used the contradiction from neighboring halves. The argument above applies uniformly; it does not claim a new zero-gap phenomenon for the previously studied case.

To see sharpness, each row below lists the seed followed by ten updates. For $d=3,n=564$, the known witness of [NR, Fig. 1] yields

$$
(0,1,0,2,0,1,0,1,2,1,0),\qquad(3,0,2,0,1,0,3,0,1,2,0).
$$

For $d=5,n=46$, seeds 0 and 1 yield

$$
(0,1,0,1,0,1,0,1,2,1,0),\qquad(1,0,1,0,2,0,1,0,1,2,0).
$$

All three moves are legal at 564 for $d=3$; subtraction and halving are legal at 46 for $d=5$. In both cases the two legal seeds give different values at offset nine. The published $d=3$ witness alone rules out any common bound below ten, since convergence persists. The example $d=4$ in §3 has individual optimum five. ∎

The formal family proof uses the second witness at 46. The first witness suffices for the argument above.

### 2.2. Smaller divisor at least three

**Theorem 2.** For subtraction by one and $3\le u<d$, every nonnegative seed gives the true values from offset $4u+2$ onwards. When $u=3$, fourteen is the least common bound and is individually optimal for $d=4$.

*Proof.* Among three consecutive positive positions, each divisor divides at most one. At least one position is therefore clear. Four consecutive nonzero true values would force three consecutive hits, as in Theorem 1.

If guesses still differ at offset $4u+2$, every clear update precedes every hit, since a hit followed immediately by a clear synchronizes the guesses. One of the last three updates is clear. All of the first $4u$ updates must then be clear. They include the four multiples of $u$ with quotients $\lfloor n/u\rfloor+1,\ldots,\lfloor n/u\rfloor+4$. All four quotients would have nonzero true values, a contradiction. Agreement with the true seed yields the claim.

For (3,4), start at 795 with legal seeds 0 and 1. The first eleven updates are clear, and position 806 has no division move. Alternation of zero status gives values 1 and 0 there. Positions 807 and 808 each have a single division target, respectively 269 and 202, both with true value zero (Appendix D). The pairs become (2,1) and (1,2). The guesses thus differ at offset thirteen. Persistence excludes every smaller bound as well. ∎

Together Theorems 1 and 2 give $4u+2$ for all $2\le u<d$. We make no claim of sharpness for each pair or for every fixed smaller divisor.

## 3. What changes with the permitted moves?

**Theorem 3.** Each of the five remaining games has the exact bound in the table in §1. For all eight games the upper bound holds for arbitrary nonnegative initial vectors, even if they are not legal.

*The even-divisor case $a=1,D=\{2,4\}$.* The true initial values through heap 5 are $0,1,0,1,2,0$. Every odd $j\ge5$ is zero: a zero at odd $j$ forces $G(j+1)>0$; the next odd site has no divisions, so $G(j+2)=0$. This is the propagation in Sopena's proof for the single divisor 2 [S, Thm. 2]; adding division by four leaves this argument intact. Now $4,8$ are hits via the common zero target 2. Every $m\equiv2\pmod4$ with $m\ge10$ is a hit via its odd half. The displayed hit set begins at 4 and the successive gaps are at most four. Thus some hit lies in $(n,n+4]$ and its odd successor is clear, proving the upper bound five. At $n=4$, seeds 0 and 1 respectively give $0,1,0,1,3,0$ and $1,0,2,0,1,0$. They disagree after four updates.

*Three divisors.* For $a=1,D=\{2,3,5\}$ the absence of a reset on the next twelve updates would force a clear prefix followed by a hit suffix. Appendix A rules this out for every start by thirteen residue intervals modulo 60, including small starts. At $n=28066$, seeds 0 and 1 disagree eleven updates later. This case uses all three divisors: it is not an instance of Theorem 1.

*Two subtraction lanes.* When $a=2$, the guessed subtraction predecessor has the same parity, although true division evidence can cross parities. For both divisor sets the odd zeroes occur exactly at $1\bmod4$; they ensure reset on the odd lane by seven updates. The even lanes are different: for $D=\{2,3\}$ a hit $2\bmod8$ is followed four positions later by a clear. For $D=\{3,4\}$ there is one harder group of residue classes, where a three-position forcing lemma replaces a fixed hit. Appendix B proves the odd criterion once, gives both even-lane arguments and supplies witnesses. Counting positions across both lanes gives 14 and 18, not 7 and 9.

*Three subtraction lanes.* For $a=3,D=\{2,3\}$, a nonmultiple of three is zero precisely when odd. The two corresponding lanes reset within five lane updates. On the remaining lane a covering modulo twelve ensures that a hit is followed by a clear within eight updates; one exceptional residue requires a contradiction using both division followers. Appendix C gives the entire covering and the witness at $n=4357$. Thus all three lanes agree by the window $n+24,n+25,n+26$; they need not agree by offset 23. These arguments prove all the remaining upper and lower bounds. ∎

## 4. Verification and limits

Appendix D gives a finite replay procedure for the eight witnesses. The general bounds follow from §2 and the remaining cases from §3 and Appendices A–C. Lean 4.36.0 checks the two ranges in IMarkAll.convergence and IMarkPair.convergence. Together these corresponding mathematical statements cover the full range. No single combined Lean declaration is included. IMarkAll.exactFamily and IMarkPair.exactFamily3 certify the two common optima. All eight individual optima have formal proofs. Two original builds were independently rerun. For the other six cases independent review covered the mathematics, source and recorded outputs without a rebuild.

Equivalent results in unpublished work or under different formulations have not been excluded. In particular the 2016 student report of Choen and Gerchikov cited by [FN, ref. 2] has not been inspected. Attribution to earlier work on zero gaps and the bottleneck observation applies even where a shorter or broader proof is given here. No claims are made about arbitrary subtraction sets, arbitrary divisor sets, or convergence with *incorrect* division data.

## References

[S] É. Sopena, *i-Mark: A new subtraction division game*, Theoretical Computer Science **627** (2016), 90–101. [Preprint, esp. Theorem 2](https://arxiv.org/abs/1509.04199).

[FN] O. Friman and G. Nivasch, *Some i-Mark games*, Theoretical Computer Science **885** (2021), 116–124. [Preprint, esp. Theorem 5](https://arxiv.org/abs/2007.00721).

[NR] G. Nivasch and O. Rubinstein, *A convergence technique for the game i-Mark*, Theoretical Computer Science **1057** (2025), 115557. [DOI](https://doi.org/10.1016/j.tcs.2025.115557); [preprint, §§2–4, Figure 1 and Table 1](https://arxiv.org/html/2503.23196v1). The numerical comparisons in §1 refer specifically to Table 1 of arXiv v1.

---

# Technical appendix: complete case certificates

Throughout, C(m) means that every available exact-division follower at the positive position m has nonzero true value (including the case of no available division). A hit is its negation. Z(m) denotes a true zero except where a rescaled index is explicitly declared in C.2. All residue arguments below apply for arbitrary starts; the finite witness computations in D do not prove the universal assertions.

## A. Subtraction one, division by 2, 3 or 5

Here D(m) denotes the set of true values at available division followers, not the divisor set. The following thirteen-interval proof also specifies the grouping used in the existing Lean file.

Write Z(m) for G(m)=0 and C(m) for 0∉D(m), for m>0. The mex recurrence gives

    (1) Z(m) iff not Z(m−1) and C(m).

In particular, adjacent positions cannot both have value zero. If C(m) is false, every update at m produces a positive value. If C(m+1) is true, the next update then produces zero, irrespective of the seed. Equal guesses remain equal thereafter. If two guesses were still distinct after twelve updates, the whole interval I=[n+1,n+12] would therefore satisfy

    (2) i,j∈I and i≤j and C(j) imply C(i).

We disprove (2) for every n. This suffices, since the sequence seeded by G(n) equals G(n+t) at each offset t.

### A.1. The thirteen residue intervals

Put n=60k+r, 0≤r<60. In the table, coordinates u denote actual update positions 60k+u; the labels are also the suffixes of the Lean lemmas block0 through block12. Every listed coordinate lies in I for every r in its row. The vertical bar separates coordinates prior to an unconditionally clear odd coordinate from coordinates used afterward.

    block   r         tests: even coordinates | clear odd | later coordinates
     0       0–1       2,4,6,8       | 11 |
     1       2–3       4,6,8,10,12   | 13 |
     2       4–11      12            | 13 | 14,16
     3      12–19      20,22         | 23 |
     4      20–23      24,26         | 29 |
     5      24         26,28,30      | 31 | 32,34
     6      25–31      32,34         | 37 |
     7      32–35      36,38         | 41 |
     8      36–43      44,46         | 47 |
     9      44–45      46,48,50,52   | 53 | 54,56
    10      46–47      48,50,52      | 53 | 54,56,58
    11      48–55      56,58         | 59 |
    12      56–59      60,62         | 67 |

For readability put H_i=Z(30k+i), J_i=Z(15k+i), K_i=Z(10k+i), and C_u=C(60k+u). Each middle coordinate is coprime to 30, hence clear. By (2), each listed even coordinate 2i to its left is clear, so H_i is false. We now use only (1), divisibility by 2, 3, or 5, and the fact that adjacent zeroes are impossible.

*Blocks 3,4,6,7,8,11,12.* In each case the initial information is not H_(i−1) and not H_i, with i respectively 11,13,17,19,23,29,31. No allowed division exists at 30k+i, so (1) instead gives H_i.

*Block 0.* H₁,...,H₄ are false. At 30k+2 and 30k+4 the preceding and current values are nonzero. Their sole division options must be zero, giving J₁ and J₂, a contradiction.

*Block 1.* H₂,...,H₆ are false. At 30k+3 and 30k+4 the sole division options force K₁ and J₂ respectively. Thus K₂ and J₃ are false. These are exactly the zero indicators of the division options at 30k+6. As H₅ is false, (1) forces H₆.

*Block 2.* From not H₆ we obtain H₇ (no division at 30k+7) and then not H₈. Since 60k+14 and 60k+16 admit only division by 2, C₁₄ is false and C₁₆ true, contradicting (2).

*Block 5.* H₁₃,H₁₄,H₁₅ are false. At 30k+14 this forces J₇, so J₈ is false. Hence H₁₆ is true, and H₁₇ false. At 60k+32 and 60k+34 the sole division option is the half. Thus C₃₂ is false but C₃₄ true.

*Block 9.* H₂₃,...,H₂₆ are false. At 30k+26 this forces J₁₃, so J₁₂ is false. At 30k+24 the division options have zero indicators J₁₂ and K₈. Since H₂₃ and H₂₄ are false, K₈ must be true, making K₉ false. Now H₂₇ is true (only division by 3), and H₂₈ is false. Consequently C₅₄ is false (its half is zero), whereas C₅₆ is true (its only division option is its nonzero half).

*Block 10.* H₂₄,H₂₅,H₂₆ are false; again J₁₃ is true, hence J₁₄ false. If H₂₇ is true, then H₂₈ is false and C₅₄ false, C₅₆ true as above. If H₂₇ is false, then H₂₈ is true, since its sole division option has zero indicator J₁₄. Thus H₂₉ is false, giving C₅₆ false, C₅₈ true. Both cases contradict (2).

The thirteen ranges partition all residues modulo 60. All applications of (1) have a positive argument, even for k=0. This proves the uniform upper bound without a large-n cutoff or an assumed search certificate.

### A.2. Sharpness

At n=28066 the legal moves are subtraction and division by 2, so 0 and 1 are legal seeds. The first eight update positions 28067,...,28074 are clear. Thus zero/nonzero flips at each update, and the seed-0 trajectory is zero after the eighth update while the seed-1 trajectory is not. At each of the next three updates the unique division option has, in order, value G(5615)=2, G(14038)=0, G(9359)=0. The guessed values after updates 9, 10, and 11 are therefore (1,0), (2,1), and (1,2). Since a pair that agrees cannot subsequently separate, no uniform bound below 12 is possible. Together with A.1 this proves the twelve-step result.

## B. Subtraction two: two genuinely different even lanes

### B.1. The shared odd lane

For either divisor pair studied here, an odd $m$ satisfies $Z(m)$ precisely when $m\equiv1\pmod4$. This follows by strong induction from $G(1)=0$. When $m\equiv3\pmod4$, subtracting two reaches zero. When $m>1$ is 1 modulo 4, the subtraction follower is nonzero and the only possible division is by three; if present, its odd quotient is 3 modulo 4 and hence also nonzero. For an odd seed position $s$, let $m>s$ be the next integer congruent to 3 modulo 12. Then $m\le s+12$, its quotient by three is 1 modulo 4, and $m+2$ has no division move. This resets the odd subsequence no later than $s+14$.

### B.2. Divisors 2 and 3

**Upper bound.** Only the even subsequence remains. For its seed position $s$, take the first $m>s$ that is 2 modulo 8. Then $m\le s+8$ and $m/2$ is odd and 1 modulo 4, so $C(m)$ is false. Write $u=m+4$, which is 6 modulo 8. Its half is odd and 3 modulo 4, hence nonzero. If three divides $u$, then $u/3\equiv2\pmod8$; halving this quotient reaches an odd zero, so the quotient itself is nonzero. Thus $C(u)$ is true. Between $m$ and $u$ the even subsequence resets, by $s+12$ at the latest. Together with the odd bound $s+14$, this gives agreement at $n+14,n+15$, and from then on. Indeed the position of each parity there is its seed position plus 14. The argument uses no bound on either seed.

**Sharpness.** Take $n=2$ and admissible seeds $(0,0),(0,1)$. At the odd positions the actual guesses are:
| Position | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| First seed | 0 | 1 | 0 | 2 | 0 | 1 | 2 |
| Second seed | 1 | 0 | 1 | 0 | 1 | 0 | 1 |

The only division values needed in these updates are $G(3)=1$ and $G(5)=0$. The two rows differ at $15=n+13$. Any preceding window of two equal guesses would force equality there as well. Thus no admissible $c\le13$ is uniform. ∎

### B.3. Divisors 3 and 4

**A forcing lemma.** For each $k\ge1$, at least one of $C(48k-8),C(48k-6),C(48k)$ is false. First note that if $v\equiv4\pmod{16}$, division by four reaches an odd zero. Hence both $C(v)$ and $Z(v)$ are false.

1. We claim $\neg Z(12k-2)\Rightarrow Z(4k-2)$. At $k=1$ the antecedent is false: $G(2)=1,G(4)=2,G(6)=0$, whence $G(8)\ne0$ and $G(10)=0$. Suppose $k\ge2$. There is no division at $12k-2$, so its being nonzero forces $Z(12k-4)$. If $4k-2$ were also nonzero, $C(12k-6)$ would hold: its sole quotient is $4k-2$. There is no division at $12k-10$ or $12k-14$. Starting at the zero $12k-4$, its predecessor by two is nonzero; since that predecessor has $C$ true, the predecessor two further back must be zero. Applying this rule three times gives zeros at $12k-4,12k-8,12k-12,12k-16$. One of these four is 4 modulo 16, a contradiction.

2. We claim $Z(4k-2)\land\neg Z(16k)\Rightarrow Z(16k-2)$. Otherwise both $16k-2$ and $16k$ are nonzero, so a division follower of $16k$ must be zero. Its quarter $4k$ is nonzero, since subtraction reaches the assumed zero $4k-2$. Therefore $3\mid k$ and $Z(16k/3)$. Now $16k-8$ is nonzero by its quarter $4k-2$. The sole quotient at $16k-6$ is $16k/3-2$, which is nonzero because its successor by two, $16k/3$, is zero. Thus $Z(16k-6)$, and then $16k-4$ is nonzero. As $3\mid k$, neither three nor four divides $16k-2$; hence this latter position is zero, as required.

If all three assertions $C$ in the lemma held, their quotients under divisions by 4, 3 and 3, respectively, would show that $12k-2,16k-2,16k$ are nonzero. The two claims then force $Z(16k-2)$, a contradiction.

**Upper bound.** For an even seed position $s=48\ell+r$, the table gives first a false and then a true value of $C$ in $[s+2,s+18]$. Both position columns are offsets relative to $48\ell$; ranges in the left column contain only even residues.

| $r$ | false position | true position |
|---|---:|---:|
| 0, 2 | 4 | 10 |
| 4–18 | 20 | 22 |
| 20–34 | 36 | 38 |
| 36, 38 | at least one of 40, 42, 48 | 50 |
| 40–46 | 52 | 58 |

The fourth row is the lemma with $k=\ell+1$; every other false position is 4 modulo 16. None of the true positions is divisible by three or four. This resets the even guesses by $s+18$. The odd bound is already $s+14$. In particular both parities agree at the window $n+18,n+19$; no upper bound on either seed was used.

**Sharpness.** At $n=3$ the seeds $(0,0),(0,1)$ are admissible. The even-position guesses, using the true values $(G(2),\ldots,G(6))=(1,1,2,0,0)$, are:
| Position | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| First seed | 0 | 2 | 0 | 1 | 0 | 1 | 0 | 1 | 2 |
| Second seed | 1 | 0 | 2 | 0 | 3 | 0 | 1 | 2 | 1 |

The disagreement at $20=n+17$ excludes uniform convergence at every earlier admissible offset by persistence. ∎

## C. Subtraction three, divisors 2 and 3

A seed is a triple; all propagation of guessed values here is in steps of three. The true G itself need not decouple across the lanes.

### C.1. Residues not divisible by three
For 3∤m, G(m)=0 iff m odd. Bases G(1)=0,G(2)=1. For odd m≥4 not divisible by three, no division is available and previous m−3 is even, nonzero by induction. For even m≥4, the previous m−3 is odd zero, so mex is nonzero. In these lanes m≡2 mod4 is marked because the half is odd and not divisible by three; next same-lane m+3 is odd and clear. Every four successive updates include m≡2 mod4; synchronization within five.

### C.2. The remaining lane
Within C.2 only, let Z(h) abbreviate G(3h)=0, and mark h if the absolute position 3h is a hit. For positive h≡1,5,7,11 mod12 the ÷3 target h is odd and not a multiple of 3, hence zero. For h≡2,10 mod12, h is even nonmultiple of 3 and nonzero. Its other division target 3h/2 has h/2 odd nonmultiple of 3, so is itself marked and thus nonzero. Hence these h are clear.

Consider the eight updates h=s+1,...,s+8, s≥0. Write s=12k+r. In the list that follows, every offset is relative to 12k. For r=0 choose mark/clear offsets (1,2); r=2,3,4 choose (5,10); r=5,6 choose (7,10); r=7,8,9,10 choose (11,14); r=11 choose (13,14). Each pair is within the next eight, with mark first. Only r=1 remains. The offsets 2..9 contain the mark 5. If none of 6,8,9 is clear, all three are marked. Mark at h=12k+8 forces Z(6k+4), since its ÷3 target h is even nonmultiple of 3 and nonzero. Mark at h=12k+9 forces Z(4k+3), since h is odd and its ÷3 target h=3(4k+3) is zero. Adjacent Z values cannot both hold because subtraction by 3 is available, including the neighbors in question. Thus Z(6k+3) and Z(4k+2) are false. But these are precisely the zero indicators of the two division targets at h=12k+6 (position 3h), contradicting its mark. At least one of 6,8,9 is clear. This proves synchronization within eight updates for every start. For n,n+1,n+2, exactly eight updates lead to n+24,n+25,n+26.

### C.3. Sharpness
n=4357, legal seeds (0,0,0) and (0,0,1). Along position 4359 and its subsequent eight same-lane updates the traces are
A: 0,3,0,1,2,1,2,1,0
B: 1,0,1,3,1,3,1,3,0.

True division value lists by step (÷2 first, then ÷3 when available): [2,1],[2],[0,2],[0],[2,0],[0],[0,2],[1].
At n+23=4380, A=1 and B=3. Therefore uniform 23 is insufficient. If an earlier window of three positions had agreed, all later values would agree, so no smaller c works. Exact value 24.

## D. Exact finite witness replay

The table gives one calculation per game. Positions are absolute; in the checks, c is the claimed universal time. Each target is n+c−1. In the last three rows the merged window definition matters: a disagreement even on one lane at the target rules out every earlier complete window, by persistence. No minimality of the *starting position* is used.

| a | divisors | n | seed A | seed B | target | A / B at target |
|---:|---|---:|---|---|---:|---|
| 1 | 2,3 | 564 | 0 | 3 | 573 | 1 / 2 |
| 1 | 2,5 | 46 | 0 | 1 | 55 | 1 / 2 |
| 1 | 2,4 | 4 | 0 | 1 | 8 | 3 / 1 |
| 1 | 3,4 | 795 | 0 | 1 | 808 | 1 / 2 |
| 1 | 2,3,5 | 28066 | 0 | 1 | 28077 | 1 / 2 |
| 2 | 2,3 | 2 | (0,0) | (0,1) | 15 | 2 / 1 |
| 2 | 3,4 | 3 | (0,0) | (0,1) | 20 | 2 / 1 |
| 3 | 2,3 | 4357 | (0,0,0) | (0,0,1) | 4380 | 1 / 3 |

For a hand or independent implementation the following exact pseudocode uses only the recurrence. Bounded integer arithmetic suffices; no lookup table or solver result is imported. A singleton seed in the table is a vector of length one. The procedure is provided as a common specification, not as a claim of having run a new program for this editorial version.

    Input: a, divisor set D, start n, target b, seed vector p
    mex(L): return the smallest nonnegative integer not in L
    G[0] = 0
    for m = 1,...,b:
        L = [G[m/d] for d in D if d divides m]
        if m >= a: append G[m-a] to L
        G[m] = mex(L)
    for i = 0,...,a-1:
        m = n+i
        degree = (1 if m >= a else 0) + number of d in D with m > 0 and d dividing m
        require 0 <= p[i] <= degree
        X[m] = p[i]
    for m = n+a,...,b:
        L = [G[m/d] for d in D if d divides m]
        X[m] = mex([X[m-a]] + L)
    return X[b]

In A–C the few subsidiary true values used for a witness may equally be recovered by this recurrence. For example, the first eight clear sites in A.2 can be certified before following the last three steps, whereas in C.3 the eight division-value lists permit direct replay of both trajectories. For the first row above the trace with seed 3 is the one reported in [NR, Fig. 1]; the formal witness in IMark10 uses seeds 0 and 1 at the same start. They are compatible lower-bound certificates, not identical pairs.

## Reproducing the formal proofs

Use Lean 4.36.0 with its standard library. Save the eight Lean files in one directory. From that directory run

```sh
for f in IMark*.lean; do
  lean -j1 -DwarningAsError=true "$f" || exit 1
done
```

| Lean file | Subtraction | Divisors | Individual optimum |
|---|---:|---|---:|
| IMark10.lean | 1 | 2, 3 | 10 |
| IMarkAll.lean | 1 | 2, 5 | 10 |
| IMark5.lean | 1 | 2, 4 | 5 |
| IMarkPair.lean | 1 | 3, 4 | 14 |
| IMark.lean | 1 | 2, 3, 5 | 12 |
| IMark14.lean | 2 | 2, 3 | 14 |
| IMark18.lean | 2 | 3, 4 | 18 |
| IMark24.lean | 3 | 2, 3 | 24 |

IMarkAll.lean and IMarkPair.lean also contain the two general bounds described in Section 2. The cases independently rebuilt were IMark10.lean and IMark.lean.

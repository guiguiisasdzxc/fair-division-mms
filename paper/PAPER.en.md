# Exact Perturbation Thresholds for Maximin Share Allocations with Four Agents

Ziyuan Zhou

Correspondence guiguiisasdzxc@gmail.com

Preprint v1.2 · 30 November 2026

## Abstract

An agent's maximin share can stay constant even as the feasibility of meeting everyone's share changes. We give two instances with four agents and twelve indivisible goods whose additive valuations depend on four independent real parameters. In the main instance, each agent's maximin share is 19 throughout the legal parameter domain. A simultaneous maximin-share allocation exists exactly when some amplitude is zero, one of the two row agents has amplitude at least 1, or one of the two column agents has amplitude at least $1/2$. Two profiles with the same multiset of amplitudes can therefore have opposite feasibility outcomes. In a companion instance with maximin shares of 17, the recovery threshold is $1/2$ for every agent, and the minimum attainable fraction across parameter profiles is exactly $50/51$. We verify both continuous-parameter results in Lean 4. A separate integer enumeration locates the least integer base sum with agent-dependent recovery within the specified family of integer base tables and directed-cycle perturbations.

## 1. Introduction

Maximin share (MMS) is a benchmark for assigning indivisible goods. Each agent evaluates the outcome against what they could guarantee by partitioning the goods themselves and receiving their least valuable bundle. This benchmark belongs to the literature on combinatorial assignment. The simultaneous attainment of the individual benchmarks can fail under additive valuations (Budish, 2011; Kurokawa et al., 2016).

This note asks what happens to simultaneous attainment when agents revise their valuations while their individual benchmarks stay fixed. In the main example, giving a particular perturbation magnitude to a row agent or to a column agent can change feasibility, even though the multiset of magnitudes stays the same. The result specifies the whole feasible region, including the threshold faces.

We work within a matrix perturbation construction. The note's contributions are two explicit parameterized instances, exact feasibility criteria verified by Lean, and a finite computational classification for smaller integer base sums in this same construction.

## 2. Model and instances

Let $G=\{a,b,c,d,e,f,g,h,i,j,k,l\}$ and $N=\{1,2,3,4\}$. A complete allocation $(B_1,B_2,B_3,B_4)$ is an ordered partition of $G$. For an amplitude profile $s=(s_1,s_2,s_3,s_4)$, agent $i$'s additive valuation is

$$
v_i(S;s_i)=w(S)+s_i d_i(S),\qquad
w(S)=\sum_{g\in S} w_g,\qquad d_i(S)=\sum_{g\in S}d_{ig}.
$$

Agents 1 and 2 use the row direction $d_R$. Agents 3 and 4 use the column direction $d_C$. A profile is legal when $s_i\geq 0$ and every item value is nonnegative. The four amplitudes vary independently within the legal domain.

The maximin share of agent $i$ is

$$
\mu_i(s_i)=\max_{(B_1,B_2,B_3,B_4)}\min_{j\in N}v_i(B_j;s_i).
$$

Write $F(s)$ for the existence of an allocation with $v_i(B_i;s_i)\geq\mu_i(s_i)$ for all $i$. In the two instances considered here, all four shares equal the common row and column sum $T$. Write $V(s)=\max_{(B_i)}\min_i v_i(B_i;s_i)$ for the egalitarian welfare (maximum feasible common score) in a fixed parameter profile.

**Table 1. Base weights and directions**

| Good | a | b | c | d | e | f | g | h | i | j | k | l |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $w_g$, $T=19$ | 1 | 9 | 9 | 8 | 5 | 6 | 3 | 12 | 4 | 8 | 6 | 5 |
| $w_g$, $T=17$ | 1 | 8 | 8 | 3 | 7 | 7 | 3 | 12 | 2 | 11 | 4 | 2 |
| $d_R$ | 0 | 0 | 0 | 1 | −1 | 0 | 1 | 0 | −1 | 1 | −1 | 0 |
| $d_C$ | 1 | 1 | 1 | 0 | −1 | 0 | 0 | 0 | −1 | 0 | −1 | 0 |

The goods occupy the off-diagonal cells of a $4\times4$ matrix, in row order. Rows are $abc,def,ghi,jkl$, and columns are $dgj,ahk,bel,cfi$. Concatenated letters denote one bundle. Each row and column has base weight $T$. For $d_R$, each row has shift zero. For $d_C$, each column has shift zero. Each agent therefore has a partition into four bundles of value $T$. Since every agent's total value is $4T$, the average bounds their MMS above by $T$. Thus $\mu_i(s_i)=T$ for all agents throughout the legal domain. The negative entries in both directions are $e,i,k$. The smallest base weight on those goods gives the cap on all four amplitudes, so the domains are $[0,4]^4$ and $[0,2]^4$, respectively.

## 3. Exact feasibility at 19

**Theorem 1.** For the first base table and every $s\in[0,4]^4$,

$$
F(s)\quad\Longleftrightarrow\quad
\bigl(\exists i\in N:s_i=0\bigr)
\ \lor\ \max(s_1,s_2)\geq 1
\ \lor\ \max(s_3,s_4)\geq\tfrac12 .
$$

The profiles $(1/2,1/6,1/6,1/6)$ and $(1/6,1/6,1/2,1/6)$ give opposite answers. For the second profile, the allocation $(jkl,ghi,acd,bef)$ gives values $(19,19,19,20)$. Amplitudes alone, summarized without their assignment to agents, cannot determine feasibility on this instance.

### 3.1 Feasible faces and regions

*Proof.* Suppose one row agent has amplitude zero. Give that agent a column with shift $-1$ under $d_R$, give the other row agent the column with shift $+3$, and give the two remaining columns to the column agents. All four then receive at least 19. For a column agent with amplitude zero, the row partition gives the corresponding construction.

For a row agent whose amplitude is at least 1, give $agjk$ to that agent and $dh$ to the other row agent. Give $cel$ and $bfi$ to the column agents. The four values in this order are $18+s_i$, $20+s_j$, $19$, and $19$, where $j$ is the other row agent.

For a column agent whose amplitude is at least $1/2$, give $acd$ to that agent and $bef$ to the other column agent. Give $jkl$ and $ghi$ to the row agents. The chosen column agent receives $18+2s_i$, and the other three receive $20,19,19$, respectively. These witnesses include equality at both recovery thresholds.

### 3.2 Infeasibility in the remaining open region

Set $u_1=u_2=1$ and $u_3=u_4=1/2$. The remaining region is $0<s_i<u_i$ for all agents. A bundle $S$ can reach 19 for agent $i$ at some amplitude in $(0,u_i)$ exactly when the following predicate holds.

$$
\mathcal P_i(S)
=\big[w(S)>19\big]\ \lor\
\big[w(S)+u_i d_i(S)>19\big]\ \lor\
\big[w(S)=19\ \land\ d_i(S)=0\big].
$$

Indeed, the bundle value is affine. An endpoint strictly above 19 gives feasible amplitudes arbitrarily close to that endpoint. If both endpoints are at or below 19 and the slope is nonzero, every interior value is strictly below the larger endpoint. A constant value of 19 covers the remaining equality case. Multiplying the upper-endpoint expression by two gives an integer test.

It suffices to rule out a complete allocation in which all four bundles pass their predicates. The certificate first splits all goods between the row pair and the column pair. It then tries every binary split within each pair. A verified filter removes any outer split whose base total on either side is below 36, because on this table every passing bundle has base weight at least 18. All surviving cases fail at least one pair test. Every ordered allocation arises from these three binary splits, so this finite check establishes infeasibility throughout the open region. The outer and inner splits and their completeness are checked in Lean. See `CubePhase19.lean`. □

## 4. The 17-point companion instance

**Theorem 2.** For the second base table and every $s\in[0,2]^4$,

$$
F(s)\quad\Longleftrightarrow\quad
\min_i s_i=0\ \lor\ \max_i s_i\geq\tfrac12.
$$

More precisely, writing $m=\min_i s_i$ and $M=\max_i s_i$, the common score up to the MMS floor is

$$
\min(17,V(s))=\min\bigl(17,\max(17-m,16+2M)\bigr).
$$

*Proof.* The proof uses two finite facts about the base table. First, a bundle with base weight at most 16 has shift at most 2 for either type. Second, every allocation into four bundles of base weight 17 assigns a bundle with negative shift to at least one recipient. The finite proof checks these facts by subset and partition enumeration. The base weights sum to 68. Consequently, an arbitrary allocation either has a bundle of base weight at most 16, whose recipient receives at most $16+2M$, or all four bundles have base weight 17, and some recipient receives at most $17-m$.

For the lower bound of $17 - m$, if agent 1 has minimum amplitude, use $(ahk, dgj, bel, cfi)$. If agent 3 has minimum amplitude, use $(ghi, jkl, def, abc)$. The selected agent receives $17 - m$ and every other agent receives at least $17$.

For the other branch, if agent 1 has maximum amplitude, use $(gjl, def, ahk, bci)$. If agent 3 has maximum amplitude, use $(jkl, ghi, acf, bde)$. The selected agent receives $16 + 2M$ and every other agent receives at least $17$. Swapping recipients within a type covers agents 2 and 4 in both constructions. Together with the upper bound, this gives the score formula and the feasibility criterion. □

In particular, every profile permits a common score of at least $50/3$. If $m\leq 1/3$, the first branch gives that bound. If $m>1/3$, then $M>1/3$, and the second branch gives it. At the uniform profile $s_i=1/3$, the two branches coincide at $50/3<17$. The minimum of $V(s)/17$ over the domain is therefore $50/51$, and it is attained at that profile.

## 5. Finite search and validation

### 5.1 Construction family and search region

The census ranges over nonnegative integer base tables supported on the 12 off-diagonal cells, with all row and column sums equal to a positive integer $T$. Index rows and columns by $0,1,2,3$. A row direction adds $+1$ in column 0 for each nonzero row index and subtracts $1$ in the cell indicated by one of the two directed 3-cycles on indices $1,2,3$. A column direction is the transpose of a row direction. In Table 1, the column direction uses the transpose of the opposite row-cycle orientation. Each agent may choose either orientation. Valuations in each case range over the maximal nonnegative amplitude box determined by its base weights and selected directions.

There are 16 raw assignments of the two orientations to four agents. Swapping agents within type and reversing the nonzero indices simultaneously on both matrix axes reduce the orientation patterns to five representatives. The census tests all labelled base tables for each representative and therefore counts table–orientation cases under this reduction. For a fixed base table and orientation, the checks use interval endpoints to certify assignments on closed boxes. For the open infeasible region, the scripts use the same endpoint logic as in Section 3.2 with independent integer bit-mask enumeration. Any required box subdivision occurs at rational points where a bundle reaches $T$.

### 5.2 Scope and results

**Table 2. Enumeration by common base sum**

| Common sum $T$ | Table–orientation cases checked | Result |
|---|---:|---|
| $1$–$16$ | 1,904,080 | Every legal amplitude profile in every case admits a full MMS allocation. |
| $17$ | 727,605 | 24 cases have profiles without full MMS. All 24 obey the symmetric half-point criterion within their legal domains. |
| $18$ | 946,010 | 78 cases have profiles without full MMS. All 78 obey the same criterion. |
| $19$ | One witness case reported here | The first table in Table 1 has different recovery thresholds by type. |

Through 18, every case either always admits full MMS or obeys the same recovery criterion for all four agents within its legal domain. The witness at 19 has agent-dependent recovery, with different thresholds for row and column agents. Thus 19 is the least integer base sum with agent-dependent recovery in this family. The JavaScript scripts certify the census. The Lean files verify the two explicit tables over real-valued amplitudes.

## 6. Related work and contribution

The use of two competing row and column partitions with valuation perturbations follows a line of MMS counterexamples developed by Kurokawa, Procaccia, and Wang and refined by Feige, Sapir, and Tauber. The latter give a four-agent example with MMS 68 using perturbations along the edge of their matrix. Our tables keep the 12 off-diagonal cells and use directions with support of size six (Kurokawa et al., 2016; Feige et al., 2021, §5).

The closest structural comparison is de Haan's four-agent, twelve-good core. His two displayed partitions have the same intersection pattern as the row and column partitions here, up to relabelling. His directions have the same aggregate effect on the opposing partition, with one gain of $3s$ and three losses of $s$. The item-level directions differ. Each of his directions has support of size five, and his encoding allows exactly two equal-base partitions of the core. For each of our two tables, the integer subset-and-partition check gives eight unordered equal-base partitions. This note describes the feasibility boundaries as four amplitudes vary independently on two fixed tables. De Haan uses his core in a reduction for the complexity of deciding exact MMS existence (de Haan, 2026, §6.2 and Table 2).

Ezra and Garbuz give a $20/21$ upper bound for the universal four-agent MMS approximation factor. Schwerdtfeger proves the general four-agent $1$-out-of-$5$ ordinal guarantee and supplies its Lean formalization. The scope here is the sensitivity of simultaneous attainment to continuous perturbations in the specified family (Ezra and Garbuz, 2026, §3; Schwerdtfeger, 2026).

## 7. Reproducibility

The two files `CubePhase.lean` and `CubePhase19.lean` were checked in Lean Web and again with Lean 4.36.0 on Windows after provisioning an isolated workspace. The local check used the Mathlib release commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Each file exited with status 0. The axiom reports for the eleven audited declarations list `propext`, `Classical.choice`, and `Quot.sound`. Both independent Node scripts exited with status 0. The Windows run used shortened import paths to accommodate the system path-length limit.

The paper numbers agents 1–4. In Lean these correspond to 0–3 in `Fin 4`. In `CubePhase19.lean`, `full_mms_iff` formalizes Theorem 1. In `CubePhase.lean`, `full_mms_iff` gives Theorem 2's feasibility criterion and `joint_feasible_iff` gives its score formula through threshold feasibility for targets up to 17. The declarations `worst_floor_feasible` and `equal_thirds_iff` together certify the ratio 50/51. Both files audit `value_sum`, `item_nonnegative`, and `share_feasible_iff` for the valuation model and MMS benchmark.

Code repository [fair-division-mms](https://github.com/guiguiisasdzxc/fair-division-mms)

The companion artifact includes the proof sources, enumeration scripts, and pinned setup. See `README.md` for reproduction commands.

## 8. Discussion and limitations

The exact boundaries are for the two displayed tables. The finite search concerns four agents and twelve goods on a $4\times4$ off-diagonal matrix with equal integer base sums and the stated directed-cycle shifts. A direction for future work is to classify recovery regions for other perturbation directions or matrix supports.

## AI assistance disclosure

Generative AI was used to assist with this work.

## References

Budish, Eric. 2011. The Combinatorial Assignment Problem: Approximate Competitive Equilibrium from Equal Incomes. Journal of Political Economy 119 (6), 1061–1103. [doi:10.1086/664613](https://doi.org/10.1086/664613)

de Haan, Ronald. 2026. The Complexity of Exact MMS Allocations. ProofForum preprint [PF:2026.000014/v1](https://www.proofforum.org/abs/PF%3A2026.000014)

Ezra, Tomer, and Tamar Garbuz. 2026. Improved Impossibility Bounds for Maximin Share Allocations. [arXiv:2609.15085v2](https://arxiv.org/abs/2609.15085v2)

Feige, Uriel, Ariel Sapir, and Laliv Tauber. 2021. A Tight Negative Example for MMS Fair Allocations. [arXiv:2104.04977v2](https://arxiv.org/abs/2104.04977v2)

Kurokawa, David, Ariel D. Procaccia, and Junxing Wang. 2016. When Can the Maximin Share Guarantee Be Guaranteed? Proceedings of the AAAI Conference on Artificial Intelligence 30(1), 523–529. [doi:10.1609/aaai.v30i1.10041](https://ojs.aaai.org/index.php/AAAI/article/view/10041)

Schwerdtfeger, Christoph. 2026. 1-out-of-5 Maximin-Share Allocations Always Exist for Four Agents. [arXiv:2607.18139](https://arxiv.org/abs/2607.18139)

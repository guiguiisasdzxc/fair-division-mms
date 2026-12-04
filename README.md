# Exact MMS thresholds for four agents

The v1.2 preprint by Ziyuan Zhou is available in three languages.

| Language | Read | Edit | Source |
|---|---|---|---|
| English | [PDF](paper/PAPER.en.pdf) | [Word](paper/PAPER.en.docx) | [Markdown](paper/PAPER.en.md) |
| 中文 | [PDF](paper/PAPER.zh.pdf) | [Word](paper/PAPER.zh.docx) | [Markdown](paper/PAPER.zh.md) |
| 日本語 | [PDF](paper/PAPER.ja.pdf) | [Word](paper/PAPER.ja.docx) | [Markdown](paper/PAPER.ja.md) |

Two computer-discovered instances of fair allocation of 12 indivisible goods. In the main instance, requiring every agent to receive their maximin share (MMS) can become infeasible and then feasible again as valuations change. The recovery threshold depends on which agent's valuation changes. Lean 4 checks the exact feasibility conditions for continuous parameters.

## Main result

Each of four agents has additive valuations and an MMS of 19. The value of item `g` to agent `i` is its base weight plus `s_i` times the shift for their agent type. Each `s_i` independently ranges over `[0,4]`. Agents 1 and 2 use the row shift. Agents 3 and 4 use the column shift. This README numbers agents from 1. The Lean files number them from 0.

| Good | a | b | c | d | e | f | g | h | i | j | k | l |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Base weight | 1 | 9 | 9 | 8 | 5 | 6 | 3 | 12 | 4 | 8 | 6 | 5 |
| Row shift | 0 | 0 | 0 | 1 | −1 | 0 | 1 | 0 | −1 | 1 | −1 | 0 |
| Column shift | 1 | 1 | 1 | 0 | −1 | 0 | 0 | 0 | −1 | 0 | −1 | 0 |

An allocation giving each agent at least 19 exists exactly when one or more of these conditions hold.

- Some amplitude is zero.
- Agent 1 or 2 has amplitude at least 1.
- Agent 3 or 4 has amplitude at least 1/2.

For example, the profile `(1/2, 1/6, 1/6, 1/6)` is infeasible, while `(1/6, 1/6, 1/2, 1/6)` is feasible. Both profiles have the same multiset of amplitudes. A feasible allocation for the latter profile is `(jkl, ghi, acd, bef)`, with values `(19, 19, 19, 20)`.

The 17-point companion instance has a symmetric threshold. Full MMS holds exactly when some amplitude is zero or some amplitude is at least 1/2, for amplitudes in `[0,2]`. Its worst attainable fraction of MMS is exactly 50/51.

## Proofs and independent checks

| File | What it verifies |
|---|---|
| [CubePhase19.lean](CubePhase19.lean) | Additive nonnegative valuations, each agent's MMS of 19, and the asymmetric threshold in both directions. |
| [CubePhase.lean](CubePhase.lean) | MMS 17, the symmetric threshold, and the exact worst attainable ratio of 50/51. |
| [verify_cube_phase.js](verify_cube_phase.js) | The 17-point example and all 1,904,080 table-and-orientation cases at integer row and column sums from 1 through 16 in this construction. |
| [verify_cube_thresholds.js](verify_cube_thresholds.js) | The 19-point example and all 1,673,615 table-and-orientation cases for sums 17 and 18 in the same construction. The 24 and 78 exceptional cases, respectively, all obey the symmetric half-point threshold. |

MMS is the largest minimum bundle value an agent can guarantee when partitioning all goods into four bundles using their own valuation. In the 19-point instance, each row-type agent has a partition into four 19-point rows, and each column-type agent has a partition into four 19-point columns. Each agent values all goods at 76, which also bounds their MMS above by 19. To rule out a full allocation in the open region, Lean enumerates partitions using integer conditions on each bundle's affine value at the two endpoints of the agent's allowed interval. Direct allocations cover the zero faces and the recovery thresholds. The JavaScript checks use integer arithmetic and certify the continuous parameter regions without sampling.

The census is restricted to the off-diagonal 4-by-4 construction with equal integral row and column sums and the specified directed-cycle shifts. It identifies 19 as the first sum in that family with a threshold that differs by agent type. The project studies sensitivity within that family. The general four-agent upper bound of 20/21 is due to Ezra and Garbuz. [Section 3 of their paper](https://arxiv.org/html/2609.15085v2#S3)

## Reproduce

### Lean Web

Open [Lean Web](https://live.lean-lang.org/), select the stable Lean 4.36.0 project with Mathlib, and paste either Lean file into the editor. Check the All Messages panel. `CubePhase.lean` reports seven theorems and `CubePhase19.lean` reports four, both with only `propext`, `Classical.choice`, and `Quot.sound` in their axiom reports.

### Command line

From the repository root, with Git and [Elan](https://lean-lang.org/install/) available:

```sh
lake update
lake exe cache get
lake env lean CubePhase19.lean
lake env lean CubePhase.lean
```

[lean-toolchain](lean-toolchain) fixes Lean at 4.36.0 and [lakefile.toml](lakefile.toml) pins the commit of the matching [Mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0). The initial setup fetches Lean and Mathlib. On Windows, use a short checkout path such as C:/mms to avoid path-length failures when extracting Mathlib or opening its compiled modules. The browser route above is available without a local installation.

### Independent Node checks

With Node.js available, run these commands from the repository root. The scripts use only the Node.js standard library and exit with code 0 on success.

```sh
node verify_cube_phase.js
node verify_cube_thresholds.js
```

Look for `1904080 orientation/table cases passed`, `24 exceptional cases`, and `78 exceptional cases` in their output.

## References

- Uriel Feige, Ariel Sapir, and Laliv Tauber, [A Tight Negative Example for MMS Fair Allocations](https://arxiv.org/abs/2104.04977), 2021. Earlier matrix-based negative constructions.
- Tomer Ezra and Tamar Garbuz, [Improved Impossibility Bounds for Maximin Share Allocations](https://arxiv.org/abs/2609.15085), 2026. Section 3 gives the four-agent, eleven-good upper bound.

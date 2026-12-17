# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 29.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AnisoCalderon.eq_2_5_symbol_split` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_2_9_two_frequency` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_6_11_finrank_V0` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_6_11_q_split` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_6_12_d_formula` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_6_18_drift` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_11_christoffel_trace` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_13_7_14_gauge` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_15_exp_laplacian` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_16_to_7_5` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_17_contractions` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_19_to_7_21` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_24_trace_equation` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_25_integral` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.eq_7_31_omega_zero` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.lem_6_5_cubic_vanishes` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.prop_7_3_case1` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.prop_7_3_case3` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `AnisoCalderon.rem_6_4_rank_one` | 27 | `Classical.choice`, `Quot.sound`, `propext` |

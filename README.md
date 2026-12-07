# Unicyclic connected sets

Lean 4 formalization for the paper *Unicyclic Graphs with Given Cut Vertices and the Fewest Connected Induced Subgraphs* by Deep Bhattacharjee, Catherine Demetriades, Ushashi Bhattacharya and Priyanka Samal.

The paper proves that among unicyclic graphs with `n` vertices and `c ≥ 1` cut vertices, the number of connected induced subgraphs is smallest exactly for the broom-tadpoles `B(k; c-1; λ)` (a cycle `C_k`, a path of `c-1` vertices at one cycle vertex, `λ` leaves at the far end), with `λ` minimising an explicit strictly convex function.

## Results checked

| Statement in the paper | Lean theorem |
|---|---|
| Merging lemma, every coefficient `Δ(U) ≥ 0` for `U ≠ ∅` (Prop. 4.2, eq. (3)) | `merge_coeff_nonneg` |
| Merging lemma, constant coefficient `Δ(∅) > 0` (Prop. 4.2, eq. (3)) | `merge_const_pos` |
| Splittings (9)–(10) | `DU_split`, `D0_split` |
| Lemma 4.5 (slope in `P`) | `slope_ge`, `c1_affine`, `d0_affine` |
| Lemma 4.6 (`c₁ ≥ 0` when `P ≥ u+1`) | `c1_nonneg`, `hC_big`, `hK_big`, `hL_big` |
| Lemma 4.7 | `EU_base`, `h_alpha`, `h_gamma` |
| Lemma 4.8 | `D0_base`, `h_l`, `h_t` |
| Inequalities (6)–(8) on powers of two | `two_pow_ge_choose`, `two_pow_ge_linear`, `two_pow_ge_double`, `four_two_pow`, `two_pow_gap`, `X_ge`, `final_ineq` |
| Lemma 2.4 (moving a bundle) | `transfer` |
| Lemma 2.5 (Li–Wang concavity identity) | `concavity` |
| Lemma 5.1 (root leaf into the cycle) | `shift_identity`, `shift_pos` |
| Lemma 5.2 and Theorem 1.2 (increment, second difference, convexity, case `c = 1`) | `phi_increment`, `phi_second_difference`, `phi_convex`, `phi_increment_q0`, `phi_increment_q0_k4` |

All 50 theorems depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see `UnicyclicConnectedSets/Axioms.lean`.

## Build

```
lake exe cache get
lake build
```

Lean `v4.36.0`, Mathlib `v4.36.0`.

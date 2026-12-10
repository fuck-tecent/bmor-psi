import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.BipartiteLines
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.RudnevIncidence

open MvPolynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.BipartiteLines
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.SumProductFromRudnev

noncomputable section

/-! ### Part 1: Combinatorial subset averaging (`|P| ≤ |Planes|` → balanced `|P| = |S|`) -/

/-- For any finite set `M` with `1 ≤ n ≤ M.card` and weight `w : α → ℕ`, there is a subset
`S ⊆ M` of cardinality `n` whose average weight is at least the average weight on `M`. -/
private lemma exists_subset_card_eq_avg_ge {α : Type*} [DecidableEq α]
    (M : Finset α) (w : α → ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ M.card) :
    ∃ S ⊆ M, S.card = n ∧ n * ∑ x ∈ M, w x ≤ M.card * ∑ x ∈ S, w x := by
  classical
  have haux : ∀ d : ℕ, ∀ A : Finset α, A.card = n + d →
      ∃ S ⊆ A, S.card = n ∧ n * ∑ x ∈ A, w x ≤ A.card * ∑ x ∈ S, w x := by
    intro d
    induction d with
    | zero =>
      intro A hA
      exact ⟨A, subset_rfl, by omega, by rw [hA, add_zero]⟩
    | succ d ih =>
      intro A hA
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmA, hmin⟩ := Finset.exists_min_image A w hAne
      let A' := A.erase m
      have hA'_card : A'.card = n + d := by
        rw [Finset.card_erase_of_mem hmA, hA]; omega
      obtain ⟨S, hSA', hS_card, hS_avg⟩ := ih A' hA'_card
      refine ⟨S, hSA'.trans (Finset.erase_subset m A), hS_card, ?_⟩
      have hsum_split : ∑ x ∈ A, w x = w m + ∑ x ∈ A', w x :=
        (Finset.add_sum_erase A w hmA).symm
      have hm_le_sum : A.card * w m ≤ ∑ x ∈ A, w x := by
        calc A.card * w m = ∑ _x ∈ A, w m := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ A, w x := Finset.sum_le_sum fun x hx => hmin x hx
      have hstep : A'.card * ∑ x ∈ A, w x ≤ A.card * ∑ x ∈ A', w x := by
        rw [hA, hsum_split] at hm_le_sum
        rw [hA, hA'_card, hsum_split]
        nlinarith
      have hA'_pos : 0 < A'.card := by omega
      have hmul : A'.card * (n * ∑ x ∈ A, w x) ≤ A'.card * (A.card * ∑ x ∈ S, w x) := by
        calc A'.card * (n * ∑ x ∈ A, w x)
            = n * (A'.card * ∑ x ∈ A, w x) := by ring
          _ ≤ n * (A.card * ∑ x ∈ A', w x) := Nat.mul_le_mul_left n hstep
          _ = A.card * (n * ∑ x ∈ A', w x) := by ring
          _ ≤ A.card * (A'.card * ∑ x ∈ S, w x) := Nat.mul_le_mul_left _ hS_avg
          _ = A'.card * (A.card * ∑ x ∈ S, w x) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hA'_pos
  exact haux (M.card - n) M (by omega)

/-! ### Part 2: Plane-plane intersection cap in `(ZMod p)^3` -/

/-- Two distinct non-proportional planes in `F^3` meet in either the empty set or a single
affine line `{x0 + t • v | t ∈ F}` with `v ≠ 0`. -/
private lemma two_planes_inter_cap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Finset (F × F × F)) (k : ℕ)
    (hcap_line : ∀ x0 v : F × F × F, (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) →
      (P.filter (fun x => ∃ t : F, x = (x0.1 + t * v.1, x0.2.1 + t * v.2.1, x0.2.2 + t * v.2.2))).card ≤ k)
    (π1 π2 : F × F × F × F)
    (hn1 : π1.1 ≠ 0 ∨ π1.2.1 ≠ 0 ∨ π1.2.2.1 ≠ 0)
    (hn2 : π2.1 ≠ 0 ∨ π2.2.1 ≠ 0 ∨ π2.2.2.1 ≠ 0)
    (hnp : ¬∃ t : F, t ≠ 0 ∧ π1 = (t * π2.1, t * π2.2.1, t * π2.2.2.1, t * π2.2.2.2)) :
    (P.filter (fun x =>
      π1.1 * x.1 + π1.2.1 * x.2.1 + π1.2.2.1 * x.2.2 = π1.2.2.2 ∧
      π2.1 * x.1 + π2.2.1 * x.2.1 + π2.2.2.1 * x.2.2 = π2.2.2.2)).card ≤ k := by
  classical
  let e1 := π1.1; let f1 := π1.2.1; let g1 := π1.2.2.1; let h1 := π1.2.2.2
  let e2 := π2.1; let f2 := π2.2.1; let g2 := π2.2.2.1; let h2 := π2.2.2.2
  let v1 : F := f1 * g2 - g1 * f2
  let v2 : F := g1 * e2 - e1 * g2
  let v3 : F := e1 * f2 - f1 * e2
  let inter := P.filter (fun x =>
    e1 * x.1 + f1 * x.2.1 + g1 * x.2.2 = h1 ∧ e2 * x.1 + f2 * x.2.1 + g2 * x.2.2 = h2)
  by_cases hv : v1 = 0 ∧ v2 = 0 ∧ v3 = 0
  · -- Parallel normals → must be disjoint since π1 and π2 are not proportional!
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have hex_t : ∃ t : F, t ≠ 0 ∧ e1 = t * e2 ∧ f1 = t * f2 ∧ g1 = t * g2 := by
      have hprop : ∀ a1 a2 : F, a2 ≠ 0 →
          (e1 * a2 = a1 * e2) → (f1 * a2 = a1 * f2) → (g1 * a2 = a1 * g2) →
          ∃ t : F, t ≠ 0 ∧ e1 = t * e2 ∧ f1 = t * f2 ∧ g1 = t * g2 := by
        intro a1 a2 ha2 he hf hg
        have he' : e1 = (a1 / a2) * e2 := by field_simp [ha2]; linear_combination he
        have hf' : f1 = (a1 / a2) * f2 := by field_simp [ha2]; linear_combination hf
        have hg' : g1 = (a1 / a2) * g2 := by field_simp [ha2]; linear_combination hg
        have ht_ne : a1 / a2 ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at he' hf' hg'
          rcases hn1 with h | h | h
          · exact h he'
          · exact h hf'
          · exact h hg'
        exact ⟨a1 / a2, ht_ne, he', hf', hg'⟩
      rcases hn2 with he2 | hf2 | hg2
      · exact hprop e1 e2 he2 (by ring) (by linear_combination -hv3) (by linear_combination hv2)
      · exact hprop f1 f2 hf2 (by linear_combination hv3) (by ring) (by linear_combination -hv1)
      · exact hprop g1 g2 hg2 (by linear_combination -hv2) (by linear_combination hv1) (by ring)
    obtain ⟨t, ht_ne, he1, hf1, hg1⟩ := hex_t
    have hh_ne : h1 ≠ t * h2 := fun hh => hnp ⟨t, ht_ne, Prod.ext he1 (Prod.ext hf1 (Prod.ext hg1 hh))⟩
    have hempty : inter = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ ⟨hx1, hx2⟩
      apply hh_ne
      rw [he1, hf1, hg1] at hx1
      linear_combination -hx1 + t * hx2
    change inter.card ≤ k
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le k
  · -- Nonzero cross product v = (v1, v2, v3) ≠ 0
    have hv_ne : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 := by tauto
    by_cases hne : inter.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨_, hx0_1, hx0_2⟩ := Finset.mem_filter.mp hx0
      have hsub : inter ⊆ P.filter (fun x =>
          ∃ t : F, x = (x0.1 + t * v1, x0.2.1 + t * v2, x0.2.2 + t * v3)) := by
        intro x hx
        obtain ⟨hxP, hx1, hx2⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
        let d1 := x.1 - x0.1; let d2 := x.2.1 - x0.2.1; let d3 := x.2.2 - x0.2.2
        have hd1 : e1 * d1 + f1 * d2 + g1 * d3 = 0 := by linear_combination hx1 - hx0_1
        have hd2 : e2 * d1 + f2 * d2 + g2 * d3 = 0 := by linear_combination hx2 - hx0_2
        -- Standard Cramer identities: v1 * d2 = v2 * d1, v1 * d3 = v3 * d1, v2 * d3 = v3 * d2
        have hc12 : v1 * d2 = v2 * d1 := by
          dsimp only [v1, v2]; linear_combination g2 * hd1 - g1 * hd2
        have hc13 : v1 * d3 = v3 * d1 := by
          dsimp only [v1, v3]; linear_combination -f2 * hd1 + f1 * hd2
        have hc23 : v2 * d3 = v3 * d2 := by
          dsimp only [v2, v3]; linear_combination e2 * hd1 - e1 * hd2
        dsimp only [d1, d2, d3] at hc12 hc13 hc23
        rcases hv_ne with h | h | h
        · refine ⟨d1 / v1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · dsimp only [d1]; field_simp [h]; ring
          · dsimp only [d1]; field_simp [h]; linear_combination hc12
          · dsimp only [d1]; field_simp [h]; linear_combination hc13
        · refine ⟨d2 / v2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · dsimp only [d2]; field_simp [h]; linear_combination -hc12
          · dsimp only [d2]; field_simp [h]; ring
          · dsimp only [d2]; field_simp [h]; linear_combination hc23
        · refine ⟨d3 / v3, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · dsimp only [d3]; field_simp [h]; linear_combination -hc13
          · dsimp only [d3]; field_simp [h]; linear_combination -hc23
          · dsimp only [d3]; field_simp [h]; ring
      exact (Finset.card_le_card hsub).trans (hcap_line x0 (v1, v2, v3) hv_ne)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      change inter.card ≤ k
      rw [hne, Finset.card_empty]
      exact Nat.zero_le k

/-! ### Part 3: Generic 2-step affine position over an infinite field `K` -/

/-- Given finite points `P` and planes `Pl` over an infinite field `K` (nonzero normals,
pairwise non-proportional 4-tuples), there exist `α, β, w1, w3 ∈ K` so that the affine map
`x ↦ (x.1 + α x.2 + w1, x.2, x.3 + β x.2 + w3)` and its dual on planes put all points and
planes into de Zeeuw's general position (`a ≠ 0`, `f ≠ 0`, distinct `c/a`, distinct `h/f`). -/
private lemma exists_generic_affine {K : Type*} [Field K] [Infinite K] [DecidableEq K]
    (P : Finset (K × K × K)) (Pl : Finset (K × K × K × K))
    (hnorm : ∀ π ∈ Pl, π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0)
    (hnprop : ∀ π1 ∈ Pl, ∀ π2 ∈ Pl, π1 ≠ π2 →
      ¬∃ t : K, t ≠ 0 ∧ π1 = (t * π2.1, t * π2.2.1, t * π2.2.2.1, t * π2.2.2.2)) :
    ∃ (α β w1 w3 : K),
      let mapP (x : K × K × K) : K × K × K := (x.1 + α * x.2.1 + w1, x.2.1, x.2.2 + β * x.2.1 + w3)
      let mapPl (π : K × K × K × K) : K × K × K × K :=
        (π.1, π.2.1 - α * π.1 - β * π.2.2.1, π.2.2.1, π.2.2.2 + π.1 * w1 + π.2.2.1 * w3)
      (∀ x ∈ P, (mapP x).1 ≠ 0) ∧
      (∀ π ∈ Pl, (mapPl π).2.1 ≠ 0) ∧
      (∀ x1 ∈ P, ∀ x2 ∈ P, x1 ≠ x2 → (mapP x1).2.2 / (mapP x1).1 ≠ (mapP x2).2.2 / (mapP x2).1) ∧
      (∀ π1 ∈ Pl, ∀ π2 ∈ Pl, π1 ≠ π2 →
        (mapPl π1).2.2.2 / (mapPl π1).2.1 ≠ (mapPl π2).2.2.2 / (mapPl π2).2.1) := by
  classical
  -- Step 1: Choose (α, β) ∈ K^2 avoiding f - α e - β g = 0 and (x1.1 - x2.1) + α(x1.2 - x2.2) = 0
  let Ppairs := (P ×ˢ P).filter (fun z => z.1 ≠ z.2)
  let polyAB : MvPolynomial (Fin 2) K :=
    (∏ π ∈ Pl, (MvPolynomial.C π.2.1 - MvPolynomial.C π.1 * MvPolynomial.X 0 -
      MvPolynomial.C π.2.2.1 * MvPolynomial.X 1)) *
    (∏ z ∈ Ppairs,
      if z.1.2.1 ≠ z.2.2.1 then
        MvPolynomial.C (z.1.1 - z.2.1) + MvPolynomial.C (z.1.2.1 - z.2.2.1) * MvPolynomial.X 0
      else 1)
  have hpolyAB_ne : polyAB ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun π hπ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun z _ => ?_)
    · intro h0
      have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hv2 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_sub, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, sub_zero] at hv0 hv1 hv2
      rcases hnorm π hπ with he | hf | hg
      · exact he (by linear_combination hv0 - hv1)
      · exact hf hv0
      · exact hg (by linear_combination hv0 - hv2)
    · split_ifs with hne
      · intro h0
        have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
        have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
        simp only [map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, mul_zero, mul_one, add_zero] at hv0 hv1
        exact hne (sub_eq_zero.mp (by linear_combination hv1 - hv0))
      · exact one_ne_zero
  obtain ⟨ab, hab⟩ := exists_eval_ne_zero_mv hpolyAB_ne
  let α := ab 0
  let β := ab 1
  simp only [polyAB, map_mul, map_prod] at hab
  have hf'_ne : ∀ π ∈ Pl, π.2.1 - α * π.1 - β * π.2.2.1 ≠ 0 := by
    intro π hπ h0
    apply hab
    have h1 : ∏ q ∈ Pl, MvPolynomial.eval ab
        (MvPolynomial.C q.2.1 - MvPolynomial.C q.1 * MvPolynomial.X 0 -
          MvPolynomial.C q.2.2.1 * MvPolynomial.X 1) = 0 := by
      refine Finset.prod_eq_zero hπ ?_
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      linear_combination h0
    rw [h1, zero_mul]
  let p1 (x : K × K × K) : K × K × K := (x.1 + α * x.2.1, x.2.1, x.2.2 + β * x.2.1)
  have hp1_xz_ne : ∀ x1 ∈ P, ∀ x2 ∈ P, x1 ≠ x2 → (p1 x1).1 ≠ (p1 x2).1 ∨ (p1 x1).2.2 ≠ (p1 x2).2.2 := by
    intro x1 hx1 x2 hx2 hne
    by_cases hy : x1.2.1 = x2.2.1
    · by_contra hall
      push Not at hall
      have h1 : x1.1 = x2.1 := by dsimp only [p1] at hall; linear_combination hall.1 - α * hy
      have h3 : x1.2.2 = x2.2.2 := by dsimp only [p1] at hall; linear_combination hall.2 - β * hy
      exact hne (Prod.ext h1 (Prod.ext hy h3))
    · left
      intro heq
      apply hab
      have hmem : (x1, x2) ∈ Ppairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, hne⟩
      have h2 : ∏ z ∈ Ppairs, MvPolynomial.eval ab
          (if z.1.2.1 ≠ z.2.2.1 then
            MvPolynomial.C (z.1.1 - z.2.1) + MvPolynomial.C (z.1.2.1 - z.2.2.1) * MvPolynomial.X 0
          else 1) = 0 := by
        refine Finset.prod_eq_zero hmem ?_
        rw [if_pos hy]
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        dsimp only [p1] at heq
        linear_combination heq
      rw [h2, mul_zero]
  -- Step 2: Choose (w1, w3) ∈ K^2 avoiding all bad linear forms!
  let pl1 (π : K × K × K × K) : K × K × K × K := (π.1, π.2.1 - α * π.1 - β * π.2.2.1, π.2.2.1, π.2.2.2)
  let Plpairs := (Pl ×ˢ Pl).filter (fun z => z.1 ≠ z.2)
  let polyW : MvPolynomial (Fin 2) K :=
    (∏ x ∈ P, (MvPolynomial.C (p1 x).1 + MvPolynomial.X 0)) *
    (∏ z ∈ Ppairs,
      ((MvPolynomial.C (p1 z.1).2.2 + MvPolynomial.X 1) * (MvPolynomial.C (p1 z.2).1 + MvPolynomial.X 0) -
       (MvPolynomial.C (p1 z.2).2.2 + MvPolynomial.X 1) * (MvPolynomial.C (p1 z.1).1 + MvPolynomial.X 0))) *
    (∏ z ∈ Plpairs,
      ((MvPolynomial.C (pl1 z.1).2.2.2 + MvPolynomial.C (pl1 z.1).1 * MvPolynomial.X 0 +
          MvPolynomial.C (pl1 z.1).2.2.1 * MvPolynomial.X 1) * MvPolynomial.C (pl1 z.2).2.1 -
       (MvPolynomial.C (pl1 z.2).2.2.2 + MvPolynomial.C (pl1 z.2).1 * MvPolynomial.X 0 +
          MvPolynomial.C (pl1 z.2).2.2.1 * MvPolynomial.X 1) * MvPolynomial.C (pl1 z.1).2.1))
  have hpolyW_ne : polyW ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun x _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun z hz => ?_))
      (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
    · intro h0
      have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      simp only [map_add, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, add_zero] at hv0 hv1
      exact one_ne_zero (by linear_combination hv1 - hv0)
    · intro h0
      have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hv2 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_sub, map_mul, map_add, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hv0 hv1 hv2
      obtain ⟨hzp, hne⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hzp
      rcases hp1_xz_ne z.1 hx1 z.2 hx2 hne with h1 | h3
      · exact h1 (by linear_combination hv0 - hv2)
      · exact h3 (by linear_combination hv1 - hv0)
    · intro h0
      have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hv2 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_sub, map_mul, map_add, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at hv0 hv1 hv2
      obtain ⟨hzp, hne⟩ := Finset.mem_filter.mp hz
      obtain ⟨hπ1, hπ2⟩ := Finset.mem_product.mp hzp
      have hf1 : (pl1 z.1).2.1 ≠ 0 := hf'_ne z.1 hπ1
      have hf2 : (pl1 z.2).2.1 ≠ 0 := hf'_ne z.2 hπ2
      let t : K := (pl1 z.1).2.1 / (pl1 z.2).2.1
      have ht_ne : t ≠ 0 := div_ne_zero hf1 hf2
      have he_eq : z.1.1 = t * z.2.1 := by
        dsimp only [t, pl1] at hf2 hv1 hv0 ⊢
        field_simp [hf2]
        linear_combination hv1 - hv0
      have hg_eq : z.1.2.2.1 = t * z.2.2.2.1 := by
        dsimp only [t, pl1] at hf2 hv2 hv0 ⊢
        field_simp [hf2]
        linear_combination hv2 - hv0
      have hh_eq : z.1.2.2.2 = t * z.2.2.2.2 := by
        dsimp only [t, pl1] at hf2 hv0 ⊢
        field_simp [hf2]
        linear_combination hv0
      have hf_eq : z.1.2.1 = t * z.2.2.1 := by
        have hrel : z.1.2.1 - α * z.1.1 - β * z.1.2.2.1 =
            t * (z.2.2.1 - α * z.2.1 - β * z.2.2.2.1) := by
          dsimp only [t, pl1] at hf2 ⊢
          field_simp [hf2]
        rw [he_eq, hg_eq] at hrel
        linear_combination hrel
      exact hnprop z.1 hπ1 z.2 hπ2 hne
        ⟨t, ht_ne, Prod.ext he_eq (Prod.ext hf_eq (Prod.ext hg_eq hh_eq))⟩
  obtain ⟨w, hw⟩ := exists_eval_ne_zero_mv hpolyW_ne
  let w1 := w 0
  let w3 := w 1
  simp only [polyW, map_mul, map_prod] at hw
  refine ⟨α, β, w1, w3, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    apply hw
    have h1 : ∏ q ∈ P, MvPolynomial.eval w (MvPolynomial.C (p1 q).1 + MvPolynomial.X 0) = 0 := by
      refine Finset.prod_eq_zero hx ?_
      simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact h0
    rw [h1, zero_mul, zero_mul]
  · intro π hπ; exact hf'_ne π hπ
  · intro x1 hx1 x2 hx2 hne heq
    have ha1 : (p1 x1).1 + w1 ≠ 0 := by
      intro h0; apply hw
      have h1 : ∏ q ∈ P, MvPolynomial.eval w (MvPolynomial.C (p1 q).1 + MvPolynomial.X 0) = 0 := by
        refine Finset.prod_eq_zero hx1 ?_
        simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]; exact h0
      rw [h1, zero_mul, zero_mul]
    have ha2 : (p1 x2).1 + w1 ≠ 0 := by
      intro h0; apply hw
      have h1 : ∏ q ∈ P, MvPolynomial.eval w (MvPolynomial.C (p1 q).1 + MvPolynomial.X 0) = 0 := by
        refine Finset.prod_eq_zero hx2 ?_
        simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]; exact h0
      rw [h1, zero_mul, zero_mul]
    have hcross : ((p1 x1).2.2 + w3) * ((p1 x2).1 + w1) - ((p1 x2).2.2 + w3) * ((p1 x1).1 + w1) = 0 := by
      dsimp only [p1] at ha1 ha2 heq ⊢
      rw [div_eq_div_iff ha1 ha2] at heq
      linear_combination heq
    apply hw
    have hmem : (x1, x2) ∈ Ppairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, hne⟩
    have h2 : ∏ z ∈ Ppairs, MvPolynomial.eval w
        ((MvPolynomial.C (p1 z.1).2.2 + MvPolynomial.X 1) * (MvPolynomial.C (p1 z.2).1 + MvPolynomial.X 0) -
         (MvPolynomial.C (p1 z.2).2.2 + MvPolynomial.X 1) * (MvPolynomial.C (p1 z.1).1 + MvPolynomial.X 0)) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [map_sub, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact hcross
    rw [h2, mul_zero, zero_mul]
  · intro π1 hπ1 π2 hπ2 hne heq
    have hf1 : (pl1 π1).2.1 ≠ 0 := hf'_ne π1 hπ1
    have hf2 : (pl1 π2).2.1 ≠ 0 := hf'_ne π2 hπ2
    have hcross :
        ((pl1 π1).2.2.2 + (pl1 π1).1 * w1 + (pl1 π1).2.2.1 * w3) * (pl1 π2).2.1 -
        ((pl1 π2).2.2.2 + (pl1 π2).1 * w1 + (pl1 π2).2.2.1 * w3) * (pl1 π1).2.1 = 0 := by
      dsimp only [pl1] at hf1 hf2 heq ⊢
      rw [div_eq_div_iff hf1 hf2] at heq
      linear_combination heq
    apply hw
    have hmem : (π1, π2) ∈ Plpairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ1, hπ2⟩, hne⟩
    have h3 : ∏ z ∈ Plpairs, MvPolynomial.eval w
        ((MvPolynomial.C (pl1 z.1).2.2.2 + MvPolynomial.C (pl1 z.1).1 * MvPolynomial.X 0 +
            MvPolynomial.C (pl1 z.1).2.2.1 * MvPolynomial.X 1) * MvPolynomial.C (pl1 z.2).2.1 -
         (MvPolynomial.C (pl1 z.2).2.2.2 + MvPolynomial.C (pl1 z.2).1 * MvPolynomial.X 0 +
            MvPolynomial.C (pl1 z.2).2.2.1 * MvPolynomial.X 1) * MvPolynomial.C (pl1 z.1).2.1) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [map_sub, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact hcross
    rw [h3, mul_zero]

/-! ### Part 4: Rudnev's 3D Point-Plane Incidence Theorem (`rudnev_incidence`) -/

/-- Balanced point-plane incidence bound over `ZMod p` (`|P| = |S| = n ≤ p^2`). -/
private lemma rudnev_balanced (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (hp : 2 < p)
    (P : Finset (ZMod p × ZMod p × ZMod p))
    (S : Finset (ZMod p × ZMod p × ZMod p × ZMod p)) (n k : ℕ)
    (hPn : P.card = n) (hSn : S.card = n) (hnp : n ≤ p ^ 2)
    (hnorm : ∀ π ∈ S, π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0)
    (hnprop : ∀ π1 ∈ S, ∀ π2 ∈ S, π1 ≠ π2 →
      ¬∃ t : ZMod p, t ≠ 0 ∧ π1 = (t * π2.1, t * π2.2.1, t * π2.2.2.1, t * π2.2.2.2))
    (hcap_line : ∀ x0 v : ZMod p × ZMod p × ZMod p, (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) →
      (P.filter (fun x => ∃ t : ZMod p, x = (x0.1 + t * v.1, x0.2.1 + t * v.2.1, x0.2.2 + t * v.2.2))).card ≤ k) :
    ((P ×ˢ S).filter (fun z =>
      z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card ≤
      1000000 * (n * Nat.sqrt n + k * n) := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  haveI : CharP K p := charP_of_injective_algebraMap hι_inj p
  -- Embed P and S into K^3 and K^4
  let embP (x : ZMod p × ZMod p × ZMod p) : K × K × K := (ι x.1, ι x.2.1, ι x.2.2)
  let embPl (π : ZMod p × ZMod p × ZMod p × ZMod p) : K × K × K × K :=
    (ι π.1, ι π.2.1, ι π.2.2.1, ι π.2.2.2)
  have hembP_inj : Function.Injective embP := fun a b h => by
    simp only [embP, Prod.mk.injEq] at h
    exact Prod.ext (hι_inj h.1) (Prod.ext (hι_inj h.2.1) (hι_inj h.2.2))
  have hembPl_inj : Function.Injective embPl := fun a b h => by
    simp only [embPl, Prod.mk.injEq] at h
    exact Prod.ext (hι_inj h.1) (Prod.ext (hι_inj h.2.1) (Prod.ext (hι_inj h.2.2.1) (hι_inj h.2.2.2)))
  let PK : Finset (K × K × K) := P.image embP
  let SK : Finset (K × K × K × K) := S.image embPl
  have hnormK : ∀ π ∈ SK, π.1 ≠ 0 ∨ π.2.1 ≠ 0 ∨ π.2.2.1 ≠ 0 := by
    intro π hπ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hπ
    rcases hnorm q hq with h | h | h
    · left; intro h0; simp only [embPl] at h0; exact h (hι_inj (h0.trans (map_zero ι).symm))
    · right; left; intro h0; simp only [embPl] at h0; exact h (hι_inj (h0.trans (map_zero ι).symm))
    · right; right; intro h0; simp only [embPl] at h0; exact h (hι_inj (h0.trans (map_zero ι).symm))
  have hnpropK : ∀ π1 ∈ SK, ∀ π2 ∈ SK, π1 ≠ π2 →
      ¬∃ t : K, t ≠ 0 ∧ π1 = (t * π2.1, t * π2.2.1, t * π2.2.2.1, t * π2.2.2.2) := by
    intro π1 hπ1 π2 hπ2 hne ⟨t, ht_ne, heq⟩
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hπ1
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp hπ2
    have hq_ne : q1 ≠ q2 := fun h => hne (congrArg embPl h)
    simp only [embPl, Prod.mk.injEq] at heq
    -- Since q2 has a nonzero normal coordinate, t is in the image of ι!
    have ht_rat : ∃ t0 : ZMod p, ι t0 = t := by
      rcases hnorm q2 hq2 with h | h | h
      · refine ⟨q1.1 / q2.1, ?_⟩
        have hι2 : ι q2.1 ≠ 0 := fun h0 => h (hι_inj (by simpa using h0))
        rw [map_div₀, heq.1, mul_div_cancel_right₀ t hι2]
      · refine ⟨q1.2.1 / q2.2.1, ?_⟩
        have hι2 : ι q2.2.1 ≠ 0 := fun h0 => h (hι_inj (by simpa using h0))
        rw [map_div₀, heq.2.1, mul_div_cancel_right₀ t hι2]
      · refine ⟨q1.2.2.1 / q2.2.2.1, ?_⟩
        have hι2 : ι q2.2.2.1 ≠ 0 := fun h0 => h (hι_inj (by simpa using h0))
        rw [map_div₀, heq.2.2.1, mul_div_cancel_right₀ t hι2]
    obtain ⟨t0, rfl⟩ := ht_rat
    have ht0_ne : t0 ≠ 0 := fun h0 => ht_ne (by simp [h0])
    apply hnprop q1 hq1 q2 hq2 hq_ne
    refine ⟨t0, ht0_ne, Prod.ext (hι_inj (by simpa [map_mul] using heq.1))
      (Prod.ext (hι_inj (by simpa [map_mul] using heq.2.1))
        (Prod.ext (hι_inj (by simpa [map_mul] using heq.2.2.1))
          (hι_inj (by simpa [map_mul] using heq.2.2.2))))⟩
  obtain ⟨α, β, w1, w3, ha_ne, hf_ne, hL_dist, hM_dist⟩ :=
    exists_generic_affine PK SK hnormK hnpropK
  let mapP (x : K × K × K) : K × K × K := (x.1 + α * x.2.1 + w1, x.2.1, x.2.2 + β * x.2.1 + w3)
  let mapPl (π : K × K × K × K) : K × K × K × K :=
    (π.1, π.2.1 - α * π.1 - β * π.2.2.1, π.2.2.1, π.2.2.2 + π.1 * w1 + π.2.2.1 * w3)
  -- Pick a single projective shear parameter δ : K so that (1 + δ c)/a and (g + δ h)/f are also distinct!
  let PKpairs := (PK ×ˢ PK).filter (fun z => z.1 ≠ z.2)
  let SKpairs := (SK ×ˢ SK).filter (fun z => z.1 ≠ z.2)
  let polyDelta : Polynomial K :=
    (∏ z ∈ PKpairs,
      (Polynomial.C ((mapP z.2).1 - (mapP z.1).1) +
       Polynomial.C ((mapP z.1).2.2 * (mapP z.2).1 - (mapP z.2).2.2 * (mapP z.1).1) * Polynomial.X)) *
    (∏ z ∈ SKpairs,
      (Polynomial.C ((mapPl z.1).2.2.1 * (mapPl z.2).2.1 - (mapPl z.2).2.2.1 * (mapPl z.1).2.1) +
       Polynomial.C ((mapPl z.1).2.2.2 * (mapPl z.2).2.1 - (mapPl z.2).2.2.2 * (mapPl z.1).2.1) * Polynomial.X))
  have hpolyDelta_ne : polyDelta ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
      (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
    · intro h0
      have hc1 := congrArg (fun G : Polynomial K => G.coeff 1) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, zero_add] at hc1
      obtain ⟨hzp, hne⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hzp
      have ha1 := ha_ne z.1 hx1
      have ha2 := ha_ne z.2 hx2
      apply hL_dist z.1 hx1 z.2 hx2 hne
      rw [div_eq_div_iff ha1 ha2]
      exact sub_eq_zero.mp hc1
    · intro h0
      have hc1 := congrArg (fun G : Polynomial K => G.coeff 1) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, zero_add] at hc1
      obtain ⟨hzp, hne⟩ := Finset.mem_filter.mp hz
      obtain ⟨hπ1, hπ2⟩ := Finset.mem_product.mp hzp
      have hf1 := hf_ne z.1 hπ1
      have hf2 := hf_ne z.2 hπ2
      apply hM_dist z.1 hπ1 z.2 hπ2 hne
      rw [div_eq_div_iff hf1 hf2]
      exact sub_eq_zero.mp hc1
  obtain ⟨δ, hδ⟩ := exists_eval_ne_zero_poly hpolyDelta_ne
  simp only [polyDelta, Polynomial.eval_mul, Polynomial.eval_prod] at hδ
  have hL_u_dist : ∀ x1 ∈ PK, ∀ x2 ∈ PK, x1 ≠ x2 →
      (1 + δ * (mapP x1).2.2) / (mapP x1).1 ≠ (1 + δ * (mapP x2).2.2) / (mapP x2).1 := by
    intro x1 hx1 x2 hx2 hne heq
    have ha1 := ha_ne x1 hx1
    have ha2 := ha_ne x2 hx2
    rw [div_eq_div_iff ha1 ha2] at heq
    apply hδ
    have hmem : (x1, x2) ∈ PKpairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, hne⟩
    have h1 : ∏ z ∈ PKpairs, Polynomial.eval δ
        (Polynomial.C ((mapP z.2).1 - (mapP z.1).1) +
         Polynomial.C ((mapP z.1).2.2 * (mapP z.2).1 - (mapP z.2).2.2 * (mapP z.1).1) * Polynomial.X) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination heq
    rw [h1, zero_mul]
  have hM_v_dist : ∀ π1 ∈ SK, ∀ π2 ∈ SK, π1 ≠ π2 →
      ((mapPl π1).2.2.1 + δ * (mapPl π1).2.2.2) / (mapPl π1).2.1 ≠
        ((mapPl π2).2.2.1 + δ * (mapPl π2).2.2.2) / (mapPl π2).2.1 := by
    intro π1 hπ1 π2 hπ2 hne heq
    have hf1 := hf_ne π1 hπ1
    have hf2 := hf_ne π2 hπ2
    rw [div_eq_div_iff hf1 hf2] at heq
    apply hδ
    have hmem : (π1, π2) ∈ SKpairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ1, hπ2⟩, hne⟩
    have h2 : ∏ z ∈ SKpairs, Polynomial.eval δ
        (Polynomial.C ((mapPl z.1).2.2.1 * (mapPl z.2).2.1 - (mapPl z.2).2.2.1 * (mapPl z.1).2.1) +
         Polynomial.C ((mapPl z.1).2.2.2 * (mapPl z.2).2.1 - (mapPl z.2).2.2.2 * (mapPl z.1).2.1) * Polynomial.X) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination heq
    rw [h2, mul_zero]
  let φ (x : ZMod p × ZMod p × ZMod p) : K × K × K :=
    let q := mapP (embP x)
    (q.2.2 / q.1, (1 + δ * q.2.2) / q.1, -q.2.1 / q.1)
  let ψ (π : ZMod p × ZMod p × ZMod p × ZMod p) : K × K × K :=
    let r := mapPl (embPl π)
    (r.2.2.2 / r.2.1, (r.2.2.1 + δ * r.2.2.2) / r.2.1, r.1 / r.2.1)
  have hφ_inj : Set.InjOn φ (P : Set _) := by
    intro a ha b hb heq
    by_contra hne
    have h1 := hL_dist (embP a) (Finset.mem_image_of_mem _ ha)
      (embP b) (Finset.mem_image_of_mem _ hb) (fun h => hne (hembP_inj h))
    exact h1 (congrArg Prod.fst heq)
  have hψ_inj : Set.InjOn ψ (S : Set _) := by
    intro a ha b hb heq
    by_contra hne
    have h1 := hM_dist (embPl a) (Finset.mem_image_of_mem _ ha)
      (embPl b) (Finset.mem_image_of_mem _ hb) (fun h => hne (hembPl_inj h))
    exact h1 (congrArg Prod.fst heq)
  let L : Finset (K × K × K) := P.image φ
  let M : Finset (K × K × K) := S.image ψ
  have hL_card : L.card = n := by rw [Finset.card_image_of_injOn hφ_inj, hPn]
  have hM_card : M.card = n := by rw [Finset.card_image_of_injOn hψ_inj, hSn]
  have hhit_iff : ∀ x ∈ P, ∀ π ∈ S,
      hitXY (φ x) (ψ π) ↔
        π.1 * x.1 + π.2.1 * x.2.1 + π.2.2.1 * x.2.2 = π.2.2.2 := by
    intro x hx π hπ
    have ha : (mapP (embP x)).1 ≠ 0 := ha_ne (embP x) (Finset.mem_image_of_mem _ hx)
    have hf : (mapPl (embPl π)).2.1 ≠ 0 := hf_ne (embPl π) (Finset.mem_image_of_mem _ hπ)
    have hiff_K : hitXY (φ x) (ψ π) ↔
        ι π.1 * ι x.1 + ι π.2.1 * ι x.2.1 + ι π.2.2.1 * ι x.2.2 = ι π.2.2.2 := by
      unfold hitXY φ ψ
      dsimp only [mapP, mapPl, embP, embPl] at ha hf ⊢
      let a' : K := ι x.1 + α * ι x.2.1 + w1
      let b' : K := ι x.2.1
      let c' : K := ι x.2.2 + β * ι x.2.1 + w3
      let e' : K := ι π.1
      let f' : K := ι π.2.1 - α * ι π.1 - β * ι π.2.2.1
      let g' : K := ι π.2.2.1
      let h' : K := ι π.2.2.2 + ι π.1 * w1 + ι π.2.2.1 * w3
      change (1 + δ * c') / a' * (h' / f') + -b' / a' = (g' + δ * h') / f' * (c' / a') + e' / f' ↔ _
      have ha' : a' ≠ 0 := ha
      have hf' : f' ≠ 0 := hf
      rw [← mul_left_inj' (mul_ne_zero ha' hf')]
      have hL : ((1 + δ * c') / a' * (h' / f') + -b' / a') * (a' * f') = (1 + δ * c') * h' - b' * f' := by
        field_simp [ha', hf']
        ring
      have hR : ((g' + δ * h') / f' * (c' / a') + e' / f') * (a' * f') = (g' + δ * h') * c' + e' * a' := by
        field_simp [ha', hf']
      rw [hL, hR]
      dsimp only [a', b', c', e', f', g', h']
      constructor
      · intro h; linear_combination -h
      · intro h; linear_combination -h
    rw [hiff_K]
    constructor
    · intro h; apply hι_inj; simpa [map_add, map_mul] using h
    · intro h; have := congrArg ι h; simpa [map_add, map_mul] using this
  have hinc_eq : ((P ×ˢ S).filter (fun z =>
      z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card = incCard L M := by
    unfold incCard
    let fpair : (ZMod p × ZMod p × ZMod p) × (ZMod p × ZMod p × ZMod p × ZMod p) →
        (K × K × K) × (K × K × K) := fun z => (φ z.1, ψ z.2)
    have himg : ((P ×ˢ S).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).image fpair =
        (L ×ˢ M).filter (fun w => hitXY w.1 w.2) := by
      ext ⟨l, m⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, L, M, fpair]
      constructor
      · rintro ⟨⟨x, π⟩, ⟨⟨hx, hπ⟩, hinc⟩, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact ⟨⟨⟨x, hx, rfl⟩, ⟨π, hπ, rfl⟩⟩, (hhit_iff x hx π hπ).mpr hinc⟩
      · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨π, hπ, rfl⟩⟩, hhit⟩
        exact ⟨(x, π), ⟨⟨hx, hπ⟩, (hhit_iff x hx π hπ).mp hhit⟩, rfl⟩
    have hinj : Set.InjOn fpair (((P ×ˢ S).filter (fun z =>
        z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)) : Set _) := by
      intro z1 hz1 z2 hz2 heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hz1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hz2).1
      simp only [fpair, Prod.mk.injEq] at heq
      exact Prod.ext (hφ_inj h1.1 h2.1 heq.1) (hψ_inj h1.2 h2.2 heq.2)
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [hinc_eq]
  apply bipartite_lines_bound hp L M n k hL_card hM_card hnp
  · intro a ha b hb hne
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb
    have hx_ne : x1 ≠ x2 := fun h => hne (congrArg φ h)
    exact hL_dist (embP x1) (Finset.mem_image_of_mem _ hx1)
      (embP x2) (Finset.mem_image_of_mem _ hx2) (fun h => hx_ne (hembP_inj h))
  · intro a ha b hb hne
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp hb
    have hx_ne : x1 ≠ x2 := fun h => hne (congrArg φ h)
    exact hL_u_dist (embP x1) (Finset.mem_image_of_mem _ hx1)
      (embP x2) (Finset.mem_image_of_mem _ hx2) (fun h => hx_ne (hembP_inj h))
  · intro a ha b hb hne
    obtain ⟨π1, hπ1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨π2, hπ2, rfl⟩ := Finset.mem_image.mp hb
    have hπ_ne : π1 ≠ π2 := fun h => hne (congrArg ψ h)
    exact hM_dist (embPl π1) (Finset.mem_image_of_mem _ hπ1)
      (embPl π2) (Finset.mem_image_of_mem _ hπ2) (fun h => hπ_ne (hembPl_inj h))
  · intro a ha b hb hne
    obtain ⟨π1, hπ1, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨π2, hπ2, rfl⟩ := Finset.mem_image.mp hb
    have hπ_ne : π1 ≠ π2 := fun h => hne (congrArg ψ h)
    exact hM_v_dist (embPl π1) (Finset.mem_image_of_mem _ hπ1)
      (embPl π2) (Finset.mem_image_of_mem _ hπ2) (fun h => hπ_ne (hembPl_inj h))
  · intro m1 hm1 m2 hm2 hne
    obtain ⟨π1, hπ1, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨π2, hπ2, rfl⟩ := Finset.mem_image.mp hm2
    have hπ_ne : π1 ≠ π2 := fun h => hne (congrArg ψ h)
    let inter := P.filter (fun x =>
      π1.1 * x.1 + π1.2.1 * x.2.1 + π1.2.2.1 * x.2.2 = π1.2.2.2 ∧
      π2.1 * x.1 + π2.2.1 * x.2.1 + π2.2.2.1 * x.2.2 = π2.2.2.2)
    have himg : inter.image φ = L.filter (fun l => hitXY l (ψ π1) ∧ hitXY l (ψ π2)) := by
      ext l
      simp only [Finset.mem_image, Finset.mem_filter, inter, L]
      constructor
      · rintro ⟨x, ⟨hxP, h1, h2⟩, rfl⟩
        exact ⟨⟨x, hxP, rfl⟩, (hhit_iff x hxP π1 hπ1).mpr h1, (hhit_iff x hxP π2 hπ2).mpr h2⟩
      · rintro ⟨⟨x, hxP, rfl⟩, h1, h2⟩
        exact ⟨x, ⟨hxP, (hhit_iff x hxP π1 hπ1).mp h1, (hhit_iff x hxP π2 hπ2).mp h2⟩, rfl⟩
    rw [← himg]
    exact Finset.card_image_le.trans
      (two_planes_inter_cap P k hcap_line π1 π2 (hnorm π1 hπ1) (hnorm π2 hπ2) (hnprop π1 hπ1 π2 hπ2 hπ_ne))

/-- Rudnev's (2018) 3D point-plane incidence theorem over prime fields (`RudnevStatement`). -/
theorem rudnev_incidence : RudnevStatement := by
  refine ⟨(1000000 : ℝ), by positivity, ?_⟩
  intro p _ _ P Planes k hp hP_le_Pl hP_le_p2 hnorm hnprop hcap_line
  classical
  by_cases hP0 : P.card = 0
  · have hPe : P = ∅ := Finset.card_eq_zero.mp hP0
    subst hPe
    simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hP_pos : 1 ≤ P.card := Nat.pos_of_ne_zero hP0
    let w (π : ZMod p × ZMod p × ZMod p × ZMod p) : ℕ :=
      (P.filter (fun x => π.1 * x.1 + π.2.1 * x.2.1 + π.2.2.1 * x.2.2 = π.2.2.2)).card
    have hinc_eq_sum : ∀ A : Finset (ZMod p × ZMod p × ZMod p × ZMod p),
        ((P ×ˢ A).filter (fun z =>
          z.2.1 * z.1.1 + z.2.2.1 * z.1.2.1 + z.2.2.2.1 * z.1.2.2 = z.2.2.2.2)).card =
        ∑ π ∈ A, w π := by
      intro A
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only [w]
      rw [Finset.card_filter]
    obtain ⟨S, hS_sub, hS_card, hS_avg⟩ :=
      exists_subset_card_eq_avg_ge Planes w P.card hP_pos hP_le_Pl
    have hbal := rudnev_balanced p hp P S P.card k rfl hS_card hP_le_p2
      (fun π hπ => hnorm π (hS_sub hπ))
      (fun π1 hπ1 π2 hπ2 hne => hnprop π1 (hS_sub hπ1) π2 (hS_sub hπ2) hne)
      hcap_line
    rw [hinc_eq_sum S] at hbal
    rw [hinc_eq_sum Planes]
    have hnat_bound : ∑ π ∈ Planes, w π ≤ 1000000 * (Nat.sqrt P.card * Planes.card + k * Planes.card) := by
      have hmul : P.card * ∑ π ∈ Planes, w π ≤
          P.card * (1000000 * (Nat.sqrt P.card * Planes.card + k * Planes.card)) := by
        calc P.card * ∑ π ∈ Planes, w π
            ≤ Planes.card * ∑ π ∈ S, w π := hS_avg
          _ ≤ Planes.card * (1000000 * (P.card * Nat.sqrt P.card + k * P.card)) :=
              Nat.mul_le_mul_left _ hbal
          _ = P.card * (1000000 * (Nat.sqrt P.card * Planes.card + k * Planes.card)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hsqrt_le : (Nat.sqrt P.card : ℝ) ≤ Real.sqrt (P.card : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : (Nat.sqrt P.card) ^ 2 ≤ P.card := by simpa [sq] using Nat.sqrt_le P.card
      exact_mod_cast hsq
    have hreal_bound : ((∑ π ∈ Planes, w π : ℕ) : ℝ) ≤
        (1000000 : ℝ) * ((Nat.sqrt P.card : ℝ) * (Planes.card : ℝ) + (k : ℝ) * (Planes.card : ℝ)) := by
      exact_mod_cast hnat_bound
    have hterm_nn : (0 : ℝ) ≤ (P.card : ℝ) * (Planes.card : ℝ) / (p : ℝ) := by positivity
    have hPl_nn : (0 : ℝ) ≤ (Planes.card : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.RudnevIncidence

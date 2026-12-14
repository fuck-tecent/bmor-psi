import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.RothSource.HasseIndex
import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Proof source from Goldbach-Proofs, credited to @lapluma86, verified commit 9a27a7c92.
-- Repository revision: 7000415504280c6fe46b4a8e6153e8fc313155f2; original file lean/Conjectures/Goldbach/Roth1955RationalApproximationAlgebraicIrrationals/Wronskian.lean
-- Original SHA256: dcb1f254077165e7f74730c71367e7cec04e9f3e1e8ec789e814d38d2255dff8.
-- Adaptation: change module and namespace names only; see the repository LICENSE.


namespace Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

open scoped BigOperators

/-! ### Nonvanishing evaluation of multivariate polynomials over ℚ -/

lemma eval_finSuccEquiv_cons {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℚ)
    (x₀ : ℚ) (a' : Fin n → ℚ) :
    MvPolynomial.eval (Fin.cons x₀ a') P =
      ((MvPolynomial.finSuccEquiv ℚ n P).map (MvPolynomial.eval a')).eval x₀ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

lemma exists_eval_ne_zero_rat : ∀ {n : ℕ} (B : MvPolynomial (Fin n) ℚ),
    B ≠ 0 → ∃ a : Fin n → ℚ, MvPolynomial.eval a B ≠ 0
  | 0, B, hB => by
    refine ⟨Fin.elim0, ?_⟩
    intro hev
    apply hB
    have hconst : B = MvPolynomial.C (MvPolynomial.eval Fin.elim0 B) := by
      ext k
      have hk : k = 0 := by ext i; exact Fin.elim0 i
      subst hk
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exfalso; apply hb; ext i; exact Fin.elim0 i
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hconst, hev, map_zero]
  | n + 1, B, hB => by
    let e := MvPolynomial.finSuccEquiv ℚ n
    have heB : e B ≠ 0 := by
      intro h0
      exact hB (e.injective (by rwa [map_zero]))
    have hex_coeff : ∃ d : ℕ, (e B).coeff d ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact heB (Polynomial.ext fun d => by simp [hall d])
    obtain ⟨d, hd⟩ := hex_coeff
    obtain ⟨a', ha'⟩ := exists_eval_ne_zero_rat ((e B).coeff d) hd
    let p : Polynomial ℚ := (e B).map (MvPolynomial.eval a')
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc := congrArg (fun q : Polynomial ℚ => q.coeff d) hp0
      simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact ha' hc
    have hex_x₀ : ∃ x₀ : ℚ, p.eval x₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hsub : (Set.univ : Set ℚ) ⊆ (p.roots.toFinset : Set ℚ) := by
        intro x _
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
          Polynomial.IsRoot.def]
        exact hall x
      exact Set.infinite_univ ((p.roots.toFinset.finite_toSet).subset hsub)
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    refine ⟨Fin.cons x₀ a', ?_⟩
    rw [eval_finSuccEquiv_cons]
    exact hx₀

/-! ### Coordinate derivatives on the rational function field FractionRing (MvPolynomial (Fin n) ℚ) -/

abbrev RatMvPoly (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev RatFuncField (n : ℕ) := FractionRing (RatMvPoly n)

lemma pderiv_mul_rat {n : ℕ} (u : Fin n) (A B : RatMvPoly n) :
    MvPolynomial.pderiv u (A * B) = A * MvPolynomial.pderiv u B + MvPolynomial.pderiv u A * B := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma nonZeroDivisors_ne_zero {n : ℕ} (B : nonZeroDivisors (RatMvPoly n)) : (B : RatMvPoly n) ≠ 0 :=
  nonZeroDivisors.ne_zero B.2

lemma algebraMap_nonZeroDivisor_ne_zero {n : ℕ} (B : nonZeroDivisors (RatMvPoly n)) :
    (algebraMap (RatMvPoly n) (RatFuncField n) B.1) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (RatMvPoly n) (RatFuncField n))).mpr
    (nonZeroDivisors_ne_zero B)

/-- Coordinate derivative ∂/∂X_u extended to FractionRing (MvPolynomial (Fin n) ℚ) via the quotient rule. -/
noncomputable def fracDeriv {n : ℕ} (u : Fin n) (x : RatFuncField n) : RatFuncField n :=
  Localization.liftOn x
    (fun A B =>
      algebraMap (RatMvPoly n) (RatFuncField n)
          (B.1 * MvPolynomial.pderiv u A - A * MvPolynomial.pderiv u B.1) /
        (algebraMap (RatMvPoly n) (RatFuncField n) B.1) ^ 2)
    (by
      intro A₁ A₂ B₁ B₂ hr
      rw [Localization.r_iff_exists] at hr
      obtain ⟨c, hc⟩ := hr
      have hc0 : (c : RatMvPoly n) ≠ 0 := nonZeroDivisors_ne_zero c
      have heq : B₂.1 * A₁ = B₁.1 * A₂ := mul_left_cancel₀ hc0 hc
      have hderiv := congrArg (MvPolynomial.pderiv u) heq
      rw [pderiv_mul_rat, pderiv_mul_rat] at hderiv
      have hpoly : B₂.1 ^ 2 * (B₁.1 * MvPolynomial.pderiv u A₁ - A₁ * MvPolynomial.pderiv u B₁.1) =
          B₁.1 ^ 2 * (B₂.1 * MvPolynomial.pderiv u A₂ - A₂ * MvPolynomial.pderiv u B₂.1) := by
        calc B₂.1 ^ 2 * (B₁.1 * MvPolynomial.pderiv u A₁ - A₁ * MvPolynomial.pderiv u B₁.1)
            = B₁.1 * B₂.1 * (B₂.1 * MvPolynomial.pderiv u A₁) - B₂.1 * (B₂.1 * A₁) * MvPolynomial.pderiv u B₁.1 := by ring
          _ = B₁.1 * B₂.1 * (B₁.1 * MvPolynomial.pderiv u A₂ + MvPolynomial.pderiv u B₁.1 * A₂ -
                MvPolynomial.pderiv u B₂.1 * A₁) - B₂.1 * (B₁.1 * A₂) * MvPolynomial.pderiv u B₁.1 := by
              rw [heq]
              have hsub : B₂.1 * MvPolynomial.pderiv u A₁ =
                  B₁.1 * MvPolynomial.pderiv u A₂ + MvPolynomial.pderiv u B₁.1 * A₂ -
                    MvPolynomial.pderiv u B₂.1 * A₁ := by
                linear_combination hderiv
              rw [hsub]
          _ = B₁.1 ^ 2 * B₂.1 * MvPolynomial.pderiv u A₂ - B₁.1 * (B₂.1 * A₁) * MvPolynomial.pderiv u B₂.1 := by ring
          _ = B₁.1 ^ 2 * B₂.1 * MvPolynomial.pderiv u A₂ - B₁.1 * (B₁.1 * A₂) * MvPolynomial.pderiv u B₂.1 := by rw [heq]
          _ = B₁.1 ^ 2 * (B₂.1 * MvPolynomial.pderiv u A₂ - A₂ * MvPolynomial.pderiv u B₂.1) := by ring
      have hb1 : algebraMap (RatMvPoly n) (RatFuncField n) B₁.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₁
      have hb2 : algebraMap (RatMvPoly n) (RatFuncField n) B₂.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₂
      have hmap := congrArg (algebraMap (RatMvPoly n) (RatFuncField n)) hpoly
      simp only [map_mul, map_pow] at hmap
      rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
      simpa [mul_comm] using hmap)

lemma mk_eq_div_rat {n : ℕ} (A : RatMvPoly n) (B : nonZeroDivisors (RatMvPoly n)) :
    Localization.mk A B =
      algebraMap (RatMvPoly n) (RatFuncField n) A / algebraMap (RatMvPoly n) (RatFuncField n) B.1 := by
  have hb : algebraMap (RatMvPoly n) (RatFuncField n) B.1 ≠ 0 :=
    algebraMap_nonZeroDivisor_ne_zero B
  rw [eq_div_iff hb, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

lemma fracDeriv_mk {n : ℕ} (u : Fin n) (A : RatMvPoly n) (B : nonZeroDivisors (RatMvPoly n)) :
    fracDeriv u (Localization.mk A B) =
      algebraMap (RatMvPoly n) (RatFuncField n)
          (B.1 * MvPolynomial.pderiv u A - A * MvPolynomial.pderiv u B.1) /
        (algebraMap (RatMvPoly n) (RatFuncField n) B.1) ^ 2 := rfl

lemma fracDeriv_algebraMap {n : ℕ} (u : Fin n) (A : RatMvPoly n) :
    fracDeriv u (algebraMap (RatMvPoly n) (RatFuncField n) A) =
      algebraMap (RatMvPoly n) (RatFuncField n) (MvPolynomial.pderiv u A) := by
  have h1 : algebraMap (RatMvPoly n) (RatFuncField n) A = Localization.mk A 1 := by
    rw [Localization.mk_one_eq_algebraMap]
  rw [h1, fracDeriv_mk]
  simp

lemma fracDeriv_zero {n : ℕ} (u : Fin n) : fracDeriv u (0 : RatFuncField n) = 0 := by
  rw [← map_zero (algebraMap (RatMvPoly n) (RatFuncField n)), fracDeriv_algebraMap, map_zero, map_zero]

lemma fracDeriv_one {n : ℕ} (u : Fin n) : fracDeriv u (1 : RatFuncField n) = 0 := by
  rw [← map_one (algebraMap (RatMvPoly n) (RatFuncField n)), fracDeriv_algebraMap,
    Derivation.map_one_eq_zero, map_zero]

lemma fracDeriv_add {n : ℕ} (u : Fin n) (x y : RatFuncField n) :
    fracDeriv u (x + y) = fracDeriv u x + fracDeriv u y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨A₁, B₁⟩
      rcases q with ⟨A₂, B₂⟩
      rw [Localization.add_mk, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
      have hb1 : algebraMap (RatMvPoly n) (RatFuncField n) B₁.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₁
      have hb2 : algebraMap (RatMvPoly n) (RatFuncField n) B₂.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₂
      have hnum : (B₁ * B₂ : nonZeroDivisors (RatMvPoly n)).1 *
            MvPolynomial.pderiv u (B₁.1 * A₂ + B₂.1 * A₁) -
            (B₁.1 * A₂ + B₂.1 * A₁) * MvPolynomial.pderiv u (B₁ * B₂ : nonZeroDivisors (RatMvPoly n)).1 =
          B₂.1 ^ 2 * (B₁.1 * MvPolynomial.pderiv u A₁ - A₁ * MvPolynomial.pderiv u B₁.1) +
            B₁.1 ^ 2 * (B₂.1 * MvPolynomial.pderiv u A₂ - A₂ * MvPolynomial.pderiv u B₂.1) := by
        simp only [Submonoid.coe_mul, map_add, pderiv_mul_rat]
        ring
      dsimp only
      rw [hnum]
      simp only [Submonoid.coe_mul, map_add, map_mul, map_pow]
      field_simp [hb1, hb2]

lemma fracDeriv_mul {n : ℕ} (u : Fin n) (x y : RatFuncField n) :
    fracDeriv u (x * y) = fracDeriv u x * y + x * fracDeriv u y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨A₁, B₁⟩
      rcases q with ⟨A₂, B₂⟩
      rw [Localization.mk_mul, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
      have hb1 : algebraMap (RatMvPoly n) (RatFuncField n) B₁.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₁
      have hb2 : algebraMap (RatMvPoly n) (RatFuncField n) B₂.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B₂
      rw [mk_eq_div_rat A₁ B₁, mk_eq_div_rat A₂ B₂]
      have hnum : (B₁ * B₂ : nonZeroDivisors (RatMvPoly n)).1 * MvPolynomial.pderiv u (A₁ * A₂) -
            A₁ * A₂ * MvPolynomial.pderiv u (B₁ * B₂ : nonZeroDivisors (RatMvPoly n)).1 =
          (B₁.1 * MvPolynomial.pderiv u A₁ - A₁ * MvPolynomial.pderiv u B₁.1) * (A₂ * B₂.1) +
            (A₁ * B₁.1) * (B₂.1 * MvPolynomial.pderiv u A₂ - A₂ * MvPolynomial.pderiv u B₂.1) := by
        simp only [Submonoid.coe_mul, pderiv_mul_rat]
        ring
      dsimp only
      rw [hnum]
      simp only [Submonoid.coe_mul, map_add, map_mul]
      field_simp [hb1, hb2]

lemma fracDeriv_sum {n : ℕ} {ι : Type*} (u : Fin n) (S : Finset ι) (f : ι → RatFuncField n) :
    fracDeriv u (∑ s ∈ S, f s) = ∑ s ∈ S, fracDeriv u (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fracDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, fracDeriv_add, ih, Finset.sum_insert ha]

/-- A rational function in ℚ(X_1, ..., X_n) with all coordinate derivatives zero is a constant in ℚ. -/
lemma eq_const_of_forall_fracDeriv_eq_zero {n : ℕ} {x : RatFuncField n}
    (hx : ∀ u : Fin n, fracDeriv u x = 0) :
    ∃ c : ℚ, x = algebraMap (RatMvPoly n) (RatFuncField n) (MvPolynomial.C c) := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨A, B⟩
    have hAB : ∀ u : Fin n, B.1 * MvPolynomial.pderiv u A = A * MvPolynomial.pderiv u B.1 := by
      intro u
      have hu := hx u
      rw [fracDeriv_mk] at hu
      have hb : algebraMap (RatMvPoly n) (RatFuncField n) B.1 ≠ 0 :=
        algebraMap_nonZeroDivisor_ne_zero B
      have hnum0 : algebraMap (RatMvPoly n) (RatFuncField n)
          (B.1 * MvPolynomial.pderiv u A - A * MvPolynomial.pderiv u B.1) = 0 :=
        (div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero 2 hb)
      have hsub0 : B.1 * MvPolynomial.pderiv u A - A * MvPolynomial.pderiv u B.1 = 0 :=
        IsFractionRing.injective (RatMvPoly n) (RatFuncField n) (by rwa [map_zero])
      exact sub_eq_zero.mp hsub0
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_rat B.1 (nonZeroDivisors_ne_zero B)
    let c : ℚ := MvPolynomial.eval a A / MvPolynomial.eval a B.1
    let P : RatMvPoly n := A - MvPolynomial.C c * B.1
    have hPa : MvPolynomial.eval a P = 0 := by
      simp only [P, map_sub, map_mul, MvPolynomial.eval_C, c]
      field_simp [ha]
      ring
    have hP_ode : ∀ u : Fin n, B.1 * MvPolynomial.pderiv u P = P * MvPolynomial.pderiv u B.1 := by
      intro u
      simp only [P, map_sub, pderiv_mul_rat, MvPolynomial.pderiv_C, zero_mul, add_zero]
      have hu := hAB u
      calc B.1 * (MvPolynomial.pderiv u A - MvPolynomial.C c * MvPolynomial.pderiv u B.1)
          = B.1 * MvPolynomial.pderiv u A - MvPolynomial.C c * B.1 * MvPolynomial.pderiv u B.1 := by ring
        _ = A * MvPolynomial.pderiv u B.1 - MvPolynomial.C c * B.1 * MvPolynomial.pderiv u B.1 := by rw [hu]
        _ = (A - MvPolynomial.C c * B.1) * MvPolynomial.pderiv u B.1 := by ring
    have hvan : ∀ N : ℕ, ∀ i : Fin n → ℕ, (∑ u : Fin n, i u) ≤ N →
        MvPolynomial.eval a (hasseDeriv i P) = 0 := by
      intro N
      induction N with
      | zero =>
        intro i hi
        have hi0 : i = 0 := by
          funext u
          have hle : i u ≤ ∑ s : Fin n, i s :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          exact Nat.eq_zero_of_le_zero (hle.trans hi)
        rw [hi0, hasseDeriv_zero_index]
        exact hPa
      | succ m ih =>
        intro i hi
        by_cases hle : (∑ u : Fin n, i u) ≤ m
        · exact ih i hle
        · have hpos : 0 < ∑ u : Fin n, i u := by omega
          have hex_u : ∃ u₀ : Fin n, 0 < i u₀ := by
            by_contra hall
            push_neg at hall
            have hsum0 : ∑ u : Fin n, i u = 0 := Finset.sum_eq_zero fun u _ => Nat.eq_zero_of_le_zero (hall u)
            omega
          obtain ⟨u₀, hu₀⟩ := hex_u
          let j : Fin n → ℕ := Function.update i u₀ (i u₀ - 1)
          have hj_add : j + Pi.single u₀ 1 = i := by
            funext u
            by_cases hu : u = u₀
            · subst hu; simp only [Pi.add_apply, j, Function.update_self, Pi.single_eq_same]; omega
            · simp [j, hu, Pi.single_eq_of_ne hu]
          have hj_sum : ∑ u : Fin n, j u = m := by
            have h1 : (∑ u : Fin n, i u) = (∑ u : Fin n, j u) + 1 := by
              rw [← hj_add]
              simp only [Pi.add_apply]
              rw [Finset.sum_add_distrib]
              simp
            omega
          have hderiv_eq := congrArg (fun Q => MvPolynomial.eval a (hasseDeriv j Q)) (hP_ode u₀)
          rw [hasseDeriv_mul, hasseDeriv_mul, map_sum, map_sum] at hderiv_eq
          have hrhs0 : ∑ b ∈ degBox j, MvPolynomial.eval a
              (hasseDeriv b P * hasseDeriv (fun s => j s - b s) (MvPolynomial.pderiv u₀ B.1)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [map_mul]
            have hble : ∀ s, b s ≤ j s := mem_degBox.mp hb
            have hbsum : (∑ s : Fin n, b s) ≤ m := by
              rw [← hj_sum]
              exact Finset.sum_le_sum fun s _ => hble s
            rw [ih b hbsum, zero_mul]
          rw [hrhs0] at hderiv_eq
          have h0_mem : (0 : Fin n → ℕ) ∈ degBox j := by
            rw [mem_degBox]; intro s; exact Nat.zero_le _
          rw [Finset.sum_eq_single (0 : Fin n → ℕ)] at hderiv_eq
          · simp only [hasseDeriv_zero_index, Pi.zero_apply, Nat.sub_zero, map_mul] at hderiv_eq
            rw [← hasseDeriv_single_one, hasseDeriv_comp, hj_add, map_mul, MvPolynomial.eval_C] at hderiv_eq
            have hprod_choose : (∏ s : Fin n, (Nat.choose (j s + (Pi.single u₀ 1 : Fin n → ℕ) s) (j s) : ℚ)) =
                (i u₀ : ℚ) := by
              rw [Finset.prod_eq_single u₀]
              · simp only [Pi.single_eq_same, j, Function.update_self]
                have hnat : Nat.choose (i u₀ - 1 + 1) (i u₀ - 1) = i u₀ := by
                  rw [Nat.sub_add_cancel hu₀, Nat.choose_symm (by omega)]
                  simp [Nat.sub_sub_self hu₀]
                exact_mod_cast hnat
              · intro s _ hs; simp [Pi.single_eq_of_ne hs]
              · intro h; exact absurd (Finset.mem_univ u₀) h
            rw [hprod_choose] at hderiv_eq
            have hi_ne : (i u₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu₀)
            have hmul0 : (i u₀ : ℚ) * MvPolynomial.eval a (hasseDeriv i P) = 0 :=
              mul_left_cancel₀ ha (by rw [mul_zero]; exact hderiv_eq)
            exact mul_left_cancel₀ hi_ne (by rw [mul_zero]; exact hmul0)
          · intro b hb hb_ne
            rw [map_mul, ← hasseDeriv_single_one, hasseDeriv_comp, map_mul]
            have hble : ∀ s, b s ≤ j s := mem_degBox.mp hb
            have hb_pos : 0 < ∑ s : Fin n, b s := by
              have hex_s : ∃ s, b s ≠ 0 := by
                by_contra hall; push_neg at hall; exact hb_ne (funext hall)
              obtain ⟨s, hs⟩ := hex_s
              have hle_s : b s ≤ ∑ t : Fin n, b t :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
              omega
            have hsum_sub : (∑ s : Fin n, ((fun t : Fin n => j t - b t) + (Pi.single u₀ 1 : Fin n → ℕ)) s) ≤ m := by
              simp only [Pi.add_apply]
              rw [Finset.sum_add_distrib]
              have hsing : ∑ s : Fin n, (Pi.single u₀ 1 : Fin n → ℕ) s = 1 := by simp
              rw [hsing]
              have hsub_add : (∑ s : Fin n, (j s - b s)) + ∑ s : Fin n, b s = ∑ s : Fin n, j s := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun s _ => Nat.sub_add_cancel (hble s)
              omega
            rw [ih _ hsum_sub, mul_zero, mul_zero]
          · intro h; exact absurd h0_mem h
    have hP0 : P = 0 :=
      eq_zero_of_forall_hasseDeriv_eval_eq_zero (a := a) fun i _ => hvan _ i le_rfl
    have hA_eq : A = MvPolynomial.C c * B.1 := sub_eq_zero.mp hP0
    refine ⟨c, ?_⟩
    have hb : algebraMap (RatMvPoly n) (RatFuncField n) B.1 ≠ 0 :=
      algebraMap_nonZeroDivisor_ne_zero B
    rw [mk_eq_div_rat A B, hA_eq, map_mul, mul_div_cancel_right₀ _ hb]

/-! ### Generalized Wronskian Nonvanishing Lemma -/

/-- Set of multi-indices of total weight <= r. -/
def idxBall (n r : ℕ) : Finset (Fin n → ℕ) :=
  (degBox fun _ : Fin n => r).filter fun j => (∑ u : Fin n, j u) ≤ r

lemma mem_idxBall {n r : ℕ} {j : Fin n → ℕ} :
    j ∈ idxBall n r ↔ (∑ u : Fin n, j u) ≤ r := by
  simp only [idxBall, Finset.mem_filter, mem_degBox, and_iff_right_iff_imp]
  intro h u
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans h

lemma idxBall_mono {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : idxBall n r₁ ⊆ idxBall n r₂ := by
  intro j hj
  rw [mem_idxBall] at hj ⊢
  exact hj.trans h

lemma det_ne_zero_of_row_linearIndependent {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) (hli : LinearIndependent K (fun t : Fin k => M t)) :
    M.det ≠ 0 := by
  intro hdet0
  have hdetT : M.transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  apply hv_ne
  funext t
  have hsum : ∑ i : Fin k, v i • M i = 0 := by
    funext s
    have hs := congrFun hMv s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hs
  exact linearIndependent_iff'.mp hli Finset.univ v hsum t (Finset.mem_univ t)

/-- Generalized Wronskian nonvanishing lemma:
for k linearly independent polynomials φ_1, ..., φ_k in ℚ[X_1, ..., X_n],
there exist multi-indices j_t with |j_t| <= t such that det(∂^{j_t} φ_s) ≠ 0. -/
theorem exists_wronskian_indices {n k : ℕ} (hk : 0 < k)
    (φ : Fin k → RatMvPoly n)
    (hli : LinearIndependent ℚ φ) :
    ∃ j : Fin k → (Fin n → ℕ),
      (∀ t : Fin k, (∑ u : Fin n, j t u) ≤ t.val) ∧
      (Matrix.of fun t s : Fin k => hasseDeriv (j t) (φ s)).det ≠ 0 := by
  let vVec : (Fin n → ℕ) → (Fin k → RatFuncField n) :=
    fun j s => algebraMap (RatMvPoly n) (RatFuncField n) (hasseDeriv j (φ s))
  let V : ℕ → Submodule (RatFuncField n) (Fin k → RatFuncField n) :=
    fun r => Submodule.span (RatFuncField n) (vVec '' (idxBall n r : Set (Fin n → ℕ)))
  have hV_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → V r₁ ≤ V r₂ := fun h =>
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (idxBall_mono h)))
  have hv0_ne : vVec 0 ≠ 0 := by
    intro h0
    let s0 : Fin k := ⟨0, hk⟩
    have hs0 := congrFun h0 s0
    simp only [vVec, hasseDeriv_zero_index, Pi.zero_apply] at hs0
    have hφ0 : φ s0 = 0 := IsFractionRing.injective (RatMvPoly n) (RatFuncField n) (by rwa [map_zero])
    exact hli.ne_zero s0 hφ0
  have hV0_pos : 1 ≤ Module.finrank (RatFuncField n) (V 0) := by
    have hv0_mem : vVec 0 ∈ V 0 :=
      Submodule.subset_span ⟨0, by rw [Finset.mem_coe, mem_idxBall]; simp, rfl⟩
    have hbot : V 0 ≠ ⊥ := by
      intro hbot
      rw [hbot] at hv0_mem
      exact hv0_ne (by simpa using hv0_mem)
    have hpos : 0 < Module.finrank (RatFuncField n) (V 0) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨vVec 0, hv0_mem⟩, by simp [hv0_ne]⟩
    omega
  have hstable : ∀ r : ℕ, V (r + 1) = V r →
      ∀ (u : Fin n) (w : Fin k → RatFuncField n), w ∈ V r → (fun s => fracDeriv u (w s)) ∈ V r := by
    intro r heq u w hw
    refine Submodule.span_induction (p := fun w _ => (fun s => fracDeriv u (w s)) ∈ V r) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, hj, rfl⟩
      rw [Finset.mem_coe, mem_idxBall] at hj
      have hvec : (fun s => fracDeriv u (vVec j s)) =
          algebraMap (RatMvPoly n) (RatFuncField n) (MvPolynomial.C ((j u + 1 : ℕ) : ℚ)) •
            vVec (j + Pi.single u 1) := by
        funext s
        simp only [vVec, fracDeriv_algebraMap, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        rw [← hasseDeriv_single_one, hasseDeriv_comp, add_comm (Pi.single u 1) j]
        congr 1
        have hprod : (∏ t : Fin n, (Nat.choose ((Pi.single u 1 : Fin n → ℕ) t + j t)
            ((Pi.single u 1 : Fin n → ℕ) t) : ℚ)) = ((j u + 1 : ℕ) : ℚ) := by
          rw [Finset.prod_eq_single u]
          · simp [add_comm]
          · intro t _ ht; simp [Pi.single_eq_of_ne ht]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hprod]
      rw [hvec]
      refine Submodule.smul_mem _ _ ?_
      rw [← heq]
      refine Submodule.subset_span ⟨j + Pi.single u 1, ?_, rfl⟩
      rw [Finset.mem_coe, mem_idxBall]
      simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib]
      have hsing : ∑ t : Fin n, (Pi.single u 1 : Fin n → ℕ) t = 1 := by simp
      rw [hsing]
      omega
    · simp only [Pi.zero_apply, fracDeriv_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : (fun s => fracDeriv u ((x + y) s)) =
          (fun s => fracDeriv u (x s)) + (fun s => fracDeriv u (y s)) :=
        funext fun s => fracDeriv_add u (x s) (y s)
      rw [hadd]
      exact Submodule.add_mem _ hx hy
    · intro a x hx_mem hx
      have hsm : (fun s => fracDeriv u ((a • x) s)) =
          fracDeriv u a • x + a • (fun s => fracDeriv u (x s)) :=
        funext fun s => fracDeriv_mul u a (x s)
      rw [hsm]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx_mem) (Submodule.smul_mem _ _ hx)
  have htop_of_stable : ∀ (W : Submodule (RatFuncField n) (Fin k → RatFuncField n)),
      vVec 0 ∈ W →
      (∀ (u : Fin n) (w : Fin k → RatFuncField n), w ∈ W → (fun s => fracDeriv u (w s)) ∈ W) →
      W = ⊤ := by
    intro W hv0W hW_stab
    by_contra hW_ne
    have hfin_lt : Module.finrank (RatFuncField n) W < k := by
      have hlt := Submodule.finrank_lt hW_ne
      simpa [Module.finrank_fin_fun] using hlt
    let b := Module.finBasis (RatFuncField n) W
    let d := Module.finrank (RatFuncField n) W
    let T : (Fin k → RatFuncField n) →ₗ[RatFuncField n] (Fin d → RatFuncField n) :=
      { toFun := fun c i => ∑ s : Fin k, c s * (b i : Fin k → RatFuncField n) s
        map_add' := fun c₁ c₂ => by
          funext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hker_ne : LinearMap.ker T ≠ ⊥ := by
      intro hker0
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker0)
      simp only [Module.finrank_fin_fun] at hle
      omega
    obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hW_orth_of_ker : ∀ c : Fin k → RatFuncField n, c ∈ LinearMap.ker T →
        ∀ w ∈ W, ∑ s : Fin k, c s * w s = 0 := by
      intro c hc w hw
      have hrepr := b.sum_repr ⟨w, hw⟩
      have hw_eq : w = ∑ i : Fin d, b.repr ⟨w, hw⟩ i • (b i : Fin k → RatFuncField n) := by
        have h1 : (∑ i : Fin d, b.repr ⟨w, hw⟩ i • b i : W) = ⟨w, hw⟩ := b.sum_repr ⟨w, hw⟩
        have h2 := congrArg W.subtype h1
        rw [map_sum] at h2
        simpa using h2.symm
      calc ∑ s : Fin k, c s * w s
          = ∑ s : Fin k, c s * ∑ i : Fin d, b.repr ⟨w, hw⟩ i * (b i : Fin k → RatFuncField n) s := by
              refine Finset.sum_congr rfl fun s _ => ?_
              conv_lhs => rw [hw_eq]
              simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        _ = ∑ i : Fin d, b.repr ⟨w, hw⟩ i * ∑ s : Fin k, c s * (b i : Fin k → RatFuncField n) s := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ i : Fin d, b.repr ⟨w, hw⟩ i * 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi : T c i = 0 := congrFun (LinearMap.mem_ker.mp hc) i
              simpa [T] using congrArg (fun z => b.repr ⟨w, hw⟩ i * z) hi
        _ = 0 := by simp
    let suppCard : (Fin k → RatFuncField n) → ℕ :=
      fun c => (Finset.univ.filter fun s => c s ≠ 0).card
    have hex_orth : ∃ m : ℕ, ∃ c : Fin k → RatFuncField n,
        c ≠ 0 ∧ (∀ w ∈ W, ∑ s : Fin k, c s * w s = 0) ∧ suppCard c = m :=
      ⟨suppCard c₀, c₀, hc₀_ne, hW_orth_of_ker c₀ hc₀_mem, rfl⟩
    classical
    let m₀ := Nat.find hex_orth
    obtain ⟨c, hc_ne, hc_orth, hc_card⟩ := Nat.find_spec hex_orth
    have hex_s₀ : ∃ s₀ : Fin k, c s₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hc_ne (funext hall)
    obtain ⟨s₀, hs₀⟩ := hex_s₀
    let c' : Fin k → RatFuncField n := (c s₀)⁻¹ • c
    have hc'_s₀ : c' s₀ = 1 := by simp [c', inv_mul_cancel₀ hs₀]
    have hc'_orth : ∀ w ∈ W, ∑ s : Fin k, c' s * w s = 0 := by
      intro w hw
      have h1 : ∑ s : Fin k, c' s * w s = (c s₀)⁻¹ * ∑ s : Fin k, c s * w s := by
        simp only [c', Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      rw [h1, hc_orth w hw, mul_zero]
    have hc'_card : suppCard c' = m₀ := by
      dsimp only [m₀]
      rw [← hc_card]
      dsimp only [suppCard]
      congr 1
      ext s
      simp [c', inv_eq_zero, hs₀]
    have hc'_deriv0 : ∀ (u : Fin n) (s : Fin k), fracDeriv u (c' s) = 0 := by
      intro u
      let dc : Fin k → RatFuncField n := fun s => fracDeriv u (c' s)
      have hdc_orth : ∀ w ∈ W, ∑ s : Fin k, dc s * w s = 0 := by
        intro w hw
        have h0 := congrArg (fracDeriv u) (hc'_orth w hw)
        rw [fracDeriv_zero, fracDeriv_sum] at h0
        have hexp : ∑ s : Fin k, fracDeriv u (c' s * w s) =
            (∑ s : Fin k, dc s * w s) + ∑ s : Fin k, c' s * fracDeriv u (w s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => fracDeriv_mul u (c' s) (w s)
        rw [hexp, hc'_orth _ (hW_stab u w hw), add_zero] at h0
        exact h0
      have hdc_s₀ : dc s₀ = 0 := by simp [dc, hc'_s₀, fracDeriv_one]
      have hdc_lt : suppCard dc < m₀ := by
        rw [← hc'_card]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          intro hcs0
          exact hs (by simp [dc, hcs0, fracDeriv_zero])
        · intro hsub
          have hmem : s₀ ∈ Finset.univ.filter fun s => c' s ≠ 0 := by
            simp [hc'_s₀]
          have hmem' := hsub hmem
          simp [hdc_s₀] at hmem'
      by_contra hne
      have hdc_ne : dc ≠ 0 := fun h0 => hne (fun s => congrFun h0 s)
      exact Nat.find_min hex_orth hdc_lt ⟨dc, hdc_ne, hdc_orth, rfl⟩
    have hex_q : ∀ s : Fin k, ∃ q : ℚ, c' s = algebraMap (RatMvPoly n) (RatFuncField n) (MvPolynomial.C q) :=
      fun s => eq_const_of_forall_fracDeriv_eq_zero fun u => hc'_deriv0 u s
    choose q hq using hex_q
    have hcomb := hc'_orth (vVec 0) hv0W
    have hpoly0 : ∑ s : Fin k, q s • φ s = 0 := by
      apply IsFractionRing.injective (RatMvPoly n) (RatFuncField n)
      rw [map_zero, map_sum]
      refine Eq.trans ?_ hcomb
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hq s, ← MvPolynomial.C_mul', map_mul]
      simp [vVec, hasseDeriv_zero_index]
    have hqs₀ : q s₀ = 0 := linearIndependent_iff'.mp hli Finset.univ q hpoly0 s₀ (Finset.mem_univ s₀)
    have h10 : (1 : RatFuncField n) = 0 := by
      rw [← hc'_s₀, hq s₀, hqs₀, map_zero, map_zero]
    exact one_ne_zero h10
  have hfin_ge : ∀ r : ℕ, min k (r + 1) ≤ Module.finrank (RatFuncField n) (V r) := by
    intro r
    induction r with
    | zero =>
      have : min k 1 ≤ 1 := min_le_right k 1
      omega
    | succ r ih =>
      by_cases hfull : k ≤ Module.finrank (RatFuncField n) (V r)
      · have hle : Module.finrank (RatFuncField n) (V r) ≤ Module.finrank (RatFuncField n) (V (r + 1)) :=
          Submodule.finrank_mono (hV_mono (Nat.le_succ r))
        have : min k (r + 2) ≤ k := min_le_left k (r + 2)
        omega
      · have hne : V (r + 1) ≠ V r := by
          intro heq
          have htop : V r = ⊤ :=
            htop_of_stable (V r)
              (hV_mono (Nat.zero_le r) (Submodule.subset_span ⟨0, by rw [Finset.mem_coe, mem_idxBall]; simp, rfl⟩))
              (hstable r heq)
          have hfr : Module.finrank (RatFuncField n) (V r) = k := by
            rw [htop, finrank_top, Module.finrank_fin_fun]
          omega
        have hlt : V r < V (r + 1) := lt_of_le_of_ne (hV_mono (Nat.le_succ r)) hne.symm
        have hstep : Module.finrank (RatFuncField n) (V r) < Module.finrank (RatFuncField n) (V (r + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        omega
  have hex_prefix : ∀ m : ℕ, m ≤ k →
      ∃ j : Fin m → (Fin n → ℕ),
        (∀ t : Fin m, (∑ u : Fin n, j t u) ≤ t.val) ∧
        LinearIndependent (RatFuncField n) (fun t : Fin m => vVec (j t)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun t => Fin.elim0 t, linearIndependent_empty_type⟩
    | succ m ih =>
      intro hm
      obtain ⟨j, hj_wt, hj_li⟩ := ih (Nat.le_of_succ_le hm)
      let U : Submodule (RatFuncField n) (Fin k → RatFuncField n) :=
        Submodule.span (RatFuncField n) (Set.range fun t : Fin m => vVec (j t))
      have hU_fin : Module.finrank (RatFuncField n) U = m := by
        rw [finrank_span_eq_card hj_li, Fintype.card_fin]
      have hVm_fin : m + 1 ≤ Module.finrank (RatFuncField n) (V m) := by
        have h := hfin_ge m
        rw [min_eq_right hm] at h
        exact h
      have hnot_le : ¬ V m ≤ U := by
        intro hle
        have := Submodule.finrank_mono hle
        omega
      have hex_i₀ : ∃ i₀ ∈ idxBall n m, vVec i₀ ∉ U := by
        by_contra hall
        push_neg at hall
        apply hnot_le
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hall i (Finset.mem_coe.mp hi)
      obtain ⟨i₀, hi₀_ball, hi₀_not⟩ := hex_i₀
      let j' : Fin (m + 1) → (Fin n → ℕ) := Fin.snoc j i₀
      refine ⟨j', ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · simp only [j', Fin.snoc_last, Fin.val_last]
          exact mem_idxBall.mp hi₀_ball
        · intro t'
          simp only [j', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hj_wt t'
      · rw [linearIndependent_iff']
        intro s g hsum
        have hsplit : ∑ t ∈ s, g t • vVec (j' t) =
            (∑ t : Fin m, (if t.castSucc ∈ s then g t.castSucc else 0) • vVec (j t)) +
              (if Fin.last m ∈ s then g (Fin.last m) else 0) • vVec i₀ := by
          have h1 : ∑ t ∈ s, g t • vVec (j' t) =
              ∑ t : Fin (m + 1), (if t ∈ s then g t else 0) • vVec (j' t) := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ s) (fun t _ ht => by simp [ht])]
            refine Finset.sum_congr rfl fun t ht => by simp [ht]
          rw [h1, Fin.sum_univ_castSucc]
          simp [j']
        rw [hsplit] at hsum
        have hlast0 : (if Fin.last m ∈ s then g (Fin.last m) else 0) = 0 := by
          by_contra hne
          have hmem_U : vVec i₀ ∈ U := by
            have heq : vVec i₀ = -((if Fin.last m ∈ s then g (Fin.last m) else 0)⁻¹ •
                ∑ t : Fin m, (if t.castSucc ∈ s then g t.castSucc else 0) • vVec (j t)) := by
              have h1 : (if Fin.last m ∈ s then g (Fin.last m) else 0) • vVec i₀ =
                  -(∑ t : Fin m, (if t.castSucc ∈ s then g t.castSucc else 0) • vVec (j t)) :=
                eq_neg_of_add_eq_zero_right hsum
              have h2 := congrArg ((if Fin.last m ∈ s then g (Fin.last m) else 0)⁻¹ • ·) h1
              simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at h2
              exact h2
            rw [heq]
            refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => ?_))
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
          exact hi₀_not hmem_U
        rw [hlast0, zero_smul, add_zero] at hsum
        have hprev0 : ∀ t : Fin m, (if t.castSucc ∈ s then g t.castSucc else 0) = 0 := fun t =>
          linearIndependent_iff'.mp hj_li Finset.univ _ hsum t (Finset.mem_univ t)
        intro t
        refine Fin.lastCases ?_ ?_ t
        · intro ht; simp only [ht, ite_true] at hlast0; exact hlast0
        · intro t' ht
          have h := hprev0 t'
          simp only [ht, ite_true] at h
          exact h
  obtain ⟨j, hj_wt, hj_li⟩ := hex_prefix k le_rfl
  refine ⟨j, hj_wt, ?_⟩
  intro hdet0
  let M_L : Matrix (Fin k) (Fin k) (RatFuncField n) := Matrix.of fun t s => vVec (j t) s
  have hdetL : M_L.det = 0 := by
    have hmap : M_L = (algebraMap (RatMvPoly n) (RatFuncField n)).mapMatrix
        (Matrix.of fun t s : Fin k => hasseDeriv (j t) (φ s)) := by
      exact Matrix.ext fun t s => rfl
    rw [hmap, ← RingHom.map_det, hdet0, map_zero]
  exact det_ne_zero_of_row_linearIndependent M_L hj_li hdetL

/-- 1-variable Wronskian corollary: for k linearly independent polynomials ψ_1, ..., ψ_k in ℚ[X],
det(∂^t ψ_s)_{0 <= t, s < k} ≠ 0. -/
theorem wronskian_1d_ne_zero {k : ℕ} (hk : 0 < k)
    (ψ : Fin k → RatMvPoly 1)
    (hli : LinearIndependent ℚ ψ) :
    (Matrix.of fun t s : Fin k => hasseDeriv (fun _ => t.val) (ψ s)).det ≠ 0 := by
  obtain ⟨j, hj_wt, hdet_j⟩ := exists_wronskian_indices hk ψ hli
  let π : Fin k → Fin k := fun t => ⟨j t 0, by
    have h := hj_wt t
    simp only [Fin.sum_univ_one] at h
    omega⟩
  have hπ_inj : Function.Injective π := by
    intro t₁ t₂ heq
    by_contra hne
    apply hdet_j
    refine Matrix.det_zero_of_row_eq hne ?_
    funext s
    simp only [Matrix.of_apply]
    have hj_eq : j t₁ = j t₂ := by
      funext u
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      exact congrArg Fin.val heq
    rw [hj_eq]
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  let M : Matrix (Fin k) (Fin k) (RatMvPoly 1) :=
    Matrix.of fun t s : Fin k => hasseDeriv (fun _ => t.val) (ψ s)
  have hsub : (Matrix.of fun t s : Fin k => hasseDeriv (j t) (ψ s)) = M.submatrix e id := by
    refine Matrix.ext fun t s => ?_
    simp only [Matrix.submatrix_apply, id_eq, M, Matrix.of_apply]
    congr 1
    funext u
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    rfl
  rw [hsub, Matrix.det_permute] at hdet_j
  intro hM0
  rw [hM0, mul_zero] at hdet_j
  exact hdet_j rfl

end Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions.Roth1955

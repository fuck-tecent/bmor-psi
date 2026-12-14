import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma sum_div_eq {α : Type*} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

private lemma sum_shift_zmod {p : ℕ} [NeZero p] (a : ZMod p) (g : ZMod p → ℝ) :
    (∑ b : ZMod p, g (a + b)) = ∑ x : ZMod p, g x :=
  Equiv.sum_comp (Equiv.addLeft a) g

private lemma sum_sq_affine_zmod {p : ℕ} [Fact (Nat.Prime p)] (S : Finset (ZMod p))
    (h : ZMod p → ZMod p → ℝ) (hzero : ∀ q, ∑ x : ZMod p, h q x = 0) :
    (∑ A : ZMod p, ∑ b : ZMod p, (∑ q ∈ S, h q (A * q + b)) ^ 2) =
      (p : ℝ) * ∑ q ∈ S, ∑ x : ZMod p, (h q x) ^ 2 := by
  have hexp : ∀ A b : ZMod p,
      (∑ q ∈ S, h q (A * q + b)) ^ 2 =
        ∑ q ∈ S, ∑ q' ∈ S, h q (A * q + b) * h q' (A * q' + b) := by
    intro A b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  have hswap1 : ∀ A : ZMod p,
      (∑ b : ZMod p, ∑ q ∈ S, ∑ q' ∈ S, h q (A * q + b) * h q' (A * q' + b)) =
        ∑ q ∈ S, ∑ q' ∈ S, ∑ b : ZMod p, h q (A * q + b) * h q' (A * q' + b) := by
    intro A
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ q ∈ S, ∑ A : ZMod p, ∑ q' ∈ S, ∑ b : ZMod p, h q (A * q + b) * h q' (A * q' + b)) =
        ∑ q ∈ S, ∑ q' ∈ S, ∑ A : ZMod p, ∑ b : ZMod p, h q (A * q + b) * h q' (A * q' + b) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
  rw [hswap2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hterm : ∀ q' ∈ S,
      (∑ A : ZMod p, ∑ b : ZMod p, h q (A * q + b) * h q' (A * q' + b)) =
        if q = q' then (p : ℝ) * ∑ x : ZMod p, (h q x) ^ 2 else 0 := by
    intro q' _
    by_cases hqq : q = q'
    · subst hqq
      simp only [↓reduceIte]
      have hinner : ∀ A : ZMod p,
          (∑ b : ZMod p, h q (A * q + b) * h q (A * q + b)) = ∑ x : ZMod p, (h q x) ^ 2 := by
        intro A
        simp_rw [← sq]
        exact sum_shift_zmod (A * q) (fun x => (h q x) ^ 2)
      simp_rw [hinner]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
    · simp only [hqq, ↓reduceIte]
      have hne : q - q' ≠ 0 := sub_ne_zero.mpr hqq
      let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
        { toFun := fun z => (z.1 * q + z.2, z.1 * q' + z.2)
          invFun := fun w => ((w.1 - w.2) * (q - q')⁻¹, w.1 - ((w.1 - w.2) * (q - q')⁻¹) * q)
          left_inv := fun z => by
            ext <;> dsimp only
            · rw [show (z.1 * q + z.2) - (z.1 * q' + z.2) = z.1 * (q - q') by ring,
                mul_assoc, mul_inv_cancel₀ hne, mul_one]
            · rw [show (z.1 * q + z.2) - ((z.1 * q + z.2) - (z.1 * q' + z.2)) * (q - q')⁻¹ * q =
                z.1 * q + z.2 - z.1 * ((q - q') * (q - q')⁻¹) * q by ring,
                mul_inv_cancel₀ hne]
              ring
          right_inv := fun w => by
            ext <;> dsimp only
            · ring
            · rw [show (w.1 - w.2) * (q - q')⁻¹ * q' + (w.1 - (w.1 - w.2) * (q - q')⁻¹ * q) =
                w.1 - (w.1 - w.2) * ((q - q')⁻¹ * (q - q')) by ring,
                inv_mul_cancel₀ hne]
              ring }
      have hprod :
          (∑ A : ZMod p, ∑ b : ZMod p, h q (A * q + b) * h q' (A * q' + b)) =
            ∑ w : ZMod p × ZMod p, h q w.1 * h q' w.2 := by
        rw [← Fintype.sum_prod_type']
        exact Equiv.sum_comp e (fun w => h q w.1 * h q' w.2)
      rw [hprod, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hzero q', mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [hq, ↓reduceIte]

theorem Conjectures.Goldbach.FixedEvenAffineTwoTableConditionalVariance : (by
  classical
  exact ∀ (p : ℕ) [Fact (Nat.Prime p)] (S U V : Finset (ZMod p))
    (f : ZMod p → ZMod p → ZMod p → ℝ), U.Nonempty → V.Nonempty →
    let avg := fun (T : Finset (ZMod p)) (g : ZMod p → ℝ) =>
      (∑ z ∈ T, g z) / (T.card : ℝ)
    let E := avg Finset.univ
    let c := fun q y => E (fun x => f q x y)
    let r := fun q => E (c q)
    let m := ∑ q ∈ S, r q
    let Z := fun (A C b d : ZMod p) => ∑ q ∈ S, f q (A*q+b) (C*q+d)
    let P := fun (g : ZMod p → ZMod p → ZMod p → ZMod p → ℝ) =>
      avg U (fun A => avg V (fun C => E (fun b => E (fun d => g A C b d))))
    P Z = m ∧
      P (fun A C b d => (Z A C b d - m)^2) ≤
        (p : ℝ) / (U.card : ℝ) * (∑ q ∈ S, E (fun y => E (fun x => (f q x y - c q y)^2))) +
        (p : ℝ) / (V.card : ℝ) * (∑ q ∈ S, E (fun y => (c q y - r q)^2))) := by
  intro p _ S U V f hU hV
  dsimp only
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpne : (p : ℝ) ≠ 0 := hpR.ne'
  have hUR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hUne : (U.card : ℝ) ≠ 0 := hUR.ne'
  have hVR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hVne : (V.card : ℝ) ≠ 0 := hVR.ne'
  have hcard : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
    rw [Finset.card_univ, ZMod.card]
  have havg_const : ∀ (T : Finset (ZMod p)) (hT : (T.card : ℝ) ≠ 0) (val : ℝ),
      (∑ _z ∈ T, val) / (T.card : ℝ) = val := by
    intro T hT val
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ val hT]
  set c : ZMod p → ZMod p → ℝ := fun q y => (∑ x : ZMod p, f q x y) / (p : ℝ) with hc_def
  set r : ZMod p → ℝ := fun q => (∑ y : ZMod p, c q y) / (p : ℝ) with hr_def
  set m : ℝ := ∑ q ∈ S, r q with hm_def
  set g1 : ZMod p → ZMod p → ZMod p → ℝ := fun q x y => f q x y - c q y with hg1_def
  set g2 : ZMod p → ZMod p → ℝ := fun q y => c q y - r q with hg2_def
  have hg1_zero : ∀ q y : ZMod p, ∑ x : ZMod p, g1 q x y = 0 := by
    intro q y
    rw [hg1_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hc_def]
    field_simp
    ring
  have hg2_zero : ∀ q : ZMod p, ∑ y : ZMod p, g2 q y = 0 := by
    intro q
    rw [hg2_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hr_def]
    field_simp
    ring
  simp_rw [hcard]
  constructor
  · have hinner : ∀ A C : ZMod p,
        (∑ b : ZMod p, (∑ d : ZMod p, ∑ q ∈ S, f q (A * q + b) (C * q + d)) / (p : ℝ)) / (p : ℝ) = m := by
      intro A C
      rw [← sum_div_eq, div_div]
      have h1 :
          (∑ b : ZMod p, ∑ d : ZMod p, ∑ q ∈ S, f q (A * q + b) (C * q + d)) =
            ∑ q ∈ S, ∑ y : ZMod p, ∑ x : ZMod p, f q x y := by
        have hsw : ∀ b : ZMod p,
            (∑ d : ZMod p, ∑ q ∈ S, f q (A * q + b) (C * q + d)) =
              ∑ q ∈ S, ∑ d : ZMod p, f q (A * q + b) (C * q + d) := fun _ => Finset.sum_comm
        simp_rw [hsw]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        calc
          (∑ d : ZMod p, ∑ b : ZMod p, f q (A * q + b) (C * q + d))
              = ∑ d : ZMod p, ∑ x : ZMod p, f q x (C * q + d) := by
                refine Finset.sum_congr rfl fun d _ => sum_shift_zmod (A * q) (fun x => f q x (C * q + d))
          _ = ∑ y : ZMod p, ∑ x : ZMod p, f q x y :=
                sum_shift_zmod (C * q) (fun y => ∑ x : ZMod p, f q x y)
      rw [h1, hm_def]
      have hm_eq : m = (∑ q ∈ S, ∑ y : ZMod p, ∑ x : ZMod p, f q x y) / ((p : ℝ) * (p : ℝ)) := by
        rw [hm_def]
        simp_rw [hr_def, hc_def, ← sum_div_eq, div_div]
      rw [← hm_def, hm_eq]
    simp_rw [hinner, havg_const V hVne m, havg_const U hUne m]
    rfl
  · set X1 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
      fun A C b d => ∑ q ∈ S, g1 q (A * q + b) (C * q + d) with hX1_def
    set X2 : ZMod p → ZMod p → ℝ :=
      fun C d => ∑ q ∈ S, g2 q (C * q + d) with hX2_def
    have hsplit : ∀ A C b d : ZMod p,
        (∑ q ∈ S, f q (A * q + b) (C * q + d)) - m = X1 A C b d + X2 C d := by
      intro A C b d
      rw [hm_def, hX1_def, hX2_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hg1_def, hg2_def]
      ring
    have hsq_b : ∀ A C d : ZMod p,
        (∑ b : ZMod p, ((∑ q ∈ S, f q (A * q + b) (C * q + d)) - m) ^ 2) =
          (∑ b : ZMod p, (X1 A C b d) ^ 2) + (p : ℝ) * (X2 C d) ^ 2 := by
      intro A C d
      have h1 : ∀ b : ZMod p,
          ((∑ q ∈ S, f q (A * q + b) (C * q + d)) - m) ^ 2 =
            (X1 A C b d) ^ 2 + (X2 C d) ^ 2 + 2 * X2 C d * X1 A C b d := by
        intro b
        rw [hsplit]
        ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      have hcross : ∑ b : ZMod p, 2 * X2 C d * X1 A C b d = 0 := by
        rw [← Finset.mul_sum, hX1_def, Finset.sum_comm]
        have hz : ∀ q ∈ S, ∑ b : ZMod p, g1 q (A * q + b) (C * q + d) = 0 := by
          intro q _
          rw [sum_shift_zmod (A * q) (fun x => g1 q x (C * q + d))]
          exact hg1_zero q (C * q + d)
        rw [Finset.sum_eq_zero hz, mul_zero]
      rw [hcross, add_zero]
    have hLHS_eq :
        (∑ A ∈ U, (∑ C ∈ V, (∑ b : ZMod p, (∑ d : ZMod p,
          ((∑ q ∈ S, f q (A * q + b) (C * q + d)) - m) ^ 2) / (p : ℝ)) / (p : ℝ)) / (V.card : ℝ)) / (U.card : ℝ) =
        (∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2) / ((U.card : ℝ) * (V.card : ℝ) * (p : ℝ) * (p : ℝ)) +
        (∑ C ∈ V, ∑ d : ZMod p, (X2 C d) ^ 2) / ((V.card : ℝ) * (p : ℝ)) := by
      have hbd : ∀ A C : ZMod p,
          (∑ b : ZMod p, (∑ d : ZMod p, ((∑ q ∈ S, f q (A * q + b) (C * q + d)) - m) ^ 2) / (p : ℝ)) / (p : ℝ) =
            ((∑ d : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2) + (p : ℝ) * ∑ d : ZMod p, (X2 C d) ^ 2) / ((p : ℝ) * (p : ℝ)) := by
        intro A C
        rw [← sum_div_eq, div_div, Finset.sum_comm]
        simp_rw [hsq_b]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hbd]
      have hV_step : ∀ A : ZMod p,
          (∑ C ∈ V, ((∑ d : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2) +
            (p : ℝ) * ∑ d : ZMod p, (X2 C d) ^ 2) / ((p : ℝ) * (p : ℝ))) / (V.card : ℝ) =
          (∑ C ∈ V, ∑ d : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2) / ((V.card : ℝ) * (p : ℝ) * (p : ℝ)) +
          (∑ C ∈ V, ∑ d : ZMod p, (X2 C d) ^ 2) / ((V.card : ℝ) * (p : ℝ)) := by
        intro A
        rw [← sum_div_eq, Finset.sum_add_distrib, ← Finset.mul_sum, div_div]
        field_simp
      simp_rw [hV_step]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
      have hswapA :
          (∑ A ∈ U, (∑ C ∈ V, ∑ d : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2) / ((V.card : ℝ) * (p : ℝ) * (p : ℝ))) / (U.card : ℝ) =
            (∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2) / ((U.card : ℝ) * (V.card : ℝ) * (p : ℝ) * (p : ℝ)) := by
        rw [← sum_div_eq, div_div]
        have hsw :
            (∑ A ∈ U, ∑ C ∈ V, ∑ d : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2) =
              ∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]
        rw [hsw]
        ring
      rw [hswapA, mul_div_cancel_left₀ _ hUne]
    rw [hLHS_eq]
    have hbound1 :
        (∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2) /
          ((U.card : ℝ) * (V.card : ℝ) * (p : ℝ) * (p : ℝ)) ≤
        (p : ℝ) / (U.card : ℝ) *
          (∑ q ∈ S, (∑ y : ZMod p, (∑ x : ZMod p, (f q x y - c q y) ^ 2) / (p : ℝ)) / (p : ℝ)) := by
      have hnum :
          (∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2) ≤
            (V.card : ℝ) * (p : ℝ) * ∑ q ∈ S, ∑ y : ZMod p, ∑ x : ZMod p, (g1 q x y) ^ 2 := by
        calc
          (∑ C ∈ V, ∑ d : ZMod p, ∑ A ∈ U, ∑ b : ZMod p, (X1 A C b d) ^ 2)
              ≤ ∑ C ∈ V, ∑ d : ZMod p, ∑ A : ZMod p, ∑ b : ZMod p, (X1 A C b d) ^ 2 := by
                refine Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun d _ => ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = ∑ C ∈ V, ∑ d : ZMod p, (p : ℝ) * ∑ q ∈ S, ∑ x : ZMod p, (g1 q x (C * q + d)) ^ 2 := by
                refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun d _ => ?_
                exact sum_sq_affine_zmod S (fun q x => g1 q x (C * q + d)) (fun q => hg1_zero q (C * q + d))
          _ = ∑ C ∈ V, (p : ℝ) * ∑ q ∈ S, ∑ y : ZMod p, ∑ x : ZMod p, (g1 q x y) ^ 2 := by
                refine Finset.sum_congr rfl fun C _ => ?_
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl fun q _ => ?_
                exact sum_shift_zmod (C * q) (fun y => ∑ x : ZMod p, (g1 q x y) ^ 2)
          _ = (V.card : ℝ) * (p : ℝ) * ∑ q ∈ S, ∑ y : ZMod p, ∑ x : ZMod p, (g1 q x y) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hden_pos : 0 < (U.card : ℝ) * (V.card : ℝ) * (p : ℝ) * (p : ℝ) := by positivity
      have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
      refine hdiv.trans_eq ?_
      simp_rw [← sum_div_eq, div_div]
      rw [hg1_def]
      field_simp
    have hbound2 :
        (∑ C ∈ V, ∑ d : ZMod p, (X2 C d) ^ 2) / ((V.card : ℝ) * (p : ℝ)) ≤
        (p : ℝ) / (V.card : ℝ) *
          (∑ q ∈ S, (∑ y : ZMod p, (c q y - r q) ^ 2) / (p : ℝ)) := by
      have hnum :
          (∑ C ∈ V, ∑ d : ZMod p, (X2 C d) ^ 2) ≤
            (p : ℝ) * ∑ q ∈ S, ∑ y : ZMod p, (g2 q y) ^ 2 := by
        calc
          (∑ C ∈ V, ∑ d : ZMod p, (X2 C d) ^ 2)
              ≤ ∑ C : ZMod p, ∑ d : ZMod p, (X2 C d) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ V)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = (p : ℝ) * ∑ q ∈ S, ∑ y : ZMod p, (g2 q y) ^ 2 :=
                sum_sq_affine_zmod S g2 hg2_zero
      have hden_pos : 0 < (V.card : ℝ) * (p : ℝ) := by positivity
      have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
      refine hdiv.trans_eq ?_
      rw [← sum_div_eq, hg2_def]
      field_simp
    exact add_le_add hbound1 hbound2

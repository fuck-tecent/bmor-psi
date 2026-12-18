import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Y051 : (∃ C : ℝ, 0 < C ∧
  ∀ (A0 CG U : ℝ) (n : ℕ) (γ : Fin n → ℝ),
    0 ≤ A0 → 0 ≤ CG → 8 ≤ U →
    (∀ j : Fin n, 0 < γ j) →
    (∀ u : ℝ, 0 ≤ u →
      ((Finset.univ.filter (fun j : Fin n => u ≤ γ j ∧ γ j < u + 1)).card : ℝ)
        ≤ A0 * Real.log (2 + u)) →
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => (γ p.1 + γ p.2) / 2 ≤ Real.rpow U (2 / 3 : ℝ)),
      |Real.exp (-(γ p.1 + γ p.2) / U) - (if γ p.1 + γ p.2 ≤ U then (1 : ℝ) else 0)| *
        CG * Real.rpow (1 + γ p.1 + γ p.2) (-3 / 2 : ℝ))
      ≤ C * CG * A0 ^ 2 * (Real.log U) ^ 2) := by
  refine ⟨144,by norm_num,?_⟩
  intro A C U n g ha hc hu hg hd
  have up : 0 < U := by linarith
  let R := U^(2/3:ℝ)
  have hr : 1 ≤ R := Real.one_le_rpow (by linarith) (by norm_num)
  have rp : 0 < R := by linarith
  have ru : R ≤ U := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ U) (by norm_num : (2/3:ℝ) ≤ 1)
  have root : R * Real.sqrt R = U := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_one R]
    simp only [Real.rpow_one]
    calc
      _ = R^(1+1/2:ℝ) := by rw [Real.rpow_add rp,Real.rpow_one]
      _ = U := by unfold R;rw [← Real.rpow_mul up.le];norm_num
  let S := univ.filter (fun i => g i ≤ 2*R)
  let b := fun i => ⌊g i⌋₊
  let M := ⌊2*R⌋₊ + 1
  let L := Real.log U
  have lp : 0 ≤ L := Real.log_nonneg (by linarith)
  have hm : ∀ i ∈ S, b i ∈ range M := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mem_filter.mp hi).2))
  have m3 : (M:ℝ) ≤ 3*R := by
    unfold M
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*R)]
  let w := fun i => (Real.sqrt (1+g i))⁻¹
  have wp (i) : 0 < w i := by unfold w; have := hg i; positivity
  have bin (k : ℕ) (hk : k ∈ range M) :
      ((S.filter (fun i => b i = k)).card:ℝ) ≤ A*(2*L) := by
    have sub : S.filter (fun i => b i = k) ⊆ univ.filter (fun i => (k:ℝ) ≤ g i ∧ g i < (k:ℝ)+1) := by
      intro i hi
      rw [← (mem_filter.mp hi).2]
      exact mem_filter.mpr ⟨mem_univ _,Nat.floor_le (hg i).le,Nat.lt_floor_add_one _⟩
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ((hd k (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ ha))
    have h : (k:ℝ) < M := Nat.cast_lt.mpr (mem_range.mp hk)
    unfold L
    rw [two_mul,← Real.log_mul up.ne' up.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have count : (S.card:ℝ) ≤ 6*R*A*L := by
    have e : (S.card:ℝ) = ∑ _i ∈ S, (1:ℝ) := by simp
    rw [e,← sum_fiberwise_of_maps_to hm]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    refine (sum_le_sum bin).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right m3 (by positivity : 0 ≤ A*(2*L))).trans_eq (by ring)
  have wsum : (∑ i ∈ S, w i) ≤ 8*Real.sqrt R*A*L := by
    have z (k : ℕ) : (Real.sqrt (1+k))⁻¹ ≤ 2*(Real.sqrt (↑(k+1:ℕ))-Real.sqrt k) := by
      push_cast
      rw [add_comm (1:ℝ),inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+1),Real.sq_sqrt (by positivity : (0:ℝ) ≤ k),
        sq_nonneg (Real.sqrt (k+1)-Real.sqrt k)]
    rw [← sum_fiberwise_of_maps_to hm]
    calc
      _ ≤ ∑ k ∈ range M, A*(2*L)*(2*(Real.sqrt (↑(k+1:ℕ))-Real.sqrt k)) := by
        apply sum_le_sum
        intro k hk
        have hi (i : Fin n) (h : i ∈ S.filter (fun j => b j = k)) : w i ≤ (Real.sqrt (1+k))⁻¹ := by
          rw [← (mem_filter.mp h).2]
          unfold w b
          have := hg i
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (Real.sqrt_le_sqrt
            (add_le_add_right (Nat.floor_le (hg i).le) 1))
        refine (sum_le_sum hi).trans ?_
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul (bin k hk) (z k) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,← mul_sum,sum_range_sub (fun k : ℕ => Real.sqrt k)]
        simp only [Nat.cast_zero,Real.sqrt_zero,sub_zero]
        have t : Real.sqrt M ≤ 2*Real.sqrt R := by
          nlinarith [Real.sq_sqrt (show 0 ≤ (M:ℝ) by positivity),Real.sq_sqrt rp.le,Real.sqrt_nonneg R]
        linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg ha lp)]
  let P := (univ ×ˢ univ).filter (fun p : Fin n × Fin n => (g p.1+g p.2)/2 ≤ R)
  have sub : P ⊆ S ×ˢ S := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by linarith [hg p.2]⟩,
      mem_filter.mpr ⟨mem_univ _,by linarith [hg p.1]⟩⟩
  have est (p : Fin n × Fin n) (_ : p ∈ P) :
      |Real.exp (-(g p.1+g p.2)/U) - (if g p.1+g p.2 ≤ U then (1:ℝ) else 0)| *
      C * Real.rpow (1+g p.1+g p.2) (-3/2:ℝ) ≤ C/U*w p.1 := by
    let t := g p.1+g p.2
    have tp : 0 < t := add_pos (hg _) (hg _)
    have e : Real.exp (-t/U) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) up.le)
    have d : |Real.exp (-t/U) - (if t ≤ U then 1 else 0)| ≤ (1+t)/U := by
      split
      · rw [abs_sub_comm,abs_of_nonneg (by linarith)]
        linarith [Real.add_one_le_exp (-t/U),show 0 < 1/U by positivity,
          show (1+t)/U = 1/U - -t/U by ring]
      · rw [sub_zero,abs_of_pos (Real.exp_pos _)]
        exact e.trans ((one_le_div up).mpr (by linarith))
    rw [add_assoc (1:ℝ)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d hc)
      (Real.rpow_nonneg (show 0 ≤ 1+t by linarith) _)).trans ?_
    have pt : 0 < 1+t := by linarith
    have e1 : (1+t)^(-3/2:ℝ) = ((1+t)*Real.sqrt (1+t))⁻¹ := by
      rw [show (-3/2:ℝ) = -(1+1/2) by norm_num,Real.rpow_neg pt.le,
        Real.rpow_add pt,Real.rpow_one,Real.sqrt_eq_rpow]
    rw [e1]
    have et := hg p.2
    have ep := hg p.1
    calc
      _ = C/U*(Real.sqrt (1+t))⁻¹ := by field_simp
      _ ≤ _ := by
        unfold w
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (inv_le_inv₀ (by positivity)
        (Real.sqrt_pos.mpr (show 0 < 1+g p.1 by linarith))).mpr (Real.sqrt_le_sqrt
          (show 1+g p.1 ≤ 1+t by unfold t;linarith))
  refine (sum_le_sum est).trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => mul_nonneg (div_nonneg hc up.le) (wp _).le)).trans ?_)
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  have w0 : 0 ≤ ∑ i ∈ S, w i := sum_nonneg (fun i _ => (wp i).le)
  refine (mul_le_mul count (mul_le_mul_of_nonneg_left wsum (div_nonneg hc up.le))
    (by positivity) (by positivity)).trans ?_
  apply le_trans (b:=48*C*A^2*L^2)
  · apply le_of_eq
    field_simp
    <;> rw [← root]
    <;> ring
  · unfold L
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hc) (sq_nonneg _)) (sq_nonneg _)

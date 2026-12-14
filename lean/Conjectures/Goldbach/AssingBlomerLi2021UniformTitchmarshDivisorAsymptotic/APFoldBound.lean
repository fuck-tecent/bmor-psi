import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldPacket

/-! A smooth double frequency estimate with restricted moduli. The divisor losses remain explicit. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


variable {H R s L X : ℕ} {T Y C E Λ : ℝ} {σ : ℤ}
    {S : Pairs} {B : ℕ × ℕ → ℝ → ℂ}

def shifted (R s L d j : ℕ) (σ : ℤ) (A : ZMod H → Prop)
    (C : ℝ) (B : ℕ × ℕ → ℝ → ℂ) (p : ℕ × ℕ) : ℂ :=
  block R (moduli s d j) σ (fun z => A (((d*j:ℕ):ZMod H)*z)) (C / ((d*j:ℕ):ℝ))
    (sing L d j) (value L d j p) (B p)

theorem packet_sum (A : ZMod H → Prop) (hr : 0 < R) (hs : 0 < s) (hL : 0 < L)
    (hσ : |σ| = 1) (hC : 0 < C) (hS : Short S X) (hB : ∀ p ∈ S, Test E Λ (B p)) :
    ∑ p ∈ S, block R s σ A C p.1 (L*p.2) (B p) =
      ∑ d ∈ Icc 1 X, ∑ j ∈ L.divisors, coeff true j *
        ∑ p ∈ packet R L d j S, shifted R s L d j σ A C B p := by
  symm
  simp only [packet,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  obtain ⟨hm,hk,hmX,_⟩ := hS p hp
  exact (block_shift A hr hs hL hm hk hmX hσ hC (hB p hp).supp).symm

private theorem total {F : ℕ → ℕ → ℂ} {A B : ℝ} (hL : 0 < L) (hs : 0 < s)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ d ∈ Icc 1 X, ∀ j ∈ L.divisors, ‖F d j‖ ≤ A * (loss L s d * B)) :
    ‖∑ d ∈ Icc 1 X, ∑ j ∈ L.divisors, coeff true j * F d j‖ ≤
      A * B * L.divisors.card * (L*s).divisors.card * (1+Real.log X) := by
  calc
    _ ≤ ∑ d ∈ Icc 1 X, ∑ _j ∈ L.divisors, A * (loss L s d * B) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd =>
        (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_norm true j)).trans (h d hd j hj)
    _ = A * B * L.divisors.card * ∑ d ∈ Icc 1 X, loss L s d := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ A * B * L.divisors.card * (((L*s).divisors.card:ℝ) * (1+Real.log X)) :=
      mul_le_mul_of_nonneg_left (loss_sum (Nat.mul_pos hL hs) X) (by positivity)
    _ = _ := by ring

theorem fold_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {H R s L X : ℕ} {T Y C E Λ Q : ℝ} {σ : ℤ}
      {S : Pairs} {B : ℕ × ℕ → ℝ → ℂ},
      2 ≤ R → 0 < s → 0 < H → 0 < L → ∀ A : ZMod H → Prop,
      0 < T → 0 < Y → 0 < C →
      Real.sqrt T * Real.sqrt Y = Real.sqrt R * C →
      Y ≤ 100 * ((R*s:ℕ):ℝ) → 0 ≤ E → 1 ≤ Λ → (L:ℝ)/T ≤ Λ →
      |σ| = 1 → (X:ℝ)^2/Y ≤ Λ → Short S X →
      (∀ p ∈ S, Test E Λ (B p)) → 0 ≤ Q →
      (∀ t : ℕ, t ≤ 4*X^2 → (t.divisors.card:ℝ) ≤ Q) →
      ‖∑ p ∈ S, block R s σ A C p.1 (L*p.2) (B p)‖ ≤
        C₀ * ((1+T)*L)^ε * cost R s L H T (Q*E) Λ ((X:ℝ)^2) *
          L.divisors.card * (L*s).divisors.card * (1+Real.log X) := by
  obtain ⟨C₀,hC₀,ht⟩ := per_packet ε he
  refine ⟨C₀,hC₀,?_⟩
  intro H R s L X T Y C E Λ Q σ S B hR hs hH hL A hT hY hC heq hlo hE hΛ hl' hσ
    hXY hS hB hQ hτ
  rw [packet_sum A (by omega) hs hL hσ hC hS hB]
  exact total hL hs (by positivity) (by unfold cost; positivity) (fun d hd j hj =>
    ht hR hs hH hL (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hj)
      A hT hY hC heq hlo hE hΛ hl' hσ hXY hS hB hQ hτ)

end TDAP.Fold
end

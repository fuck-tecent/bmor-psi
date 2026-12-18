import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Boxes
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RayIndex

/-! Uniform distribution after multiplying every modulus by a fixed H.
Apply the pointwise box projection to the lifted modulus, and count
only the original moduli in the sum below the level. -/
open NumberField Finset CMGold Filter Real
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

theorem fixed_modulus_bv {H : Idl} (hH : H ≠ 0) (n A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (c : Fin n → Cl) (l u : Fin n → ℕ), (∏ i, c i) = 1 →
    (∀ i, (X:ℝ) ≤ (l i:ℝ)^A) → (∀ i, l i ≤ u i) → (∏ i, (u i:ℝ)) ≤ 2*X →
    ∀ (s : Finset (Finset Idl)), Set.InjOn modulus (↑s : Set (Finset Idl)) →
    (∀ d ∈ s, modulus d ∈ moduli X (4999/10000)) →
    ∀ a : (d : Finset Idl) → (O ⧸ (H * modulus d))ˣ,
      ∑ d ∈ s, rayError (box c l u) logProduct idealProduct (a d) ≤
        (X:ℝ)^(19999/20000:ℝ) := by
  let ε : ℝ := 1/40000
  let σ : ℝ := 1/2+ε
  obtain ⟨M,h⟩ := box_projection (n:=n) A (ε:=ε) (by unfold ε;norm_num)
  filter_upwards [eventually_gt_atTop (M^A),
    ss_absorb H.absNorm 0 (by norm_num : (4999/10000:ℝ) < 1),
    sum_below_level (t:=4999/10000) (σ:=σ) (b:=19999/20000) (C:=4^n*2^σ)
      (by norm_num) (by unfold σ ε;norm_num) (by positivity)] with X hx hH' hs
  rw [pow_zero,mul_one,rpow_one] at hH'
  intro c l u hc hl hu hw s hin hmem a
  have hm (i) : M ≤ l i := by
    by_contra! hn
    have hh : (X:ℝ) ≤ (M:ℝ)^A := (hl i).trans (by gcongr)
    exact hx.not_ge (by exact_mod_cast hh)
  let E := 4^n*2^σ*(X:ℝ)^σ
  have he : 0 ≤ E := by unfold E; positivity
  refine le_trans (b:=∑ _d ∈ s, E) (sum_le_sum fun d hd => ?_) ?_
  · obtain ⟨hn,hx'⟩ := mem_idealBall.mp (hmem d hd)
    have hd' : ((H * modulus d).absNorm:ℝ) ≤ X := by
      rw [map_mul,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hx').trans
        (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg X) _))) (Nat.cast_nonneg _)).trans hH'
    refine (h c l u hc hm hu _ (mul_ne_zero hH hn) (fun i => hd'.trans (hl i)) (a d)).trans ?_
    unfold E
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg X)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hw (by unfold ε;norm_num))
      (by positivity)
  refine le_trans ?_ (hs (fun _ => E) (fun _ _ _ => le_rfl))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card_of_injOn modulus (fun _ hd => hmem _ hd) hin)) he

/-- A real lower endpoint at the rough cutoff suffices after taking the floor. -/
theorem large_lower_endpoint :
    ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, ⌊(X:ℝ)^(3/64:ℝ)⌋₊ ≤ l → (X:ℝ) ≤ (l:ℝ)^24 := by
  filter_upwards [eventually_gt_atTop 0,ss_absorb 2 0 (by norm_num : (0:ℝ) < 3/64),
    ss_absorb (2^24) 0 (by norm_num : (1:ℝ) < 3/64*24)] with X hx h₂ h l hl
  rw [pow_zero,mul_one,rpow_zero,mul_one] at h₂
  rw [pow_zero,mul_one,rpow_one,Real.rpow_mul (Nat.cast_nonneg X),
    show (24:ℝ) = (↑(24:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  have he : (X:ℝ)^(3/64:ℝ) ≤ 2*l := by
    have hh : (⌊(X:ℝ)^(3/64:ℝ)⌋₊:ℝ) ≤ l := Nat.cast_le.mpr hl
    linarith [Nat.lt_floor_add_one ((X:ℝ)^(3/64:ℝ))]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2^24)).mp
  exact h.trans ((pow_le_pow_left₀ (by positivity) he 24).trans_eq (mul_pow ..))

end Disc35
end

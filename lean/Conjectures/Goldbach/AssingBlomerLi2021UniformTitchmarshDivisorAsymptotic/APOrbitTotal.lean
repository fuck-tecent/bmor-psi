import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitSigned

/-! Uniform bound for the sum of the complete, truncated second transforms. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold

theorem live_card (J : ℝ) : (live J).card ≤ 2 * ⌊J⌋₊ := by
  have hz : (0:ℤ) ∈ modes J := mem_Icc.mpr (by omega)
  rw [live,card_erase_of_mem hz,modes,Int.card_Icc]
  omega

theorem modes_card (J : ℝ) : (modes J).card ≤ 2 * ⌊J⌋₊ + 1 := by
  rw [modes,Int.card_Icc]; omega

theorem eq_zero_live (J : ℝ) (f : ℤ → ℂ) :
    ∑ h ∈ modes J, f h = f 0 + ∑ h ∈ live J, f h :=
  (add_sum_erase _ _ (mem_Icc.mpr (by omega))).symm

private theorem zero_price {x N Q V : ℝ}
    (hn : 1 ≤ N) (hv : 100 ≤ V) (hs : Real.sqrt x ≤ Q * V)
    (hx : N^3 * V^200000 ≤ x) :
    2 * (N*V^20) * (6*V^100*V) ≤ Q * (1 / V^20000) := by
  have hv' : 1 ≤ V := by linarith
  have hV : 0 < V := by linarith
  have hb : N * V^20123 ≤ Q * V := by
    apply le_trans _ hs
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul]
    exact (mul_le_mul (pow_le_pow_right₀ hn (by decide : 2 ≤ 3))
      (pow_le_pow_right₀ hv' (by decide : 20123*2 ≤ 200000)) (by positivity)
      (by positivity)).trans hx
  rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hV
  calc
    _ = 12 * (N*V^20122) := by ring
    _ ≤ V * (N*V^20122) := mul_le_mul_of_nonneg_right (by linarith only [hv]) (by positivity)
    _ = N * V^20123 := by ring
    _ ≤ _ := hb

set_option maxRecDepth 100000 in
theorem zero_line :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T J : ℝ},
    Data x M N Q R s H l X C T → ⌊J⌋₊ ≤ X →
    ∀ {d : ℤ}, d.natAbs = l → ∀ (A : ZMod H → Prop) (B : ℤ → ℝ → ℂ),
    (∀ h ∈ live J, Test (W x ^ 100) (W x ^ 50) (B h)) →
    ‖∑ h ∈ live J, modulusSum R s A C 0 (d*h) (B h)‖ ≤ Q * (1 / W x ^ 20000) := by
  filter_upwards [tau_at 200,tall.eventually_ge_atTop 100] with x ht hw
  intro M N Q R s H l X C T J p hj d hd A B hB
  have hn : (1:ℝ) ≤ N := by exact_mod_cast p.box.hn
  have hq : (0:ℝ) < Q := by exact_mod_cast (p.near.bounds p.box.hx).1
  have h₀ := one_le_L (x:=x) (by have := p.box.hx; omega)
  have hV : 0 < W x := (by norm_num : (0:ℝ) < 100).trans_le hw
  have hs : Real.sqrt x ≤ Q * W x :=
    ((div_le_iff₀ (by positivity)).mp p.near.1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ (by decide : 500 ≤ 10000)) hq.le)
  have hi : (live J).card ≤ 2*X := (live_card J).trans (Nat.mul_le_mul_left _ hj)
  have hdj : d ≠ 0 := by have := p.lpos; omega
  calc
    _ ≤ ∑ _h ∈ live J, 6 * W x ^ 100 * W x := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
      obtain ⟨hh₀,hh'⟩ := mem_erase.mp hh
      have hsize : h.natAbs ≤ X := by have := mem_Icc.mp hh'; omega
      have hk : X ≤ x^100 := (Nat.le_self_pow (by decide : 2 ≠ 0) X).trans
        ((Nat.le_mul_of_pos_left _ (show 0 < 4 by decide)).trans (p.size hw))
      have hl := (Nat.le_mul_of_pos_right l p.spos).trans p.total
      have hq' : (d*h).natAbs ≤ x^200 := by
        rw [Int.natAbs_mul,hd,show (200:ℕ) = 100+100 by rfl,pow_add]
        exact Nat.mul_le_mul hl (hsize.trans hk)
      exact (zero_sum p.cpos (by positivity) (mul_ne_zero hdj hh₀) A (hB h hh)).trans
        (mul_le_mul_of_nonneg_left ((ht _ hq').trans (le_self_pow₀ h₀ (by decide : 10000 ≠ 0)))
          (by positivity))
    _ ≤ 2 * ((N:ℝ)*W x^20) * (6*W x^100*W x) := by
      rw [sum_const,nsmul_eq_mul]
      have hi' : ((live J).card:ℝ) ≤ 2 * (X:ℝ) := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right (hi'.trans
        (mul_le_mul_of_nonneg_left p.xhi (by norm_num))) (by positivity)
    _ ≤ _ := zero_price hn hw hs (box_pow p.box)

theorem complete_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T K J : ℝ},
    Data x M N Q R s H l X C T → ⌊K⌋₊ ≤ X → ⌊J⌋₊ ≤ X →
    ∀ {d : ℤ}, d.natAbs = l → ∀ (A : ZMod H → Prop) (B : ℤ → ℤ → ℝ → ℂ),
    (∀ k ∈ modes K, ∀ h ∈ live J, Test (W x ^ 100) (W x ^ 50) (B k h)) →
    ‖∑ h ∈ live J, ∑ k ∈ modes K, modulusSum R s A C k (d*h) (B k h)‖ ≤
      5 * Q * (1 / W x ^ 20000) := by
  filter_upwards [zero_line,bilateral] with x hz hb
  intro M N Q R s H l X C T K J p hk hj d hd A B hB
  rw [sum_comm,eq_zero_live]
  have h₁ := hz p hj hd A (B 0) (hB _ (mem_Icc.mpr (by omega)))
  have h₂ := hb p hk hj hd A B (fun k hu => hB k (mem_erase.mp hu).2)
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end TDAP.Complete
end

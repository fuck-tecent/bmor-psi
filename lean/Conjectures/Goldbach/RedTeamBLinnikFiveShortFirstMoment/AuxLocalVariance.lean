import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxLocalOrbit

/-!
A second moment on all affine lines, followed by restriction to the orbit.
For distinct inputs the affine evaluation map is bijective, so all cross
terms vanish for a function of mean zero.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace Five.Aux

variable {p : ℕ} [Fact p.Prime]

private theorem slope_pair (f : ZMod p → ℝ) (hf : ∑ x, f x = 0) (x y : ZMod p) :
    (∑ c : ZMod p, ∑ t : ZMod p, f (t-c*x) * f (t-c*y)) =
      if x=y then (p : ℝ) * ∑ z, f z ^ 2 else 0 := by
  classical
  by_cases he : x = y
  · subst y
    have shift (c : ZMod p) :
        (∑ t : ZMod p, f (t-c*x) * f (t-c*x)) = ∑ z, f z ^ 2 := by
      exact Fintype.sum_equiv (Equiv.subRight (c*x)) _ _ (fun t => (sq _).symm)
    simp only [shift, ite_true, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [ite_eq_right he]
  let e : ZMod p × ZMod p → ZMod p × ZMod p := fun z =>
    (z.2 - z.1*x, z.2 - z.1*y)
  have inj : Function.Injective e := by
    rintro ⟨c,t⟩ ⟨b,u⟩ h
    have h₁ : t-c*x = u-b*x := congrArg Prod.fst h
    have h₂ : t-c*y = u-b*y := congrArg Prod.snd h
    have h₀ : (c-b) * (x-y) = 0 := by linear_combination h₂ - h₁
    have hcb := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (sub_ne_zero.mpr he))
    subst b
    rw [sub_left_inj] at h₁
    exact Prod.ext rfl h₁
  have h := Fintype.sum_bijective e inj.bijective_of_finite
    (fun z => f (z.2-z.1*x) * f (z.2-z.1*y)) (fun z => f z.1 * f z.2) (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.trans (by simp [← mul_sum, hf])

private theorem slopes_all (f : ZMod p → ℝ) (hf : ∑ x, f x = 0) (S : Finset (ZMod p)) :
    (∑ c : ZMod p, ∑ t : ZMod p, (∑ x ∈ S, f (t-c*x)) ^ 2) =
      (S.card : ℝ) * (p * ∑ z, f z ^ 2) := by
  simp_rw [sq (∑ _ ∈ S, _), sum_mul_sum]
  conv_lhs =>
    enter [2,c]
    rw [sum_comm]
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  simp_rw [slope_pair f hf]
  rw [← nsmul_eq_mul S.card, ← sum_const]
  exact sum_congr rfl (fun i hi => by rw [sum_ite_eq, ite_eq_left hi])

private theorem orbit_dilate (hp : p % 8 = 7) (f : ZMod p → ℝ) {c : ZMod p}
    (hc : c ∈ orbit p) : (∑ x ∈ orbit p, f (c*x)) = ∑ x ∈ orbit p, f x := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp hc
  have hn : (2 : ZMod p) ≠ 0 := by
    have ht : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp ht)
  let e := fun x : ZMod p => (2 : ZMod p)^k * x
  have hi : Set.InjOn e (orbit p) := fun _ _ _ _ h => mul_left_cancel₀ (pow_ne_zero k hn) h
  have hm : Set.MapsTo e (orbit p) (orbit p) := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    simpa only [e, pow_add, mem_coe] using orbit_mem hp (k+l)
  exact sum_nbij e hm hi (surjOn_of_injOn_of_card_le e hm hi le_rfl) (fun _ _ => rfl)

theorem orbit_variance (hp : p % 8 = 7) (f : ZMod p → ℝ) (hf : ∑ x, f x = 0) :
    (∑ t : ZMod p, (∑ x ∈ orbit p, f (t-x)) ^ 2) ≤ (p : ℝ) * ∑ z, f z ^ 2 := by
  have ho : 0 < ((orbit p).card : ℝ) := by
    rw [orbit_card p hp]
    exact_mod_cast local_order_pos hp
  apply le_of_mul_le_mul_left _ ho
  rw [← slopes_all f hf, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit p))
    (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
  refine sum_le_sum (fun c hc => sum_le_sum (fun t _ => ?_))
  rw [orbit_dilate hp (fun x => f (t-x)) hc]

end Five.Aux

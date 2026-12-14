import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitTransform
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice

/-! Periodic completion with an arbitrary smooth cutoff on (0,4]. Adapted from
FixedEvenShortBilinearThreePrimeModuli.TriPoissonExact and Dyadic2kLitHighModulusGhClosure,
logtrusoul and Goldbach-Proofs contributors (Apache-2.0). -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform

def Supported (g : ℝ → ℂ) : Prop := ∀ x, g x ≠ 0 → 0 < x ∧ x ≤ 4

variable {c : ℕ} {R : ℝ}

private theorem poisson_transform {c : ℕ} [NeZero c] (f : ZMod c → ℂ) (m : ℤ) :
    (∑ a ∈ range c, f a * crossCuspExp ((m:ℝ)*a/c)) =
      transform f m := by
  rw [transform]
  symm
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro x _ y _ h
    exact ZMod.val_injective c h
  · intro a ha
    exact ⟨(a:ZMod c), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
  · intro x _
    have hχ := ch_int (q := c) (m * (x.val:ℤ))
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      Int.cast_natCast] at hχ
    rw [ZMod.natCast_zmod_val, hχ, mul_comm]
    rfl

private theorem poisson_zero (g : ℝ → ℂ) (hg : Supported g)
    (hR : 0 < R) (f : ZMod c → ℂ) :
    ∀ q : ℤ, q ∉ (Icc 1 ⌊4*R⌋₊).image (Nat.cast : ℕ → ℤ) →
      g ((q : ℝ) / R) * f (q : ZMod c) = 0 := by
  intro q hq
  by_contra hn
  obtain ⟨hl, hu⟩ := hg _ (left_ne_zero_of_mul hn)
  have hp : (0 : ℝ) < q := (div_pos_iff_of_pos_right hR).mp hl
  have hp' : (0 : ℤ) < q := by exact_mod_cast hp
  have hqn : (q.toNat : ℝ) = q := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  apply hq
  refine mem_image.mpr ⟨q.toNat, mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, by omega⟩
  rw [hqn]
  exact (div_le_iff₀ hR).mp hu

theorem poisson (g : 𝓢(ℝ, ℂ)) (hg : Supported g)
    [NeZero c] (hR : 0 < R) (f : ZMod c → ℂ) :
    (∑ q ∈ Icc 1 ⌊4*R⌋₊, g ((q : ℝ) / R) * f q) =
    ((R / c : ℝ) : ℂ) * ∑' m : ℤ, 𝓕 (g : ℝ → ℂ) ((m : ℝ) * R / c) * transform f m := by
  have hw : Function.Periodic (fun q : ℤ => f (q : ZMod c)) (c:ℤ) := by
    intro q
    simp
  have he := BB.Second.poisson_periodic g (NeZero.pos c) hR _ hw
    (summable_of_ne_finset_zero (poisson_zero g hg hR f))
  rw [tsum_eq_sum (poisson_zero g hg hR f),
    sum_image (Nat.cast_injective (R := ℤ)).injOn] at he
  simp only [Int.cast_natCast, poisson_transform] at he
  rw [he, ← tsum_mul_left]
  exact tsum_congr fun m => mul_assoc _ _ _

theorem summable_scaled (g : 𝓢(ℝ, ℂ)) {r : ℝ} (hr : 0 < r)
    (hR : 0 < R) :
    Summable (fun h : ℤ => 𝓕 (g : ℝ → ℂ) ((h:ℝ) * R / r)) := by
  have hb := div_pos hr hR
  have hf := (summable_schwartz_fourier_scaled g hb).mul_left ((r/R:ℝ):ℂ)
  simpa only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one,
    one_mul, div_div_eq_mul_div] using hf

theorem poisson_one (g : 𝓢(ℝ, ℂ)) (hg : Supported g) [NeZero c]
    (hR : 0 < R) (m : ℤ) :
    (∑ q ∈ Icc 1 ⌊4*R⌋₊, g ((q : ℝ) / R) * (if (q:ZMod c) = m then 1 else 0)) -
      ((R / c : ℝ) : ℂ) * 𝓕 (g : ℝ → ℂ) 0 =
    ((R / c : ℝ) : ℂ) * ∑' h : ℤ, if h = 0 then 0 else
      𝓕 (g : ℝ → ℂ) ((h : ℝ) * R / c) * expo ((h:ℝ)*m/c) := by
  let f (z : ZMod c) : ℂ := if z = m then 1 else 0
  have he (h : ℤ) : transform f h = expo ((h:ℝ)*m/c) := by
    rw [transform]
    simp only [f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rw [← Int.cast_mul,ch_int,Int.cast_mul]
  have hs : Summable (fun h : ℤ =>
      𝓕 (g : ℝ → ℂ) ((h:ℝ)*R/c) * expo ((h:ℝ)*m/c)) := by
    refine Summable.of_norm_bounded (summable_scaled g (by exact_mod_cast NeZero.pos c : (0:ℝ)<c) hR).norm ?_
    intro h
    rw [norm_mul,show ‖expo ((h:ℝ)*m/c)‖ = 1 from BB.Second.unit_phase _,mul_one]
  rw [poisson g hg hR f]
  simp_rw [he]
  rw [hs.tsum_eq_add_tsum_ite 0]
  simp only [Int.cast_zero,zero_mul,zero_div,show expo 0 = 1 from by simp [expo],mul_one,
    mul_add,add_sub_cancel_left]

theorem poisson_two (g : 𝓢(ℝ, ℂ)) (hg : Supported g) {J t D : ℕ}
    [NeZero J] [NeZero t] (hR : 0 < R)
    (hc : J.Coprime t) (hd : D.Coprime t) (a : ℤ) (u : ZMod J) :
    (∑ q ∈ Icc 1 ⌊4*R⌋₊, g ((q : ℝ) / R) *
      (if (q:ZMod J) = u ∧ q.Coprime t then
        ch ((a:ZMod t) * ((D:ZMod t)*q)⁻¹) else 0)) =
    ((R / (J*t) : ℝ) : ℂ) * ∑' k : ℤ,
      𝓕 (g : ℝ → ℂ) ((k : ℝ) * R / (J*t)) *
        (ch ((k:ZMod J)*u*(t:ZMod J)⁻¹) * Geo.K (J*D) k a t) := by
  have he := poisson g hg hR (weight hc D a u)
  simp only [weight_cast,weight_transform hc hd,Nat.cast_mul] at he
  exact he

end TDAP.Complete
end

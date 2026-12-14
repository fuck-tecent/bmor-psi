import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitTrunc
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldSaving
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part014

/-! The zero frequency of the second completion is a Ramanujan sum. The majorant and divisor count are those of WideZero in Dyadic2kLitHighModulusGhClosure. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold

variable {H R s : ℕ} {C E Λ : ℝ} {l : ℤ}

def modulusSum (R s : ℕ) (A : ZMod H → Prop) (C : ℝ) (k l : ℤ) (B : ℝ → ℂ) : ℂ :=
  ∑ t ∈ window R s A C, Geo.K R k l t * B ((t:ℝ)/C) / (t:ℂ)

theorem window_prop {t : ℕ} {A : ZMod H → Prop} (ht : t ∈ window R s A C) :
    0 < t ∧ R.Coprime t ∧ t ≤ ⌊3*C⌋₊ := by
  obtain ⟨h,_,hc,_⟩ := mem_filter.mp ht
  exact ⟨(mem_Icc.mp h).1,hc,(mem_Icc.mp h).2⟩

theorem zero_k {t : ℕ} (ht : 0 < t) (hR : R.Coprime t) (hl : l ≠ 0) :
    ‖Geo.K R 0 l t‖ ≤ ∑ d ∈ l.natAbs.divisors, if d ∣ t then (d:ℝ) else 0 := by
  let : NeZero t := ⟨ht.ne'⟩
  rw [Geo.K_nat ht hR, Int.cast_zero]
  exact WideZero.hbWide_zero_majorant hl (ZMod.unitOfCoprime R hR)⁻¹

theorem zero_sum (hC : 0 < C) (he : 0 ≤ E) (hl : l ≠ 0) (A : ZMod H → Prop)
    {B : ℝ → ℂ} (hB : Test E Λ B) :
    ‖modulusSum R s A C 0 l B‖ ≤ 6 * E * l.natAbs.divisors.card := by
  let F (t : ℕ) := ∑ d ∈ l.natAbs.divisors, if d ∣ t then (d:ℝ) else 0
  have hf (t : ℕ) : 0 ≤ F t := sum_nonneg fun d _ => by split <;> positivity
  have htotal : ∑ t ∈ window R s A C, F t ≤ 3*C*l.natAbs.divisors.card := by
    have hall := WideZero.abl_sum_common_divisors_le 1 ⌊3*C⌋₊ l.natAbs
      (Int.natAbs_pos.mpr hl)
    simp only [one_mul, Nat.gcd_one_right, mul_one] at hall
    calc
      _ ≤ ∑ t ∈ Ioc 0 ⌊3*C⌋₊, F t := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => hf t)
        exact mem_Ioc.mpr ⟨(window_prop ht).1,(window_prop ht).2.2⟩
      _ ≤ (⌊3*C⌋₊:ℝ)*l.natAbs.divisors.card := by
        unfold F
        exact_mod_cast hall
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  calc
    _ ≤ ∑ t ∈ window R s A C, 2 * E / C * F t := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
      obtain ⟨ht₀,hR,_⟩ := window_prop ht
      by_cases hb : B (t/C) = 0
      · rw [hb,mul_zero,zero_div,norm_zero]
        exact mul_nonneg (by positivity) (hf _)
      have hlo := (le_div_iff₀ hC).mp (hB.supp hb).1
      have hval : ‖B (t/C)‖ ≤ E := by simpa using hB.deriv (t/C) 0 (by decide)
      rw [norm_div,norm_mul,Complex.norm_natCast,div_le_iff₀ (by positivity)]
      calc
        _ ≤ F t * E := mul_le_mul (zero_k ht₀ hR hl) hval (norm_nonneg _) (hf t)
        _ = 2 * E / C * F t * (1/2*C) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (mul_nonneg (by positivity) (hf _))
    _ = 2 * E / C * ∑ t ∈ window R s A C, F t := (mul_sum ..).symm
    _ ≤ 2 * E / C * (3*C*l.natAbs.divisors.card) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by field_simp; ring

theorem neg_k {t : ℕ} (ht : 0 < t) (hR : R.Coprime t) (m n : ℤ) :
    Geo.K R (-m) n t = Geo.K R m (-n) t := by
  let : NeZero t := ⟨ht.ne'⟩
  rw [Geo.K_nat ht hR, Geo.K_nat ht hR, Int.cast_neg, Int.cast_neg, neg_mul]
  have h := kloostermanSum_transfer_unit t (m : ZMod t)
    ((n : ZMod t) * (R:ZMod t)⁻¹) (-1)
  rw [Units.val_neg, Units.val_one, neg_one_mul, neg_one_mul] at h
  exact h.symm

end TDAP.Complete
end

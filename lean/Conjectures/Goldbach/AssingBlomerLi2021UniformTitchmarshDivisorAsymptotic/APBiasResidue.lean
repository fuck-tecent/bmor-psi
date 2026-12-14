import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasDecay

/-! Pass from the centered discrepancy on a full period to one congruence. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


variable {M T t : ℕ}

private theorem one_period (ht : 0 < t) (z : ℤ) :
    (∑ l ∈ range t, if (l:ZMod t) = z then (1:ℝ) else 0) = 1 := by
  let : NeZero t := ⟨ht.ne'⟩
  let y : ZMod t := z
  rw [sum_eq_single_of_mem y.val (mem_range.mpr y.val_lt), ZMod.natCast_zmod_val]
  · exact ite_eq_left rfl
  intro l hl hn
  apply ite_eq_right
  intro h
  exact hn ((ZMod.val_natCast_of_lt (mem_range.mp hl)).symm.trans (congrArg ZMod.val h))

private theorem periods (ht : 0 < t) (z : ℤ) (k : ℕ) :
    (∑ l ∈ range (t*k), if (l:ZMod t) = z then (1:ℝ) else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,one_period ht z]

def Single (T : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ l, f l = 0) ∨ ∃ t : ℕ, 0 < t ∧ t ∣ T ∧ ∃ z : ℤ,
    ∀ l, f l = if (l:ZMod t) = z then 1 else 0

theorem single_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M T : ℕ}, 0 < M → 0 < T → ∀ {f : ℕ → ℝ},
    Single T f → ‖center M T f‖ ≤ C := by
  obtain ⟨C,hc,hb⟩ := residue_discrepancy
  refine ⟨C,hc,?_⟩
  intro M T hm hT f hf
  rcases hf with h|⟨t,ht,⟨k,rfl⟩,z,hz⟩
  · simpa [center,h] using hc
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hT)
  have ha : (∑ l ∈ range (t*k), f l) = k := by simp only [hz,periods ht z]
  have he : (M:ℂ) * majorHat 0 * (((k:ℝ)/(t*k:ℕ):ℝ):ℂ) =
       (((M:ℝ)/t:ℝ):ℂ)*majorHat 0 := by
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_mul]
    have hkn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have htn : (t:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    field_simp
  rw [center,ha,he]
  simp only [hz,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  exact hb hm ht z

end Bias

end TDAP.Complete
end

import Conjectures.Goldbach.Anon12Factor.AfPCommon

namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Conjectures.Goldbach.Ogp12ErdosTotal_aux
open Finset Filter Topology
noncomputable section

lemma afSmall_log (c : ℤ) (S : Finset ℕ) :
    (∑ p ∈ S, law (ssRes c p) p * Real.log p) ≤
      (∑ p ∈ S, ssG c p * Real.log p) + |law (ssRes c 2) 2 * Real.log 2| := by
  let r := law (ssRes c 2) 2 * Real.log 2
  have hh (p : ℕ) : law (ssRes c p) p * Real.log p =
      ssG c p * Real.log p + (if p = 2 then r else 0) := by
    by_cases hp : p = 2
    · simp [hp, ssG, r]
    · simp [hp, ssG]
  simp_rw [hh]
  rw [sum_add_distrib, sum_ite_eq']
  refine add_le_add le_rfl ?_
  split
  · exact le_abs_self r
  · exact abs_nonneg r

theorem afSmall (h : SsVolume) (hb : SsBV) (a : ℕ) (ha : 0 < a) {η ε : ℝ}
    (hl : 0.1 ≤ η) (hu : η < 1/8) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssPr ((X:ℝ)^η),
      Real.log q * (afFiber a (afS X) q).card) ≤ (η+ε)*(ssBase X * Real.log X) := by
  have hη : 0 ≤ η := by linarith
  have hc : -(a:ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ha.ne')
  obtain ⟨C, _, hC⟩ := ssG_log_bound hc
  let r := |law (ssRes (-(a:ℤ)) 2) 2 * Real.log 2|
  filter_upwards [afBV_weight h hb a hη hu (half_pos he), ssBase_pos h,
    ssLog.eventually (eventually_ge_atTop ((C+r)/(ε/2))), eventually_ge_atTop 1]
    with X hw hB hL hx
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  have hz := Real.one_le_rpow hx1 hη
  have hm := hC _ hz (ssPr ((X:ℝ)^η))
    (fun p hp => ⟨(mem_ssPr.mp hp).1, (mem_ssPr.mp hp).2.le⟩)
  rw [Real.log_rpow hx0] at hm
  have hf := hw (ssPr ((X:ℝ)^η)) (fun p hp =>
    ⟨(mem_ssPr.mp hp).1.pos, (mem_ssPr.mp hp).2.le⟩)
  have hlin := (div_le_iff₀ (half_pos he)).mp hL
  have hm' : (∑ q ∈ ssPr ((X:ℝ)^η), law (ssRes (-(a:ℤ)) q) q * Real.log q)
      ≤ (η+ε/2) * Real.log X := by
    refine (afSmall_log _ _).trans ?_
    change _ + r ≤ _
    linarith only [hm,hlin]
  refine hf.trans ((add_le_add (mul_le_mul_of_nonneg_left hm' hB.le) le_rfl).trans_eq ?_)
  ring

end
end Conjectures.Goldbach.Anon12Factor_aux

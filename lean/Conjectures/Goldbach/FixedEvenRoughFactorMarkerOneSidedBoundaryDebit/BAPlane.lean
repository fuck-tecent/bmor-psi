import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSDefinitions
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSFinish

open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Debit
open PrimeSimplex

def pairFace := Marker.face (∅ : Finset (Fin (1+1))) Debit.β 0

lemma pair_iff {v : Fin (1+1) → ℝ} :
    pairFace v ↔ (∀ i, Debit.β ≤ v i) ∧ ∑ i, v i = 1 := by
  simp [pairFace,Marker.face_iff]

lemma pair_sym : Sym pairFace := by
  intro v σ
  rw [pair_iff,pair_iff]
  simp only [Function.comp_apply,Equiv.sum_comp σ v]
  exact and_congr_left fun _ => ⟨fun h i => h (σ i),fun h i => by simpa using h (σ.symm i)⟩

lemma pair_box {w : Fin 1 → ℝ} (hw : w ∈ region pairFace) :
    w ∈ Set.Icc (fun _ => Debit.β) (fun _ => 1-Debit.β) := by
  constructor
  · intro i
    simpa only [lift_cast] using hw.1 i.castSucc
  · intro i
    have h := hw.1 (Fin.last 1)
    rw [lift_last,Fintype.sum_unique,←Subsingleton.elim i (default : Fin 1)] at h
    exact le_sub_comm.mp h

lemma pair_volume : volume.real (region pairFace) ≤ 1-2*Debit.β := by
  let l : Fin 1 → ℝ := fun _ => Debit.β
  let u : Fin 1 → ℝ := fun _ => 1-Debit.β
  have h : l ≤ u := fun _ => by norm_num [u,l,Debit.β]
  have hs : region pairFace ⊆ Set.Icc l u := fun _ hw => pair_box hw
  apply (ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hs)).trans
  rw [Real.volume_Icc_pi_toReal h,Fintype.prod_unique]
  exact le_of_eq (by unfold l u;ring)

lemma pair_density {w : Fin 1 → ℝ} (hw : w ∈ region pairFace) :
    ‖(∏ i : Fin (1+1), lift w i)⁻¹‖ ≤ (Debit.β*(1-Debit.β))⁻¹ := by
  obtain ⟨hl,hu⟩ := pair_box hw
  have hprod : Debit.β*(1-Debit.β) ≤ ∏ i : Fin (1+1), lift w i := by
    rw [Fin.prod_univ_castSucc,lift_last,Fintype.prod_unique,Fintype.sum_unique,lift_cast]
    have h₁ : Debit.β ≤ w default := hl default
    have h₂ : w default ≤ 1-Debit.β := hu default
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have h : 0 < Debit.β*(1-Debit.β) := by norm_num [Debit.β]
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.trans_le hprod))]
  exact inv_anti₀ h hprod

def K : ℝ := 160004 / 10^9

lemma pair_mass : 4 * mass pairFace ≤ K := by
  have hv : volume (region pairFace) < ⊤ := small_volume (show 0 < Debit.β by norm_num [Debit.β])
  have h := norm_setIntegral_le_of_norm_le_const
    (f:=fun w : Fin 1 → ℝ => (∏ i : Fin (1+1), lift w i)⁻¹) hv (fun _ => pair_density)
  rw [Real.norm_eq_abs] at h
  have hi := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left pair_volume
    (by norm_num [Debit.β])))
  unfold mass
  trans 4 * ((Debit.β*(1-Debit.β))⁻¹ * (1-2*Debit.β) / (Nat.factorial (1+1):ℝ))
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (by positivity)) (by norm_num)
  norm_num [K,Debit.β,Nat.factorial]

lemma pair_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (∑ n ∈ select pairFace x, a x n)/Z x ≤ K + ε := by
  have hh : Result pairFace (mass pairFace) := PrimeSimplex.complete 1 1 Debit.β (Marker.coeff ∅) (fun _ => 0)
    le_rfl (by norm_num [Debit.β]) pair_sym
  obtain ⟨X,_,hX⟩ := hh ε he
  filter_upwards [eventually_ge_atTop X] with x hx
  exact (hX x hx).2.2.trans (add_le_add pair_mass le_rfl)

end Debit
end

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

noncomputable section
namespace Fermat57.SepticApprox
open Polynomial IntermediateField IsUltrametricDist
local instance two : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L]

theorem two_norm : ‖(2:L)‖ = (1/2:ℝ) := by
  have h := norm_algebraMap L (2:ℚ_[2])
  have hp : ‖(2:ℚ_[2])‖ = (1/2:ℝ) := by
    simpa only [Nat.cast_ofNat,one_div] using Padic.norm_p (p:=2)
  simpa only [map_ofNat,hp,norm_one,mul_one] using h

theorem five_norm : ‖(5:L)‖ = 1 := by
  have h := norm_algebraMap L (5:ℚ_[2])
  have hp : ‖(5:ℚ_[2])‖ = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p:=2) (n:=5)).mpr (by decide)
  simpa only [map_ofNat,hp,norm_one,mul_one] using h

theorem mnorm {m : L} (hm : m^7 = 2*5^6) : ‖m‖^7 = 1/2 ∧ 0 < ‖m‖ ∧ ‖m‖ < 1 := by
  have h := congrArg norm hm
  rw [norm_pow,norm_mul,norm_pow,two_norm,five_norm,one_pow,mul_one] at h
  refine ⟨h,?_,?_⟩
  · exact lt_of_pow_lt_pow_left₀ 7 (norm_nonneg _) (by rw [h];norm_num)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le_one (by rw [h];norm_num)

private theorem size {m : L} (hm : m^7 = 2*5^6) (i : ℕ) {c : ℚ_[2]} (hc : c ≠ 0) :
    ‖algebraMap ℚ_[2] L c * m^i‖^7 = (2:ℝ)^(-c.valuation * 7 - (i:ℤ)) := by
  rw [norm_mul,norm_pow,mul_pow,←pow_mul,Nat.mul_comm i 7,pow_mul,(mnorm hm).1]
  have h : ‖algebraMap ℚ_[2] L c‖ = ‖c‖ := by simp
  rw [h,Padic.norm_eq_zpow_neg_valuation hc,Nat.cast_ofNat,zpow_sub₀ (by norm_num),
      zpow_mul,zpow_natCast]
  norm_num [div_pow,div_eq_mul_inv]

variable [IsUltrametricDist L]

private theorem coeff_small {m : L} (hm : m^7 = 2*5^6)
    {n : ℕ} (hn : n ≤ 7) (c : Fin n → ℚ_[2])
    (hc : ‖∑ i, algebraMap ℚ_[2] L (c i) * m^i.val‖ ≤ 1) (i : Fin n) : ‖c i‖ ≤ 1 := by
  classical
  by_cases hci : c i = 0
  · simp [hci]
  let S := Finset.univ.filter (fun j => c j ≠ 0)
  let f : Fin n → L := fun j => algebraMap ℚ_[2] L (c j) * m^j.val
  have hi : i ∈ S := by simp [S,hci]
  have hp : Set.Pairwise S (fun j k => ‖f j‖ ≠ ‖f k‖) := by
    intro j hj k hk hjk he
    have h7 := congrArg (fun x : ℝ => x^7) he
    change ‖algebraMap ℚ_[2] L (c j)*m^j.val‖^7 = ‖algebraMap ℚ_[2] L (c k)*m^k.val‖^7 at h7
    rw [size hm _ (Finset.mem_filter.mp hj).2,size hm _ (Finset.mem_filter.mp hk).2] at h7
    have hz := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective h7
    apply hjk
    exact Fin.ext (by omega)
  have hsum : ∑ j ∈ S, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn'
    have hh : c j = 0 := by simpa [S] using hn'
    simp [f,hh]
  have hi' : ‖f i‖ ≤ 1 := by
    have h := norm_sum_eq_sup'_of_pairwise_ne (f:=f) ⟨i,hi⟩ hp
    rw [hsum] at h
    exact (Finset.le_sup' (fun j => ‖f j‖) hi).trans (h ▸ hc)
  have h7 := pow_le_pow_left₀ (norm_nonneg _) hi' 7
  change ‖algebraMap ℚ_[2] L (c i)*m^i.val‖^7 ≤ (1:ℝ)^7 at h7
  rw [size hm _ hci,one_pow] at h7
  have hz : -(c i).valuation * 7 - (i.val:ℤ) ≤ 0 := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    simpa using h7
  rw [Padic.norm_eq_zpow_neg_valuation hci,Nat.cast_ofNat]
  simpa using (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : -(c i).valuation ≤ 0))

theorem approx {m z : L} (hm : m^7 = 2*5^6)
    (hz : z ∈ ℚ_[2]⟮m⟯) (hz' : ‖z‖ ≤ 1) :
    ∃ n : ℕ, ∃ a : Fin n → ℕ, ‖z - ∑ i, (a i:L)*m^i.val‖ ≤ 1/2 := by
  let f : ℚ_[2][X] := X^7 - C (2*5^6)
  have hf : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval m f = 0 := by
    rw [show f = X^7-C (2*5^6) from rfl,map_sub,map_pow,aeval_X,aeval_C,map_mul,map_pow,
      map_ofNat,map_ofNat,hm,sub_self]
  have hi : IsIntegral ℚ_[2] m := ⟨f,hf,he⟩
  let pb := IntermediateField.adjoin.powerBasis hi
  have hn : pb.dim ≤ 7 := by
    change (minpoly ℚ_[2] m).natDegree ≤ 7
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[2] m he) hf.ne_zero
    rw [show f = X^7-C (2*5^6) from rfl,natDegree_X_pow_sub_C] at h
    exact h
  let y : ℚ_[2]⟮m⟯ := ⟨z,hz⟩
  let c : Fin pb.dim → ℚ_[2] := pb.basis.repr y
  have hr : ∑ i, algebraMap ℚ_[2] L (c i) * m^i.val = z := by
    have h := congrArg (ℚ_[2]⟮m⟯).val (pb.basis.sum_repr y)
    rw [map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    rw [pb.basis_eq_pow,Algebra.smul_def,map_mul,map_pow,AlgHom.commutes]
    rfl
  have small := coeff_small hm hn c (by rwa [hr])
  have hex (i : Fin pb.dim) : ∃ a : ℕ, ‖c i - a‖ ≤ 1/2 := by
    let d : ℤ_[2] := ⟨c i,small i⟩
    obtain ⟨a,ha⟩ := PadicInt.denseRange_natCast.exists_dist_lt d (by norm_num : (0:ℝ)<1/2)
    rw [dist_eq_norm,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_natCast] at ha
    exact ⟨a,ha.le⟩
  choose a ha using hex
  refine ⟨pb.dim,a,?_⟩
  rw [←hr,←Finset.sum_sub_distrib]
  apply norm_sum_le_of_forall_le_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  intro i _
  rw [←sub_mul,←map_natCast (algebraMap ℚ_[2] L),←map_sub,norm_mul,norm_pow]
  have ht := norm_algebraMap L (c i - a i)
  rw [ht,norm_one,mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (mnorm hm).2.2.le)).trans (ha i)

end Fermat57.SepticApprox

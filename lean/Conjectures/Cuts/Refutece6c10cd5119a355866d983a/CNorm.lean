import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Remaining154
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.OctResults
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K48To49
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K52To53
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K57To57
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K61To61
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K63To63
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K65To65
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K67To67
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K69To69
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K71To71
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K73To73
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K75To75
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K77To77
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K79To79
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K81To81
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K83To83
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows2K85To85
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672
open Step672 (NoPower FinsetForm)
open Finset Oct
variable {k q : ℕ}

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem square_class (lo : 10 ≤ k) (hi : k ≤ 85) : Classified (k-1) 2 := by
  by_cases h : k≤43
  · exact small_square_class lo h
  have hx : 44 ≤ k := by omega
  interval_cases k
  · exact class_2_44
  · exact class_2_45
  · exact class_2_46
  · exact class_2_47
  · exact class_2_48
  · exact class_2_49
  · exact class_2_50
  · exact class_2_51
  · exact class_2_52
  · exact class_2_53
  · exact class_2_54
  · exact class_2_55
  · exact class_2_56
  · exact class_2_57
  · exact class_2_58
  · exact class_2_59
  · exact class_2_60
  · exact class_2_61
  · exact class_2_62
  · exact class_2_63
  · exact class_2_64
  · exact class_2_65
  · exact class_2_66
  · exact class_2_67
  · exact class_2_68
  · exact class_2_69
  · exact class_2_70
  · exact class_2_71
  · exact class_2_72
  · exact class_2_73
  · exact class_2_74
  · exact class_2_75
  · exact class_2_76
  · exact class_2_77
  · exact class_2_78
  · exact class_2_79
  · exact class_2_80
  · exact class_2_81
  · exact class_2_82
  · exact class_2_83
  · exact class_2_84
  · exact class_2_85

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem square_from_13 (lo : 13 ≤ k) : NoPower k 2 := by
  by_cases u : 86 ≤ k
  · exact above_85 u (by decide)
  have e := (square_class (by omega : 10≤k) (by omega)).square (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k)] at e

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem cube_from_8 (lo : 8≤ k) : NoPower k 3 := by
  by_cases u : 30 ≤ k
  · exact new_range (by unfold InTier;omega)
  exact medium_cube lo (by omega)

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem all_large_prime (hk : 4≤k) (hp : q.Prime) (lo : 5≤q) : NoPower k q := by
  by_cases short : k≤5
  · exact small_complete (by omega) hp (by omega)
  by_cases huge : 23≤q
  · exact any_from_23 hk huge
  by_cases tier : InTier k q
  · exact new_range tier
  have h : Listed q := by
    have f : ∀ i : Fin 23, i.val.Prime → 5 ≤ i.val →
        i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 := by decide +kernel
    exact f ⟨q,by omega⟩ hp lo
  apply listed_complete (by omega)
  unfold InTier at tier
  unfold Listed at h
  omega

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem all_from_13 {l : ℕ} (hk : 13≤k) (hl : 2≤l) : NoPower k l := by
  obtain ⟨q,hp,d⟩ := Nat.exists_prime_and_dvd (show l ≠ 1 by omega)
  apply Step672.of_dvd d
  by_cases q2 : q=2
  · rw [q2];exact square_from_13 hk
  by_cases q3 : q=3
  · rw [q3];exact cube_from_8 (by omega)
  have q4 : q≠4 := by rintro rfl;revert hp;decide
  exact all_large_prime (by omega) hp (by have := hp.two_le;omega)

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
def pairs10 : Finset (ℕ × ℕ) := Icc 6 12 ×ˢ {2} ∪ {4,6,7} ×ˢ {3}
set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem pairs10_size : pairs10.card=10 := by decide +kernel
set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
def Remaining10 : Prop := ∀ z ∈ pairs10, NoPower z.1 z.2

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem reduction10 (hr : Remaining10) : Remaining154 := by
  intro ⟨k,q⟩ hz
  simp only [ranges154,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton] at hz
  by_cases sm : (k,q) ∈ pairs10
  · exact hr _ sm
  simp only [pairs10,mem_product,mem_union,mem_Icc,mem_insert,mem_singleton] at sm
  by_cases h : q=2
  · rw [h];exact square_from_13 (by omega)
  by_cases h3 : q=3
  · rw [h3];exact cube_from_8 (by omega)
  exact listed_complete (by omega) (by omega)

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 100000 in
theorem finset_of_10 (hr : Remaining10) :
    True ↔ ∀ k l : ℕ, l > 1 → k ≥ 4 → FinsetForm k l :=
  finset_of_154 (reduction10 hr)
end Next672

end

section

noncomputable section
namespace Next672.C150
open MeasureTheory Module
open scoped Matrix

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
abbrev V := Fin 3 → ℝ
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
theorem small_vec (M : Mat) (r : V) (hr : ∀ i, 0 < r i) (det : M.det ≠ 0)
    (sm : |M.det| < ∏ i, r i) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ ∀ i, |(M *ᵥ fun j => (z j:ℝ)) i| ≤ r i := by
  let b := Pi.basisFun ℝ (Fin 3)
  let F := ZSpan.fundamentalDomain b
  let L := Submodule.span ℤ (Set.range b)
  let f := Matrix.toLin' M
  have df : LinearMap.det f=M.det := by simp [f]
  have ne : LinearMap.det f≠0 := by rwa [df]
  have fund : IsAddFundamentalDomain L.toAddSubgroup F volume :=
    ZSpan.isAddFundamentalDomain b volume
  let W : Set V := f ⁻¹' Set.Icc (-r) r
  have vol : volume W = ENNReal.ofReal (|M.det|⁻¹ * (2^3 * ∏ i, r i)) := by
    rw [show W=f ⁻¹' Set.Icc (-r) r from rfl, Measure.addHaar_preimage_linearMap _ ne,
      df,abs_inv,Real.volume_Icc_pi,ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Pi.neg_apply,sub_neg_eq_add,←two_mul]
    rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by norm_num) (hr i).le),
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have v : volume F * 2^finrank ℝ V < volume W := by
    have vF : volume F=1 := by
      rw [show F=ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) from rfl,
        ZSpan.fundamentalDomain_pi_basisFun,Real.volume_pi_Ico]
      simp
    rw [vol,vF,one_mul,finrank_pi,Fintype.card_fin]
    have pos := abs_pos.mpr det
    have ineq : (2:ℝ)^3 < |M.det|⁻¹ * (2^3 * ∏ i, r i) := by
      rw [←div_eq_inv_mul,lt_div_iff₀ pos]
      exact mul_lt_mul_of_pos_left sm (by norm_num)
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0< |M.det|⁻¹ * (2^3 * ∏ i, r i))).mpr ineq
  have symm (x : V) (h : x ∈ W) : -x ∈ W := by
    change -r ≤ f (-x) ∧ f (-x) ≤ r
    rw [map_neg]
    exact ⟨neg_le_neg h.2,neg_le.mp h.1⟩
  have cv : Convex ℝ W := (convex_Icc _ _).linear_preimage f
  have repr (x : L.toAddSubgroup) : ∃ z : Fin 3 → ℤ, (fun j => (z j:ℝ)) = (x:V) := by
    have m : (x:V) ∈ Submodule.span ℤ (Set.range b) := x.property
    rw [b.mem_span_iff_repr_mem ℤ] at m
    choose z hz using m
    refine ⟨z,?_⟩
    funext j
    simpa [b] using hz j
  have : Countable L.toAddSubgroup := by
    apply Function.Injective.countable (f:=fun x => (repr x).choose)
    intro x y e
    apply Subtype.ext
    dsimp only at e
    rw [←(repr x).choose_spec,←(repr y).choose_spec,e]
  obtain ⟨x,nx,hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund symm cv v
  obtain ⟨z,e⟩ := repr x
  refine ⟨z,?_,fun i => ?_⟩
  · intro zero
    apply nx
    apply Subtype.ext
    rw [←e,zero]
    funext j
    simp
  · rw [e,abs_le]
    exact ⟨hx.1 i,hx.2 i⟩
end Next672.C150
end

end

section

noncomputable section
namespace Next672.C150

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def norm3 {R : Type} [CommRing R] (x y z : R) : R :=
  x^3 + 45*y^3 + 75*z^3 - 45*(x*y*z)

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
def Rel {R : Type} [CommRing R] (a r u v w x y z : R) : Prop :=
  a*x-15*r*z=u^2+30*v*w ∧ a*y-r*x=2*u*v+5*w^2 ∧ a*z-3*r*y=2*u*w+3*v^2

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma norm_mul {R : Type} [CommRing R] (x y z a b c : R) :
    norm3 (x*a+15*(y*c+z*b)) (x*b+y*a+5*z*c) (x*c+z*a+3*y*b) =
      norm3 x y z * norm3 a b c := by unfold norm3;ring

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma norm_sq {R : Type} [CommRing R] (u v w : R) :
    norm3 (u^2+30*v*w) (2*u*v+5*w^2) (2*u*w+3*v^2) = norm3 u v w ^ 2 := by
  rw [sq (norm3 u v w),←norm_mul]
  congr 1 <;> ring

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma rel_norm {R : Type} [CommRing R] {a r u v w x y z : R} (e : Rel a r u v w x y z) :
    (a^3-45*r^3)*norm3 x y z=norm3 u v w ^ 2 := by
  rw [←norm_sq,←e.1,←e.2.1,←e.2.2]
  unfold norm3;ring

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
private lemma div3 {a : ℤ} (h : 3 ∣ a^3) : 3 ∣ a :=
  Int.prime_three.dvd_of_dvd_pow h

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
theorem norm_ne (u v w : ℤ) (nz : u≠0 ∨ v≠0 ∨ w≠0) : norm3 u v w ≠ 0 := by
  suffices h : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs+b.natAbs+c.natAbs ≤ n →
      norm3 a b c = 0 → a=0 ∧ b=0 ∧ c=0 by
    intro z
    obtain ⟨hu,hv,hw⟩ := h _ _ _ _ le_rfl z
    omega
  intro n
  induction n with
  | zero => intro a b c l _;omega
  | succ n ih =>
    intro a b c l h
    by_cases d : a=0 ∧ b=0 ∧ c=0
    · exact d
    unfold norm3 at h
    obtain ⟨i,rfl⟩ := div3 (a:=a) (by omega)
    have h1 : 9*i^3+15*b^3+25*c^3-45*(i*b*c)=0 := by linarith only [h]
    obtain ⟨k,rfl⟩ := div3 (a:=c) (by omega)
    have h2 : 3*i^3+5*b^3+225*k^3-45*(i*b*k)=0 := by linarith only [h1]
    obtain ⟨j,rfl⟩ := div3 (a:=b) (by omega)
    have z : norm3 i j k=0 := by unfold norm3;linarith only [h2]
    have := ih i j k (by omega) z
    omega

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 100000 in
lemma norm_quot_square {a r u v w x y z C : ℤ} (nc : C≠0) (e : a^3-45*r^3=C^2)
    (q : Rel a r u v w x y z) :
    ∃ m : ℤ, 0≤ m ∧ norm3 x y z=m^2 := by
  have he := rel_norm q
  rw [e] at he
  obtain ⟨s,hs⟩ := (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    (show C^2 ∣ norm3 u v w ^2 from ⟨_,he.symm⟩)
  rw [hs,mul_pow] at he
  refine ⟨|s|,abs_nonneg _,?_⟩
  rw [sq_abs]
  exact mul_left_cancel₀ (pow_ne_zero 2 nc) he

end Next672.C150
end

end

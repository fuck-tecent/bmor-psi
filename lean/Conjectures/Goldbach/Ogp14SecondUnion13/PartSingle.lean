import Conjectures.Goldbach.Ogp14SecondUnion13.PartInertia
import Conjectures.Goldbach.Ogp14SecondUnion13.PartFull
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Rho
import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Frob

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open OAI.NumberTheory.Transcendence Arith Local
open Artin ArtinLines Artin.Actions FiniteLevel DivisionAux Matrix
open scoped Classical
noncomputable section
namespace SecondUnion.Small
open SecondUnion.Geometry SecondUnion.Geometry.Auxiliary

variable {P : Fin 6 → E.Point} {l : Nat.Primes} (d : Division (W := W) P l)

lemma power_unip (σ : GQ) (hu : ∀ x, d.g σ (d.g σ x - x) = d.g σ x - x) :
    d.g (σ^l.val) = AddEquiv.refl _ := by
  have hg (n : ℕ) (x : V l.val) : d.g (σ ^ n) x = x + n • (d.g σ x - x) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_smul, add_zero]
      exact SixFields.Kummer.one_linear d.toLayer _
    | succ n ih =>
      rw [pow_succ', d.lin, ih, map_add, map_nsmul, hu, succ_nsmul]
      abel
  exact AddEquiv.ext fun x => (hg _ x).trans (by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod l.val), ZMod.natCast_self, zero_smul,add_zero]; rfl)

variable [Fact l.val.Prime]
def imageRep : GQ →* Shear.L l.val :=
  MonoidHom.mk' (fun σ => linear l.val (d.g σ)) (by
    intro σ τ
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    simp only [toLin'_apply,Units.val_mul,← mulVec_mulVec,linear_apply]
    exact d.lin σ τ x)

lemma action (σ : GQ) (x : V l.val) : (imageRep d σ).val *ᵥ x = d.g σ x :=
  linear_apply _ _

lemma det_all (a : Shear.L l.val) : ∃ c ∈ (imageRep d).range, c.val.det = a.val.det := by
  obtain ⟨p,hp,pr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (GeneralLinearGroup.det a).isUnit (max l.val 518717629)
  let : Fact p.Prime := ⟨pr⟩
  have hd : (red p).Δ ≠ 0 := mt (bad_unique p).mp (by omega)
  obtain ⟨σ,hσ,_⟩ := arith_Frob P d hd
    (Nat.not_dvd_of_pos_of_lt l.property.pos (by omega : l.val < p))
  refine ⟨_,⟨σ,rfl⟩,?_⟩
  change (LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).det = _
  rw [LinearMap.det_toMatrix',hσ]
  exact he


-- The two primes of multiplicative reduction are handled by different
-- Frobenius elements. Their characteristic polynomials have no root.
section
omit [Fact l.val.Prime]
lemma nonsplit_small {q : ℕ} [Fact q.Prime] (h : q = 3527) :
    ¬ IsSquare ((-4 : ZMod q)^2 - 4*5) := by
  subst q
  rw [show (-4:ZMod 3527)^2 - 4*5 = -4 by ring,
    ZMod.euler_criterion _ (by reduce_mod_char; exact of_decide_eq_true rfl : (-4:ZMod 3527) ≠ 0)]
  reduce_mod_char; exact of_decide_eq_true rfl

lemma nonsplit_large {q : ℕ} [Fact q.Prime] (h : q = 518717629) :
    ¬ IsSquare ((-10 : ZMod q)^2 - 4*31) := by
  subst q
  rw [show (-10:ZMod 518717629)^2 - 4*31 = -24 by ring,
    ZMod.euler_criterion _ (by reduce_mod_char; exact of_decide_eq_true rfl : (-24:ZMod 518717629) ≠ 0)]
  reduce_mod_char; exact of_decide_eq_true rfl
end

lemma special_nonsplit (h : l.val = 3527 ∨ l.val = 518717629) :
    ∃ σ, ¬ IsSquare ((imageRep d σ).val.trace^2 - 4*(imageRep d σ).val.det) := by
  rcases h with h | h
  · obtain ⟨σ,h₁,h₂⟩ := arith_5 P d (by omega)
    refine ⟨σ,?_⟩
    change ¬ IsSquare ((LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).trace^2 -
      4*(LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).det)
    rw [LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix',h₁,h₂]
    exact nonsplit_small h
  · obtain ⟨σ,h₁,h₂⟩ := arith_31 P d (by omega)
    refine ⟨σ,?_⟩
    change ¬ IsSquare ((LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).trace^2 -
      4*(LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).det)
    rw [LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix',h₁,h₂]
    exact nonsplit_large h

lemma regular_image (hl : 2 < l.val) :
    ∀ a, a ∈ (imageRep d).range := by
  obtain ⟨σ,hn,hu⟩ := bad_shear d hl
  let g := imageRep d σ
  have hg : g ≠ 1 := by
    intro he
    apply hn
    exact AddEquiv.ext fun x => (action d σ x).symm.trans (by change g.val *ᵥ x = x; rw [he,Units.val_one,one_mulVec])
  have ho : g^l.val = 1 := by
    unfold g
    rw [← map_pow]
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,action,power_unip d σ hu,Units.val_one,Matrix.toLin'_apply,one_mulVec]
    rfl
  obtain ⟨x,hx,hfix⟩ := Shear.fixed_of_order ho
  have hm : ∃ τ, Shear.D x (d.g τ x) ≠ 0 := by
    by_cases hne : l.val = 3527 ∨ l.val = 518717629
    · obtain ⟨τ,hτ⟩ := special_nonsplit d hne
      refine ⟨τ,?_⟩
      rw [← action]
      exact Shear.nonsplit hx hτ
    by_contra! H
    let U := Submodule.span (ZMod l.val) {x}
    have hU : ∀ τ : GQ, ∀ v ∈ U, d.g τ v ∈ U := by
      intro τ v hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨a,ha⟩ := Shear.eq_smul hx (H τ)
      rw [ZMod.map_smul,ha,smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    rcases irreducible d hl hne U hU with e|e
    · exact hx (Submodule.span_singleton_eq_bot.mp e)
    have he : Module.finrank (ZMod l.val) U = 1 := finrank_span_singleton hx
    have ht : Module.finrank (ZMod l.val) U = 2 := by rw [e,finrank_top]; simp
    exact (by decide : (1:ℕ) ≠ 2) (he.symm.trans ht)
  obtain ⟨τ,hτ⟩ := hm
  exact Shear.of_shears _ ⟨σ,rfl⟩ hg ho (show imageRep d τ ∈ (imageRep d).range from ⟨τ,rfl⟩)
    hx hfix (by rw [action]; exact hτ) (det_all d)

omit [Fact l.val.Prime] in
theorem single : Function.Surjective d.g := by
  by_cases he : l.val = 2
  · obtain rfl : l = two := Subtype.ext he
    exact two_full d
  let : Fact l.val.Prime := ⟨l.property⟩
  have hf : ∀ a, a ∈ (imageRep d).range := by
    exact regular_image d (lt_of_le_of_ne l.property.two_le (Ne.symm he))
  intro a
  obtain ⟨σ,hσ⟩ := hf (linear _ a)
  exact ⟨σ,AddEquiv.ext fun x => (action d σ x).symm.trans (by rw [hσ,linear_apply])⟩

end SecondUnion.Small

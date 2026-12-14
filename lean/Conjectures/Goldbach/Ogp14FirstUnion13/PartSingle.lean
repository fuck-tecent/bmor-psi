import Conjectures.Goldbach.Ogp14FirstUnion13.PartInertia
import Conjectures.Goldbach.Ogp14FirstUnion13.PartFull

open OAI.NumberTheory.Transcendence Arith Local
open Artin ArtinLines Artin.Actions FiniteLevel DivisionAux Matrix
open scoped Classical
noncomputable section
namespace FirstUnion.Small
open FirstUnion.Geometry FirstUnion.Geometry.Auxiliary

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
    (GeneralLinearGroup.det a).isUnit (max l.val 7647224363)
  let : Fact p.Prime := ⟨pr⟩
  have hd : (red p).Δ ≠ 0 := mt (bad_unique p).mp (by omega)
  obtain ⟨σ,hσ,_⟩ := arith_Frob P d hd
    (Nat.not_dvd_of_pos_of_lt l.property.pos (by omega : l.val < p))
  refine ⟨_,⟨σ,rfl⟩,?_⟩
  change (LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).det = _
  rw [LinearMap.det_toMatrix',hσ]
  exact he

lemma of_big (h : Shear.big (imageRep d).range) : ∀ a, a ∈ (imageRep d).range := by
  obtain ⟨hc,b,hb,hn⟩ := h
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' l.val hc
  have hne : g.val ≠ 1 := fun he =>
    l.property.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr (Subtype.ext he)))
  have ho : g.val^l.val = 1 := by
    have h := pow_orderOf_eq_one g
    rw [hg] at h
    rw [← Subgroup.coe_pow,h]; rfl
  obtain ⟨x,hx,hfix⟩ := Shear.fixed_of_order ho
  exact Shear.of_shears _ g.property hne ho hb hx hfix (Shear.nonsplit hx hn) (det_all d)

lemma at_bad (hl : l.val = 7647224363) : Shear.big (imageRep d).range := by
  have hq : 1000000 < l.val := by omega
  have h : 11 < l.val := by omega
  obtain ⟨σ,h₁,h₂⟩ := arith_5 P d h
  obtain ⟨τ,h₃,h₄⟩ := arith_11 P d h
  let G := (imageRep d).range
  let A : G := ⟨imageRep d σ,σ,rfl⟩
  let B : G := ⟨imageRep d τ,τ,rfl⟩
  have a : A.val.val.det = 5 ∧ A.val.val.trace = -4 := by
    change (LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).det = 5 ∧
      (LinearMap.toMatrix' ((d.g σ).toAddMonoidHom.toZModLinearMap l.val)).trace = -4
    rw [LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix']
    exact ⟨h₁,h₂⟩
  have b : B.val.val.det = 11 ∧ B.val.val.trace = -6 := by
    change (LinearMap.toMatrix' ((d.g τ).toAddMonoidHom.toZModLinearMap l.val)).det = 11 ∧
      (LinearMap.toMatrix' ((d.g τ).toAddMonoidHom.toZModLinearMap l.val)).trace = -6
    rw [LinearMap.det_toMatrix',← Matrix.trace_toLin'_eq,Matrix.toLin'_toMatrix']
    exact ⟨h₃,h₄⟩
  have hb : IsSquare (B.val.val.trace^2 - 4*B.val.val.det) := by
    have he : IsSquare (-2 : ZMod l.val) := by
      rw [FiniteField.isSquare_neg_two_iff,ZMod.card,hl]; decide
    rw [b.1,b.2,show (-6:ZMod l.val)^2 - 4*11 = -2 * 2^2 by ring]
    exact he.mul ⟨2,sq _⟩
  have ha : ¬IsSquare (A.val.val.trace^2 - 4*A.val.val.det) := by
    have he : ¬ IsSquare (-1 : ZMod l.val) := by
      rw [FiniteField.isSquare_neg_one_iff,ZMod.card,hl]; decide
    have ht : (2:ZMod l.val) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    rintro ⟨r,hr⟩
    rw [a.1,a.2] at hr
    apply he
    refine ⟨r/2,?_⟩
    field_simp
    linear_combination hr
  exact ⟨dickson G B A hb ha (nonscalar hq _ (.inr b)) (nonscalar hq _ (.inl a)) h,
    A.val,A.property,ha⟩

lemma regular_image (hl : 2 < l.val) (hne : l.val ≠ 7647224363) :
    ∀ a, a ∈ (imageRep d).range := by
  obtain ⟨σ,hn,hu⟩ := bad_shear d hl hne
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
    by_cases h : l.val = 7647224363
    · exact of_big d (at_bad d h)
    exact regular_image d (lt_of_le_of_ne l.property.two_le (Ne.symm he)) h
  intro a
  obtain ⟨σ,hσ⟩ := hf (linear _ a)
  exact ⟨σ,AddEquiv.ext fun x => (action d σ x).symm.trans (by rw [hσ,linear_apply])⟩

end FirstUnion.Small

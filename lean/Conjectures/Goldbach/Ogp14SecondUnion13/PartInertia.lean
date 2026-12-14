import Conjectures.Goldbach.Ogp14SecondUnion13.PartBad
import Conjectures.Goldbach.Ogp14FirstUnion13.PartSignal

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open OAI.NumberTheory.Transcendence Arith Local
open Artin ArtinLines Artin.Actions FiniteLevel DivisionAux WeierstrassCurve SixFields
open scoped Classical
noncomputable section
namespace SecondUnion.Small

variable {P : Fin 6 → E.Point} {l : Nat.Primes} (d : Division (W := W) P l)

lemma local_vector {p : Nat.Primes} (ι : EmbP p)
    {x y : K p.val} (h : (W.baseChange (K p.val)).toAffine.Nonsingular x y)
    (ht : l.val • Affine.Point.some _ _ h = 0) :
    ∃ v : V l.val, v ≠ 0 ∧ ∀ s : GQp p.val,
      d.g (resQ ι s) v = v ↔ s x = x ∧ s y = y := by
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  obtain ⟨U,hu⟩ := Bad.transfer (W := W) (p := p.val) ι l _ ht
  have ht' : l.val • U = 0 := by
    apply extend_inj W ι
    rw [map_nsmul,hu,map_zero]; exact ht
  obtain ⟨v,rfl⟩ := (d.torsion _).mpr ht'
  refine ⟨v,fun he => Affine.Point.some_ne_zero h (hu.symm.trans
    (by rw [he,map_zero,map_zero]; rfl)),fun s => ?_⟩
  have hcomm : extend W ι (act W (resQ ι s) (d.t v)) =
      extend W s.toRingEquiv.toRingHom (extend W ι (d.t v)) := by
    cases d.t v with
    | zero => rfl
    | some a b hab =>
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨resQ_apply ι s a,resQ_apply ι s b⟩
  rw [← d.inj.eq_iff,← d.onTorsion,← (extend_inj W ι).eq_iff,hcomm,hu]
  apply Iff.of_eq; exact Affine.Point.some.injEq _ _ _ _ _ _

lemma semistable (p : Nat.Primes) (hpl : p.val ≠ l.val)
    (ι : EmbP p) (s : GQp p.val) (hs : s ∈ inertia p.val) :
    ∀ x, d.g (resQ ι s) (d.g (resQ ι s) x - x) = d.g (resQ ι s) x - x := by
  let : (Artin.Rational W).IsElliptic := curve_elliptic
  let : Fact l.val.Prime := ⟨l.property⟩
  by_cases hp : (red p.val).Δ = 0
  · have hbad := (bad_unique _).mp hp
    let F := W.baseChange (K p.val)
    have : F.IsElliptic := DivisionAux.elliptic
    have := integralW W p.val
    have hr : Bad.Residual ((integralModel (O p.val) F).map (IsLocalRing.residue (O p.val))) l.val := by
      unfold F
      rw [integral_model,base_twice]
      rcases hbad with h | h
      · exact Nodal.smooth h l hpl
      · exact NodalOther.smooth h l hpl
    have hl : ¬ p.val ∣ l.val := fun hd =>
      hpl ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp hd)
    obtain ⟨x,y,h,ht,hfix⟩ := Bad.fixed_coords F hl hr
    obtain ⟨v,hv,hv'⟩ := local_vector d ι h ht
    exact LocalDifferent.inertia_fixed_unipotent d ι hpl s hs hv
      ((hv' s).mpr (hfix s hs (base_twice _)))
  obtain ⟨R⟩ := red_exists (W := W) hp
  have hl : ¬ p.val ∣ l.val := fun hd =>
    hpl ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp hd)
  intro x
  rw [(unram P d R hl ι s hs).1]
  rfl

lemma bad_shear_left (hl : 2 < l.val) (hne : l.val ≠ 3527) :
    ∃ σ : GQ, d.g σ ≠ AddEquiv.refl _ ∧
      ∀ x, d.g σ (d.g σ x - x) = d.g σ x - x := by
  let p : Nat.Primes := ⟨3527,bad_prime⟩
  let : Fact p.val.Prime := ⟨p.property⟩
  let ι := Prime.PIT.Cyclic.emb p
  obtain ⟨x,y,h,ht,hmove⟩ := Nodal.ramified (p := p.val) rfl l (Ne.symm hne) hl
  obtain ⟨v,_,hv⟩ := local_vector d ι h ht
  by_contra hn
  apply hmove
  intro s hs
  apply (hv s).mp
  by_contra hm
  exact hn ⟨_,fun he => hm (by rw [he]; rfl),semistable d p (Ne.symm hne) ι s hs⟩

lemma bad_shear_right (hl : 2 < l.val) (hne : l.val ≠ 518717629) :
    ∃ σ : GQ, d.g σ ≠ AddEquiv.refl _ ∧
      ∀ x, d.g σ (d.g σ x - x) = d.g σ x - x := by
  let p : Nat.Primes := ⟨518717629,other_prime⟩
  let : Fact p.val.Prime := ⟨p.property⟩
  let ι := Prime.PIT.Cyclic.emb p
  obtain ⟨x,y,h,ht,hmove⟩ := NodalOther.ramified (p := p.val) rfl l (Ne.symm hne) hl
  obtain ⟨v,_,hv⟩ := local_vector d ι h ht
  by_contra hn
  apply hmove
  intro s hs
  apply (hv s).mp
  by_contra hm
  exact hn ⟨_,fun he => hm (by rw [he]; rfl),semistable d p (Ne.symm hne) ι s hs⟩

lemma bad_shear (hl : 2 < l.val) :
    ∃ σ : GQ, d.g σ ≠ AddEquiv.refl _ ∧
      ∀ x, d.g σ (d.g σ x - x) = d.g σ x - x := by
  by_cases h : l.val = 3527
  · exact bad_shear_right d hl (by omega)
  exact bad_shear_left d hl h

lemma irreducible (hl : 2 < l.val) (hne : ¬ (l.val = 3527 ∨ l.val = 518717629)) [Fact l.val.Prime] :
    SixFields.Kummer.NoLine d.toLayer := by
  let ι := Prime.PIT.Cyclic.emb l
  have hs := SixFields.Kummer.local_shape d hl (mt (bad_unique l.val).mp hne) ι
  intro U hU
  by_contra! h
  obtain ⟨χ,hχ⟩ := SixFields.Kummer.signal_of_line _ ι hs U hU h.1 h.2
  have hu : ∀ p : Nat.Primes, UnramifiedAt p (fun σ => χ σ = 1) := by
    intro p κ s hs
    by_cases he : p = l
    · subst p
      obtain ⟨g,rfl⟩ := exists_gq_comp ι κ
      rw [resQ_pre,map_mul,map_mul,hχ.at_l s hs,mul_one,← map_mul,inv_mul_cancel,map_one]
    exact hχ.unip _ (semistable d p (fun e => he (Subtype.ext e)) κ s hs)
  obtain ⟨σ,hσ⟩ := no_fixed d
  obtain ⟨v,hv,hfix⟩ := hχ.fixed σ (SixFields.Kummer.char_trivial χ hχ.lc hu σ)
  exact hv (hσ v hfix)

end SecondUnion.Small

import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.D2
import Conjectures.Erdos.MerelGeometricProjector.D3
import Conjectures.Erdos.MerelGeometricProjector.Normal

namespace MGPAuxMerelDifferential

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm
open scoped nonZeroDivisors

noncomputable section

variable {k : CommRingCat.{0}} {X U Y : Over (Spec k)} {G : GroupLaw X} {H : GroupLaw Y}
    {B K : Type} [Field K] [CommRing B] [IsDomain B] [Algebra B K] [IsFractionRing B K]

abbrev ar (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)

lemma proper_lift [ValuationRing B] [IsProper Y.hom]
    {w : k ⟶ CommRingCat.of B} {κ : k ⟶ CommRingCat.of K}
    (hg : w ≫ ar B K = κ) (x : aff κ ⟶ Y) :
    ∃ y : aff w ⟶ Y, sc (ar B K) hg ≫ y = x := by
  have hu : UniversallyClosed Y.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hu
  let s : ValuativeCommSq Y.hom := {
    R := B
    K := K
    i₁ := x.left
    i₂ := Spec.map w
    commSq := ⟨by
      change x.left ≫ Y.hom = Spec.map (ar B K) ≫ Spec.map w
      rw [← Spec.map_comp,hg]
      exact Over.w x⟩ }
  have hl : s.commSq.HasLift := hu.1 s
  exact ⟨Over.homMk s.commSq.lift s.commSq.fac_right,
    Over.OverMorphism.ext s.commSq.fac_left⟩

variable (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (o : Origin H) (hH : Pulls H) (F : U ⟶ Y)

def coef {A : CommRingCat.{0}} {u : k ⟶ A} (hG : Pulls G) (hH : Pulls H)
    (x : aff u ⟶ U) (z : o.R) : A :=
  o.coeff hH (grad d i H F hG x) (red_grad d i H hH F hG x) z

lemma coef_map {A C : CommRingCat.{0}} {u : k ⟶ A} {v : k ⟶ C}
    (hG : Pulls G) (hH : Pulls H) (f : A ⟶ C) (hf : u ≫ f = v)
    (x : aff u ⟶ U) (z : o.R) :
    f (coef d i o F hG hH x z) = coef d i o F hG hH (sc f hf ≫ x) z :=
  o.coeff_map hH f hf _ _ _ _ (ext_grad d i H hH F hG f hf x) z

lemma coef_val [ValuationRing B] [IsProper Y.hom] {w : k ⟶ CommRingCat.of B}
    {κ : k ⟶ CommRingCat.of K} (hG : Pulls G) (hH : Pulls H)
    (hg : w ≫ ar B K = κ) (x : aff κ ⟶ U) (b : Axis w)
    (hx : ∃ y : aff w ⟶ X, sc (ar B K) hg ≫ y = x ≫ i ∧
      b.pt ≫ y = shift d y) (z : o.R) :
    ∃ t : B, algebraMap B K t = coef d i o F hG hH x z := by
  obtain ⟨y,hy,hb⟩ := hx
  obtain ⟨c,hc⟩ := Axis.extend B⁰ hg b
  obtain ⟨r,hr⟩ := proper_lift hg (x ≫ F)
  refine ⟨o.coeff hH (b.diff H r) (b.red_diff H hH r) z,?_⟩
  have he : extD (ar B K) hg ≫ b.diff H r = grad d i H F hG x := by
    rw [Axis.diff_pull H hH hg hc,hr]
    apply Axis.diff_grad hG
    rw [← hy]
    exact Axis.shift_pull hG d hg hc hb
  exact o.coeff_map hH (ar B K) hg _ _ _ _ he z

set_option maxHeartbeats 1700000 in
lemma coef_chart [IsProper Y.hom] {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Algebra A K] [IsFractionRing A K]
    {u : k ⟶ CommRingCat.of A} {κ : k ⟶ CommRingCat.of K}
    (hG : Pulls G) (hH : Pulls H) (x : aff κ ⟶ U)
    (j : aff u ⟶ X) [IsOpenImmersion j.left] (hf : u ≫ ar A K = κ)
    (hx : sc (ar A K) hf ≫ j = x ≫ i) (z : o.R) :
    ∃ a : A, algebraMap A K a = coef d i o F hG hH x z := by
  obtain ⟨a,ha⟩ := Axis.chart hG d j
  apply MGPAuxMerelAffine.normal_test A
  intro p hp
  let C := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  change ValuationRing C → _ ∈ C
  intro hv
  let w := u ≫ ar A C
  have he : ar A C ≫ ar C K = ar A K :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  have hg : w ≫ ar C K = κ := by unfold w; rw [Category.assoc,he,hf]
  obtain ⟨b,hb⟩ := Axis.extend p.primeCompl (w := w) rfl a
  have hxy : sc (ar C K) hg ≫ sc (ar A C) (u := u) rfl ≫ j = x ≫ i := by
    rw [← Category.assoc,sc_comp]
    have hsc : sc (ar A C ≫ ar C K) (u := u) (v := κ)
        (by rw [he,hf]) = sc (ar A K) hf := by
      apply Over.OverMorphism.ext
      exact congrArg (fun q : CommRingCat.of A ⟶ CommRingCat.of K => Spec.map q) he
    rw [hsc,hx]
  obtain ⟨r,hr⟩ := coef_val d i o F hG hH hg x b
    ⟨_,hxy,Axis.shift_pull hG d rfl hb ha⟩ z
  change (r : K) = _ at hr
  rw [← hr]
  exact r.property

end
end MGPAuxMerelDifferential

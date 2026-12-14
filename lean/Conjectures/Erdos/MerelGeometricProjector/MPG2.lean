import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.MPG1

namespace MGPAuxMerelFamily

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential.BC

noncomputable section
variable {S : Scheme.{0}} {X q U : Over S}

lemma encode_square (G : GroupLaw X) (hG : Pulls G)
    (n : ℕ) (e : base X q.hom ⟶ base X q.hom)
    (he : let _ := law X q.hom G (base X q.hom); e ≫ e = n • e)
    (t : U ⟶ q) (x : U ⟶ X) :
    let _ := G U
    encode e U t (encode e U t x) = n • encode e U t x := by
  let _ := G U
  let _ : ∀ W, AddCommGroup (W ⟶ base X q.hom) := law X q.hom G
  obtain ⟨z,rfl⟩ := (transport X t).surjective x
  dsimp only
  rw [encode_eta,encode_eta,Category.assoc,he]
  have h : z ≫ (n • e) = n • (z ≫ e) :=
    map_nsmul (pull _ (pulls q.hom G hG) z) n e
  rw [h]
  exact map_nsmul (tr G hG t) n (z ≫ e)

lemma encode_nondeg (G : GroupLaw X) (hG : Pulls G)
    (n : ℕ) (e : base X q.hom ⟶ base X q.hom)
    (h₀ : let _ := law X q.hom G (base X q.hom); e ≠ 0)
    (h₁ : let _ := law X q.hom G (base X q.hom); e ≠ n • 𝟙 _) :
    ∃ (T : Over S) (p : T ⟶ q) (x : T ⟶ X),
      let _ := G T
      encode e T p x ≠ 0 ∧ encode e T p x ≠ n • x := by
  let B := base X q.hom
  let T := res q.hom B
  let p : T ⟶ q := apex q.hom B
  let z : viewed p ⟶ B := 𝟙 B
  let _ := G T
  let _ := law X q.hom G (viewed p)
  let x := transport X p z
  refine ⟨T,p,x,?_,?_⟩
  · intro h
    unfold x at h
    rw [encode_eta] at h
    have hh := (tr G hG p).injective (h.trans (map_zero (tr G hG p)).symm)
    exact h₀ ((Category.id_comp e).symm.trans hh)
  · intro h
    unfold x at h
    rw [encode_eta] at h
    have hh := (tr G hG p).injective (h.trans (map_nsmul (tr G hG p) n z).symm)
    exact h₁ ((Category.id_comp e).symm.trans hh)

end
end MGPAuxMerelFamily

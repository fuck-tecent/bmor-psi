import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.MarkedBaseChange
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Rigidity

namespace PsiFibre
open CategoryTheory AlgebraicGeometry PsiFibreCoordinates
noncomputable section
variable {K : Type} [Field K] {Y : Scheme.{0}} {hy : Y ⟶ SpecK K}

theorem ratBase_unique (f g : SpecK K ⟶ SpecK ℚ) : f = g := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective f
  obtain ⟨b,rfl⟩ := Spec.map_surjective g
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_rat a.hom b.hom))

theorem markedIsoCode (g : SpecK K ⟶ SpecK ℚ) (i : Y ⟶ PolyLine ℚ)
    (sq : IsPullback i hy (PolyLine ℚ ↘ SpecK ℚ) g)
    (ys : Fin 3 → Pt K Y hy) (hs : ∀ j, i (centre (ys j).1) ∈ markSet ℚ) :
    ∃ (e : Y ≅ PolyLine K) (a : Fin 3 → Fin 3),
      e.hom ≫ changeLine g = i ∧ e.hom ≫ PolyLine K ↘ SpecK K = hy ∧
      ∀ j, (ys j).1 ≫ e.hom = standardMark K (a j) := by
  let e := sq.isoIsPullback _ _ (changeLine_sq g)
  have h₁ : e.hom ≫ changeLine g = i := sq.isoIsPullback_hom_fst ..
  have h₂ : e.hom ≫ PolyLine K ↘ SpecK K = hy := sq.isoIsPullback_hom_snd ..
  have h (j : Fin 3) : ∃ k, (ys j).1 ≫ e.hom = standardMark K k := by
    have hm : centre ((ys j).1 ≫ e.hom) ∈ markSet K := by
      rw [← preimage_markSet g]
      change (e.hom ≫ changeLine g) (centre (ys j).1) ∈ markSet ℚ
      rw [h₁]
      exact hs j
    obtain ⟨k,hk⟩ := hm
    exact ⟨k, section_ext _ (by rw [Category.assoc, h₂, (ys j).2]) (standardMark_over _) hk.symm⟩
  exact ⟨e, fun j => (h j).choose,h₁,h₂,fun j => (h j).choose_spec⟩

theorem markedIso_unique (ys : Fin 3 → Pt K Y hy) (hinj : Function.Injective ys)
    {a : Fin 3 → Fin 3} (e d : Y ≅ PolyLine K)
    (he : e.hom ≫ PolyLine K ↘ SpecK K = hy) (hd : d.hom ≫ PolyLine K ↘ SpecK K = hy)
    (ha : ∀ j, (ys j).1 ≫ e.hom = standardMark K (a j))
    (hb : ∀ j, (ys j).1 ≫ d.hom = standardMark K (a j)) : e.hom = d.hom := by
  have hin : Function.Injective a := by
    intro j k h
    apply hinj
    apply Subtype.ext
    exact (cancel_mono e.hom).mp ((ha j).trans ((congrArg (standardMark K) h).trans (ha k).symm))
  let l := e.symm ≪≫ d
  have hh : l.hom ≫ PolyLine K ↘ SpecK K = PolyLine K ↘ SpecK K := by
    change (e.inv ≫ d.hom) ≫ _ = _
    rw [Category.assoc, hd, ← he, e.inv_hom_id_assoc]
  have hf (k : Fin 3) : standardMark K k ≫ l.hom = standardMark K k := by
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hin k
    change standardMark K (a j) ≫ e.inv ≫ d.hom = _
    rw [← ha j, Category.assoc, e.hom_inv_id_assoc, hb j, ha j]
  have hid := rigidTriple l hh hf
  have eq := congrArg (fun v : PolyLine K ⟶ PolyLine K => e.hom ≫ v) hid
  simpa [l] using eq.symm

theorem finiteModuli (x : Pt K Y hy) (ys : Fin 3 → Pt K Y hy) (hinj : Function.Injective ys) :
    {q : SpecK K ⟶ PolyLine ℚ | ∃ i : Y ⟶ PolyLine ℚ,
      IsPullback i hy (PolyLine ℚ ↘ SpecK ℚ) (q ≫ PolyLine ℚ ↘ SpecK ℚ) ∧
      x.1 ≫ i = q ∧ ∀ j, i (centre (ys j).1) ∈ markSet ℚ}.Finite := by
  classical
  let S := {q : SpecK K ⟶ PolyLine ℚ | ∃ i : Y ⟶ PolyLine ℚ,
      IsPullback i hy (PolyLine ℚ ↘ SpecK ℚ) (q ≫ PolyLine ℚ ↘ SpecK ℚ) ∧
      x.1 ≫ i = q ∧ ∀ j, i (centre (ys j).1) ∈ markSet ℚ}
  change Finite S
  by_cases hh : Nonempty S
  · let g := hh.some.val ≫ PolyLine ℚ ↘ SpecK ℚ
    have record (q : S) : ∃ (e : Y ≅ PolyLine K) (a : Fin 3 → Fin 3),
        x.1 ≫ e.hom ≫ changeLine g = q.val ∧ e.hom ≫ PolyLine K ↘ SpecK K = hy ∧
        ∀ j, (ys j).1 ≫ e.hom = standardMark K (a j) := by
      obtain ⟨i,hs,hx,hm⟩ := q.prop
      rw [ratBase_unique (q.val ≫ PolyLine ℚ ↘ SpecK ℚ) g] at hs
      obtain ⟨e,a,he,hd,ha⟩ := markedIsoCode g i hs ys hm
      exact ⟨e,a,he ▸ hx,hd,ha⟩
    choose e a hx he ha using record
    apply Finite.of_injective a
    intro p q h
    have heq := markedIso_unique ys hinj (e p) (e q) (he p) (he q) (ha p) (h ▸ ha q)
    apply Subtype.ext
    rw [← hx p, ← hx q, heq]
  · exact @Finite.of_subsingleton S ⟨fun p => (hh ⟨p⟩).elim⟩

end
end PsiFibre

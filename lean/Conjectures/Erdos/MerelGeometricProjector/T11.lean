import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T10

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

set_option maxHeartbeats 2500000 in
lemma Frame.trace_move (F : Frame G i x δ a)
    [IsAlgClosed Ω] [IsAlgClosed B] [Fintype (Emb a s)] [Nonempty (Emb a s)]
    [IsIntegral (Fiber Y (κ ≫ s)).left] [Mono x.left]
    (hG : Pulls G) (hH : Pulls H) (hi : Linear H G i)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (r : aff κ ⟶ Y)
    (hr : let _ := H (aff (κ ≫ s))
      sc s (u := κ) rfl ≫ r = ∑ σ : Emb a s, conjugate F.ha F.y σ)
    (p : aff ((κ ≫ s) ≫ w) ⟶ Fiber Y (κ ≫ s))
    (hp : center p = genericPoint (Fiber Y (κ ≫ s)).left)
    (he : p ≫ stem Y (κ ≫ s) = sc w (u := κ ≫ s) rfl) :
    let _ := G (aff ((κ ≫ s) ≫ w))
    let _ := H (aff ((κ ≫ s) ≫ w))
    let t := p ≫ coord Y (κ ≫ s)
    let b := sc w (u := κ ≫ s) rfl ≫ sc s (u := κ) rfl
    ∃ c : aff ((κ ≫ s) ≫ w) ⟶ aff κ,
      c ≫ x = b ≫ x + t ≫ i ∧
      c ≫ r = b ≫ r + Fintype.card (Emb a s) • t := by
  classical
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let t := p ≫ coord Y (κ ≫ s)
  let b := sc w (u := κ ≫ s) rfl ≫ sc s (u := κ) rfl
  choose ρ hρ hv ht using F.moves H hH p hp he
  have hκ (σ) : κ ≫ a ≫ ρ σ = (κ ≫ s) ≫ w := by rw [← Category.assoc,F.ha,hρ]
  have hm (σ) : sc (a ≫ ρ σ) (hκ σ) ≫ x = b ≫ x + t ≫ i := by
    unfold b
    rw [sc_comp]
    exact F.shift hG hi σ t _ (hρ σ) (hv σ) (ht σ)
  let σ₀ := Classical.arbitrary (Emb a s)
  let c := sc (a ≫ ρ σ₀) (hκ σ₀)
  refine ⟨c,hm σ₀,?_⟩
  have _ : Mono x := Over.mono_of_mono_left x
  have hconst (σ) : a ≫ ρ σ = a ≫ ρ σ₀ :=
    sc_ext _ _ (hκ σ) (hκ σ₀) ((cancel_mono x).mp ((hm σ).trans (hm σ₀).symm))
  obtain ⟨j,hj⟩ := emb_lift hs (a ≫ ρ σ₀)
  have hu : (κ ≫ s) ≫ j = (κ ≫ s) ≫ w := by rw [Category.assoc,hj,hκ]
  have hc : sc j hu ≫ sc s (u := κ) rfl = c := by
    apply Over.OverMorphism.ext
    change Spec.map j ≫ Spec.map s = Spec.map (a ≫ ρ σ₀)
    rw [← Spec.map_comp,hj]
  have hsum := reindex H hH F.ha F.y halg j hu ρ
    (fun σ => (hconst σ).trans hj.symm) (F.inj ρ hv) hρ
  change c ≫ r = b ≫ r + Fintype.card (Emb a s) • t
  rw [← hc,Category.assoc (sc j hu),hr,hsum]
  unfold b
  rw [Category.assoc (sc w (u := κ ≫ s) rfl),hr,sum_move H hH]
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,add_comm]

end
end MGPAuxMerelDifferential.Trace

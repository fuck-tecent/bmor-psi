import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingularClassify
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingular
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicAcnodal
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSmooth

namespace Conjectures.Goldbach.GreenTao2013

private lemma collinear3_actRP2_iff (g : GL3) (p1 p2 p3 : RP2) :
    collinear3 (actRP2 g p1) (actRP2 g p2) (actRP2 g p3) ↔ collinear3 p1 p2 p3 := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨actLine g.inv l, ?_, ?_, ?_⟩
    · have := (incident_actRP2 g.inv (actRP2 g p1) l).mpr h1
      rwa [actRP2_inv_left] at this
    · have := (incident_actRP2 g.inv (actRP2 g p2) l).mpr h2
      rwa [actRP2_inv_left] at this
    · have := (incident_actRP2 g.inv (actRP2 g p3) l).mpr h3
      rwa [actRP2_inv_left] at this
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨actLine g l,
      (incident_actRP2 g p1 l).mpr h1,
      (incident_actRP2 g p2 l).mpr h2,
      (incident_actRP2 g p3 l).mpr h3⟩

private lemma incident_join_actRP2_inv (g : GL3) (p q1 q2 : RP2) (hne : q1 ≠ q2) :
    incident p (join (actRP2 g.inv q1) (actRP2 g.inv q2)) ↔
      incident (actRP2 g p) (join q1 q2) := by
  rw [← actLine_join g.inv hne]
  conv_lhs => rw [← actRP2_inv_left g p]
  exact incident_actRP2 g.inv (actRP2 g p) (join q1 q2)

private lemma evalCubic_smul_form (c : ℝ) (F : CubicForm) (v : Vec3) :
    evalCubic (c • F) v = c * evalCubic F v := by
  simp only [evalCubic, Pi.smul_apply, smul_eq_mul]
  ring

private lemma isSmoothCubic_of_pullback_smul {F F0 : CubicForm} {g : GL3} {c : ℝ}
    (hsmooth : IsSmoothCubic F)
    (heq : pullbackCubic g.inv.mat F = c • F0) : IsSmoothCubic F0 := by
  intro q hsing
  apply hsmooth (actRP2 g.inv q)
  have hpb := (isSingularCubic_pullback_inv g F (actRP2 g.inv q)).mp
  rw [actRP2_inv_right, heq] at hpb
  apply hpb
  have hgx : (gradCubic (c • F0) (repVec q)).1 = c * (gradCubic F0 (repVec q)).1 := by
    simp [gradCubic]; ring
  have hgy : (gradCubic (c • F0) (repVec q)).2.1 = c * (gradCubic F0 (repVec q)).2.1 := by
    simp [gradCubic]; ring
  have hgz : (gradCubic (c • F0) (repVec q)).2.2 = c * (gradCubic F0 (repVec q)).2.2 := by
    simp [gradCubic]; ring
  have h0x : (gradCubic F0 (repVec q)).1 = 0 := congrArg (fun v => v.1) hsing
  have h0y : (gradCubic F0 (repVec q)).2.1 = 0 := congrArg (fun v => v.2.1) hsing
  have h0z : (gradCubic F0 (repVec q)).2.2 = 0 := congrArg (fun v => v.2.2) hsing
  exact Prod.ext (by rw [hgx, h0x, mul_zero])
    (Prod.ext (by rw [hgy, h0y, mul_zero]) (by rw [hgz, h0z, mul_zero]))

theorem cubic_normal_form_classification (F : CubicForm) (hF : IsIrredCubic F) :
    (IsSmoothCubic F ∧
      ∃ (g : GL3) (c a b d : ℝ), c ≠ 0 ∧
        pullbackCubic g.inv.mat F = c • weierstrassCubic a b d) ∨
    (∃ p0 : RP2, IsSingularCubic F p0 ∧
      ((∃ (g : GL3) (c : ℝ), c ≠ 0 ∧
          ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic nodalCubic v) ∨
       (∃ (g : GL3) (c : ℝ), c ≠ 0 ∧
          ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic cuspidalCubic v) ∨
       (∃ (g : GL3) (c : ℝ), c ≠ 0 ∧
          ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic acnodalCubic v))) := by
  by_cases hsm : IsSmoothCubic F
  · left; exact ⟨hsm, smooth_cubic_to_weierstrass F hF hsm⟩
  · right
    simp only [IsSmoothCubic] at hsm
    push Not at hsm
    obtain ⟨p0, hp0⟩ := hsm
    exact ⟨p0, hp0, singular_cubic_classify F hF p0 hp0⟩

theorem irreducible_cubic_group_law (F : CubicForm) (hF : IsIrredCubic F) :
    ∃ (G : Type) (_ : AddCommGroup G) (φ : G ≃ SmoothCubicPoints F),
      (∀ u v w : G, u ≠ v → u ≠ w → v ≠ w →
        (collinear3 (φ u).1 (φ v).1 (φ w).1 ↔ u + v + w = 0)) ∧
      ((∀ (H : AddSubgroup G) [Fintype H], Fintype.card H ≤ 2) ∨
       ((∀ (h0 : G) (S : Finset G), (∀ h ∈ S, 3 • h + h0 = 0) → S.card ≤ 9) ∧
        (∀ (p : RP2) (S : Finset G),
          (∀ u ∈ S, u ≠ -(2 • u) ∧ incident p (join (φ u).1 (φ (-(2 • u))).1)) →
          S.card ≤ 6))) := by
  rcases cubic_normal_form_classification F hF with
    ⟨hsmooth, g, c, a, b, d, hc, heq⟩ | ⟨_, _, hnodal | hcusp | hacnodal⟩
  · classical
    have hsmW : IsSmoothCubic (weierstrassCubic a b d) :=
      isSmoothCubic_of_pullback_smul hsmooth heq
    obtain ⟨φ0, hcol0, h3tor, hdual0⟩ := smooth_weierstrass_group_law a b d hsmW
    have heval : ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v =
        c * evalCubic (weierstrassCubic a b d) v := fun v => by rw [heq, evalCubic_smul_form]
    obtain ⟨e, he⟩ := smoothCubicPoints_equiv_of_pullback hc heval
    let W := (⟨0, a, 0, b, d⟩ : WeierstrassCurve ℝ).toAffine
    refine ⟨W.Point, inferInstance, φ0.trans e, ?_, Or.inr ⟨h3tor, ?_⟩⟩
    · intro u v w huv huw hvw
      simp only [Equiv.trans_apply, he]
      rw [collinear3_actRP2_iff]
      exact hcol0 u v w huv huw hvw
    · intro p S hS
      apply hdual0 (actRP2 g p) S
      intro u hu
      obtain ⟨hne, hinc⟩ := hS u hu
      refine ⟨hne, ?_⟩
      simp only [Equiv.trans_apply, he] at hinc
      have hqne : (φ0 u).1 ≠ (φ0 (-(2 • u))).1 := fun h =>
        hne (φ0.injective (Subtype.ext h))
      exact (incident_join_actRP2_inv g p _ _ hqne).mp hinc
  · obtain ⟨g, c, hc, heval⟩ := hnodal
    obtain ⟨φ0, hcol0⟩ := nodal_cubic_group_law
    obtain ⟨e, he⟩ := smoothCubicPoints_equiv_of_pullback hc heval
    refine ⟨Additive ℝˣ, inferInstance, φ0.trans e, ?_, Or.inl ?_⟩
    · intro u v w huv huw hvw
      simp only [Equiv.trans_apply, he]
      rw [collinear3_actRP2_iff]
      exact hcol0 u v w huv hvw huw
    · intro H _
      exact finite_addSubgroup_additive_units_card_le_two H
  · obtain ⟨g, c, hc, heval⟩ := hcusp
    obtain ⟨φ0, hcol0⟩ := cuspidal_cubic_group_law
    obtain ⟨e, he⟩ := smoothCubicPoints_equiv_of_pullback hc heval
    refine ⟨ℝ, inferInstance, φ0.trans e, ?_, Or.inl ?_⟩
    · intro u v w huv huw hvw
      simp only [Equiv.trans_apply, he]
      rw [collinear3_actRP2_iff]
      exact hcol0 u v w huv hvw huw
    · intro H _
      exact finite_addSubgroup_real_card_le_two H
  · obtain ⟨g, c, hc, heval⟩ := hacnodal
    obtain ⟨φ0, hcol0, h3tor, hdual0⟩ := acnodal_cubic_group_law
    obtain ⟨e, he⟩ := smoothCubicPoints_equiv_of_pullback hc heval
    refine ⟨AddCircle (1 : ℝ), inferInstance, φ0.trans e, ?_, Or.inr ⟨h3tor, ?_⟩⟩
    · intro u v w huv huw hvw
      simp only [Equiv.trans_apply, he]
      rw [collinear3_actRP2_iff]
      exact hcol0 u v w huv hvw huw
    · intro p S hS
      apply hdual0 (actRP2 g p) S
      intro u hu
      obtain ⟨hne, hinc⟩ := hS u hu
      refine ⟨hne, ?_⟩
      simp only [Equiv.trans_apply, he] at hinc
      have hqne : (φ0 u).1 ≠ (φ0 (-(2 • u))).1 := fun h =>
        hne (φ0.injective (Subtype.ext h))
      exact (incident_join_actRP2_inv g p _ _ hqne).mp hinc

end Conjectures.Goldbach.GreenTao2013

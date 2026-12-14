import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicCircleMap

namespace Conjectures.Goldbach.GreenTao2013

theorem conic_group_law_case0 (Q : QuadForm) (hQ : IsIrredQuad Q) (l : RP2)
    (hpts : ∃ p1 p2 : RP2, p1 ≠ p2 ∧ vanishesQuad Q p1 ∧ vanishesQuad Q p2)
    (hdisj : ∀ p : RP2, vanishesQuad Q p → ¬ incident p l) :
    ∃ (ψ_σ : AddCircle (1 : ℝ) ≃ {p : RP2 // vanishesQuad Q p})
      (ψ_l : AddCircle (1 : ℝ) ≃ {p : RP2 // incident p l}),
      ∀ x y z : AddCircle (1 : ℝ), x ≠ y →
        (collinear3 (ψ_σ x).1 (ψ_σ y).1 (ψ_l z).1 ↔ x + y + z = 0) := by
  obtain ⟨g, hg_l, hg_Q⟩ := conic_case0_normal_form Q hQ l hpts hdisj
  let e1 := Equiv.ofBijective _ unitCircleMap_bijective
  let e2 := Equiv.ofBijective _ lineZ0CircleMap_bijective
  let pull_σ : {p : RP2 // (repVec p).1 ^ 2 + (repVec p).2.1 ^ 2 = (repVec p).2.2 ^ 2} ≃
      {p : RP2 // vanishesQuad Q p} := {
    toFun := fun p => ⟨actRP2 g.inv p.1, (hg_Q _).mpr (by rw [actRP2_inv_right]; exact p.2)⟩
    invFun := fun p => ⟨actRP2 g p.1, (hg_Q _).mp p.2⟩
    left_inv := fun p => Subtype.ext (actRP2_inv_right g p.1)
    right_inv := fun p => Subtype.ext (actRP2_inv_left g p.1)
  }
  let pull_l : {p : RP2 // incident p lineZ0} ≃ {p : RP2 // incident p l} := {
    toFun := fun p => ⟨actRP2 g.inv p.1, by rw [← incident_actRP2 g, actRP2_inv_right, hg_l]; exact p.2⟩
    invFun := fun p => ⟨actRP2 g p.1, by rw [← hg_l, incident_actRP2]; exact p.2⟩
    left_inv := fun p => Subtype.ext (actRP2_inv_right g p.1)
    right_inv := fun p => Subtype.ext (actRP2_inv_left g p.1)
  }
  refine ⟨e1.trans pull_σ, e2.trans pull_l, fun x y z hxy => ?_⟩
  rw [← collinear3_actRP2 g]
  change collinear3 (actRP2 g (actRP2 g.inv (unitCircleMap x)))
    (actRP2 g (actRP2 g.inv (unitCircleMap y)))
    (actRP2 g (actRP2 g.inv (lineZ0CircleMap z))) ↔ x + y + z = 0
  rw [actRP2_inv_right, actRP2_inv_right, actRP2_inv_right]
  have hne_pt : unitCircleMap x ≠ unitCircleMap y := fun h => hxy (unitCircleMap_bijective.1 (Subtype.ext h))
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      induction z using Quotient.ind with
      | _ rz =>
        change mkRP2 (Real.cos (2 * Real.pi * rx), Real.sin (2 * Real.pi * rx), 1) _ ≠
          mkRP2 (Real.cos (2 * Real.pi * ry), Real.sin (2 * Real.pi * ry), 1) _ at hne_pt
        change collinear3 (mkRP2 (Real.cos (2 * Real.pi * rx), Real.sin (2 * Real.pi * rx), 1) _)
          (mkRP2 (Real.cos (2 * Real.pi * ry), Real.sin (2 * Real.pi * ry), 1) _)
          (mkRP2 (Real.sin (Real.pi * rz), Real.cos (Real.pi * rz), 0) _) ↔ _
        rw [collinear3_mkRP2_iff _ _ _ hne_pt]
        have hdet : det3 (Real.cos (2 * Real.pi * rx), Real.sin (2 * Real.pi * rx), 1)
            (Real.cos (2 * Real.pi * ry), Real.sin (2 * Real.pi * ry), 1)
            (Real.sin (Real.pi * rz), Real.cos (Real.pi * rz), 0) =
            -2 * Real.sin (Real.pi * (ry - rx)) * Real.sin (Real.pi * (rx + ry + rz)) := by
          simp only [det3, dot3, cross3]
          have hcs : Real.cos (2 * Real.pi * ry) - Real.cos (2 * Real.pi * rx) =
              -2 * Real.sin (Real.pi * (rx + ry)) * Real.sin (Real.pi * (ry - rx)) := by
            have := Real.cos_sub_cos (2 * Real.pi * ry) (2 * Real.pi * rx)
            have h1 : (2 * Real.pi * ry + 2 * Real.pi * rx) / 2 = Real.pi * (rx + ry) := by ring
            have h2 : (2 * Real.pi * ry - 2 * Real.pi * rx) / 2 = Real.pi * (ry - rx) := by ring
            rw [h1, h2] at this; exact this
          have hsn : Real.sin (2 * Real.pi * rx) - Real.sin (2 * Real.pi * ry) =
              -2 * Real.cos (Real.pi * (rx + ry)) * Real.sin (Real.pi * (ry - rx)) := by
            have := Real.sin_sub_sin (2 * Real.pi * rx) (2 * Real.pi * ry)
            have h1 : (2 * Real.pi * rx - 2 * Real.pi * ry) / 2 = -(Real.pi * (ry - rx)) := by ring
            have h2 : (2 * Real.pi * rx + 2 * Real.pi * ry) / 2 = Real.pi * (rx + ry) := by ring
            rw [h1, h2, Real.sin_neg] at this; linarith
          have hadd : Real.sin (Real.pi * (rx + ry + rz)) =
              Real.sin (Real.pi * (rx + ry)) * Real.cos (Real.pi * rz) +
              Real.cos (Real.pi * (rx + ry)) * Real.sin (Real.pi * rz) := by
            have : Real.pi * (rx + ry + rz) = Real.pi * (rx + ry) + Real.pi * rz := by ring
            rw [this, Real.sin_add]
          linear_combination Real.sin (Real.pi * rz) * hsn + Real.cos (Real.pi * rz) * hcs +
            2 * Real.sin (Real.pi * (ry - rx)) * hadd
        rw [hdet]
        have hsin_ne : Real.sin (Real.pi * (ry - rx)) ≠ 0 := by
          intro h0
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
          apply hxy
          exact (addCircle_coe_eq_iff rx ry).mpr ⟨k, by nlinarith [Real.pi_pos]⟩
        have hmul : -2 * Real.sin (Real.pi * (ry - rx)) ≠ 0 :=
          mul_ne_zero (by norm_num) hsin_ne
        rw [mul_eq_zero, or_iff_right hmul, Real.sin_eq_zero_iff]
        change (∃ k : ℤ, k * Real.pi = Real.pi * (rx + ry + rz)) ↔
          ((rx + ry + rz : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        rw [addCircle_coe_eq_iff]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩
        · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩

theorem conic_group_law_case1 (Q : QuadForm) (hQ : IsIrredQuad Q) (l p0 : RP2)
    (hp0_v : vanishesQuad Q p0) (hp0_i : incident p0 l)
    (hpts : ∃ p1 : RP2, p1 ≠ p0 ∧ vanishesQuad Q p1)
    (huniq : ∀ p : RP2, vanishesQuad Q p → incident p l → p = p0) :
    ∃ (ψ_σ : ℝ ≃ {p : RP2 // vanishesQuad Q p ∧ p ≠ p0})
      (ψ_l : ℝ ≃ {p : RP2 // incident p l ∧ p ≠ p0}),
      ∀ x y z : ℝ, x ≠ y →
        (collinear3 (ψ_σ x).1 (ψ_σ y).1 (ψ_l z).1 ↔ x + y + z = 0) := by
  obtain ⟨g, hg_l, hg_p0, hg_Q⟩ := conic_case1_normal_form Q hQ l p0 hp0_v hp0_i hpts huniq
  let fσ : ℝ → RP2 := fun t => mkRP2 (t, t ^ 2, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h))
  let fl : ℝ → RP2 := fun s => mkRP2 (1, -s, 0) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.1) h))
  have hfσ_mem : ∀ t : ℝ, vanishesQuad Q (actRP2 g.inv (fσ t)) ∧ actRP2 g.inv (fσ t) ≠ p0 := by
    intro t; constructor
    · rw [hg_Q, actRP2_inv_right]
      obtain ⟨k, -, hkv⟩ := (mkRP2_eq_iff _ _).mp (mkRP2_repVec (fσ t)).symm
      rw [hkv]; simp only [smul3]; ring
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p0] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (0 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc
      have hc0 : c = 0 := by linarith
      have : (1 : ℝ) = c * t ^ 2 := congrArg (fun v : Vec3 => v.2.1) hc
      rw [hc0, zero_mul] at this; norm_num at this
  have hfl_mem : ∀ s : ℝ, incident (actRP2 g.inv (fl s)) l ∧ actRP2 g.inv (fl s) ≠ p0 := by
    intro s; constructor
    · rw [← incident_actRP2 g, actRP2_inv_right, hg_l, lineZ0, incident_mkRP2]; simp [dot3]
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p0] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (0 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.1) hc
      have hc0 : c = 0 := by linarith
      have : (1 : ℝ) = c * (-s) := congrArg (fun v : Vec3 => v.2.1) hc
      rw [hc0, zero_mul] at this; norm_num at this
  have hbij_σ : Function.Bijective (fun t : ℝ => (⟨actRP2 g.inv (fσ t), hfσ_mem t⟩ : {p : RP2 // vanishesQuad Q p ∧ p ≠ p0})) := by
    constructor
    · intro t1 t2 h
      have h0 : actRP2 g.inv (fσ t1) = actRP2 g.inv (fσ t2) := congrArg Subtype.val h
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp (actRP2_injective g.inv h0)
      have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc; linarith
      have : t2 = c * t1 := congrArg (fun v : Vec3 => v.1) hc; rw [hc1, one_mul] at this; exact this.symm
    · rintro ⟨p, hpv, hpne⟩
      set u := repVec (actRP2 g p)
      have hu_eq : u.1 ^ 2 = u.2.1 * u.2.2 := (hg_Q p).mp hpv
      have huz : u.2.2 ≠ 0 := by
        intro hz0
        have hx0 : u.1 = 0 := by rw [hz0, mul_zero] at hu_eq; exact sq_eq_zero_iff.mp hu_eq
        have hy0 : u.2.1 ≠ 0 := fun hy => repVec_ne_zero _ (Prod.ext hx0 (Prod.ext hy hz0))
        apply hpne; apply actRP2_injective g; rw [hg_p0, ← mkRP2_repVec (actRP2 g p)]
        refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1⁻¹, inv_ne_zero hy0, ?_⟩
        change (0, 1, 0) = smul3 u.2.1⁻¹ u; simp only [smul3, hx0, hz0, mul_zero, inv_mul_cancel₀ hy0]
      refine ⟨u.1 / u.2.2, Subtype.ext ?_⟩
      apply actRP2_injective g; rw [actRP2_inv_right, ← mkRP2_repVec (actRP2 g p)]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.2.2, huz, ?_⟩
      change u = smul3 u.2.2 (u.1 / u.2.2, (u.1 / u.2.2) ^ 2, 1)
      simp only [smul3]
      refine Prod.ext (by field_simp [huz]) (Prod.ext (by field_simp [huz]; linarith) (by ring))
  have hbij_l : Function.Bijective (fun s : ℝ => (⟨actRP2 g.inv (fl s), hfl_mem s⟩ : {p : RP2 // incident p l ∧ p ≠ p0})) := by
    constructor
    · intro s1 s2 h
      have h0 : actRP2 g.inv (fl s1) = actRP2 g.inv (fl s2) := congrArg Subtype.val h
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp (actRP2_injective g.inv h0)
      have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.1) hc; linarith
      have : -s2 = c * -s1 := congrArg (fun v : Vec3 => v.2.1) hc; rw [hc1, one_mul] at this; linarith
    · rintro ⟨p, hpi, hpne⟩
      set u := repVec (actRP2 g p)
      have huz : u.2.2 = 0 := by
        have h1 : incident (actRP2 g p) lineZ0 := by rw [← hg_l, incident_actRP2]; exact hpi
        rw [← mkRP2_repVec (actRP2 g p), lineZ0, incident_mkRP2] at h1; simpa [dot3] using h1
      have hux : u.1 ≠ 0 := by
        intro hx0
        have hy0 : u.2.1 ≠ 0 := fun hy => repVec_ne_zero _ (Prod.ext hx0 (Prod.ext hy huz))
        apply hpne; apply actRP2_injective g; rw [hg_p0, ← mkRP2_repVec (actRP2 g p)]
        refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1⁻¹, inv_ne_zero hy0, ?_⟩
        change (0, 1, 0) = smul3 u.2.1⁻¹ u; simp only [smul3, hx0, huz, mul_zero, inv_mul_cancel₀ hy0]
      refine ⟨-u.2.1 / u.1, Subtype.ext ?_⟩
      apply actRP2_injective g; rw [actRP2_inv_right, ← mkRP2_repVec (actRP2 g p)]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.1, hux, ?_⟩
      change u = smul3 u.1 (1, -(-u.2.1 / u.1), 0)
      simp only [smul3]
      refine Prod.ext (by ring) (Prod.ext (by field_simp [hux]) (by rw [huz, mul_zero]))
  refine ⟨Equiv.ofBijective _ hbij_σ, Equiv.ofBijective _ hbij_l, fun x y z hxy => ?_⟩
  rw [← collinear3_actRP2 g]
  change collinear3 (actRP2 g (actRP2 g.inv (fσ x))) (actRP2 g (actRP2 g.inv (fσ y)))
    (actRP2 g (actRP2 g.inv (fl z))) ↔ x + y + z = 0
  rw [actRP2_inv_right, actRP2_inv_right, actRP2_inv_right]
  have hne_pt : fσ x ≠ fσ y := fun h => hxy (hbij_σ.1 (Subtype.ext (congrArg (actRP2 g.inv) h)))
  rw [collinear3_mkRP2_iff _ _ _ hne_pt]
  have hdet : det3 (x, x ^ 2, 1) (y, y ^ 2, 1) (1, -z, 0) = (x - y) * (x + y + z) := by
    simp only [det3, dot3, cross3]; ring
  rw [hdet, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hxy)]

theorem conic_group_law_case2 (Q : QuadForm) (hQ : IsIrredQuad Q) (l p0 p1 : RP2)
    (hne : p0 ≠ p1) (hp0_v : vanishesQuad Q p0) (hp0_i : incident p0 l)
    (hp1_v : vanishesQuad Q p1) (hp1_i : incident p1 l) :
    ∃ (ψ_σ : ℝˣ ≃ {p : RP2 // vanishesQuad Q p ∧ p ≠ p0 ∧ p ≠ p1})
      (ψ_l : ℝˣ ≃ {p : RP2 // incident p l ∧ p ≠ p0 ∧ p ≠ p1}),
      ∀ x y z : ℝˣ, x ≠ y →
        (collinear3 (ψ_σ x).1 (ψ_σ y).1 (ψ_l z).1 ↔ x * y * z = 1) := by
  obtain ⟨g, hg_l, hg_p0, hg_p1, hg_Q⟩ := conic_case2_normal_form Q hQ l p0 p1 hne hp0_v hp0_i hp1_v hp1_i
  let fσ : ℝˣ → RP2 := fun t => mkRP2 ((t : ℝ), (t : ℝ)⁻¹, 1) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h))
  let fl : ℝˣ → RP2 := fun s => mkRP2 (1, -(s : ℝ), 0) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.1) h))
  have hfσ_mem : ∀ t : ℝˣ, vanishesQuad Q (actRP2 g.inv (fσ t)) ∧ actRP2 g.inv (fσ t) ≠ p0 ∧ actRP2 g.inv (fσ t) ≠ p1 := by
    intro t; refine ⟨?_, ?_, ?_⟩
    · rw [hg_Q, actRP2_inv_right]
      obtain ⟨k, -, hkv⟩ := (mkRP2_eq_iff _ _).mp (mkRP2_repVec (fσ t)).symm
      rw [hkv]; simp only [smul3]; field_simp [t.ne_zero]
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p0] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (0 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc
      have hc0 : c = 0 := by linarith
      have : (1 : ℝ) = c * (t : ℝ) := congrArg (fun v : Vec3 => v.1) hc
      rw [hc0, zero_mul] at this; norm_num at this
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p1] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (0 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc
      have hc0 : c = 0 := by linarith
      have : (1 : ℝ) = c * (t : ℝ)⁻¹ := congrArg (fun v : Vec3 => v.2.1) hc
      rw [hc0, zero_mul] at this; norm_num at this
  have hfl_mem : ∀ s : ℝˣ, incident (actRP2 g.inv (fl s)) l ∧ actRP2 g.inv (fl s) ≠ p0 ∧ actRP2 g.inv (fl s) ≠ p1 := by
    intro s; refine ⟨?_, ?_, ?_⟩
    · rw [← incident_actRP2 g, actRP2_inv_right, hg_l, lineZ0, incident_mkRP2]; simp [dot3]
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p0] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.1) hc
      have : (0 : ℝ) = c * -(s : ℝ) := congrArg (fun v : Vec3 => v.2.1) hc
      exact s.ne_zero (by nlinarith)
    · intro heq; have h1 := congrArg (actRP2 g) heq; rw [actRP2_inv_right, hg_p1] at h1
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
      have : (0 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.1) hc
      have hc0 : c = 0 := by linarith
      have : (1 : ℝ) = c * -(s : ℝ) := congrArg (fun v : Vec3 => v.2.1) hc
      rw [hc0, zero_mul] at this; norm_num at this
  have hbij_σ : Function.Bijective (fun t : ℝˣ => (⟨actRP2 g.inv (fσ t), hfσ_mem t⟩ : {p : RP2 // vanishesQuad Q p ∧ p ≠ p0 ∧ p ≠ p1})) := by
    constructor
    · intro t1 t2 h
      have h0 : actRP2 g.inv (fσ t1) = actRP2 g.inv (fσ t2) := congrArg Subtype.val h
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp (actRP2_injective g.inv h0)
      have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc; linarith
      have : (t2 : ℝ) = c * (t1 : ℝ) := congrArg (fun v : Vec3 => v.1) hc
      rw [hc1, one_mul] at this; exact Units.ext this.symm
    · rintro ⟨p, hpv, hp0, hp1⟩
      set u := repVec (actRP2 g p)
      have hu_eq : u.1 * u.2.1 = u.2.2 ^ 2 := (hg_Q p).mp hpv
      have huz : u.2.2 ≠ 0 := by
        intro hz0
        rw [hz0, zero_pow (by norm_num : 2 ≠ 0)] at hu_eq
        rcases mul_eq_zero.mp hu_eq with hx0 | hy0
        · have hy : u.2.1 ≠ 0 := fun h => repVec_ne_zero _ (Prod.ext hx0 (Prod.ext h hz0))
          apply hp1; apply actRP2_injective g; rw [hg_p1, ← mkRP2_repVec (actRP2 g p)]
          refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1⁻¹, inv_ne_zero hy, ?_⟩
          change (0, 1, 0) = smul3 u.2.1⁻¹ u; simp only [smul3, hx0, hz0, mul_zero, inv_mul_cancel₀ hy]
        · have hx : u.1 ≠ 0 := fun h => repVec_ne_zero _ (Prod.ext h (Prod.ext hy0 hz0))
          apply hp0; apply actRP2_injective g; rw [hg_p0, ← mkRP2_repVec (actRP2 g p)]
          refine (mkRP2_eq_iff _ _).mpr ⟨u.1⁻¹, inv_ne_zero hx, ?_⟩
          change (1, 0, 0) = smul3 u.1⁻¹ u; simp only [smul3, hy0, hz0, mul_zero, inv_mul_cancel₀ hx]
      have hux : u.1 ≠ 0 := fun hx0 => by rw [hx0, zero_mul] at hu_eq; exact huz (sq_eq_zero_iff.mp hu_eq.symm)
      refine ⟨Units.mk0 (u.1 / u.2.2) (div_ne_zero hux huz), Subtype.ext ?_⟩
      apply actRP2_injective g; rw [actRP2_inv_right, ← mkRP2_repVec (actRP2 g p)]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.2.2, huz, ?_⟩
      change u = smul3 u.2.2 (u.1 / u.2.2, (u.1 / u.2.2)⁻¹, 1)
      simp only [smul3]
      refine Prod.ext (by field_simp [huz]) (Prod.ext (by field_simp [huz, hux]; linarith) (by ring))
  have hbij_l : Function.Bijective (fun s : ℝˣ => (⟨actRP2 g.inv (fl s), hfl_mem s⟩ : {p : RP2 // incident p l ∧ p ≠ p0 ∧ p ≠ p1})) := by
    constructor
    · intro s1 s2 h
      have h0 : actRP2 g.inv (fl s1) = actRP2 g.inv (fl s2) := congrArg Subtype.val h
      obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp (actRP2_injective g.inv h0)
      have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.1) hc; linarith
      have : -(s2 : ℝ) = c * -(s1 : ℝ) := congrArg (fun v : Vec3 => v.2.1) hc
      rw [hc1, one_mul] at this; exact Units.ext (by linarith)
    · rintro ⟨p, hpi, hp0, hp1⟩
      set u := repVec (actRP2 g p)
      have huz : u.2.2 = 0 := by
        have h1 : incident (actRP2 g p) lineZ0 := by rw [← hg_l, incident_actRP2]; exact hpi
        rw [← mkRP2_repVec (actRP2 g p), lineZ0, incident_mkRP2] at h1; simpa [dot3] using h1
      have hux : u.1 ≠ 0 := by
        intro hx0
        have hy : u.2.1 ≠ 0 := fun h => repVec_ne_zero _ (Prod.ext hx0 (Prod.ext h huz))
        apply hp1; apply actRP2_injective g; rw [hg_p1, ← mkRP2_repVec (actRP2 g p)]
        refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1⁻¹, inv_ne_zero hy, ?_⟩
        change (0, 1, 0) = smul3 u.2.1⁻¹ u; simp only [smul3, hx0, huz, mul_zero, inv_mul_cancel₀ hy]
      have huy : u.2.1 ≠ 0 := by
        intro hy0
        apply hp0; apply actRP2_injective g; rw [hg_p0, ← mkRP2_repVec (actRP2 g p)]
        refine (mkRP2_eq_iff _ _).mpr ⟨u.1⁻¹, inv_ne_zero hux, ?_⟩
        change (1, 0, 0) = smul3 u.1⁻¹ u; simp only [smul3, hy0, huz, mul_zero, inv_mul_cancel₀ hux]
      refine ⟨Units.mk0 (-u.2.1 / u.1) (div_ne_zero (neg_ne_zero.mpr huy) hux), Subtype.ext ?_⟩
      apply actRP2_injective g; rw [actRP2_inv_right, ← mkRP2_repVec (actRP2 g p)]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.1, hux, ?_⟩
      change u = smul3 u.1 (1, -(-u.2.1 / u.1), 0)
      simp only [smul3]
      refine Prod.ext (by ring) (Prod.ext (by field_simp [hux]) (by rw [huz, mul_zero]))
  refine ⟨Equiv.ofBijective _ hbij_σ, Equiv.ofBijective _ hbij_l, fun x y z hxy => ?_⟩
  rw [← collinear3_actRP2 g]
  change collinear3 (actRP2 g (actRP2 g.inv (fσ x))) (actRP2 g (actRP2 g.inv (fσ y)))
    (actRP2 g (actRP2 g.inv (fl z))) ↔ x * y * z = 1
  rw [actRP2_inv_right, actRP2_inv_right, actRP2_inv_right]
  have hne_pt : fσ x ≠ fσ y := fun h => hxy (hbij_σ.1 (Subtype.ext (congrArg (actRP2 g.inv) h)))
  rw [collinear3_mkRP2_iff _ _ _ hne_pt]
  have hdet : det3 ((x : ℝ), (x : ℝ)⁻¹, 1) ((y : ℝ), (y : ℝ)⁻¹, 1) (1, -(z : ℝ), 0) =
      ((y : ℝ) - (x : ℝ)) / ((x : ℝ) * (y : ℝ)) * (1 - (x : ℝ) * (y : ℝ) * (z : ℝ)) := by
    simp only [det3, dot3, cross3]; field_simp [x.ne_zero, y.ne_zero]; ring
  rw [hdet, mul_eq_zero]
  have hfac_ne : ((y : ℝ) - (x : ℝ)) / ((x : ℝ) * (y : ℝ)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun h => hxy (Units.ext h.symm))) (mul_ne_zero x.ne_zero y.ne_zero)
  rw [or_iff_right hfac_ne, sub_eq_zero]
  constructor
  · intro h; exact Units.ext (by simp [← h])
  · intro h; have := congrArg Units.val h; simpa using this.symm

end Conjectures.Goldbach.GreenTao2013

import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicCases12

namespace Conjectures.Goldbach.GreenTao2013

def collinear3 (p q r : RP2) : Prop :=
  ∃ l : RP2, incident p l ∧ incident q l ∧ incident r l

lemma collinear3_actRP2 (g : GL3) (p q r : RP2) :
    collinear3 (actRP2 g p) (actRP2 g q) (actRP2 g r) ↔ collinear3 p q r := by
  constructor
  · rintro ⟨l, hp, hq, hr⟩
    have hact : actLine (g.mul g.inv) l = l := by
      have hne : mkRP2 (1, 0, 0) unit_x_ne_zero ≠ mkRP2 (0, 1, 0) unit_y_ne_zero := by
        intro h; obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h
        have : (1 : ℝ) = c * 0 := congrArg (fun v => v.2.1) hc; linarith
      obtain ⟨g1, hg1⟩ := exists_gl3_line_to_z0 l
      let p1 := actRP2 g1.inv (mkRP2 (1, 0, 0) unit_x_ne_zero)
      let p2 := actRP2 g1.inv (mkRP2 (0, 1, 0) unit_y_ne_zero)
      have hp12 : p1 ≠ p2 := fun h => hne (actRP2_injective g1.inv h)
      have hi1 : incident p1 l := by
        rw [← incident_actRP2 g1, hg1]; dsimp only [p1]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]; simp [dot3]
      have hi2 : incident p2 l := by
        rw [← incident_actRP2 g1, hg1]; dsimp only [p2]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]; simp [dot3]
      rw [join_unique hp12 hi1 hi2, actLine_join _ hp12, actRP2_mul, actRP2_inv_right,
        actRP2_mul, actRP2_inv_right]
    refine ⟨actLine g.inv l, ?_, ?_, ?_⟩
    · rw [← incident_actRP2 g, ← actLine_mul, hact]; exact hp
    · rw [← incident_actRP2 g, ← actLine_mul, hact]; exact hq
    · rw [← incident_actRP2 g, ← actLine_mul, hact]; exact hr
  · rintro ⟨l, hp, hq, hr⟩
    exact ⟨actLine g l, (incident_actRP2 g p l).mpr hp, (incident_actRP2 g q l).mpr hq,
      (incident_actRP2 g r l).mpr hr⟩

lemma collinear3_mkRP2_iff {u v w : Vec3} (hu : u ≠ (0, 0, 0)) (hv : v ≠ (0, 0, 0))
    (hw : w ≠ (0, 0, 0)) (hne : mkRP2 u hu ≠ mkRP2 v hv) :
    collinear3 (mkRP2 u hu) (mkRP2 v hv) (mkRP2 w hw) ↔ det3 u v w = 0 := by
  have hc : cross3 u v ≠ (0, 0, 0) := cross3_ne_zero_of_ne hu hv hne
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    have hl : l = join (mkRP2 u hu) (mkRP2 v hv) := join_unique hne h1 h2
    rw [hl, join_mkRP2 hu hv hc, incident_mkRP2, dot3_comm] at h3
    exact h3
  · intro hdet
    refine ⟨join (mkRP2 u hu) (mkRP2 v hv), incident_join_left hne, incident_join_right hne, ?_⟩
    rw [join_mkRP2 hu hv hc, incident_mkRP2, dot3_comm]
    exact hdet

lemma sin_cos_ne_zero (θ : ℝ) : (Real.sin θ, Real.cos θ, (0 : ℝ)) ≠ (0, 0, 0) := by
  intro h
  have h1 : Real.sin θ = 0 := congrArg (fun v : Vec3 => v.1) h
  have h2 : Real.cos θ = 0 := congrArg (fun v : Vec3 => v.2.1) h
  have h3 := Real.sin_sq_add_cos_sq θ
  rw [h1, h2] at h3; norm_num at h3

lemma cos_sin_one_ne_zero (θ : ℝ) : (Real.cos θ, Real.sin θ, (1 : ℝ)) ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h)

lemma addCircle_coe_eq_iff (r1 r2 : ℝ) :
    (r1 : AddCircle (1 : ℝ)) = (r2 : AddCircle (1 : ℝ)) ↔ ∃ k : ℤ, r2 - r1 = k := by
  rw [QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩

noncomputable def unitCircleMap (t : AddCircle (1 : ℝ)) : RP2 :=
  Quotient.liftOn t (fun r : ℝ => mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1)
    (cos_sin_one_ne_zero _)) (by
      intro r1 r2 h
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff r1 r2).mp (Quotient.sound h)
      have harg : 2 * Real.pi * r2 = 2 * Real.pi * r1 + k * (2 * Real.pi) := by
        have : r2 = r1 + k := by linarith
        rw [this]; ring
      refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
      rw [smul3_one, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi])

noncomputable def lineZ0CircleMap (t : AddCircle (1 : ℝ)) : RP2 :=
  Quotient.liftOn t (fun r : ℝ => mkRP2 (Real.sin (Real.pi * r), Real.cos (Real.pi * r), 0)
    (sin_cos_ne_zero _)) (by
      intro r1 r2 h
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff r1 r2).mp (Quotient.sound h)
      have harg : Real.pi * r2 = Real.pi * r1 + k * Real.pi := by
        have : r2 = r1 + k := by linarith
        rw [this]; ring
      refine (mkRP2_eq_iff _ _).mpr ⟨(-1 : ℝ) ^ k, zpow_ne_zero k (by norm_num), ?_⟩
      rw [harg, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
      simp only [smul3]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

lemma unitCircleMap_bijective :
    Function.Bijective (fun t : AddCircle (1 : ℝ) =>
      (⟨unitCircleMap t, by
        induction t using Quotient.ind with
        | _ r =>
          change (repVec (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _)).1 ^ 2 +
            (repVec (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _)).2.1 ^ 2 =
            (repVec (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _)).2.2 ^ 2
          obtain ⟨k, -, hkv⟩ := (mkRP2_eq_iff _ _).mp (mkRP2_repVec _).symm
          rw [hkv]; simp only [smul3]
          have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
          linear_combination k ^ 2 * hsc⟩ :
        {p : RP2 // (repVec p).1 ^ 2 + (repVec p).2.1 ^ 2 = (repVec p).2.2 ^ 2})) := by
  constructor
  · intro t1 t2 heq
    have hval := congrArg Subtype.val heq
    induction t1 using Quotient.ind with
    | _ r1 =>
      induction t2 using Quotient.ind with
      | _ r2 =>
        change mkRP2 (Real.cos (2 * Real.pi * r1), Real.sin (2 * Real.pi * r1), 1) _ =
          mkRP2 (Real.cos (2 * Real.pi * r2), Real.sin (2 * Real.pi * r2), 1) _ at hval
        obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp hval
        have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.2) hc; linarith
        have hcos : Real.cos (2 * Real.pi * r2) = Real.cos (2 * Real.pi * r1) := by
          have := congrArg (fun v : Vec3 => v.1) hc; simp [smul3, hc1] at this; exact this
        have hsin : Real.sin (2 * Real.pi * r2) = Real.sin (2 * Real.pi * r1) := by
          have := congrArg (fun v : Vec3 => v.2.1) hc; simp [smul3, hc1] at this; exact this
        have hdiff_sin : Real.sin (2 * Real.pi * (r2 - r1)) = 0 := by
          have : 2 * Real.pi * (r2 - r1) = 2 * Real.pi * r2 - 2 * Real.pi * r1 := by ring
          rw [this, Real.sin_sub, hsin, hcos]; ring
        have hdiff_cos : Real.cos (2 * Real.pi * (r2 - r1)) = 1 := by
          have : 2 * Real.pi * (r2 - r1) = 2 * Real.pi * r2 - 2 * Real.pi * r1 := by ring
          rw [this, Real.cos_sub, hsin, hcos]
          have := Real.sin_sq_add_cos_sq (2 * Real.pi * r1); linarith
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hdiff_sin
        have hm_even : Even m := by
          rw [← hm, Real.cos_int_mul_pi] at hdiff_cos
          rcases Int.even_or_odd m with he | ho
          · exact he
          · rw [Odd.neg_one_zpow ho] at hdiff_cos; norm_num at hdiff_cos
        obtain ⟨k, rfl⟩ := hm_even
        refine (addCircle_coe_eq_iff r1 r2).mpr ⟨k, ?_⟩
        have : ((k + k : ℤ) : ℝ) * Real.pi = 2 * Real.pi * (r2 - r1) := hm
        push_cast at this
        nlinarith [Real.pi_pos]
  · rintro ⟨p, hp⟩
    set u := repVec p
    have hz : u.2.2 ≠ 0 := by
      intro hz0
      have hx0 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      have hy0 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      exact repVec_ne_zero p (Prod.ext hx0 (Prod.ext hy0 hz0))
    let zc : ℂ := ⟨u.1 / u.2.2, u.2.1 / u.2.2⟩
    have hnorm : ‖zc‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      dsimp only [zc]
      have h1 : (u.1 / u.2.2) * (u.1 / u.2.2) + (u.2.1 / u.2.2) * (u.2.1 / u.2.2) = 1 := by
        field_simp [hz]; linarith
      rw [h1, Real.sqrt_one]
    let r : ℝ := Complex.arg zc / (2 * Real.pi)
    refine ⟨(r : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
    change mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _ = p
    rw [← mkRP2_repVec p]
    have harg : 2 * Real.pi * r = Complex.arg zc := by
      dsimp only [r]; field_simp [Real.pi_ne_zero]
    have hcos : Real.cos (Complex.arg zc) = u.1 / u.2.2 := by
      have := Complex.cos_arg (show zc ≠ 0 by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
      rw [hnorm, div_one] at this; exact this
    have hsin : Real.sin (Complex.arg zc) = u.2.1 / u.2.2 := by
      have := Complex.sin_arg zc
      rw [hnorm, div_one] at this; exact this
    refine (mkRP2_eq_iff _ _).mpr ⟨u.2.2, hz, ?_⟩
    rw [harg, hcos, hsin]
    simp only [smul3]; refine Prod.ext (by field_simp [hz]; rfl) (Prod.ext (by field_simp [hz]; rfl) (by ring))

lemma lineZ0CircleMap_bijective :
    Function.Bijective (fun t : AddCircle (1 : ℝ) =>
      (⟨lineZ0CircleMap t, by
        induction t using Quotient.ind with
        | _ r =>
          change incident (mkRP2 (Real.sin (Real.pi * r), Real.cos (Real.pi * r), 0) _) lineZ0
          rw [lineZ0, incident_mkRP2]; simp [dot3]⟩ :
        {p : RP2 // incident p lineZ0})) := by
  constructor
  · intro t1 t2 heq
    have hval := congrArg Subtype.val heq
    induction t1 using Quotient.ind with
    | _ r1 =>
      induction t2 using Quotient.ind with
      | _ r2 =>
        change mkRP2 (Real.sin (Real.pi * r1), Real.cos (Real.pi * r1), 0) _ =
          mkRP2 (Real.sin (Real.pi * r2), Real.cos (Real.pi * r2), 0) _ at hval
        obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp hval
        have hs : Real.sin (Real.pi * r2) = c * Real.sin (Real.pi * r1) := congrArg (fun v : Vec3 => v.1) hc
        have hco : Real.cos (Real.pi * r2) = c * Real.cos (Real.pi * r1) := congrArg (fun v : Vec3 => v.2.1) hc
        have hdiff : Real.sin (Real.pi * (r2 - r1)) = 0 := by
          have : Real.pi * (r2 - r1) = Real.pi * r2 - Real.pi * r1 := by ring
          rw [this, Real.sin_sub, hs, hco]; ring
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hdiff
        refine (addCircle_coe_eq_iff r1 r2).mpr ⟨k, ?_⟩
        nlinarith [Real.pi_pos]
  · rintro ⟨p, hp⟩
    set u := repVec p
    have hz : u.2.2 = 0 := by
      rw [← mkRP2_repVec p, lineZ0, incident_mkRP2] at hp; simpa [dot3] using hp
    have hpos : 0 < u.1 ^ 2 + u.2.1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      have hy : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
      exact repVec_ne_zero p (Prod.ext hx (Prod.ext hy hz))
    set R := Real.sqrt (u.1 ^ 2 + u.2.1 ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hpos
    let zc : ℂ := ⟨u.2.1 / R, u.1 / R⟩
    have hnorm : ‖zc‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [zc]
      have hsq : R ^ 2 = u.1 ^ 2 + u.2.1 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      have h1 : (u.2.1 / R) * (u.2.1 / R) + (u.1 / R) * (u.1 / R) = 1 := by
        field_simp [ne_of_gt hR]; linarith
      rw [h1, Real.sqrt_one]
    let r : ℝ := Complex.arg zc / Real.pi
    refine ⟨(r : AddCircle (1 : ℝ)), Subtype.ext ?_⟩
    change mkRP2 (Real.sin (Real.pi * r), Real.cos (Real.pi * r), 0) _ = p
    rw [← mkRP2_repVec p]
    have harg : Real.pi * r = Complex.arg zc := by dsimp only [r]; field_simp [Real.pi_ne_zero]
    have hcos : Real.cos (Complex.arg zc) = u.2.1 / R := by
      have := Complex.cos_arg (show zc ≠ 0 by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
      rw [hnorm, div_one] at this; exact this
    have hsin : Real.sin (Complex.arg zc) = u.1 / R := by
      have := Complex.sin_arg zc; rw [hnorm, div_one] at this; exact this
    refine (mkRP2_eq_iff _ _).mpr ⟨R, ne_of_gt hR, ?_⟩
    rw [harg, hsin, hcos]
    simp only [smul3]
    refine Prod.ext (by field_simp [ne_of_gt hR]; rfl) (Prod.ext (by field_simp [ne_of_gt hR]; rfl) (by change u.2.2 = R * 0; rw [hz, mul_zero]))

end Conjectures.Goldbach.GreenTao2013

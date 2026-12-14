import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingularClassify

namespace Conjectures.Goldbach.GreenTao2013

abbrev SmoothCubicPoints (F : CubicForm) :=
  {p : RP2 // vanishesCubic F p ∧ ¬ IsSingularCubic F p}

lemma smoothCubicPoints_equiv_of_pullback {F Fstd : CubicForm} {g : GL3} {c : ℝ} (hc : c ≠ 0)
    (heq : ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic Fstd v) :
    ∃ e : SmoothCubicPoints Fstd ≃ SmoothCubicPoints F,
      ∀ p : SmoothCubicPoints Fstd, (e p).1 = actRP2 g.inv p.1 := by
  have hgrad : ∀ v : Vec3, gradCubic (pullbackCubic g.inv.mat F) v = smul3 c (gradCubic Fstd v) := by
    intro v
    have hF_eq : pullbackCubic g.inv.mat F = fun i => c * Fstd i := by
      refine cubicForm_ext_eval fun w => ?_
      rw [heq w]; simp only [evalCubic]; ring
    rw [hF_eq]; simp only [gradCubic, smul3]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hvan : ∀ p : RP2, vanishesCubic F (actRP2 g.inv p) ↔ vanishesCubic Fstd p := by
    intro p
    rw [← vanishesCubic_pullback_inv g F (actRP2 g.inv p), actRP2_inv_right, vanishesCubic_iff,
      vanishesCubic_iff, heq, mul_eq_zero, or_iff_right hc]
  have hsing : ∀ p : RP2, IsSingularCubic F (actRP2 g.inv p) ↔ IsSingularCubic Fstd p := by
    intro p
    rw [← isSingularCubic_pullback_inv g F (actRP2 g.inv p), actRP2_inv_right]
    simp only [IsSingularCubic, hgrad]
    constructor
    · intro h
      have h1 := congrArg (smul3 c⁻¹) h
      rw [smul3_smul3, inv_mul_cancel₀ hc, smul3_one] at h1
      simpa [smul3] using h1
    · intro h; rw [h]; simp [smul3]
  refine ⟨{
    toFun := fun p => ⟨actRP2 g.inv p.1, (hvan p.1).mpr p.2.1, mt (hsing p.1).mp p.2.2⟩
    invFun := fun p => ⟨actRP2 g p.1,
      (hvan _).mp (by rw [actRP2_inv_left]; exact p.2.1),
      fun hs => p.2.2 ((hsing _).mpr hs |> fun h => by rwa [actRP2_inv_left] at h)⟩
    left_inv := fun p => Subtype.ext (actRP2_inv_right g p.1)
    right_inv := fun p => Subtype.ext (actRP2_inv_left g p.1)
  }, fun _ => rfl⟩

lemma finite_addSubgroup_additive_units_card_le_two (H : AddSubgroup (Additive ℝˣ)) [Fintype H] :
    Fintype.card H ≤ 2 := by
  let S : Finset (Additive ℝˣ) := {Additive.ofMul (1 : ℝˣ), Additive.ofMul (-1 : ℝˣ)}
  have hsub : ∀ h : H, h.1 ∈ S := by
    intro h
    have hfin : IsOfFinAddOrder h := isOfFinAddOrder_of_finite h
    obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hn' : (n • h.1) = 0 := congrArg Subtype.val hn
    have hpow : ((Additive.toMul h.1 : ℝˣ) : ℝ) ^ n = 1 := by
      have h1 : (Additive.toMul h.1 : ℝˣ) ^ n = 1 := by
        change Additive.toMul (n • h.1) = 1; rw [hn']; rfl
      simpa using congrArg Units.val h1
    have habs : |((Additive.toMul h.1 : ℝˣ) : ℝ)| = 1 := by
      have h2 : |((Additive.toMul h.1 : ℝˣ) : ℝ)| ^ n = 1 := by
        rw [← abs_pow, hpow, abs_one]
      have hnn : 0 ≤ |((Additive.toMul h.1 : ℝˣ) : ℝ)| := abs_nonneg _
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (pow_lt_one₀ hnn hlt (Nat.ne_of_gt hn_pos)) h2
      · exact ne_of_gt (one_lt_pow₀ hgt (Nat.ne_of_gt hn_pos)) h2
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
    · have : h.1 = Additive.ofMul (1 : ℝˣ) := by
        apply Additive.toMul.injective; exact Units.ext h1
      simp [S, this]
    · have : h.1 = Additive.ofMul (-1 : ℝˣ) := by
        apply Additive.toMul.injective; exact Units.ext hm1
      simp [S, this]
  have hle : Fintype.card H ≤ S.card := by
    have hinj : Function.Injective (fun h : H => (⟨h.1, hsub h⟩ : S)) := fun a b h =>
      Subtype.ext (congrArg (fun x : S => x.1) h)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  exact le_trans hle (Finset.card_le_two)

lemma nodal_cubic_group_law :
    ∃ φ : Additive ℝˣ ≃ SmoothCubicPoints nodalCubic,
      ∀ u v w : Additive ℝˣ, u ≠ v → v ≠ w → u ≠ w →
        (collinear3 (φ u).1 (φ v).1 (φ w).1 ↔ u + v + w = 0) := by
  let f : Additive ℝˣ → RP2 := fun t =>
    let r : ℝ := ((Additive.toMul t : ℝˣ) : ℝ)
    mkRP2 (r ^ 2, r, 1 - r ^ 3) (fun h => (Additive.toMul t).ne_zero (congrArg (fun v : Vec3 => v.2.1) h))
  have hf_mem : ∀ t : Additive ℝˣ, vanishesCubic nodalCubic (f t) ∧ ¬ IsSingularCubic nodalCubic (f t) := by
    intro t
    set r : ℝ := ((Additive.toMul t : ℝˣ) : ℝ)
    constructor
    · change evalCubic nodalCubic (r ^ 2, r, 1 - r ^ 3) = 0
      rw [evalCubic_nodal]; ring
    · rw [isSingularCubic_iff_mkRP2]
      intro h0
      have hz : r ^ 2 * r = 0 := by
        simpa [gradCubic, nodalCubic] using congrArg (fun v : Vec3 => v.2.2) h0
      exact (Additive.toMul t).ne_zero (by
        rcases mul_eq_zero.mp hz with h | h
        · exact sq_eq_zero_iff.mp h
        · exact h)
  have hbij : Function.Bijective (fun t : Additive ℝˣ => (⟨f t, hf_mem t⟩ : SmoothCubicPoints nodalCubic)) := by
    constructor
    · intro t1 t2 h
      have hval : f t1 = f t2 := congrArg Subtype.val h
      obtain ⟨c, hc, hvec⟩ := (mkRP2_eq_iff _ _).mp hval
      set r1 : ℝ := ((Additive.toMul t1 : ℝˣ) : ℝ)
      set r2 : ℝ := ((Additive.toMul t2 : ℝˣ) : ℝ)
      have h1 : r2 ^ 2 = c * r1 ^ 2 := congrArg (fun v : Vec3 => v.1) hvec
      have h2 : r2 = c * r1 := congrArg (fun v : Vec3 => v.2.1) hvec
      have h3 : 1 - r2 ^ 3 = c * (1 - r1 ^ 3) := congrArg (fun v : Vec3 => v.2.2) hvec
      have hc1 : c = 1 := by
        have : c * (c - 1) * r1 ^ 2 = 0 := by linear_combination h1 - r2 * h2 - c * r1 * h2
        have hne : r1 ^ 2 ≠ 0 := pow_ne_zero 2 (Additive.toMul t1).ne_zero
        have : c * (c - 1) = 0 := (mul_eq_zero.mp this).resolve_right hne
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
      rw [hc1, one_mul] at h2
      exact Additive.toMul.injective (Units.ext h2.symm)
    · rintro ⟨p, hpv, hps⟩
      set u := repVec p
      have hu_eq : u.1 * u.2.1 * u.2.2 + u.1 ^ 3 - u.2.1 ^ 3 = 0 := by
        rw [vanishesCubic_iff, evalCubic_nodal] at hpv; exact hpv
      have hux : u.1 ≠ 0 := by
        intro hx0
        rw [hx0] at hu_eq; simp only [zero_mul, zero_pow (by norm_num : 3 ≠ 0), add_zero, zero_sub, neg_eq_zero] at hu_eq
        have hy0 : u.2.1 = 0 := by
          rcases mul_eq_zero.mp (show u.2.1 * u.2.1 ^ 2 = 0 by linarith) with h | h
          · exact h
          · exact sq_eq_zero_iff.mp h
        apply hps; change gradCubic nodalCubic u = (0, 0, 0)
        simp [gradCubic, nodalCubic, hx0, hy0]
      have huy : u.2.1 ≠ 0 := by
        intro hy0
        rw [hy0] at hu_eq; simp only [mul_zero, zero_mul, zero_add, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at hu_eq
        have hx0 : u.1 = 0 := by
          rcases mul_eq_zero.mp (show u.1 * u.1 ^ 2 = 0 by linarith) with h | h
          · exact h
          · exact sq_eq_zero_iff.mp h
        exact hux hx0
      let r : ℝˣ := Units.mk0 (u.1 / u.2.1) (div_ne_zero hux huy)
      refine ⟨Additive.ofMul r, Subtype.ext ?_⟩
      change f (Additive.ofMul r) = p
      rw [← mkRP2_repVec p]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1 ^ 2 / u.1, div_ne_zero (pow_ne_zero 2 huy) hux, ?_⟩
      change u = smul3 (u.2.1 ^ 2 / u.1) ((u.1 / u.2.1) ^ 2, u.1 / u.2.1, 1 - (u.1 / u.2.1) ^ 3)
      simp only [smul3]
      refine Prod.ext (by field_simp [hux, huy])
        (Prod.ext (by field_simp [hux, huy]) (by field_simp [hux, huy]; linarith))
  refine ⟨Equiv.ofBijective _ hbij, fun u v w huv hvw huw => ?_⟩
  have hne_pt : f u ≠ f v := fun h => huv (hbij.1 (Subtype.ext h))
  change collinear3 (f u) (f v) (f w) ↔ u + v + w = 0
  rw [collinear3_mkRP2_iff _ _ _ hne_pt]
  set r1 : ℝ := ((Additive.toMul u : ℝˣ) : ℝ)
  set r2 : ℝ := ((Additive.toMul v : ℝˣ) : ℝ)
  set r3 : ℝ := ((Additive.toMul w : ℝˣ) : ℝ)
  have hdet : det3 (r1 ^ 2, r1, 1 - r1 ^ 3) (r2 ^ 2, r2, 1 - r2 ^ 3) (r3 ^ 2, r3, 1 - r3 ^ 3) =
      (r1 - r2) * (r2 - r3) * (r3 - r1) * (r1 * r2 * r3 - 1) := by
    simp only [det3, dot3, cross3]; ring
  rw [hdet, mul_eq_zero]
  have h12 : r1 - r2 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Additive.toMul.injective (Units.ext h)))
  have h23 : r2 - r3 ≠ 0 := sub_ne_zero.mpr (fun h => hvw (Additive.toMul.injective (Units.ext h)))
  have h31 : r3 - r1 ≠ 0 := sub_ne_zero.mpr (fun h => huw (Additive.toMul.injective (Units.ext h.symm)))
  have hfac : (r1 - r2) * (r2 - r3) * (r3 - r1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h12 h23) h31
  rw [or_iff_right hfac, sub_eq_zero]
  constructor
  · intro h
    apply Additive.toMul.injective; apply Units.ext
    simpa [r1, r2, r3] using h
  · intro h
    have := congrArg (fun x => ((Additive.toMul x : ℝˣ) : ℝ)) h
    simpa [r1, r2, r3] using this

lemma finite_addSubgroup_real_card_le_two (H : AddSubgroup ℝ) [Fintype H] :
    Fintype.card H ≤ 2 := by
  have hall : ∀ h : H, h = 0 := by
    intro h
    obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite h)
    have hn' : (n : ℝ) * h.1 = 0 := by
      have : n • h.1 = 0 := congrArg Subtype.val hn
      simpa [nsmul_eq_mul] using this
    exact Subtype.ext ((mul_eq_zero.mp hn').resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)))
  have hle : Fintype.card H ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
  omega

lemma cuspidal_cubic_group_law :
    ∃ φ : ℝ ≃ SmoothCubicPoints cuspidalCubic,
      ∀ u v w : ℝ, u ≠ v → v ≠ w → u ≠ w →
        (collinear3 (φ u).1 (φ v).1 (φ w).1 ↔ u + v + w = 0) := by
  let f : ℝ → RP2 := fun t => mkRP2 (t, 1, t ^ 3) (fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.1) h))
  have hf_mem : ∀ t : ℝ, vanishesCubic cuspidalCubic (f t) ∧ ¬ IsSingularCubic cuspidalCubic (f t) := by
    intro t; constructor
    · change evalCubic cuspidalCubic (t, 1, t ^ 3) = 0; rw [evalCubic_cuspidal]; ring
    · rw [isSingularCubic_iff_mkRP2]; intro h0
      have := congrArg (fun v : Vec3 => v.2.2) h0; simp [gradCubic, cuspidalCubic] at this
  have hbij : Function.Bijective (fun t : ℝ => (⟨f t, hf_mem t⟩ : SmoothCubicPoints cuspidalCubic)) := by
    constructor
    · intro t1 t2 h
      obtain ⟨c, -, hvec⟩ := (mkRP2_eq_iff _ _).mp (congrArg Subtype.val h : f t1 = f t2)
      have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v : Vec3 => v.2.1) hvec; linarith
      have ht : t2 = c * t1 := congrArg (fun v : Vec3 => v.1) hvec
      rw [hc1, one_mul] at ht; exact ht.symm
    · rintro ⟨p, hpv, hps⟩
      set u := repVec p
      have hu_eq : u.2.1 ^ 2 * u.2.2 - u.1 ^ 3 = 0 := by
        rw [vanishesCubic_iff, evalCubic_cuspidal] at hpv; exact hpv
      have huy : u.2.1 ≠ 0 := by
        intro hy0
        rw [hy0] at hu_eq; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_sub, neg_eq_zero] at hu_eq
        have hx0 : u.1 = 0 := by
          rcases mul_eq_zero.mp (show u.1 * u.1 ^ 2 = 0 by linarith) with h | h
          · exact h
          · exact sq_eq_zero_iff.mp h
        apply hps; change gradCubic cuspidalCubic u = (0, 0, 0)
        simp [gradCubic, cuspidalCubic, hx0, hy0]
      refine ⟨u.1 / u.2.1, Subtype.ext ?_⟩
      change f (u.1 / u.2.1) = p
      rw [← mkRP2_repVec p]
      refine (mkRP2_eq_iff _ _).mpr ⟨u.2.1, huy, ?_⟩
      change u = smul3 u.2.1 (u.1 / u.2.1, 1, (u.1 / u.2.1) ^ 3)
      simp only [smul3]
      refine Prod.ext (by field_simp [huy]) (Prod.ext (by ring) (by field_simp [huy]; linarith))
  refine ⟨Equiv.ofBijective _ hbij, fun u v w huv hvw huw => ?_⟩
  have hne_pt : f u ≠ f v := fun h => huv (hbij.1 (Subtype.ext h))
  change collinear3 (f u) (f v) (f w) ↔ u + v + w = 0
  rw [collinear3_mkRP2_iff _ _ _ hne_pt]
  have hdet : det3 (u, 1, u ^ 3) (v, 1, v ^ 3) (w, 1, w ^ 3) =
      -(u - v) * (v - w) * (w - u) * (u + v + w) := by
    simp only [det3, dot3, cross3]; ring
  rw [hdet, mul_eq_zero]
  have hfac : -(u - v) * (v - w) * (w - u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr huv)) (sub_ne_zero.mpr hvw))
      (sub_ne_zero.mpr (Ne.symm huw))
  rw [or_iff_right hfac]

end Conjectures.Goldbach.GreenTao2013

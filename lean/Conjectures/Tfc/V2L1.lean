import Mathlib

private theorem V2L1_sq_log (A t : ℝ) (hA : A ≠ 0) :
    (A * t) ^ 2 * Real.log (A * t) =
      A ^ 2 * (Real.log A * t ^ 2 + t ^ 2 * Real.log t) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [Real.log_mul hA ht]
    ring

private theorem V2L1_sq_log_sq (A t : ℝ) (hA : A ≠ 0) :
    (A * t) ^ 2 * (Real.log (A * t)) ^ 2 =
      A ^ 2 * ((Real.log A) ^ 2 * t ^ 2 + 2 * Real.log A * (t ^ 2 * Real.log t)
        + t ^ 2 * (Real.log t) ^ 2) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [Real.log_mul hA ht]
    ring

private theorem V2L1_aff {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (u : X → ℝ) (A : ℝ) (hA : A ≠ 0)
    (h2 : MeasureTheory.Integrable (fun x => u x ^ 2) μ)
    (hE : MeasureTheory.Integrable (fun x => u x ^ 2 * Real.log (u x)) μ)
    (hM : MeasureTheory.Integrable (fun x => u x ^ 2 * (Real.log (u x)) ^ 2) μ) :
    MeasureTheory.Integrable (fun x => (A * u x) ^ 2) μ ∧
    MeasureTheory.Integrable (fun x => (A * u x) ^ 2 * Real.log (A * u x)) μ ∧
    MeasureTheory.Integrable (fun x => (A * u x) ^ 2 * (Real.log (A * u x)) ^ 2) μ ∧
    (∫ x, (A * u x) ^ 2 ∂μ) = A ^ 2 * ∫ x, u x ^ 2 ∂μ ∧
    (∫ x, (A * u x) ^ 2 * Real.log (A * u x) ∂μ) =
      A ^ 2 * (Real.log A * (∫ x, u x ^ 2 ∂μ) + ∫ x, u x ^ 2 * Real.log (u x) ∂μ) ∧
    (∫ x, (A * u x) ^ 2 * (Real.log (A * u x)) ^ 2 ∂μ) =
      A ^ 2 * ((Real.log A) ^ 2 * (∫ x, u x ^ 2 ∂μ)
        + 2 * Real.log A * (∫ x, u x ^ 2 * Real.log (u x) ∂μ)
        + ∫ x, u x ^ 2 * (Real.log (u x)) ^ 2 ∂μ) := by
  have e1 : (fun x => (A * u x) ^ 2) = fun x => A ^ 2 * u x ^ 2 := by
    funext x
    ring
  have e2 : (fun x => (A * u x) ^ 2 * Real.log (A * u x)) =
      fun x => A ^ 2 * (Real.log A * u x ^ 2 + u x ^ 2 * Real.log (u x)) := by
    funext x
    exact V2L1_sq_log A (u x) hA
  have e3 : (fun x => (A * u x) ^ 2 * (Real.log (A * u x)) ^ 2) =
      fun x => A ^ 2 * ((Real.log A) ^ 2 * u x ^ 2 + 2 * Real.log A * (u x ^ 2 * Real.log (u x))
        + u x ^ 2 * (Real.log (u x)) ^ 2) := by
    funext x
    exact V2L1_sq_log_sq A (u x) hA
  have a1 : MeasureTheory.Integrable (fun x => Real.log A * u x ^ 2) μ := h2.const_mul _
  have a2 : MeasureTheory.Integrable (fun x => (Real.log A) ^ 2 * u x ^ 2) μ := h2.const_mul _
  have a3 : MeasureTheory.Integrable
      (fun x => 2 * Real.log A * (u x ^ 2 * Real.log (u x))) μ := hE.const_mul _
  have a1E : MeasureTheory.Integrable
      (fun x => Real.log A * u x ^ 2 + u x ^ 2 * Real.log (u x)) μ := a1.add hE
  have a23 : MeasureTheory.Integrable
      (fun x => (Real.log A) ^ 2 * u x ^ 2 + 2 * Real.log A * (u x ^ 2 * Real.log (u x))) μ :=
    a2.add a3
  have a23M : MeasureTheory.Integrable
      (fun x => (Real.log A) ^ 2 * u x ^ 2 + 2 * Real.log A * (u x ^ 2 * Real.log (u x))
        + u x ^ 2 * (Real.log (u x)) ^ 2) μ := a23.add hM
  rw [e1, e2, e3]
  refine ⟨h2.const_mul _, a1E.const_mul _, a23M.const_mul _, ?_, ?_, ?_⟩
  · rw [MeasureTheory.integral_const_mul]
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add a1 hE,
      MeasureTheory.integral_const_mul]
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add a23 hM,
      MeasureTheory.integral_add a2 a3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]

private theorem V2L1_scale_integral (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (l : ℝ) (hl : 0 < l) :
    (∫ x, l ^ 3 * φ (l • x)) = ∫ x, φ x := by
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_smul MeasureTheory.volume φ l,
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hl 3)), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hl.ne'), one_mul]

private theorem V2L1_scl (u : EuclideanSpace ℝ (Fin 3) → ℝ) (l : ℝ) (hl : 0 < l)
    (h2 : MeasureTheory.Integrable (fun x => u x ^ 2))
    (hE : MeasureTheory.Integrable (fun x => u x ^ 2 * Real.log (u x)))
    (hM : MeasureTheory.Integrable (fun x => u x ^ 2 * (Real.log (u x)) ^ 2)) :
    (∫ x, (l ^ (3/2:ℝ) * u (l • x)) ^ 2) = ∫ x, u x ^ 2 ∧
    (∫ x, (l ^ (3/2:ℝ) * u (l • x)) ^ 2 * Real.log (l ^ (3/2:ℝ) * u (l • x))) =
      3/2 * Real.log l * (∫ x, u x ^ 2) + ∫ x, u x ^ 2 * Real.log (u x) ∧
    (∫ x, (l ^ (3/2:ℝ) * u (l • x)) ^ 2 * (Real.log (l ^ (3/2:ℝ) * u (l • x))) ^ 2) =
      (3/2 * Real.log l) ^ 2 * (∫ x, u x ^ 2)
        + 2 * (3/2 * Real.log l) * (∫ x, u x ^ 2 * Real.log (u x))
        + ∫ x, u x ^ 2 * (Real.log (u x)) ^ 2 := by
  have hA : l ^ (3/2:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
  have hA2 : (l ^ (3/2:ℝ)) ^ 2 = l ^ 3 := by
    rw [← Real.rpow_natCast (l ^ (3/2:ℝ)) 2, ← Real.rpow_mul hl.le, ← Real.rpow_natCast l 3]
    norm_num
  have hlog : Real.log (l ^ (3/2:ℝ)) = 3/2 * Real.log l := Real.log_rpow hl _
  have a1 : MeasureTheory.Integrable (fun x => 3/2 * Real.log l * u x ^ 2) := h2.const_mul _
  have a2 : MeasureTheory.Integrable (fun x => (3/2 * Real.log l) ^ 2 * u x ^ 2) :=
    h2.const_mul _
  have a3 : MeasureTheory.Integrable
      (fun x => 2 * (3/2 * Real.log l) * (u x ^ 2 * Real.log (u x))) := hE.const_mul _
  have a23 : MeasureTheory.Integrable
      (fun x => (3/2 * Real.log l) ^ 2 * u x ^ 2
        + 2 * (3/2 * Real.log l) * (u x ^ 2 * Real.log (u x))) := a2.add a3
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun x => (l ^ (3/2:ℝ) * u (l • x)) ^ 2) = fun x => l ^ 3 * u (l • x) ^ 2 := by
      funext x
      rw [mul_pow, hA2]
    have s : (∫ x, l ^ 3 * u (l • x) ^ 2) = ∫ x, u x ^ 2 :=
      V2L1_scale_integral (fun y => u y ^ 2) l hl
    rw [e, s]
  · have e : (fun x => (l ^ (3/2:ℝ) * u (l • x)) ^ 2 * Real.log (l ^ (3/2:ℝ) * u (l • x))) =
        fun x => l ^ 3 * (3/2 * Real.log l * u (l • x) ^ 2
          + u (l • x) ^ 2 * Real.log (u (l • x))) := by
      funext x
      rw [V2L1_sq_log _ _ hA, hA2, hlog]
    have s : (∫ x, l ^ 3 * (3/2 * Real.log l * u (l • x) ^ 2
          + u (l • x) ^ 2 * Real.log (u (l • x)))) =
        ∫ x, 3/2 * Real.log l * u x ^ 2 + u x ^ 2 * Real.log (u x) :=
      V2L1_scale_integral (fun y => 3/2 * Real.log l * u y ^ 2 + u y ^ 2 * Real.log (u y)) l hl
    rw [e, s, MeasureTheory.integral_add a1 hE, MeasureTheory.integral_const_mul]
  · have e : (fun x => (l ^ (3/2:ℝ) * u (l • x)) ^ 2
          * (Real.log (l ^ (3/2:ℝ) * u (l • x))) ^ 2) =
        fun x => l ^ 3 * ((3/2 * Real.log l) ^ 2 * u (l • x) ^ 2
          + 2 * (3/2 * Real.log l) * (u (l • x) ^ 2 * Real.log (u (l • x)))
          + u (l • x) ^ 2 * (Real.log (u (l • x))) ^ 2) := by
      funext x
      rw [V2L1_sq_log_sq _ _ hA, hA2, hlog]
    have s : (∫ x, l ^ 3 * ((3/2 * Real.log l) ^ 2 * u (l • x) ^ 2
          + 2 * (3/2 * Real.log l) * (u (l • x) ^ 2 * Real.log (u (l • x)))
          + u (l • x) ^ 2 * (Real.log (u (l • x))) ^ 2)) =
        ∫ x, (3/2 * Real.log l) ^ 2 * u x ^ 2
          + 2 * (3/2 * Real.log l) * (u x ^ 2 * Real.log (u x))
          + u x ^ 2 * (Real.log (u x)) ^ 2 :=
      V2L1_scale_integral (fun y => (3/2 * Real.log l) ^ 2 * u y ^ 2
          + 2 * (3/2 * Real.log l) * (u y ^ 2 * Real.log (u y))
          + u y ^ 2 * (Real.log (u y)) ^ 2) l hl
    rw [e, s, MeasureTheory.integral_add a23 hM, MeasureTheory.integral_add a2 a3,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

private theorem V2L1_core (g : EuclideanSpace ℝ (Fin 3) → ℝ) (b e m : ℝ)
    (hb : (∫ x, g x ^ 2) = b)
    (he : (∫ x, g x ^ 2 * Real.log (g x)) = e)
    (hm : (∫ x, g x ^ 2 * (Real.log (g x)) ^ 2) = m)
    (hBpos : 0 < b)
    (hI2 : MeasureTheory.Integrable (fun x => g x ^ 2))
    (hIE : MeasureTheory.Integrable (fun x => g x ^ 2 * Real.log (g x)))
    (hIM : MeasureTheory.Integrable (fun x => g x ^ 2 * (Real.log (g x)) ^ 2))
    (l : ℝ) (hl : 0 < l) :
    (∫ x, (g x / Real.sqrt b) ^ 2) = 1 ∧
    (∫ x, (l ^ (3/2:ℝ) * (g (l • x) / Real.sqrt b)) ^ 2) = 1 ∧
    (∫ x, (l ^ (3/2:ℝ) * (g (l • x) / Real.sqrt b)) ^ 2
        * Real.log (l ^ (3/2:ℝ) * (g (l • x) / Real.sqrt b))) =
      3/2 * Real.log l + (e / b - Real.log b / 2) ∧
    (∫ x, (l ^ (3/2:ℝ) * (g (l • x) / Real.sqrt b)) ^ 2
        * (Real.log (l ^ (3/2:ℝ) * (g (l • x) / Real.sqrt b))) ^ 2) =
      (3/2 * Real.log l) ^ 2 + 2 * (3/2 * Real.log l) * (e / b - Real.log b / 2)
        + (m / b - Real.log b * (e / b) + (Real.log b) ^ 2 / 4) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hBpos
  have hA : (Real.sqrt b)⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hA2 : ((Real.sqrt b)⁻¹) ^ 2 = b⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hBpos.le]
  have hlogA : Real.log ((Real.sqrt b)⁻¹) = -(Real.log b / 2) := by
    rw [Real.log_inv, Real.log_sqrt hBpos.le]
  have hbb : b⁻¹ * b = 1 := inv_mul_cancel₀ hBpos.ne'
  obtain ⟨i2, iE, iM, v2, vE, vM⟩ :=
    V2L1_aff MeasureTheory.volume g (Real.sqrt b)⁻¹ hA hI2 hIE hIM
  obtain ⟨w2, wE, wM⟩ := V2L1_scl (fun y => (Real.sqrt b)⁻¹ * g y) l hl i2 iE iM
  rw [hA2, hb] at v2
  rw [hA2, hlogA, hb, he] at vE
  rw [hA2, hlogA, hb, he, hm] at vM
  have hfun : ∀ y : EuclideanSpace ℝ (Fin 3), g y / Real.sqrt b = (Real.sqrt b)⁻¹ * g y := by
    intro y
    rw [div_eq_inv_mul]
  simp only [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v2]
    exact hbb
  · rw [w2, v2]
    exact hbb
  · rw [wE, v2, vE]
    linear_combination (3/2 * Real.log l - Real.log b / 2) * hbb
  · rw [wM, v2, vE, vM]
    linear_combination (3/2 * Real.log l - Real.log b / 2) ^ 2 * hbb

theorem Conjectures.Tfc.V2L1 : (by
    classical
    exact
      let X := EuclideanSpace ℝ (Fin 3)
      let B := fun f : X → ℝ => ∫ x, f x ^ 2
      let E := fun f : X → ℝ => ∫ x, f x ^ 2 * Real.log (f x)
      let M := fun f : X → ℝ => ∫ x, f x ^ 2 * (Real.log (f x))^2
      ∀ (g : X → ℝ) (J : (X → ℝ) → ℝ) (τ : ℝ),
        Measurable g → (∀ x, 0 ≤ g x) → 0 < B g →
        MeasureTheory.Integrable (fun x => g x ^ 2) →
        MeasureTheory.Integrable (fun x => g x ^ 2 * Real.log (g x)) →
        MeasureTheory.Integrable (fun x => g x ^ 2 * (Real.log (g x))^2) →
        let b := B g
        let h := fun x => g x / Real.sqrt b
        let scale := fun (l : ℝ) (x : X) => l ^ (3/2:ℝ) * h (l • x)
        J h = J g / b → (∀ l : ℝ, 0 < l → J (scale l) = J h - B h * Real.log l) →
        let l := Real.exp ((-2/3:ℝ) * (E g / b - Real.log b / 2))
        let f := scale l
        B f = 1 ∧ E f = 0 ∧ M f = M g / b - (E g / b)^2 ∧
        J f = J g / b + (2/3:ℝ) * E g / b - Real.log b / 3 ∧
        J f - τ/2 * M f = J g / b + (2/3:ℝ) * E g / b - Real.log b / 3 -
          τ/2 * (M g/b - (E g/b)^2) ∧
        (∀ (b' e' m' j' : ℕ → ℝ), Filter.Tendsto b' Filter.atTop (nhds 1) → Filter.Tendsto e' Filter.atTop (nhds 0) →
          Filter.Tendsto m' Filter.atTop (nhds (M g)) → Filter.Tendsto j' Filter.atTop (nhds (J g)) →
          Filter.Tendsto (fun k => j' k / b' k + (2/3:ℝ)*e' k/b' k - Real.log (b' k)/3 -
            τ/2*(m' k/b' k - (e' k/b' k)^2)) Filter.atTop (nhds (J g - τ/2*M g)))) := by
  intro X B E M g J τ _hgm _hg0 hBpos hI2 hIE hIM b h scale hJh hJs l f
  have hl : 0 < l := Real.exp_pos _
  have hlog : Real.log l = (-2/3:ℝ) * (E g / b - Real.log b / 2) := Real.log_exp _
  obtain ⟨kh, k1, k2, k3⟩ :=
    V2L1_core g (B g) (E g) (M g) rfl rfl rfl hBpos hI2 hIE hIM l hl
  have hB : B f = 1 := k1
  have hE : E f = 0 := by
    have h0 : E f = 3/2 * Real.log l + (E g / b - Real.log b / 2) := k2
    rw [h0, hlog]
    ring
  have hM : M f = M g / b - (E g / b) ^ 2 := by
    have h0 : M f = (3/2 * Real.log l) ^ 2
        + 2 * (3/2 * Real.log l) * (E g / b - Real.log b / 2)
        + (M g / b - Real.log b * (E g / b) + (Real.log b) ^ 2 / 4) := k3
    rw [h0, hlog]
    ring
  have hJ : J f = J g / b + (2/3:ℝ) * E g / b - Real.log b / 3 := by
    have h1 : J f = J h - B h * Real.log l := hJs l hl
    have h2 : B h = 1 := kh
    rw [h1, hJh, h2, hlog]
    ring
  refine ⟨hB, hE, hM, hJ, ?_, ?_⟩
  · rw [hJ, hM]
  · intro b' e' m' j' hb' he' hm' hj'
    have t1 : Filter.Tendsto (fun k => j' k / b' k) Filter.atTop (nhds (J g)) := by
      have h0 := hj'.div hb' one_ne_zero
      rw [div_one] at h0
      first
        | exact h0
        | exact Filter.Tendsto.congr (fun _ => rfl) h0
    have t2 : Filter.Tendsto (fun k => (2/3:ℝ) * e' k / b' k) Filter.atTop (nhds 0) := by
      have h0 := (he'.const_mul (2/3:ℝ)).div hb' one_ne_zero
      rw [div_one, mul_zero] at h0
      first
        | exact h0
        | exact Filter.Tendsto.congr (fun _ => rfl) h0
    have t3 : Filter.Tendsto (fun k => Real.log (b' k) / 3) Filter.atTop (nhds 0) := by
      simpa using (hb'.log one_ne_zero).div_const 3
    have t4 : Filter.Tendsto (fun k => m' k / b' k) Filter.atTop (nhds (M g)) := by
      have h0 := hm'.div hb' one_ne_zero
      rw [div_one] at h0
      first
        | exact h0
        | exact Filter.Tendsto.congr (fun _ => rfl) h0
    have t5 : Filter.Tendsto (fun k => (e' k / b' k) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (he'.div hb' one_ne_zero).pow 2
    have key := ((t1.add t2).sub t3).sub ((t4.sub t5).const_mul (τ / 2))
    simpa using key

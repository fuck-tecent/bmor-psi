import Mathlib

theorem Conjectures.Tfc.Remark11StationaryIdentification : (by
    classical
    exact
    ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
    let n : ℝ := N;
    let X := EuclideanSpace ℝ (Fin N);
    let p := (n + α + 2) / (n + 1);
    let q := 2 * (n + 2) / (n + 1);
    let θ := ((n + α)*q - 2*n*p) / (n*p*(q-2));
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma ((n-α)/2) / (Real.pi^(n/2) * (2:ℝ)^α * Real.Gamma (α/2))
        * ‖z‖^(α-n);
    let Q : (X → ℝ) → ℝ := fun w =>
      (∫ x : X, (∫ y : X, K (x-y) * |w y|^p) * |w x|^p) /
        ((∫ x : X, |w x|^(2:ℕ))^(p*θ) *
          (∫ x : X, |w x|^q)^(2*p*(1-θ)/q));
    let admissible : (X → ℝ) → Prop := fun w =>
      MeasureTheory.MemLp w 2 MeasureTheory.volume ∧ MeasureTheory.MemLp w (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (w =ᵐ[MeasureTheory.volume] (fun _ => 0));
    let v : X → ℝ := fun x => (1 + ‖x‖^(2:ℕ))^(-(n+1)/2);
    let bound : ℝ := n*(n+α+2) / (Real.pi^(α/2) * (2:ℝ)^(α+1) * (n+2)) *
      (Real.Gamma ((n-α)/2) / Real.Gamma ((n+α)/2+1)) *
      ((n+2)/(2*(n+1)) * (Real.Gamma (n+1) / Real.Gamma (n/2+1)))^(α/n);
    let V : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y)*|f y|^p
    ∀ C : Set (X → ℝ), α ≠ 2 →
      (∀ u ∈ C, (∀ᵐ x ∂MeasureTheory.volume, 0 < u x ∧
        V u x = (u x)^(2-p)+(u x)^(q-p))) →
      (∀ u ∈ C, ∀ j ∈ C, V u =ᵐ[MeasureTheory.volume] V j) →
      (∃ u ∈ C, ∀ w : X → ℝ, admissible w → Q w ≤ Q u) →
      (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (fun x : X => a*v (b • x)) ∈ C) →
      ∀ w : X → ℝ, admissible w → Q w ≤ Q v) := by
  intro N α hN hα0 hαN n X p q θ K Q admissible v _bound V C _ hstat hVeq hmax hex w hw
  rcases hmax with ⟨u, huC, hu_max⟩
  rcases hex with ⟨a, b, ha0, hb0, huvC⟩
  let uv : X → ℝ := fun x => a * v (b • x)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hN
  have hn1_pos : (0 : ℝ) < n + 1 := by linarith
  have h2mp_pos : 0 < 2 - p := by
    have : 2 - p = (n - α) / (n + 1) := by dsimp [p]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hn1_pos
  have hqmp_pos : 0 < q - p := by
    have : q - p = (n + 2 - α) / (n + 1) := by dsimp [p, q]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hn1_pos
  have hu_eq_uv : u =ᵐ[MeasureTheory.volume] uv := by
    filter_upwards [hstat u huC, hstat uv huvC, hVeq u huC uv huvC] with x ⟨hu_pos, hu_eq⟩ ⟨huv_pos, huv_eq⟩ hVx
    have heq : (u x) ^ (2 - p) + (u x) ^ (q - p) = (uv x) ^ (2 - p) + (uv x) ^ (q - p) := by
      rw [← hu_eq, ← huv_eq, hVx]
    rcases lt_trichotomy (u x) (uv x) with hlt | heq' | hgt
    · have h1 := Real.rpow_lt_rpow (le_of_lt hu_pos) hlt h2mp_pos
      have h2 := Real.rpow_lt_rpow (le_of_lt hu_pos) hlt hqmp_pos
      linarith
    · exact heq'
    · have h1 := Real.rpow_lt_rpow (le_of_lt huv_pos) hgt h2mp_pos
      have h2 := Real.rpow_lt_rpow (le_of_lt huv_pos) hgt hqmp_pos
      linarith
  have hQu_eq_Quv : Q u = Q uv := by
    have hnum : (∫ x : X, (∫ y : X, K (x - y) * |u y| ^ p) * |u x| ^ p) =
        ∫ x : X, (∫ y : X, K (x - y) * |uv y| ^ p) * |uv x| ^ p := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hVeq u huC uv huvC, hu_eq_uv] with x hVx hux
      change V u x * |u x| ^ p = V uv x * |uv x| ^ p
      rw [hVx, hux]
    have hden1 : (∫ x : X, |u x| ^ (2 : ℕ)) = ∫ x : X, |uv x| ^ (2 : ℕ) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hu_eq_uv] with x hux
      rw [hux]
    have hden2 : (∫ x : X, |u x| ^ q) = ∫ x : X, |uv x| ^ q := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hu_eq_uv] with x hux
      rw [hux]
    dsimp [Q]
    rw [hnum, hden1, hden2]
  have hQuv_eq_Qv : Q uv = Q v := by
    have hfr : Module.finrank ℝ X = N := finrank_euclideanSpace_fin
    have hbn_eq : (b ^ N)⁻¹ = b ^ (-n) := by
      rw [← Real.rpow_natCast b N, ← Real.rpow_neg (le_of_lt hb0)]
    have hden1 : (∫ x : X, |uv x| ^ (2 : ℕ)) = a ^ (2 : ℕ) * b ^ (-n) * ∫ x : X, |v x| ^ (2 : ℕ) := by
      have h1 : (fun x : X => |uv x| ^ (2 : ℕ)) = fun x => a ^ (2 : ℕ) * |v (b • x)| ^ (2 : ℕ) := by
        funext x
        dsimp [uv]
        rw [abs_mul, abs_of_pos ha0, mul_pow]
      rw [h1, MeasureTheory.integral_const_mul]
      have h2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := MeasureTheory.volume)
        (fun x : X => |v x| ^ (2 : ℕ)) b (hR := le_of_lt hb0)
      rw [hfr, smul_eq_mul, hbn_eq] at h2
      rw [h2]
      ring
    have hden2 : (∫ x : X, |uv x| ^ q) = a ^ q * b ^ (-n) * ∫ x : X, |v x| ^ q := by
      have h1 : (fun x : X => |uv x| ^ q) = fun x => a ^ q * |v (b • x)| ^ q := by
        funext x
        dsimp [uv]
        rw [abs_mul, abs_of_pos ha0, Real.mul_rpow (le_of_lt ha0) (abs_nonneg _)]
      rw [h1, MeasureTheory.integral_const_mul]
      have h2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := MeasureTheory.volume)
        (fun x : X => |v x| ^ q) b (hR := le_of_lt hb0)
      rw [hfr, smul_eq_mul, hbn_eq] at h2
      rw [h2]
      ring
    have hK_scale : ∀ z : X, K (b⁻¹ • z) = b ^ (n - α) * K z := by
      intro z
      dsimp [K]
      by_cases hz : z = 0
      · simp [hz]
      · have hbz : b⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero (ne_of_gt hb0)) hz
        simp only [hbz, hz, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0),
          Real.mul_rpow (le_of_lt (inv_pos.mpr hb0)) (norm_nonneg z),
          Real.inv_rpow (le_of_lt hb0), ← Real.rpow_neg (le_of_lt hb0)]
        have hexp : -(α - n) = n - α := by ring
        rw [hexp]
        ring
    have hinner : ∀ x : X, (∫ y : X, K (x - y) * |uv y| ^ p) =
        a ^ p * b ^ (-α) * ∫ y : X, K (b • x - y) * |v y| ^ p := by
      intro x
      have h1 : (fun y : X => K (x - y) * |uv y| ^ p) =
          fun y => (a ^ p * b ^ (n - α)) * (K (b • x - b • y) * |v (b • y)| ^ p) := by
        funext y
        dsimp [uv]
        rw [abs_mul, abs_of_pos ha0, Real.mul_rpow (le_of_lt ha0) (abs_nonneg _)]
        have hsub : x - y = b⁻¹ • (b • x - b • y) := by
          rw [smul_sub, inv_smul_smul₀ (ne_of_gt hb0), inv_smul_smul₀ (ne_of_gt hb0)]
        rw [hsub, hK_scale (b • x - b • y)]
        ring
      rw [h1, MeasureTheory.integral_const_mul]
      have h2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := MeasureTheory.volume)
        (fun y : X => K (b • x - y) * |v y| ^ p) b (hR := le_of_lt hb0)
      rw [hfr, smul_eq_mul, hbn_eq] at h2
      rw [h2]
      have hb_exp : b ^ (n - α) * b ^ (-n) = b ^ (-α) := by
        rw [← Real.rpow_add hb0]
        congr 1; ring
      calc a ^ p * b ^ (n - α) * (b ^ (-n) * ∫ y : X, K (b • x - y) * |v y| ^ p)
          = a ^ p * (b ^ (n - α) * b ^ (-n)) * ∫ y : X, K (b • x - y) * |v y| ^ p := by ring
        _ = a ^ p * b ^ (-α) * ∫ y : X, K (b • x - y) * |v y| ^ p := by rw [hb_exp]
    have hnum : (∫ x : X, (∫ y : X, K (x - y) * |uv y| ^ p) * |uv x| ^ p) =
        (a ^ (2 * p) * b ^ (-(n + α))) * ∫ x : X, (∫ y : X, K (x - y) * |v y| ^ p) * |v x| ^ p := by
      have h1 : (fun x : X => (∫ y : X, K (x - y) * |uv y| ^ p) * |uv x| ^ p) =
          fun x => (a ^ (2 * p) * b ^ (-α)) * ((∫ y : X, K (b • x - y) * |v y| ^ p) * |v (b • x)| ^ p) := by
        funext x
        rw [hinner x]
        dsimp [uv]
        rw [abs_mul, abs_of_pos ha0, Real.mul_rpow (le_of_lt ha0) (abs_nonneg _)]
        have ha2p : a ^ p * a ^ p = a ^ (2 * p) := by
          rw [← Real.rpow_add ha0]; congr 1; ring
        calc a ^ p * b ^ (-α) * (∫ y : X, K (b • x - y) * |v y| ^ p) * (a ^ p * |v (b • x)| ^ p)
            = (a ^ p * a ^ p) * b ^ (-α) * ((∫ y : X, K (b • x - y) * |v y| ^ p) * |v (b • x)| ^ p) := by ring
          _ = a ^ (2 * p) * b ^ (-α) * ((∫ y : X, K (b • x - y) * |v y| ^ p) * |v (b • x)| ^ p) := by rw [ha2p]
      rw [h1, MeasureTheory.integral_const_mul]
      have h2 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := MeasureTheory.volume)
        (fun x : X => (∫ y : X, K (x - y) * |v y| ^ p) * |v x| ^ p) b (hR := le_of_lt hb0)
      rw [hfr, smul_eq_mul, hbn_eq] at h2
      rw [h2]
      have hb_exp : b ^ (-α) * b ^ (-n) = b ^ (-(n + α)) := by
        rw [← Real.rpow_add hb0]; congr 1; ring
      calc a ^ (2 * p) * b ^ (-α) * (b ^ (-n) * ∫ x : X, (∫ y : X, K (x - y) * |v y| ^ p) * |v x| ^ p)
          = a ^ (2 * p) * (b ^ (-α) * b ^ (-n)) * ∫ x : X, (∫ y : X, K (x - y) * |v y| ^ p) * |v x| ^ p := by ring
        _ = (a ^ (2 * p) * b ^ (-(n + α))) * ∫ x : X, (∫ y : X, K (x - y) * |v y| ^ p) * |v x| ^ p := by rw [hb_exp]
    have hI2_nn : 0 ≤ ∫ x : X, |v x| ^ (2 : ℕ) :=
      MeasureTheory.integral_nonneg fun x => pow_nonneg (abs_nonneg _) 2
    have hIq_nn : 0 ≤ ∫ x : X, |v x| ^ q :=
      MeasureTheory.integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) q
    have hq_pos : 0 < q := div_pos (by linarith) hn1_pos
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hp_pos : 0 < p := div_pos (by linarith) hn1_pos
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    have hq2_ne : q - 2 ≠ 0 := by
      have : q - 2 = 2 / (n + 1) := by dsimp [q]; field_simp; ring
      rw [this]
      exact div_ne_zero (by norm_num) (ne_of_gt hn1_pos)
    have ha_exp : (2 : ℝ) * (p * θ) + q * (2 * p * (1 - θ) / q) = 2 * p := by
      field_simp
      ring
    have hb_exp : (-n) * (p * θ) + (-n) * (2 * p * (1 - θ) / q) = -(n + α) := by
      have hn_ne : n ≠ 0 := ne_of_gt hn_pos
      dsimp [θ]
      field_simp
      ring
    have hden_eq : (∫ x : X, |uv x| ^ (2 : ℕ)) ^ (p * θ) * (∫ x : X, |uv x| ^ q) ^ (2 * p * (1 - θ) / q) =
        (a ^ (2 * p) * b ^ (-(n + α))) *
          ((∫ x : X, |v x| ^ (2 : ℕ)) ^ (p * θ) * (∫ x : X, |v x| ^ q) ^ (2 * p * (1 - θ) / q)) := by
      rw [hden1, hden2,
        Real.mul_rpow (mul_nonneg (pow_nonneg (le_of_lt ha0) 2) (Real.rpow_nonneg (le_of_lt hb0) _)) hI2_nn,
        Real.mul_rpow (pow_nonneg (le_of_lt ha0) 2) (Real.rpow_nonneg (le_of_lt hb0) _),
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (le_of_lt ha0) _) (Real.rpow_nonneg (le_of_lt hb0) _)) hIq_nn,
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt ha0) _) (Real.rpow_nonneg (le_of_lt hb0) _),
        ← Real.rpow_natCast a 2, ← Real.rpow_mul (le_of_lt ha0), ← Real.rpow_mul (le_of_lt hb0),
        ← Real.rpow_mul (le_of_lt ha0), ← Real.rpow_mul (le_of_lt hb0)]
      have hA : a ^ ((2 : ℝ) * (p * θ)) * a ^ (q * (2 * p * (1 - θ) / q)) = a ^ (2 * p) := by
        rw [← Real.rpow_add ha0, ha_exp]
      have hB : b ^ ((-n) * (p * θ)) * b ^ ((-n) * (2 * p * (1 - θ) / q)) = b ^ (-(n + α)) := by
        rw [← Real.rpow_add hb0, hb_exp]
      push_cast
      calc a ^ ((2 : ℝ) * (p * θ)) * b ^ ((-n) * (p * θ)) * (∫ x : X, |v x| ^ (2 : ℕ)) ^ (p * θ) *
            (a ^ (q * (2 * p * (1 - θ) / q)) * b ^ ((-n) * (2 * p * (1 - θ) / q)) *
              (∫ x : X, |v x| ^ q) ^ (2 * p * (1 - θ) / q))
          = (a ^ ((2 : ℝ) * (p * θ)) * a ^ (q * (2 * p * (1 - θ) / q))) *
            (b ^ ((-n) * (p * θ)) * b ^ ((-n) * (2 * p * (1 - θ) / q))) *
            ((∫ x : X, |v x| ^ (2 : ℕ)) ^ (p * θ) * (∫ x : X, |v x| ^ q) ^ (2 * p * (1 - θ) / q)) := by ring
        _ = (a ^ (2 * p) * b ^ (-(n + α))) *
            ((∫ x : X, |v x| ^ (2 : ℕ)) ^ (p * θ) * (∫ x : X, |v x| ^ q) ^ (2 * p * (1 - θ) / q)) := by
            rw [hA, hB]
    have hfactor_ne : a ^ (2 * p) * b ^ (-(n + α)) ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos ha0 _)) (ne_of_gt (Real.rpow_pos_of_pos hb0 _))
    dsimp [Q]
    rw [hnum, hden_eq, mul_div_mul_left _ _ hfactor_ne]
  rw [← hQuv_eq_Qv, ← hQu_eq_Quv]
  exact hu_max w hw

import Conjectures.Erdos.P269.Part18
noncomputable section
/- Inlined local module SourceStageSuffixEnvelope. -/
section


/-! A forecast of complete translated labels, fixed before the remaining clocks are picked. -/

namespace Erdos269Proof

structure SourceStageLongLabel where
  amplifier : ℤ
  shift : ℤ

def SourceStageLongLabel.own (L : SourceStageLongLabel) (u μ : ℤ) : ℤ := u + μ * L.shift

def SourceStageLongLabel.scale (L : SourceStageLongLabel) (μ : ℤ) : ℤ := L.amplifier * μ

def SourceStageLongLabel.prepend (L : SourceStageLongLabel) (amp step : ℤ) : SourceStageLongLabel :=
  ⟨amp * L.amplifier, L.shift + L.amplifier * step⟩

def SourceStageLongLabel.bounded (L : SourceStageLongLabel) (A H : ℤ) : Prop :=
  (0 < L.amplifier ∧ L.amplifier ≤ A) ∧ (-H ≤ L.shift ∧ L.shift ≤ 0)

theorem SourceStageLongLabel.prepend_labels (L : SourceStageLongLabel) (amp step u μ : ℤ) :
    (L.prepend amp step).own u μ = L.own u μ + L.scale μ * step ∧
      (L.prepend amp step).scale μ = amp * L.scale μ := by
  constructor <;> simp only [prepend, own, scale] <;> ring

theorem SourceStageLongLabel.prepend_bounded (L : SourceStageLongLabel) (amp step A H P E : ℤ)
    (hL : L.bounded A H) (ha : 0 < amp ∧ amp ≤ P) (he : -E ≤ step ∧ step ≤ 0) :
    (L.prepend amp step).bounded (P * A) (H + A * E) := by
  have hA : 0 ≤ A := hL.1.1.le.trans hL.1.2
  have hP : 0 ≤ P := ha.1.le.trans ha.2
  have hE : 0 ≤ E := by linarith [he.1, he.2]
  refine ⟨⟨mul_pos ha.1 hL.1.1, mul_le_mul ha.2 hL.1.2 hL.1.1.le hP⟩, ?_⟩
  change -(H + A * E) ≤ L.shift + L.amplifier * step ∧
    L.shift + L.amplifier * step ≤ 0
  have h₁ := mul_le_mul_of_nonneg_left he.1 hL.1.1.le
  have h₂ := mul_le_mul_of_nonneg_right hL.1.2 hE
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hL.1.1.le he.2
  constructor <;> linarith [hL.2.1, hL.2.2]

def sourceStageForecastDomain {X : Type*} (outer : Set X) (M U : ℕ) (A H : ℤ) :
    SourceStageDomain X :=
  fun x h m => x ∈ outer ∧ ∃ (L : SourceStageLongLabel) (u : ℤ) (μ : ℕ),
    L.bounded A H ∧ -(U : ℤ) ≤ u ∧ u ≤ -1 ∧ M ≤ μ ∧ μ < 2 * M ∧
      h = L.own u μ ∧ m = L.scale μ

theorem sourceStageForecastDomain_prepend {X : Type*} {inner outer : Set X}
    (hsub : inner ⊆ outer) {M U : ℕ} {A H P E amp step : ℤ}
    (ha : 0 < amp ∧ amp ≤ P) (he : -E ≤ step ∧ step ≤ 0) :
    ∀ x h m, sourceStageForecastDomain inner M U A H x h m →
      sourceStageForecastDomain outer M U (P * A) (H + A * E) x (h + m * step) (amp * m) := by
  rintro x h m ⟨hx, L, u, μ, hL, hu, hu', hμ, hμ', rfl, rfl⟩
  have heq := L.prepend_labels amp step u μ
  exact ⟨hsub hx, L.prepend amp step, u, μ, L.prepend_bounded amp step A H P E hL ha he,
    hu, hu', hμ, hμ', heq.1.symm, heq.2.symm⟩

theorem sourceStageForecastDomain_bounds {X : Type*} {outer : Set X} {M U : ℕ} (hM : 0 < M)
    {A H : ℤ} {x : X} {h m : ℤ} (hp : sourceStageForecastDomain outer M U A H x h m) :
    -(U : ℤ) - 2 * M * H ≤ h ∧ h ≤ -1 ∧ 0 < m ∧ m ≤ 2 * M * A := by
  obtain ⟨_, L, u, μ, hL, hu, hu', hμ, hμ', rfl, rfl⟩ := hp
  have hμ0 : (0 : ℤ) < μ := by exact_mod_cast hM.trans_le hμ
  have hμcap : (μ : ℤ) ≤ 2 * M := by exact_mod_cast hμ'.le
  have hH : 0 ≤ H := by linarith [hL.2.1, hL.2.2]
  have hA : 0 ≤ A := hL.1.1.le.trans hL.1.2
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hμ0.le hL.2.2
  have h₂ := mul_le_mul_of_nonneg_left hL.2.1 hμ0.le
  have h₃ := mul_le_mul_of_nonneg_right hμcap hH
  have h₄ := mul_le_mul hL.1.2 hμcap hμ0.le hA
  simp only [SourceStageLongLabel.own, SourceStageLongLabel.scale]
  exact ⟨by linarith, by linarith, mul_pos hL.1.1 hμ0, by linarith⟩

theorem sourceStageForecastDomain_packet_prepend {X ι : Type*}
    {inner outer : Set X} (hsub : inner ⊆ outer) {M U : ℕ} {A H P E amp : ℤ}
    (slots : Finset ι) (clock : ι → ℤ) (ha : 0 < amp ∧ amp ≤ P)
    {E₀ : ℤ} (hE₀ : 0 ≤ E₀) (hcap : (slots.card : ℤ) * E₀ ≤ E)
    (hstep : ∀ i ∈ slots, -E₀ ≤ clock i ∧ clock i ≤ 0) :
    ∀ S ⊆ slots, ∀ x h m,
      sourceStageForecastDomain inner M U A H x h m →
      sourceStageForecastDomain outer M U (P * A) (H + A * E) x
        (h + m * sourceStageOffset clock S) (amp * m) := by
  intro S hS x h m hx
  apply sourceStageForecastDomain_prepend hsub ha _ x h m hx
  constructor
  · have hlow : (∑ _i ∈ S, -E₀) ≤ ∑ i ∈ S, clock i :=
      Finset.sum_le_sum (fun i hi => (hstep i (hS hi)).1)
    have hcount : (S.card : ℤ) ≤ slots.card := by exact_mod_cast Finset.card_le_card hS
    have := (mul_le_mul_of_nonneg_right hcount hE₀).trans hcap
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hlow
    simpa only [sourceStageOffset] using show -E ≤ ∑ i ∈ S, clock i by linarith
  · exact Finset.sum_nonpos (fun i hi => (hstep i (hS hi)).2)

end Erdos269Proof

end

/- Inlined local module QuotientGraph. -/
section




/-! Exact parameter graphs obtained from integer residuals. -/

namespace Erdos269Proof

theorem rational_cramer_graph {h₁ h₂ h m₁ m₂ m w₁ w₂ w : ℤ}
    (hdet : h₁ * m₂ - h₂ * m₁ ≠ 0)
    (hzero : w₁ * (h₂ * m - h * m₂) + w₂ * (h * m₁ - h₁ * m) +
      w * (h₁ * m₂ - h₂ * m₁) = 0) :
    (w : ℚ) =
      (((w₁ : ℚ) * m₂ - w₂ * m₁) / (h₁ * m₂ - h₂ * m₁)) * h +
      (((h₁ : ℚ) * w₂ - h₂ * w₁) / (h₁ * m₂ - h₂ * m₁)) * m := by
  have hdet' : (h₁ : ℚ) * m₂ - h₂ * m₁ ≠ 0 := by exact_mod_cast hdet
  have hzero' : (w₁ : ℚ) * (h₂ * m - h * m₂) + w₂ * (h * m₁ - h₁ * m) +
      w * (h₁ * m₂ - h₂ * m₁) = 0 := by exact_mod_cast hzero
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (eq_div_iff hdet').mpr
  linear_combination hzero'

theorem uniform_integer_parameter_graph {ι : Type*}
    (h m w : ι → ℤ) {E Bh Bm β C : ℝ}
    (hh : ∀ i, |(h i : ℝ)| ≤ Bh) (hm : ∀ i, |(m i : ℝ)| ≤ Bm)
    (hw : ∀ i, |(w i : ℝ) - β * h i - C * m i| ≤ E)
    (hsmall : 6 * E * Bh * Bm < 1) (i₁ i₂ : ι)
    (hdet : h i₁ * m i₂ - h i₂ * m i₁ ≠ 0) :
    ∃ σ θ : ℚ, ∀ i, (w i : ℚ) = σ * h i + θ * m i := by
  refine ⟨((w i₁ : ℚ) * m i₂ - w i₂ * m i₁) /
      (h i₁ * m i₂ - h i₂ * m i₁),
    ((h i₁ : ℚ) * w i₂ - h i₂ * w i₁) /
      (h i₁ * m i₂ - h i₂ * m i₁), ?_⟩
  intro i
  apply rational_cramer_graph hdet
  exact cramer_integer_zero (hh i₁) (hh i₂) (hh i)
    (hm i₁) (hm i₂) (hm i) (hw i₁) (hw i₂) (hw i) hsmall

theorem short_parameter_minor (A c u₁ u₂ μ₁ μ₂ : ℤ) :
    (u₁ + μ₁ * c) * (A * μ₂) - (u₂ + μ₂ * c) * (A * μ₁) =
      A * (μ₂ * u₁ - μ₁ * u₂) := by ring

theorem short_parameter_slope {σ θ : ℚ} {A c u₁ u₂ μ₁ μ₂ w₁ w₂ : ℤ}
    (h₁ : (w₁ : ℚ) = σ * (u₁ + μ₁ * c) + θ * (A * μ₁))
    (h₂ : (w₂ : ℚ) = σ * (u₂ + μ₂ * c) + θ * (A * μ₂)) :
    (μ₂ : ℚ) * w₁ - μ₁ * w₂ = σ * (μ₂ * u₁ - μ₁ * u₂) := by
  rw [h₁, h₂]
  ring

theorem short_parameter_slope_formula {σ θ : ℚ} {A c u₁ u₂ μ₁ μ₂ w₁ w₂ : ℤ}
    (h₁ : (w₁ : ℚ) = σ * (u₁ + μ₁ * c) + θ * (A * μ₁))
    (h₂ : (w₂ : ℚ) = σ * (u₂ + μ₂ * c) + θ * (A * μ₂))
    (hd : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    σ = ((μ₂ : ℚ) * w₁ - μ₁ * w₂) / (μ₂ * u₁ - μ₁ * u₂) := by
  have hd' : (μ₂ : ℚ) * u₁ - μ₁ * u₂ ≠ 0 := by exact_mod_cast hd
  exact (eq_div_iff hd').mpr (short_parameter_slope h₁ h₂).symm

theorem short_parameter_denominator {σ θ : ℚ} {A c u₁ u₂ μ₁ μ₂ w₁ w₂ : ℤ}
    (h₁ : (w₁ : ℚ) = σ * (u₁ + μ₁ * c) + θ * (A * μ₁))
    (h₂ : (w₂ : ℚ) = σ * (u₂ + μ₂ * c) + θ * (A * μ₂))
    (hd : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    (σ.den : ℤ) ∣ μ₂ * u₁ - μ₁ * u₂ := by
  rw [short_parameter_slope_formula h₁ h₂ hd]
  have hquot : ((μ₂ : ℚ) * w₁ - μ₁ * w₂) / (μ₂ * u₁ - μ₁ * u₂) =
      (Rat.divInt (μ₂ * w₁ - μ₁ * w₂) (μ₂ * u₁ - μ₁ * u₂)) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  rw [hquot]
  exact Rat.den_dvd _ _

end Erdos269Proof

end

/- Inlined local module TerminalSource. -/
section




/-! Exact evaluation of a terminal source fiber narrower than half an integer step. -/

namespace Erdos269Proof

open scoped Classical

theorem integer_eq_round_of_abs_lt_half {x : ℝ} {z : ℤ}
    (h : |(z : ℝ) - x| < 1 / 2) : z = round x := by
  symm
  apply round_eq_iff.mpr
  have hbounds := abs_lt.mp h
  constructor <;> linarith

noncomputable def roundedSource {κ : Type*} (center : κ → ℝ) : κ → ℤ :=
  fun i => round (center i)

theorem narrow_source_point_unique {κ : Type*} (center : κ → ℝ)
    {δ : ℝ} (hδ : δ < 1 / 2) (z : κ → ℤ)
    (hz : ∀ i, |(z i : ℝ) - center i| ≤ δ) : z = roundedSource center := by
  funext i
  exact integer_eq_round_of_abs_lt_half ((hz i).trans_lt hδ)

theorem narrow_integer_source_sum {κ : Type*} (points : Finset (κ → ℤ))
    (center : κ → ℝ) (value : (κ → ℤ) → ℤ)
    {δ : ℝ} (hδ : δ < 1 / 2) :
    (∑ z ∈ points with ∀ i, |(z i : ℝ) - center i| ≤ δ, value z) =
      predicateBit (roundedSource center ∈ points ∧
        ∀ i, |(roundedSource center i : ℝ) - center i| ≤ δ) * value (roundedSource center) := by
  classical
  let selected := points.filter (fun z => ∀ i, |(z i : ℝ) - center i| ≤ δ)
  have hunique : ∀ z ∈ selected, z = roundedSource center := by
    intro z hz
    exact narrow_source_point_unique center hδ z (Finset.mem_filter.mp hz).2
  have hmembership : roundedSource center ∈ selected ↔
      roundedSource center ∈ points ∧ ∀ i, |(roundedSource center i : ℝ) - center i| ≤ δ := by
    exact Finset.mem_filter
  change (∑ z ∈ selected, value z) = _
  by_cases hmem : roundedSource center ∈ selected
  · have hsingleton : selected = {roundedSource center} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · exact hunique z
      · rintro rfl
        exact hmem
    have htest := hmembership.mp hmem
    simp only [hsingleton, Finset.sum_singleton, predicateBit, ite_eq_left htest, one_mul]
  · have hempty : selected = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hmem ((hunique z hz) ▸ hz)
    have htest : ¬ (roundedSource center ∈ points ∧
        ∀ i, |(roundedSource center i : ℝ) - center i| ≤ δ) :=
      fun h => hmem (hmembership.mpr h)
    simp only [hempty, Finset.sum_empty, predicateBit, ite_eq_right htest, zero_mul]

theorem terminal_source_gate_count {k ρ X : Type*}
    (points : Finset (k → ℤ)) (center : k → ℝ) {δ : ℝ} (hδ : δ < 1 / 2)
    (labels : List ρ) (boundary : ρ → GateBoundary)
    (rows : ρ → (k → ℝ) →ₗ[ℝ] ℝ) (base : ρ → X → ℝ) (own scale : ρ → ℝ)
    (x : X) (h m : ℤ) :
    (∑ z ∈ points with ∀ i, |(z i : ℝ) - center i| ≤ δ,
      (labels.map (fun a => upperGate (boundary a) 0
        (sourceRowValue (rows a) (base a) (own a) (scale a) x z h m))).prod) =
      predicateBit ((fun i => round (center i)) ∈ points ∧
        ∀ i, |(round (center i) : ℝ) - center i| ≤ δ) *
      (labels.map (fun a => upperGate (boundary a) 0
        (sourceRowValue (rows a) (base a) (own a) (scale a) x
          (fun i => round (center i)) h m))).prod := by
  exact narrow_integer_source_sum points center
    (fun z => (labels.map (fun a => upperGate (boundary a) 0
      (sourceRowValue (rows a) (base a) (own a) (scale a) x z h m))).prod) hδ

end Erdos269Proof

end

/- Inlined local module SourceStageGraphFit. -/
section




/-! The exact affine and fixed-label intercepts from a scaled horizontal graph residual. -/

namespace Erdos269Proof

private theorem sourceStage_graph_scaled_integer {I q : Type*} (D : ℤ)
    (P : I → q → ℚ) (v : I → q → ℤ)
    (hden : ∀ i j, ((P i j).den : ℤ) ∣ D) :
    ∃ w : I → q → ℤ, ∀ i j, (w i j : ℚ) = (D : ℚ) * ((v i j : ℚ) - P i j) := by
  classical
  choose c hc using (fun i j => rational_denominator_clears (hden i j))
  refine ⟨fun i j => D * v i j - c i j, fun i j => ?_⟩
  push_cast
  rw [← hc i j]
  ring

theorem sourceStage_fitted_graph {I q : Type*} (D : ℤ) (hD : 0 < D)
    (P : I → q → ℚ) (v : I → q → ℤ) (h m : I → ℤ)
    (hden : ∀ i j, ((P i j).den : ℤ) ∣ D)
    (β C : q → ℝ) {E Bh Bm : ℝ}
    (hh : ∀ i, |(h i : ℝ)| ≤ Bh) (hm : ∀ i, |(m i : ℝ)| ≤ Bm)
    (hclose : ∀ i j,
      |(D : ℝ) * ((v i j : ℝ) - (P i j : ℝ)) - β j * (h i : ℝ) - C j * (m i : ℝ)| ≤ E)
    (hsmall : 6 * E * Bh * Bm < 1)
    (i₁ i₂ : I) (A c u₁ u₂ μ₁ μ₂ : ℤ)
    (h₁ : h i₁ = u₁ + μ₁ * c) (h₂ : h i₂ = u₂ + μ₂ * c)
    (m₁ : m i₁ = A * μ₁) (m₂ : m i₂ = A * μ₂) (hA : A ≠ 0)
    (hminor : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    ∃ own scale : q → ℚ,
      (∀ i, integerVectorRatCast q (v i) = P i + h i • own + m i • scale) ∧
      ∀ j, ((own j).den : ℤ) ∣ D * (μ₂ * u₁ - μ₁ * u₂) := by
  classical
  obtain ⟨w, hw⟩ := sourceStage_graph_scaled_integer D P v hden
  have hdet : h i₁ * m i₂ - h i₂ * m i₁ ≠ 0 := by
    rw [h₁, h₂, m₁, m₂, short_parameter_minor]
    exact mul_ne_zero hA hminor
  have herror (j : q) (i : I) : |(w i j : ℝ) - β j * (h i : ℝ) - C j * (m i : ℝ)| ≤ E := by
    have h := congrArg (fun v : ℚ => (v : ℝ)) (hw i j)
    push_cast at h
    rw [h]
    exact hclose i j
  have hexists := fun j => uniform_integer_parameter_graph h m (fun i => w i j) hh hm
    (herror j) hsmall i₁ i₂ hdet
  choose own scale hfit using hexists
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  refine ⟨fun j => own j / D, fun j => scale j / D, ?_, ?_⟩
  · intro i
    funext j
    change (v i j : ℚ) = P i j + (h i : ℚ) * (own j / D) + (m i : ℚ) * (scale j / D)
    have heq := (hw i j).symm.trans (hfit j i)
    field_simp [hDq]
    linear_combination heq
  · intro j
    have ha := hfit j i₁
    have hb := hfit j i₂
    rw [h₁, m₁] at ha
    rw [h₂, m₂] at hb
    push_cast at ha hb
    change ↑((own j / (D : ℚ)).den) ∣ D * (μ₂ * u₁ - μ₁ * u₂)
    rw [short_parameter_slope_formula ha hb hminor]
    have heq : ((μ₂ : ℚ) * w i₁ j - μ₁ * w i₂ j) / (μ₂ * u₁ - μ₁ * u₂) / D =
        Rat.divInt (μ₂ * w i₁ j - μ₁ * w i₂ j) (D * (μ₂ * u₁ - μ₁ * u₂)) := by
      rw [Rat.divInt_eq_div]
      push_cast
      rw [div_div, mul_comm (D : ℚ)]
    rw [heq]
    exact Rat.den_dvd _ _

theorem sourceStage_terminal_intercept {I q : Type*} (D : ℤ) (hD : 0 < D)
    (P : I → q → ℚ) (v : I → q → ℤ) (h m : I → ℤ)
    (hden : ∀ i j, ((P i j).den : ℤ) ∣ D)
    (β C : q → ℝ) {E : ℝ} (hE : E < 1 / 2)
    (hclose : ∀ i j,
      |(D : ℝ) * ((v i j : ℝ) - (P i j : ℝ)) - (β j * (h i : ℝ) + C j * (m i : ℝ))| ≤ E) :
    ∃ intercept : ℤ → ℤ → q → ℚ,
      ∀ i, integerVectorRatCast q (v i) = P i + intercept (h i) (m i) := by
  obtain ⟨w, hw⟩ := sourceStage_graph_scaled_integer D P v hden
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  refine ⟨fun h m j => (round (β j * (h : ℝ) + C j * (m : ℝ)) : ℚ) / D, fun i => ?_⟩
  funext j
  have hcast := congrArg (fun v : ℚ => (v : ℝ)) (hw i j)
  push_cast at hcast
  have hround : w i j = round (β j * (h i : ℝ) + C j * (m i : ℝ)) :=
    integer_eq_round_of_abs_lt_half (by rw [hcast]; exact (hclose i j).trans_lt hE)
  change (v i j : ℚ) = P i j + (round (β j * (h i : ℝ) + C j * (m i : ℝ)) : ℚ) / D
  rw [← hround, hw i j, mul_div_cancel_left₀ _ hDq]
  ring

theorem sourceStage_fixed_short_ratio {I : Type*}
    (u μ : I → ℤ) (hμ : ∀ i, μ i ≠ 0)
    (hminor : ∀ i j, μ j * u i - μ i * u j = 0) :
    ∃ ratio : ℚ, ∀ i, (u i : ℚ) / μ i = ratio := by
  by_cases hI : Nonempty I
  · obtain ⟨ref⟩ := hI
    refine ⟨(u ref : ℚ) / μ ref, fun i => ?_⟩
    apply (div_eq_div_iff (by exact_mod_cast hμ i) (by exact_mod_cast hμ ref)).mpr
    have h : (μ ref : ℚ) * u i - μ i * u ref = 0 := by exact_mod_cast hminor i ref
    linarith
  · exact ⟨0, fun i => (hI ⟨i⟩).elim⟩

end Erdos269Proof

end

/- Inlined local module GraphPacking. -/
section


/-! Counting inside an exact graph with the projected lattice covolume. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem injective_projection_count {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (f : E →ₗ[ℝ] F) (hinj : Function.Injective f)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T / ZLattice.covolume M) := by
  have hker : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hyzero (y : f.ker) : y = 0 := by
    apply Subtype.ext
    apply hinj
    exact y.property.trans (map_zero f).symm
  let vertical : f.ker →ₗᵢ[ℝ] ℝ :=
    { toLinearMap := 0
      norm_map' := fun y => by rw [hyzero y]; simp }
  have h := thin_projection_count L M embedding hinteger f hmap hsurj
    (0 : E →ₗ[ℝ] ℝ) (0 : F →ₗ[ℝ] ℝ) vertical (fun _ => rfl)
    hconvex hzero hsymmetric hbounded hB hspan points hpoints
    hT hTfinite hsupport (δ := 0) (by rfl) (intercept := 0) (by simp)
  have hdim : Module.finrank ℝ f.ker = 0 := by rw [hker]; simp
  simpa only [hdim, pow_zero, mul_one] using h

end Erdos269Proof

end

/- Inlined local module GraphSlab. -/
section




/-! Graph-lattice counts in affine slabs, with density-to-slope inequalities. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem graph_slab_count {E F ι : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (f : E →ₗ[ℝ] F) (hinj : Function.Injective f)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    (coordinates : (Fin (n + 1) → ℝ) ≃L[ℝ] F)
    (coefficients : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : coefficients j ≠ 0)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (intercept : ℝ)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    (hsupport : ∀ x ∈ B,
      (∀ i, |coordinates.symm (f x) i| ≤ R) ∧
      |(∑ i, coefficients i * coordinates.symm (f x) i) - intercept| ≤ δ) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      ((2 * R) ^ n * (2 * δ / |coefficients j|) /
        ZLattice.covolume (ZLattice.comap ℝ M coordinates.toLinearMap)) := by
  let S : Set (Fin (n + 1) → ℝ) := {x |
    (∀ i, |x i| ≤ R) ∧ |(∑ i, coefficients i * x i) - intercept| ≤ δ}
  have hS : MeasurableSet S := by
    change MeasurableSet ({x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ R} ∩
      {x : Fin (n + 1) → ℝ | |(∑ i, coefficients i * x i) - intercept| ≤ δ})
    apply MeasurableSet.inter
    · have heq : {x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ R} =
          ⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | |x i| ≤ R} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [heq]
      exact MeasurableSet.iInter (fun i =>
        measurableSet_le (show Measurable (fun x : Fin (n + 1) → ℝ => |x i|) by fun_prop)
          measurable_const)
    · exact measurableSet_le
        (show Measurable (fun x : Fin (n + 1) → ℝ =>
          |(∑ i, coefficients i * x i) - intercept|) by fun_prop) measurable_const
  have hSbounded : Bornology.IsBounded S := by
    apply (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := R)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa only [Real.norm_eq_abs] using hx.1 i
  have hT : MeasurableSet (coordinates '' S) :=
    coordinates.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hTbounded : Bornology.IsBounded (coordinates '' S) :=
    coordinates.toContinuousLinearMap.lipschitzWith.isBounded_image hSbounded
  have hcount := injective_projection_count L M embedding hinteger f hinj hmap hsurj
    hconvex hzero hsymmetric hbounded hB hspan points hpoints hT
    hTbounded.measure_lt_top.ne
    (fun x hx => ⟨coordinates.symm (f x), hsupport x hx, coordinates.apply_symm_apply _⟩)
  let initial := Module.Free.chooseBasis ℤ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) =
      Fintype.card (Fin (n + 1)) := by
    rw [← Module.finrank_eq_card_basis (initial.ofZLatticeBasis ℝ M),
      ← coordinates.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  let b := initial.reindex (Fintype.equivOfCardEq hcard)
  let bF := b.ofZLatticeComap ℝ M coordinates.toLinearEquiv
  have hE := ZLattice.volume_image_eq_volume_div_covolume' M b hT.nullMeasurableSet
  have hF := ZLattice.volume_image_eq_volume_div_covolume
    (ZLattice.comap ℝ M coordinates.toLinearMap) bF (s := S)
  have hcoordinates : (b.ofZLatticeBasis ℝ M).equivFun '' (coordinates '' S) =
      (bF.ofZLatticeBasis ℝ (ZLattice.comap ℝ M coordinates.toLinearMap)).equivFun '' S := by
    have hbF : bF.ofZLatticeBasis ℝ (ZLattice.comap ℝ M coordinates.toLinearMap) =
        (b.ofZLatticeBasis ℝ M).map coordinates.symm.toLinearEquiv :=
      Module.Basis.ofZLatticeBasis_comap ℝ M coordinates b
    rw [hbF, Module.Basis.map_equivFun, ← Set.image_comp]
    rfl
  have hvolume : volume.real (coordinates '' S) / ZLattice.covolume M =
      volume.real S / ZLattice.covolume (ZLattice.comap ℝ M coordinates.toLinearMap) := by
    have heq : volume (coordinates '' S) / ENNReal.ofReal (ZLattice.covolume M) =
        volume S / ENNReal.ofReal
          (ZLattice.covolume (ZLattice.comap ℝ M coordinates.toLinearMap)) := by
      rw [← hE, ← hF, hcoordinates]
    have hr := congrArg ENNReal.toReal heq
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofReal (ZLattice.covolume_pos M).le,
      ENNReal.toReal_ofReal (ZLattice.covolume_pos
        (ZLattice.comap ℝ M coordinates.toLinearMap)).le, measureReal_def] using hr
  rw [hvolume] at hcount
  have hslab := cube_affine_slab_volume coefficients j hj hR hδ intercept
  exact hcount.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hslab
      (ZLattice.covolume_pos (ZLattice.comap ℝ M coordinates.toLinearMap)).le) (by positivity))

theorem dense_slab_coefficient_bound {n : ℕ} {R δ A C D N a count : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hD : 0 < D) (hN : 0 < N) (ha : a ≠ 0)
    (hlower : (2 * R) ^ (n + 1) / (A * N) ≤ count)
    (hupper : count ≤ C * ((2 * R) ^ n * (2 * δ / |a|)) / (D * N)) :
    |a| * R ≤ C * A * δ / D := by
  have hpow : 0 < (2 * R) ^ n := pow_pos (by positivity) _
  have habs : 0 < |a| := abs_pos.mpr ha
  have h := hlower.trans hupper
  have hcross := (div_le_div_iff₀ (mul_pos hA hN) (mul_pos hD hN)).mp h
  rw [pow_succ] at hcross
  have hmul := mul_le_mul_of_nonneg_right hcross habs.le
  have hcancel : C * ((2 * R) ^ n * (2 * δ / |a|)) * (A * N) * |a| =
      (2 * R) ^ n * N * 2 * (C * A * δ) := by field_simp
  rw [hcancel] at hmul
  have hleft : (2 * R) ^ n * (2 * R) * (D * N) * |a| =
      (2 * R) ^ n * N * 2 * (|a| * R * D) := by ring
  rw [hleft] at hmul
  exact (le_div_iff₀ hD).mpr
    ((mul_le_mul_iff_right₀ (mul_pos (mul_pos hpow hN) (by norm_num))).mp hmul)

theorem cube_linear_form_bound {n : ℕ} (coefficients : Fin n → ℝ) {R B : ℝ}
    (hB : 0 ≤ B) (hcoefficients : ∀ i, |coefficients i| * R ≤ B)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ R) :
    |∑ i, coefficients i * x i| ≤ (n : ℝ) * B := by
  calc
    |∑ i, coefficients i * x i| ≤ ∑ i, |coefficients i * x i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)).trans (hcoefficients i)
    _ = (n : ℝ) * B := by simp

theorem centered_linear_form_transfer {E : Type*} [AddCommGroup E] [Module ℝ E]
    (linear : E →ₗ[ℝ] ℝ) {T U : Set E} {K B : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ x ∈ T, |linear x| ≤ B)
    (hcover : ∀ x ∈ U, ∃ y ∈ T, x = K • y) :
    ∀ x ∈ U, |linear x| ≤ K * B := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hcover x hx
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (hbound y hy) hK

set_option maxHeartbeats 2000000 in
theorem dense_slab_bound_at_index {n : ℕ}
    (M Γ : Submodule ℤ (Fin (n + 1) → ℝ))
    [DiscreteTopology M] [IsZLattice ℝ M] [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hsub : M ≤ Γ) {R δ A C a count : ℝ}
    (hR : 0 < R) (hA : 0 < A) (ha : a ≠ 0)
    (hlower : (2 * R) ^ (n + 1) / (A * ZLattice.covolume Γ) ≤ count)
    (hupper : count ≤ C * ((2 * R) ^ n * (2 * δ / |a|)) / ZLattice.covolume M) :
    |a| * R ≤ C * A * δ / (M.toAddSubgroup.relIndex Γ.toAddSubgroup : ℝ) := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex M Γ hsub
  have hD : (0 : ℝ) < M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
    rw [← hratio]
    exact div_pos (ZLattice.covolume_pos M) (ZLattice.covolume_pos Γ)
  have hM : ZLattice.covolume M =
      (M.toAddSubgroup.relIndex Γ.toAddSubgroup : ℝ) * ZLattice.covolume Γ := by
    exact (div_eq_iff (ne_of_gt (ZLattice.covolume_pos Γ))).mp hratio
  rw [hM] at hupper
  exact dense_slab_coefficient_bound hR hA hD (ZLattice.covolume_pos Γ) ha hlower hupper

end Erdos269Proof

end

/- Inlined local module SourceStageGraphTransfer. -/
section



/-! Anchored quotient slices and the transfer of their slope estimate to a whole stage tube. -/

namespace Erdos269Proof

theorem sourceStage_anchored_thin_coordinates {X : Type*} [AddCommGroup X] [Module ℝ X]
    {q : ℕ} (L : X →ₗ[ℝ] (Fin q → ℝ)) (x x₀ : X) (v v₀ : Fin q → ℤ)
    (center : Fin q → ℝ) {δ : ℝ}
    (hthin : ∀ i, |(v i : ℝ) - (L x i + center i)| ≤ δ)
    (hanchor : ∀ i, |(v₀ i : ℝ) - (L x₀ i + center i)| ≤ δ) :
    ∀ i, |((v - v₀) i : ℝ) - L (x - x₀) i| ≤ 2 * δ := by
  intro i
  simp only [Pi.sub_apply, Int.cast_sub, map_sub]
  have heq : (v i : ℝ) - (v₀ i : ℝ) - (L x i - L x₀ i) =
      ((v i : ℝ) - (L x i + center i)) - ((v₀ i : ℝ) - (L x₀ i + center i)) := by ring
  rw [heq]
  calc
    _ ≤ |(v i : ℝ) - (L x i + center i)| + |(v₀ i : ℝ) - (L x₀ i + center i)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((v i : ℝ) - (L x i + center i)) (-((v₀ i : ℝ) - (L x₀ i + center i)))
    _ ≤ _ := by linarith [hthin i, hanchor i]

theorem sourceStage_transferred_graph_residual {X : Type*} [AddCommGroup X] [Module ℝ X]
    {q : ℕ} (L P : X →ₗ[ℝ] (Fin q → ℝ)) {training stage : Set X}
    {K D B δ : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hslope : ∀ x ∈ training, ∀ j, |L x j - P x j| ≤ B)
    (hcover : ∀ x ∈ stage, ∃ y ∈ training, x = K • y)
    (x : X) (hx : x ∈ stage) (v : Fin q → ℤ) (β C : Fin q → ℝ) (h m : ℤ)
    (hthin : ∀ j, |(v j : ℝ) - (L x j + β j * (h : ℝ) + C j * (m : ℝ))| ≤ δ) :
    ∀ j, |D * ((v j : ℝ) - P x j) - (D * β j) * (h : ℝ) - (D * C j) * (m : ℝ)| ≤
      D * (δ + K * B) := by
  intro j
  let f : X →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (L - P)
  have hB : ∀ y ∈ training, |f y| ≤ B := fun y hy => hslope y hy j
  have htransfer : |L x j - P x j| ≤ K * B :=
    centered_linear_form_transfer f hK hB hcover x hx
  have heq : D * ((v j : ℝ) - P x j) - (D * β j) * (h : ℝ) - (D * C j) * (m : ℝ) =
      D * (((v j : ℝ) - (L x j + β j * (h : ℝ) + C j * (m : ℝ))) + (L x j - P x j)) := by ring
  rw [heq, abs_mul, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hthin j) htransfer)) hD

end Erdos269Proof

end

/- Inlined local module SourceStageTrainedFit. -/
section


/-! Transfer a trained real and rational slope into the exact Cramer or terminal fit. -/

namespace Erdos269Proof

theorem sourceStage_trained_residual {X I q : Type*}
    [AddCommGroup X] [Module ℝ X] [Finite q]
    (D : ℕ) (hD : 0 < D) (L P : X →ₗ[ℝ] (q → ℝ)) (x : I → X)
    (Pq : I → q → ℚ) (hPq : ∀ i j, (Pq i j : ℝ) = P (x i) j)
    (v : I → q → ℤ) (h m : I → ℤ) (β C : q → ℝ)
    {T : Set X} {K δ B : ℝ} (hK : 0 ≤ K)
    (hslope : ∀ y ∈ T, ∀ j, (D : ℝ) * |P y j - L y j| ≤ B)
    (hcover : ∀ i, ∃ y ∈ T, x i = K • y)
    (hthin : ∀ i j, |(v i j : ℝ) - (L (x i) j + β j * (h i : ℝ) + C j * (m i : ℝ))| ≤ δ) :
    ∀ i j, |(D : ℝ) * ((v i j : ℝ) - (Pq i j : ℝ)) -
      ((D : ℝ) * β j) * (h i : ℝ) - ((D : ℝ) * C j) * (m i : ℝ)| ≤ (D : ℝ) * δ + K * B := by
  intro i j
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨y, hy, hxy⟩ := hcover i
  have hdiff : (D : ℝ) * |L (x i) j - P (x i) j| ≤ K * B := by
    rw [hxy, map_smul, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hK]
    rw [mul_left_comm (D : ℝ), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hslope y hy j) hK
  rw [hPq]
  have heq : (D : ℝ) * ((v i j : ℝ) - P (x i) j) -
      ((D : ℝ) * β j) * (h i : ℝ) - ((D : ℝ) * C j) * (m i : ℝ) =
      (D : ℝ) * ((v i j : ℝ) - (L (x i) j + β j * (h i : ℝ) + C j * (m i : ℝ))) +
        (D : ℝ) * (L (x i) j - P (x i) j) := by ring
  rw [heq]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_of_nonneg hDR.le]
  exact add_le_add (mul_le_mul_of_nonneg_left (hthin i j) hDR.le) hdiff

theorem sourceStage_trained_affine_fit {I q : Type*}
    (D : ℕ) (hD : 0 < D) (Pq : I → q → ℚ) (hden : ∀ i j, (Pq i j).den ∣ D)
    (v : I → q → ℤ) (h m : I → ℤ) (β C : q → ℝ)
    {E Bh Bm : ℝ} (hh : ∀ i, |(h i : ℝ)| ≤ Bh) (hm : ∀ i, |(m i : ℝ)| ≤ Bm)
    (hresidual : ∀ i j, |(D : ℝ) * ((v i j : ℝ) - (Pq i j : ℝ)) -
      ((D : ℝ) * β j) * (h i : ℝ) - ((D : ℝ) * C j) * (m i : ℝ)| ≤ E)
    (hsmall : 6 * E * Bh * Bm < 1)
    (i₁ i₂ : I) (A c u₁ u₂ μ₁ μ₂ : ℤ)
    (h₁ : h i₁ = u₁ + μ₁ * c) (h₂ : h i₂ = u₂ + μ₂ * c)
    (m₁ : m i₁ = A * μ₁) (m₂ : m i₂ = A * μ₂) (hA : A ≠ 0)
    (hminor : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    ∃ own scale : q → ℚ,
      (∀ i, integerVectorRatCast q (v i) = Pq i + h i • own + m i • scale) ∧
      ∀ j, ((own j).den : ℤ) ∣ (D : ℤ) * (μ₂ * u₁ - μ₁ * u₂) := by
  apply sourceStage_fitted_graph (D : ℤ) (by exact_mod_cast hD) Pq v h m
    (fun i j => by exact_mod_cast hden i j)
    (fun j => (D : ℝ) * β j) (fun j => (D : ℝ) * C j) hh hm _ hsmall i₁ i₂
    A c u₁ u₂ μ₁ μ₂ h₁ h₂ m₁ m₂ hA hminor
  simpa only [Int.cast_natCast] using hresidual

theorem sourceStage_trained_terminal_fit {I q : Type*}
    (D : ℕ) (hD : 0 < D) (Pq : I → q → ℚ) (hden : ∀ i j, (Pq i j).den ∣ D)
    (v : I → q → ℤ) (h m : I → ℤ) (β C : q → ℝ)
    {E : ℝ} (hsmall : E < 1 / 2)
    (hresidual : ∀ i j, |(D : ℝ) * ((v i j : ℝ) - (Pq i j : ℝ)) -
      ((D : ℝ) * β j) * (h i : ℝ) - ((D : ℝ) * C j) * (m i : ℝ)| ≤ E) :
    ∃ intercept : ℤ → ℤ → q → ℚ,
      ∀ i, integerVectorRatCast q (v i) = Pq i + intercept (h i) (m i) := by
  apply sourceStage_terminal_intercept (D : ℤ) (by exact_mod_cast hD) Pq v h m
    (fun i j => by exact_mod_cast hden i j)
    (fun j => (D : ℝ) * β j) (fun j => (D : ℝ) * C j) hsmall
  intro i j
  simpa only [Int.cast_natCast, ← sub_sub] using hresidual i j

end Erdos269Proof

end

/- Inlined local module SourceStageTrainResolution. -/
section


/-! Supply the exact graph certificate used by a source-stage leaf. -/

namespace Erdos269Proof

structure SourceStageFitWitness {X : Type*} {k : ℕ} (chart : SourceStageRawChart X k)
    (domain : SourceStageDomain X) where
  x : X
  h : ℤ
  m : ℤ
  z : Fin k → ℤ
  inDomain : domain x h m
  inPoints : z ∈ chart.points x h m
  gatesHold : ∀ g ∈ chart.gates, g.holds x z h m

theorem sourceStage_resolve_trained_affine {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (domain : SourceStageDomain X)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (kernelBasis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (L P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {T : Set F} {K δ B Bh Bm : ℝ} (hK : 0 ≤ K)
    (hslope : ∀ y ∈ T, ∀ j, (D : ℝ) * |P y j - L y j| ≤ B)
    (hcover : ∀ a : SourceStageFitWitness chart domain, ∃ y ∈ T, embed a.x = K • y)
    (hthin : ∀ (a : SourceStageFitWitness chart domain) (j : Fin q),
      |(Q a.z j : ℝ) - (L (embed a.x) j + β j * (a.h : ℝ) + C j * (a.m : ℝ))| ≤ δ)
    (hh : ∀ a : SourceStageFitWitness chart domain, |(a.h : ℝ)| ≤ Bh)
    (hm : ∀ a : SourceStageFitWitness chart domain, |(a.m : ℝ)| ≤ Bm)
    (hsmall : 6 * ((D : ℝ) * δ + K * B) * Bh * Bm < 1)
    (a₁ a₂ : SourceStageFitWitness chart domain) (A c u₁ u₂ μ₁ μ₂ : ℤ)
    (h₁ : a₁.h = u₁ + μ₁ * c) (h₂ : a₂.h = u₂ + μ₂ * c)
    (m₁ : a₁.m = A * μ₁) (m₂ : a₂.m = A * μ₂) (hA : A ≠ 0)
    (hminor : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    ∃ fit : SourceStageAffineFit chart domain, fit.rank = l ∧ fit.q = q ∧
      ∀ j, ((fit.own j).den : ℤ) ∣ (D : ℤ) * (μ₂ * u₁ - μ₁ * u₂) := by
  let I := SourceStageFitWitness chart domain
  let rat : I → Fin q → ℚ := fun a => Pq a.x
  let v : I → Fin q → ℤ := fun a => Q a.z
  have hr := sourceStage_trained_residual D hD L P (fun a : I => embed a.x) rat
    (fun a => hPq a.x) v SourceStageFitWitness.h SourceStageFitWitness.m β C hK hslope hcover hthin
  obtain ⟨own, scale, hfit, hperiod⟩ := sourceStage_trained_affine_fit D hD rat
    (fun a => hden a.x) v SourceStageFitWitness.h SourceStageFitWitness.m β C hh hm hr hsmall
    a₁ a₂ A c u₁ u₂ μ₁ μ₂ h₁ h₂ m₁ m₂ hA hminor
  exact ⟨⟨l, hl, q, Q, sectionMap, hsec, kernelBasis, Pq, own, scale,
    fun x h m hd z hz hg => hfit ⟨x, h, m, z, hd, hz, hg⟩⟩, rfl, rfl, hperiod⟩

theorem sourceStage_resolve_trained_terminal {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (domain : SourceStageDomain X)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (kernelBasis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l ≤ 1) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (L P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {T : Set F} {K δ B : ℝ} (hK : 0 ≤ K)
    (hslope : ∀ y ∈ T, ∀ j, (D : ℝ) * |P y j - L y j| ≤ B)
    (hcover : ∀ a : SourceStageFitWitness chart domain, ∃ y ∈ T, embed a.x = K • y)
    (hthin : ∀ (a : SourceStageFitWitness chart domain) (j : Fin q),
      |(Q a.z j : ℝ) - (L (embed a.x) j + β j * (a.h : ℝ) + C j * (a.m : ℝ))| ≤ δ)
    (hsmall : (D : ℝ) * δ + K * B < 1 / 2) :
    Nonempty (SourceStageTerminalFit chart domain) := by
  let I := SourceStageFitWitness chart domain
  let rat : I → Fin q → ℚ := fun a => Pq a.x
  let v : I → Fin q → ℤ := fun a => Q a.z
  have hr := sourceStage_trained_residual D hD L P (fun a : I => embed a.x) rat
    (fun a => hPq a.x) v SourceStageFitWitness.h SourceStageFitWitness.m β C hK hslope hcover hthin
  obtain ⟨intercept, hfit⟩ := sourceStage_trained_terminal_fit D hD rat
    (fun a => hden a.x) v SourceStageFitWitness.h SourceStageFitWitness.m β C hsmall hr
  exact ⟨⟨l, hl, q, Q, sectionMap, hsec, kernelBasis, Pq, intercept,
    fun x h m hd z hz hg => hfit ⟨x, h, m, z, hd, hz, hg⟩⟩⟩

end Erdos269Proof

end

/- Inlined local module RatioSieve. -/
section


/-! The common multiplier sieve for a finite list of fixed short ratios. -/

namespace Erdos269Proof

theorem at_most_short_offsets_for_nonzero_ratio {M U : ℕ} {a : ℚ}
    [DecidablePred (fun μ : ℕ => ∃ u : ℤ, |u| ≤ U ∧ (u : ℚ) = a * (μ : ℚ))]
    (ha : a ≠ 0) :
    ((Finset.Ico M (2 * M)).filter (fun μ : ℕ =>
      ∃ u : ℤ, |u| ≤ U ∧ (u : ℚ) = a * (μ : ℚ))).card ≤ U + 1 := by
  classical
  let S := (Finset.Ico M (2 * M)).filter (fun μ : ℕ =>
    ∃ u : ℤ, |u| ≤ U ∧ (u : ℚ) = a * (μ : ℚ))
  let offset : S → ℤ := fun μ => Classical.choose (Finset.mem_filter.mp μ.property).2
  have hoffset (μ : S) : |offset μ| ≤ U ∧ (offset μ : ℚ) = a * μ.val :=
    Classical.choose_spec (Finset.mem_filter.mp μ.property).2
  have habs (μ : S) : ((offset μ).natAbs : ℚ) = |a| * (μ.val : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, (hoffset μ).2, abs_mul,
      abs_of_nonneg (show (0 : ℚ) ≤ (μ.val : ℚ) from Nat.cast_nonneg _)]
  have hinj : Function.Injective (fun μ : S => (offset μ).natAbs) := by
    intro μ ν heq
    change (offset μ).natAbs = (offset ν).natAbs at heq
    have hq : (μ.val : ℚ) = ν.val := by
      apply mul_left_cancel₀ (abs_ne_zero.mpr ha)
      rw [← habs μ, ← habs ν, heq]
    apply Subtype.ext
    exact_mod_cast hq
  have hbound : ∀ μ : S, (offset μ).natAbs < U + 1 := by
    intro μ
    have h := (hoffset μ).1
    rw [← Int.natCast_natAbs] at h
    have hn : (offset μ).natAbs ≤ U := by exact_mod_cast h
    omega
  have hcard := Fintype.card_le_of_injective
    (fun μ : S => (⟨(offset μ).natAbs, hbound μ⟩ : Fin (U + 1)))
    (fun μ ν heq => hinj (congrArg Fin.val heq))
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcard

theorem exists_common_multiplier {ι : Type*} (families : Finset ι) (ratio : ι → ℚ)
    (M U : ℕ) (hsize : families.card * (U + 1) < M) :
    ∃ μ ∈ Finset.Ico M (2 * M), ∀ i ∈ families, ratio i ≠ 0 →
      ∀ u : ℤ, |u| ≤ U → (u : ℚ) ≠ ratio i * μ := by
  classical
  let band := Finset.Ico M (2 * M)
  let excluded := families.biUnion (fun i =>
    band.filter (fun μ : ℕ => ratio i ≠ 0 ∧ ∃ u : ℤ, |u| ≤ U ∧ (u : ℚ) = ratio i * (μ : ℚ)))
  have hfiber (i : ι) :
      (band.filter (fun μ : ℕ => ratio i ≠ 0 ∧ ∃ u : ℤ,
        |u| ≤ U ∧ (u : ℚ) = ratio i * (μ : ℚ))).card ≤ U + 1 := by
    by_cases hr : ratio i = 0
    · simp [hr]
    · have heq : band.filter (fun μ : ℕ => ratio i ≠ 0 ∧ ∃ u : ℤ,
          |u| ≤ U ∧ (u : ℚ) = ratio i * (μ : ℚ)) =
          band.filter (fun μ : ℕ => ∃ u : ℤ, |u| ≤ U ∧ (u : ℚ) = ratio i * (μ : ℚ)) := by
        ext μ
        simp [hr]
      rw [heq]
      exact at_most_short_offsets_for_nonzero_ratio hr
  have he : excluded.card ≤ families.card * (U + 1) :=
    Finset.card_biUnion_le_card_mul families _ _ (fun i _ => hfiber i)
  have hb : band.card = M := by simp [band]; omega
  have hnot : ¬ band ⊆ excluded := by
    intro hsub
    have h := (Finset.card_le_card hsub).trans he
    rw [hb] at h
    omega
  obtain ⟨μ, hμ, hgood⟩ := Finset.not_subset.mp hnot
  refine ⟨μ, hμ, ?_⟩
  intro i hi hr u hu heq
  apply hgood
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hμ, hr, u, hu, heq⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageForecastBranches. -/
section




/-! Raw forecast witnesses and the exact choiceCase used by the later multiplier sieve. -/

namespace Erdos269Proof

structure SourceStageForecastWitness {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (outer : Set X) (M U : ℕ) (A H : ℤ) where
  x : X
  long : SourceStageLongLabel
  short : ℤ
  μ : ℕ
  z : Fin k → ℤ
  inOuter : x ∈ outer
  longBound : long.bounded A H
  shortLower : -(U : ℤ) ≤ short
  shortUpper : short ≤ -1
  μLower : M ≤ μ
  μUpper : μ < 2 * M
  inPoints : z ∈ chart.points x (long.own short μ) (long.scale μ)
  gatesHold : ∀ g ∈ chart.gates, g.holds x z (long.own short μ) (long.scale μ)

def SourceStageForecastWitness.toFit {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    (w : SourceStageForecastWitness chart outer M U A H) :
    SourceStageFitWitness chart (sourceStageForecastDomain outer M U A H) :=
  ⟨w.x, w.long.own w.short w.μ, w.long.scale w.μ, w.z,
    ⟨w.inOuter, w.long, w.short, w.μ, w.longBound, w.shortLower, w.shortUpper,
      w.μLower, w.μUpper, rfl, rfl⟩, w.inPoints, w.gatesHold⟩

theorem sourceStage_forecast_ratio_or_pair {X : Type*} {k : ℕ} (chart : SourceStageRawChart X k)
    (outer : Set X) {M U : ℕ} {A H : ℤ} (hM : 0 < M) :
    let W := SourceStageForecastWitness chart outer M U A H
    (∃ w w' : W, w.long = w'.long ∧ (w'.μ : ℤ) * w.short - (w.μ : ℤ) * w'.short ≠ 0) ∨
      ∃ ratio : SourceStageLongLabel → ℚ, ∀ w : W, (w.short : ℚ) = ratio w.long * (w.μ : ℚ) := by
  classical
  dsimp only
  let W := SourceStageForecastWitness chart outer M U A H
  by_cases hex : ∃ w w' : W,
      w.long = w'.long ∧ (w'.μ : ℤ) * w.short - (w.μ : ℤ) * w'.short ≠ 0
  · exact Or.inl hex
  right
  have hratio (L : SourceStageLongLabel) :
      ∃ b : ℚ, ∀ w : {w : W // w.long = L}, (w.1.short : ℚ) / (w.1.μ : ℚ) = b := by
    apply sourceStage_fixed_short_ratio (fun w : {w : W // w.long = L} => w.1.short)
      (fun w => (w.1.μ : ℤ))
    · intro w
      exact_mod_cast (Nat.ne_of_gt (hM.trans_le w.1.μLower))
    · intro w w'
      by_contra h
      exact hex ⟨w.1, w'.1, w.2.trans w'.2.symm, h⟩
  choose ratio h using hratio
  refine ⟨ratio, fun w => ?_⟩
  have hμ : (w.μ : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hM.trans_le w.μLower))
  exact (div_eq_iff hμ).mp (h w.long ⟨w, rfl⟩)

theorem sourceStage_forecast_sieve_actual_keys {J : Type*}
    (keys : Finset (J × SourceStageLongLabel)) (ratio : J → SourceStageLongLabel → ℚ)
    (M U : ℕ) (hsize : keys.card * (U + 1) < M) :
    ∃ μ ∈ Finset.Ico M (2 * M), ∀ key ∈ keys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
      (u : ℚ) ≠ ratio key.1 key.2 * (μ : ℚ) := by
  obtain ⟨μ, hμ, havoid⟩ := exists_common_multiplier keys (fun key => ratio key.1 key.2) M U hsize
  refine ⟨μ, hμ, ?_⟩
  intro key hkey u hu hu'
  by_cases hr : ratio key.1 key.2 = 0
  · have hneg : (u : ℚ) < 0 := by exact_mod_cast (show u < 0 by omega)
    simpa only [hr, zero_mul] using hneg.ne
  · apply havoid key hkey hr u
    exact abs_le.mpr ⟨hu, hu'.trans (by have := Int.natCast_nonneg U; omega)⟩

end Erdos269Proof

end

/- Inlined local module SourceStageDeferredSupport. -/
section


/-! Exact deletion of deferred source counts at the finite list of actual left labels. -/

namespace Erdos269Proof

open scoped BigOperators Classical

theorem SourceStageRawChart.exists_gate_witness_of_count_ne_zero {X : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (x : X) (h m : ℤ) (hn : chart.count x h m ≠ 0) :
    ∃ z ∈ chart.points x h m, ∀ g ∈ chart.gates, g.holds x z h m := by
  classical
  by_contra! he
  apply hn
  unfold SourceStageRawChart.count
  suffices hsum : (∑ z ∈ chart.points x h m,
      (chart.gates.map (fun g => predicateBit (g.holds x z h m))).prod) = 0 by
    rw [hsum, mul_zero]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨g, hg, hfail⟩ := he z hz
  rw [sourceStageGate_product_eq]
  have hfalse : ¬ ∀ g ∈ chart.gates, g.holds x z h m := fun hgates => hfail (hgates g hg)
  simp [predicateBit, hfalse]

theorem sourceStage_ratio_leaf_count_zero {X : Type*} {k M U μ : ℕ} {A H : ℤ}
    {chart : SourceStageRawChart X k} {outer : Set X}
    (ratio : SourceStageLongLabel → ℚ)
    (hratio : ∀ w : SourceStageForecastWitness chart outer M U A H,
      (w.short : ℚ) = ratio w.long * (w.μ : ℚ))
    {L : SourceStageLongLabel} (hL : L.bounded A H) {u : ℤ}
    (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1) (hμ : μ ∈ Finset.Ico M (2 * M))
    (havoid : (u : ℚ) ≠ ratio L * (μ : ℚ)) {x : X} (hx : x ∈ outer) :
    chart.count x (L.own u μ) (L.scale μ) = 0 := by
  by_contra hn
  obtain ⟨z, hz, hg⟩ := chart.exists_gate_witness_of_count_ne_zero x _ _ hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hμ
  exact havoid (hratio ⟨x, L, u, μ, z, hx, hL, hu, hu', hlo, hhi, hz, hg⟩)

noncomputable def sourceStageActualLongLabels {ι : Type*}
    (later : Finset SourceStageLongLabel) (slots : Finset ι) (clock : ι → ℤ) (amp : ℤ) :
    Finset SourceStageLongLabel := by
  classical
  exact (later ×ˢ slots.powerset).image (fun t => t.1.prepend amp (sourceStageOffset clock t.2))

theorem sourceStageActualLongLabels.mem_prepend {ι : Type*}
    {later : Finset SourceStageLongLabel} {slots : Finset ι} (clock : ι → ℤ) (amp : ℤ)
    {L : SourceStageLongLabel} (hL : L ∈ later) {S : Finset ι} (hS : S ⊆ slots) :
    L.prepend amp (sourceStageOffset clock S) ∈ sourceStageActualLongLabels later slots clock amp := by
  classical
  exact Finset.mem_image.mpr ⟨(L, S), Finset.mem_product.mpr ⟨hL, Finset.mem_powerset.mpr hS⟩, rfl⟩

theorem sourceStageActualLongLabels.card_le {ι : Type*}
    (later : Finset SourceStageLongLabel) (slots : Finset ι) (clock : ι → ℤ) (amp : ℤ) :
    (sourceStageActualLongLabels later slots clock amp).card ≤ later.card * 2 ^ slots.card := by
  classical
  unfold sourceStageActualLongLabels
  exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_powerset])

noncomputable def sourceStageActualSuffixLabels {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) : ℕ → ℕ → Finset SourceStageLongLabel
  | 0, _ => {⟨1, 0⟩}
  | n + 1, i => sourceStageActualLongLabels (sourceStageActualSuffixLabels slots clock amp n (i + 1))
      (slots i) (clock i) (amp i)

def sourceStageActualSuffixSlotCount {ι : Type*} (slots : ℕ → Finset ι) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => sourceStageActualSuffixSlotCount slots n (i + 1) + (slots i).card

theorem sourceStage_actual_suffix_label_card {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) (n i : ℕ) :
    (sourceStageActualSuffixLabels slots clock amp n i).card ≤ 2 ^ sourceStageActualSuffixSlotCount slots n i := by
  induction n generalizing i with
  | zero => simp [sourceStageActualSuffixLabels, sourceStageActualSuffixSlotCount]
  | succ n ih =>
    rw [sourceStageActualSuffixLabels, sourceStageActualSuffixSlotCount, pow_add]
    exact (sourceStageActualLongLabels.card_le _ _ _ _).trans (Nat.mul_le_mul_right _ (ih (i + 1)))

theorem sourceStage_actual_suffix_labels_bounded {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (scaleCap shiftCap stepBound : ℕ → ℤ)
    (hcap : ∀ i, 1 ≤ scaleCap i ∧ 0 ≤ shiftCap i)
    (hamp : ∀ i, 0 < amp i)
    (hclock : ∀ i j, j ∈ slots i → -stepBound i ≤ clock i j ∧ clock i j ≤ 0)
    (hstep : ∀ i, 0 ≤ stepBound i)
    (hscale : ∀ i, amp i * scaleCap (i + 1) ≤ scaleCap i)
    (hshift : ∀ i, shiftCap (i + 1) + scaleCap (i + 1) * ((slots i).card : ℤ) * stepBound i ≤ shiftCap i)
    (n i : ℕ) {L : SourceStageLongLabel} (hL : L ∈ sourceStageActualSuffixLabels slots clock amp n i) :
    L.bounded (scaleCap i) (shiftCap i) := by
  classical
  induction n generalizing i L with
  | zero =>
    simp only [sourceStageActualSuffixLabels, Finset.mem_singleton] at hL
    subst L
    exact ⟨⟨by norm_num, (hcap i).1⟩, ⟨neg_nonpos.mpr (hcap i).2, le_rfl⟩⟩
  | succ n ih =>
    change L ∈ sourceStageActualLongLabels _ _ _ _ at hL
    unfold sourceStageActualLongLabels at hL
    obtain ⟨⟨R, S⟩, hmem, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hR, hS⟩ := Finset.mem_product.mp hmem
    have hsub : S ⊆ slots i := Finset.mem_powerset.mp hS
    have hShigh : sourceStageOffset (clock i) S ≤ 0 :=
      Finset.sum_nonpos (fun j hj => (hclock i j (hsub hj)).2)
    have hSlow : -(((slots i).card : ℤ) * stepBound i) ≤ sourceStageOffset (clock i) S := by
      have hsum : (∑ _j ∈ S, -stepBound i) ≤ ∑ j ∈ S, clock i j :=
        Finset.sum_le_sum (fun j hj => (hclock i j (hsub hj)).1)
      have hcard : (S.card : ℤ) ≤ (slots i).card := by exact_mod_cast Finset.card_le_card hsub
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hsum
      exact (neg_le_neg (mul_le_mul_of_nonneg_right hcard (hstep i))).trans hsum
    have hpre := R.prepend_bounded (amp i) (sourceStageOffset (clock i) S)
      (scaleCap (i + 1)) (shiftCap (i + 1)) (amp i) (((slots i).card : ℤ) * stepBound i)
      (ih (i + 1) hR) ⟨hamp i, le_rfl⟩ ⟨hSlow, hShigh⟩
    refine ⟨⟨hpre.1.1, hpre.1.2.trans (hscale i)⟩, ⟨?_, hpre.2.2⟩⟩
    exact (neg_le_neg (by simpa only [← mul_assoc] using hshift i)).trans hpre.2.1

theorem sourceStage_delete_actual_deferred_supports {X J : Type*}
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart X (rank j))
    (bases : Finset X) (outer : Set X) (hbases : (bases : Set X) ⊆ outer)
    (ratioKeys sparseKeys : Finset (J × SourceStageLongLabel))
    (ratio : J → SourceStageLongLabel → ℚ) (M U cap : ℕ) (A H : ℤ)
    (hsize : ratioKeys.card * (U + 1) < M)
    (hbound : ∀ key ∈ ratioKeys, key.2.bounded A H)
    (hratio : ∀ key ∈ ratioKeys, ∀ w : SourceStageForecastWitness (chart key.1) outer M U A H,
      (w.short : ℚ) = ratio key.1 w.long * (w.μ : ℚ))
    (hsparse : ∀ key ∈ sparseKeys, ∀ μ ∈ Finset.Ico M (2 * M), ∀ u : ℤ,
      -(U : ℤ) ≤ u → u ≤ -1 →
      (sourceStageOccupancy bases (fun x => (chart key.1).count x (key.2.own u μ) (key.2.scale μ))).card ≤ cap) :
    ∃ μ ∈ Finset.Ico M (2 * M), ∃ deleted : Finset X,
      deleted ⊆ bases ∧ deleted.card ≤ sparseKeys.card * U * cap ∧
      ∀ x ∈ bases, x ∉ deleted → ∀ key ∈ ratioKeys ∪ sparseKeys, ∀ u : ℤ,
        -(U : ℤ) ≤ u → u ≤ -1 → (chart key.1).count x (key.2.own u μ) (key.2.scale μ) = 0 := by
  classical
  obtain ⟨μ, hμ, havoid⟩ := sourceStage_forecast_sieve_actual_keys ratioKeys ratio M U hsize
  let shorts := Finset.Icc (-(U : ℤ)) (-1)
  let labels := sparseKeys ×ˢ shorts
  let cnt := fun (label : (J × SourceStageLongLabel) × ℤ) x =>
    (chart label.1.1).count x (label.1.2.own label.2 μ) (label.1.2.scale μ)
  let deleted := labels.biUnion (fun label => sourceStageOccupancy bases (cnt label))
  have hshort : shorts.card = U := by simp [shorts, Int.card_Icc]
  have hlabel : labels.card = sparseKeys.card * U := by
    change (sparseKeys ×ˢ shorts).card = _
    rw [Finset.card_product, hshort]
  have hcap : ∀ label ∈ labels, (sourceStageOccupancy bases (cnt label)).card ≤ cap := by
    intro label hmem
    obtain ⟨hk, hu⟩ := Finset.mem_product.mp hmem
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hu
    exact hsparse label.1 hk μ hμ label.2 hl hh
  have hcard : deleted.card ≤ sparseKeys.card * U * cap := by
    rw [← hlabel]
    exact sourceStage_sparse_labels_bound bases labels cnt cap hcap
  refine ⟨μ, hμ, deleted, ?_, hcard, ?_⟩
  · intro x hx
    obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx').1
  intro x hx hd key hk u hu hu'
  rcases Finset.mem_union.mp hk with hk | hk
  · exact sourceStage_ratio_leaf_count_zero (ratio key.1) (hratio key hk) (hbound key hk)
      hu hu' hμ (havoid key hk u hu hu') (hbases hx)
  · by_contra hn
    have hl : (key, u) ∈ labels := Finset.mem_product.mpr ⟨hk, Finset.mem_Icc.mpr ⟨hu, hu'⟩⟩
    exact hd (Finset.mem_biUnion.mpr ⟨(key, u), hl, Finset.mem_filter.mpr ⟨hx, hn⟩⟩)

end Erdos269Proof

end

/- Inlined local module SourceStageAssembly. -/
section


/-! The full packet from the aligned polar components and witness-level graph choiceCases. -/

namespace Erdos269Proof

open scoped BigOperators

structure SourceStageConePlan (X ι : Type*) [DecidableEq ι] (k : ℕ)
    (good : SourceStageDomain X) (allowed : ℤ → Prop) (U : Finset ι) (e : ι → ℤ) where
  rowCount : ℕ
  rows : SourceStageRows X k rowCount
  bands : SourceStageBands rowCount
  masks : SourceStageMasks X
  reindex : ι → Fin k → ℤ
  bandWidth : Fin rowCount → ℕ → ℝ
  tuple : Fin rowCount → ℕ
  short : (Fin rowCount → ℕ) → Prop
  slot : (Fin rowCount → ℕ) → ι
  slotInjective : Set.InjOn slot {t | ∀ i, t i ≤ tuple i}
  shortAboveBottom : ∀ t, (∀ i, t i ≤ tuple i) → short t → ∀ i, 0 < t i
  clockPeriods : ∀ t, (∀ i, t i ≤ tuple i) → short t →
    ∀ x h m, good x h m → allowed m →
    ∀ f ∈ masks, ∀ H : ℤ, f x (H + m * e (slot t)) m ↔ f x H m
  clockErrors : ∀ t, (∀ i, t i ≤ tuple i) → short t →
    ∀ i (m : ℤ), allowed m →
      |(m : ℝ) * rows.increment (e (slot t)) (reindex (slot t)) i| ≤ bandWidth i (t i - 1)
  initialWidths : ∀ i, rows.hasWidth allowed i (bands i) (bandWidth i (tuple i))
  slotAvailable : ∀ t, (∀ i, t i ≤ tuple i) → short t → slot t ∈ U
  deferred : SourceStageRawChart X k → Prop
  resolve : ∀ leaf : SourceStageLeaf X rowCount, (∀ i, leaf.tuple i ≤ tuple i) →
    ¬ short leaf.tuple →
    (∀ i, rows.hasWidth allowed i (leaf.bands i) (bandWidth i (leaf.tuple i))) →
    (∃ S ⊆ U, leaf.masks = sourceStageShiftMasks masks (sourceStageOffset e S)) →
    let chart : SourceStageRawChart X k :=
      ⟨rows.endpointGates leaf.bands, leaf.masks, fun x _ m => rows.clip x m⟩
    let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
    deferred chart ∨ Nonempty (SourceStageTerminalFit chart domain) ∨
      Nonempty (SourceStageAffineFit chart domain)

noncomputable def SourceStageConePlan.count {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (P : SourceStageConePlan X ι k good allowed U e) (S : Finset ι) (x : X) (h m : ℤ) : ℤ :=
  sourceStageAlignedCount P.rows P.masks P.bands x h m (sourceStageOffset e S)
    (sourceStageOffset P.reindex S)

theorem SourceStageConePlan.reduce {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (P : SourceStageConePlan X ι k good allowed U e) :
    ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => P.count S x h m) =
          recursiveSourceRosterCount roster x h m := by
  classical
  obtain ⟨leaves, hleaves, hpacket⟩ :=
    sourceStage_width_descent P.rows allowed good P.masks e P.reindex P.bandWidth P.tuple
      P.short P.slot P.slotInjective P.shortAboveBottom P.clockPeriods P.clockErrors
      P.tuple P.bands U (fun _ => le_rfl) P.initialWidths
      (fun t htop _ hs => P.slotAvailable t htop hs)
  let domain : SourceStageDomain X := fun x h m => good x h m ∧ allowed m
  have hf l (hl : l ∈ leaves) := by
    rcases hleaves l hl with ⟨hwidth, hshort, hcap, hmasks⟩
    exact P.resolve l hwidth hshort hcap hmasks
  obtain ⟨roster, _, hranks, hcount⟩ :=
    sourceStage_resolve_thin_leaves P.rows domain leaves P.deferred hf
  exact ⟨roster, hranks, fun x h m hg hm => (hpacket x h m hg hm).trans
    (hcount x h m ⟨hg, hm⟩)⟩

theorem sourceStage_full_packet {X ι : Type*} [DecidableEq ι] {k : ℕ}
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (components : List (ℤ × SourceStageConePlan X ι k good allowed U e))
    (A : ℤ) (f : X → ℤ → ℤ → ℤ)
    (alignedPolar : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m →
      f x (h + m * sourceStageOffset e S) (A * m) =
        (components.map (fun t => t.1 * t.2.count S x h m)).sum) :
    ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => f x (h + m * sourceStageOffset e S) (A * m)) =
          recursiveSourceRosterCount roster x h m := by
  classical
  have hjoin : ∃ roster : RecursiveSourceRoster X,
      (∀ t ∈ roster, t.2.continuedRanksBelow k) ∧
      ∀ x h m, good x h m → allowed m →
        (components.map (fun t => t.1 * sourceStagePacketSum U
          (fun S => t.2.count S x h m))).sum = recursiveSourceRosterCount roster x h m := by
    clear alignedPolar A f
    induction components with
    | nil => exact ⟨[], by simp, fun _ _ _ _ _ => rfl⟩
    | cons first rest ih =>
      obtain ⟨head, hhead, hfirst⟩ := first.2.reduce
      obtain ⟨tail, htail, hrest⟩ := ih
      let scaled := head.map (fun t => (first.1 * t.1, t.2))
      refine ⟨scaled ++ tail, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with hs | hs
        · obtain ⟨prior, hp, rfl⟩ := List.mem_map.mp hs
          exact hhead prior hp
        · exact htail t hs
      · intro x h m hg hm
        simp only [List.map_cons, List.sum_cons, hfirst x h m hg hm, hrest x h m hg hm]
        unfold recursiveSourceRosterCount
        simp only [scaled, List.map_append, List.sum_append, List.map_map, Function.comp_def]
        congr 1
        rw [← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro prior _
        ring
  obtain ⟨roster, hrank, hr⟩ := hjoin
  refine ⟨roster, hrank, ?_⟩
  intro x h m hg hm
  calc
    _ = sourceStagePacketSum U (fun S => (components.map (fun t =>
      t.1 * t.2.count S x h m)).sum) := sourceStagePacketSum_congr U _ _
        (fun S hS => alignedPolar S hS x h m hg hm)
    _ = (components.map (fun t => t.1 * sourceStagePacketSum U (fun S =>
      t.2.count S x h m))).sum := by
      rw [sourceStagePacketSum_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      exact sourceStagePacketSum_mul U t.1 _
    _ = _ := hr x h m hg hm

end Erdos269Proof

end

/- Inlined local module SourceStagePassive. -/
section


/-! Exact outerWord translations through terminal, deferred, and inherited source data. -/

namespace Erdos269Proof

open scoped BigOperators

def SourceStageGate.translateLabels {X : Type*} {k : ℕ} (g : SourceStageGate X k)
    (e A : ℤ) : SourceStageGate X k :=
  { g with scale := g.own * (e : ℝ) + g.scale * (A : ℝ) }

theorem SourceStageGate.translateLabels_holds {X : Type*} {k : ℕ} (g : SourceStageGate X k)
    (e A : ℤ) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (g.translateLabels e A).holds x z h m ↔ g.holds x z (h + m * e) (A * m) := by
  have heq :
      sourceRowValue g.row g.base g.own (g.own * (e : ℝ) + g.scale * (A : ℝ)) x z h m =
        sourceRowValue g.row g.base g.own g.scale x z (h + m * e) (A * m) := by
    simp only [sourceRowValue, Int.cast_add, Int.cast_mul]
    ring
  simp [translateLabels, SourceStageGate.holds, heq]

def SourceStageRawChart.translateLabels {X : Type*} {k : ℕ}
    (p : SourceStageRawChart X k) (e A : ℤ) : SourceStageRawChart X k :=
  ⟨p.gates.map (·.translateLabels e A),
    p.masks.map (fun f x h m => f x (h + m * e) (A * m)),
    fun x h m => p.points x (h + m * e) (A * m)⟩

theorem SourceStageRawChart.translateLabels_count {X : Type*} {k : ℕ}
    (p : SourceStageRawChart X k) (e A : ℤ) (x : X) (h m : ℤ) :
    (p.translateLabels e A).count x h m = p.count x (h + m * e) (A * m) := by
  unfold SourceStageRawChart.count
  simp only [translateLabels, sourceStageMaskValue, List.forall_mem_map,
    List.map_map, Function.comp_def, SourceStageGate.translateLabels_holds]

theorem SourceStageRawChart.explicit_clip_count {X : Type*} {k : ℕ}
    (p : SourceStageRawChart X k) (ambient : X → ℤ → ℤ → Finset (Fin k → ℤ))
    (clipGates : List (SourceStageGate X k)) (x : X) (h m : ℤ)
    (hclip : ∀ z, z ∈ p.points x h m ↔ z ∈ ambient x h m ∧
      ∀ g ∈ clipGates, g.holds x z h m) :
    p.count x h m =
      SourceStageRawChart.count ⟨p.gates ++ clipGates, p.masks, ambient⟩ x h m := by
  classical
  have hpts : p.points x h m =
      (ambient x h m).filter (fun z => ∀ g ∈ clipGates, g.holds x z h m) := by
    ext z
    rw [Finset.mem_filter]
    exact hclip z
  unfold SourceStageRawChart.count
  rw [hpts, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [List.map_append, List.prod_append, sourceStageGate_product_eq]
  by_cases hc : ∀ g ∈ clipGates, g.holds x z h m <;> simp [hc, predicateBit]

theorem sourceStage_translate_mask_periodic {X : Type*} (f : X → ℤ → ℤ → Prop) (Q e A : ℤ)
    (hf : ∀ x h m d, Q ∣ d → (f x (h + d) m ↔ f x h m)) :
    ∀ x h m d, Q ∣ d →
      (f x ((h + m * d) + m * e) (A * m) ↔ f x (h + m * e) (A * m)) := by
  intro x h m d hd
  rw [show h + m * d + m * e = h + m * e + m * d by ring]
  exact hf x (h + m * e) (A * m) (m * d) (dvd_mul_of_dvd_right hd _)

theorem sourceStage_rational_mask_fixed_base {X q : Type*}
    (base : X → q → ℚ) (own scale : q → ℚ) (Q : ℤ)
    (hQ : ∀ j, ((own j).den : ℤ) ∣ Q) :
    ∀ x (h m d : ℤ), Q ∣ d →
      (integralRationalVector (base x + (h + d) • own + m • scale) ↔
        integralRationalVector (base x + h • own + m • scale)) := by
  intro x h m d hd
  have hmoved := rational_source_mask_periodic (fun y => base y + m • scale) own 0 x h 1 d Q hd hQ
  simpa only [one_mul, one_smul, add_zero, add_right_comm] using hmoved

def RecursiveSourceChart.translateLabels {X : Type*} (t : RecursiveSourceChart X)
    (e A : ℤ) : RecursiveSourceChart X :=
  match t with
  | .continued k p => .continued k (p.translateLabels e A)
  | .terminal k small p => .terminal k small (fun h m =>
      (p (h + m * e) (A * m)).translateLabels e A)
  | .deferred k p => .deferred k (p.translateLabels e A)

theorem RecursiveSourceChart.translateLabels_count {X : Type*}
    (t : RecursiveSourceChart X) (e A : ℤ) (x : X) (h m : ℤ) :
    (t.translateLabels e A).count x h m = t.count x (h + m * e) (A * m) := by
  cases t <;> apply SourceStageRawChart.translateLabels_count

theorem recursiveSource_outerWord_packet {X ι : Type*}
    (U : Finset ι) (e : ι → ℤ) (A c : ℤ) (t : RecursiveSourceChart X) (x : X) (h m : ℤ) :
    sourceStagePacketSum U (fun S => c * t.count x (h + m * sourceStageOffset e S) (A * m)) =
      recursiveSourceRosterCount (U.powerset.toList.map (fun S =>
        ((-1 : ℤ) ^ (U.card - S.card) * c, t.translateLabels (sourceStageOffset e S) A))) x h m := by
  simp only [sourceStagePacketSum, recursiveSourceRosterCount, List.map_map, Function.comp_def,
    RecursiveSourceChart.translateLabels_count, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro S _
  ring

end Erdos269Proof

end

/- Inlined local module SourceStageRoster. -/
section



/-! One exact packet over the entire signed source roster, including passive entries. -/

namespace Erdos269Proof

open scoped BigOperators

theorem sourceStage_full_roster_packet {X ι : Type*} [DecidableEq ι]
    {good : SourceStageDomain X} {allowed : ℤ → Prop} {U : Finset ι} {e : ι → ℤ}
    (A : ℤ) (old : RecursiveSourceRoster X)
    (prepare : ∀ (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k),
      (c, .continued k p) ∈ old →
      ∃ components : List (ℤ × SourceStageConePlan X ι k good allowed U e),
        ∀ S ⊆ U, ∀ x h m, good x h m → allowed m →
          p.count x (h + m * sourceStageOffset e S) (A * m) =
            (components.map (fun t => t.1 * t.2.count S x h m)).sum) :
    ∃ result : RecursiveSourceRoster X,
      (∀ (c : ℤ) (k : ℕ) (p : SourceStageRawChart X k), (c, .continued k p) ∈ result →
        ∃ (c₀ : ℤ) (k₀ : ℕ) (p₀ : SourceStageRawChart X k₀),
          (c₀, .continued k₀ p₀) ∈ old ∧ k < k₀) ∧
      ∀ x h m, good x h m → allowed m →
        sourceStagePacketSum U (fun S => recursiveSourceRosterCount old x
          (h + m * sourceStageOffset e S) (A * m)) = recursiveSourceRosterCount result x h m := by
  classical
  have hsingle (c : ℤ) (t : RecursiveSourceChart X) (ht : (c, t) ∈ old) :
      ∃ result : RecursiveSourceRoster X,
        (∀ (c' : ℤ) (k' : ℕ) (p' : SourceStageRawChart X k'), (c', .continued k' p') ∈ result →
          ∃ (k : ℕ) (p : SourceStageRawChart X k), t = .continued k p ∧ k' < k) ∧
        ∀ x h m, good x h m → allowed m →
          sourceStagePacketSum U (fun S => c * t.count x
            (h + m * sourceStageOffset e S) (A * m)) = recursiveSourceRosterCount result x h m := by
    cases t with
    | continued k p =>
      obtain ⟨cs, hcs⟩ := prepare c k p ht
      obtain ⟨rs, hr, he⟩ := sourceStage_full_packet cs A p.count hcs
      refine ⟨rs.map (fun t => (c * t.1, t.2)), ?_, ?_⟩
      · intro c' k' p' hp'
        obtain ⟨prior, hp, heq⟩ := List.mem_map.mp hp'
        have hkind : prior.2 = .continued k' p' := congrArg Prod.snd heq
        have hlt := hr prior hp
        rw [hkind] at hlt
        exact ⟨k, p, rfl, hlt⟩
      · intro x h m hg hm
        rw [sourceStagePacketSum_mul]
        change c * sourceStagePacketSum U (fun S => p.count x
          (h + m * sourceStageOffset e S) (A * m)) = _
        rw [he x h m hg hm]
        simp only [recursiveSourceRosterCount, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
        apply congrArg List.sum
        apply List.map_congr_left
        intro z _
        ring
    | terminal k small p =>
      let t := RecursiveSourceChart.terminal k small p
      let rs : RecursiveSourceRoster X := U.powerset.toList.map (fun S =>
        ((-1 : ℤ) ^ (U.card - S.card) * c, t.translateLabels (sourceStageOffset e S) A))
      refine ⟨rs, ?_, fun x h m _ _ => recursiveSource_outerWord_packet U e A c t x h m⟩
      intro c' k' p' hp'
      obtain ⟨S, _, heq⟩ := List.mem_map.mp hp'
      have hc := congrArg Prod.snd heq
      cases hc
    | deferred k p =>
      let t := RecursiveSourceChart.deferred k p
      let rs : RecursiveSourceRoster X := U.powerset.toList.map (fun S =>
        ((-1 : ℤ) ^ (U.card - S.card) * c, t.translateLabels (sourceStageOffset e S) A))
      refine ⟨rs, ?_, fun x h m _ _ => recursiveSource_outerWord_packet U e A c t x h m⟩
      intro c' k' p' hp'
      obtain ⟨S, _, heq⟩ := List.mem_map.mp hp'
      have hc := congrArg Prod.snd heq
      cases hc
  clear prepare
  induction old with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro x h m _ _
    simp [sourceStagePacketSum, recursiveSourceRosterCount]
  | cons first rest ih =>
    obtain ⟨head, hh, hhead⟩ := hsingle first.1 first.2 (by simp)
    obtain ⟨tail, ht, htail⟩ := ih (fun c t ht => hsingle c t (List.mem_cons_of_mem _ ht))
    refine ⟨head ++ tail, ?_, ?_⟩
    · intro c k p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k₀, p₀, he, hlt⟩ := hh c k p hp
        exact ⟨first.1, k₀, p₀, by simpa [← he] using List.mem_cons_self (a := first) (l := rest), hlt⟩
      · obtain ⟨c₀, k₀, p₀, hp₀, hlt⟩ := ht c k p hp
        exact ⟨c₀, k₀, p₀, List.mem_cons_of_mem _ hp₀, hlt⟩
    · intro x h m hg hm
      have hadd (f g : Finset ι → ℤ) :
          sourceStagePacketSum U (fun S => f S + g S) =
            sourceStagePacketSum U f + sourceStagePacketSum U g := by
        simp only [sourceStagePacketSum, mul_add, Finset.sum_add_distrib]
      change sourceStagePacketSum U (fun S =>
        first.1 * first.2.count x (h + m * sourceStageOffset e S) (A * m) +
        recursiveSourceRosterCount rest x (h + m * sourceStageOffset e S) (A * m)) = _
      rw [hadd, hhead x h m hg hm, htail x h m hg hm]
      simp [recursiveSourceRosterCount]

end Erdos269Proof

end

/- Inlined local module SourceStageForecastCompatibility. -/
section



/-! The inherited slab deletions are checked at the correct ancestor multipliers. -/

namespace Erdos269Proof

def sourceStageAncestorSurvives {X : Type*}
    (amp : ℕ → ℤ) (survives : ℕ → X → ℤ → Prop) : ℕ → X → ℤ → Prop
  | 0, x, m => survives 0 x m
  | i + 1, x, m => survives (i + 1) x m ∧
      sourceStageAncestorSurvives amp survives i x (amp i * m)

def sourceStageGuardedDomain {X : Type*}
    (outer : ℕ → Set X) (M U : ℕ) (scaleCap shiftCap amp : ℕ → ℤ)
    (survives : ℕ → X → ℤ → Prop) (i : ℕ) : SourceStageDomain X :=
  fun x h m => sourceStageForecastDomain (outer i) M U (scaleCap i) (shiftCap i) x h m ∧
    sourceStageAncestorSurvives amp survives i x m

theorem sourceStage_forecast_mono_caps {X : Type*} {outer : Set X} {M U : ℕ}
    {A A' H H' : ℤ} (ha : A ≤ A') (he : H ≤ H') {x : X} {h m : ℤ} :
    sourceStageForecastDomain outer M U A H x h m →
      sourceStageForecastDomain outer M U A' H' x h m := by
  rintro ⟨hx, L, u, μ, hL, hu₁, hu₂, hμ₁, hμ₂, hh, hm⟩
  exact ⟨hx, L, u, μ, ⟨⟨hL.1.1, hL.1.2.trans ha⟩,
    ⟨(neg_le_neg he).trans hL.2.1, hL.2.2⟩⟩, hu₁, hu₂, hμ₁, hμ₂, hh, hm⟩

theorem sourceStage_guarded_domain_compat {X ι : Type*}
    (outer : ℕ → Set X) (M U : ℕ) (scaleCap shiftCap amp : ℕ → ℤ)
    (survives : ℕ → X → ℤ → Prop)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ)
    (ampBound stepBound : ℕ → ℤ)
    (hsub : ∀ i, outer (i + 1) ⊆ outer i)
    (ha : ∀ i, 0 < amp i ∧ amp i ≤ ampBound i)
    (he : ∀ i, 0 ≤ stepBound i)
    (hclock : ∀ i a, a ∈ slots i → -stepBound i ≤ clock i a ∧ clock i a ≤ 0)
    (hscale : ∀ i, ampBound i * scaleCap (i + 1) ≤ scaleCap i)
    (hshift : ∀ i, shiftCap (i + 1) + scaleCap (i + 1) * ((slots i).card : ℤ) * stepBound i ≤ shiftCap i) :
    ∀ i S, S ⊆ slots i → ∀ x h m, sourceStageGuardedDomain outer M U scaleCap shiftCap amp survives (i + 1) x h m →
      sourceStageGuardedDomain outer M U scaleCap shiftCap amp survives i x
        (h + m * sourceStageOffset (clock i) S) (amp i * m) := by
  intro i S hS x h m hx
  have hpre := sourceStageForecastDomain_packet_prepend (hsub i) (slots i) (clock i)
    (ha i) (he i) (E := ((slots i).card : ℤ) * stepBound i) le_rfl (hclock i) S hS x h m hx.1
  exact ⟨sourceStage_forecast_mono_caps (hscale i) (by rw [← mul_assoc]; exact hshift i) hpre,
    hx.2.2⟩

def SourceStageRawChart.restrictBase {X Y : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (embed : Y → X) : SourceStageRawChart Y k :=
  ⟨chart.gates.map (fun g => ⟨g.row, g.base ∘ embed, g.own, g.scale, g.boundary⟩),
    chart.masks.map (fun f => f ∘ embed), chart.points ∘ embed⟩

theorem SourceStageRawChart.restrictBase_raw {X Y : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (embed : Y → X) (x : Y) (z : Fin k → ℤ) (h m : ℤ) :
    (∀ g ∈ (chart.restrictBase embed).gates, g.holds x z h m) ↔
      ∀ g ∈ chart.gates, g.holds (embed x) z h m := by
  simp only [restrictBase, List.forall_mem_map, SourceStageGate.holds, sourceRowValue, Function.comp_apply]

theorem SourceStageRawChart.restrictBase_count {X Y : Type*} {k : ℕ}
    (chart : SourceStageRawChart X k) (embed : Y → X) (x : Y) (h m : ℤ) :
    (chart.restrictBase embed).count x h m = chart.count (embed x) h m := by
  simp only [restrictBase, SourceStageRawChart.count, sourceStageMaskValue, List.forall_mem_map,
    Function.comp_apply, List.map_map, Function.comp_def, SourceStageGate.holds, sourceRowValue]

end Erdos269Proof

end

/- Inlined local module ThinRegion. -/
section


/-! Thin witness bodies over bounded symmetric convex horizontal regions. -/

namespace Erdos269Proof

open MeasureTheory

noncomputable def thinRegion {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    (T : Set F) (δ : ℝ) : Set E :=
  {x | horizontalProjection E x ∈ T ∧
    ‖verticalProjection E x - slope (horizontalProjection E x)‖ ≤ δ}

theorem thinRegion_convex {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {T : Set F} (hT : Convex ℝ T) (δ : ℝ) :
    Convex ℝ (thinRegion E slope T δ) := by
  have h₁ := hT.linear_preimage (horizontalProjection E)
  have h₂ := (convex_closedBall (0 : G) δ).linear_preimage
    (verticalProjection E - slope.toLinearMap.comp (horizontalProjection E))
  convert h₁.inter h₂ using 1
  ext x
  simp only [thinRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Metric.mem_closedBall, dist_zero_right, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

theorem thinRegion_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {T : Set F} (hT : (0 : F) ∈ T) {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : E) ∈ thinRegion E slope T δ := by
  exact ⟨by simpa only [map_zero] using hT, by simpa only [map_zero, sub_zero, norm_zero] using hδ⟩

theorem thinRegion_symmetric {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {T : Set F} (hT : ∀ x ∈ T, -x ∈ T) (δ : ℝ) :
    ∀ x ∈ thinRegion E slope T δ, -x ∈ thinRegion E slope T δ := by
  intro x hx
  refine ⟨?_, ?_⟩
  · simpa only [map_neg] using hT _ hx.1
  · simpa only [map_neg, neg_sub_neg, norm_sub_rev] using hx.2

theorem thinRegion_measurable {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) [MeasurableSpace E] [BorelSpace E]
    (slope : F →L[ℝ] G) {T : Set F} (hT : MeasurableSet T) (δ : ℝ) :
    MeasurableSet (thinRegion E slope T δ) := by
  have h₁ := (horizontalProjection E).continuous_of_finiteDimensional
  have h₂ : Continuous (fun x => verticalProjection E x - slope (horizontalProjection E x)) :=
    (verticalProjection E).continuous_of_finiteDimensional.sub (slope.continuous.comp h₁)
  exact (hT.preimage h₁.measurable).inter (isClosed_le h₂.norm continuous_const).measurableSet

theorem thinRegion_bounded {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {T : Set F} (hT : Bornology.IsBounded T) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bornology.IsBounded (thinRegion E slope T δ) := by
  obtain ⟨R, hR, hbound⟩ := hT.exists_pos_norm_le
  exact (thinBody_bounded E slope hR.le hδ).subset
    (fun x hx => ⟨hbound _ hx.1, hx.2⟩)

end Erdos269Proof

end

/- Inlined local module DenseRegionGraph. -/
section



/-! The dense graph criterion preserves the volume of the horizontal witness region. -/

namespace Erdos269Proof

open MeasureTheory

theorem dense_witness_graph_over_region {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (E : Submodule ℝ (WithLp 2 (F × G)))
    (L : Submodule ℤ E) (Γ : Submodule ℤ F)
    [DiscreteTopology L] [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (hmap : ∀ x ∈ L, horizontalProjection E x ∈ Γ)
    (slope : F →L[ℝ] G) {T : Set F}
    (hconvex : Convex ℝ T) (hzero : (0 : F) ∈ T)
    (hsymmetric : ∀ x ∈ T, -x ∈ T) (hbounded : Bornology.IsBounded T)
    (hT : MeasurableSet T) {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 4 * δ ≤ 1)
    (points : Finset L)
    (hbase : ∀ x ∈ points, horizontalProjection E (x : E) ∈ T)
    (hthin : ∀ x ∈ points,
      ‖verticalProjection E (x : E) - slope (horizontalProjection E (x : E))‖ ≤ δ)
    (hspan : Submodule.span ℝ ((fun x : L => (x : E)) '' (points : Set L)) = ⊤)
    (hbaseSpan : Submodule.span ℝ
      ((fun x : L => horizontalProjection E (x : E)) '' (points : Set L)) = ⊤)
    (hdense : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T / ZLattice.covolume Γ) * (4 * δ) < points.card) :
    ∃ P : F →ₗ[ℝ] G, ∀ x : E, verticalProjection E x = P (horizontalProjection E x) := by
  letI : IsZLattice ℝ L := ⟨witness_lattice_spans L
    (by rintro _ ⟨x, _, rfl⟩; exact x.property) hspan⟩
  let f := horizontalProjection E
  let M := L.map (f.restrictScalars ℤ)
  have hsub : M ≤ Γ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap x hx
  letI : DiscreteTopology M := projected_lattice_discrete L Γ f hmap
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← hbaseSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact ⟨(x : E), rfl⟩
  letI : IsZLattice ℝ M := ⟨projected_lattice_spans L f hf⟩
  have hdenseM : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T / ZLattice.covolume M) * (4 * δ) < points.card := by
    apply lt_of_le_of_lt _ hdense
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left measureReal_nonneg (ZLattice.covolume_pos Γ)
      (sublattice_covolume_ge M Γ hsub)
  have hpoints : ∀ x ∈ points, (x : E) ∈ thinRegion E slope T δ :=
    fun x hx => ⟨hbase x hx, hthin x hx⟩
  have hbodySpan : Submodule.span ℝ (thinRegion E slope T δ ∩ (L : Set E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hpoints x hx, x.property⟩
  apply exact_graph_of_dense_thin_slice E L M embedding hinteger
    (fun x hx => ⟨x, hx, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
    (intercept := 0) (δ := δ) slope.toLinearMap
    (thinRegion_convex E slope hconvex δ) (thinRegion_zero E slope hzero hδ)
    (thinRegion_symmetric E slope hsymmetric δ) (thinRegion_bounded E slope hbounded hδ)
    (thinRegion_measurable E slope hT δ) hbodySpan points hpoints hT hbounded.measure_lt_top.ne
  case hsupport => exact fun x hx => hx.1
  case hδ => exact hδ
  case hδsmall => exact hsmall
  case hthin =>
    intro x hx
    simpa only [ContinuousLinearMap.coe_coe, sub_zero] using hx.2
  case hdense => exact hdenseM

end Erdos269Proof

end

/- Inlined local module SourceStageTrainingPoints. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Actual occupied points, anchored in their primitive integral graph span. -/

namespace Erdos269Proof




noncomputable def sourceStageTrainingCoordinates {r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    WithLp 2 (W × EuclideanSpace ℝ (Fin q)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin q) :=
  ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin q => ℝ)).symm.toLinearIsometry).comp
    (W.subtypeₗᵢ.withLpProdMap 2 (LinearIsometryEquiv.refl ℝ _).toLinearIsometry)

theorem sourceStageTrainingCoordinates_inl {r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (a : WithLp 2 (W × EuclideanSpace ℝ (Fin q))) (i : Fin r) :
    sourceStageTrainingCoordinates W a (Sum.inl i) =
      (a.fst : EuclideanSpace ℝ (Fin r)) i := rfl

theorem sourceStageTrainingCoordinates_inr {r q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (a : WithLp 2 (W × EuclideanSpace ℝ (Fin q))) (i : Fin q) :
    sourceStageTrainingCoordinates W a (Sum.inr i) = a.snd i := rfl

structure SourceStageTrainingPoints {r q : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) where
  occupied : Finset (witnessIntegerLattice W)
  anchor : witnessIntegerLattice W
  quotient : witnessIntegerLattice W → Fin q → ℤ

namespace SourceStageTrainingPoints

variable {r q : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
variable (S : SourceStageTrainingPoints (q := q) W)

noncomputable def pair (x : witnessIntegerLattice W) :
    WithLp 2 (W × EuclideanSpace ℝ (Fin q)) :=
  WithLp.toLp 2 ((x : W) - S.anchor, integerEuclideanCast q (S.quotient x - S.quotient S.anchor))

noncomputable def space : Submodule ℝ (WithLp 2 (W × EuclideanSpace ℝ (Fin q))) :=
  Submodule.span ℝ (S.pair '' (S.occupied : Set (witnessIntegerLattice W)))

noncomputable def embedding : S.space →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin q) :=
  (sourceStageTrainingCoordinates W).comp S.space.subtypeₗᵢ

noncomputable def lattice : Submodule ℤ S.space :=
  (integerEuclideanLattice (Fin r ⊕ Fin q)).comap (S.embedding.toLinearMap.restrictScalars ℤ)

theorem lattice_discrete : DiscreteTopology S.lattice := by
  letI : DiscreteTopology
      (integerEuclideanLattice (Fin r ⊕ Fin q) : Set (EuclideanSpace ℝ (Fin r ⊕ Fin q))) :=
    integerEuclideanLattice_discrete _
  exact DiscreteTopology.preimage_of_continuous_injective
    (integerEuclideanLattice (Fin r ⊕ Fin q) : Set (EuclideanSpace ℝ (Fin r ⊕ Fin q)))
    (f := S.embedding) S.embedding.continuous S.embedding.injective

theorem lattice_integral (x : S.lattice) :
    ∃ z : Fin r ⊕ Fin q → ℤ, S.embedding (x : S.space) =
      WithLp.toLp 2 (fun i => (z i : ℝ)) := by
  exact (mem_integerEuclideanLattice _).mp x.property

theorem lattice_horizontal (z : S.space) (hz : z ∈ S.lattice) :
    horizontalProjection S.space z ∈ witnessIntegerLattice W := by
  obtain ⟨c, hc⟩ := S.lattice_integral ⟨z, hz⟩
  change (((z : WithLp 2 (W × EuclideanSpace ℝ (Fin q))).fst : W) :
    EuclideanSpace ℝ (Fin r)) ∈ integerEuclideanLattice (Fin r)
  apply (mem_integerEuclideanLattice _).mpr
  refine ⟨fun i => c (Sum.inl i), ?_⟩
  ext i
  exact congrArg (fun p : EuclideanSpace ℝ (Fin r ⊕ Fin q) => p (Sum.inl i)) hc

theorem lattice_vertical (z : S.space) (hz : z ∈ S.lattice) :
    verticalProjection S.space z ∈ integerEuclideanLattice (Fin q) := by
  obtain ⟨c, hc⟩ := S.lattice_integral ⟨z, hz⟩
  apply (mem_integerEuclideanLattice _).mpr
  refine ⟨fun i => c (Sum.inr i), ?_⟩
  ext i
  exact congrArg (fun p : EuclideanSpace ℝ (Fin r ⊕ Fin q) => p (Sum.inr i)) hc

noncomputable def lift (x : {x // x ∈ S.occupied}) : S.lattice := by
  refine ⟨⟨S.pair x.val, Submodule.subset_span ⟨x.val, x.property, rfl⟩⟩, ?_⟩
  have hx : ((x.val - S.anchor : witnessIntegerLattice W) : W) ∈ witnessIntegerLattice W :=
    (x.val - S.anchor).property
  obtain ⟨c, hc⟩ := (mem_integerEuclideanLattice _).mp hx
  change sourceStageTrainingCoordinates W (S.pair x.val) ∈
    integerEuclideanLattice (Fin r ⊕ Fin q)
  apply (mem_integerEuclideanLattice _).mpr
  refine ⟨Sum.elim c (S.quotient x.val - S.quotient S.anchor), ?_⟩
  ext i
  cases i with
  | inl i => exact congrArg (fun p : EuclideanSpace ℝ (Fin r) => p i) hc
  | inr i => rfl

theorem lift_horizontal (x : {x // x ∈ S.occupied}) :
    horizontalProjection S.space (S.lift x : S.space) = (x.val : W) - S.anchor := rfl

theorem lift_vertical (x : {x // x ∈ S.occupied}) :
    verticalProjection S.space (S.lift x : S.space) =
      integerEuclideanCast q (S.quotient x.val - S.quotient S.anchor) := rfl

theorem lift_injective : Function.Injective S.lift := by
  intro x y heq
  apply Subtype.ext
  apply Subtype.ext
  have h := congrArg (fun z : S.lattice => horizontalProjection S.space (z : S.space)) heq
  simp only [S.lift_horizontal] at h
  exact sub_left_inj.mp h

noncomputable def sample : Finset S.lattice :=
  S.occupied.attach.map ⟨S.lift, S.lift_injective⟩

theorem sample_card : S.sample.card = S.occupied.card := by simp [sample]

theorem sample_mem (z : S.lattice) : z ∈ S.sample ↔ ∃ x : {x // x ∈ S.occupied}, S.lift x = z := by
  simp [sample]

theorem sample_spans :
    Submodule.span ℝ ((fun z : S.lattice => (z : S.space)) '' (S.sample : Set S.lattice)) = ⊤ := by
  have himage : S.space.subtype '' ((fun z : S.lattice => (z : S.space)) '' (S.sample : Set S.lattice)) =
      S.pair '' (S.occupied : Set (witnessIntegerLattice W)) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (S.sample_mem z).mp hz
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(S.lift ⟨x, hx⟩ : S.space),
        ⟨S.lift ⟨x, hx⟩, (S.sample_mem _).mpr ⟨⟨x, hx⟩, rfl⟩, rfl⟩, rfl⟩
  apply (Submodule.map_injective_of_injective S.space.injective_subtype).eq_iff.mp
  rw [Submodule.map_span, himage, Submodule.map_top, Submodule.range_subtype]
  rfl

theorem sample_horizontal_image :
    (fun z : S.lattice => horizontalProjection S.space (z : S.space)) '' (S.sample : Set S.lattice) =
      (fun x : witnessIntegerLattice W => (x : W) - S.anchor) '' (S.occupied : Set (witnessIntegerLattice W)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (S.sample_mem z).mp hz
    exact ⟨x.val, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨S.lift ⟨x, hx⟩, (S.sample_mem _).mpr ⟨⟨x, hx⟩, rfl⟩, rfl⟩

end SourceStageTrainingPoints

end Erdos269Proof

end

/- Inlined local module SourceStageOccupiedSlice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Choose the quotient at each actually occupied base of one fixed raw chart label. -/

namespace Erdos269Proof

noncomputable def sourceStageFixedLabelOccupied {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (chart : SourceStageRawChart W k)
    (bases : Finset (witnessIntegerLattice W)) (h m : ℤ) : Finset (witnessIntegerLattice W) := by
  classical
  exact bases.filter (fun x => ∃ z ∈ chart.points x h m, ∀ g ∈ chart.gates, g.holds x z h m)

theorem sourceStage_occupied_training_points {r k q : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (chart : SourceStageRawChart W k)
    (bases : Finset (witnessIntegerLattice W)) (h m : ℤ) (Q : (Fin k → ℤ) → Fin q → ℤ)
    (hne : (sourceStageFixedLabelOccupied W chart bases h m).Nonempty) :
    ∃ S : SourceStageTrainingPoints (q := q) W,
      S.occupied = sourceStageFixedLabelOccupied W chart bases h m ∧ S.anchor ∈ S.occupied ∧
      ∀ x ∈ S.occupied, ∃ z ∈ chart.points x h m,
        (∀ g ∈ chart.gates, g.holds x z h m) ∧ S.quotient x = Q z := by
  classical
  let points := sourceStageFixedLabelOccupied W chart bases h m
  have hwitness (x : witnessIntegerLattice W) (hx : x ∈ points) :
      ∃ z ∈ chart.points x h m, ∀ g ∈ chart.gates, g.holds x z h m :=
    (Finset.mem_filter.mp hx).2
  choose z hz hgate using hwitness
  let value (x : witnessIntegerLattice W) : Fin q → ℤ :=
    if hx : x ∈ points then Q (z x hx) else 0
  obtain ⟨anchor, hanchor⟩ := hne
  refine ⟨⟨points, anchor, value⟩, rfl, hanchor, ?_⟩
  intro x hx
  exact ⟨z x hx, hz x hx, hgate x hx, dif_pos hx⟩

theorem sourceStage_fixed_label_quotient_unique {q : Type*}
    (value₁ value₂ : q → ℤ) (center : q → ℝ) {δ : ℝ} (hδ : 2 * δ < 1)
    (h₁ : ∀ j, |(value₁ j : ℝ) - center j| ≤ δ)
    (h₂ : ∀ j, |(value₂ j : ℝ) - center j| ≤ δ) :
    value₁ = value₂ := by
  funext j
  have h := (abs_sub _ _).trans (add_le_add (h₁ j) (h₂ j))
  rw [sub_sub_sub_cancel_right] at h
  have hlt : |(value₁ j : ℝ) - value₂ j| < 1 := h.trans_lt (by linarith)
  have hz : |value₁ j - value₂ j| < (1 : ℤ) := by exact_mod_cast hlt
  have hz' := abs_lt.mp hz
  omega

end Erdos269Proof

end

/- Inlined local module SourceStageSparseSupport. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A sparse raw forecast bounds the support of the counted source, including its masks. -/

namespace Erdos269Proof

theorem sourceStage_sparse_fixed_label_count_card {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (chart : SourceStageRawChart W k)
    (bases : Finset (witnessIntegerLattice W)) (h m : ℤ) :
    let pure := chart.restrictBase (fun x : witnessIntegerLattice W => (x : W))
    (sourceStageOccupancy bases (fun x => pure.count x h m)).card ≤
      (sourceStageFixedLabelOccupied W chart bases h m).card := by
  classical
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hbase, hn⟩ := Finset.mem_filter.mp hx
  have hp := (chart.restrictBase_count (fun y : witnessIntegerLattice W => (y : W)) x h m)
  have hn' : chart.count (x : W) h m ≠ 0 := by simpa only [hp] using hn
  exact Finset.mem_filter.mpr ⟨hbase, chart.exists_gate_witness_of_count_ne_zero (x : W) h m hn'⟩

theorem sourceStage_sparse_forecast_count_cap {r k M U : ℕ} {A H : ℤ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (chart : SourceStageRawChart W k)
    (bases : Finset (witnessIntegerLattice W)) (D : ℝ)
    (hsparse : ∀ h m, sourceStageForecastDomain (Set.univ : Set Unit) M U A H () h m →
      ((sourceStageFixedLabelOccupied W chart bases h m).card : ℝ) < D)
    {L : SourceStageLongLabel} (hL : L.bounded A H) {μ : ℕ} (hμ : μ ∈ Finset.Ico M (2 * M))
    {u : ℤ} (hu : -(U : ℤ) ≤ u) (hu' : u ≤ -1) :
    let pure := chart.restrictBase (fun x : witnessIntegerLattice W => (x : W))
    (sourceStageOccupancy bases (fun x => pure.count x (L.own u μ) (L.scale μ))).card ≤ ⌊D⌋₊ := by
  have hμ' := Finset.mem_Ico.mp hμ
  have hb := hsparse _ _ ⟨Set.mem_univ _, L, u, μ, hL, hu, hu', hμ'.1, hμ'.2, rfl, rfl⟩
  exact (sourceStage_sparse_fixed_label_count_card W chart bases _ _).trans (Nat.le_floor hb.le)

end Erdos269Proof

end

/- Inlined local module SourceStageSavedForecast. -/
section


/-! A prechosen band covers every saved chart at every depth, followed by deletion at actual labels. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def sourceStageSavedKeys {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ) :
    Finset (J × SourceStageLongLabel) :=
  entries.biUnion fun j => (sourceStageActualSuffixLabels slots clock amp (steps - depth j) (depth j)).image
    (fun label => (j, label))

theorem mem_sourceStageSavedKeys {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (j : J) (label : SourceStageLongLabel) :
    (j, label) ∈ sourceStageSavedKeys entries depth steps slots clock amp ↔
      j ∈ entries ∧ label ∈ sourceStageActualSuffixLabels slots clock amp (steps - depth j) (depth j) := by
  constructor
  · intro h
    obtain ⟨j', hj', h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨label', hl', heq⟩ := Finset.mem_image.mp h
    cases heq
    exact ⟨hj', hl'⟩
  · rintro ⟨hj, hl⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨label, hl, rfl⟩⟩

theorem sourceStage_actual_suffix_slots_le {ι : Type*} (slots : ℕ → Finset ι) (maxSlots : ℕ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) (n i : ℕ) :
    sourceStageActualSuffixSlotCount slots n i ≤ n * maxSlots := by
  induction n generalizing i with
  | zero => simp [sourceStageActualSuffixSlotCount]
  | succ n ih =>
    rw [sourceStageActualSuffixSlotCount, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih (i + 1)) (hslots i)

theorem sourceStage_saved_keys_card {J ι : Type*} (entries : Finset J) (depth : J → ℕ)
    (steps maxSlots : ℕ) (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hslots : ∀ i, (slots i).card ≤ maxSlots) :
    (sourceStageSavedKeys entries depth steps slots clock amp).card ≤ entries.card * 2 ^ (steps * maxSlots) := by
  unfold sourceStageSavedKeys
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ entries, 2 ^ (steps * maxSlots) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.card_image_le.trans
      apply (sourceStage_actual_suffix_label_card slots clock amp _ _).trans
      apply Nat.pow_le_pow_right (by norm_num)
      apply (sourceStage_actual_suffix_slots_le slots maxSlots hslots _ _).trans
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := by simp

def sourceStagePreMuBand (F U : ℕ) : ℕ := (F + 1) * (U + 1)

theorem sourceStage_preMu_band_reserve (F U : ℕ) : F * (U + 1) + U < sourceStagePreMuBand F U := by
  unfold sourceStagePreMuBand
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem sourceStage_delete_heterogeneous_saved_supports {X J : Type*}
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart X (rank j))
    (bases : Finset X) (outer : J → Set X) (scaleCap shiftCap : J → ℤ)
    (ratioKeys sparseKeys : Finset (J × SourceStageLongLabel))
    (ratio : J → SourceStageLongLabel → ℚ) (M U : ℕ) (cap : J → ℕ)
    (hsize : ratioKeys.card * (U + 1) < M)
    (hbases : ∀ key ∈ ratioKeys, (bases : Set X) ⊆ outer key.1)
    (hbound : ∀ key ∈ ratioKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hratio : ∀ key ∈ ratioKeys, ∀ w : SourceStageForecastWitness (chart key.1) (outer key.1)
      M U (scaleCap key.1) (shiftCap key.1), (w.short : ℚ) = ratio key.1 w.long * (w.μ : ℚ))
    (hsparse : ∀ key ∈ sparseKeys, ∀ μ ∈ Finset.Ico M (2 * M), ∀ u : ℤ,
      -(U : ℤ) ≤ u → u ≤ -1 →
      (sourceStageOccupancy bases (fun x => (chart key.1).count x (key.2.own u μ) (key.2.scale μ))).card ≤ cap key.1) :
    ∃ μ ∈ Finset.Ico M (2 * M), ∃ deleted : Finset X,
      deleted ⊆ bases ∧ deleted.card ≤ U * (∑ key ∈ sparseKeys, cap key.1) ∧
      ∀ x ∈ bases, x ∉ deleted → ∀ key ∈ ratioKeys ∪ sparseKeys, ∀ u : ℤ,
        -(U : ℤ) ≤ u → u ≤ -1 → (chart key.1).count x (key.2.own u μ) (key.2.scale μ) = 0 := by
  obtain ⟨μ, hμ, havoid⟩ := sourceStage_forecast_sieve_actual_keys ratioKeys ratio M U hsize
  let shorts := Finset.Icc (-(U : ℤ)) (-1)
  let labels := sparseKeys ×ˢ shorts
  let support := fun (label : (J × SourceStageLongLabel) × ℤ) => sourceStageOccupancy bases
    (fun x => (chart label.1.1).count x (label.1.2.own label.2 μ) (label.1.2.scale μ))
  let deleted := labels.biUnion support
  have hshort : shorts.card = U := by simp [shorts, Int.card_Icc]
  have hcard : deleted.card ≤ U * ∑ key ∈ sparseKeys, cap key.1 := by
    calc
      _ ≤ ∑ label ∈ labels, (support label).card := Finset.card_biUnion_le
      _ ≤ ∑ label ∈ labels, cap label.1.1 := by
        apply Finset.sum_le_sum
        intro label hl
        obtain ⟨hk, hu⟩ := Finset.mem_product.mp hl
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hu
        exact hsparse label.1 hk μ hμ label.2 hlo hhi
      _ = _ := by
        simp only [labels, Finset.sum_product, Finset.sum_const, nsmul_eq_mul, hshort,
          Finset.mul_sum, Nat.cast_id]
  refine ⟨μ, hμ, deleted, ?_, hcard, ?_⟩
  · intro x hx
    obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx').1
  intro x hx hdeleted key hk u hu hu'
  rcases Finset.mem_union.mp hk with hk | hk
  · exact sourceStage_ratio_leaf_count_zero (ratio key.1) (hratio key hk) (hbound key hk)
      hu hu' hμ (havoid key hk u hu hu') (hbases key hk hx)
  · by_contra hn
    have hl : (key, u) ∈ labels := Finset.mem_product.mpr ⟨hk, Finset.mem_Icc.mpr ⟨hu, hu'⟩⟩
    exact hdeleted (Finset.mem_biUnion.mpr ⟨(key, u), hl, Finset.mem_filter.mpr ⟨hx, hn⟩⟩)

theorem sourceStage_common_multiplier_for_saved_charts {X J ι : Type*}
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart X (rank j))
    (bases : Finset X) (outer : ℕ → Set X) (depth : J → ℕ) (steps maxSlots entryCap U : ℕ)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (scaleCap shiftCap stepBound : ℕ → ℤ) (ratioEntries sparseEntries : Finset J)
    (ratio : J → SourceStageLongLabel → ℚ) (cap : J → ℕ)
    (hentries : ratioEntries.card ≤ entryCap) (hslots : ∀ i, (slots i).card ≤ maxSlots)
    (hbases : ∀ j ∈ ratioEntries, (bases : Set X) ⊆ outer (depth j))
    (hcap : ∀ i, 1 ≤ scaleCap i ∧ 0 ≤ shiftCap i)
    (hamp : ∀ i, 0 < amp i)
    (hclock : ∀ i j, j ∈ slots i → -stepBound i ≤ clock i j ∧ clock i j ≤ 0)
    (hstep : ∀ i, 0 ≤ stepBound i)
    (hscale : ∀ i, amp i * scaleCap (i + 1) ≤ scaleCap i)
    (hshift : ∀ i, shiftCap (i + 1) + scaleCap (i + 1) * ((slots i).card : ℤ) * stepBound i ≤ shiftCap i) :
    let M := sourceStagePreMuBand (entryCap * 2 ^ (steps * maxSlots)) U
    let sparseKeys := sourceStageSavedKeys sparseEntries depth steps slots clock amp
    (∀ j ∈ ratioEntries, ∀ w : SourceStageForecastWitness (chart j) (outer (depth j)) M U
      (scaleCap (depth j)) (shiftCap (depth j)), (w.short : ℚ) = ratio j w.long * (w.μ : ℚ)) →
    (∀ j ∈ sparseEntries, ∀ label ∈ sourceStageActualSuffixLabels slots clock amp (steps - depth j) (depth j),
      ∀ μ ∈ Finset.Ico M (2 * M), ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
        (sourceStageOccupancy bases (fun x => (chart j).count x (label.own u μ) (label.scale μ))).card ≤ cap j) →
    ∃ μ ∈ Finset.Ico M (2 * M), ∃ deleted : Finset X,
      deleted ⊆ bases ∧ deleted.card ≤ U * (∑ key ∈ sparseKeys, cap key.1) ∧
      ∀ x ∈ bases, x ∉ deleted → ∀ j ∈ ratioEntries ∪ sparseEntries,
        ∀ label ∈ sourceStageActualSuffixLabels slots clock amp (steps - depth j) (depth j),
          ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 → (chart j).count x (label.own u μ) (label.scale μ) = 0 := by
  dsimp only
  intro hratio hsparse
  let F := entryCap * 2 ^ (steps * maxSlots)
  let M := sourceStagePreMuBand F U
  let rs := sourceStageSavedKeys ratioEntries depth steps slots clock amp
  let ss := sourceStageSavedKeys sparseEntries depth steps slots clock amp
  have hcount : rs.card ≤ F :=
    (sourceStage_saved_keys_card ratioEntries depth steps maxSlots slots clock amp hslots).trans
      (Nat.mul_le_mul_right _ hentries)
  have hsize : rs.card * (U + 1) < M :=
    (Nat.mul_le_mul_right _ hcount).trans_lt
      ((Nat.le_add_right _ U).trans_lt (sourceStage_preMu_band_reserve F U))
  have hr (key : J × SourceStageLongLabel) (hk : key ∈ rs) : key.1 ∈ ratioEntries ∧
      key.2 ∈ sourceStageActualSuffixLabels slots clock amp (steps - depth key.1) (depth key.1) := by
    rcases key with ⟨j, label⟩
    exact (mem_sourceStageSavedKeys ratioEntries depth steps slots clock amp j label).mp hk
  have hs (key : J × SourceStageLongLabel) (hk : key ∈ ss) : key.1 ∈ sparseEntries ∧
      key.2 ∈ sourceStageActualSuffixLabels slots clock amp (steps - depth key.1) (depth key.1) := by
    rcases key with ⟨j, label⟩
    exact (mem_sourceStageSavedKeys sparseEntries depth steps slots clock amp j label).mp hk
  obtain ⟨μ, hμ, deleted, hsub, hbudget, hzero⟩ :=
    sourceStage_delete_heterogeneous_saved_supports rank chart bases (fun j => outer (depth j))
      (fun j => scaleCap (depth j)) (fun j => shiftCap (depth j)) rs ss ratio M U cap hsize
      (fun key hk => hbases key.1 (hr key hk).1)
      (fun key hk => sourceStage_actual_suffix_labels_bounded slots clock amp scaleCap shiftCap stepBound
        hcap hamp hclock hstep hscale hshift _ _ (hr key hk).2)
      (fun key hk => hratio key.1 (hr key hk).1)
      (fun key hk => hsparse key.1 (hs key hk).1 key.2 (hs key hk).2)
  refine ⟨μ, hμ, deleted, hsub, hbudget, ?_⟩
  intro x hx hd j hj label hlabel u hu hu'
  have hkey : (j, label) ∈ rs ∪ ss := by
    rcases Finset.mem_union.mp hj with hj | hj
    · exact Finset.mem_union.mpr (Or.inl
        ((mem_sourceStageSavedKeys ratioEntries depth steps slots clock amp j label).mpr ⟨hj, hlabel⟩))
    · exact Finset.mem_union.mpr (Or.inr
        ((mem_sourceStageSavedKeys sparseEntries depth steps slots clock amp j label).mpr ⟨hj, hlabel⟩))
  exact hzero x hx hd (j, label) hkey u hu hu'

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingActualBad. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Choose the multiplier first, then remove exactly the actual three classes of exclusions. -/

namespace Erdos269Proof

open scoped Classical

noncomputable def forcingGuardMultipliers (suffix : Finset SourceStageLongLabel) (μ : ℕ) : Finset ℤ :=
  suffix.image (fun label => label.scale μ)

theorem forcing_guard_multiplier_card (suffix : Finset SourceStageLongLabel) (μ : ℕ) :
    (forcingGuardMultipliers suffix μ).card ≤ suffix.card := Finset.card_image_le

structure ForcingActualGuardStage (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  guards : Finset (SourceChamberForm P)
  multipliers : ℕ → Finset ℤ
  timeRadius : ℝ
  phaseRadius : ℝ
  ownCap : ℝ
  amplifier : ℕ

structure ForcingOriginalArc (r : ℕ) (Clock : Type*) where
  row : Fin r
  free : {i : Fin r // i ≠ row}
  ret : MainRowReturn {i : Fin r // i ≠ row} Clock
  box : {i : Fin r // i ≠ row} → MainFilterAxis
  multiplier : ℤ
  eventOffset : ℤ
  longOffset : ℤ
  shortIndex : ℤ
  unused : ℤ

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

noncomputable def guardBadOn
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stage : ForcingActualGuardStage frame.time.toLinearMap.ker)
    (multiplier : ℕ) : Finset frame.lattice :=
  sourceChamberBadAtMultipliers tube.bases stage.guards (stage.multipliers multiplier)
    (fun x => frame.time x)
    (fun x => sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x)
    stage.timeRadius stage.phaseRadius stage.ownCap stage.amplifier

noncomputable def mainArcAt {Clock : Type*} (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (label : ForcingOriginalArc r Clock) (x : frame.lattice) : ℤ :=
  mainRowTerminalArc (fun i : {k : Fin r // k ≠ label.row} => period i) (period label.row) (own label.row)
    label.ret label.box label.free label.multiplier
    (frame.integralCoordinates x label.row + (label.eventOffset + label.longOffset -
      label.shortIndex + label.multiplier * label.unused))

noncomputable def mainBadOn {Clock : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ) (label : ForcingOriginalArc r Clock) : Finset frame.lattice :=
  tube.bases.filter (fun x => frame.mainArcAt period own label x ≠ 0)

theorem bad_count_for_selector
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (bad : Finset frame.lattice) {Y T w p ξ Cbad : ℝ}
    (hT : tube.T = T / 4) (hP : tube.P = w)
    (hbad : (bad.card : ℝ) ≤ Cbad * tube.nominalPopulation * Y ^ (-p + ξ)) :
    (bad.card : ℝ) ≤ (Cbad / 4) * (T * w ^ frame.phaseRank / frame.timePhaseCovolume) * Y ^ (-p + ξ) := by
  rw [tube.nominal_eq_tube_population, frame.forcing_tube_population tube.center tube.Tpos tube.Ppos, hT, hP] at hbad
  exact hbad.trans_eq (by ring)


theorem choose_actual_bad_on_final {I J K Clock : Type*}
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (stages : Finset I)
    (stage : I → ForcingActualGuardStage frame.time.toLinearMap.ker)
    (guardCoefficient : I → ℝ)
    (labels : ℕ → Finset K) (arc : ℕ → K → ForcingOriginalArc r Clock)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (rank : J → ℕ) (chart : (j : J) → SourceStageRawChart (integerColumnSpace frame.columns) (rank j))
    (outer : J → Set frame.lattice) (scaleCap shiftCap : J → ℤ)
    (ratioKeys sparseKeys : Finset (J × SourceStageLongLabel))
    (ratio : J → SourceStageLongLabel → ℚ) (M U : ℕ)
    {a θ ω γ Y p ξ σ cT cW CΔ Cd Co Clabels : ℝ}
    (hY : 1 ≤ Y) (hξ : 0 ≤ ξ) (hcT : 0 < cT) (hcW : 0 < cW) (hCΔ : 0 < CΔ) (hCo : 0 ≤ Co)
    (hT : cT * Y ^ (1 - θ) ≤ tube.T) (hP : cW * Y ^ (-a - ω) ≤ tube.P)
    (hΔ : frame.timePhaseCovolume ≤ CΔ * Y ^ γ)
    (hmainSaving : p + θ + (a + ω) * (frame.phaseRank : ℝ) + γ ≤ σ)
    (hsize : ratioKeys.card * (U + 1) < M)
    (hbases : ∀ key ∈ ratioKeys, (tube.bases : Set frame.lattice) ⊆ outer key.1)
    (hratioKey : ∀ key ∈ ratioKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hratio : ∀ key ∈ ratioKeys, ∀ w : SourceStageForecastWitness
      ((chart key.1).restrictBase (fun x : frame.lattice => (x : integerColumnSpace frame.columns)))
      (outer key.1) M U (scaleCap key.1) (shiftCap key.1),
      (w.short : ℚ) = ratio key.1 w.long * (w.μ : ℚ))
    (hsparseKey : ∀ key ∈ sparseKeys, key.2.bounded (scaleCap key.1) (shiftCap key.1))
    (hsparse : ∀ key ∈ sparseKeys, ∀ l m,
      sourceStageForecastDomain (Set.univ : Set Unit) M U (scaleCap key.1) (shiftCap key.1) () l m →
      ((sourceStageFixedLabelOccupied (integerColumnSpace frame.columns) (chart key.1) tube.bases l m).card : ℝ) <
        tube.nominalPopulation / Y ^ p)
    (hsparseLabels : ((sparseKeys.card * U : ℕ) : ℝ) ≤ Cd * Y ^ ξ)
    (hguardCoefficient : ∀ i ∈ stages, 0 ≤ guardCoefficient i)
    (hguard : ∀ multiplier ∈ Finset.Ico M (2 * M), ∀ i ∈ stages,
      ((frame.guardBadOn tube (stage i) multiplier).card : ℝ) ≤
        guardCoefficient i * Y ^ (-p) * tube.nominalPopulation)
    (hmainLabels : ∀ multiplier ∈ Finset.Ico M (2 * M), ((labels multiplier).card : ℝ) ≤ Clabels * Y ^ ξ)
    (hmain : ∀ multiplier ∈ Finset.Ico M (2 * M), ∀ j ∈ labels multiplier,
      ((frame.mainBadOn tube period own (arc multiplier j)).card : ℝ) ≤ Co * Y ^ (1 - σ)) :
    let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
    let Cbad := (∑ i ∈ stages, guardCoefficient i) + Cd + Clabels * (Co * CΔ / (cT * cW ^ frame.phaseRank))
    ∃ multiplier ∈ Finset.Ico M (2 * M), ∃ bad : Finset frame.lattice,
      bad ⊆ tube.bases ∧ (bad.card : ℝ) ≤ Cbad * N * Y ^ (-p + ξ) ∧
      ∀ x ∈ tube.bases, x ∉ bad →
        (∀ i ∈ stages, x ∉ frame.guardBadOn tube (stage i) multiplier) ∧
        (∀ key ∈ ratioKeys ∪ sparseKeys, ∀ u : ℤ, -(U : ℤ) ≤ u → u ≤ -1 →
          (chart key.1).count (x : integerColumnSpace frame.columns)
            (key.2.own u multiplier) (key.2.scale multiplier) = 0) ∧
        (∀ j ∈ labels multiplier, frame.mainArcAt period own (arc multiplier j) x = 0) := by
  classical
  dsimp only
  let N := tube.T * tube.P ^ frame.phaseRank / frame.timePhaseCovolume
  let G := frame.lattice
  let W := integerColumnSpace frame.columns
  let embed (x : G) : W := x
  let raw (j : J) := (chart j).restrictBase embed
  have hN : 0 < N := div_pos (mul_pos tube.Tpos (pow_pos tube.Ppos _)) frame.forcing_covolume_pos
  have hNominal : tube.nominalPopulation = N :=
    tube.nominal_eq_tube_population.trans (frame.forcing_tube_population tube.center tube.Tpos tube.Ppos)
  have hcap (key : J × SourceStageLongLabel) (hk : key ∈ sparseKeys)
      (multiplier : ℕ) (hmultiplier : multiplier ∈ Finset.Ico M (2 * M)) (u : ℤ)
      (hlo : -(U : ℤ) ≤ u) (hhi : u ≤ -1) :
      (sourceStageOccupancy tube.bases
        (fun x => (raw key.1).count x (key.2.own u multiplier) (key.2.scale multiplier))).card ≤ ⌊N / Y ^ p⌋₊ := by
    exact sourceStage_sparse_forecast_count_cap W (chart key.1) tube.bases (N / Y ^ p)
      (fun l m h => by rw [← hNominal]; exact hsparse key hk l m h)
      (hsparseKey key hk) hmultiplier hlo hhi
  let cap := ⌊N / Y ^ p⌋₊
  obtain ⟨multiplier, hmultiplier, deferred, hsub, hcard, hzero⟩ := sourceStage_delete_heterogeneous_saved_supports
    rank raw tube.bases outer scaleCap shiftCap ratioKeys sparseKeys ratio M U (fun _ => cap)
    hsize hbases hratioKey hratio hcap
  have hcard' : deferred.card ≤ (sparseKeys.card * U) * cap := by
    exact hcard.trans_eq (by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      ac_rfl)
  let guard := fun i => frame.guardBadOn tube (stage i) multiplier
  let original := fun j => frame.mainBadOn tube period own (arc multiplier j)
  let originals := (labels multiplier).biUnion original
  let bad := forcingActualBad stages guard deferred originals
  let Cmain := Co * CΔ / (cT * cW ^ frame.phaseRank)
  have hCmain : 0 ≤ Cmain := by dsimp only [Cmain]; positivity
  have hguard' (i : I) (hi : i ∈ stages) : ((guard i).card : ℝ) ≤ guardCoefficient i * Y ^ (-p) * N := by
    rw [← hNominal]
    exact hguard multiplier hmultiplier i hi
  have hdeferred := forcing_deferred_support_budget deferred _ (zero_lt_one.trans_le hY) hN.le hsparseLabels hcard'
  have hmain' (j : K) (hj : j ∈ labels multiplier) : ((original j).card : ℝ) ≤ Cmain * N * Y ^ (-p) :=
    (hmain multiplier hmultiplier j hj).trans (forcing_original_exclusion_bound_in_volume hY hcT hcW hCΔ hCo
      hT hP frame.forcing_covolume_pos hΔ hmainSaving)
  refine ⟨multiplier, hmultiplier, bad, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_forcingActualBad.mp hx with ⟨i, _, h⟩ | h | h
    · exact (mem_sourceChamberBadAtMultipliers.mp h).1
    · exact hsub h
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hj).1
  · have hunion := forcing_actual_bad_union_budget stages guard guardCoefficient deferred (labels multiplier) original
      (Y := Y) (N := N) (p := p) (ξ := ξ) (Co := Cmain)
      hY hN.le hξ hguardCoefficient hCmain hguard' hdeferred (hmainLabels multiplier hmultiplier) hmain'
    change (bad.card : ℝ) ≤ ((∑ i ∈ stages, guardCoefficient i) + Cd + Clabels * Cmain) * N * Y ^ (-p + ξ)
    dsimp only at hunion
    convert hunion using 1 <;>
      apply congrArg (fun points : Finset frame.lattice => (points.card : ℝ)) <;>
      ext x <;> simp only [bad, originals, mem_forcingActualBad, Finset.mem_biUnion]
  · intro x hx hbad
    have hd : x ∉ deferred := fun h => hbad (mem_forcingActualBad.mpr (Or.inr (Or.inl h)))
    refine ⟨fun i hi h => hbad (mem_forcingActualBad.mpr (Or.inl ⟨i, hi, h⟩)), ?_, ?_⟩
    · intro key hk u hlo hhi
      change (chart key.1).count (embed x) (key.2.own u multiplier) (key.2.scale multiplier) = 0
      rw [← (chart key.1).restrictBase_count embed x (key.2.own u multiplier) (key.2.scale multiplier)]
      exact hzero x hx hd key hk u hlo hhi
    · intro j hj
      by_contra hn
      have hmem : x ∈ original j := Finset.mem_filter.mpr ⟨hx, hn⟩
      exact hbad (mem_forcingActualBad.mpr (Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩))))

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module ForcingLiteralArcRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual left, central, and right terminal labels of a single marked clock word. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def forcingLiteralEvents {P : Finset ℕ} (left right : List (P × ℤ)) : Finset (P × ℤ) :=
  left.toFinset ∪ ((Finset.univ : Finset P).image fun p => (p,0)) ∪ right.toFinset

theorem mem_forcingLiteralEvents {P : Finset ℕ} (left right : List (P × ℤ)) (a : P × ℤ) :
    a ∈ forcingLiteralEvents left right ↔ a ∈ left ∨ a.2 = 0 ∨ a ∈ right := by
  have hc : a ∈ ((Finset.univ : Finset P).image fun p => (p,(0 : ℤ))) ↔ a.2 = 0 := by
    constructor
    · intro h
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      rfl
    · intro h
      exact Finset.mem_image.mpr ⟨a.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩
  simp only [forcingLiteralEvents, Finset.mem_union, List.mem_toFinset, hc, or_assoc]

theorem forcingLiteralEvents_card {P : Finset ℕ} (left right : List (P × ℤ)) :
    (forcingLiteralEvents left right).card ≤ left.length + P.card + right.length := by
  have hl := List.toFinset_card_le left
  have hr := List.toFinset_card_le right
  have hc : (((Finset.univ : Finset P).image fun p => (p,(0 : ℤ))).card) ≤ P.card := by
    exact Finset.card_image_le.trans_eq (by simp)
  unfold forcingLiteralEvents
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hl hc)) hr)

theorem forcingPacketTerms_length {G : Type*} [AddCommGroup G] (word : List G) :
    (forcingPacketTerms word).length = 2 ^ word.length := by
  induction word with
  | nil => simp [forcingPacketTerms]
  | cons x word ih =>
    simp only [forcingPacketTerms, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    omega

theorem forcingRosterActualTerms_length_le {Clock State : Type*} (own : Clock → ℤ)
    (terms : List (MainRosterTerm Clock State)) (D : ℕ)
    (hD : ∀ a ∈ terms, a.outerWord.length ≤ D) :
    (forcingRosterActualTerms own terms).length ≤ terms.length * 2 ^ D := by
  induction terms with
  | nil => simp [forcingRosterActualTerms]
  | cons a terms ih =>
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (hD a List.mem_cons_self)
    have ht := ih (fun b hb => hD b (List.mem_cons_of_mem _ hb))
    simp only [forcingRosterActualTerms, List.flatMap_cons, List.length_append, List.length_map,
      forcingPacketTerms_length, List.length_cons, Nat.add_mul, Nat.one_mul, List.length_map]
    change 2 ^ a.outerWord.length + (forcingRosterActualTerms own terms).length ≤ _
    omega

theorem sourceStageScaledClocks_length {ι G : Type*} [AddCommGroup G]
    (slots : ℕ → Finset ι) (clock : ℕ → ι → G) (amp : ℕ → ℤ) (steps : ℕ) (μ : ℤ) :
    (sourceStageScaledClocks slots clock amp steps μ).length =
      ∑ k ∈ Finset.range steps, (slots k).card := by
  induction steps generalizing μ with
  | zero => simp [sourceStageScaledClocks]
  | succ k ih =>
    simp [sourceStageScaledClocks, ih, Finset.sum_range_succ, add_comm]

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

abbrev LiteralRootTerm (a : P × ℤ) : Type :=
  ℤ × MainFundedChart (p.symm a.1) A Y γ ε bands × ℤ

abbrev LiteralArcKey : Type :=
  Σ a : P × ℤ, (ℤ × ℤ) × ℕ × LiteralRootTerm (p := p) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands) a

def literalRootTerms (a : P × ℤ) : List (LiteralRootTerm (p := p) (A := A) (Y := Y)
    (γ := γ) (ε := ε) (bands := bands) a) :=
  forcingRosterActualTerms (fun e => e (p.symm a.1)) (G.terms (p.symm a.1))

def literalArcKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ) :
    Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  events.sigma fun a =>
    (forcingPacketTerms (long.map (forcingOwnClock a.1))).toFinset ×ˢ
      (Finset.range (short a.1).natAbs ×ˢ
        ((G.literalRootTerms a).toFinset.filter (fun t => mainRowTerminal t.2.1.band)))

theorem mem_literalArcKeys (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (k : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    k ∈ G.literalArcKeys events long short ↔
      k.1 ∈ events ∧ k.2.1 ∈ forcingPacketTerms (long.map (forcingOwnClock k.1.1)) ∧
      k.2.2.1 < (short k.1.1).natAbs ∧
      k.2.2.2 ∈ G.literalRootTerms k.1 ∧ mainRowTerminal k.2.2.2.2.1.band := by
  simp only [literalArcKeys, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, List.mem_toFinset]

def literalArcFree (i : Fin r) (s : MainFundedChart i A Y γ ε bands) : MainComplement (Fin r) i :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  if h : mainRowTerminal s.band then Classical.choose ((G.returns_valid i s).2.2.2 h)
  else Classical.choose s.free

theorem literalArcFree_spec (i : Fin r) (s : MainFundedChart i A Y γ ε bands)
    (h :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowTerminal s.band) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    s.band (G.literalArcFree i s) = none ∧
    (∀ k, k ≠ G.literalArcFree i s → s.band k = some 0) ∧
    (G.returns i s).width = 4 * Y ^ (-b) ∧
    (G.returns i s).source (G.literalArcFree i s) = (G.returns i s).clock (G.literalArcFree i s) ∧
    ∀ k, k ≠ G.literalArcFree i s → (G.returns i s).source k = 0 := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  simpa only [literalArcFree, dif_pos h] using Classical.choose_spec ((G.returns_valid i s).2.2.2 h)

def literalReflection (i : Fin r) : ℤ := (G.physical.reversed.map fun a => G.clocks.get a i).sum

def literalArc (m : ℤ)
    (key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)) :
    ForcingOriginalArc r (Fin r → ℤ) :=
  let i := p.symm key.1.1
  let t := key.2.2.2
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  ⟨i,G.literalArcFree i t.2.1,G.returns i t.2.1,t.2.1.box,m,
    key.1.2,key.2.1.2,key.2.2.1,t.2.2 - G.literalReflection i⟩

theorem literalArcKeys_card (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (U : ℕ) (hU : ∀ a ∈ events, (short a.1).natAbs ≤ U) :
    (G.literalArcKeys events long short).card ≤
      events.card * (2 ^ long.length * U * (mainPrimeRosterBound r bands * 2 ^ G.clocks.length)) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  unfold literalArcKeys
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ a ∈ events,
        (2 ^ long.length * U * (mainPrimeRosterBound r bands * 2 ^ G.clocks.length)) := by
      apply Finset.sum_le_sum
      intro a ha
      simp only [Finset.card_product, Finset.card_range]
      have hlong := (List.toFinset_card_le (forcingPacketTerms (long.map (forcingOwnClock a.1)))).trans_eq
        (by rw [forcingPacketTerms_length, List.length_map])
      have hterm : ((G.literalRootTerms a).toFinset.filter (fun t => mainRowTerminal t.2.1.band)).card ≤
          mainPrimeRosterBound r bands * 2 ^ G.clocks.length := by
        have ht := G.term_bounds (p.symm a.1)
        have hb := forcingRosterActualTerms_length_le (fun e : Fin r → ℤ => e (p.symm a.1))
          (G.terms (p.symm a.1)) G.clocks.length (fun x hx => (ht.2.2 x hx).1)
        exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
          (hb.trans (Nat.mul_le_mul_right _ ht.1)))
      exact (Nat.mul_le_mul hlong (Nat.mul_le_mul (hU a ha) hterm)).trans_eq (by ac_rfl)
    _ = _ := by simp

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

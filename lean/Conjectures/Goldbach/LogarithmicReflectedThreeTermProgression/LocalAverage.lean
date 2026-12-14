import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs

/-! A common affine estimate for all windows. The coefficients of the two
signed terms are fixed before the local regularity threshold is chosen. -/

noncomputable section
namespace ShortAP.Roth
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {w f : ZMod q → ℝ}

private theorem P_bounds (hf : ∀ z, 0 ≤ f z ∧ f z ≤ w z) (z : ZMod q) :
    0 ≤ P f z ∧ P f z ≤ P w z := by
  constructor
  · exact expect_nonneg fun d _ => mul_nonneg (hf (z+d)).1 (hf (z-d)).1
  · exact expect_le_expect fun d _ =>
      mul_le_mul (hf (z+d)).2 (hf (z-d)).2 (hf _).1 ((hf _).1.trans (hf _).2)

private theorem T_bounds (hf : ∀ z, 0 ≤ f z ∧ f z ≤ w z) (z : ZMod q) :
    0 ≤ T f z ∧ T f z ≤ T w z := by
  have hw (x : ZMod q) := (hf x).1.trans (hf x).2
  constructor
  · exact expect_nonneg fun h _ => expect_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hf (z+h)).1 (hf (z+k)).1) (hf (z+h+k)).1
  · exact expect_le_expect fun h _ => expect_le_expect fun k _ =>
      mul_le_mul (mul_le_mul (hf (z+h)).2 (hf (z+k)).2 (hf _).1 (hw _))
        (hf (z+h+k)).2 (hf _).1 (mul_nonneg (hw _) (hw _))

theorem count_nonneg (hf : ∀ z, 0 ≤ f z) : 0 ≤ countAP f :=
  expect_nonneg fun z _ =>
    mul_nonneg (hf z) (P_bounds (w := f) (fun x => ⟨hf x, le_rfl⟩) z).1

private theorem signed_lower {U V : ZMod q → ℝ}
    (hw : ∀ z, 0 ≤ w z) (h : ∀ z, 0 ≤ U z ∧ U z ≤ V z) :
    -(2 + 2 * 𝔼 z, (V z - 1)^2) ≤ 𝔼 z, Δ w z * U z ^ 2 := by
  have he : (𝔼 z, -(2 + 2 * (V z - 1)^2)) ≤ 𝔼 z, Δ w z * U z ^ 2 := by
    apply expect_le_expect
    intro z _
    have ht := pow_le_pow_left₀ (h z).1 (h z).2 2
    unfold Δ
    nlinarith [mul_nonneg (hw z) (sq_nonneg (U z)), sq_nonneg (V z - 2)]
  simpa only [expect_neg_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect] using he

theorem signedP_lower (hf : ∀ z, 0 ≤ f z ∧ f z ≤ w z) :
    -(2 + 2 * errP w) ≤ signedP w f :=
  signed_lower (fun z => (hf z).1.trans (hf z).2) (P_bounds hf)

theorem signedT_lower (hf : ∀ z, 0 ≤ f z ∧ f z ≤ w z) :
    -(2 + 2 * errT w) ≤ signedT w f :=
  signed_lower (fun z => (hf z).1.trans (hf z).2) (T_bounds hf)

private theorem linear_le_square (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, a*x ≤ ε + b*x^2 := by
  refine ⟨a^2 / (4*ε) + 1, by positivity, fun x => ?_⟩
  have h : a*x ≤ ε + a^2 / (4*ε) * x^2 := by
    field_simp
    nlinarith [sq_nonneg (a*x - 2*ε)]
  linarith [sq_nonneg x]

/-- Uniform local bound from the model error and a dense count. -/
theorem good_penalty {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    ∃ σ l j : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 < l ∧ 0 < j ∧
      ∀ {x y a b e p t : ℝ}, 0 ≤ e → e^2 ≤ 3000*σ + 3*t →
        (b-a)^2 ≤ 38*σ + 36*Real.sqrt e + 4*p → |x-y| ≤ σ →
        v*y ≤ b + v*c/4 → v*x ≤ a + v*c/2 + l*p + j*t := by
  let δ := v*c/12
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L, hL, hL'⟩ := linear_le_square 1 hδ
  obtain ⟨K, hK, hK'⟩ := linear_le_square (36*L) (half_pos hδ)
  obtain ⟨J, hJ, hJ'⟩ := linear_le_square K (half_pos hδ)
  let D := v + 38*L + 3000*J
  have hD : 0 < D := by unfold D; positivity
  let σ := min 1 (δ/D)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ ≤ 1 := min_le_left _ _
  have hσ : D * σ ≤ δ := (le_div_iff₀' hD).mp (min_le_right _ _)
  refine ⟨σ, 4*L, 3*J, hs, hs', by positivity, by positivity, ?_⟩
  intro x y a b e p t he het hab hxy hb
  have hk := hK' (Real.sqrt e)
  rw [Real.sq_sqrt he] at hk
  have h1 : b - a ≤ δ + L * (38*σ + 36*Real.sqrt e + 4*p) := by
    have hx := hL' (b-a)
    rw [one_mul] at hx
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hL.le))
  have h2 : 36*L * Real.sqrt e ≤ δ + J*(3000*σ + 3*t) := by
    linarith only [hk, hJ' e, mul_le_mul_of_nonneg_left het hJ.le]
  have h3 := mul_le_mul_of_nonneg_left (le_of_abs_le hxy) hv.le
  unfold D at hσ
  unfold δ at hσ h1 h2
  linarith only [hb, hσ, h1, h2, h3]

/-- On the complementary windows the two signed terms can be negative.
Here the threshold failure pays for constants in their lower bounds. -/
theorem bad_penalty {c v l j τ : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hl : 0 < l) (hj : 0 < j) (hτ : 0 < τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {x a e r s u p t : ℝ},
      0 ≤ e → 0 ≤ r → 0 ≤ s → 0 ≤ u → τ ≤ e + u →
      x ≤ 2 + e → 0 ≤ a → -(2+2*r) ≤ p → -(2+2*s) ≤ t →
      v*x ≤ a + v*c/2 + l*p + j*t + B*(e+r+s+u) := by
  let D := 2*v + 2*l + 2*j
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D + D/τ, by positivity, ?_⟩
  intro x a e r s u p t he hr hs hu hbad hx ha hp ht
  have h1 : D ≤ (D/τ)*(e+r+s+u) := by
    have hw : τ ≤ e+r+s+u := by linarith
    simpa only [div_mul_cancel₀ D hτ.ne'] using
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D/τ)
  have h2 : v*e + 2*l*r + 2*j*s ≤ D*(e+r+s+u) := by
    have h3 : 2*l ≤ D := by unfold D; linarith
    have h4 : 2*j ≤ D := by unfold D; linarith
    have h5 : v ≤ D := by unfold D; linarith
    linarith only [mul_le_mul_of_nonneg_right h3 hr, mul_le_mul_of_nonneg_right h4 hs,
      mul_le_mul_of_nonneg_right h5 he, mul_nonneg hD.le hu]
  have h0 : D = 2*v + 2*l + 2*j := rfl
  linarith only [h0, h1, h2, ha, mul_pos hv hc, mul_le_mul_of_nonneg_left hp hl.le,
    mul_le_mul_of_nonneg_left ht hj.le, mul_le_mul_of_nonneg_left hx hv.le]


/-- Average the same affine inequality on all windows. This uses only upper
bounds for the two signed averages and never their mean absolute values. -/
theorem average_transfer {ι : Type*} {Ω : Finset ι}
    {x a e r s u p t : ι → ℝ} {c v l j B : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hl : 0 < l) (hj : 0 < j) (hB : 0 < B)
    (h : ∀ i ∈ Ω, v*x i ≤ a i + v*c/2 + l*p i + j*t i + B*(e i+r i+s i+u i))
    (hx : c ≤ 𝔼 i ∈ Ω, x i)
    (he : (𝔼 i ∈ Ω, e i) ≤ (v*c/4) / (l+j+4*B))
    (hr : (𝔼 i ∈ Ω, r i) ≤ (v*c/4) / (l+j+4*B))
    (hs : (𝔼 i ∈ Ω, s i) ≤ (v*c/4) / (l+j+4*B))
    (hu : (𝔼 i ∈ Ω, u i) ≤ (v*c/4) / (l+j+4*B))
    (hp : (𝔼 i ∈ Ω, p i) ≤ (v*c/4) / (l+j+4*B))
    (ht : (𝔼 i ∈ Ω, t i) ≤ (v*c/4) / (l+j+4*B)) :
    v*c/4 ≤ 𝔼 i ∈ Ω, a i := by
  have hΩ : Ω.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, expect_empty] at hx
    exact hc.not_ge hx
  have hmean := expect_le_expect h
  simp only [expect_add_distrib, ← mul_expect, expect_const hΩ] at hmean
  have htau : (l+j+4*B) * ((v*c/4)/(l+j+4*B)) = v*c/4 :=
    mul_div_cancel₀ _ (by positivity)
  have herr := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add he hr) hs) hu) hB.le
  linarith only [hmean, htau, herr, mul_le_mul_of_nonneg_left hp hl.le,
    mul_le_mul_of_nonneg_left ht hj.le, mul_le_mul_of_nonneg_left hx hv.le]

end ShortAP.Roth

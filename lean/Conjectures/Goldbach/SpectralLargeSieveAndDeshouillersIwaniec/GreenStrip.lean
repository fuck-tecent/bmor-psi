import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SeedCalc

/-!
# Green identity on the strip for the Poincare seed (Euclidean form)

Blueprint section 3.7; `soft_route/gap_and_operator.md`, Lemma 4.1 and Lemma 4.2.

For the seed `pE m s x y = y ^ s * e(m (x + i y))` with `m >= 1`, `Re s > 1`, and a test
function `v` on the strip `[0,1) x (0, infinity)` that is `C^1`, `1`-periodic in `x`, bounded,
with `y |grad v|` bounded (`StripData`), we prove

  `int (p_x conj v_x + p_y conj v_y) dx dy = int (Delta p) conj v dx dy / y^2`,

where `Delta p = -y^2 (p_xx + p_yy) = s (1 - s) p_s + 4 pi m s p_(s+1)` (Lemma 4.1, from
`SeedCalc.seed_identity`). Proof: Fubini; integration by parts in `x` on `[0,1]` (periodic
boundary terms cancel) and in `y` on `(0, infinity)` (boundary terms vanish since
`|p_y v| <= B (|s| y^(Re s - 1) + 2 pi m y^(Re s)) exp(-2 pi m y)`).
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace DISoft.SR

noncomputable section

/-- The seed in Euclidean coordinates. -/
def pE (m : ℕ) (s : ℂ) (x y : ℝ) : ℂ :=
  (y : ℂ) ^ s * Complex.exp (2 * Real.pi * Complex.I * m * ((x : ℂ) + y * Complex.I))

theorem pE_eq_seed (m : ℕ) (s : ℂ) (x y : ℝ) : pE m s x y = seed m s x y := rfl

theorem pE_hasDerivAt_x (m : ℕ) (s : ℂ) (x y : ℝ) (_hy : 0 < y) :
    HasDerivAt (fun x' => pE m s x' y) (2 * Real.pi * Complex.I * m * pE m s x y) x :=
  hasDerivAt_seed_x m s x y

theorem pE_hasDerivAt_y (m : ℕ) (s : ℂ) (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y' => pE m s x y') ((s / y - 2 * Real.pi * m) * pE m s x y) y :=
  hasDerivAt_seed_y m s x hy

theorem pE_hasDerivAt_xx (m : ℕ) (s : ℂ) (x y : ℝ) :
    HasDerivAt (fun x' => 2 * Real.pi * Complex.I * m * pE m s x' y)
      ((2 * Real.pi * Complex.I * m) ^ 2 * pE m s x y) x :=
  hasDerivAt_seed_xx m s x y

theorem pE_hasDerivAt_yy (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y' : ℝ => (s / y' - 2 * Real.pi * m) * pE m s x y')
      ((-s / (y : ℂ) ^ 2 + (s / y - 2 * Real.pi * m) ^ 2) * pE m s x y) y :=
  hasDerivAt_seed_yy m s x hy

theorem pE_add_one (m : ℕ) (s : ℂ) (x y : ℝ) : pE m s (x + 1) y = pE m s x y := by
  unfold pE
  have h : (2 * (Real.pi : ℂ) * Complex.I * m * (((x + 1 : ℝ) : ℂ) + y * Complex.I))
      = 2 * Real.pi * Complex.I * m * ((x : ℂ) + y * Complex.I) + (m * (2 * Real.pi * Complex.I)) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem norm_pE (m : ℕ) (s : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖pE m s x y‖ = y ^ s.re * Real.exp (-(2 * π * m * y)) :=
  norm_seed m s x hy

/-- Hypotheses on the test function `v` with first derivatives `vx`, `vy`. -/
structure StripData (v vx vy : ℝ → ℝ → ℂ) (B : ℝ) : Prop where
  per : ∀ x y, 0 < y → v (x + 1) y = v x y
  perx : ∀ x y, 0 < y → vx (x + 1) y = vx x y
  dx : ∀ x y, 0 < y → HasDerivAt (fun x' => v x' y) (vx x y) x
  dy : ∀ x y, 0 < y → HasDerivAt (fun y' => v x y') (vy x y) y
  cont : ContinuousOn (fun p : ℝ × ℝ => (v p.1 p.2, vx p.1 p.2, vy p.1 p.2)) {p | 0 < p.2}
  bd : ∀ x y, 0 < y → ‖v x y‖ ≤ B ∧ y * ‖vx x y‖ ≤ B ∧ y * ‖vy x y‖ ≤ B

/-! ### The integrands -/

def gsF1 (m : ℕ) (s : ℂ) (vx : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  2 * Real.pi * Complex.I * m * pE m s p.1 p.2 * conj (vx p.1 p.2)

def gsF2 (m : ℕ) (s : ℂ) (vy : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  (s / p.2 - 2 * Real.pi * m) * pE m s p.1 p.2 * conj (vy p.1 p.2)

def gsG1 (m : ℕ) (s : ℂ) (v : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  (2 * Real.pi * Complex.I * m) ^ 2 * pE m s p.1 p.2 * conj (v p.1 p.2)

def gsG2 (m : ℕ) (s : ℂ) (v : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  (-s / (p.2 : ℂ) ^ 2 + (s / p.2 - 2 * Real.pi * m) ^ 2) * pE m s p.1 p.2 * conj (v p.1 p.2)

def gsR (m : ℕ) (s : ℂ) (v : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p =>
  (s * (1 - s) * pE m s p.1 p.2 + 4 * Real.pi * m * s * pE m (s + 1) p.1 p.2)
    * conj (v p.1 p.2) / (p.2 : ℂ) ^ 2

/-- Dominating function `y^sigma exp(-2 pi m y) (y^-2 + y)`. -/
def gsDom (m : ℕ) (σ y : ℝ) : ℝ := y ^ σ * Real.exp (-(2 * π * m * y)) * ((y ^ 2)⁻¹ + y)

/-- Bound for the boundary term of the `y`-integration by parts. -/
def gsM (m : ℕ) (s : ℂ) (B y : ℝ) : ℝ :=
  B * (‖s‖ * (y ^ (s.re - 1) * Real.exp (-(2 * π * m * y)))
    + 2 * π * m * (y ^ s.re * Real.exp (-(2 * π * m * y))))

/-! ### Real-variable estimates -/

lemma integrableOn_rpow_exp {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => y ^ a * Real.exp (-(b * y))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha zero_lt_one hb
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma gs_two_pi_m_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 * π * (m : ℝ) :=
  mul_pos (by positivity) (Nat.cast_pos.2 hm)

lemma integrableOn_gsDom {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun y => gsDom m σ y) (Ioi 0) := by
  have hb := gs_two_pi_m_pos hm
  have h1 := integrableOn_rpow_exp (a := σ - 2) (by linarith) hb
  have h2 := integrableOn_rpow_exp (a := σ + 1) (by linarith) hb
  refine IntegrableOn.congr_fun (Integrable.add h1 h2) (fun y hy => ?_) measurableSet_Ioi
  have hy : 0 < y := hy
  simp only [Pi.add_apply, gsDom]
  rw [Real.rpow_sub hy, Real.rpow_add hy, Real.rpow_one, Real.rpow_two]
  field_simp

lemma W_ge_inv {y : ℝ} (hy : 0 < y) : y⁻¹ ≤ (y ^ 2)⁻¹ + y := by
  rcases le_total y 1 with h | h
  · have : y⁻¹ ≤ (y ^ 2)⁻¹ := by
      rw [inv_le_inv₀ hy (by positivity)]
      nlinarith
    linarith
  · have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have : 0 ≤ (y ^ 2)⁻¹ := by positivity
    linarith

lemma W_ge_one {y : ℝ} (hy : 0 < y) : 1 ≤ (y ^ 2)⁻¹ + y := by
  rcases le_total y 1 with h | h
  · have : 1 ≤ (y ^ 2)⁻¹ := by
      rw [one_le_inv₀ (by positivity)]
      nlinarith
    linarith
  · have : 0 ≤ (y ^ 2)⁻¹ := by positivity
    linarith

lemma W_ge_inv_sq {y : ℝ} (hy : 0 < y) : y⁻¹ ^ 2 ≤ (y ^ 2)⁻¹ + y := by
  rw [inv_pow]
  exact le_add_of_nonneg_right hy.le

lemma le_B_mul_inv {y a B : ℝ} (hy : 0 < y) (h : y * a ≤ B) : a ≤ B * y⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  linarith [mul_comm y a]

/-! ### Norms -/

lemma norm_c1 (m : ℕ) : ‖(2 * Real.pi * Complex.I * m : ℂ)‖ = 2 * π * m := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]
  simp [abs_of_pos Real.pi_pos]

lemma norm_two_pi_m (m : ℕ) : ‖(2 * Real.pi * m : ℂ)‖ = 2 * π * m := by
  have : (2 * Real.pi * m : ℂ) = ((2 * π * m : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma norm_cy (m : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖s / (y : ℂ) - 2 * Real.pi * m‖ ≤ ‖s‖ * y⁻¹ + 2 * π * m := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le, div_eq_mul_inv, norm_two_pi_m]

lemma norm_cyy (m : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    ‖-s / (y : ℂ) ^ 2 + (s / y - 2 * Real.pi * m) ^ 2‖
      ≤ ‖s‖ * y⁻¹ ^ 2 + (‖s‖ * y⁻¹ + 2 * π * m) ^ 2 := by
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le, inv_pow,
      div_eq_mul_inv]
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_cy m s hy) 2

lemma norm_triple {m : ℕ} {s : ℂ} {x y : ℝ} (hy : 0 < y) (c w : ℂ) :
    ‖c * pE m s x y * conj w‖ = ‖c‖ * (y ^ s.re * Real.exp (-(2 * π * m * y))) * ‖w‖ := by
  rw [norm_mul, norm_mul, norm_pE m s x hy, Complex.norm_conj]

lemma bound_aux {m : ℕ} {s : ℂ} {x y : ℝ} (hy : 0 < y) {c w : ℂ} {α β K : ℝ}
    (hc : ‖c‖ ≤ α) (hw : ‖w‖ ≤ β) (hK : α * β ≤ K * ((y ^ 2)⁻¹ + y)) :
    ‖c * pE m s x y * conj w‖ ≤ K * gsDom m s.re y := by
  rw [norm_triple hy]
  have hN : 0 ≤ y ^ s.re * Real.exp (-(2 * π * m * y)) := by positivity
  have hα : 0 ≤ α := (norm_nonneg _).trans hc
  calc ‖c‖ * (y ^ s.re * Real.exp (-(2 * π * m * y))) * ‖w‖
      ≤ α * (y ^ s.re * Real.exp (-(2 * π * m * y))) * β :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc hN) hw (norm_nonneg _) (mul_nonneg hα hN)
    _ = (α * β) * (y ^ s.re * Real.exp (-(2 * π * m * y))) := by ring
    _ ≤ (K * ((y ^ 2)⁻¹ + y)) * (y ^ s.re * Real.exp (-(2 * π * m * y))) :=
        mul_le_mul_of_nonneg_right hK hN
    _ = K * gsDom m s.re y := by unfold gsDom; ring

lemma norm_uv_le {m : ℕ} {s : ℂ} {x y B : ℝ} (hy : 0 < y) {w : ℂ} (hw : ‖w‖ ≤ B) :
    ‖(s / (y : ℂ) - 2 * Real.pi * m) * pE m s x y * conj w‖ ≤ gsM m s B y := by
  rw [norm_triple hy]
  have hN : 0 ≤ y ^ s.re * Real.exp (-(2 * π * m * y)) := by positivity
  have hα : 0 ≤ ‖s‖ * y⁻¹ + 2 * π * m := by positivity
  calc ‖s / (y : ℂ) - 2 * Real.pi * m‖ * (y ^ s.re * Real.exp (-(2 * π * m * y))) * ‖w‖
      ≤ (‖s‖ * y⁻¹ + 2 * π * m) * (y ^ s.re * Real.exp (-(2 * π * m * y))) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_right (norm_cy m s hy) hN) hw (norm_nonneg _)
          (mul_nonneg hα hN)
    _ = gsM m s B y := by
        unfold gsM
        rw [Real.rpow_sub_one hy.ne']
        ring

lemma tendsto_gsM_atTop {m : ℕ} (hm : 1 ≤ m) (s : ℂ) (B : ℝ) :
    Tendsto (gsM m s B) atTop (𝓝 0) := by
  have hb := gs_two_pi_m_pos hm
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re - 1) _ hb
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re _ hb
  simp only [neg_mul] at h1 h2
  have := ((h1.const_mul ‖s‖).add (h2.const_mul (2 * π * m))).const_mul B
  have e : B * (‖s‖ * 0 + 2 * π * m * 0) = 0 := by ring
  rw [e] at this
  exact this

lemma tendsto_gsM_zero (m : ℕ) {s : ℂ} (hs : 1 < s.re) (B : ℝ) :
    Tendsto (gsM m s B) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (gsM m s B) 0 := by
    have a1 := Real.continuousAt_rpow_const 0 (s.re - 1) (Or.inr (by linarith))
    have a2 := Real.continuousAt_rpow_const 0 s.re (Or.inr (by linarith))
    have e : ContinuousAt (fun y : ℝ => Real.exp (-(2 * π * m * y))) 0 := by fun_prop
    exact continuousAt_const.mul ((continuousAt_const.mul (a1.mul e)).add
      (continuousAt_const.mul (a2.mul e)))
  have h0 : gsM m s B 0 = 0 := by
    unfold gsM
    rw [Real.zero_rpow (sub_pos.2 hs).ne', Real.zero_rpow (by linarith : (0:ℝ) < s.re).ne']
    ring
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h0] at this

/-! ### Continuity -/

lemma continuousOn_pE (m : ℕ) (s : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => pE m s p.1 p.2) {p | 0 < p.2} := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  unfold pE
  apply ContinuousAt.mul
  · exact ContinuousAt.cpow (f := fun p : ℝ × ℝ => (p.2 : ℂ)) (g := fun _ => s) (by fun_prop)
      continuousAt_const (Complex.ofReal_mem_slitPlane.2 hp)
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * m * ((p.1 : ℂ) + p.2 * Complex.I))).continuousAt

lemma continuousOn_cy (m : ℕ) (s : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => s / (p.2 : ℂ) - 2 * Real.pi * m) {p | 0 < p.2} :=
  (continuousOn_const.div (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    fun p hp => Complex.ofReal_ne_zero.2 (show (0:ℝ) < p.2 from hp).ne').sub continuousOn_const

lemma continuousOn_cyy (m : ℕ) (s : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => -s / (p.2 : ℂ) ^ 2 + (s / p.2 - 2 * Real.pi * m) ^ 2)
      {p | 0 < p.2} :=
  (continuousOn_const.div ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.pow 2)
    fun p hp => pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (show (0:ℝ) < p.2 from hp).ne')).add
    ((continuousOn_cy m s).pow 2)

section strip
variable {v vx vy : ℝ → ℝ → ℂ} {B : ℝ}

lemma StripData.cv (hv : StripData v vx vy B) :
    ContinuousOn (fun p : ℝ × ℝ => conj (v p.1 p.2)) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn (continuous_fst.comp_continuousOn hv.cont)

lemma StripData.cvx (hv : StripData v vx vy B) :
    ContinuousOn (fun p : ℝ × ℝ => conj (vx p.1 p.2)) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn
    ((continuous_fst.comp continuous_snd).comp_continuousOn hv.cont)

lemma StripData.cvy (hv : StripData v vx vy B) :
    ContinuousOn (fun p : ℝ × ℝ => conj (vy p.1 p.2)) {p | 0 < p.2} :=
  Complex.continuous_conj.comp_continuousOn
    ((continuous_snd.comp continuous_snd).comp_continuousOn hv.cont)

lemma StripData.B_nonneg (hv : StripData v vx vy B) : 0 ≤ B :=
  (norm_nonneg _).trans (hv.bd 0 1 one_pos).1

/-! ### Integrability -/

lemma integrable_of_bound {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {f : ℝ × ℝ → ℂ}
    (hc : ContinuousOn f {p : ℝ × ℝ | 0 < p.2}) (K : ℝ)
    (hb : ∀ x y : ℝ, 0 < y → ‖f (x, y)‖ ≤ K * gsDom m s.re y) :
    IntegrableOn f (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ∧
      ∀ x : ℝ, IntegrableOn (fun y => f (x, y)) (Ioi 0) := by
  have hD : IntegrableOn (fun y => K * gsDom m s.re y) (Ioi 0) :=
    Integrable.const_mul (integrableOn_gsDom hm hs) K
  refine ⟨?_, fun x => ?_⟩
  · have hg : Integrable (fun z : ℝ × ℝ => (1:ℝ) * (K * gsDom m s.re z.2))
        ((volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) :=
      (integrable_const (1:ℝ)).mul_prod hD
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at hg
    refine Integrable.mono' hg ?_ ?_
    · exact (hc.mono (fun p hp => hp.2 : Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ) ⊆ {p : ℝ × ℝ | 0 < p.2})).aestronglyMeasurable
        (measurableSet_Ico.prod measurableSet_Ioi)
    · refine ae_restrict_of_forall_mem (measurableSet_Ico.prod measurableSet_Ioi) ?_
      rintro ⟨x, y⟩ ⟨-, hy⟩
      show ‖f (x, y)‖ ≤ 1 * (K * gsDom m s.re y)
      rw [one_mul]
      exact hb x y hy
  · refine Integrable.mono' hD ?_ ?_
    · exact (hc.comp (by fun_prop : Continuous fun y : ℝ => (x, y)).continuousOn
        fun y hy => hy).aestronglyMeasurable measurableSet_Ioi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => hb x y hy

lemma int_F1 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (hv : StripData v vx vy B) :
    IntegrableOn (gsF1 m s vx) (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ∧
      ∀ x : ℝ, IntegrableOn (fun y => gsF1 m s vx (x, y)) (Ioi 0) := by
  have hB := hv.B_nonneg
  refine integrable_of_bound hm hs ?_ (2 * π * m * B) ?_
  · unfold gsF1
    exact (continuousOn_const.mul (continuousOn_pE m s)).mul hv.cvx
  · intro x y hy
    simp only [gsF1]
    refine bound_aux hy (le_of_eq (norm_c1 m)) (le_B_mul_inv hy (hv.bd x y hy).2.1) ?_
    have h0 : 0 ≤ 2 * π * m * B := mul_nonneg (by positivity) hB
    nlinarith [mul_le_mul_of_nonneg_left (W_ge_inv hy) h0]

lemma int_F2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (hv : StripData v vx vy B) :
    IntegrableOn (gsF2 m s vy) (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ∧
      ∀ x : ℝ, IntegrableOn (fun y => gsF2 m s vy (x, y)) (Ioi 0) := by
  have hB := hv.B_nonneg
  refine integrable_of_bound hm hs ?_ (B * (‖s‖ + 2 * π * m)) ?_
  · unfold gsF2
    exact ((continuousOn_cy m s).mul (continuousOn_pE m s)).mul hv.cvy
  · intro x y hy
    simp only [gsF2]
    refine bound_aux hy (norm_cy m s hy) (le_B_mul_inv hy (hv.bd x y hy).2.2) ?_
    have h0 : 0 ≤ 2 * π * m * B := mul_nonneg (by positivity) hB
    have h1 : 0 ≤ B * ‖s‖ := mul_nonneg hB (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left (W_ge_inv hy) h0,
      mul_le_mul_of_nonneg_left (W_ge_inv_sq hy) h1]

lemma int_G1 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (hv : StripData v vx vy B) :
    IntegrableOn (gsG1 m s v) (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ∧
      ∀ x : ℝ, IntegrableOn (fun y => gsG1 m s v (x, y)) (Ioi 0) := by
  have hB := hv.B_nonneg
  refine integrable_of_bound hm hs ?_ ((2 * π * m) ^ 2 * B) ?_
  · unfold gsG1
    exact (continuousOn_const.mul (continuousOn_pE m s)).mul hv.cv
  · intro x y hy
    simp only [gsG1]
    have hc : ‖(2 * Real.pi * Complex.I * m : ℂ) ^ 2‖ ≤ (2 * π * m) ^ 2 := by
      rw [norm_pow, norm_c1]
    refine bound_aux hy hc (hv.bd x y hy).1 ?_
    have h0 : 0 ≤ (2 * π * m) ^ 2 * B := mul_nonneg (by positivity) hB
    nlinarith [mul_le_mul_of_nonneg_left (W_ge_one hy) h0]

lemma int_G2 {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (hv : StripData v vx vy B) :
    IntegrableOn (gsG2 m s v) (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) ∧
      ∀ x : ℝ, IntegrableOn (fun y => gsG2 m s v (x, y)) (Ioi 0) := by
  have hB := hv.B_nonneg
  refine integrable_of_bound hm hs ?_
    (B * (‖s‖ + ‖s‖ ^ 2 + 2 * (2 * π * m) * ‖s‖ + (2 * π * m) ^ 2)) ?_
  · unfold gsG2
    exact ((continuousOn_cyy m s).mul (continuousOn_pE m s)).mul hv.cv
  · intro x y hy
    simp only [gsG2]
    refine bound_aux hy (norm_cyy m s hy) (hv.bd x y hy).1 ?_
    have hS := norm_nonneg s
    have hpm : 0 ≤ 2 * π * (m : ℝ) := by positivity
    have a1 := mul_le_mul_of_nonneg_left (W_ge_inv_sq hy) (mul_nonneg hB hS)
    have a2 := mul_le_mul_of_nonneg_left (W_ge_inv_sq hy) (mul_nonneg hB (sq_nonneg ‖s‖))
    have a3 := mul_le_mul_of_nonneg_left (W_ge_inv hy)
      (mul_nonneg (mul_nonneg hB (mul_nonneg zero_le_two hpm)) hS)
    have a4 := mul_le_mul_of_nonneg_left (W_ge_one hy) (mul_nonneg hB (sq_nonneg (2 * π * (m : ℝ))))
    nlinarith [a1, a2, a3, a4]

/-! ### Integration by parts in each variable -/

lemma ibp_x {m : ℕ} {s : ℂ} (hv : StripData v vx vy B) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ico (0:ℝ) 1, gsF1 m s vx (x, y) = -∫ x in Ico (0:ℝ) 1, gsG1 m s v (x, y) := by
  have c1 : Continuous fun x : ℝ => (2 * Real.pi * Complex.I * m) ^ 2 * pE m s x y :=
    continuous_const.mul
      (continuous_iff_continuousAt.2 fun x => (pE_hasDerivAt_x m s x y hy).continuousAt)
  have c2 : Continuous fun x : ℝ => conj (vx x y) :=
    Complex.continuous_conj.comp
      (((continuous_fst.comp continuous_snd).comp_continuousOn hv.cont).comp_continuous
        (by fun_prop : Continuous fun x : ℝ => (x, y)) fun _ => hy)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x => 2 * Real.pi * Complex.I * m * pE m s x y)
    (u' := fun x => (2 * Real.pi * Complex.I * m) ^ 2 * pE m s x y)
    (v := fun x => conj (v x y)) (v' := fun x => conj (vx x y))
    (fun x _ => pE_hasDerivAt_xx m s x y) (fun x _ => (hv.dx x y hy).star)
    (c1.intervalIntegrable 0 1) (c2.intervalIntegrable 0 1)
  have hper : 2 * Real.pi * Complex.I * m * pE m s 1 y * conj (v 1 y)
      - 2 * Real.pi * Complex.I * m * pE m s 0 y * conj (v 0 y) = 0 := by
    have h1 := pE_add_one m s 0 y
    have h2 := hv.per 0 y hy
    rw [zero_add] at h1 h2
    rw [h1, h2, sub_self]
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  beta_reduce at h
  rw [hper, zero_sub] at h
  exact h

lemma ibp_y {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (hv : StripData v vx vy B) (x : ℝ)
    (hF : IntegrableOn (fun y => gsF2 m s vy (x, y)) (Ioi 0))
    (hG : IntegrableOn (fun y => gsG2 m s v (x, y)) (Ioi 0)) :
    ∫ y in Ioi (0:ℝ), gsF2 m s vy (x, y) = -∫ y in Ioi (0:ℝ), gsG2 m s v (x, y) := by
  have hl0 : Tendsto (fun y : ℝ => (s / y - 2 * Real.pi * m) * pE m s x y * conj (v x y))
      (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun y hy => norm_uv_le hy (hv.bd x y hy).1)
      (tendsto_gsM_zero m hs B)
  have hl1 : Tendsto (fun y : ℝ => (s / y - 2 * Real.pi * m) * pE m s x y * conj (v x y))
      atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun y hy => norm_uv_le hy (hv.bd x y hy).1)
      (tendsto_gsM_atTop hm s B)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun y : ℝ => (s / y - 2 * Real.pi * m) * pE m s x y)
    (u' := fun y : ℝ => (-s / (y : ℂ) ^ 2 + (s / y - 2 * Real.pi * m) ^ 2) * pE m s x y)
    (v := fun y => conj (v x y)) (v' := fun y => conj (vy x y))
    (fun y hy => pE_hasDerivAt_yy m s x hy) (fun y hy => (hv.dy x y hy).star) hF hG hl0 hl1
  rw [sub_zero, zero_sub] at h
  exact h

/-- Lemma 4.1 inserted: the right-hand integrand is `-(p_xx + p_yy) conj v`. -/
lemma gsR_eq (m : ℕ) (s : ℂ) (v : ℝ → ℝ → ℂ) {x y : ℝ} (hy : 0 < y) :
    gsR m s v (x, y) = -(gsG1 m s v (x, y) + gsG2 m s v (x, y)) := by
  have h : s * (1 - s) * pE m s x y + 4 * Real.pi * m * s * pE m (s + 1) x y
      = -(y : ℂ) ^ 2 * ((2 * Real.pi * Complex.I * m) ^ 2 * pE m s x y
        + (-s / (y : ℂ) ^ 2 + (s / y - 2 * Real.pi * m) ^ 2) * pE m s x y) :=
    (seed_identity m s x hy).symm
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  simp only [gsR, gsG1, gsG2]
  rw [h]
  field_simp

/-! ### Main statements -/

theorem green_strip_integrable {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re)
    {v vx vy : ℝ → ℝ → ℂ} {B : ℝ} (hv : StripData v vx vy B) :
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ =>
        2 * Real.pi * Complex.I * m * pE m s p.1 p.2 * conj (vx p.1 p.2)
        + (s / p.2 - 2 * Real.pi * m) * pE m s p.1 p.2 * conj (vy p.1 p.2))
      (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0) ∧
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ =>
        (s * (1 - s) * pE m s p.1 p.2 + 4 * Real.pi * m * s * pE m (s + 1) p.1 p.2)
          * conj (v p.1 p.2) / (p.2 : ℂ) ^ 2)
      (Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0) := by
  refine ⟨Integrable.add (int_F1 hm hs hv).1 (int_F2 hm hs hv).1, ?_⟩
  have hG := Integrable.neg (Integrable.add (int_G1 hm hs hv).1 (int_G2 hm hs hv).1)
  refine IntegrableOn.congr_fun hG (fun p hp => ?_) (measurableSet_Ico.prod measurableSet_Ioi)
  obtain ⟨x, y⟩ := p
  exact (gsR_eq m s v (x := x) (y := y) hp.2).symm

/-- Lemma 4.2 with Lemma 4.1 inserted. -/
theorem green_strip {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re)
    {v vx vy : ℝ → ℝ → ℂ} {B : ℝ} (hv : StripData v vx vy B) :
    ∫ p in Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0,
        (2 * Real.pi * Complex.I * m * pE m s p.1 p.2 * conj (vx p.1 p.2)
          + (s / p.2 - 2 * Real.pi * m) * pE m s p.1 p.2 * conj (vy p.1 p.2))
      = ∫ p in Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi 0,
        (s * (1 - s) * pE m s p.1 p.2 + 4 * Real.pi * m * s * pE m (s + 1) p.1 p.2)
          * conj (v p.1 p.2) / (p.2 : ℂ) ^ 2 := by
  obtain ⟨iF1, -⟩ := int_F1 hm hs hv
  obtain ⟨iF2, iF2x⟩ := int_F2 hm hs hv
  obtain ⟨iG1, -⟩ := int_G1 hm hs hv
  obtain ⟨iG2, iG2x⟩ := int_G2 hm hs hv
  have fub : ∀ f : ℝ × ℝ → ℂ, IntegrableOn f (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) →
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), f p = ∫ x in Ico (0:ℝ) 1, ∫ y in Ioi (0:ℝ), f (x, y) := by
    intro f hf
    rw [Measure.volume_eq_prod ℝ ℝ] at hf ⊢
    exact setIntegral_prod f hf
  have sw : ∀ f : ℝ × ℝ → ℂ, IntegrableOn f (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) →
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), f p = ∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, f (x, y) := by
    intro f hf
    rw [fub f hf]
    apply integral_integral_swap (f := fun x y => f (x, y))
    rw [Measure.volume_eq_prod ℝ ℝ, IntegrableOn, ← Measure.prod_restrict] at hf
    exact hf
  have e1 : ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsF1 m s vx p
      = -∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsG1 m s v p := by
    rw [sw _ iF1, sw _ iG1, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => ibp_x hv hy
  have e2 : ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsF2 m s vy p
      = -∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsG2 m s v p := by
    rw [fub _ iF2, fub _ iG2, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ico fun x _ => ibp_y hm hs hv x (iF2x x) (iG2x x)
  have e3 : ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsR m s v p
      = -((∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsG1 m s v p)
        + ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsG2 m s v p) := by
    rw [← integral_add iG1 iG2, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) fun p hp => ?_
    obtain ⟨x, y⟩ := p
    exact gsR_eq m s v (x := x) (y := y) hp.2
  show ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), (gsF1 m s vx p + gsF2 m s vy p)
    = ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), gsR m s v p
  rw [integral_add iF1 iF2, e1, e2, e3]
  ring

end strip

end

end DISoft.SR

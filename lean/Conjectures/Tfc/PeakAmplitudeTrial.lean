import Mathlib
import Conjectures.Tfc.Tf000.ConstraintConsequences

open MeasureTheory Metric Set TfcTf000
noncomputable section
namespace PeakAmplitude

abbrev V := Space 3
def B := ball (0 : V) 1
def ω := volume.real B
def k := rieszConstant 3 1
def a : ℝ := 3 / 2
abbrev pars (q : ℝ) : Parameters := ⟨3, 1, 6, q⟩
def w : Profile 3 := B.indicator (fun _ => a)
def c (q : ℝ) := a ^ 2 / 2 + a ^ q / q
lemma ha : 0 < a := by norm_num [a]
lemma hω : 0 < ω := by
  unfold ω B
  exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
lemma hk : 0 < k := by
  unfold k rieszConstant
  exact div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by norm_num)))

lemma adm (q : ℝ) : AdmissibleFunction (pars q) w := by
  unfold AdmissibleFunction lebesgue
  constructor <;> exact memLp_indicator_const _
    (show MeasurableSet B from measurableSet_ball).nullMeasurableSet a
    (Or.inr measure_ball_lt_top.ne)

lemma habs (r : ℝ) (hr : 0 < r) (x : V) :
    absPow r w x = B.indicator (fun _ => a ^ r) x := by
  by_cases h : x ∈ B
  · simp [absPow, w, h, abs_of_pos ha]
  · simp [absPow, w, h, Real.zero_rpow hr.ne']

lemma mass : massL2 w = ω * a ^ 2 := by
  have e (x : V) : |w x| ^ 2 = B.indicator (fun _ => a ^ 2) x := by
    simpa only [absPow, Real.rpow_two] using habs 2 (by norm_num) x
  unfold massL2 lebesgue
  rw [funext e, integral_indicator (show MeasurableSet B from measurableSet_ball),
    setIntegral_const, smul_eq_mul]
  rfl

lemma nz : NonzeroAE w := by
  intro he
  have hz : massL2 w = 0 := by
    unfold massL2
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [he] with x hx
      simp [hx]), integral_zero]
  rw [mass] at hz
  exact (mul_pos hω (pow_pos ha 2)).ne' hz

lemma cost (q : ℝ) (hq : 0 < q) : localEnergy (pars q) w = ω * c q := by
  have hq' : localLq q w = ω * a ^ q := by
    unfold localLq lebesgue
    rw [funext (habs q hq), integral_indicator (show MeasurableSet B from measurableSet_ball),
      setIntegral_const, smul_eq_mul]
    rfl
  change massL2 w / 2 + localLq q w / q = _
  rw [mass, hq', c]
  ring

lemma kernel (z : V) : rieszKernel 3 1 z = k * ‖z‖ ^ (-2 : ℝ) := by
  by_cases h : z = 0
  · simp [h, rieszKernel, rieszKernelWithOrigin, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · norm_num [rieszKernel, rieszKernelWithOrigin, k, h]

lemma trialIntegral (f : V → ℝ) :
    (∫ x, f x * absPow 6 w x ∂lebesgue 3) = (∫ x in B, f x) * a ^ 6 := by
  have h (x : V) : f x * absPow 6 w x = B.indicator (fun y => f y * a ^ 6) x := by
    rw [habs 6 (by norm_num)]
    have ha6 : a ^ (6 : ℝ) = a ^ (6 : ℕ) := by norm_cast
    by_cases hx : x ∈ B <;> simp [hx, ha6]
  rw [funext h, lebesgue, integral_indicator (show MeasurableSet B from measurableSet_ball),
    integral_mul_const]

def I := ∫ x in B, ∫ y in B, ‖x-y‖ ^ (-2 : ℝ)
lemma trial (q : ℝ) (he : I = 9 / 4 * ω ^ 2) :
    interaction (pars q) w = k * (9 / 4) * ω ^ 2 * a ^ 12 := by
  have hp (x : V) : potential (pars q) w x =
      (k * ∫ y in B, ‖x-y‖ ^ (-2 : ℝ)) * a ^ 6 := by
    change (∫ y, rieszKernel 3 1 (x-y) * absPow 6 w y ∂lebesgue 3) = _
    rw [trialIntegral (fun y => rieszKernel 3 1 (x-y))]
    simp_rw [kernel]
    rw [integral_const_mul]
  change (∫ x, potential (pars q) w x * absPow 6 w x ∂lebesgue 3) = _
  rw [trialIntegral, funext hp, integral_mul_const, integral_const_mul]
  change k * I * a ^ 6 * a ^ 6 = _
  rw [he]
  ring

lemma cBound (q : ℝ) (hl : 999 / 100 ≤ q) (hu : q ≤ 10) : 0 < c q ∧ c q < 7 := by
  have hq : 0 < q := by linarith
  have he := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ a by norm_num [a]) hu
  have hp : a ^ (10 : ℝ) = a ^ (10 : ℕ) := by norm_cast
  rw [hp] at he
  unfold c
  refine ⟨add_pos (by have := ha; positivity) (div_pos (Real.rpow_pos_of_pos ha _) hq), ?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hq]
  unfold a at *
  linarith

lemma scalar (r b d : ℝ) (hr : 0 < r) (hb : 0 < b) (hd : 0 < d) (h : d < 7) :
    r ^ 3 * b ^ 2 * (36 * Restoration.restoredEnergy 3 1 6 (b * d)
      (r * (9 / 4) * b ^ 2 * a ^ 12)) <
      (63 : ℝ) ^ 4 / ((9 / 4) ^ 3 * a ^ 36) := by
  have hp : (3 : ℝ) / 1 = ((3 : ℕ) : ℝ) := by norm_num
  have eq : r ^ 3 * b ^ 2 * (36 * Restoration.restoredEnergy 3 1 6 (b * d)
      (r * (9 / 4) * b ^ 2 * a ^ 12)) = 576 * d ^ 4 / a ^ 36 := by
    unfold Restoration.restoredEnergy Restoration.restoringRatio
    rw [hp, Real.rpow_natCast]
    have := ha
    field_simp
    ring
  rw [eq]
  have he : (63 : ℝ) ^ 4 / ((9 / 4) ^ 3 * a ^ 36) = 576 * 7 ^ 4 / a ^ 36 := by
    norm_num [a]
  rw [he]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h hd.le (by decide : (4:ℕ) ≠ 0)) (by norm_num)) (pow_pos ha _)

set_option maxHeartbeats 840000 in
lemma bound (he : I = 9 / 4 * ω ^ 2) (q : ℝ) (u : Profile 3)
    (hl : 999/100 ≤ q) (hu : q ≤ 10) (hg : IsGroundState (pars q) u) :
    k ^ 3 * ω ^ 2 * localLq q u < (63 : ℝ) ^ 4 / ((9 / 4) ^ 3 * a ^ 36) := by
  have hp := hg.1
  have hs := hg.2.1
  have hc := hg.2.2.1
  have hq : 0 < q := by linarith
  have em := hc.energy_eq_local hp
  have cb := hc.cost_balance
  have nh := hs.nehari hp
  have mn : 0 ≤ massL2 u := integral_nonneg (fun _ => sq_nonneg _)
  have l : localLq q u ≤ 36 * energy (pars q) u := by
    norm_num only [pars, Nat.cast_ofNat] at cb nh em
    linarith only [cb, nh, mn, em]
  obtain ⟨hd, h7⟩ := cBound q hl hu
  have ht := ground_le_restored_energy hg w (adm q) nz
    (by rw [cost q hq]; exact mul_pos hω hd) (by
      rw [trial q he]
      exact mul_pos (mul_pos (mul_pos hk (by norm_num)) (pow_pos hω 2)) (pow_pos ha 12))
  rw [cost q hq, trial q he] at ht
  apply lt_of_le_of_lt _ (scalar k ω (c q) hk hω hd h7)
  norm_num only [pars, Nat.cast_ofNat] at ht
  exact mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
    (mul_nonneg (pow_pos hk 3).le (sq_nonneg _))

end PeakAmplitude
end

set_option maxHeartbeats 1250000 in
theorem Conjectures.Tfc.PeakAmplitudeTrial : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    let X := EuclideanSpace ℝ (Fin 3);
    let B := Metric.ball (0:X) 1;
    let ω := (MeasureTheory.volume B).toReal;
    let k := Real.Gamma (((3:ℝ)-1)/2) /
      (Real.pi^((3:ℝ)/2) * (2:ℝ)^(1:ℝ) * Real.Gamma ((1:ℝ)/2));
    ((∫ x in B, ∫ y in B, ‖x-y‖^((-2):ℝ) ∂MeasureTheory.volume ∂MeasureTheory.volume)
      = (9:ℝ)/4 * ω^2) →
    ∀ (q : ℝ) (u : X → ℝ), 999/100 ≤ q → q ≤ 10 → target 3 1 6 q u →
      k^3 * ω^2 * (∫ x : X, |u x|^q) < (63:ℝ)^4 / (((9:ℝ)/4)^3 * ((3:ℝ)/2)^36)) := by
  dsimp only
  intro he q u hl hu h
  apply PeakAmplitude.bound he q u hl hu
  have hp : (PeakAmplitude.pars q).IsAdmissible := by
    norm_num [Parameters.IsAdmissible, PeakAmplitude.pars]
    linarith
  refine ⟨hp, ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, h.1.2.2.1, h.2.2.1⟩,
    ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1, ?_⟩, ?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact h.1.2.2.2
  · intro v hv
    have hz := hv.2.2
    rw [pohozaev_eq_localEnergy] at hz
    exact h.2.2.2 v ⟨hv.1.1, hv.1.2, hv.2.1, hz⟩

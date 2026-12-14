import Conjectures.Tfc.Tf000
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original variational moment consumer at the alpha-to-N endpoint

Claim TfcTf000-F028, first exact consumer of E0a/E0c/E0d in the complete audited
alphaN-profile-uniqueness source. The class is the original IsGroundState and
the moments are the actual original Lebesgue integrals. The normalized profile
is literally u(R x)/L with the original exact jump amplitude L.

This file proves no profile convergence, uniform potential estimate,
nondegeneracy, near-endpoint uniqueness, source existence, or alpha-to-zero
logarithmic-model theorem. Its indexed-family conclusion is universal over
every actual ground-state choice and every positive spatial radius, not a
selected local variational branch.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.Endpoint

def nearNParameters (N : ℕ) (p q delta : ℝ) : Parameters :=
  ⟨N, (N : ℝ) - delta, p, q⟩

/-- The fixed initial majorant retained when later source estimates shrink
their actual endpoint neighborhood. -/
def deltaMajorant (N : ℕ) (p q : ℝ) : ℝ :=
  (N : ℝ) * (q - p) / (2 * q)

def eta (N : ℕ) (p q delta : ℝ) : ℝ :=
  p * (q - 2) * delta /
    ((p - 2) * (2 * (N : ℝ) * (q - p) - q * delta))

/-- One finite parameter-only coefficient; sharpness is not needed. -/
def etaCoefficient (N : ℕ) (p q : ℝ) : ℝ :=
  p * (q - 2) / ((p - 2) * (N : ℝ) * (q - p))

def normalizedProfile {N : ℕ} (R L : ℝ) (u : Profile N) : Profile N :=
  fun x => u (R • x) / L

theorem deltaMajorant_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 < deltaMajorant N p q := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q := by linarith
  exact div_pos (mul_pos hNr (sub_pos.mpr hpq)) (mul_pos two_pos hq)

theorem deltaMajorant_lt_half {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : deltaMajorant N p q < (N : ℝ) / 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q := by linarith
  have hNp : 0 < (N : ℝ) * p := mul_pos hNr (by linarith)
  unfold deltaMajorant
  apply (div_lt_iff₀ (mul_pos two_pos hq)).mpr
  nlinarith only [hNp]

theorem nearN_denominator_bound {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : delta ≤ deltaMajorant N p q) :
    (3 / 2 : ℝ) * (N : ℝ) * (q - p) ≤
      2 * (N : ℝ) * (q - p) - q * delta := by
  have hq : 0 < q := by linarith
  have hmajor : delta * (2 * q) ≤ (N : ℝ) * (q - p) :=
    (le_div_iff₀ (mul_pos two_pos hq)).mp hdelta
  nlinarith only [hmajor]

theorem nearN_denominator_pos {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : delta ≤ deltaMajorant N p q) :
    0 < 2 * (N : ℝ) * (q - p) - q * delta := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hNr) (sub_pos.mpr hpq))
    (nearN_denominator_bound hN hp hpq hdelta)

/-- E0a: the fixed entrance interval lies inside the original parameter domain. -/
theorem nearNParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) :
    (nearNParameters N p q delta).IsAdmissible := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdN : delta < (N : ℝ) / 2 :=
    hmajor.trans_lt (deltaMajorant_lt_half hN hp hpq)
  have ha : 0 < (N : ℝ) - delta := by linarith
  have hNa : 0 < (N : ℝ) + ((N : ℝ) - delta) := add_pos hNr ha
  have hNp : 0 < (N : ℝ) * (p - 2) := mul_pos hNr (sub_pos.mpr hp)
  have hden := nearN_denominator_pos hN hp hpq hmajor
  change 1 ≤ N ∧ 0 < (N : ℝ) - delta ∧ (N : ℝ) - delta < (N : ℝ) ∧
    ((N : ℝ) + ((N : ℝ) - delta)) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + ((N : ℝ) - delta)) < q
  refine ⟨hN, ha, by linarith, ?_, ?_⟩
  · apply (div_lt_iff₀ hNr).mpr
    nlinarith only [hNp, hdelta]
  · apply (div_lt_iff₀ hNa).mpr
    nlinarith only [hden]

/-- Actual Nehari and own-P identities, before dividing by positive moments. -/
theorem ground_moment_balance {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) *
        localLq params.q u =
      params.q * ((params.N : ℝ) * params.p - ((params.N : ℝ) + params.alpha)) * massL2 u := by
  have hP := hu.isPohozaevCompetitor.2.2
  rw [pohozaev, hu.isSolution.nehari hu.isAdmissible] at hP
  field_simp [hu.isAdmissible.p_pos.ne', hu.isAdmissible.q_pos.ne'] at hP
  nlinarith only [hP]

theorem ground_moment_denominator_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    0 < params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p := by
  have h := (div_lt_iff₀ hu.isAdmissible.N_add_alpha_pos).mp hu.isAdmissible.2.2.2.2
  nlinarith only [h]

/-- E0c for every original ground state; no radiality or local-branch premise. -/
theorem ground_moment_ratio {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    localLq params.q u / massL2 u =
      params.q * ((params.N : ℝ) * params.p - ((params.N : ℝ) + params.alpha)) /
        (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) := by
  have hA : 0 < massL2 u := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hD := ground_moment_denominator_pos hu
  have hbalance := ground_moment_balance hu
  apply (div_eq_div_iff hA.ne' hD.ne').2
  simpa only [mul_comm] using hbalance

theorem normalizedProfile_eq_scaled_dilate {N : ℕ} (R L : ℝ) (u : Profile N) :
    normalizedProfile R L u = fun x => L⁻¹ * dilate R⁻¹ u x := by
  funext x
  simp only [normalizedProfile, dilate, inv_inv, div_eq_mul_inv, mul_comm]

theorem normalizedProfile_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    AdmissibleFunction params (normalizedProfile R L u) := by
  rw [normalizedProfile_eq_scaled_dilate]
  have hd := hu.dilate (inv_pos.mpr hR)
  exact ⟨hd.1.const_mul L⁻¹, hd.2.const_mul L⁻¹⟩

private theorem massL2_const_mul {N : ℕ} (c : ℝ) (u : Profile N) :
    massL2 (fun x => c * u x) = c ^ 2 * massL2 u := by
  unfold massL2
  simp_rw [abs_mul, mul_pow, sq_abs]
  exact integral_const_mul _ _

private theorem localLq_const_mul {N : ℕ} {c : ℝ} (hc : 0 < c) (q : ℝ) (u : Profile N) :
    localLq q (fun x => c * u x) = c ^ q * localLq q u := by
  unfold localLq absPow
  simp_rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  exact integral_const_mul _ _

theorem normalizedProfile_massL2 {N : ℕ} (u : Profile N) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    massL2 (normalizedProfile R L u) = L⁻¹ ^ 2 * (R⁻¹ ^ N * massL2 u) := by
  rw [normalizedProfile_eq_scaled_dilate, massL2_const_mul,
    massL2_dilate u (inv_pos.mpr hR)]

theorem normalizedProfile_localLq {N : ℕ} (q : ℝ) (u : Profile N) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) :
    localLq q (normalizedProfile R L u) = L⁻¹ ^ q * (R⁻¹ ^ N * localLq q u) := by
  rw [normalizedProfile_eq_scaled_dilate, localLq_const_mul (inv_pos.mpr hL),
    localLq_dilate q u (inv_pos.mpr hR)]

theorem normalizedProfile_moment_ratio {N : ℕ} {u : Profile N} (hA : 0 < massL2 u)
    (q : ℝ) {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    localLq q (normalizedProfile R L u) / massL2 (normalizedProfile R L u) =
      (localLq q u / massL2 u) / L ^ (q - 2) := by
  rw [normalizedProfile_massL2 u hR L, normalizedProfile_localLq q u hR hL,
    Real.inv_rpow hL.le q, Real.rpow_sub hL q 2, Real.rpow_two]
  field_simp [hA.ne', hL.ne', pow_ne_zero N (inv_ne_zero hR.ne'),
    (Real.rpow_pos_of_pos hL q).ne'] <;> ring

theorem jumpValue_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < BoundaryScalar.jumpValue p q := by
  unfold BoundaryScalar.jumpValue
  have hq : 0 < q := by linarith
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos hq (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpq))) _

theorem jumpValue_power {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    (BoundaryScalar.jumpValue p q) ^ (q - 2) = q * (p - 2) / (2 * (q - p)) := by
  have hq : 0 < q := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) :=
    div_pos (mul_pos hq (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpq))
  unfold BoundaryScalar.jumpValue
  rw [one_div, Real.rpow_inv_rpow hbase.le hq2]

/-- E0d: the original moments and the literal u(R x)/L normalization give the
same parameter-only saturation ratio for every original ground state. -/
theorem normalized_ground_moment_ratio {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) {R : ℝ} (hR : 0 < R) :
    localLq q (normalizedProfile R (BoundaryScalar.jumpValue p q) u) /
        massL2 (normalizedProfile R (BoundaryScalar.jumpValue p q) u) =
      1 + eta N p q delta := by
  have hA : 0 < massL2 u := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hratio : localLq q u / massL2 u =
      q * ((N : ℝ) * p - ((N : ℝ) + ((N : ℝ) - delta))) /
        (q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p) := by
    simpa only [nearNParameters] using ground_moment_ratio hu
  rw [normalizedProfile_moment_ratio hA q hR (jumpValue_pos hp hpq),
    hratio, jumpValue_power hp hpq]
  have hD := nearN_denominator_pos hN hp hpq hmajor
  have hD' : q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p =
      2 * (N : ℝ) * (q - p) - q * delta := by ring
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hq : q ≠ 0 := by linarith
  change (q * ((N : ℝ) * p - ((N : ℝ) + ((N : ℝ) - delta))) /
      (q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p)) /
      (q * (p - 2) / (2 * (q - p))) = 1 + eta N p q delta
  rw [hD']
  unfold eta
  generalize hform : 2 * (N : ℝ) * (q - p) - q * delta = d at hD ⊢
  field_simp [hD.ne', hp2, hqp, hq]
  rw [← hform]
  ring

theorem eta_nonneg {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ} (hp : 2 < p)
    (hpq : p < q) (hdelta : 0 ≤ delta) (hmajor : delta ≤ deltaMajorant N p q) :
    0 ≤ eta N p q delta := by
  unfold eta
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hdelta)
    (mul_pos (sub_pos.mpr hp) (nearN_denominator_pos hN hp hpq hmajor)).le

theorem etaCoefficient_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) : 0 < etaCoefficient N p q := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold etaCoefficient
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (mul_pos (sub_pos.mpr hp) hNr) (sub_pos.mpr hpq))

/-- The source's O(delta) saturation bound is uniform over all state choices. -/
theorem eta_le_linear {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ} (hp : 2 < p)
    (hpq : p < q) (hdelta : 0 ≤ delta) (hmajor : delta ≤ deltaMajorant N p q) :
    eta N p q delta ≤ etaCoefficient N p q * delta := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 < (N : ℝ) * (q - p) := mul_pos hNr (sub_pos.mpr hpq)
  have hD := nearN_denominator_bound hN hp hpq hmajor
  have hlow : (N : ℝ) * (q - p) ≤ 2 * (N : ℝ) * (q - p) - q * delta := by
    nlinarith only [hbase, hD]
  have hb : 0 < (p - 2) * ((N : ℝ) * (q - p)) := mul_pos (sub_pos.mpr hp) hbase
  have hmul := mul_le_mul_of_nonneg_left hlow (sub_pos.mpr hp).le
  have hnum : 0 ≤ p * (q - 2) * delta :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hdelta
  have hdiv := div_le_div_of_nonneg_left hnum hb hmul
  simpa only [eta, etaCoefficient, div_mul_eq_mul_div, mul_assoc] using hdiv

theorem eta_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) : Tendsto (eta N p q) (𝓝 0) (𝓝 0) := by
  change Tendsto
    (fun delta : ℝ => p * (q - 2) * delta /
      ((p - 2) * (2 * (N : ℝ) * (q - p) - q * delta))) (𝓝 0) (𝓝 0)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn : Tendsto (fun delta : ℝ => p * (q - 2) * delta) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun delta : ℝ => delta) (𝓝 0) (𝓝 0)).const_mul
      (p * (q - 2))
  have hd : Tendsto
      (fun delta : ℝ => (p - 2) * (2 * (N : ℝ) * (q - p) - q * delta)) (𝓝 0)
      (𝓝 ((p - 2) * (2 * (N : ℝ) * (q - p)))) := by
    simpa using (tendsto_const_nhds.sub
      ((tendsto_id : Tendsto (fun delta : ℝ => delta) (𝓝 0) (𝓝 0)).const_mul q)).const_mul (p - 2)
  have hbase : 0 < (p - 2) * (2 * (N : ℝ) * (q - p)) :=
    mul_pos (sub_pos.mpr hp) (mul_pos (mul_pos two_pos hNr) (sub_pos.mpr hpq))
  simpa only [Pi.div_def, zero_div] using hn.div hd hbase.ne'

/-- Any indexed family of actual ground states has this same moment-ratio
limit. The spatial radii are arbitrary positive choices; the source's actual
positivity radii and lower bound on the unit ball remain separate inputs to E1. -/
theorem all_ground_normalized_moment_ratio_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta R : ι → ℝ) (u : ι → Profile N) (hdelta : Tendsto delta l (𝓝 0))
    (hrange : ∀ᶠ i in l, 0 < delta i ∧ delta i ≤ deltaMajorant N p q)
    (hR : ∀ᶠ i in l, 0 < R i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i =>
      localLq q (normalizedProfile (R i) (BoundaryScalar.jumpValue p q) (u i)) /
        massL2 (normalizedProfile (R i) (BoundaryScalar.jumpValue p q) (u i))) l (𝓝 1) := by
  have hlim : Tendsto (fun i => 1 + eta N p q (delta i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((eta_tendsto_zero hN hp hpq).comp hdelta)
  apply hlim.congr'
  filter_upwards [hrange, hR, hu] with i hi hri hui
  exact (normalized_ground_moment_ratio hN hp hpq hi.1 hi.2 hui hri).symm

end TfcTf000.Endpoint

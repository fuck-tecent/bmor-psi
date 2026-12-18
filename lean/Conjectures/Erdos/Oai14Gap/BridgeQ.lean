import Conjectures.Erdos.Oai14Gap.LocalFlagsQ

/-
SPDX-License-Identifier: Apache-2.0
Connects PointQ and LocalFlagsQ to OAI.NumberTheory.Beal.quadratic_inequality
over the optimal band qBandStar, proving desiredQ_all for all coprime N > D > 0.
-/

namespace Oai14Gap
open Real Filter Topology NumberField
open BealWork.Triples BealWork.Cover BealWork.Weighted Oai14Neighbors
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Matrix ComplexOrder
noncomputable section

section MetricQSection
variable {s i z : Ω} {N D : ℕ}

theorem coverQ_exists {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D) :
    ∃ s i z : Ω, Axis s i ∧ PointQ i N D z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 : Ω) (by decide : 0 < 2)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  obtain ⟨z, hz⟩ := pointQ_exists i hi hD hlt hcop
  exact ⟨s, i, z, ⟨hs, hi⟩, hz⟩

def errQ (N D k : ℕ) : ℝ := if k = 12 then 0 else 2 / modulus ((N : ℝ) / (D : ℝ))

def frameAtQ (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) (ε : ℝ) : Prop :=
  letI := Fintype.ofFinite (GroupE s i z)
  diagTop (ratioQ h σ) = 1 ∧ diagBot (ratioQ h σ) = 1 ∧ ‖off (ratioQ h σ)‖ ≤ ε

private lemma side_bound_Q {t : ℂ} (h : PointQ Complex.I N D t) :
    ‖side t‖ ≤ 1 / modulus ((N : ℝ) / (D : ℝ)) := by
  let M : ℝ := modulus ((N : ℝ) / (D : ℝ))
  have hMpos : 0 < M := modulus_pos _
  have h1 : ‖side t‖ = ‖t‖ / (‖t‖ ^ 2 + 1) := by
    unfold side
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1]
  rcases h.norm_or_inv with he | he
  · rw [he]
    rw [div_le_div_iff₀ (by positivity) hMpos]
    nlinarith
  · rw [he]
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have hinv : M⁻¹ * M = 1 := inv_mul_cancel₀ hMpos.ne'
    have hsq : 0 ≤ (M⁻¹) ^ 2 := by positivity
    linarith

private lemma frame_off_bound_Q {G : Type*} [Fintype G] [Nonempty G] (t : G → ℂ)
    (hp : ∀ g, PointQ Complex.I N D (t g)) :
    ‖off t‖ ≤ 2 / modulus ((N : ℝ) / (D : ℝ)) := by
  unfold off
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
  rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
  calc
    2 / (Fintype.card G : ℝ) * ‖∑ g, side (t g)‖
      ≤ 2 / (Fintype.card G : ℝ) * ∑ g, ‖side (t g)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ 2 / (Fintype.card G : ℝ) * ∑ _g : G, (1 / modulus ((N : ℝ) / (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => side_bound_Q (hp g)) (by positivity)
    _ = 2 / modulus ((N : ℝ) / (D : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

theorem arch_frame_Q (a : Axis s i) (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) :
    frameAtQ h σ (errQ N D (degree s i z)) := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have hne : Nonempty (GroupE s i z) := ⟨1⟩
  have hdiag := frame_diagonals (ratioQ h σ) (fun g => (ratioQ_point h σ g).ne)
    (ratioQ_conjugation a h σ)
  refine ⟨hdiag.1, hdiag.2, ?_⟩
  unfold errQ
  split_ifs with hd
  · rw [frame_off_zero _ (ratioQ_rotation a h σ hd), norm_zero]
  · exact frame_off_bound_Q (ratioQ h σ) (ratioQ_point h σ)

lemma errQ_bounds (k : ℕ) {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hr : RegularQ N D) :
    0 ≤ errQ N D k ∧ errQ N D k ≤ 2 / modulus ((N : ℝ) / (D : ℝ)) ∧
      (k = 12 → errQ N D k = 0) ∧ errQ N D k ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : 0 ≤ 2 / modulus ((N : ℝ) / (D : ℝ)) := div_nonneg (by norm_num) (modulus_pos _).le
  have h2 : 2 / modulus ((N : ℝ) / (D : ℝ)) ≤ 1 / 2 :=
    modulus_error (div_pos hNpos hDpos) (by linarith [hr.1] : 27.4 ≤ log ((N : ℝ) / (D : ℝ)))
  unfold errQ
  split_ifs with hk
  · exact ⟨le_rfl, h1, fun _ => rfl, by norm_num⟩
  · exact ⟨h1, le_rfl, fun e => (hk e).elim, h2⟩

def normalizedQ {G : Type*} [Fintype G] (N D : ℕ) (P : Metric) (t : G → ℂ) (m : ℕ) : Metric :=
  ⟨(scaleSqQ N D m)⁻¹ * P.a + 2 / (Fintype.card G : ℝ) *
      ∑ g, ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m * upper (t g),
   (scaleSqQ N D m)⁻¹ * P.d + 2 / (Fintype.card G : ℝ) *
      ∑ g, ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m * lower (t g),
   ((scaleSqQ N D m)⁻¹ : ℝ) * P.b + 2 / (Fintype.card G : ℂ) *
      ∑ g, (ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m : ℂ) * side (t g)⟩

lemma convergenceQ_coord {G : Type*} [Fintype G] (P : ℝ) (t : G → ℂ) (u : ℂ → ℝ)
    (hD : 0 < D) (hlt : D < N) (hp : ∀ g, PointQ Complex.I N D (t g)) :
    Tendsto (fun m => (scaleSqQ N D m)⁻¹ * P + 2 / (Fintype.card G : ℝ) *
      ∑ g, ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m * u (t g))
      atTop (𝓝 (2 / (Fintype.card G : ℝ) * ∑ g, u (t g))) := by
  have hl : Tendsto (fun m => ∑ g, ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m * u (t g))
      atTop (𝓝 (∑ g, u (t g))) := by
    refine tendsto_finsetSum _ fun g _ => ?_
    simpa using (hp g).ratioSqBase_tendsto.mul_const (u (t g))
  simpa using ((scaleQ_inv_zero hD hlt).mul_const P).add (hl.const_mul (2 / (Fintype.card G : ℝ)))

lemma convergenceQ {G : Type*} [Fintype G] (P : Metric) (t : G → ℂ)
    (hD : 0 < D) (hlt : D < N) (hp : ∀ g, PointQ Complex.I N D (t g))
    (ht : diagTop t = 1) (hb : diagBot t = 1) :
    Metric.Converges (normalizedQ N D P t) (Metric.limit (off t)) := by
  constructor
  · change Tendsto _ _ (𝓝 (1 : ℝ))
    rw [← ht]
    exact convergenceQ_coord _ _ _ hD hlt hp
  · change Tendsto _ _ (𝓝 (1 : ℝ))
    rw [← hb]
    exact convergenceQ_coord _ _ _ hD hlt hp
  · have hl : Tendsto (fun m => ∑ g, (ratioSqBase ((N : ℝ) / (D : ℝ)) (t g) m : ℂ) * side (t g))
        atTop (𝓝 (∑ g, side (t g))) := by
      refine tendsto_finsetSum _ fun g _ => ?_
      simpa using (hp g).ratioSqBase_tendsto.ofReal.mul_const (side (t g))
    simpa only [normalizedQ, Metric.limit, off, Complex.ofReal_zero, zero_mul, zero_add] using
      ((scaleQ_inv_zero hD hlt).ofReal.mul_const P.b).add (hl.const_mul (2 / (Fintype.card G : ℂ)))

def actualQ (s i z : Ω) (D : ℕ) (σ : pointField s i z →+* ℂ) (m : ℕ) : Metric :=
  letI := Fintype.ofFinite (GroupE s i z)
  Metric.graph (Metric.idSplit (σ (realEntry s i z))) (fun τ : GroupE s i z =>
    Metric.splitOuter (σ (realEntry s i z)) (σ (τ (reprXQ s i z D m)))
      (σ (τ (reprYQ s i z D m)))) 1

def scaledQ (s i z : Ω) (N D : ℕ) (σ : pointField s i z →+* ℂ) (m : ℕ) : Metric :=
  (actualQ s i z D σ m).rescale ((scaleSqQ N D m)⁻¹ * Metric.normalizer (degree s i z) 1)

def averageSideQ (h : PointQ i N D z) (σ : pointField s i z →+* ℂ) : ℂ :=
  letI := Fintype.ofFinite (GroupE s i z)
  off (ratioQ h σ)

theorem scaledQ_converges (a : Axis s i) (h : PointQ i N D z)
    (σ : pointField s i z →+* ℂ) {ε : ℝ} (ha : frameAtQ h σ ε) :
    Metric.Converges (scaledQ s i z N D σ) (Metric.limit (averageSideQ h σ)) := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast h.d_pos
  have hk : degree s i z = Fintype.card (GroupE s i z) := by
    rw [← Nat.card_eq_fintype_card, degreeQ_card a h]
  have hs : scaledQ s i z N D σ =
      normalizedQ N D
        ((Metric.idSplit (σ (realEntry s i z))).rescale
          (Metric.normalizer (Fintype.card (GroupE s i z)) 1))
        (ratioQ h σ) := by
    funext m
    have he_row : ∀ τ : GroupE s i z,
        Metric.splitOuter (σ (realEntry s i z)) (σ (τ (reprXQ s i z D m)))
          (σ (τ (reprYQ s i z D m))) =
        (Metric.projection (ratioQ h σ τ)).rescale
          (((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy (ratioQ h σ τ) m) := by
      intro τ
      rw [embeddedXQ h, embeddedYQ h, ← mul_assoc, ← mul_assoc,
        Metric.split_outer_ratio (complex_axis a σ), norm_mul, mul_pow, norm_pow,
        Complex.norm_natCast]
      unfold Metric.projection rowEnergy
      rw [mul_assoc]
    have hact : actualQ s i z D σ m =
        Metric.graph (Metric.idSplit (σ (realEntry s i z))) (fun τ : GroupE s i z =>
          (Metric.projection (ratioQ h σ τ)).rescale
            (((D : ℝ) ^ (m + 2)) ^ 2 * rowEnergy (ratioQ h σ τ) m)) 1 := by
      unfold actualQ
      exact congrArg (fun rows => Metric.graph _ rows 1) (funext he_row)
    rw [scaledQ, hact, hk]
    simp only [Metric.rescale, Metric.graph, Metric.projection, normalizedQ, Metric.normalizer,
      ratioSqBase, scaleSqQ, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one,
      div_one, one_mul]
    congr 1
    all_goals
      rw [mul_add, mul_assoc, add_right_inj, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      have hsb := scaleSqBase_pos ((N : ℝ) / (D : ℝ)) m
      have hDm : ((D : ℝ) ^ (m + 2)) ^ 2 ≠ 0 := by positivity
      have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
      have hsbC : (scaleSqBase ((N : ℝ) / (D : ℝ)) m : ℂ) ≠ 0 := by exact_mod_cast hsb.ne'
      have hDmC : ((D : ℂ) ^ (m + 2)) ^ 2 ≠ 0 := by exact_mod_cast hDm
      have hDneC : (D : ℂ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
      field_simp
  rw [hs]
  exact convergenceQ _ _ h.d_pos h.lt (ratioQ_point h σ) ha.1 ha.2.1

def unitJQ (s i z : Ω) (D m : ℕ) : ℝ :=
  𝔼 σ : pointField s i z →+* ℂ, (actualQ s i z D σ m).volume

def unitSQ (s i z : Ω) (D m l : ℕ) : ℝ :=
  𝔼 σ : pointField s i z →+* ℂ, (actualQ s i z D σ m).flagFee (σ (realEntry s i z)) l

def jInfQ (s : Ω) (h : PointQ i N D z) : ℝ :=
  𝔼 σ : pointField s i z →+* ℂ, (Metric.limit (averageSideQ h σ)).volume

def SInfQ (s : Ω) (h : PointQ i N D z) (l : ℕ) : ℝ :=
  𝔼 σ : pointField s i z →+* ℂ, (Metric.limit (averageSideQ h σ)).flagFee (σ (realEntry s i z)) l

lemma unitScaleQ_pos (s i z : Ω) {D : ℕ} (hD : 0 < D) (N m : ℕ) :
    0 < (scaleSqQ N D m)⁻¹ * Metric.normalizer (degree s i z) 1 :=
  mul_pos (inv_pos.mpr (scaleSqQ_pos hD N m)) (Metric.unitNormalizer_pos (degree_pos _ _ _))

lemma unitJQ_at (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) (σ : pointField s i z →+* ℂ) :
    Tendsto (fun m => (actualQ s i z D σ m).volume - log (scaleSqQ N D m) -
        Metric.unitShift (degree s i z))
      atTop (𝓝 ((Metric.limit (averageSideQ h σ)).volume)) := by
  have hl := scaledQ_converges a h σ (ha σ)
  have hd : 0 < (Metric.limit (averageSideQ h σ)).det := Metric.limit_det_pos (ha σ).2.2 he
  refine (hl.volume hd).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne'] with m hm
  rw [scaledQ, Metric.det_rescale] at hm
  have hp := Metric.unitNormalizer_pos (degree_pos s i z)
  rw [scaledQ, Metric.volume_rescale _ (unitScaleQ_pos _ _ _ h.d_pos _ _) (right_ne_zero_of_mul hm)]
  change (actualQ s i z D σ m).volume +
      log ((scaleSqQ N D m)⁻¹ * Metric.normalizer (degree s i z) (Metric.unitCoeff (degree s i z))) = _
  rw [log_mul (inv_ne_zero (scaleSqQ_pos h.d_pos _ _).ne') hp.ne', log_inv,
    Metric.unitNormalizer_log (degree_pos s i z)]
  ring

lemma unitFeeQ_at (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) (σ : pointField s i z →+* ℂ) (l : ℕ) :
    Tendsto (fun m => (actualQ s i z D σ m).flagFee (σ (realEntry s i z)) l)
      atTop (𝓝 ((Metric.limit (averageSideQ h σ)).flagFee (σ (realEntry s i z)) l)) := by
  have hl := scaledQ_converges a h σ (ha σ)
  have hd : 0 < (Metric.limit (averageSideQ h σ)).det := Metric.limit_det_pos (ha σ).2.2 he
  have hb : ‖averageSideQ h σ‖ ≤ ε := (ha σ).2.2
  have hs := (complex_axis a σ).real_sq
  have hx := Metric.limit_adj_pos hb he (flag_energy_pos hs l)
  refine (hl.flag_fee hb he hs l).congr' ?_
  filter_upwards [hl.det.eventually_ne hd.ne', (hl.adj _ _).eventually_ne hx.ne'] with m hm hu
  rw [scaledQ, Metric.det_rescale] at hm
  rw [scaledQ, Metric.adj_rescale] at hu
  exact Metric.fee_rescale _ _ _ (unitScaleQ_pos _ _ _ h.d_pos _ _)
    (right_ne_zero_of_mul hm) (right_ne_zero_of_mul hu)

theorem unitJQ_limit (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) :
    Tendsto (fun m => unitJQ s i z D m - log (scaleSqQ N D m) - Metric.unitShift (degree s i z))
      atTop (𝓝 (jInfQ s h)) := by
  have hl := expect_converges (fun σ => unitJQ_at a h he ha σ)
  simpa only [unitJQ, jInfQ, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty] using hl

theorem unitSQ_limit (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) (l : ℕ) :
    Tendsto (fun m => unitSQ s i z D m l) atTop (𝓝 (SInfQ s h l)) :=
  expect_converges (fun σ => unitFeeQ_at a h he ha σ l)

theorem unitHeightQ_limit (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) :
    Tendsto (fun m => unitJQ s i z D m - 2 * wsum (deltaQ s i z D m))
      atTop (𝓝 (jInfQ s h + 2 * splitHeightQ N D + log ((degree s i z : ℝ) / 2))) := by
  have hl := ((unitJQ_limit a h he ha).sub ((deltaQ_limit a h).const_mul 2)).add_const
    (log ((degree s i z : ℝ) / 2))
  rw [mul_neg, sub_neg_eq_add] at hl
  refine hl.congr fun m => ?_
  unfold Metric.unitShift
  ring

theorem jQ_upper (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) :
    jInfQ s h ≤ 0 :=
  Finset.expect_le Finset.univ_nonempty fun σ _ => Metric.limit_volume (ha σ).2.2 he

theorem SQ_upper (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε) (l : ℕ) :
    SInfQ s h l ≤ log 2 / 2 + ε := by
  calc
    _ ≤ 𝔼 σ : pointField s i z →+* ℂ, (log (flagEnergy (σ (realEntry s i z)) l) / 2 + ε) :=
      Finset.expect_le_expect (fun σ _ =>
        Metric.limit_flag_fee (ha σ).2.2 he (complex_axis a σ).real_sq l)
    _ = log 2 / 2 + ε := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        Finset.expect_eq_sum_div_card, flag_height_sum (entry_sq a z), Finset.card_univ]
      have hc : 0 < (Fintype.card (pointField s i z →+* ℂ) : ℝ) := by positivity
      field_simp

end MetricQSection

section QInputQSection
variable {E : Type*} [Field E] [NumberField E]
variable {s i z : Ω} {N D : ℕ}

def jetQ (N D p : ℕ) : ℝ :=
  slopeQ p (N.factorization p) (rValQ p N D) (dVal p D) * log p

def psiQ (N D p : ℕ) : ℝ :=
  envelopeStar (near N p) (jetQ N D p) (charge N p)

lemma jetQ_le (N D p : ℕ) : jetQ N D p ≤ near N p :=
  mul_le_mul_of_nonneg_right (slopeQ_upper _ _ _ _) (log_natCast_nonneg _)

lemma outside_Q {p : ℕ} (hp : p ∉ primesForQ N D) :
    charge N p = 0 ∧ near N p = 0 ∧ jetQ N D p = 0 ∧ psiQ N D p = 0 := by
  have hm := factor_zero (fun h => hp (primesForQ_N h))
  have hr := factor_zero (fun h => hp (primesForQ_diff h))
  have hd := factor_zero (fun h => hp (primesForQ_D h))
  have hp2 : p ≠ 2 := by intro e; exact hp (e.symm ▸ primesForQ_two N D)
  have hp3 : p ≠ 3 := by intro e; exact hp (e.symm ▸ primesForQ_three N D)
  have hdef : defectQ p 0 0 0 = 0 := by simp [defectQ, defectStar, hp2, hp3]
  have hsl : slopeQ p 0 0 0 = 0 := by simp [slopeQ, hdef]
  simp [psiQ, charge, near, jetQ, rValQ, dVal, hm, hr, hd, mass, proximity, hsl,
    envelopeStar_inactive le_rfl]

lemma lift_prime_Q {E : Type*} [Field E] [NumberField E] (N D : ℕ) (f : ℕ → ℝ)
    (hz : ∀ p, p ∉ primesForQ N D → f p = 0) :
    Total (fun v : FinPlace E => f v.resPrime.val) (∑ p ∈ primesForQ N D, f p) := by
  have ht := Total.sum (K := E) (s := primesForQ N D)
    (f := fun p v => if p = v.resPrime.val then f p else 0) (a := f)
    (fun p h => prime_atom (primesForQ_prime h) (f p))
  apply ht.congr
  intro v
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · exact (hz _ hv).symm

private lemma psiQ_sub_eq (N D p : ℕ) :
    psiQ N D p - charge N p * log 2 =
      localValueQ p (N.factorization p) (rValQ p N D) (dVal p D) := by
  have hmir := mass_irrel p (N.factorization p) ((N ^ 2 - 1).factorization p) (rValQ p N D)
  simp only [psiQ, jetQ, localValueQ, near, charge, hmir]

theorem psiQ_total (N D : ℕ) :
    Total (fun v : FinPlace E => psiQ N D v.resPrime.val - log 2 * charge N v.resPrime.val)
      (localTotalQ N D) := by
  have ht := lift_prime_Q (E := E) N D
    (fun p => psiQ N D p - charge N p * log 2)
    (fun p hp => by rw [(outside_Q hp).2.2.2, (outside_Q hp).1]; ring)
  have heq : ∑ p ∈ primesForQ N D, (psiQ N D p - charge N p * log 2) = localTotalQ N D :=
    Finset.sum_congr rfl fun p _ => psiQ_sub_eq N D p
  rw [heq] at ht
  exact ht.congr fun v => by rw [mul_comm]

theorem bareQ_total (N D : ℕ) :
    Total (fun v : FinPlace E => psiQ N D v.resPrime.val)
      (localTotalQ N D + log 2 * weightTotal N) :=
  ((psiQ_total N D).add ((charge_total N).mul (log 2))).congr fun _ => sub_add_cancel _ _

open scoped Classical

lemma entryQ_flip (a : Axis s i) (h : PointQ i N D z) :
    ∃ τ : Gal(pointField s i z / ℚ), τ (realEntry s i z) = -realEntry s i z := by
  have := pointQ_galois a h
  have he : IsConjRoot ℚ (-realEntry s i z) (realEntry s i z) :=
    (sqrt_minpoly _ (by rw [neg_sq, entry_sq a z])).trans (sqrt_minpoly _ (entry_sq a z)).symm
  exact he.exists_algEquiv

def qBaseQ (a : Axis s i) (h : PointQ i N D z) : QuadraticBase (pointField s i z) where
  root := ⟨realEntry s i z, int_sqrt (entry_sq a z)⟩
  square := entry_sq a z
  flip := (entryQ_flip a h).choose
  neg := (entryQ_flip a h).choose_spec

def asRelativeQ (a : Axis s i) (h : PointQ i N D z) (g : (qBaseQ a h).H) : GroupE s i z := by
  let F := subBase s i z
  have he : g.val.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    obtain rfl : x = realEntry s i z := hx
    exact (qBaseQ a h).fixed g
  exact F.fixingSubgroupEquiv ⟨g.val, by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact DFunLike.congr_fun he ⟨x, hx⟩⟩

def qPairQ (a : Axis s i) (h : PointQ i N D z) (m : ℕ) : Fin 2 → 𝓞 (pointField s i z) :=
  ![(integralPairQ a h m).1, (integralPairQ a h m).2]

lemma qPairQ_ne (a : Axis s i) (h : PointQ i N D z) (m : ℕ) : qPairQ a h m ≠ 0 := by
  intro e
  apply reprXQ_ne h m s
  exact congrArg (fun x : 𝓞 (pointField s i z) => (x : pointField s i z)) (congrFun e 0)

def qRowsQ (a : Axis s i) (h : PointQ i N D z) (m : ℕ) :
    Matrix (Fin (nSlots s i z) ⊕ Fin 2) (Fin 2) (𝓞 (pointField s i z)) :=
  Matrix.of (Sum.elim (fun t j =>
      let τ := (qIndex s i z).symm t
      let x := qPairQ a h m j
      ⟨τ (x : pointField s i z), IsIntegral.map (τ.restrictScalars ℚ) x.property⟩) (fun _ _ => 0))

lemma qRowsQ_apply (a : Axis s i) (h : PointQ i N D z) (m : ℕ) (τ : GroupE s i z) (j : Fin 2) :
    (qRowsQ a h m (.inl (qIndex s i z τ)) j : pointField s i z) =
      τ (qPairQ a h m j : pointField s i z) := by
  change (qIndex s i z).symm (qIndex s i z τ) (qPairQ a h m j : pointField s i z) = _
  rw [Equiv.symm_apply_apply]

lemma qRowsQ_slot (a : Axis s i) (h : PointQ i N D z) (m : ℕ) (g : (qBaseQ a h).H) (j : Fin 2) :
    (qRowsQ a h m (.inl (qIndex s i z (asRelativeQ a h g))) j : pointField s i z) =
      g.val (qPairQ a h m j : pointField s i z) := by
  rw [qRowsQ_apply]
  rfl

def qFlagQ (a : Axis s i) (z : Ω) (N D p j : ℕ) : QFlag (pointField s i z) where
  mat :=
    let r := flag (realEntry s i z) j
    let H := integral_flag (int_sqrt (entry_sq a z)) j
    !![⟨r.x, H.1⟩, ⟨r.y, H.2.1⟩; ⟨r.u, H.2.2.1⟩, ⟨r.v, H.2.2.2⟩]
  det := by
    rw [Matrix.det_fin_two]
    exact Subtype.ext (flag_det (entry_sq a z) j)
  w := charge N p
  c := near N p
  d := jetQ N D p
  w_nonneg := charge_nonneg _ _
  c_nonneg := (charge_bounds _ _).1
  d_le := jetQ_le _ _ _

theorem qFlagQ_fixed (a : Axis s i) (h : PointQ i N D z) (p j : ℕ)
    (g : (qBaseQ a h).H) (u v : Fin 2) :
    g.val ((qFlagQ a z N D p j).mat u v : pointField s i z) =
      (qFlagQ a z N D p j).mat u v := by
  have he : (flag (realEntry s i z) j).map g.val.toAlgHom.toRingHom =
      flag (realEntry s i z) j := by
    rw [map_flag, show g.val.toAlgHom.toRingHom (realEntry s i z) = realEntry s i z from
      (qBaseQ a h).fixed g]
  fin_cases u <;> fin_cases v
  · exact congrArg BasisRow.x he
  · exact congrArg BasisRow.y he
  · exact congrArg BasisRow.u he
  · exact congrArg BasisRow.v he

lemma slopeQ_scaled (N D : ℕ) (v : FinPlace (pointField s i z)) :
    (v.resPrime.val : ℝ) ^ (-proxAt v.resPrime.val N) = exp (-near N v.resPrime.val) ∧
    (v.resPrime.val : ℝ) ^ (-slopeAtQ v.resPrime.val N D) = exp (-jetQ N D v.resPrime.val) := by
  have hp : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [rpow_def_of_pos hp, rpow_def_of_pos hp]
  unfold near jetQ proxAt slopeAtQ
  constructor <;> congr 1 <;> ring

lemma leadQ_eq (a : Axis s i) (D m : ℕ) (v : FinPlace (pointField s i z)) {j : ℕ}
    (hv : AtPrime s i z N v j) :
    v.abv (rowLeadQ s i z D m j) = max (v.abv (reprXQ s i z D m)) (v.abv (reprYQ s i z D m)) := by
  have ht := hv.2.trans_eq (slopeQ_scaled N D v).1
  have ht' := ht.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (charge_bounds _ _).1))
  have hle {x y : pointField s i z} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
      v.abv (rowLeadQ s i z D m j * (x + baseSlope s i z j * y)) ≤
        v.abv (rowLeadQ s i z D m j) := by
    rw [map_mul]
    apply mul_le_of_le_one_right (v.abv.nonneg _)
    apply (v.isNonarchimedean _ _).trans
    rw [map_mul]
    exact max_le (v.abv_le_one ⟨_, hx⟩)
      ((mul_le_of_le_one_left (v.abv.nonneg _) ht').trans (v.abv_le_one ⟨_, hy⟩))
  obtain ⟨hx, hy, hu, hw⟩ := integral_flag (int_sqrt (entry_sq a z)) j
  obtain ⟨fx, fy⟩ := rowQ_decomposition a hv.1 D m
  apply le_antisymm (leadQ_le a _ _ _ _)
  rw [fx, fy]
  exact max_le (hle hx hu) (hle hy hw)

theorem qFlagQ_fits (a : Axis s i) (h : PointQ i N D z) (m : ℕ)
    (v : FinPlace (pointField s i z)) {j : ℕ} (hv : AtPrime s i z N v j)
    (hd : LocalJetQ s i z N D v j) :
    (qFlagQ a z N D v.resPrime.val j).Fits (qBaseQ a h) v (qPairQ a h m) := by
  have hp : rowLeadQ s i z D m j ≠ 0 := by
    rw [rowLeadQ_eq]
    exact mul_ne_zero (reprXQ_ne h _ _) hv.1
  refine ⟨fun e => hp (congrArg (fun x : 𝓞 (pointField s i z) => (x : pointField s i z)) e),
    leadQ_eq a D m v hv, v.embedding (baseSlope s i z j), ?_, ?_, ?_⟩
  · change v.embedding (wedgeQ s i z D m j) =
      v.embedding (rowLeadQ s i z D m j) * v.embedding (baseSlope s i z j)
    rw [wedgeQ_factored hv.1, map_mul]
  · rw [FinPlace.norm_embedding]
    exact hv.2.trans_eq (slopeQ_scaled N D v).1
  · intro J hJ
    have hg := hd v.embedding v.norm_embedding J (by
      rw [VBound, neg_zero, rpow_zero]
      exact hJ)
    exact hg.der.trans_eq (slopeQ_scaled N D v).2

lemma q_finite_Q (a : Axis s i) (l : FinPlace (pointField s i z) → ℕ) (N D : ℕ) :
    {v : FinPlace (pointField s i z) | ¬ (qFlagQ a z N D v.resPrime.val (l v)).Null}.Finite := by
  have hjet := lift_prime_Q (E := pointField s i z) N D (jetQ N D)
    (fun _ h => (outside_Q h).2.2.1)
  have hev : ∀ᶠ v in cofinite, (qFlagQ a z N D v.resPrime.val (l v)).Null := by
    filter_upwards [(charge_total (E := pointField s i z) N).eventually,
      (near_total (E := pointField s i z) N).eventually, hjet.eventually] with v hc hn hj
    exact ⟨hc, hn, hj⟩
  exact eventually_cofinite.mp hev

theorem q_stable_Q (a : Axis s i) (h : PointQ i N D z)
    {l : FinPlace (pointField s i z) → ℕ}
    (hm : RStar / 2 < marginQ N D) (hl : ∀ v, l v < 12) (hi : ImprovedQ s i z N D 0 l) :
    QStable qBandStar (fun v => qFlagQ a z N D v.resPrime.val (l v)) := by
  refine ⟨marginQ N D, by rwa [qBandStar_width], fun w hw => ?_⟩
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hn
    apply hw
    funext j
    fin_cases j
    · exact hn.1
    · exact hn.2
  have hst : marginQ N D ≤
      wsum (fun p => charge N p.resPrime.val / 2 - onLine N l (w 0) (w 1) p) := by
    rw [((charge_total N).div 2 |>.sub (line_total N l (w 0) (w 1))).eq, marginQ]
    exact sub_le_sub_left (concentrationQ a h hl hi hw') _
  refine hst.trans_eq ?_
  apply congrArg finsum
  funext p
  apply congrArg (p.place.weight * ·)
  by_cases hc : cross (flag (realEntry s i z) (l p)) (w 0) (w 1) = 0
  · have he : (qFlagQ a z N D p.resPrime.val (l p)).wedge w = 0 := hc
    rw [ite_eq_left he]
    change charge N p.resPrime.val / 2 - onLine N l (w 0) (w 1) p = -charge N p.resPrime.val / 2
    rw [onLine, ite_eq_left hc]
    ring
  · have he : (qFlagQ a z N D p.resPrime.val (l p)).wedge w ≠ 0 := hc
    rw [ite_eq_right he]
    change charge N p.resPrime.val / 2 - onLine N l (w 0) (w 1) p = charge N p.resPrime.val / 2
    rw [onLine, ite_eq_right hc, sub_zero]

structure PlacementQ (s i z : Ω) (N D : ℕ) (l : FinPlace (pointField s i z) → ℕ) : Prop where
  lt12 : ∀ v, l v < 12
  ordinary : ∀ v, AtPrime s i z N v (l v)
  relative : ∀ v, LocalJetQ s i z N D v (l v)
  margin_gt : RStar / 2 < marginQ N D

def qDataQ (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ) :
    QInput (pointField s i z) where
  B := qBaseQ a h
  band := qBandStar
  x := qPairQ a h m
  x_ne_zero := qPairQ_ne a h m
  flag v := qFlagQ a z N D v.resPrime.val (l v)
  fixed v := qFlagQ_fixed a h v.resPrime.val (l v)
  fits v := qFlagQ_fits a h m v (hl.ordinary v) (hl.relative v)
  stable := q_stable_Q a h hl.margin_gt hl.lt12 (improvedQ_all a h hl.ordinary 0)
  finite := q_finite_Q a l N D
  m := nSlots s i z
  L := qRowsQ a h m
  slot g := .inl (qIndex s i z (asRelativeQ a h g))
  slot_eq := qRowsQ_slot a h m
  Ldummy _ _ := rfl

lemma qDataQ_Xi (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ)
    (σ : pointField s i z →+* ℂ) :
    let B := Metric.changeBasis (σ (realEntry s i z))
    (actualQ s i z D σ m).matrix = Bᴴ * (qDataQ a h l hl m).Xi σ * B := by
  let _ := Fintype.ofFinite (GroupE s i z)
  let T := (qRowsQ a h m).map (fun x => σ x)
  let x := fun (τ : GroupE s i z) (j : Fin 2) => σ (τ (qPairQ a h m j : pointField s i z))
  apply Metric.change_graph (σ (realEntry s i z)) x (qIndex s i z) T
  · intro g j
    change σ (qRowsQ a h m (.inl (qIndex s i z g)) j) = _
    rw [qRowsQ_apply]
  · intro u j
    change σ (0 : 𝓞 (pointField s i z)) = 0
    simp

lemma qDataQ_j (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ) :
    (qDataQ a h l hl m).j = unitJQ s i z D m := by
  apply Finset.expect_congr rfl
  intro σ _
  have he := Metric.det_pullback ((qDataQ a h l hl m).Xi σ)
    (Metric.changeBasis_norm (σ (realEntry s i z)))
  rw [← qDataQ_Xi a h l hl m σ, Metric.matrix_det] at he
  rw [← he, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rfl

lemma qFlagQ_nonzero (a : Axis s i) (p j : ℕ) (σ : pointField s i z →+* ℂ) :
    (fun u => σ ((qFlagQ a z N D p j).α u)) ≠ 0 := by
  intro he
  let F := qFlagQ a z N D p j
  have hx (u : Fin 2) : F.α u = 0 := by
    apply Subtype.ext
    have e : σ (F.α u : pointField s i z) = 0 := congrFun he u
    exact σ.injective (e.trans (map_zero σ).symm)
  have ht := F.det_eq
  rw [hx, hx, zero_mul, zero_mul, sub_zero] at ht
  exact zero_ne_one ht

lemma qDataQ_S (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    (qDataQ a h l hl m).S v = unitSQ s i z D m (l v) := by
  apply Finset.expect_congr rfl
  intro σ _
  let M := (qDataQ a h l hl m).Xi σ
  have hp : M.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  let u := realEntry s i z
  let x : Fin 2 → ℂ := fun j => σ ((qFlagQ a z N D v.resPrime.val (l v)).α j)
  have hx : x ≠ 0 := qFlagQ_nonzero a (N := N) (D := D) _ _ σ
  have h0 : x 0 = (flag (σ u) (l v)).x := congrArg BasisRow.x (map_flag u σ (l v))
  have h1 : x 1 = (flag (σ u) (l v)).y := congrArg BasisRow.y (map_flag u σ (l v))
  have he := Metric.pull_fee hp (Metric.changeBasis_norm (σ u)) (qDataQ_Xi a h l hl m σ) hx
  rw [Metric.change_fst, Metric.change_snd, h0, h1] at he
  exact he

lemma qDataQ_psi (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    ((qDataQ a h l hl m).flag v).psi (qDataQ a h l hl m).band = psiQ N D v.resPrime.val :=
  qBandStar_gain ((qDataQ a h l hl m).flag v).numbers

lemma qDataQ_delta (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ)
    (v : FinPlace (pointField s i z)) :
    (qDataQ a h l hl m).δ v = deltaQ s i z D m v := rfl

def UnitRowBoundQ (s i z : Ω) (N D : ℕ) (l : FinPlace (pointField s i z) → ℕ) (m : ℕ) : Prop :=
  wsum (fun v : FinPlace (pointField s i z) =>
      psiQ N D v.resPrime.val + 2 * RStar * deltaQ s i z D m v -
        2 * charge N v.resPrime.val * unitSQ s i z D m (l v)) ≤
    RStar * (unitJQ s i z D m + log qStar + log 12 + 4 * (-1.001))

theorem unit_test_inequality_Q (a : Axis s i) (h : PointQ i N D z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : PlacementQ s i z N D l) (m : ℕ) :
    UnitRowBoundQ s i z N D l m := by
  have := pointQ_galois a h
  have := pointQ_totally_complex s h
  have hb := quadratic_inequality (qDataQ a h l hl m)
  unfold QInput.Bound at hb
  have hw : (qDataQ a h l hl m).band.width = RStar := qBandStar_width
  have he : (qDataQ a h l hl m).band.len = log qStar := qBandStar_len
  simp only [qDataQ_j, qDataQ_S, qDataQ_psi, qDataQ_delta, hw, he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ RStar_pos.le
  have ht : Spectral.theta (qDataQ a h l hl m).band ≤ -1.001 := thetaStar_le
  linarith

private lemma unit_row_rearrange_Q (a : Axis s i) (h : PointQ i N D z)
    {l : FinPlace (pointField s i z) → ℕ} {m : ℕ} (hi : UnitRowBoundQ s i z N D l m) :
    localTotalQ N D + log 2 * weightTotal N ≤
      RStar * (unitJQ s i z D m - 2 * wsum (deltaQ s i z D m) +
        log qStar + log 12 + 4 * (-1.001)) +
      wsum (penalty N l (unitSQ s i z D m)) := by
  have ht := (((bareQ_total N D).add
    ((total_wsum (split_height_Q a h m).finite).mul (2 * RStar))).sub
    (penalty_total N l (unitSQ s i z D m))).eq
  unfold UnitRowBoundQ at hi
  unfold penalty at ht ⊢
  rw [ht] at hi
  linarith only [hi]

theorem unit_row_limit_Q (a : Axis s i) (h : PointQ i N D z) {ε : ℝ} (he : ε ≤ 1 / 2)
    (ha : ∀ σ : pointField s i z →+* ℂ, frameAtQ h σ ε)
    (l : FinPlace (pointField s i z) → ℕ)
    (hi : ∀ m, UnitRowBoundQ s i z N D l m) :
    localTotalQ N D ≤ RStar * (2 * splitHeightQ N D + log ((degree s i z : ℝ) / 2) +
      log qStar + log 12 + 4 * (-1.001)) + 2 * ε * weightTotal N := by
  have hv := unitHeightQ_limit a h he ha
  have hf := penalty_limit N l (f := unitSQ s i z D) (unitSQ_limit a h he ha)
  have hc := (((((hv.add_const (log qStar)).add_const (log 12)).add_const
    (4 * (-1.001))).const_mul RStar).add hf)
  have hh := ge_of_tendsto' hc (fun m => unit_row_rearrange_Q a h (hi m))
  have h1 := penalty_upper N l (SQ_upper a h he ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos RStar_pos.le (jQ_upper h he ha)
  linarith only [hh, h1, h2]

theorem totalBoundQ {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D)
    (hr : RegularQ N D) :
    totalQ N D ≤ RStar * ((log N + log 2 - log (Nat.gcd 2 D : ℝ)) / 6 +
      0.00009 + log 72 + log qStar + 4 * (-1.001)) := by
  obtain ⟨s, i, z, a, h⟩ := coverQ_exists hD hlt hcop
  obtain ⟨h1, h2, h3⟩ := degreeQ_bounds a h
  obtain ⟨e1, e2, e3, e4⟩ := errQ_bounds (degree s i z) hD hlt hr
  obtain ⟨l, hlt12, hord, hrel⟩ := fixed_flags_Q a h
  have hpl : PlacementQ s i z N D l := ⟨hlt12, hord, hrel, marginQ_gt hD hlt hr⟩
  have hframe := unit_row_limit_Q a h e4 (arch_frame_Q a h) l
    (fun m => unit_test_inequality_Q a h l hpl m)
  have hfee : RStar * log ((degree s i z : ℝ) / 2) +
      2 * errQ N D (degree s i z) * weightTotal N ≤ RStar * log 6 := by
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e3 e, e, show ((12 : ℕ) : ℝ) / 2 = 6 by norm_num]
      simp
    · have herr : 2 * errQ N D (degree s i z) * weightTotal N ≤ 1.58 := by
        have h1' := off_diagonal_Q hD hlt hr rfl
        have hwt := weightTotal_nonneg N
        nlinarith
      exact le_trans (add_le_add_right herr _) (degree_saving_star h1 (small_degree h3 e))
  have hh := mul_le_mul_of_nonneg_left (splitHeightQ_bound hD hlt hr.1) RStar_pos.le
  rw [log_product_band]
  linarith only [hh, hfee, hframe, totalQ_le N D]

theorem desiredQ_all {N D : ℕ} (hD : 0 < D) (hlt : D < N) (hcop : Nat.Coprime N D) :
    DesiredQ N D := by
  by_contra hf
  have hr := regularQ_of_failure hD hlt hf
  have ht := (totalQ_lower hD hlt hcop).trans (totalBoundQ hD hlt hcop hr)
  have hc := constant_rounding_Q hD hlt
  have hdes : DesiredQ N D := by
    unfold DesiredQ AStar
    linarith only [ht, hc]
  exact hf hdes

end QInputQSection

end
end Oai14Gap

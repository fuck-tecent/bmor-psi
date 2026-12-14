import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.VendorBdg.CriticalBoundCore


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/CriticalBound.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
open Finset Polynomial

namespace GoldbachVMVT


/-- The power used to normalize the grade of a mixed mean value. -/
noncomputable def congruencingNormalization (k r : ℕ) : ℝ :=
  ((k : ℝ) - 1) / ((r : ℝ) * ((k : ℝ) - r))

theorem congruencingNormalization_bounds {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    0 < congruencingNormalization k r ∧ congruencingNormalization k r ≤ 1 := by
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hd₁ : 1 ≤ (k : ℝ) - r := by
    rw [← Nat.cast_sub hrk.le]
    exact_mod_cast (show 1 ≤ k - r by omega)
  have hd : 0 < (r : ℝ) * ((k : ℝ) - r) :=
    mul_pos (zero_lt_one.trans_le hr₁) (zero_lt_one.trans_le hd₁)
  unfold congruencingNormalization
  refine ⟨div_pos (by linarith) hd, (div_le_one hd).2 ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) (sub_nonneg.mpr hd₁)]

theorem congruencingNormalization_one {k : ℕ} (hk : 2 ≤ k) :
    congruencingNormalization k 1 = 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [congruencingNormalization, Nat.cast_one, one_mul] using
    div_self (show (k : ℝ) - 1 ≠ 0 by linarith)

theorem congruencingNormalization_complement {k r : ℕ} (hrk : r ≤ k) :
    congruencingNormalization k (k - r) = congruencingNormalization k r := by
  unfold congruencingNormalization
  rw [Nat.cast_sub hrk, show (k : ℝ) - ((k : ℝ) - r) = r by ring, mul_comm]

/-- The new modulus exponent obtained by rounding the grade-dependent scale up. -/
def congruencingScale (k b r : ℕ) : ℕ :=
  ((k - r + 1) * b) ⌈/⌉ r

private theorem mul_ceilDiv_lt_add {n r : ℕ} (hr : 0 < r) :
    r * (n ⌈/⌉ r) < n + r := by
  rw [Nat.ceilDiv_eq_add_pred_div, mul_comm]
  exact (Nat.div_mul_le_self _ _).trans_lt (by omega)

theorem congruencingScale_one {k b : ℕ} (hk : 1 ≤ k) :
    congruencingScale k b 1 = k * b := by
  simp [congruencingScale, Nat.sub_add_cancel hk]

theorem le_congruencingScale {k b r a : ℕ} (hr : 0 < r)
    (ha : r * a ≤ (k - r + 1) * b) : a ≤ congruencingScale k b r := by
  apply Nat.le_of_mul_le_mul_left ?_ hr
  exact ha.trans (le_smul_ceilDiv hr)

theorem congruencingScale_bounds {k b r : ℕ} (hr : 1 ≤ r) (hrk : r < k) :
    (b : ℝ) ≤ congruencingGradeWeight k r * (congruencingScale k b r : ℝ) ∧
      congruencingScale k b r ≤ k * b := by
  have hr₀ : 0 < r := by omega
  have hlo : (k - r + 1) * b ≤ r * congruencingScale k b r := le_smul_ceilDiv hr₀
  have hdenom : 0 < (k : ℝ) - r + 1 := by
    have hkr : (r : ℝ) < k := by exact_mod_cast hrk
    linarith
  constructor
  · rw [congruencingGradeWeight, div_mul_eq_mul_div]
    apply (le_div_iff₀ hdenom).2
    have hreal : (((k - r + 1 : ℕ) * b : ℕ) : ℝ) ≤
        ((r * congruencingScale k b r : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast [Nat.cast_sub hrk.le] at hreal
    simpa only [mul_comm (b : ℝ)] using hreal
  · unfold congruencingScale
    apply (ceilDiv_le_iff_le_mul hr₀).2
    calc
      _ ≤ k * b := Nat.mul_le_mul_right b (by omega)
      _ ≤ r * (k * b) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (k * b) hr

/-- The rounded modulus also satisfies the grade hypothesis at the preceding grade. -/
theorem congruencingScale_admissible {k b r : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hrk : r < k) (hkb : k ≤ b) (hd : (k : ℝ) * d < (b : ℝ)) :
    d < (congruencingScale k b r : ℝ) ∧
      (r - 1) * congruencingScale k b r ≤ (k - (r - 1) + 1) * b := by
  have hr₀ : 0 < r := by omega
  let n := (k - r + 1) * b
  let c := congruencingScale k b r
  have hlo : n ≤ r * c := le_smul_ceilDiv hr₀
  have hhi : r * c < n + r := mul_ceilDiv_lt_add hr₀
  constructor
  · have hbn : b ≤ n := by
      dsimp [n]
      simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ k - r + 1 by omega)
    have hbk : b ≤ k * c := (hbn.trans hlo).trans (Nat.mul_le_mul_right c hrk.le)
    have hreal : (b : ℝ) ≤ (k : ℝ) * (c : ℝ) := by exact_mod_cast hbk
    exact lt_of_mul_lt_mul_left (hd.trans_le hreal) (Nat.cast_nonneg _)
  · have hsum : n + b = (k - (r - 1) + 1) * b := by
      dsimp only [n]
      conv_lhs => arg 2; rw [← one_mul b]
      rw [← add_mul]
      congr 1
      omega
    change (r - 1) * c ≤ _
    calc
      _ ≤ r * c := Nat.mul_le_mul_right c (by omega)
      _ ≤ n + b := by omega
      _ = _ := hsum

/-- The congruence loss incurred by removing a term from the available exponent
is at most that term divided by the grade and rounded up. -/
theorem congruencingScale_gap {k b r a loss : ℕ} (hr : 0 < r)
    (ha : r * a ≤ (k - r + 1) * b) :
    let B' := (k - r + 1) * b - (r * a + loss)
    let H' := B' ⌈/⌉ r
    a + H' ≤ congruencingScale k b r ∧
      congruencingScale k b r - (a + H') ≤ loss ⌈/⌉ r ∧
      r * (congruencingScale k b r - (a + H')) < loss + r := by
  let n := (k - r + 1) * b
  let B' := n - (r * a + loss)
  let H' := B' ⌈/⌉ r
  let c := congruencingScale k b r
  have hn : n ≤ r * c := le_smul_ceilDiv hr
  have hH : B' ≤ r * H' := le_smul_ceilDiv hr
  have hL : loss ≤ r * (loss ⌈/⌉ r) := le_smul_ceilDiv hr
  have haH : a + H' ≤ c := by
    have hac : a ≤ c := le_congruencingScale hr ha
    have hdiff : r * (c - a) = r * c - r * a := Nat.mul_sub_left_distrib _ _ _
    have hceil : H' ≤ c - a := (ceilDiv_le_iff_le_mul hr).2 (by
      rw [hdiff]
      dsimp only [B']
      omega)
    omega
  have hc : c ≤ a + H' + loss ⌈/⌉ r := by
    apply (ceilDiv_le_iff_le_mul hr).2
    rw [Nat.mul_add, Nat.mul_add]
    dsimp only [B'] at hH
    omega
  have hgap : c - (a + H') ≤ loss ⌈/⌉ r := by omega
  exact ⟨haH, hgap, (Nat.mul_le_mul_left r hgap).trans_lt (mul_ceilDiv_lt_add hr)⟩

/-- The normalized mixed moment from Wooley's (3.24). -/
noncomputable def normalizedCongruencingEnergy (k r : ℕ) (D X : ℝ) : ℝ :=
  (X / D) ^ congruencingNormalization k r

theorem normalizedCongruencingEnergy_nonneg (k r : ℕ) {D X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X) :
    0 ≤ normalizedCongruencingEnergy k r D X :=
  Real.rpow_nonneg (div_nonneg hX hD) _

theorem normalizedCongruencingEnergy_one {k : ℕ} (hk : 2 ≤ k) (D X : ℝ) :
    normalizedCongruencingEnergy k 1 D X = X / D := by
  rw [normalizedCongruencingEnergy, congruencingNormalization_one hk, Real.rpow_one]

theorem normalizedCongruencingEnergy_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r < k)
    {D X A : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X) (hA : 1 ≤ A) (h : X / D ≤ A) :
    normalizedCongruencingEnergy k r D X ≤ A := by
  obtain ⟨hpos, hle⟩ := congruencingNormalization_bounds hr hrk
  unfold normalizedCongruencingEnergy
  exact (Real.rpow_le_rpow (div_nonneg hX hD) h hpos.le).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA hle)

private theorem div_le_mul_rpow_of_le {D X Y Z C θ : ℝ}
    (hD : 0 < D) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : X ≤ C * Y ^ θ * Z ^ (1 - θ)) :
    X / D ≤ C * (Y / D) ^ θ * (Z / D) ^ (1 - θ) := by
  have hp : D ^ θ * D ^ (1 - θ) = D := by
    rw [← Real.rpow_add hD, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  calc
    _ ≤ (C * Y ^ θ * Z ^ (1 - θ)) / D := div_le_div_of_nonneg_right h hD.le
    _ = (C * Y ^ θ * Z ^ (1 - θ)) / (D ^ θ * D ^ (1 - θ)) := by rw [hp]
    _ = C * (Y / D) ^ θ * (Z / D) ^ (1 - θ) := by
      rw [Real.div_rpow hY hD.le, Real.div_rpow hZ hD.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Wooley's (8.4), with an explicit constant before and after normalization. -/
theorem normalizedCongruencingEnergy_next {k r : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    {D X Y Z C : ℝ} (hD : 0 < D) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hC : 1 ≤ C)
    (h : let θ := 1 / ((k : ℝ) - r + 1)
      X ≤ C * Y ^ θ * Z ^ (1 - θ)) :
    normalizedCongruencingEnergy k r D X ≤ C *
      normalizedCongruencingEnergy k (k - r) D Y ^ (1 / ((k : ℝ) - r + 1)) *
      normalizedCongruencingEnergy k (r - 1) D Z ^ (((r : ℝ) - 1) / r) := by
  let θ := 1 / ((k : ℝ) - r + 1)
  let w := congruencingNormalization k r
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr₁ : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hkr : (r : ℝ) < k := by exact_mod_cast hrk
  have hd₀ : 0 < (k : ℝ) - r := by linarith
  have hd₁ : 0 < (k : ℝ) - r + 1 := by linarith
  obtain ⟨hw₀, hw₁⟩ := congruencingNormalization_bounds (by omega : 1 ≤ r) hrk
  have hy : 0 ≤ Y / D := div_nonneg hY hD.le
  have hz : 0 ≤ Z / D := div_nonneg hZ hD.le
  have hZ' : (1 - θ) * w =
      congruencingNormalization k (r - 1) * (((r : ℝ) - 1) / r) := by
    simp only [w, θ, congruencingNormalization, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
    rw [show (k : ℝ) - ((r : ℝ) - 1) = (k : ℝ) - r + 1 by ring]
    field_simp [hr₀.ne', (sub_pos.mpr hr₁).ne', hd₀.ne', hd₁.ne']
    ring
  change X ≤ C * Y ^ θ * Z ^ (1 - θ) at h
  have hraw := div_le_mul_rpow_of_le hD hY hZ h
  have hraised := Real.rpow_le_rpow (div_nonneg hX hD.le) hraw hw₀.le
  change (X / D) ^ w ≤ _
  calc
    _ ≤ (C * (Y / D) ^ θ * (Z / D) ^ (1 - θ)) ^ w := hraised
    _ = C ^ w * normalizedCongruencingEnergy k (k - r) D Y ^ θ *
        normalizedCongruencingEnergy k (r - 1) D Z ^ (((r : ℝ) - 1) / r) := by
      rw [Real.mul_rpow (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hy _))
        (Real.rpow_nonneg hz _), Real.mul_rpow (zero_le_one.trans hC) (Real.rpow_nonneg hy _),
        ← Real.rpow_mul hy, ← Real.rpow_mul hz, hZ']
      simp only [normalizedCongruencingEnergy, congruencingNormalization_complement hrk.le,
        ← Real.rpow_mul hy, ← Real.rpow_mul hz, w, mul_comm θ]
    _ ≤ _ := by
      have hcost : C ^ w ≤ C := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hw₁
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg (Real.rpow_nonneg hy _) _))
        (Real.rpow_nonneg (Real.rpow_nonneg hz _) _)

/-- Wooley's (8.5), using a separate factor for the gain from the pure moment. -/
theorem normalizedCongruencingEnergy_base {k : ℕ} (hk : 2 ≤ k)
    {D X Y U C G : ℝ} (hD : 0 < D) (hY : 0 ≤ Y) (hU : 0 ≤ U) (hC : 1 ≤ C) (hG : 0 ≤ G)
    (h : X ≤ C * Y ^ (1 / (k : ℝ)) * U ^ (1 - 1 / (k : ℝ)))
    (hpure : U / D ≤ C * G) :
    normalizedCongruencingEnergy k 1 D X ≤ C ^ 2 * G ^ (1 - 1 / (k : ℝ)) *
      normalizedCongruencingEnergy k (k - 1) D Y ^ congruencingGradeWeight k 1 := by
  let θ : ℝ := 1 / (k : ℝ)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hθ₀ : 0 ≤ θ := (one_div_pos.mpr hk₀).le
  have hθ₁ : θ ≤ 1 := (div_le_one hk₀).2 (by linarith)
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hcomp : 1 - θ ≤ 1 := by linarith
  have hy : 0 ≤ (Y / D) ^ θ := Real.rpow_nonneg (div_nonneg hY hD.le) _
  have hcost : C ^ (1 - θ) ≤ C := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hcomp
  have hweight : congruencingGradeWeight k 1 = θ := by
    simp only [congruencingGradeWeight, Nat.cast_one, sub_add_cancel, θ]
  unfold normalizedCongruencingEnergy
  rw [congruencingNormalization_complement (show 1 ≤ k by omega),
    congruencingNormalization_one hk, Real.rpow_one, Real.rpow_one, hweight]
  calc
    _ ≤ C * (Y / D) ^ θ * (U / D) ^ (1 - θ) := div_le_mul_rpow_of_le hD hY hU h
    _ ≤ C * (Y / D) ^ θ * (C * G) ^ (1 - θ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hU hD.le) hpure
        (sub_nonneg.mpr hθ₁)) (mul_nonneg hc hy)
    _ = (C * (Y / D) ^ θ * G ^ (1 - θ)) * C ^ (1 - θ) := by
      rw [Real.mul_rpow hc hG]
      ring
    _ ≤ (C * (Y / D) ^ θ * G ^ (1 - θ)) * C :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg (mul_nonneg hc hy) (Real.rpow_nonneg hG _))
    _ = _ := by ring

end GoldbachVMVT

open Finset Polynomial
open scoped BigOperators

namespace GoldbachVMVT

private theorem weightEnergy_character_mul {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) (a : Fin k → ZMod Q) (w : A → ℂ) :
    weightEnergy (fun i => w i * character a (v i)) = weightEnergy w := by
  simp only [weightEnergy, norm_mul, norm_character, mul_one]

private theorem restrictWeight_character_mul {k Q : ℕ} [NeZero Q] {A K : Type*} [DecidableEq K]
    (v : A → Fin k → ZMod Q) (a : Fin k → ZMod Q) (w : A → ℂ) (q : A → K) (e : K) :
    restrictWeight q (fun i => w i * character a (v i)) e =
      fun i => restrictWeight q w e i * character a (v i) := by
  funext i
  simp only [restrictWeight, ite_mul, zero_mul]

private theorem normalizedWeight_character_mul {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) (a : Fin k → ZMod Q) (w : A → ℂ) :
    normalizedWeight (fun i => w i * character a (v i)) =
      fun i => normalizedWeight w i * character a (v i) := by
  funext i
  simp only [normalizedWeight, weightEnergy_character_mul]
  ring

/-- Insert an auxiliary phase on one coarse class and refine it using the auxiliary estimate. -/
theorem class_mixedMoment_le_of_auxiliary {k Q l T : ℕ} [NeZero Q] [NeZero T]
    {A V D J K : Type*} [Fintype A] [Fintype V] [Fintype J] [Fintype K]
    [DecidableEq D] [DecidableEq J] [DecidableEq K]
    (v : A → Fin k → ZMod Q) (t : V → Fin k → ZMod Q) (u : A → Fin l → ZMod T)
    (coarse : A → D) (fine : A → J) (q : A → K) (red : J → D) (embed : K → J) (d : D)
    (he : Function.Injective embed) (hred : ∀ i, red (fine i) = coarse i)
    (hcoarse : ∀ e, red (embed e) = d) (hq : ∀ i, coarse i = d → embed (q i) = fine i)
    (w : A → ℂ) (z : V → ℂ) (r s : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (xy : MomentPairs r A) (uv : MomentPairs s V),
      tupleWeight (normalizedWeight (restrictWeight coarse w d)) xy ≠ 0 →
      tupleWeight z uv ≠ 0 → tupleDifference v xy + tupleDifference t uv = 0 →
      tupleDifference u xy = 0)
    (haux : ∀ a : Fin k → ZMod Q,
      let W := fun i => restrictWeight coarse w d i * character a (v i)
      finiteMoment (fun b => ‖weightedSpectrum u (normalizedWeight W) b‖) r ≤
        C * restrictedMoment u q W r) :
    classMass coarse w d * mixedMoment v t (normalizedWeight (restrictWeight coarse w d)) z r s ≤
      C * ∑ j ∈ (univ : Finset J).filter (fun j => red j = d),
        classMass fine w j * mixedMoment v t (normalizedWeight (restrictWeight fine w j)) z r s := by
  classical
  let W := restrictWeight coarse w d
  let S := (univ : Finset J).filter fun j => red j = d
  let M (j : J) := classMass fine w j * mixedMoment v t (normalizedWeight (restrictWeight fine w j)) z r s
  have hM (j : J) : 0 ≤ M j := by
    exact mul_nonneg (classMass_nonneg _ _ _)
      (div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
  change classMass coarse w d * mixedMoment v t (normalizedWeight W) z r s ≤
    C * ∑ j ∈ S, M j
  by_cases hW : weightEnergy W = 0
  · have hz : classMass coarse w d = 0 := by
      change weightEnergy W / weightEnergy w = 0
      rw [hW, zero_div]
    rw [hz, zero_mul]
    exact mul_nonneg hC (sum_nonneg fun j _ => hM j)
  have hm (e : K) : restrictWeight q W e = restrictWeight fine w (embed e) := by
    funext i
    by_cases hi : coarse i = d
    · have hl : q i = e ↔ fine i = embed e := by
        rw [← hq i hi]
        exact he.eq_iff.symm
      simp [W, restrictWeight, hi, hl]
    · have hne : fine i ≠ embed e := by
        intro hn
        exact hi ((hred i).symm.trans ((congrArg red hn).trans (hcoarse e)))
      simp [W, restrictWeight, hi, hne]
  have hw' : ∀ (e : K) (_ : e ∈ (univ : Finset K)) (i : A),
      normalizedWeight W i = 0 → normalizedWeight (restrictWeight q W e) i = 0 := by
    intro e _ i hi
    have hsqrt : (Real.sqrt (weightEnergy W) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (weightEnergy_nonneg _) (Ne.symm hW)))
    have hz : W i = 0 := (div_eq_zero_iff.mp hi).resolve_right hsqrt
    simp [normalizedWeight, restrictWeight, hz]
  have haux' (a : Fin k → ZMod Q) :
      (frequencyMean fun b => ‖weightedSpectrum u
        (fun i => normalizedWeight W i * character a (v i)) b‖ ^ (2 * r)) ≤
        C * ∑ e : K, classMass q W e * (frequencyMean fun b =>
          ‖weightedSpectrum u
            (fun i => normalizedWeight (restrictWeight q W e) i * character a (v i)) b‖ ^ (2 * r)) := by
    have ha := haux a
    unfold restrictedMoment finiteMoment classSpectrum at ha
    simp_rw [normalizedWeight_character_mul, classMass, restrictWeight_character_mul,
      normalizedWeight_character_mul, weightEnergy_character_mul] at ha
    exact ha
  have hsplit := mixedMoment_le_of_auxiliary_estimate v t u (normalizedWeight W) z r s
    univ (fun e => normalizedWeight (restrictWeight q W e)) (classMass q W) C h hw' haux'
  have hmass (e : K) : classMass coarse w d * classMass q W e = classMass fine w (embed e) := by
    rw [classMass, classMass, classMass]
    change weightEnergy W / weightEnergy w *
        (weightEnergy (restrictWeight q W e) / weightEnergy W) = _
    rw [hm, div_mul_div_comm, mul_comm (weightEnergy W), mul_div_mul_right _ _ hW]
  have hsum : (∑ e : K, M (embed e)) ≤ ∑ j ∈ S, M j := by
    rw [← sum_image (f := M) (s := (univ : Finset K)) he.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hM j)
    intro j hj
    obtain ⟨e, _, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, hcoarse e⟩
  calc
    _ ≤ classMass coarse w d * (C * ∑ e : K, classMass q W e *
        mixedMoment v t (normalizedWeight (restrictWeight q W e)) z r s) :=
      mul_le_mul_of_nonneg_left hsplit (classMass_nonneg _ _ _)
    _ = C * ∑ e : K, M (embed e) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro e _
      rw [← mul_assoc, hmass, hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC

/-- The higher digits of one fixed lower residue class as a residue modulo the full power. -/
def primePowerDigitEmbed {p a b : ℕ} (d : ZMod (p ^ a))
    (e : ZMod (p ^ (b - a))) : ZMod (p ^ b) :=
  ((p : ℤ) ^ a * (e.val : ℤ) + (d.val : ℤ) : ℤ)

theorem primePowerDigitEmbed_reduction {p a b : ℕ} [NeZero p] (hab : a ≤ b)
    (d : ZMod (p ^ a)) (e : ZMod (p ^ (b - a))) :
    primePowerReduction (p := p) hab (primePowerDigitEmbed d e) = d := by
  change primePowerReduction (p := p) hab (primePowerResidue p b _) = d
  rw [primePowerReduction_residue]
  unfold primePowerResidue
  rw [← Nat.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

theorem primePowerDigitEmbed_injective {p a b : ℕ} [NeZero p] (hab : a ≤ b)
    (d : ZMod (p ^ a)) :
    Function.Injective (primePowerDigitEmbed (b := b) d) := by
  intro e f hef
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp hef
  have hbase : (p : ℤ) ^ b = (p : ℤ) ^ a * (p : ℤ) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [Nat.cast_pow, hbase] at h
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he := Int.ModEq.mul_left_cancel' (pow_ne_zero a hn) (h.add_right_cancel' _)
  have hev := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (b - a))).mpr (by
    simpa only [Nat.cast_pow] using he)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hev

theorem primePowerDigitEmbed_coordinate {p a b : ℕ} [NeZero p] (hab : a ≤ b)
    (d : ZMod (p ^ a)) {x : ℤ} (hx : primePowerResidue p a x = d) :
    primePowerDigitEmbed (b := b) d
      (primePowerResidue p (b - a) (primePowerCoordinate p a d.val x)) = primePowerResidue p b x := by
  let y := primePowerCoordinate p a (d.val : ℤ) x
  let e := primePowerResidue p (b - a) y
  have hy : x = (p : ℤ) ^ a * y + d.val :=
    primePowerCoordinate_spec ((intCast_primePower_eq_residue_iff d).mp hx)
  have he : y ≡ (e.val : ℤ) [ZMOD (p : ℤ) ^ (b - a)] :=
    (intCast_primePower_eq_residue_iff e).mp rfl
  have h := (he.mul_left' (c := (p : ℤ) ^ a)).add_right (d.val : ℤ)
  rw [← hy, ← pow_add, Nat.add_sub_of_le hab, ← Nat.cast_pow] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr h.symm

/-- The residue-valued phase of an integer polynomial system spaced to depth c. -/
noncomputable def spacedMomentPhase {A : Type*} (p B k c : ℕ)
    (x : A → ℤ) (g : Fin k → Polynomial ℤ) (i : A) (j : Fin k) : ZMod (p ^ B) :=
  ((X ^ (j.val + 1) + Polynomial.C ((p : ℤ) ^ c) * g j).eval (x i) : ℤ)

private theorem mixedMoment_zero_right {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) (w : A → ℂ) (s : ℕ) :
    mixedMoment v (fun _ : Unit => (0 : Fin k → ZMod Q)) w (fun _ => 0) s 0 =
      finiteMoment (fun a => ‖weightedSpectrum v w a‖) s := by
  simp [mixedMoment, frequencyMean, finiteMoment]

/-- The concentration inequality for a lower modulus lifts from one residue depth to a finer one. -/
theorem restrictedMoment_transfer_spaced {p B k c h H : ℕ} [NeZero p]
    (hp : p.Prime) (hB : 0 < B) (hc : 0 < c) (hsize : k * h ≤ B) (hhH : h ≤ H)
    {A : Type*} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin k → Polynomial ℤ)
    (s : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (haux : ∀ (y : A → ℤ) (W : A → ℂ) (G : Fin k → Polynomial ℤ),
      let u := spacedMomentPhase p (B - k * h) k (c + h) y G
      finiteMoment (fun b => ‖weightedSpectrum u (normalizedWeight W) b‖) s ≤
        M * restrictedMoment u (primePowerResidue p (H - h) ∘ y) W s) :
    let v := spacedMomentPhase p B k c x g
    restrictedMoment v (primePowerResidue p h ∘ x) w s ≤
      M * restrictedMoment v (primePowerResidue p H ∘ x) w s := by
  classical
  let v := spacedMomentPhase p B k c x g
  let qh := primePowerResidue p h ∘ x
  let qH := primePowerResidue p H ∘ x
  let red := primePowerReduction (p := p) hhH
  let F (j : ZMod (p ^ H)) :=
    classMass qH w j * finiteMoment (fun a => ‖classSpectrum v qH w j a‖) s
  have hlocal (d : ZMod (p ^ h)) :
      classMass qh w d * finiteMoment (fun a => ‖classSpectrum v qh w d a‖) s ≤
        M * ∑ j ∈ univ.filter (fun j => red j = d), F j := by
    let y := primePowerCoordinate p h (d.val : ℤ) ∘ x
    let q := primePowerResidue p (H - h) ∘ y
    obtain ⟨G, hG⟩ := transferSpacedMoments hp hB hc hsize (d.val : ℤ) g
    let u := spacedMomentPhase p (B - k * h) k (c + h) y G
    have hy {i : A} (hi : qh i = d) : x i = (p : ℤ) ^ h * y i + d.val :=
      primePowerCoordinate_spec ((intCast_primePower_eq_residue_iff d).mp hi)
    have hcond (xy : MomentPairs s A) (uv : MomentPairs 0 Unit)
        (hxy : tupleWeight (normalizedWeight (restrictWeight qh w d)) xy ≠ 0)
        (_ : tupleWeight (fun _ => 0) uv ≠ 0)
        (hsum : tupleDifference v xy + tupleDifference (fun _ : Unit => 0) uv = 0) :
        tupleDifference u xy = 0 := by
      have hsupport (f : Fin s → A) (hn : (∏ i, normalizedWeight (restrictWeight qh w d) (f i)) ≠ 0)
          (i : Fin s) : qh (f i) = d := by
        by_contra! hi
        exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp [normalizedWeight, restrictWeight, hi]))
      have hx i := hy (hsupport xy.1 (left_ne_zero_of_mul hxy) i)
      have hY i := hy (hsupport xy.2 (fun he => hxy (by simp [tupleWeight, he])) i)
      have hn : (∑ i, v (xy.1 i)) = ∑ i, v (xy.2 i) := by
        simpa [tupleDifference, sub_eq_zero] using hsum
      have hdvd (j : Fin k) : (p : ℤ) ^ B ∣ momentDifference
          (y ∘ xy.1) (y ∘ xy.2)
          ((X ^ (j.val + 1) + Polynomial.C ((p : ℤ) ^ c) * g j).comp
            (Polynomial.C ((p : ℤ) ^ h) * X + Polynomial.C (d.val : ℤ))) := by
        have hj := congrFun hn j
        simp only [Finset.sum_apply] at hj
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [momentDifference, Int.cast_sub, Int.cast_sum, Function.comp_apply,
          eval_comp, eval_add, eval_mul, eval_C, eval_X, ← hx, ← hY]
        exact sub_eq_zero.mpr (by
          simpa only [v, spacedMomentPhase, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hj.symm)
      have hd := hG (y ∘ xy.1) (y ∘ xy.2) hdvd
      funext j
      have hh := hd j
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
      simp only [momentDifference, Int.cast_sub, Int.cast_sum, Function.comp_apply, sub_eq_zero] at hh
      simpa only [tupleDifference, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply, u,
        spacedMomentPhase, sub_eq_zero] using hh.symm
    have hmain := class_mixedMoment_le_of_auxiliary v (fun _ : Unit => 0) u qh qH q red
      (primePowerDigitEmbed d) d (primePowerDigitEmbed_injective hhH d)
      (fun i => primePowerReduction_residue hhH (x i)) (primePowerDigitEmbed_reduction hhH d)
      (fun i hi => primePowerDigitEmbed_coordinate hhH d hi) w (fun _ => 0) s 0 M hM hcond
      (fun a => haux y _ G)
    simpa only [mixedMoment_zero_right, classSpectrum, F] using hmain
  change (∑ d, classMass qh w d * finiteMoment (fun a => ‖classSpectrum v qh w d a‖) s) ≤
    M * ∑ j, F j
  calc
    _ ≤ ∑ d, M * ∑ j ∈ univ.filter (fun j => red j = d), F j := sum_le_sum fun d _ => hlocal d
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp

end GoldbachVMVT

namespace GoldbachVMVT

theorem congruencing_start_budget {k n B : ℕ} (hk : 0 < k)
    (hB : 8 * k ^ 2 * (k ^ 2) ^ n ≤ B) :
    let J := 8 * k ^ 2 * (k ^ 2) ^ n
    let θ := B ⌈/⌉ J
    let H := B ⌈/⌉ k
    (k ^ 2) ^ n * θ ≤ H / k := by
  classical
  let J := 8 * k ^ 2 * (k ^ 2) ^ n
  let θ := B ⌈/⌉ J
  let H := B ⌈/⌉ k
  have hJ : 0 < J := by dsimp [J]; positivity
  have hsmall : J * θ < B + J := mul_ceilDiv_lt_add hJ
  have hJθ : J * θ = 8 * (k ^ 2 * ((k ^ 2) ^ n * θ)) := by dsimp only [J, θ]; ring
  have hsmall' : k ^ 2 * ((k ^ 2) ^ n * θ) ≤ B := by
    rw [hJθ] at hsmall
    change J ≤ B at hB
    omega
  have hH : B ≤ k * H := le_smul_ceilDiv hk
  change (k ^ 2) ^ n * θ ≤ H / k
  rw [Nat.le_div_iff_mul_le hk]
  apply Nat.le_of_mul_le_mul_left ?_ hk
  calc
    _ = k ^ 2 * ((k ^ 2) ^ n * θ) := by ring
    _ ≤ B := hsmall'
    _ ≤ k * H := hH

/-- Rounding the starting modulus exponent up preserves every fixed lower bound
once the outer modulus exponent is sufficiently large. -/
theorem le_ceilDiv_of_mul_le {B J T : ℕ} (hJ : 0 < J) (hT : J * T ≤ B) :
    T ≤ B ⌈/⌉ J :=
  Nat.le_of_mul_le_mul_left (hT.trans (le_smul_ceilDiv hJ)) hJ

theorem congruencing_eventual_start_lower {J : ℕ} (hJ : 0 < J) (t : ℝ) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → t < (↑(B ⌈/⌉ J) : ℝ) := by
  obtain ⟨T, hT⟩ := exists_nat_gt t
  refine ⟨J * T, fun B hB => hT.trans_le ?_⟩
  exact_mod_cast le_ceilDiv_of_mul_le hJ hB

/-- Exponent budget for absorbing the loss from the lower-degree estimate
and the fixed congruence refinement into the gain from one step. -/
theorem congruencing_step_cost {k : ℕ} (hk : 0 < k) {P C₁ ε b ℓ : ℝ}
    (hP : 1 < P) (hC₁ : 1 ≤ C₁)
    (hbudget : Real.log C₁ / Real.log P + ℓ ≤ ε * b / (8 * (k : ℝ))) :
    (C₁ * P ^ (ℓ + (ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * b))) ^ k ≤ P ^ (ε * b / 4) := by
  have hp := zero_lt_one.trans hP
  have hlog := Real.log_pos hP
  have hc := zero_lt_one.trans_le hC₁
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hp _)).1
  rw [Real.log_pow, Real.log_mul hc.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp,
    Real.log_rpow hp]
  have hbudget' := mul_le_mul_of_nonneg_right hbudget hlog.le
  rw [add_mul, div_mul_cancel₀ _ hlog.ne', div_mul_eq_mul_div] at hbudget'
  have hbudget'' := (le_div_iff₀ (show 0 < 8 * (k : ℝ) by positivity)).1 hbudget'
  have hexp :
      (k : ℝ) * ((ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * b) * Real.log P) =
        ε * b * Real.log P / 8 := by
    field_simp [hk'.ne']
  have hprod : (k : ℝ) * (Real.log C₁ + ℓ * Real.log P) * 8 ≤ ε * b * Real.log P := by
    linarith only [hbudget'']
  linarith only [hexp, hprod]

end GoldbachVMVT

namespace GoldbachVMVT

/-- Close the fixed modulus estimate from the lower-degree transfer, ordinary
Hölder, and the strong induction bounds for the restricted pure moments. -/
theorem congruencing_fixed_modulus_bound
    (F : ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ)
    {k H θ ν n : ℕ} {P ε D C₁ ℓ : ℝ}
    (hk : 2 ≤ k) (hP : 2 ≤ P) (hε : 0 < ε) (hD : 0 < D) (hC₁ : 1 ≤ C₁) (hℓ : 0 ≤ ℓ)
    (hF : ∀ b, 0 ≤ F b) (hK : ∀ r a b, 0 ≤ K r a b)
    (hν : (criticalIndex k : ℝ) + 2 ≤ ε * (k : ℝ) * (ν : ℝ))
    (hθ : criticalIndex k + 1 ≤ θ)
    (hd : (ν : ℝ) + 1 ≤ (θ : ℝ) / (4 * (k : ℝ) ^ 2))
    (hbudget : (k ^ 2) ^ n * θ ≤ H / k)
    (hcost : Real.log C₁ / Real.log P + ℓ ≤ ε * ((k : ℝ) * ((θ : ℝ) / (4 * (k : ℝ) ^ 2))) / (8 * (k : ℝ)))
    (hn : (criticalIndex k : ℝ) + 2 < ε / 4 * (n : ℝ))
    (hpure : ∀ b : ℕ, ν ≤ b → b ≤ H → F b ≤ D * P ^ (-ε * (k : ℝ) * (b : ℝ)))
    (hinit : F 0 ≤ (2 : ℝ) ^ criticalIndex k *
      (F ν + P ^ ((criticalIndex k : ℝ) * (θ : ℝ)) * K 1 θ θ))
    (hterminal : ∀ r a b : ℕ, 1 ≤ r → r < k → ν ≤ a → ν ≤ b → a ≤ H → b ≤ H →
      K r a b ≤ max (F a) (F b))
    (htransfer : ∀ r a b : ℕ, 1 ≤ r → r < k → (θ : ℝ) / (4 * (k : ℝ) ^ 2) < a →
      (k : ℝ) * ((θ : ℝ) / (4 * (k : ℝ) ^ 2)) < b → k * b ≤ H →
      r * a ≤ (k - r + 1) * b →
      K r a b ≤ (C₁ * P ^ (ℓ + (ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * (b : ℝ)))) *
        K r (congruencingScale k b r) b)
    (hgrade : ∀ r b : ℕ, 2 ≤ r → r < k →
      let β := 1 / ((k : ℝ) - r + 1)
      let b' := congruencingScale k b r
      K r b' b ≤ K (k - r) b b' ^ β * K (r - 1) b' b ^ (1 - β))
    (hbase : ∀ b : ℕ,
      K 1 (k * b) b ≤ K (k - 1) b (k * b) ^ (1 / (k : ℝ)) *
        F b ^ (1 - 1 / (k : ℝ))) :
    F 0 ≤ D := by
  let s := criticalIndex k
  let d := (θ : ℝ) / (4 * (k : ℝ) ^ 2)
  let W := H / k
  let E (r a b : ℕ) := normalizedCongruencingEnergy k r D (K r a b)
  let C (b : ℕ) := C₁ * P ^ (ℓ + (ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * (b : ℝ)))
  have hk₀ : 0 < k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀' : (0 : ℝ) < k := by linarith
  have hp : 1 < P := by linarith
  have hp₀ : 0 < P := by linarith
  have hp₁ : 1 ≤ P := hp.le
  have hneg (b : ℕ) : -ε * (k : ℝ) * (b : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hd₀ : 0 ≤ d := by positivity
  have hd₁ : 1 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg ν)).trans hd
  have hνd : (ν : ℝ) ≤ d := (by linarith [hd])
  have hW : W * k ≤ H := Nat.div_mul_le_self _ _
  have hWH : W ≤ H := (by
    simpa only [mul_one] using Nat.mul_le_mul_left W (show 1 ≤ k by omega) : W ≤ W * k).trans hW
  have hθW : θ ≤ W := (by
    simpa only [one_mul] using Nat.mul_le_mul_right θ
      (Nat.one_le_pow _ _ (pow_pos hk₀ _)) : θ ≤ (k ^ 2) ^ n * θ).trans hbudget
  have hθH := hθW.trans hWH
  have hdθ : (k : ℝ) ^ 2 * d < (θ : ℝ) := by
    have hθ₁ : (0 : ℝ) < θ := by exact_mod_cast (show 0 < θ by omega)
    have he : (k : ℝ) ^ 2 * d = (θ : ℝ) / 4 := by
      dsimp only [d]
      field_simp
    rw [he]
    linarith
  have hk₁ : (1 : ℝ) ≤ k := by linarith
  have hdk : d ≤ (k : ℝ) * d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hd₀
  have hdk₂ : (k : ℝ) * d ≤ (k : ℝ) ^ 2 * d := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁ hk₀'.le) hd₀
  have hνθ : ν ≤ θ := by exact_mod_cast (hνd.trans (hdk.trans (hdk₂.trans hdθ.le)))
  have hE r a b : 0 ≤ E r a b := normalizedCongruencingEnergy_nonneg _ _ hD.le (hK _ _ _)
  have hC b : 1 ≤ C b := hC₁.trans (le_mul_of_one_le_right (zero_le_one.trans hC₁)
    (Real.one_le_rpow hp₁ (by positivity)))
  have hstep (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < (a : ℝ))
      (hb : (k : ℝ) * d < (b : ℝ)) (hgrade₀ : r * a ≤ (k - r + 1) * b)
      (hB : k * b ≤ W) :
      ∃ j b' : ℕ, 1 ≤ j ∧ j ≤ r ∧ (b : ℝ) ≤ congruencingGradeWeight k j * b' ∧
        b' ≤ k * b ∧ E r a b ≤ (1 : ℝ) * E (k - j) b b' ^ congruencingGradeWeight k j *
          P ^ (-(ε / 4) * (b : ℝ)) := by
    have hkb : k ≤ b := by
      have h : (k : ℝ) ≤ (k : ℝ) * d := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ hk₀'.le
      exact_mod_cast h.trans hb.le
    have hkbH : k * b ≤ H := hB.trans hWH
    have hbH : b ≤ H := (by
      simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ k by omega) :
      b ≤ k * b).trans hkbH
    have hνb : ν ≤ b := by exact_mod_cast (hνd.trans (hdk.trans hb.le))
    have hb₀ (a : ℕ) (ha : d < (a : ℝ)) (haB : a ≤ k * b) :
        E 1 a b ≤ C b ^ 2 * P ^ (-(ε / 2) * (k : ℝ) * (b : ℝ)) *
          E (k - 1) b (congruencingScale k b 1) ^ congruencingGradeWeight k 1 := by
      have h1grade : 1 * a ≤ (k - 1 + 1) * b := by
        simpa only [one_mul, Nat.sub_add_cancel (show 1 ≤ k by omega)] using haB
      have ht := htransfer 1 a b le_rfl (by omega) ha hb hkbH h1grade
      have hscale := congruencingScale_one (b := b) (show 1 ≤ k by omega)
      have hraw : K 1 a b ≤ C b * K (k - 1) b (k * b) ^ (1 / (k : ℝ)) *
          F b ^ (1 - 1 / (k : ℝ)) := by
        rw [mul_assoc]
        change K 1 a b ≤ C b * _ at ht
        rw [hscale] at ht
        exact ht.trans (mul_le_mul_of_nonneg_left (hbase b) (zero_le_one.trans (hC b)))
      let G := P ^ (-ε * (k : ℝ) * (b : ℝ))
      have hG : 0 ≤ G := Real.rpow_nonneg hp₀.le _
      have hF' : F b / D ≤ C b * G := by
        have h := (div_le_iff₀ hD).2 (by
          simpa only [mul_comm G D] using hpure b hνb hbH : F b ≤ G * D)
        exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hC b) hG)
      have hnorm := normalizedCongruencingEnergy_base hk hD (hK _ _ _) (hF b) (hC b) hG hraw hF'
      rw [hscale]
      refine hnorm.trans ?_
      have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / (k : ℝ) := by
        have h : 1 / (k : ℝ) ≤ 1 / 2 := (div_le_div_iff_of_pos_left zero_lt_one
          hk₀' (by norm_num : (0 : ℝ) < 2)).2 hk'
        linarith
      have hg : G ^ (1 - 1 / (k : ℝ)) ≤ P ^ (-(ε / 2) * (k : ℝ) * (b : ℝ)) := by
        rw [show G = P ^ (-ε * (k : ℝ) * (b : ℝ)) from rfl, ← Real.rpow_mul hp₀.le]
        apply Real.rpow_le_rpow_of_exponent_le hp₁
        calc
          _ ≤ (-ε * (k : ℝ) * (b : ℝ)) * (1 / 2) :=
            mul_le_mul_of_nonpos_left hhalf (hneg b)
          _ = _ := by ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
        (Real.rpow_nonneg (hE _ _ _) _)
    have hn₀ (r a : ℕ) (hr : 2 ≤ r) (hrk : r < k) (ha : d < (a : ℝ))
        (hgr : r * a ≤ (k - r + 1) * b) :
        E r a b ≤ C b * E (k - r) b (congruencingScale k b r) ^ (1 / ((k : ℝ) - r + 1)) *
          E (r - 1) (congruencingScale k b r) b ^ (((r : ℝ) - 1) / r) := by
      have ht := htransfer r a b (by omega) hrk ha hb hkbH hgr
      have hraw := ht.trans (mul_le_mul_of_nonneg_left (hgrade r b hr hrk)
        (zero_le_one.trans (hC b)))
      rw [← mul_assoc] at hraw
      exact normalizedCongruencingEnergy_next hr hrk hD (hK _ _ _) (hK _ _ _)
        (hK _ _ _) (hC b) hraw
    obtain ⟨j, b', hj, hjr, hjb, hbj, h⟩ := congruencing_step_of_graded
      E (congruencingScale k b) (hC b) hp₁ (by positivity : 0 ≤ ε / 2) hE hb₀ hn₀
      (fun _ hr hrk => congruencingScale_admissible hr hrk hkb hb)
      (fun _ hr hrk => congruencingScale_bounds hr hrk) r a hr hrk ha hgrade₀
    have hbudget' : Real.log C₁ / Real.log P + ℓ ≤ ε * (b : ℝ) / (8 * (k : ℝ)) :=
      hcost.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb.le hε.le) (by positivity))
    have hcost' : C b ^ k ≤ P ^ (ε * (b : ℝ) / 4) := congruencing_step_cost hk₀ hp hC₁ hbudget'
    have hY := Real.rpow_nonneg (hE (k - j) b b') (congruencingGradeWeight k j)
    refine ⟨j, b', hj, hjr, hjb, hbj, h.trans ?_⟩
    calc
      _ ≤ P ^ (ε * (b : ℝ) / 4) * E (k - j) b b' ^ congruencingGradeWeight k j *
          P ^ (-(ε / 2) * (b : ℝ)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcost' hY) (Real.rpow_nonneg hp₀.le _)
      _ = _ := by
        rw [one_mul, mul_right_comm, ← Real.rpow_add hp₀, show
          ε * (b : ℝ) / 4 + -(ε / 2) * (b : ℝ) = -(ε / 4) * (b : ℝ) by ring]
        ring
  have hterm (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < (a : ℝ))
      (hb : (k : ℝ) ^ 2 * d < (b : ℝ)) (hgrade₀ : r * a ≤ (k - r + 1) * b) (hB : b ≤ W) :
      E r a b ≤ P ^ (θ : ℝ) := by
    have haB : a ≤ k * b := by
      calc
        _ ≤ r * a := by simpa only [one_mul] using Nat.mul_le_mul_right a hr
        _ ≤ (k - r + 1) * b := hgrade₀
        _ ≤ _ := Nat.mul_le_mul_right b (by omega)
    have haH : a ≤ H := haB.trans
      ((Nat.mul_le_mul_left k hB).trans (by simpa only [mul_comm] using hW))
    have hbH : b ≤ H := hB.trans hWH
    have hνa : ν ≤ a := by exact_mod_cast hνd.trans ha.le
    have hνb : ν ≤ b := by exact_mod_cast hνd.trans (hdk.trans (hdk₂.trans hb.le))
    have hFD (b : ℕ) (hνb : ν ≤ b) (hbH : b ≤ H) : F b ≤ D := by
      refine (hpure b hνb hbH).trans ?_
      have hpow : P ^ (-ε * (k : ℝ) * (b : ℝ)) ≤ 1 := by
        rw [← Real.rpow_zero P]
        exact Real.rpow_le_rpow_of_exponent_le hp₁ (hneg b)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hD.le
    have hK' := (hterminal r a b hr hrk hνa hνb haH hbH).trans
      (max_le (hFD _ hνa haH) (hFD _ hνb hbH))
    have hnorm : E r a b ≤ 1 :=
      normalizedCongruencingEnergy_le hr hrk hD.le (hK _ _ _) le_rfl (by rwa [div_le_one hD])
    exact hnorm.trans (Real.one_le_rpow hp₁ (Nat.cast_nonneg _))
  by_contra! hcontra
  have hdiag : (2 : ℝ) ^ s * F ν ≤ D / 2 := by
    have hνH := hνθ.trans hθH
    calc
      _ ≤ P ^ s * (D * P ^ (-ε * (k : ℝ) * (ν : ℝ))) := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) hP _) (hpure ν le_rfl hνH) (hF _) (by positivity)
      _ = D * P ^ ((s : ℝ) - ε * (k : ℝ) * (ν : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hp₀]
        congr 2
        ring
      _ ≤ D * P ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith only [hν])) hD.le
      _ ≤ D / 2 := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hP) hD.le
  have hlower : P ^ (-(s + 1 : ℝ) * (θ : ℝ)) ≤ E 1 θ θ := by
    have hmul : D ≤ (2 : ℝ) ^ (s + 1) * (P ^ ((s : ℝ) * (θ : ℝ)) * K 1 θ θ) := by
      rw [pow_succ]
      linarith only [hcontra, hinit, hdiag]
    have hPθ : (2 : ℝ) ^ (s + 1) ≤ P ^ (θ : ℝ) := by
      calc
        _ ≤ P ^ (s + 1) := pow_le_pow_left₀ (by norm_num) hP _
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hp₁ (by exact_mod_cast hθ)
    have hmul' : D ≤ P ^ ((s + 1 : ℝ) * (θ : ℝ)) * K 1 θ θ := by
      refine hmul.trans ((mul_le_mul_of_nonneg_right hPθ
        (mul_nonneg (Real.rpow_nonneg hp₀.le _) (hK 1 θ θ))).trans_eq ?_)
      rw [← mul_assoc, ← Real.rpow_add hp₀]
      congr 2
      ring
    change _ ≤ normalizedCongruencingEnergy k 1 D _
    rw [normalizedCongruencingEnergy_one hk]
    apply (le_div_iff₀ hD).2
    calc
      _ ≤ P ^ (-(s + 1 : ℝ) * (θ : ℝ)) * (P ^ ((s + 1 : ℝ) * (θ : ℝ)) * K 1 θ θ) :=
        mul_le_mul_of_nonneg_left hmul' (Real.rpow_nonneg hp₀.le _)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add hp₀, show -(s + 1 : ℝ) * (θ : ℝ) +
          (s + 1 : ℝ) * (θ : ℝ) = 0 by ring, Real.rpow_zero, one_mul]
  have hgain : (n : ℝ) * Real.log ((1 : ℝ) ^ (k + 1)) <
      ((ε / 4) * (n : ℝ) - (s + 1 : ℝ) - 1) * (θ : ℝ) * Real.log P := by
    simp only [one_pow, Real.log_one, mul_zero]
    exact mul_pos (mul_pos (by linarith only [hn])
      (by exact_mod_cast (show 0 < θ by omega))) (Real.log_pos hp)
  exact nested_congruencing_finish E hd₀ le_rfl hp (by positivity) hE hstep n 1 θ θ le_rfl
    (by omega) (hdk.trans_lt (hdk₂.trans_lt hdθ)) hdθ
    (by simpa only [one_mul, Nat.sub_add_cancel (show 1 ≤ k by omega)] using
      Nat.mul_le_mul_right θ (show 1 ≤ k by omega)) hbudget hterm hlower hgain

end GoldbachVMVT

open scoped Nat

namespace GoldbachVMVT

private theorem reduced_residue_val {p a b : ℕ} [NeZero p] (h : a ≤ b) (i : ZMod (p ^ b)) :
    primePowerReduction h i = primePowerResidue p a (i.val : ℤ) := by
  rw [← primePowerReduction_residue (p := p) h]
  congr 1
  exact (by
    simp only [primePowerResidue, Int.cast_natCast, ZMod.natCast_zmod_val] :
    primePowerResidue p b (i.val : ℤ) = i).symm

private theorem normalizedClass_support {p a : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (x : A → ℤ) (w : A → ℂ) (d : ZMod (p ^ a)) (i : A)
    (h : normalizedWeight (restrictWeight (primePowerResidue p a ∘ x) w d) i ≠ 0) :
    x i ≡ (d.val : ℤ) [ZMOD (p : ℤ) ^ a] := by
  apply (intCast_primePower_eq_residue_iff d).mp
  by_contra hn
  exact h (by simp [normalizedWeight, restrictWeight, Function.comp_apply, primePowerResidue, hn])

private theorem tupleDifference_spacedPhase_reduce {p r a b c s : ℕ} {A : Type*}
    (h : a ≤ b) (G : Fin r → Polynomial ℤ) (x : A → ℤ) (xy : MomentPairs s A)
    (he : tupleDifference (spacedPhase p b c r G ∘ x) xy = 0) :
    tupleDifference (spacedPhase p a c r G ∘ x) xy = 0 := by
  funext j
  have hj := congrArg (primePowerReduction (p := p) h) (congrFun he j)
  simp only [tupleDifference, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply,
    Function.comp_apply, spacedPhase, map_sub, map_sum, map_intCast, map_zero] at hj ⊢
  exact hj

private theorem castResidue_congr {p h h' : ℕ} (e : h = h') (x : ℤ) :
    Equiv.cast (congrArg (fun j => ZMod (p ^ j)) e) (primePowerResidue p h x) =
      primePowerResidue p h' x := by
  subst h'
  rfl

end GoldbachVMVT

namespace GoldbachVMVT

/-- The lower-degree concentration estimate refines the first block of the separated moment.
The auxiliary modulus is truncated uniformly over the class pairs. -/
theorem bilinearMoment_transfer_lower_degree {p d r a b c ν B T : ℕ} [NeZero p]
    (hp : p.Prime) (hpk : d + r < p) (hb₀ : 0 < b) (hc : 0 < c)
    (ha : ν ≤ a) (hb : ν ≤ b) (hprec : d * ν < a)
    (hTB : T ≤ (d + 1) * b - (r * a + d * ν)) (hT : 0 < T)
    (hB : (d + 1) * b ≤ B)
    {A : Type*} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin (d + r) → Polynomial ℤ)
    (C : ℝ) (hC : 0 ≤ C)
    (haux : ∀ (y : A → ℤ) (W : A → ℂ) (c' : ℕ), 0 < c' → ∀ (G : Fin r → Polynomial ℤ),
      let u := spacedPhase p T c' r G ∘ y
      finiteMoment (fun α => ‖weightedSpectrum u (normalizedWeight W) α‖) (criticalIndex r) ≤
        C * restrictedMoment u (primePowerResidue p (T ⌈/⌉ r) ∘ y) W (criticalIndex r)) :
    let v := spacedPhase p B c (d + r) g ∘ x
    bilinearMoment v x w ha hb r ≤ C *
      bilinearMoment v x w (ha.trans (Nat.le_add_right a (T ⌈/⌉ r))) hb r := by
  classical
  let H := T ⌈/⌉ r
  let v := spacedPhase p B c (d + r) g ∘ x
  let red := primePowerReduction (p := p) (Nat.le_add_right a H)
  have hf : (univ.filter fun ij : ZMod (p ^ (a + H)) × ZMod (p ^ b) =>
      (red ij.1, ij.2) ∈ separatedResidues ha hb) =
        separatedResidues (p := p) (ha.trans (Nat.le_add_right a H)) hb := by
    ext ij
    simp only [separatedResidues, mem_filter, mem_univ, true_and, red,
      primePowerReduction_trans_apply]
  change bilinearMoment v x w ha hb r ≤ C * bilinearMoment v x w _ hb r
  unfold bilinearMoment
  rw [← hf]
  apply separatedMixedMoment_le_of_class_transfer _ _ _ _ red
  intro ij hij
  have hs := (mem_filter.mp hij).2
  let ξ : ℤ := ij.1.val
  let η : ℤ := ij.2.val
  have hsep : ¬ ξ ≡ η [ZMOD (p : ℤ) ^ ν] := by
    intro he
    have hz : (ξ : ZMod (p ^ ν)) = η := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by
      simpa only [Nat.cast_pow] using he)
    exact hs ((reduced_residue_val ha ij.1).trans
      (hz.trans (reduced_residue_val hb ij.2).symm))
  obtain ⟨γ, hγ, ω, hω, hξ⟩ := exists_separated_shift hp hsep
  have hgν : d * γ ≤ d * ν := Nat.mul_le_mul_left d hγ.le
  have hxγ : r * a + d * γ ≤ (d + 1) * b := by omega
  have hTγ : T ≤ (d + 1) * b - (r * a + d * γ) := by omega
  let z := normalizedWeight (restrictWeight (primePowerResidue p b ∘ x) w ij.2)
  obtain ⟨G, hG⟩ := exists_bilinearAuxiliaryPhase
    (s := criticalIndex r) (t := criticalIndex (d + r) - criticalIndex r)
    hp hpk hb₀ hc (hγ.le.trans ha) (hgν.trans hprec.le) hxγ hB η ω hω g x x
    (normalizedWeight (restrictWeight (primePowerResidue p a ∘ x) w ij.1)) z
    (fun i hi => hξ ▸ normalizedClass_support x w ij.1 i hi)
    (normalizedClass_support x w ij.2)
  let y := primePowerCoordinate p a ξ ∘ x
  let u := spacedPhase p T (a - d * γ) r G ∘ y
  let castDigit : ZMod (p ^ H) ≃ ZMod (p ^ (a + H - a)) :=
    Equiv.cast (by rw [Nat.add_sub_cancel_left])
  let embed : ZMod (p ^ H) → ZMod (p ^ (a + H)) := primePowerDigitEmbed ij.1 ∘ castDigit
  have hemb (e : ZMod (p ^ H)) : red (embed e) = ij.1 :=
    primePowerDigitEmbed_reduction (Nat.le_add_right a H) _ _
  have hemb_inj : Function.Injective embed :=
    (primePowerDigitEmbed_injective (Nat.le_add_right a H) ij.1).comp castDigit.injective
  refine class_mixedMoment_le_of_auxiliary v v u
    (primePowerResidue p a ∘ x) (primePowerResidue p (a + H) ∘ x)
    (primePowerResidue p H ∘ y) red embed ij.1 hemb_inj
    (fun i => primePowerReduction_residue (Nat.le_add_right a H) (x i)) hemb ?_
    w z _ _ C hC ?_ ?_
  · intro i hi
    have hh := primePowerDigitEmbed_coordinate (Nat.le_add_right a H) ij.1 hi
    have hcast : castDigit (primePowerResidue p H (y i)) =
        primePowerResidue p (a + H - a) (y i) := by
      exact castResidue_congr (Nat.add_sub_cancel_left a H).symm (y i)
    exact (congrArg (primePowerDigitEmbed ij.1) hcast).trans hh
  · intro xy uv hxy huv hsum
    have he := hG xy uv hxy huv hsum
    rw [← hξ] at he
    exact tupleDifference_spacedPhase_reduce hTγ G y xy he
  · intro α
    exact haux y _ _ (Nat.sub_pos_of_lt (hgν.trans_lt hprec)) G

end GoldbachVMVT

open Finset

namespace GoldbachVMVT

theorem restrictedMoment_nonneg {k Q : ℕ} [NeZero Q] {A D : Type*}
    [Fintype A] [Fintype D] [DecidableEq D] (v : A → Fin k → ZMod Q)
    (q : A → D) (w : A → ℂ) (s : ℕ) :
    0 ≤ restrictedMoment v q w s := by
  apply sum_nonneg
  intro d _
  exact mul_nonneg (classMass_nonneg _ _ _) (by unfold finiteMoment; positivity)

theorem bilinearMoment_nonneg {p k B ν a b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (r : ℕ) :
    0 ≤ bilinearMoment v x w ha hb r :=
  mixedAverage_nonneg _ _ _ _ _ _ (fun ij => mul_nonneg
    (classMass_nonneg _ _ ij.1) (classMass_nonneg _ _ ij.2))
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

private theorem sum_classMass_le_one {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D]
    (q : A → D) (w : A → ℂ) : ∑ d, classMass q w d ≤ 1 := by
  by_cases hw : weightEnergy w = 0
  · simp [classMass, hw]
  · rw [sum_classMass q w hw]

theorem bilinearMoment_le_grade {p k B ν a b r : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (hr : 1 ≤ r) (hrk : r < k) :
    let β := 1 / ((k : ℝ) - r + 1)
    bilinearMoment v x w ha hb r ≤ bilinearMoment v x w hb ha (k - r) ^ β *
      bilinearMoment v x w ha hb (r - 1) ^ (1 - β) := by
  let qa := primePowerResidue p a ∘ x
  let qb := primePowerResidue p b ∘ x
  let S := separatedResidues (p := p) ha hb
  let W (ij : ZMod (p ^ a) × ZMod (p ^ b)) := classMass qa w ij.1 * classMass qb w ij.2
  let F (ij : ZMod (p ^ a) × ZMod (p ^ b)) α := ‖classSpectrum v qa w ij.1 α‖
  let G (ij : ZMod (p ^ a) × ZMod (p ^ b)) α := ‖classSpectrum v qb w ij.2 α‖
  have h := mixedAverage_le_grade S W F G (fun ij =>
    mul_nonneg (classMass_nonneg _ _ ij.1) (classMass_nonneg _ _ ij.2))
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hr hrk
  have hswap : mixedAverage S W G F (criticalIndex (k - r)) (criticalIndex k - criticalIndex (k - r)) =
      bilinearMoment v x w hb ha (k - r) := by
    unfold bilinearMoment separatedMixedMoment
    rw [← separatedResidues_swap ha hb]
    simp only [mixedAverage, sum_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply,
      S, W, F, G, qa, qb, Prod.fst_swap, Prod.snd_swap, mul_comm (classMass (primePowerResidue p a ∘ x) w _)]
  dsimp only at h ⊢
  rwa [Nat.cast_sub hrk.le, hswap] at h

/-- The zeroth grade is bounded by the pure moment in its second level. -/
theorem bilinearMoment_zero_le {p k B ν a b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) :
    bilinearMoment v x w ha hb 0 ≤ restrictedMoment v (primePowerResidue p b ∘ x) w (criticalIndex k) := by
  unfold bilinearMoment separatedMixedMoment
  simp only [show criticalIndex 0 = 0 from rfl, Nat.sub_zero]
  exact mixedAverage_zero_grade_le _ _ _
    (fun i α => ‖classSpectrum v (primePowerResidue p a ∘ x) w i α‖) _
    (classMass_nonneg _ _) (classMass_nonneg _ _) (fun _ _ => norm_nonneg _)
    (sum_classMass_le_one _ _) _

/-- Either pure marginal can be absorbed into their common upper bound. -/
theorem bilinearMoment_le_commonBound {p k B ν a b r : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (hr : 1 ≤ r) (hrk : r < k) {M : ℝ} (hM : 0 ≤ M)
    (hleft : restrictedMoment v (primePowerResidue p a ∘ x) w (criticalIndex k) ≤ M)
    (hright : restrictedMoment v (primePowerResidue p b ∘ x) w (criticalIndex k) ≤ M) :
    bilinearMoment v x w ha hb r ≤ M := by
  have hcrit : criticalIndex r < criticalIndex k := by
    have hrk' : (r : ℝ) < k := by exact_mod_cast hrk
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hle : (r : ℝ) + 1 ≤ (k : ℝ) + 1 := by linarith
    have hmul := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hrk' hle
      (Nat.cast_nonneg r) hpos
    have hreal : (criticalIndex r : ℝ) < (criticalIndex k : ℝ) := by
      simp only [criticalIndex_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith only [hmul]
    exact_mod_cast hreal
  have hm := criticalIndex_pos hr
  have hn : 0 < criticalIndex k - criticalIndex r := Nat.sub_pos_of_lt hcrit
  have hs : criticalIndex r + (criticalIndex k - criticalIndex r) = criticalIndex k :=
    Nat.add_sub_of_le hcrit.le
  unfold bilinearMoment separatedMixedMoment
  apply mixedAverage_le_pure_bound _ _ _ _ _ (classMass_nonneg _ _) (classMass_nonneg _ _)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (sum_classMass_le_one _ _)
    (sum_classMass_le_one _ _) hm hn hM
  · rw [hs]
    exact hleft
  · rw [hs]
    exact hright

theorem bilinearMoment_le_pure_max {p k B ν a b r : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (hr : 1 ≤ r) (hrk : r < k) :
    bilinearMoment v x w ha hb r ≤
      max (restrictedMoment v (primePowerResidue p a ∘ x) w (criticalIndex k))
        (restrictedMoment v (primePowerResidue p b ∘ x) w (criticalIndex k)) :=
  bilinearMoment_le_commonBound v x w ha hb hr hrk
    ((restrictedMoment_nonneg _ _ _ _).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)

theorem bilinearMoment_le_first_grade {p k B ν a b : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (ha : ν ≤ a) (hb : ν ≤ b) (hk : 2 ≤ k) :
    bilinearMoment v x w ha hb 1 ≤ bilinearMoment v x w hb ha (k - 1) ^ (1 / (k : ℝ)) *
      restrictedMoment v (primePowerResidue p b ∘ x) w (criticalIndex k) ^ (1 - 1 / (k : ℝ)) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hβ := sub_nonneg.mpr ((div_le_one hk₀).2 hk₁)
  have h := bilinearMoment_le_grade v x w ha hb le_rfl (show 1 < k by omega)
  simp only [Nat.cast_one, sub_add_cancel, Nat.sub_self] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (bilinearMoment_nonneg v x w ha hb 0) (bilinearMoment_zero_le v x w ha hb) hβ)
    (Real.rpow_nonneg (bilinearMoment_nonneg v x w hb ha (k - 1)) _))

end GoldbachVMVT

open Finset Polynomial
open scoped BigOperators

universe u

namespace GoldbachVMVT

private theorem weightedSpectrum_normalized_eq_zero {k Q : ℕ} [NeZero Q] {A : Type*} [Fintype A]
    (v : A → Fin k → ZMod Q) {w : A → ℂ} (hw : weightEnergy w = 0) (a : Fin k → ZMod Q) :
    weightedSpectrum v (normalizedWeight w) a = 0 := by
  simp [weightedSpectrum, normalizedWeight, hw]

private theorem ceilDiv_sub_mul_left {B k h : ℕ} (hk : 0 < k) (hh : k * h ≤ B) :
    (B - k * h) ⌈/⌉ k = B ⌈/⌉ k - h := by
  let H := B ⌈/⌉ k
  have hBH : B ≤ k * H := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  change (B - k * h) ⌈/⌉ k = H - h
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hk).mpr
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_right hBH _
  · have hsub := (ceilDiv_le_iff_le_mul hk).mp
      (le_refl ((B - k * h) ⌈/⌉ k))
    have hcap : H ≤ (B - k * h) ⌈/⌉ k + h := by
      apply (ceilDiv_le_iff_le_mul hk).mpr
      rw [Nat.mul_add]
      omega
    omega

/-- A bound at one modulus implies concentration uniformly by strong induction. -/
theorem spacedConcentration_of_modulus_step {p k B₀ : ℕ} [NeZero p]
    (hp : p.Prime) (hk : 0 < k) {C ε : ℝ} (hε : 0 ≤ ε)
    (hC : (p : ℝ) ^ (B₀ * criticalIndex k) ≤ C)
    (step : ∀ (B c : ℕ), B₀ ≤ B → 0 < c →
      ∀ {A : Type u} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin k → Polynomial ℤ),
        weightEnergy w ≠ 0 →
        let v := spacedMomentPhase p B k c x g
        let H := B ⌈/⌉ k
        let s := criticalIndex k
        (∀ h : ℕ, 0 < h → k * h ≤ B →
          restrictedMoment v (primePowerResidue p h ∘ x) w s ≤
            C * (p : ℝ) ^ (ε * ((B - k * h : ℕ) : ℝ)) *
              restrictedMoment v (primePowerResidue p H ∘ x) w s) →
        finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s ≤
          C * (p : ℝ) ^ (ε * (B : ℝ)) * restrictedMoment v (primePowerResidue p H ∘ x) w s) :
    ∀ (B c : ℕ), 0 < c →
      ∀ {A : Type u} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin k → Polynomial ℤ),
        let v := spacedMomentPhase p B k c x g
        let H := B ⌈/⌉ k
        let s := criticalIndex k
        finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s ≤
          C * (p : ℝ) ^ (ε * (B : ℝ)) * restrictedMoment v (primePowerResidue p H ∘ x) w s := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro c hc A _ x w g
    let v := spacedMomentPhase p B k c x g
    let H := B ⌈/⌉ k
    let s := criticalIndex k
    let q := primePowerResidue p H ∘ x
    have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hC₁ : 1 ≤ C := (one_le_pow₀ hp₁).trans hC
    have hnorm (b : ℕ) : 1 ≤ (p : ℝ) ^ (ε * (b : ℝ)) :=
      Real.one_le_rpow hp₁ (mul_nonneg hε (Nat.cast_nonneg _))
    change finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s ≤
      C * (p : ℝ) ^ (ε * (B : ℝ)) * restrictedMoment v q w s
    by_cases hw : weightEnergy w = 0
    · have hs : 2 * s ≠ 0 := (Nat.mul_pos (by decide) (criticalIndex_pos hk)).ne'
      simp only [finiteMoment, weightedSpectrum_normalized_eq_zero v hw, norm_zero, zero_pow hs,
        sum_const_zero, zero_div]
      exact mul_nonneg (by positivity) (restrictedMoment_nonneg _ _ _ _)
    by_cases hlarge : B₀ ≤ B
    · apply step B c hlarge hc x w g hw
      intro h hh hkh
      have hB : 0 < B := (Nat.mul_pos hk hh).trans_le hkh
      have hsub : B - k * h < B := Nat.sub_lt hB (Nat.mul_pos hk hh)
      have hhH : h ≤ H := Nat.le_of_mul_le_mul_left
        (hkh.trans ((ceilDiv_le_iff_le_mul hk).mp le_rfl)) hk
      have hshift := ceilDiv_sub_mul_left hk hkh
      apply restrictedMoment_transfer_spaced hp hB hc hkh hhH x w g s _
        (show 0 ≤ C * (p : ℝ) ^ (ε * ((B - k * h : ℕ) : ℝ)) by positivity)
      intro y W G
      have ht := ih (B - k * h) hsub (c + h) (Nat.add_pos_left hc _) y W G
      dsimp only at ht ⊢
      rw [hshift] at ht
      exact ht
    · have hH : H ≤ B := (ceilDiv_le_iff_le_mul hk).mpr
        (by simpa using Nat.mul_le_mul_right B (show 1 ≤ k from hk))
      have hpw : (p : ℝ) ^ (H * s) ≤ C :=
        (pow_le_pow_right₀ hp₁ (Nat.mul_le_mul_right s (hH.trans (le_of_not_ge hlarge)))).trans hC
      exact (normalizedMoment_le_primePower_refine v x w hw s (b := H)).trans
        (mul_le_mul_of_nonneg_right (hpw.trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm B) (by positivity)))
          (restrictedMoment_nonneg _ _ _ _))

end GoldbachVMVT

namespace GoldbachVMVT

/-- Fix the iteration length and the separation modulus independently of the outer modulus. -/
theorem exists_congruencing_length_separation {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ν : ℕ, (criticalIndex k : ℝ) + 2 < ε / 4 * (n : ℝ) ∧
      (criticalIndex k : ℝ) + 2 ≤ ε * (k : ℝ) * (ν : ℝ) ∧ 0 < ν := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (((criticalIndex k : ℝ) + 2) / (ε / 4))
  obtain ⟨ν, hν⟩ := exists_nat_gt (((criticalIndex k : ℝ) + 2) / (ε * (k : ℝ)))
  have hn' := (div_lt_iff₀ hp).1 hn
  have hν' := (div_lt_iff₀ (mul_pos hε hk')).1 hν
  have hν₀ : 0 < (ν : ℝ) := (by positivity :
    0 ≤ ((criticalIndex k : ℝ) + 2) / (ε * (k : ℝ))).trans_lt hν
  exact ⟨n, ν, by simpa only [mul_comm (n : ℝ)] using hn',
    by simpa only [mul_comm (ν : ℝ)] using hν'.le, by exact_mod_cast hν₀⟩

/-- A threshold beyond which the starting scale is small enough for the iteration
and large enough to absorb every fixed loss. -/
theorem exists_congruencing_start_threshold
    {k n ν : ℕ} (hk : 0 < k) {P C₁ ε ℓ : ℝ} (hε : 0 < ε) :
    let J := 8 * k ^ 2 * (k ^ 2) ^ n
    ∃ B₀ : ℕ, J ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
      let θ := B ⌈/⌉ J
      let H := B ⌈/⌉ k
      let d := (θ : ℝ) / (4 * (k : ℝ) ^ 2)
      (k ^ 2) ^ n * θ ≤ H / k ∧ criticalIndex k + 1 ≤ θ ∧ (ν : ℝ) + 1 ≤ d ∧
        2 * (k : ℝ) * (ν : ℝ) ≤ d ∧ (k : ℝ) * (ν : ℝ) + 1 ≤ d ∧
        Real.log C₁ / Real.log P + ℓ ≤ ε * ((k : ℝ) * d) / (8 * (k : ℝ)) := by
  let J := 8 * k ^ 2 * (k ^ 2) ^ n
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hJ : 0 < J := by dsimp [J]; positivity
  let t₁ := (criticalIndex k : ℝ) + 1
  let t₂ := ((ν : ℝ) + 1) * (4 * (k : ℝ) ^ 2)
  let t₃ := max (2 * (k : ℝ) * (ν : ℝ)) ((k : ℝ) * (ν : ℝ) + 1) * (4 * (k : ℝ) ^ 2)
  let t₄ := (Real.log C₁ / Real.log P + ℓ) * (32 * (k : ℝ) ^ 2) / ε
  obtain ⟨M, hM⟩ := congruencing_eventual_start_lower hJ (max t₁ (max t₂ (max t₃ t₄)))
  refine ⟨max J M, le_max_left _ _, fun B hB => ?_⟩
  let θ := B ⌈/⌉ J
  let d := (θ : ℝ) / (4 * (k : ℝ) ^ 2)
  have hθ : max t₁ (max t₂ (max t₃ t₄)) < (θ : ℝ) := hM B ((le_max_right _ _).trans hB)
  have hθ₁ : t₁ ≤ (θ : ℝ) := (le_max_left _ _).trans hθ.le
  have hθ₂ : t₂ ≤ (θ : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hθ.le
  have hθ₃ : t₃ ≤ (θ : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ.le
  have hθ₄ : t₄ ≤ (θ : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hθ.le
  have hθ₁' : criticalIndex k + 1 ≤ θ := by
    dsimp only [t₁] at hθ₁
    exact_mod_cast hθ₁
  have hcut : max (2 * (k : ℝ) * (ν : ℝ)) ((k : ℝ) * (ν : ℝ) + 1) ≤ d :=
    (le_div_iff₀ (show 0 < 4 * (k : ℝ) ^ 2 by positivity)).2 hθ₃
  refine ⟨congruencing_start_budget hk ((le_max_left _ _).trans hB), hθ₁', ?_,
    (le_max_left _ _).trans hcut, (le_max_right _ _).trans hcut, ?_⟩
  · exact (le_div_iff₀ (show 0 < 4 * (k : ℝ) ^ 2 by positivity)).2 hθ₂
  · change Real.log C₁ / Real.log P + ℓ ≤ ε * ((k : ℝ) * d) / (8 * (k : ℝ))
    have he : ε * ((k : ℝ) * d) / (8 * (k : ℝ)) = ε * (θ : ℝ) / (32 * (k : ℝ) ^ 2) := by
      dsimp [d]
      field_simp
      ring
    rw [he]
    apply (le_div_iff₀ (show 0 < 32 * (k : ℝ) ^ 2 by positivity)).2
    simpa only [mul_comm (θ : ℝ)] using (div_le_iff₀ hε).1 hθ₄

end GoldbachVMVT

namespace GoldbachVMVT

/-- Transfer at the rounded scale with a loss independent of the first scale. -/
theorem bilinearMoment_transfer_toScale {p k r a b c ν B : ℕ} [NeZero p]
    (hp : p.Prime) (hpk : k < p) (hr : 0 < r) (hrk : r < k) (hb₀ : 0 < b) (hc : 0 < c)
    (ha : ν ≤ a) (hb : ν ≤ b) (hprec : (k - r) * ν < a) (hB : k * b ≤ B)
    (hab : r * a ≤ (k - r + 1) * b)
    {A : Type*} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin k → Polynomial ℤ)
    {C e : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e)
    (haux : ∀ (T c' : ℕ), 0 < c' →
      ∀ (y : A → ℤ) (W : A → ℂ) (G : Fin r → Polynomial ℤ),
        let u := spacedPhase p T c' r G ∘ y
        finiteMoment (fun α => ‖weightedSpectrum u (normalizedWeight W) α‖) (criticalIndex r) ≤
          C * (p : ℝ) ^ (e * (T : ℝ)) *
            restrictedMoment u (primePowerResidue p (T ⌈/⌉ r) ∘ y) W (criticalIndex r)) :
    let v := spacedPhase p B c k g ∘ x
    bilinearMoment v x w ha hb r ≤
      (C * (p : ℝ) ^ (((k ^ 3 * ν : ℕ) : ℝ) + e * ((k : ℝ) * (b : ℝ)))) *
        bilinearMoment v x w (ha.trans (le_congruencingScale hr hab)) hb r := by
  let T := (k - r + 1) * b - (r * a + (k - r) * ν)
  let H := T ⌈/⌉ r
  let v := spacedPhase p B c k g ∘ x
  let P : ℝ := p
  let W := C * P ^ (e * ((k : ℝ) * (b : ℝ)))
  have hP : 1 ≤ P := by dsimp [P]; exact_mod_cast hp.one_lt.le
  have hW : 1 ≤ W := by
    simpa only [one_mul] using mul_le_mul hC (Real.one_le_rpow hP
      (show 0 ≤ e * ((k : ℝ) * (b : ℝ)) by positivity)) zero_le_one (zero_le_one.trans hC)
  have hT : T ≤ k * b := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hI : bilinearMoment v x w ha hb r ≤
      W * bilinearMoment v x w (ha.trans (Nat.le_add_right a H)) hb r := by
    by_cases hn : T = 0
    · have hH : H = 0 := by simp [H, hn]
      have hsame (j : ℕ) (hj : j = 0) :
          bilinearMoment v x w (ha.trans (Nat.le_add_right a j)) hb r =
            bilinearMoment v x w ha hb r := by
        subst j
        rfl
      rw [hsame H hH]
      exact le_mul_of_one_le_left (bilinearMoment_nonneg v x w ha hb _) hW
    · obtain ⟨d, hd⟩ : ∃ d, k = d + r := ⟨k - r, (Nat.sub_add_cancel hrk.le).symm⟩
      subst k
      have hsub : d + r - r = d := by omega
      have hval : T ≤ (d + 1) * b - (r * a + d * ν) := by simp only [T, hsub, le_rfl]
      have hloss : d * ν < a := by rwa [hsub] at hprec
      apply bilinearMoment_transfer_lower_degree hp hpk hb₀ hc ha hb hloss hval
        (Nat.pos_of_ne_zero hn) ((Nat.mul_le_mul_right _ (by omega)).trans hB) x w g W
        (zero_le_one.trans hW)
      intro y w' c' hc' G
      refine (haux T c' hc' y w' G).trans (mul_le_mul_of_nonneg_right ?_
        (restrictedMoment_nonneg _ _ _ _))
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
      apply Real.rpow_le_rpow_of_exponent_le hP
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hT) he
  obtain ⟨hs, hgap, _⟩ := congruencingScale_gap hr hab (loss := (k - r) * ν)
  change a + H ≤ congruencingScale k b r at hs
  have hn : congruencingScale k b r - (a + H) ≤ (k - r) * ν :=
    hgap.trans ((ceilDiv_le_iff_le_mul hr).mpr (by
      simpa only [one_mul] using Nat.mul_le_mul_right ((k - r) * ν) (show 1 ≤ r from hr)))
  have hcrit : criticalIndex r ≤ k * k := (Nat.div_le_self _ _).trans
    (Nat.mul_le_mul hrk.le (by omega))
  have hcost : (congruencingScale k b r - (a + H)) * criticalIndex r ≤ k ^ 3 * ν := by
    calc
      _ ≤ ((k - r) * ν) * (k * k) := Nat.mul_le_mul hn hcrit
      _ ≤ (k * ν) * (k * k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = k ^ 3 * ν := by ring
  have hscale := bilinearMoment_refine_left v x w (ha.trans (Nat.le_add_right a H)) hs hb r
  refine hI.trans ((mul_le_mul_of_nonneg_left hscale (zero_le_one.trans hW)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bilinearMoment_nonneg v x w _ hb _)
  calc
    _ ≤ W * P ^ (k ^ 3 * ν) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hP hcost) (zero_le_one.trans hW)
    _ = _ := by
      dsimp only [W, P]
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans_le hP), add_comm]

end GoldbachVMVT

open Finset Polynomial
open scoped BigOperators

namespace GoldbachVMVT

/-- The fixed-modulus argument specialized to spaced polynomial mean values. -/
theorem spacedConcentration_large_modulus {p k B ν θ n : ℕ} [NeZero p]
    (hp : p.Prime) (hk : 2 ≤ k) {ε C C₁ ℓ : ℝ} (hε : 0 < ε)
    (hC : (p : ℝ) ^ (ε * (k : ℝ)) ≤ C) (hC₁ : 1 ≤ C₁) (hℓ : 0 ≤ ℓ)
    (hν : (criticalIndex k : ℝ) + 2 ≤ ε * (k : ℝ) * (ν : ℝ))
    (hθ : criticalIndex k + 1 ≤ θ)
    (hd : (ν : ℝ) + 1 ≤ (θ : ℝ) / (4 * (k : ℝ) ^ 2))
    (hbudget : (k ^ 2) ^ n * θ ≤ (B ⌈/⌉ k) / k)
    (hcost : Real.log C₁ / Real.log (p : ℝ) + ℓ ≤
      ε * ((k : ℝ) * ((θ : ℝ) / (4 * (k : ℝ) ^ 2))) / (8 * (k : ℝ)))
    (hn : (criticalIndex k : ℝ) + 2 < ε / 4 * (n : ℝ))
    {A : Type*} [Fintype A] (v : A → Fin k → ZMod (p ^ B)) (x : A → ℤ) (w : A → ℂ)
    (hw : weightEnergy w ≠ 0)
    (hpure : ∀ b : ℕ, 0 < b → k * b ≤ B →
      restrictedMoment v (primePowerResidue p b ∘ x) w (criticalIndex k) ≤
        C * (p : ℝ) ^ (ε * ((B - k * b : ℕ) : ℝ)) *
          restrictedMoment v (primePowerResidue p (B ⌈/⌉ k) ∘ x) w (criticalIndex k))
    (htransfer : ∀ r a b : ℕ, 1 ≤ r → r < k → (θ : ℝ) / (4 * (k : ℝ) ^ 2) < a →
      (k : ℝ) * ((θ : ℝ) / (4 * (k : ℝ) ^ 2)) < b → k * b ≤ B ⌈/⌉ k →
      r * a ≤ (k - r + 1) * b →
      ∀ (ha : ν ≤ a) (hb : ν ≤ b) (hc : ν ≤ congruencingScale k b r),
        bilinearMoment v x w ha hb r ≤
          (C₁ * (p : ℝ) ^ (ℓ + (ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * (b : ℝ)))) *
            bilinearMoment v x w hc hb r) :
    finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) (criticalIndex k) ≤
      C * (p : ℝ) ^ (ε * (B : ℝ)) *
        restrictedMoment v (primePowerResidue p (B ⌈/⌉ k) ∘ x) w (criticalIndex k) := by
  classical
  let H := B ⌈/⌉ k
  let d := (θ : ℝ) / (4 * (k : ℝ) ^ 2)
  let s := criticalIndex k
  let P : ℝ := p
  let F (b : ℕ) := restrictedMoment v (primePowerResidue p b ∘ x) w s
  let D := C * P ^ (ε * (B : ℝ)) * F H
  let K (r a b : ℕ) := if h : ν ≤ a ∧ ν ≤ b then bilinearMoment v x w h.1 h.2 r else 0
  have hK_nonneg (r a b : ℕ) : 0 ≤ K r a b := by
    dsimp [K]
    split
    · exact bilinearMoment_nonneg v x w _ _ _
    · exact le_rfl
  have hK_val (r a b : ℕ) (ha : ν ≤ a) (hb : ν ≤ b) :
      K r a b = bilinearMoment v x w ha hb r := by
    dsimp [K]
    rw [dite_eq_left ⟨ha, hb⟩]
  have hF_nonneg (b : ℕ) : 0 ≤ F b := restrictedMoment_nonneg _ _ _ _
  have hp₂ : 2 ≤ P := by
    dsimp only [P]
    exact_mod_cast hp.two_le
  have hP₁ : 1 ≤ P := by linarith
  have hP₀ : 0 < P := by linarith
  have hC₀ : 0 < C := (Real.rpow_pos_of_pos hP₀ _).trans_le hC
  have hk_nat : 0 < k := by omega
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk_nat
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hs_two : 2 ≤ s := by
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hreal : (2 : ℝ) ≤ (s : ℝ) := by
      simp only [s, criticalIndex_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    exact_mod_cast hreal
  have hν₀ : 0 < ν := by
    by_contra! h
    have hz : ν = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.cast_zero, mul_zero] at hν
    linarith [Nat.cast_nonneg (α := ℝ) (criticalIndex k)]
  have hθ_ν : ν ≤ θ := by
    have hbound : d ≤ (θ : ℝ) := div_le_self (Nat.cast_nonneg θ)
      (by nlinarith only [hk₁, sq_nonneg ((k : ℝ) - 1)])
    have hv : (ν : ℝ) ≤ θ := by
      change (ν : ℝ) + 1 ≤ d at hd
      linarith only [hd, hbound]
    exact_mod_cast hv
  change _ ≤ D
  by_cases hzero : F H = 0
  · have h := normalizedMoment_le_primePower_refine v x w hw s (b := H)
    change _ ≤ (p : ℝ) ^ (H * s) * F H at h
    rw [hzero, mul_zero] at h
    simpa [D, hzero] using h
  have hDH : 0 < F H := lt_of_le_of_ne (hF_nonneg _) (Ne.symm hzero)
  have hD : 0 < D := mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hP₀ _)) hDH
  have hEB (b : ℕ) : D * P ^ (-ε * (k : ℝ) * (b : ℝ)) =
      C * P ^ (ε * ((B : ℝ) - (k : ℝ) * (b : ℝ))) * F H := by
    unfold D
    rw [mul_right_comm _ (F H), mul_assoc C, ← Real.rpow_add hP₀]
    congr 3
    ring
  have hpure' (b : ℕ) (hνb : ν ≤ b) (hbH : b ≤ H) :
      F b ≤ D * P ^ (-ε * (k : ℝ) * (b : ℝ)) := by
    rw [hEB]
    by_cases hb : k * b ≤ B
    · have hh := hpure b (hν₀.trans_le hνb) hb
      simpa only [Nat.cast_sub hb, Nat.cast_mul] using hh
    · have hHb : H ≤ b := (ceilDiv_le_iff_le_mul hk_nat).mpr (le_of_not_ge hb)
      have he : b = H := le_antisymm hbH hHb
      subst b
      have hmul : k * H < B + k := mul_ceilDiv_lt_add hk_nat
      have hmul' : (k : ℝ) * (H : ℝ) < (B : ℝ) + k := by exact_mod_cast hmul
      have hpos : 0 ≤ ε * ((B : ℝ) + k - (k : ℝ) * (H : ℝ)) :=
        mul_nonneg hε.le (by linarith)
      have hprod : 1 ≤ C * P ^ (ε * ((B : ℝ) - (k : ℝ) * (H : ℝ))) := by
        calc
          _ ≤ P ^ (ε * (k : ℝ) + ε * ((B : ℝ) - (k : ℝ) * (H : ℝ))) :=
            Real.one_le_rpow hP₁ (by linarith only [hpos])
          _ = P ^ (ε * (k : ℝ)) * P ^ (ε * ((B : ℝ) - (k : ℝ) * (H : ℝ))) :=
            Real.rpow_add hP₀ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hP₀.le _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (hF_nonneg H)
  have hinit : F 0 ≤ (2 : ℝ) ^ s * (F ν + P ^ ((s : ℝ) * (θ : ℝ)) * K 1 θ θ) := by
    have hpow : P ^ ((s : ℝ) * (θ : ℝ)) = P ^ (θ * s) := by
      rw [← Nat.cast_mul, Real.rpow_natCast, Nat.mul_comm]
    rw [hK_val _ _ _ hθ_ν hθ_ν, hpow]
    change restrictedMoment v (primePowerResidue p 0 ∘ x) w s ≤ _
    rw [restrictedMoment_primePower_zero v x w hw s]
    exact normalizedMoment_le_conditionedBilinear v x w hw hs_two hθ_ν
  have hterm (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : ν ≤ a) (hb : ν ≤ b)
      (_ : a ≤ H) (_ : b ≤ H) : K r a b ≤ max (F a) (F b) := by
    rw [hK_val _ _ _ ha hb]
    exact bilinearMoment_le_pure_max v x w ha hb hr hrk
  have htransfer' (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a)
      (hb : (k : ℝ) * d < b) (hbH : k * b ≤ H) (hg : r * a ≤ (k - r + 1) * b) :
      K r a b ≤ (C₁ * P ^ (ℓ + (ε / (8 * (k : ℝ) ^ 2)) * ((k : ℝ) * (b : ℝ)))) *
        K r (congruencingScale k b r) b := by
    change (ν : ℝ) + 1 ≤ d at hd
    have hb_d : d < (b : ℝ) :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hd₀ : d ≤ (k : ℝ) * d).trans_lt hb
    have haν : ν ≤ a := by
      have h : (ν : ℝ) ≤ a := by linarith only [hd, ha]
      exact_mod_cast h
    have hbν : ν ≤ b := by
      have h : (ν : ℝ) ≤ b := by linarith only [hd, hb_d]
      exact_mod_cast h
    have hcν : ν ≤ congruencingScale k b r := by
      have hsc := (congruencingScale_bounds hr hrk (b := b)).1
      have hwg := (gradeWeight_bounds_of_nonnegative hr hrk).2
      have hup := mul_le_mul_of_nonneg_right hwg (Nat.cast_nonneg (congruencingScale k b r))
      have hl : (ν : ℝ) ≤ congruencingScale k b r := by
        by_contra! h
        have ht := mul_le_mul_of_nonneg_left (le_of_lt h) hk₀.le
        have ht' : (k : ℝ) * (ν : ℝ) ≤ (k : ℝ) * d :=
          mul_le_mul_of_nonneg_left (by linarith only [hd]) hk₀.le
        linarith only [hsc, hup, ht, ht', hb]
      exact_mod_cast hl
    rw [hK_val _ _ _ haν hbν, hK_val _ _ _ hcν hbν]
    exact htransfer r a b hr hrk ha hb hbH hg haν hbν hcν
  have hgrade (r b : ℕ) (hr : 2 ≤ r) (hrk : r < k) :
      let β := 1 / ((k : ℝ) - r + 1)
      let b' := congruencingScale k b r
      K r b' b ≤ K (k - r) b b' ^ β * K (r - 1) b' b ^ (1 - β) := by
    dsimp only
    by_cases h : ν ≤ congruencingScale k b r ∧ ν ≤ b
    · rw [hK_val _ _ _ h.1 h.2, hK_val _ _ _ h.2 h.1, hK_val _ _ _ h.1 h.2]
      exact bilinearMoment_le_grade v x w h.1 h.2 (by omega) hrk
    · change dite _ _ _ ≤ _
      rw [dite_eq_right h]
      exact mul_nonneg (Real.rpow_nonneg (hK_nonneg _ _ _) _) (Real.rpow_nonneg (hK_nonneg _ _ _) _)
  have hbase (b : ℕ) :
      K 1 (k * b) b ≤ K (k - 1) b (k * b) ^ (1 / (k : ℝ)) * F b ^ (1 - 1 / (k : ℝ)) := by
    by_cases h : ν ≤ k * b ∧ ν ≤ b
    · rw [hK_val _ _ _ h.1 h.2, hK_val _ _ _ h.2 h.1]
      exact bilinearMoment_le_first_grade v x w h.1 h.2 hk
    · change dite _ _ _ ≤ _
      rw [dite_eq_right h]
      exact mul_nonneg (Real.rpow_nonneg (hK_nonneg _ _ _) _) (Real.rpow_nonneg (hF_nonneg _) _)
  have hgoal := congruencing_fixed_modulus_bound F K hk hp₂ hε hD hC₁ hℓ
    hF_nonneg hK_nonneg hν hθ hd hbudget hcost hn hpure' hinit hterm htransfer' hgrade hbase
  change restrictedMoment v (primePowerResidue p 0 ∘ x) w s ≤ D at hgoal
  rw [restrictedMoment_primePower_zero v x w hw s] at hgoal
  exact hgoal

end GoldbachVMVT

namespace GoldbachVMVT

/-- A finite family of estimates with monotone constants has a common constant. -/
theorem exists_uniform_degree_bound (F : ℕ → ℝ → Prop) (k : ℕ)
    (mono : ∀ r < k, ∀ {C C' : ℝ}, C ≤ C' → F r C → F r C')
    (exists_bound : ∀ r < k, ∃ C : ℝ, 1 ≤ C ∧ F r C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r < k, F r C := by
  induction k with
  | zero => exact ⟨1, le_rfl, fun r hr => (Nat.not_lt_zero _ hr).elim⟩
  | succ k ih =>
    obtain ⟨A, hA, hFA⟩ := ih
      (fun r hr => mono r (hr.trans (Nat.lt_succ_self k)))
      (fun r hr => exists_bound r (hr.trans (Nat.lt_succ_self k)))
    obtain ⟨B, _, hFB⟩ := exists_bound k (Nat.lt_succ_self k)
    refine ⟨max A B, hA.trans (le_max_left _ _), fun r hr => ?_⟩
    obtain h | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hr)
    · exact mono r hr (le_max_left _ _) (hFA r h)
    · exact mono r hr (le_max_right _ _) hFB

end GoldbachVMVT

namespace GoldbachVMVT

/-- Uniform concentration for power curves on short intervals yields the critical bound. -/
theorem solutionCount_critical_bound_of_concentration {p k H₀ : ℕ} [NeZero p]
    (hp : 1 < p) {C ε : ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (hconc : ∀ H X : ℕ, H₀ ≤ H → 1 ≤ X → X ≤ p ^ H →
      finiteMoment (fun a => ‖weightedSpectrum (curve k X (p ^ (k * H)))
        (normalizedWeight (fun _ => 1)) a‖) (criticalIndex k) ≤
        C * (((p ^ H : ℕ) : ℝ) ^ ε) *
          restrictedMoment (curve k X (p ^ (k * H)))
            (fun i => primePowerResidue p H (i.val + 1 : ℤ)) (fun _ => 1) (criticalIndex k)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      (solutionCount k (criticalIndex k) X : ℝ) ≤
        C' * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
  apply solutionCount_critical_bound_of_short_moment_bound hp hC hε
  intro H X _ hH hX hXH
  let q := fun i : Fin X => primePowerResidue p H (i.val + 1 : ℤ)
  have hq : Function.Injective q := by
    intro i j hij
    exact terminal_residue_injective hXH (by
      simpa only [q, primePowerResidue, Nat.cast_add, Nat.cast_one, Int.cast_add,
        Int.cast_natCast, Int.cast_one] using hij)
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hw : weightEnergy (fun _ : Fin X => (1 : ℂ)) ≠ 0 := by
    simpa [weightEnergy] using hX₀.ne'
  have hterm := restrictedMoment_le_one_of_injective (curve k X (p ^ (k * H)))
    q hq (fun _ => 1) hw (criticalIndex k)
  have hc := hconc H X hH hX hXH
  rw [normalized_curve_moment] at hc
  change _ ≤ C * (((p ^ H : ℕ) : ℝ) ^ ε) *
    restrictedMoment (curve k X (p ^ (k * H))) q (fun _ => 1) (criticalIndex k) at hc
  have hu := mul_le_mul_of_nonneg_left hterm
    (show 0 ≤ C * (((p ^ H : ℕ) : ℝ) ^ ε) by positivity)
  rw [mul_one] at hu
  exact (div_le_iff₀ (pow_pos hX₀ _)).1 (hc.trans hu)

end GoldbachVMVT

open Finset Polynomial
open scoped BigOperators

universe vmvtFinal

namespace GoldbachVMVT

/-- Uniform concentration for weighted spaced systems of one fixed degree. -/
def UniformSpacedConcentration (p k : ℕ) [NeZero p] (C ε : ℝ) : Prop :=
  ∀ (B c : ℕ), 0 < c →
    ∀ {A : Type vmvtFinal} [Fintype A] (x : A → ℤ) (w : A → ℂ) (g : Fin k → Polynomial ℤ),
      let v := spacedMomentPhase p B k c x g
      let H := B ⌈/⌉ k
      let s := criticalIndex k
      finiteMoment (fun a => ‖weightedSpectrum v (normalizedWeight w) a‖) s ≤
        C * (p : ℝ) ^ (ε * (B : ℝ)) * restrictedMoment v (primePowerResidue p H ∘ x) w s

theorem uniformSpacedConcentration_linear {p : ℕ} [NeZero p]
    (hp : p.Prime) {ε : ℝ} (hε : 0 ≤ ε) : UniformSpacedConcentration.{vmvtFinal} p 1 1 ε := by
  intro B c hc A _ x w g
  have h1 : criticalIndex 1 = 1 := by decide
  have hg (i : Fin 1) : i.val + 1 = 1 := by omega
  have hphase : spacedMomentPhase p B 1 c x g =
      (fun i (_ : Fin 1) => (x i + (p : ℤ) ^ c * (g 0).eval (x i) : ℤ) : A → Fin 1 → ZMod (p ^ B)) := by
    funext x' i
    simp only [spacedMomentPhase, hg, pow_one, eval_add, eval_X, eval_mul, eval_C, Fin.eq_zero i]
  dsimp only
  rw [h1, ceilDiv_one, hphase]
  have hbase := spacedLinear_restrictedMoment p B c x w (g 0) hc
  rw [hbase, one_mul]
  apply le_mul_of_one_le_left (restrictedMoment_nonneg _ _ _ _)
  exact Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) (mul_nonneg hε (Nat.cast_nonneg _))

/-- The critical power-sum count follows from uniform concentration of the power curve. -/
theorem solutionCount_critical_bound_of_uniform_spacedConcentration {k : ℕ} (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε)
    (huniform : ∀ (p : ℕ) [NeZero p], p.Prime → k < p → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 1 ≤ C ∧ UniformSpacedConcentration.{0} p k C δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      (solutionCount k (criticalIndex k) X : ℝ) ≤ C' * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
  obtain ⟨p, hp', hp⟩ := Nat.exists_infinite_primes (k + 1)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hkp : k < p := by omega
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  let δ := ε / (k : ℝ)
  obtain ⟨C, hC, hconc⟩ := huniform p hp hkp δ (div_pos hε hk₀)
  apply solutionCount_critical_bound_of_concentration (H₀ := 0) hp.one_lt (zero_lt_one.trans_le hC) hε.le
  intro H X _ _ _
  let x := fun i : Fin X => (i.val : ℤ) + 1
  have hx : spacedMomentPhase p (k * H) k 1 x (fun _ => 0) = curve k X (p ^ (k * H)) := by
    funext i j
    simp [spacedMomentPhase, curve, x]
  have hH : (k * H) ⌈/⌉ k = H := by
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hk).mpr le_rfl
    · exact Nat.le_of_mul_le_mul_left ((ceilDiv_le_iff_le_mul hk).mp le_rfl) hk
  have hB : δ * ((k * H : ℕ) : ℝ) = ε * (H : ℝ) := by
    rw [Nat.cast_mul]
    dsimp only [δ]
    field_simp
  have hb : (p : ℝ) ^ (ε * (H : ℝ)) = (((p ^ H : ℕ) : ℝ) ^ ε) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) H, ← Real.rpow_mul (Nat.cast_nonneg p),
      mul_comm]
  have h := hconc (k * H) 1 zero_lt_one x (fun _ => 1) (fun _ => 0)
  dsimp only at h
  rw [hx, hB, hb, hH] at h
  simpa only [Function.comp_def, x] using h

end GoldbachVMVT

namespace GoldbachVMVT

private theorem uniformConcentration_mono {p k : ℕ} [NeZero p] {ε C C' : ℝ}
    (hCC' : C ≤ C') (h : UniformSpacedConcentration.{u} p k C ε) :
    UniformSpacedConcentration.{u} p k C' ε := by
  intro B c hc A inst x w g
  exact (h B c hc x w g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC' (by positivity)) (restrictedMoment_nonneg _ _ _ _))

private theorem spacedMomentPhase_eq {A : Type*} (p B k c : ℕ)
    (x : A → ℤ) (g : Fin k → Polynomial ℤ) :
    spacedMomentPhase p B k c x g = spacedPhase p B c k g ∘ x := by
  funext i j
  simp only [spacedMomentPhase, spacedPhase, Function.comp_apply, eval_add, eval_pow, eval_X,
    eval_mul, eval_C]

set_option maxHeartbeats 1000000 in
/-- Induction on the degree and the modulus yields concentration at the critical index. -/
theorem spacedConcentration {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∀ k : ℕ, 0 < k → k < p → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 1 ≤ C ∧ UniformSpacedConcentration.{u} p k C ε := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hpk ε hε
    have hP : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    by_cases h1 : k = 1
    · subst k
      exact ⟨1, le_rfl, uniformSpacedConcentration_linear hp hε.le⟩
    have hk2 : 2 ≤ k := by omega
    let e := ε / (8 * (k : ℝ) ^ 2)
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨C₁, hC₁, hCdeg⟩ := exists_uniform_degree_bound
      (fun r C => 0 < r → UniformSpacedConcentration.{u} p r C e) k
      (fun _ _ _ _ hle h hr => uniformConcentration_mono hle (h hr)) (fun r hr => by
        by_cases hz : 0 < r
        · obtain ⟨C, hC, hbound⟩ := ih r hr hz (hr.trans hpk) e he
          exact ⟨C, hC, fun _ => hbound⟩
        · exact ⟨1, le_rfl, fun hn => (hz hn).elim⟩)
    obtain ⟨n, ν, hn, hν, _hν₀⟩ := exists_congruencing_length_separation hk hε
    let ℓ : ℝ := (k ^ 3 * ν : ℕ)
    obtain ⟨B₀, _, hB₀⟩ := exists_congruencing_start_threshold (n := n) (ν := ν)
      (P := (p : ℝ)) (C₁ := C₁) (ℓ := ℓ) hk hε
    let C := max ((p : ℝ) ^ (B₀ * criticalIndex k)) ((p : ℝ) ^ (ε * (k : ℝ)))
    refine ⟨C, (one_le_pow₀ hP).trans (le_max_left _ _), ?_⟩
    apply spacedConcentration_of_modulus_step hp hk hε.le (le_max_left _ _)
    intro B c hlarge hc A inst x w g hw
    dsimp only
    intro hpure
    let H := B ⌈/⌉ k
    let θ := B ⌈/⌉ (8 * k ^ 2 * (k ^ 2) ^ n)
    let d := (θ : ℝ) / (4 * (k : ℝ) ^ 2)
    obtain ⟨hbudget, hθ, hd, _, hkν, hcost⟩ := hB₀ B hlarge
    let v := spacedMomentPhase p B k c x g
    apply spacedConcentration_large_modulus hp hk2 hε (le_max_right _ _) hC₁
      (show 0 ≤ ℓ by positivity) hν hθ hd hbudget hcost hn v x w hw hpure
    intro r a b hr hrk ha hb hkb hab hνa hνb hνscale
    have hd₀ : 0 ≤ d := by positivity
    have hb₀ : 0 < b := by
      exact_mod_cast (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) hd₀) hb)
    have hH : H ≤ B := (ceilDiv_le_iff_le_mul hk).mpr
      (by simpa only [one_mul] using Nat.mul_le_mul_right B (show 1 ≤ k from hk))
    have hprec : (k - r) * ν < a := by
      have hle : (((k - r) * ν : ℕ) : ℝ) ≤ (k : ℝ) * (ν : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right ν (Nat.sub_le k r)
      exact_mod_cast (hle.trans_lt ((le_add_of_nonneg_right zero_le_one).trans_lt
        (hkν.trans_lt ha)))
    have hstep := bilinearMoment_transfer_toScale hp hpk hr hrk hb₀ hc hνa hνb hprec
      (hkb.trans hH) hab x w g hC₁ he.le (fun T c' hc' y W G => by
        have h := hCdeg r hrk hr T c' hc' y W G
        dsimp only at h ⊢
        rw [spacedMomentPhase_eq] at h
        exact h)
    simpa only [v, spacedMomentPhase_eq, e, ℓ] using hstep

/-- The Vinogradov mean value estimate at the critical index. -/
theorem solutionCount_bound_critical {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (solutionCount k (criticalIndex k) X : ℝ) ≤ C * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) :=
  solutionCount_critical_bound_of_uniform_spacedConcentration hk hε
    (fun _ _ hp hkp δ hδ => spacedConcentration hp k hk hkp δ hδ)

end GoldbachVMVT

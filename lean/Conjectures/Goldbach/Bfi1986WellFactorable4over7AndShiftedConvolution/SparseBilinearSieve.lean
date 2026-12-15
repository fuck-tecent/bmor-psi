import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.SparseBilinearOffDiag

/-!
Layer 4 (Part 3 — Contract 2): Pascadi (2024) sparse-Fourier bilinear-difference
exceptional Maass large sieve averaged over tuples `(t₁, t₁', t₂, t₂') ∈ [T₀, 2 T₀]⁴`.

Exports:
- `bilOffConst`, `bilOffConst_pos`
- `bilDiff_off_sum_le`: full 4-case tuple-averaged off-diagonal bound
- `sum_weightedPrice_zero_le`: tuple-averaged `j = 0` weighted spectral price reduction
- `bilDiff_positiveCost_sum_le`: uniform tuple-averaged `positiveCost` bound across `|U| ≤ 4`, `d ≥ small / Y₂`
- `phaseFactor_zero`, `phaseFactor_diag`
- `bilDiff_sieve`: Contract 2 main theorem for `WeightedSide` over `∂(μ τ 0)`
- `bilDiff_sieve_discrete`: specialization to `∂(μd τ 0)` matching `watt_smooth_sieve_discrete`
- `bilDiff_sieve_discrete_contract`: corollary matching the prompt's `scale⁴` / `B⁴ D_g⁴ / Q_lev²` Contract 2 envelope.
-/

noncomputable section

namespace Bfi47Spec.Bilinear

open Finset Filter MeasureTheory Set Real
open scoped UpperHalfPlane ComplexConjugate BigOperators

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Exc
open Bfi47Spec.Sparse
open Bfi47Spec.Weighted
open Bfi47Spec.Watt

/-! ### 1. Tuple-averaged off-diagonal bound across Cases A, B, C1, C2 -/

/-- Universal off-diagonal constant for `bilDiff_off_sum_le`. -/
def bilOffConst : ℝ := 36 * heightK ^ 5 * bilPacketConst ^ 2 * 1260000000

theorem bilOffConst_pos : 0 < bilOffConst := by
  have := one_le_heightK
  have := bilPacketConst_pos
  unfold bilOffConst; positivity

private theorem costAt_congr_mod {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ = q₂)
    (s : ℍ → ℂ) (a b : ℝ) :
    R15.costAt s s a b q₁ = R15.costAt s s a b q₂ := by
  subst h; rfl

set_option maxHeartbeats 1200000 in
/-- **Tuple-averaged off-diagonal bound for `bilDiffCoeff`**:
sums `R15.off (u τ * v τ) s_τ s_τ (lowHeight d N₀) (2 * highHeight d N₀)` over all `τ ∈ Tuples`,
eliminating `(x, y)` via `bilDiff_costAt_le` and bounding Cases A, B, C1, C2 over `c ∈ [1, C_max]`. -/
theorem bilDiff_off_sum_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {T₀ scale X τ_div : ℕ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale)
    (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2)
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hX1 : 4 * T₀ ^ 2 ≤ X)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) *
      (⌊1 / (lowHeight d N₀ * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let a : ℝ := lowHeight d N₀
    let b : ℝ := 2 * highHeight d N₀
    let L_log : ℝ := 1 + Real.log (max 1 (1 / (a * Q_lev)))
    let D_g : ℝ := max 1 ((T₀ : ℝ) ^ 2 / B)
    let T₁ : ℝ := Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))
    let T₂ : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev
    (∑ τ ∈ Tuples,
      if hN : (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hN⟩
        R15.off ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1))
          (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)))
          (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) a b
      else 0) ≤
    bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
      (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * (T₁ + T₂) := by
  intro Q_lev a b L_log D_g T₁ T₂
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hscpos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have ha : 0 < a := (R15.broad_heights hd hNpos).1
  have hLlog_ge1 : 1 ≤ L_log := by
    unfold L_log; linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
  have hτ_ge1 : 1 ≤ τ_div := by
    have h1 : 1 ≤ X := by
      have : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀
      omega
    have hdiv := hτ 1 zero_lt_one h1
    simpa using hdiv
  have hτ1 : (1 : ℝ) ≤ (τ_div : ℝ) := by exact_mod_cast hτ_ge1
  set C_max : ℕ := ⌊1 / (a * Q_lev)⌋₊
  set P₀ : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactor B N₀ α β scale T₀
  have hP0_nn : 0 ≤ P₀ := by
    have := bilPacketConst_pos
    have := one_le_phaseFactor (B := B) (N₀ := N₀) (α := α) (β := β) (scale := scale) (T₀ := T₀)
      hBpos.le hNpos.le
    unfold P₀; positivity
  set Z : ℝ := P₀ * (B * N₀ / ((scale : ℝ) * (T₀ : ℝ) ^ 2))
  have hZ_sq : Z ^ 2 = P₀ ^ 2 * (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) ^ 2 * Q_lev)) := by
    unfold Z Q_lev; field_simp [hscpos.ne', hT0pos.ne']
  set K_box : Finset ℤ := Finset.Icc (-(4 * (T₀ : ℤ) ^ 2)) (4 * (T₀ : ℤ) ^ 2)
  let R_max (c : ℕ) : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_lev⌉
  let innerSum (c : ℕ) (τ : ℕ × ℕ × ℕ × ℕ) : ℝ :=
    if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
      haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
      ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
        ∑ r ∈ Finset.Icc (-(R_max c)) (R_max c), ∑ r' ∈ Finset.Icc (-(R_max c)) (R_max c),
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l then
              gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
            else 0
    else 0
  have hinner_nn (c : ℕ) (τ : ℕ × ℕ × ℕ × ℕ) : 0 ≤ innerSum c τ := by
    unfold innerSum
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le
          · exact le_rfl
    · exact le_rfl
  -- Step 1: Reduce `∑ τ, R15.off` to `∑ c ∈ Icc 1 C_max, 36 K_h^3 Z^2 (c Q_lev)⁻¹ ∑ τ, innerSum c τ`.
  have hstep1 :
      (∑ τ ∈ Tuples,
        if hN : (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hN⟩
          R15.off ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1))
            (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)))
            (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) a b
        else 0) ≤
      ∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * ∑ τ ∈ Tuples, innerSum c τ := by
    have hper_tau (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
        (if hN : (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
          haveI : NeZero ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hN⟩
          R15.off ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1))
            (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)))
            (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) a b
        else 0) ≤
        ∑ c ∈ Finset.Icc 1 C_max, 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * innerSum c τ := by
      have hp := hTuples τ hτm
      set u := τ.2.1 * τ.2.2.2
      set v := τ.1 * τ.2.2.1
      have hu1 : T₀ ^ 2 ≤ u := by unfold u; rw [sq]; exact Nat.mul_le_mul hp.2.2.1 hp.2.2.2.2.2.2.1
      have hu2 : u ≤ 4 * T₀ ^ 2 := by unfold u; nlinarith [hp.2.2.2.1, hp.2.2.2.2.2.2.2.1]
      have hv1 : T₀ ^ 2 ≤ v := by unfold v; rw [sq]; exact Nat.mul_le_mul hp.1 hp.2.2.2.2.1
      have hv2 : v ≤ 4 * T₀ ^ 2 := by unfold v; nlinarith [hp.2.1, hp.2.2.2.2.2.1]
      have huv_pos : 0 < u * v :=
        Nat.mul_pos (lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hu1)
          (lt_of_lt_of_le (Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀)) hv1)
      have huv_ge : Q_lev ≤ ((u * v : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        have huR : (T₀ : ℝ) ^ 2 ≤ (u : ℝ) := by exact_mod_cast hu1
        have hvR : (T₀ : ℝ) ^ 2 ≤ (v : ℝ) := by exact_mod_cast hv1
        nlinarith [sq_nonneg (T₀ : ℝ)]
      rw [dite_eq_left huv_pos.ne']
      let : NeZero (u * v) := ⟨huv_pos.ne'⟩
      rw [off_eq_sum_Icc (u * v) _ _ ha b]
      set Qdom := (Finset.Icc 1 ⌊1 / a⌋₊).filter (fun q => u * v ∣ q)
      let φ (q : ℕ) : ℕ := q / (u * v)
      have hinj : Set.InjOn φ (Qdom : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ hfeq
        have hd1 := (Finset.mem_filter.mp hq₁).2
        have hd2 := (Finset.mem_filter.mp hq₂).2
        dsimp only [φ] at hfeq
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hfeq]
      have hmaps : ∀ q ∈ Qdom, φ q ∈ Finset.Icc 1 C_max := by
        intro q hq
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hd := (Finset.mem_filter.mp hq).2
        have hc1 : 1 ≤ φ q := Nat.div_pos (Nat.le_of_dvd hqI.1 hd) huv_pos
        have hc2 : φ q ≤ C_max := by
          refine Nat.le_floor ?_
          rw [le_div_iff₀ (mul_pos ha hQpos)]
          have hq_le : (q : ℝ) ≤ 1 / a := (Nat.cast_le.mpr hqI.2).trans (Nat.floor_le (by positivity))
          have hq_eq : ((φ q : ℕ) : ℝ) * ((u * v : ℕ) : ℝ) = (q : ℝ) := by
            exact_mod_cast (Nat.div_mul_cancel hd)
          have hle1 : ((φ q : ℕ) : ℝ) * Q_lev ≤ (q : ℝ) := by
            rw [← hq_eq]; exact mul_le_mul_of_nonneg_left huv_ge (Nat.cast_nonneg _)
          have ha_mul : a * (((φ q : ℕ) : ℝ) * Q_lev) ≤ a * (1 / a) :=
            mul_le_mul_of_nonneg_left (hle1.trans hq_le) ha.le
          rw [mul_one_div_cancel ha.ne'] at ha_mul
          linarith
        exact Finset.mem_Icc.mpr ⟨hc1, hc2⟩
      have hterm_q (q : ℕ) (hq : q ∈ Qdom) :
          (if hq0 : q ≠ 0 then
            haveI : NeZero q := ⟨hq0⟩
            R15.costAt
              (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v))
              (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v)) a b q
          else 0) ≤
          36 * heightK ^ 3 * Z ^ 2 * ((φ q : ℝ) * Q_lev)⁻¹ * innerSum (φ q) τ := by
        have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hd_q := (Finset.mem_filter.mp hq).2
        have hq0 : q ≠ 0 := by omega
        have hc1 : 1 ≤ φ q := Nat.div_pos (Nat.le_of_dvd hqI.1 hd_q) huv_pos
        have hq_eq : φ q * u * v = q := by rw [mul_assoc, Nat.div_mul_cancel hd_q]
        have hq0' : φ q * u * v ≠ 0 := by rw [hq_eq]; exact hq0
        rw [dite_eq_left hq0]
        let : NeZero q := ⟨hq0⟩
        let : NeZero (φ q * u * v) := ⟨hq0'⟩
        rw [costAt_congr_mod hq_eq.symm]
        have hcost := bilDiff_costAt_le (α := α) (β := β)
          (T₀ := T₀) (scale := scale) (c := φ q) (u := u) (v := v)
          (ε := ετ τ) hT₀ hscale hc1 hu1 hu2 hv1 hv2 hB1 hN1 hN2 hKχ hKw hU hd (hετ τ hτm)
          hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
        refine hcost.trans_eq ?_
        unfold innerSum
        rw [dite_eq_left hq0']
      refine (Finset.sum_le_sum hterm_q).trans ?_
      rw [← Finset.sum_image (f := fun c : ℕ => 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * innerSum c τ) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun c _ _ => mul_nonneg (by positivity) (hinner_nn c τ))
    refine (Finset.sum_le_sum hper_tau).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  refine hstep1.trans ?_
  -- Step 2: Split `innerSum c τ` into Cases A, B, C1, C2 for each `c ∈ Icc 1 C_max`.
  let H_A (c : ℕ) : ℝ :=
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀
    (if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
      (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
      36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) +
      288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) +
      512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ))
  have hper_c (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C_max) :
      (∑ τ ∈ Tuples, innerSum c τ) ≤
        (scale : ℝ) * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 * H_A c +
        64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev +
        16 * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2 := by
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_mem).1
    have hc2 : c ≤ C_max := (Finset.mem_Icc.mp hc_mem).2
    have hR_le : R_max c ≤ ⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉ := by
      unfold R_max
      refine Int.ceil_mono ?_
      have hcR : (c : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hc2
      gcongr
    have hX2_c : 4 * (R_max c).toNat ^ 2 + scale ^ 2 ≤ X := by
      have hto : (R_max c).toNat ≤ (⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉).toNat := by omega
      have hsq : 4 * (R_max c).toNat ^ 2 + scale ^ 2 ≤
          4 * (⌈64 * heightK * (scale : ℝ) * (C_max : ℝ) * Q_lev⌉).toNat ^ 2 + scale ^ 2 := by
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hto 2)) _
      exact hsq.trans hX2
    have hXsc : scale ^ 2 ≤ X := by omega
    have hsplit :
        (∑ τ ∈ Tuples, innerSum c τ) =
          (∑ τ ∈ Tuples,
            if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max c)) (R_max c), ∑ r' ∈ Finset.Icc (-(R_max c)) (R_max c),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                        (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                      gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                    else 0
            else 0) +
          (∑ τ ∈ Tuples,
            if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max c)) (R_max c), ∑ r' ∈ Finset.Icc (-(R_max c)) (R_max c),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 = 0 ∧
                        (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                      gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                    else 0
            else 0) +
          (∑ τ ∈ Tuples,
            if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max c)) (R_max c), ∑ r' ∈ Finset.Icc (-(R_max c)) (R_max c),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 = 0 ∧
                        (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                      gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                    else 0
            else 0) +
          (∑ τ ∈ Tuples,
            if hq : c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
              haveI : NeZero (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hq⟩
              ∑ w : (ZMod (c * (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)))ˣ,
                ∑ r ∈ Finset.Icc (-(R_max c)) (R_max c), ∑ r' ∈ Finset.Icc (-(R_max c)) (R_max c),
                  ∑ k ∈ K_box, ∑ l ∈ K_box,
                    if bilValid scale c (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) (ετ τ) w r r' k l ∧
                        r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                        (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                      gapWeight B T₀ k ^ 2 * gapWeight B T₀ l ^ 2 *
                        radWeightQ N₀ scale c Q_lev r * radWeightQ N₀ scale c Q_lev r'
                    else 0
            else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      unfold innerSum
      split_ifs with hq
      · simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => ?_
        by_cases h1 : r * r' + (scale : ℤ) ^ 2 = 0 <;>
          by_cases h2 : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 <;>
          simp [h1, h2]
      · ring
    rw [hsplit]
    have hA := bilDiff_caseA_c_le (B := B) (N₀ := N₀) hT₀ hscale hc1 hB1 hN1 Tuples hTuples ετ hετ hX1 hX2_c hτ
    have hB := bilDiff_caseB_c_le (B := B) (N₀ := N₀) hT₀ hscale hc1 Tuples hTuples ετ hετ hXsc hτ
    have hC1 := bilDiff_caseC1_c_le (B := B) (N₀ := N₀) hT₀ hscale hc1 hB1 Tuples hTuples ετ hετ hX1 hX2_c hτ
    have hC2 := bilDiff_caseC2_c_le (B := B) (N₀ := N₀) hT₀ hscale hc1 hB1 Tuples hTuples ετ hετ hX1 hX2_c hτ
    linarith
  have hstep2 :
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ * ∑ τ ∈ Tuples, innerSum c τ) ≤
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          ((scale : ℝ) * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 * H_A c)) +
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          (64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev)) +
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          (16 * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    have hmul := mul_le_mul_of_nonneg_left (hper_c c hc)
      (show 0 ≤ 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ by positivity)
    linarith
  refine hstep2.trans ?_
  -- Step 3: Sum each of the 3 pieces over `c ∈ Finset.Icc 1 C_max`.
  have hharm : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ))⁻¹) ≤ L_log := by
    refine (harmonic_sum_le C_max).trans ?_
    unfold L_log
    have hCf : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
    have hmax : max (1 : ℝ) (C_max : ℝ) ≤ max 1 (1 / (a * Q_lev)) := max_le_max le_rfl hCf
    exact add_le_add le_rfl (Real.log_le_log (by positivity) hmax)
  have hinvsq : (∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have h := sum_inv_sq_Icc_le 0 C_max
    simpa using h
  have hdiv_sc : (((Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2)).card : ℝ) ≤ (τ_div : ℝ) := by
    have hsc2_pos : 0 < scale ^ 2 := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
    have hsub : (Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2) ⊆ (scale ^ 2).divisors := by
      intro c hc
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hc).2, hsc2_pos.ne'⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (hτ (scale ^ 2) hsc2_pos (by omega))
  have hN_div_Q : N₀ / Q_lev ≤ 64 * (scale : ℝ) := by
    rw [div_le_iff₀ hQpos]
    unfold Q_lev
    calc
      N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 := hN2
      _ ≤ 16 * (scale : ℝ) * (4 * (T₀ : ℝ) ^ 2) * (T₀ : ℝ) ^ 2 := by gcongr
      _ = 64 * (scale : ℝ) * (T₀ : ℝ) ^ 4 := by ring
  -- Bound on Case A sum over `c`:
  have hSumA :
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          ((scale : ℝ) * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 * H_A c)) ≤
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₂ := by
    have hHA_sum :
        (∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ * H_A c) ≤
          (640 + 512 + 128 + 4608 + 9216) * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
            (Q_lev / N₀) +
          524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) := by
      have hterm_le (c : ℕ) (hc_mem : c ∈ Finset.Icc 1 C_max) :
          (c : ℝ)⁻¹ * H_A c ≤
            (if c ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) else 0) +
            (if c ∣ scale ^ 2 then 512 * (scale : ℝ) * Q_lev / N₀ else 0) +
            2 * (τ_div : ℝ) * (c : ℝ)⁻¹ +
            36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * ((c : ℝ) ^ 2)⁻¹ +
            9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * (Q_lev / N₀) * (c : ℝ)⁻¹ +
            524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev ^ 2 / N₀ ^ 2) := by
        have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc_mem).1
        have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc_mem).1
        have hcinv1 : (c : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
        unfold H_A
        dsimp only
        rw [mul_add, mul_add, mul_add, mul_add]
        have hp1 :
            (c : ℝ)⁻¹ * (if c ∣ scale ^ 2 then
              2 * (4 * heightK * (scale : ℝ) + 1 + 8 * (32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀)) else 0) ≤
            (if c ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) else 0) +
            (if c ∣ scale ^ 2 then 512 * (scale : ℝ) * Q_lev / N₀ else 0) := by
          split_ifs with hcd
          · have h1le : (1 : ℝ) ≤ heightK * (scale : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hsc1
            have hlin : (c : ℝ)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) ≤ 10 * heightK * (scale : ℝ) := by
              have : 2 * (4 * heightK * (scale : ℝ) + 1) ≤ 10 * heightK * (scale : ℝ) := by linarith
              exact (mul_le_of_le_one_left (by positivity) hcinv1).trans this
            have hR : (c : ℝ)⁻¹ * (2 * (8 * (32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀))) =
                512 * (scale : ℝ) * Q_lev / N₀ := by
              field_simp [hcpos.ne', hNpos.ne']; ring
            linarith [show (c : ℝ)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1 +
              8 * (32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀))) =
              (c : ℝ)⁻¹ * (2 * (4 * heightK * (scale : ℝ) + 1)) +
              (c : ℝ)⁻¹ * (2 * (8 * (32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀))) by ring]
          · simp
        have hp2 :
            (c : ℝ)⁻¹ * (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) ≤
              2 * (τ_div : ℝ) * (c : ℝ)⁻¹ := by
          split_ifs
          · linarith
          · rw [mul_zero]; positivity
        have hp3 :
            (c : ℝ)⁻¹ * (36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ)) =
              36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * ((c : ℝ) ^ 2)⁻¹ := by
          field_simp [hcpos.ne']
        have hp4 :
            (c : ℝ)⁻¹ * (288 * heightK * (scale : ℝ) * (τ_div : ℝ) *
                (32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀ / (c : ℝ))) =
              9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * (Q_lev / N₀) * (c : ℝ)⁻¹ := by
          field_simp [hcpos.ne', hNpos.ne']; ring
        have hp5 :
            (c : ℝ)⁻¹ * (512 * (τ_div : ℝ) *
                ((32 * (scale : ℝ) * (c : ℝ) * Q_lev / N₀) ^ 2 / (c : ℝ))) =
              524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev ^ 2 / N₀ ^ 2) := by
          field_simp [hcpos.ne', hNpos.ne']; ring
        linarith
      refine (Finset.sum_le_sum hterm_le).trans ?_
      simp_rw [Finset.sum_add_distrib]
      have hs1a :
          (∑ c ∈ Finset.Icc 1 C_max, if c ∣ scale ^ 2 then 10 * heightK * (scale : ℝ) else 0) ≤
            640 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 : (1 : ℝ) ≤ 64 * (scale : ℝ) * (Q_lev / N₀) := by
          have : N₀ ≤ 64 * (scale : ℝ) * Q_lev := (div_le_iff₀ hQpos).mp hN_div_Q
          rw [mul_div_assoc', one_le_div hNpos]; exact this
        have hK_le : heightK ≤ heightK ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
        calc
          (((Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2)).card : ℝ) * (10 * heightK * (scale : ℝ))
              ≤ (τ_div : ℝ) * (10 * heightK * (scale : ℝ)) := mul_le_mul_of_nonneg_right hdiv_sc (by positivity)
          _ = 10 * heightK * (τ_div : ℝ) * 1 * (scale : ℝ) * 1 := by ring
          _ ≤ 10 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 2 * (64 * (scale : ℝ) * (Q_lev / N₀)) := by
            have hsc_sq : (scale : ℝ) ≤ (scale : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hscpos.le hsc1
            gcongr
          _ = 640 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by ring
      have hs1b :
          (∑ c ∈ Finset.Icc 1 C_max, if c ∣ scale ^ 2 then 512 * (scale : ℝ) * Q_lev / N₀ else 0) ≤
            512 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hK2 : (1 : ℝ) ≤ heightK ^ 2 := one_le_pow₀ hK1
        have hsc3 : (scale : ℝ) ≤ (scale : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
          nlinarith
        calc
          (((Finset.Icc 1 C_max).filter (fun c => c ∣ scale ^ 2)).card : ℝ) * (512 * (scale : ℝ) * Q_lev / N₀)
              ≤ (τ_div : ℝ) * (512 * (scale : ℝ) * Q_lev / N₀) := mul_le_mul_of_nonneg_right hdiv_sc (by positivity)
          _ = 512 * 1 * (τ_div : ℝ) * 1 * (scale : ℝ) * (Q_lev / N₀) := by ring
          _ ≤ 512 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by gcongr
      have hs2 :
          (∑ c ∈ Finset.Icc 1 C_max, 2 * (τ_div : ℝ) * (c : ℝ)⁻¹) ≤
            128 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        rw [← Finset.mul_sum]
        have h1 : (1 : ℝ) ≤ 64 * (scale : ℝ) * (Q_lev / N₀) := by
          have : N₀ ≤ 64 * (scale : ℝ) * Q_lev := (div_le_iff₀ hQpos).mp hN_div_Q
          rw [mul_div_assoc', one_le_div hNpos]; exact this
        have hK2 : (1 : ℝ) ≤ heightK ^ 2 := one_le_pow₀ hK1
        have hsc2 : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
        calc
          2 * (τ_div : ℝ) * ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹
              ≤ 2 * (τ_div : ℝ) * L_log := mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = 2 * 1 * (τ_div : ℝ) * L_log * 1 * 1 := by ring
          _ ≤ 2 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 2 * (64 * (scale : ℝ) * (Q_lev / N₀)) := by gcongr
          _ = 128 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by ring
      have hs3 :
          (∑ c ∈ Finset.Icc 1 C_max, 36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * ((c : ℝ) ^ 2)⁻¹) ≤
            4608 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        rw [← Finset.mul_sum]
        have h1 : (1 : ℝ) ≤ 64 * (scale : ℝ) * (Q_lev / N₀) := by
          have : N₀ ≤ 64 * (scale : ℝ) * Q_lev := (div_le_iff₀ hQpos).mp hN_div_Q
          rw [mul_div_assoc', one_le_div hNpos]; exact this
        calc
          36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * ∑ c ∈ Finset.Icc 1 C_max, ((c : ℝ) ^ 2)⁻¹
              ≤ 36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hinvsq (by positivity)
          _ = 72 * heightK ^ 2 * (τ_div : ℝ) * 1 * (scale : ℝ) ^ 2 * 1 := by ring
          _ ≤ 72 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 2 * (64 * (scale : ℝ) * (Q_lev / N₀)) := by gcongr
          _ = 4608 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by ring
      have hs4 :
          (∑ c ∈ Finset.Icc 1 C_max,
            9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * (Q_lev / N₀) * (c : ℝ)⁻¹) ≤
            9216 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        rw [← Finset.mul_sum]
        have hK_le : heightK ≤ heightK ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hK1
        have hsc23 : (scale : ℝ) ^ 2 ≤ (scale : ℝ) ^ 3 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hsc1
        calc
          9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * (Q_lev / N₀) * ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹
              ≤ 9216 * heightK * (scale : ℝ) ^ 2 * (τ_div : ℝ) * (Q_lev / N₀) * L_log :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
          _ ≤ 9216 * heightK ^ 2 * (scale : ℝ) ^ 3 * (τ_div : ℝ) * (Q_lev / N₀) * L_log := by gcongr
          _ = 9216 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by ring
      have hs5 :
          (∑ _c ∈ Finset.Icc 1 C_max, 524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev ^ 2 / N₀ ^ 2)) ≤
            524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show C_max + 1 - 1 = C_max by omega]
        have hCf : (C_max : ℝ) ≤ 1 / (a * Q_lev) := Nat.floor_le (by positivity)
        calc
          (C_max : ℝ) * (524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev ^ 2 / N₀ ^ 2))
              ≤ (1 / (a * Q_lev)) * (524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev ^ 2 / N₀ ^ 2)) :=
            mul_le_mul_of_nonneg_right hCf (by positivity)
          _ = 524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) := by
            field_simp [ha.ne', hQpos.ne', hNpos.ne']
      linarith
    have hfactor :
        (∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
            ((scale : ℝ) * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 * H_A c)) =
        36 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 *
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev ^ 2)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ * H_A c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hZ_sq, mul_inv]
      field_simp [hscpos.ne', hQpos.ne']
    rw [hfactor]
    have hHA_comb :
        (640 + 512 + 128 + 4608 + 9216) * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
            (Q_lev / N₀) +
          524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) ≤
        524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
          (Q_lev * (N₀ + 1 / a) / N₀ ^ 2) := by
      have hK2 : (1 : ℝ) ≤ heightK ^ 2 := one_le_pow₀ hK1
      have hsc23 : (scale : ℝ) ^ 2 ≤ (scale : ℝ) ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hsc1
      have hpart1 :
          (640 + 512 + 128 + 4608 + 9216) * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
              (Q_lev / N₀) ≤
            524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by
        have hnn : 0 ≤ heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) := by positivity
        nlinarith
      have hpart2 :
          524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) ≤
            524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / (a * N₀ ^ 2)) := by
        calc
          524288 * (τ_div : ℝ) * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2))
              = 524288 * 1 * (τ_div : ℝ) * 1 * (scale : ℝ) ^ 2 * (Q_lev / (a * N₀ ^ 2)) := by ring
          _ ≤ 524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / (a * N₀ ^ 2)) := by gcongr
      have hsum_eq :
          Q_lev / N₀ + Q_lev / (a * N₀ ^ 2) = Q_lev * (N₀ + 1 / a) / N₀ ^ 2 := by
        field_simp [ha.ne', hNpos.ne']
      linarith [show 524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
          (Q_lev * (N₀ + 1 / a) / N₀ ^ 2) =
          524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / N₀) +
          524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 * (Q_lev / (a * N₀ ^ 2)) by
        rw [← mul_add, hsum_eq]]
    calc
      36 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 *
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev ^ 2)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ * H_A c
          ≤ 36 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 4 * (49 * D_g) ^ 2 *
              (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev ^ 2)) *
              (524288 * heightK ^ 2 * (τ_div : ℝ) * L_log * (scale : ℝ) ^ 3 *
                (Q_lev * (N₀ + 1 / a) / N₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hHA_sum.trans hHA_comb) (by positivity)
      _ = (36 * heightK ^ 5 * bilPacketConst ^ 2 * (49 ^ 2 * 524288)) *
            Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₂ := by
          unfold P₀ T₂
          field_simp [hscpos.ne', hQpos.ne', hNpos.ne', ha.ne']
      _ ≤ bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₂ := by
          have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
          have hconst : 36 * heightK ^ 5 * bilPacketConst ^ 2 * (49 ^ 2 * 524288) ≤ bilOffConst := by
            unfold bilOffConst
            have hnn : 0 ≤ 36 * heightK ^ 5 * bilPacketConst ^ 2 := by positivity
            nlinarith
          gcongr
  -- Bound on Case B + Case C1 + Case C2 sums over `c`:
  have hT1_nn : 0 ≤ T₁ := by
    unfold T₁
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hSumB :
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          (64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev)) ≤
      36 * heightK ^ 5 * bilPacketConst ^ 2 * (64 * 4096) *
        Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by
    have hrew :
        (∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
            (64 * (τ_div : ℝ) ^ 2 * (scale : ℝ) * Q_lev)) =
        36 * 64 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 2 *
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hZ_sq, mul_inv]
      field_simp [hQpos.ne', hscpos.ne']
    rw [hrew]
    have hK35 : heightK ^ 3 ≤ heightK ^ 5 := by
      have : 1 ≤ heightK ^ 2 := one_le_pow₀ hK1
      nlinarith [pow_nonneg (show 0 ≤ heightK by linarith) 3]
    have hτ25 : (τ_div : ℝ) ^ 2 ≤ (τ_div : ℝ) ^ 5 := by
      have : (1 : ℝ) ≤ (τ_div : ℝ) ^ 3 := one_le_pow₀ hτ1
      nlinarith [sq_nonneg (τ_div : ℝ)]
    have hsc12 : (scale : ℝ) ≤ (scale : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hscpos.le hsc1
    have hB2T1 := B2N02_div_le_T1 hT₀ hscale hB1 hB2 hN1 hN2
    calc
      36 * 64 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 2 *
          (B ^ 2 * N₀ ^ 2 / ((scale : ℝ) * Q_lev)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹
          ≤ 36 * 64 * heightK ^ 5 * P₀ ^ 2 * (τ_div : ℝ) ^ 5 *
              (4096 * (scale : ℝ) * T₁) * L_log := by
            have hharm_nn : 0 ≤ ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ :=
              Finset.sum_nonneg fun _ _ => by positivity
            gcongr
      _ ≤ 36 * 64 * heightK ^ 5 * P₀ ^ 2 * (τ_div : ℝ) ^ 5 *
            (4096 * (scale : ℝ) ^ 2 * T₁) * L_log := by gcongr
      _ = 36 * heightK ^ 5 * bilPacketConst ^ 2 * (64 * 4096) *
            Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by unfold P₀; ring
  have hSumC :
      (∑ c ∈ Finset.Icc 1 C_max,
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
          (16 * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2)) ≤
      36 * heightK ^ 5 * bilPacketConst ^ 2 * (16 * 49 ^ 2 * 4096) *
        Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by
    have hrew :
        (∑ c ∈ Finset.Icc 1 C_max,
          36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_lev)⁻¹ *
            (16 * (49 * D_g) ^ 2 * (τ_div : ℝ) ^ 4 * (scale : ℝ) * (T₀ : ℝ) ^ 2)) =
        36 * 16 * 49 ^ 2 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 4 *
          (B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hZ_sq, mul_inv]
      unfold Q_lev
      field_simp [hT0pos.ne', hscpos.ne']
    rw [hrew]
    have hK35 : heightK ^ 3 ≤ heightK ^ 5 := by
      have : 1 ≤ heightK ^ 2 := one_le_pow₀ hK1
      nlinarith [pow_nonneg (show 0 ≤ heightK by linarith) 3]
    have hτ45 : (τ_div : ℝ) ^ 4 ≤ (τ_div : ℝ) ^ 5 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hτ1
    have hsc12 : (scale : ℝ) ≤ (scale : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hscpos.le hsc1
    have hC2T1 := B2D2N02_div_le_T1 hT₀ hscale hB1 hB2 hN1 hN2
    calc
      36 * 16 * 49 ^ 2 * heightK ^ 3 * P₀ ^ 2 * (τ_div : ℝ) ^ 4 *
          (B ^ 2 * D_g ^ 2 * N₀ ^ 2 / ((scale : ℝ) * (T₀ : ℝ) ^ 6)) *
          ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹
          ≤ 36 * 16 * 49 ^ 2 * heightK ^ 5 * P₀ ^ 2 * (τ_div : ℝ) ^ 5 *
              (4096 * (scale : ℝ) * T₁) * L_log := by
            have hharm_nn : 0 ≤ ∑ c ∈ Finset.Icc 1 C_max, (c : ℝ)⁻¹ :=
              Finset.sum_nonneg fun _ _ => by positivity
            gcongr
      _ ≤ 36 * 16 * 49 ^ 2 * heightK ^ 5 * P₀ ^ 2 * (τ_div : ℝ) ^ 5 *
            (4096 * (scale : ℝ) ^ 2 * T₁) * L_log := by gcongr
      _ = 36 * heightK ^ 5 * bilPacketConst ^ 2 * (16 * 49 ^ 2 * 4096) *
            Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by unfold P₀; ring
  have hBC_comb :
      36 * heightK ^ 5 * bilPacketConst ^ 2 * (64 * 4096) *
          Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
          (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ +
      36 * heightK ^ 5 * bilPacketConst ^ 2 * (16 * 49 ^ 2 * 4096) *
          Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
          (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ ≤
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by
    have hnn : 0 ≤ 36 * heightK ^ 5 * bilPacketConst ^ 2 *
        Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ := by positivity
    unfold bilOffConst
    nlinarith
  linarith [show bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
      (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * (T₁ + T₂) =
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₁ +
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_log * (scale : ℝ) ^ 2 * T₂ by ring]

/-! ### 2. Tuple-averaged `weightedPrice` reduction and `positiveCost` bound -/

/-- General tuple-averaged `j = 0` weighted spectral price reduction:
if `∑ τ ∈ I, R15Spec.positiveCost (N τ) (ε' τ) (profile U d) S (c τ) ≤ Q` uniformly over
all `|ε' τ| = 1`, `|U| ≤ 4`, and `R15Spec.small / Y ≤ d`, then
`∑ τ ∈ I, weightedPrice (N τ) (ε τ) Y 0 S (c τ) ≤ R15Spec.priceConstant * Q`. -/
theorem sum_weightedPrice_zero_le {ι : Type*} (I : Finset ι)
    (N : ι → ℕ) (hN : ∀ τ ∈ I, 0 < N τ)
    (ε : ι → ℤ) (hε : ∀ τ ∈ I, |ε τ| = 1)
    {Y : ℝ} (hY : 1 ≤ Y) {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n)
    (c : ι → ℕ → ℂ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hdom : ∀ (ε' : ι → ℤ), (∀ τ ∈ I, |ε' τ| = 1) →
      ∀ U d : ℝ, |U| ≤ 4 → R15Spec.small / Y ≤ d →
        (∑ τ ∈ I, R15Spec.positiveCost (N τ) (ε' τ) (R15Spec.profile U d) S (c τ)) ≤ Q) :
    (∑ τ ∈ I, weightedPrice (N τ) (ε τ) Y 0 S (c τ)) ≤ R15Spec.priceConstant * Q := by
  have hYpos : 0 < Y := by linarith
  have hsm_le : R15Spec.small / Y ≤ R15Spec.small := div_le_self R15Spec.small_pos.le hY
  have htl := testLoss_pos
  -- 1. Holomorphic sum at `j = 0` (`weightSet 0 = Ico 2 5`, cardinality `3`).
  have hhol :
      (∑ τ ∈ I, ∑ k ∈ weightSet 0, R15Spec.holCost (N τ) k S (fun n => conj (c τ n))) ≤
        3 * 128 ^ 2 * Q := by
    rw [Finset.sum_comm]
    have hper_k (k : ℕ) (hk : k ∈ weightSet 0) :
        (∑ τ ∈ I, R15Spec.holCost (N τ) k S (fun n => conj (c τ n))) ≤ 128 ^ 2 * Q := by
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by change 2 ^ (2 * 0) + 1 ≤ k at hl; omega)
      have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by change k < 4 * 2 ^ (2 * 0) + 1 at hu; omega)
      have hrew :
          (∑ τ ∈ I, R15Spec.holCost (N τ) k S (fun n => conj (c τ n))) =
            (32 * (k : ℝ)) ^ 2 *
              ∑ τ ∈ I, R15Spec.positiveCost (N τ) (-1) (R15Spec.profile 0 ((k : ℝ) / 2)) S (c τ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [R15Spec.holCost, R15Spec.holProfile, R15Spec.positive_conj, neg_zero]
      rw [hrew]
      have hd_k : R15Spec.small / Y ≤ (k : ℝ) / 2 :=
        hsm_le.trans (R15Spec.small_le_one.trans (by linarith))
      have hpos_le := hdom (fun _ => -1) (fun _ _ => by norm_num) 0 ((k : ℝ) / 2) (by simp) hd_k
      have h32 : (32 * (k : ℝ)) ^ 2 ≤ 128 ^ 2 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      exact (mul_le_mul_of_nonneg_left hpos_le (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h32 hQ)
    refine (Finset.sum_le_sum hper_k).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, weightSet, Nat.card_Ico]
    norm_num; ring
  -- 2. First ordinary sum (`conj ∘ c`).
  have hord1 :
      (∑ τ ∈ I, R15Spec.ordinaryCost (N τ) (ε τ) (2 ^ (2 * 0)) S (fun n => conj (c τ n))) ≤
        (4 * testLoss * 257) * Q := by
    simp only [mul_zero, pow_zero, R15Spec.ordinaryCost, Nat.cast_one, mul_one]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_l (l : ℕ) (hl : l ∈ Finset.range 257) :
        (∑ τ ∈ I, R15Spec.cost (N τ) (ε τ) (R15Spec.probe l) S (fun n => conj (c τ n))) ≤ Q := by
      let d_l : ℝ := if l < 64 then lowCenter else R15Spec.small
      have hu : |testSpeed l| ≤ 4 := by
        have hl' : (l : ℝ) ≤ 256 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        unfold testSpeed
        split
        · simp
        · rw [abs_of_nonneg (by positivity)]; linarith
      have hd : R15Spec.small ≤ d_l := by
        dsimp only [d_l]
        split
        · exact R15Spec.small_le_one.trans R15Spec.lowCenter_ge
        · exact le_rfl
      have hstep :
          (∑ τ ∈ I, R15Spec.cost (N τ) (ε τ) (R15Spec.probe l) S (fun n => conj (c τ n))) ≤
            ∑ τ ∈ I, R15Spec.positiveCost (N τ) (-ε τ) (R15Spec.profile (-testSpeed l) d_l) S (c τ) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        let : NeZero (N τ) := ⟨(hN τ hτ).ne'⟩
        have hc := R15Spec.cost_positive (N τ) (ε τ) (testSpeed l)
          (R15Spec.small_pos.trans_le hd) hS (fun n => conj (c τ n))
        rwa [R15Spec.positive_conj] at hc
      exact hstep.trans (hdom (fun τ => -ε τ) (fun τ hτ => by simpa using hε τ hτ)
        (-testSpeed l) d_l (by rwa [abs_neg]) (hsm_le.trans hd))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_l) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    push_cast
    ring_nf
    exact le_rfl
  -- 3. Weighted exceptional sum.
  have hexc :
      (∑ τ ∈ I, weightedExceptionalCost (N τ) (ε τ) Y S (fun n => conj (c τ n))) ≤
        (exceptionalMinimum ^ 2)⁻¹ * Q := by
    have hstep :
        (∑ τ ∈ I, weightedExceptionalCost (N τ) (ε τ) Y S (fun n => conj (c τ n))) ≤
          (exceptionalMinimum ^ 2)⁻¹ *
            ∑ τ ∈ I, R15Spec.positiveCost (N τ) (-ε τ) (R15Spec.profile 0 (R15Spec.small / Y)) S (c τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ hτ => ?_
      let : NeZero (N τ) := ⟨(hN τ hτ).ne'⟩
      exact weightedExceptionalCost_le_positiveCost (N τ) (ε τ) hY hS (c τ)
    exact hstep.trans (mul_le_mul_of_nonneg_left
      (hdom (fun τ => -ε τ) (fun τ hτ => by simpa using hε τ hτ) 0 (R15Spec.small / Y) (by simp) le_rfl)
      (by positivity))
  -- 4. Second ordinary sum (`-ε`, unconjugated `c`).
  have hord2 :
      (∑ τ ∈ I, R15Spec.ordinaryCost (N τ) (-ε τ) (2 ^ (2 * 0)) S (c τ)) ≤
        (4 * testLoss * 257) * Q := by
    simp only [mul_zero, pow_zero, R15Spec.ordinaryCost, Nat.cast_one, mul_one]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_l (l : ℕ) (hl : l ∈ Finset.range 257) :
        (∑ τ ∈ I, R15Spec.cost (N τ) (-ε τ) (R15Spec.probe l) S (c τ)) ≤ Q := by
      let d_l : ℝ := if l < 64 then lowCenter else R15Spec.small
      have hu : |testSpeed l| ≤ 4 := by
        have hl' : (l : ℝ) ≤ 256 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        unfold testSpeed
        split
        · simp
        · rw [abs_of_nonneg (by positivity)]; linarith
      have hd : R15Spec.small ≤ d_l := by
        dsimp only [d_l]
        split
        · exact R15Spec.small_le_one.trans R15Spec.lowCenter_ge
        · exact le_rfl
      have hstep :
          (∑ τ ∈ I, R15Spec.cost (N τ) (-ε τ) (R15Spec.probe l) S (c τ)) ≤
            ∑ τ ∈ I, R15Spec.positiveCost (N τ) (-ε τ) (R15Spec.profile (testSpeed l) d_l) S (c τ) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        let : NeZero (N τ) := ⟨(hN τ hτ).ne'⟩
        exact R15Spec.cost_positive (N τ) (-ε τ) (testSpeed l)
          (R15Spec.small_pos.trans_le hd) hS (c τ)
      exact hstep.trans (hdom (fun τ => -ε τ) (fun τ hτ => by simpa using hε τ hτ)
        (testSpeed l) d_l hu (hsm_le.trans hd))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_l) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    push_cast
    ring_nf
    exact le_rfl
  -- Combine all 4 terms.
  unfold weightedPrice R15Spec.priceConstant
  simp_rw [Finset.sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add hhol hord1) hexc) hord2).trans_eq (by ring)

/-- Uniform tuple-averaged `positiveCost` bound for `bilDiffCoeff` across ALL `|U| ≤ 4`
and `R15Spec.small / Y₂ ≤ d`. -/
theorem bilDiff_positiveCost_sum_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Y₂ Kχ Kw α β U d : ℝ}
    {T₀ scale X τ_div : ℕ}
    (hT₀ : 1 ≤ T₀) (hscale : 1 ≤ scale)
    (hB1 : 1 ≤ B) (hB2 : B ≤ 4 * (T₀ : ℝ) ^ 2)
    (hN1 : 1 ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2)
    (hY₂ : 1 ≤ Y₂) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hU : |U| ≤ 4) (hd_lo : R15Spec.small / Y₂ ≤ d)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (Tuples : Finset (ℕ × ℕ × ℕ × ℕ))
    (hTuples : ∀ τ ∈ Tuples,
      T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
      T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
      (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1))
    (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ) (hετ : ∀ τ ∈ Tuples, |ετ τ| = 1)
    (hX1 : 4 * T₀ ^ 2 ≤ X)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) *
      (⌊1 / (lowHeight (R15Spec.small / Y₂) N₀ * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_lev : ℝ := (T₀ : ℝ) ^ 4
    let aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
    let L_logY : ℝ := 1 + Real.log (max 1 (1 / (aY * Q_lev)))
    let D_g : ℝ := max 1 ((T₀ : ℝ) ^ 2 / B)
    let T₁ : ℝ := Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))
    let T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
    (∑ τ ∈ Tuples,
      R15Spec.positiveCost ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) ≤
      15552 * Kχ ^ 2 * Kw ^ 4 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * T₁ +
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * L_logY * (scale : ℝ) ^ 2 * (T₁ + T₂Y) := by
  intro Q_lev aY L_logY D_g T₁ T₂Y
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hYpos : 0 < Y₂ := by linarith
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hdY : 0 < R15Spec.small / Y₂ := div_pos R15Spec.small_pos hYpos
  have hd : 0 < d := hdY.trans_le hd_lo
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hNpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hNpos).1
  have haY_le : aY ≤ a := by
    unfold aY a lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinv_le : 1 / a ≤ 1 / aY := one_div_le_one_div_of_le haY_pos haY_le
  have hinvQ_le : 1 / (a * Q_lev) ≤ 1 / (aY * Q_lev) :=
    one_div_le_one_div_of_le (mul_pos haY_pos hQpos) (mul_le_mul_of_nonneg_right haY_le hQpos.le)
  have hX2_d :
      4 * (⌈64 * heightK * (scale : ℝ) *
        (⌊1 / (a * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ^ 2 + scale ^ 2 ≤ X := by
    have hfl : ⌊1 / (a * (T₀ : ℝ) ^ 4)⌋₊ ≤ ⌊1 / (aY * (T₀ : ℝ) ^ 4)⌋₊ := Nat.floor_mono hinvQ_le
    have hflR : (⌊1 / (a * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) ≤ (⌊1 / (aY * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) := by exact_mod_cast hfl
    have hcl : ⌈64 * heightK * (scale : ℝ) * (⌊1 / (a * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉ ≤
        ⌈64 * heightK * (scale : ℝ) * (⌊1 / (aY * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉ := by
      refine Int.ceil_mono ?_
      have := one_le_heightK
      gcongr
    have hto : (⌈64 * heightK * (scale : ℝ) * (⌊1 / (a * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat ≤
        (⌈64 * heightK * (scale : ℝ) * (⌊1 / (aY * (T₀ : ℝ) ^ 4)⌋₊ : ℝ) * (T₀ : ℝ) ^ 4⌉).toNat := by omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hto 2)) _).trans hX2
  -- Bound each tuple's `positiveCost` by `18 * coeffSq + R15.off`.
  have hper_tau (τ : ℕ × ℕ × ℕ × ℕ) (hτm : τ ∈ Tuples) :
      R15Spec.positiveCost ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) ≤
      18 * coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) +
      (if hN : (τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1) ≠ 0 then
        haveI : NeZero ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1)) := ⟨hN⟩
        R15.off ((τ.2.1 * τ.2.2.2) * (τ.1 * τ.2.2.1))
          (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)))
          (R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))) a b
      else 0) := by
    have hp := hTuples τ hτm
    set u := τ.2.1 * τ.2.2.2
    set v := τ.1 * τ.2.2.1
    have hlev_eq : (τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2) = u * v := by unfold u v; ring
    have huv_pos : 0 < u * v := by
      have : 0 < T₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
      have h1 : 0 < τ.1 := lt_of_lt_of_le this hp.1
      have h2 : 0 < τ.2.1 := lt_of_lt_of_le this hp.2.2.1
      have h3 : 0 < τ.2.2.1 := lt_of_lt_of_le this hp.2.2.2.2.1
      have h4 : 0 < τ.2.2.2 := lt_of_lt_of_le this hp.2.2.2.2.2.2.1
      unfold u v; positivity
    rw [hlev_eq, dite_eq_left huv_pos.ne']
    let : NeZero (u * v) := ⟨huv_pos.ne'⟩
    have hε0 : ετ τ ≠ 0 := by intro h; have := hετ τ hτm; simp [h] at this
    have hpkt_eq :
        R15Gram.packet (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) =
        R15Gram.packet (ετ τ) (R15Spec.profile U d) (R15.leftBand N₀)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) := by
      funext z
      unfold R15Gram.packet
      symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      · intro m _ hnot
        have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
          intro hmem; apply hnot
          refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
          · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
          · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
        unfold bilDiffCoeff
        rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
    have hpos_eq :
        R15Spec.positiveCost (u * v) (ετ τ) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) =
        R15Spec.positiveCost (u * v) (ετ τ) (R15Spec.profile U d) (R15.leftBand N₀)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) := by
      unfold R15Spec.positiveCost; rw [hpkt_eq]
    rw [hpos_eq]
    have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand N₀) a b :=
      R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm
    have hps := R15.positive_single (u * v) hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
      (R15Gram.profile_bound U d) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v)
    rw [← hpkt_eq] at hps
    refine hps.trans (add_le_add ?_ le_rfl)
    have hsub_band : R15.leftBand N₀ ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := by
      intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hcsq_le : coeffSq (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) ≤
        coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ => sq_nonneg _
    exact mul_le_mul hlog hcsq_le (coeffSq_nonneg _ _) (by norm_num)
  refine (Finset.sum_le_sum hper_tau).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Apply `bilDiff_diag_sum_le` and `bilDiff_off_sum_le`.
  have hτ_pos : 1 ≤ τ_div := by
    have h1 : 1 ≤ X := by have : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀; omega
    simpa using hτ 1 zero_lt_one h1
  have hdiag := bilDiff_diag_sum_le (α := α) (β := β) hT₀ hscale hB1 hB2 hN1 hKχ hKw
    (fun t => by simpa [iteratedDeriv_zero] using hχ_deriv 0 (by decide) t)
    hW₁_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁_deriv 0 (by decide) x)
    hW₂_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂_deriv 0 (by decide) x)
    Tuples hTuples hτ_pos (fun m hm hm4 => hτ m hm (hm4.trans hX1))
  have hoff := bilDiff_off_sum_le (α := α) (β := β) hT₀ hscale hB1 hB2 hN1 hN2 hKχ hKw hU hd
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
    Tuples hTuples ετ hετ hX1 hX2_d hτ
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hdiag (by norm_num)).trans_eq (by ring)
  · refine hoff.trans ?_
    have hL_le : 1 + Real.log (max 1 (1 / (a * Q_lev))) ≤ L_logY := by
      unfold L_logY
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl hinvQ_le))
    have hT2_le : B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev ≤ T₂Y := by
      unfold T₂Y; gcongr
    have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (a * Q_lev))) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (a * Q_lev)))]
    have hLY_nn : 0 ≤ L_logY := hL_nn.trans hL_le
    have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
    have hT2_nn : 0 ≤ B ^ 2 * D_g ^ 2 * (N₀ + 1 / a) / Q_lev := by unfold D_g; positivity
    have hC_nn : 0 ≤ bilOffConst := bilOffConst_pos.le
    gcongr

/-! ### 3. Phase-factor helpers and Contract 2 main sieve theorems -/

theorem phaseFactor_zero (B N₀ : ℝ) (scale T₀ : ℕ) :
    phaseFactor B N₀ 0 0 scale T₀ = 1 := by
  unfold phaseFactor; simp

theorem phaseFactor_diag (B : ℝ) {N₀ : ℝ} (hN : 0 < N₀) (η : ℝ) (scale T₀ : ℕ) :
    phaseFactor B N₀ (η / N₀) (η / N₀) scale T₀ = (1 + 7 * |η| / (scale : ℝ)) ^ 2 := by
  unfold phaseFactor
  rw [sub_self, abs_zero, mul_zero, add_zero, one_pow, mul_one, abs_div, abs_of_pos hN]
  have : 7 * (|η| / N₀) * N₀ = 7 * |η| := by field_simp [hN.ne']
  rw [this]

set_option maxHeartbeats 800000 in
/-- **Contract 2 (Pascadi 2024 sparse-Fourier bilinear-difference exceptional Maass large sieve)**:
for any `δ > 0`, there exists `C > 0` such that for all `1 ≤ T₀`, `Q_lev = T₀⁴`,
`1 ≤ B ≤ 4 T₀²`, `1 ≤ scale`, `1 ≤ N₀ ≤ 16 * scale * B * T₀²`, `1 ≤ Y₂ ≤ Q_lev`,
any `C²` cutoff `χ` on `[1/2, 2]` with `‖χ^{(k)}‖ ≤ Kχ` (`k ≤ 2`),
any `C⁴` weights `W₁, W₂` on `[B/2, 2B]` with `‖W_j^{(k)}‖ ≤ Kw * B^(-k)` (`k ≤ 4`),
any linear phase twists `α, β : ℝ`, and any family `Tuples ⊆ [T₀, 2 T₀]⁴` with
`u = t₁' t₂'` coprime to `v = t₁ t₂` equipped with `WeightedSide ((t₁ * t₁') * (t₂ * t₂'))`,
```
  ∑ τ ∈ Tuples, ∫ i, Y₂^(2 * a τ i) * ‖∑ n ∈ Icc 1 ⌊2*N₀⌋₊, bilDiffCoeff ... n * B τ i n‖^2 ∂(μ τ 0)
    ≤ C * Kχ^2 * Kw^4 * phaseFactor^2 * (Q_lev * B * scale)^δ * scale^2 *
      (Q_lev * B^2 * min 1 (N₀ / (scale * B * T₀^2)) +
       B^2 * (max 1 (T₀^2 / B))^2 * (N₀ * Y₂) / Q_lev).
```
Applies identically to `P.B` (`ε = 1`), `P.B'` (`|ε| = 1`), `P.μd 0`, and `P.μd 0 + P.μc 0`. -/
theorem bilDiff_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T₀ scale : ℕ) (B N₀ Y₂ Kχ Kw α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ T₀ → 1 ≤ scale →
        let Q_lev : ℝ := (T₀ : ℝ) ^ 4
        1 ≤ B → B ≤ 4 * (T₀ : ℝ) ^ 2 →
        1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ →
        (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ∀ (Tuples : Finset (ℕ × ℕ × ℕ × ℕ)),
          (∀ τ ∈ Tuples,
            T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
            T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
            (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1)) →
        ∀ (Ω : (ℕ × ℕ × ℕ × ℕ) → Type) [∀ τ, MeasurableSpace (Ω τ)]
          (μ : ∀ τ, ℕ → Measure (Ω τ))
          (Bspec : ∀ τ, Ω τ → ℕ → ℂ) (a : ∀ τ, Ω τ → ℝ) (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ),
          (∀ τ ∈ Tuples, |ετ τ| = 1) →
          (∀ τ ∈ Tuples,
            WeightedSide ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ) (μ τ) (Bspec τ) (a τ)) →
        (∑ τ ∈ Tuples,
          ∫ i, Y₂ ^ (2 * a τ i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
                Bspec τ i n‖ ^ 2 ∂(μ τ 0)) ≤
          C * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) +
              B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  -- Choose integer `p ≥ 1` with `24 / p ≤ δ` so `τ⁵ ≤ Cdiv5 * M^(5δ/6)` and `L_log ≤ Clog * M^(δ/6)`.
  set p : ℕ := ⌈24 / δ⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_real : 24 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by unfold p; push_cast; linarith)
  have h24p_le : (24 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  have h20p_le : (20 : ℝ) / (p : ℝ) ≤ 5 * δ / 6 := by
    calc
      (20 : ℝ) / (p : ℝ) = (5 / 6 : ℝ) * ((24 : ℝ) / (p : ℝ)) := by ring
      _ ≤ (5 / 6 : ℝ) * δ := by gcongr
      _ = 5 * δ / 6 := by ring
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  have hK1 := one_le_heightK
  set Cx : ℝ := 4 * (4096 * heightK * Ca + 1) ^ 2 + 5
  have hCx_pos : 0 < Cx := by unfold Cx; positivity
  set Cdiv : ℝ := (p : ℝ) ^ (2 ^ p : ℕ) * Cx ^ (1 / (p : ℝ))
  have hCdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity
  set Clog : ℝ := 1 + Real.log (64 * Ca) + (δ / 6)⁻¹
  have hClog_pos : 0 < Clog := by
    have : 0 ≤ Real.log (64 * Ca) := Real.log_nonneg (by linarith)
    unfold Clog; positivity
  have hPC := R15Spec.priceConstant_pos
  have hBO := bilOffConst_pos
  set C : ℝ := R15Spec.priceConstant * (15552 + bilOffConst * (1 + Ca)) * Cdiv ^ 5 * Clog
  have hC_pos : 0 < C := by unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro T₀ scale B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hT₀ hscale Q_lev hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Tuples hTuples
    Ω _ μ Bspec a ετ hετ hWside
  have hT0_1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  have hQ1 : 1 ≤ Q_lev := by unfold Q_lev; exact one_le_pow₀ hT0_1
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hNpos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN1
  have hYpos : 0 < Y₂ := lt_of_lt_of_le zero_lt_one hY1
  set M_arg : ℝ := Q_lev * B * (scale : ℝ)
  have hM1 : 1 ≤ M_arg :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hB1) hsc1
  have hMpos : 0 < M_arg := lt_of_lt_of_le zero_lt_one hM1
  set S : Finset ℕ := Finset.Icc 1 ⌊2 * N₀⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  set aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
  have haY_inv : 1 / aY = Ca * Y₂ * N₀ := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hNpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  have haY_pos : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) hNpos).1
  have hN_le_64 : N₀ ≤ 64 * (scale : ℝ) * Q_lev := by
    unfold Q_lev
    calc
      N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 := hN2
      _ ≤ 16 * (scale : ℝ) * (4 * (T₀ : ℝ) ^ 2) * (T₀ : ℝ) ^ 2 := by gcongr
      _ = 64 * (scale : ℝ) * (T₀ : ℝ) ^ 4 := by ring
  have h1aYQ_le : 1 / (aY * Q_lev) ≤ 64 * Ca * M_arg := by
    have hrew : 1 / (aY * Q_lev) = Ca * (Y₂ / Q_lev) * N₀ := by
      rw [div_mul_eq_div_div, haY_inv]; ring
    rw [hrew]
    have hYQ1 : Y₂ / Q_lev ≤ 1 := (div_le_one hQpos).mpr hYQ
    have hscQ : (scale : ℝ) * Q_lev ≤ M_arg := by
      unfold M_arg
      have : Q_lev * 1 * (scale : ℝ) ≤ Q_lev * B * (scale : ℝ) := by gcongr
      linarith
    calc
      Ca * (Y₂ / Q_lev) * N₀ ≤ Ca * 1 * (64 * (scale : ℝ) * Q_lev) := by gcongr
      _ = 64 * Ca * ((scale : ℝ) * Q_lev) := by ring
      _ ≤ 64 * Ca * M_arg := by gcongr
  set C_maxY : ℕ := ⌊1 / (aY * Q_lev)⌋₊
  set R_top : ℤ := ⌈64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev⌉
  set X_Y : ℕ := max (4 * T₀ ^ 2) (4 * R_top.toNat ^ 2 + scale ^ 2)
  set τ_div : ℕ := r3Tau X_Y
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ X_Y → m.divisors.card ≤ τ_div :=
    fun m hm hmx => r3Tau_bound hm hmx
  have hX_le : (X_Y : ℝ) ≤ Cx * M_arg ^ 4 := by
    have hRtop_le : (R_top.toNat : ℝ) ≤ (4096 * heightK * Ca + 1) * M_arg ^ 2 := by
      have hR_nn : 0 ≤ R_top := Int.ceil_nonneg (by positivity)
      have hcast : (R_top.toNat : ℝ) = (R_top : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hR_nn
      rw [hcast]
      have hlt : (R_top : ℝ) < 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 :=
        Int.ceil_lt_add_one _
      have hC_le : (C_maxY : ℝ) ≤ 64 * Ca * M_arg :=
        (Nat.floor_le (by positivity)).trans h1aYQ_le
      have hscQ : (scale : ℝ) * Q_lev ≤ M_arg := by
        unfold M_arg
        have : Q_lev * 1 * (scale : ℝ) ≤ Q_lev * B * (scale : ℝ) := by gcongr
        linarith
      have h1M2 : (1 : ℝ) ≤ M_arg ^ 2 := one_le_pow₀ hM1
      calc
        (R_top : ℝ) ≤ 64 * heightK * (scale : ℝ) * (C_maxY : ℝ) * Q_lev + 1 := hlt.le
        _ = 64 * heightK * ((scale : ℝ) * Q_lev) * (C_maxY : ℝ) + 1 := by ring
        _ ≤ 64 * heightK * M_arg * (64 * Ca * M_arg) + M_arg ^ 2 := by gcongr
        _ = (4096 * heightK * Ca + 1) * M_arg ^ 2 := by ring
    have hsc2_le : (scale : ℝ) ^ 2 ≤ M_arg ^ 4 := by
      have hsc_M : (scale : ℝ) ≤ M_arg := by
        unfold M_arg
        have : 1 * 1 * (scale : ℝ) ≤ Q_lev * B * (scale : ℝ) := by gcongr
        linarith
      have h1 : (scale : ℝ) ^ 2 ≤ M_arg ^ 2 := pow_le_pow_left₀ hscpos.le hsc_M 2
      have h2 : M_arg ^ 2 ≤ M_arg ^ 4 := by
        have : (1 : ℝ) ≤ M_arg ^ 2 := one_le_pow₀ hM1
        nlinarith [sq_nonneg M_arg]
      exact h1.trans h2
    have h4T_le : (4 * T₀ ^ 2 : ℝ) ≤ Cx * M_arg ^ 4 := by
      have hT2Q : (T₀ : ℝ) ^ 2 ≤ Q_lev := by
        unfold Q_lev
        have : (1 : ℝ) ≤ (T₀ : ℝ) ^ 2 := one_le_pow₀ hT0_1
        nlinarith [sq_nonneg (T₀ : ℝ)]
      have hQM : Q_lev ≤ M_arg := by
        unfold M_arg
        have : Q_lev * 1 * 1 ≤ Q_lev * B * (scale : ℝ) := by gcongr
        linarith
      have hM14 : M_arg ≤ M_arg ^ 4 := by
        have : (1 : ℝ) ≤ M_arg ^ 3 := one_le_pow₀ hM1
        nlinarith
      have h4Cx : (4 : ℝ) ≤ Cx := by
        unfold Cx
        have : 0 ≤ 4 * (4096 * heightK * Ca + 1) ^ 2 := by positivity
        linarith
      have h1 : (4 * T₀ ^ 2 : ℝ) ≤ 4 * M_arg ^ 4 := by linarith
      have h2 : 4 * M_arg ^ 4 ≤ Cx * M_arg ^ 4 := mul_le_mul_of_nonneg_right h4Cx (by positivity)
      exact h1.trans h2
    have hpart2 : (4 * (R_top.toNat : ℝ) ^ 2 + (scale : ℝ) ^ 2) ≤ Cx * M_arg ^ 4 := by
      have hsq : (R_top.toNat : ℝ) ^ 2 ≤ (4096 * heightK * Ca + 1) ^ 2 * M_arg ^ 4 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hRtop_le 2).trans_eq (by ring)
      unfold Cx
      nlinarith [pow_pos hMpos 4]
    unfold X_Y
    rw [Nat.cast_max]
    push_cast
    exact max_le h4T_le hpart2
  have hτ_le : (τ_div : ℝ) ≤ Cdiv * M_arg ^ ((4 : ℝ) / (p : ℝ)) := by
    have h1 := r3Tau_rpow X_Y p hp_pos
    refine h1.trans ?_
    have hr1 : (X_Y : ℝ) ^ (1 / (p : ℝ)) ≤ (Cx * M_arg ^ 4) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by positivity)
    rw [Real.mul_rpow hCx_pos.le (by positivity), ← Real.rpow_natCast M_arg 4,
      ← Real.rpow_mul hMpos.le] at hr1
    calc
      (p : ℝ) ^ (2 ^ p : ℕ) * (X_Y : ℝ) ^ (1 / (p : ℝ))
          ≤ (p : ℝ) ^ (2 ^ p : ℕ) * (Cx ^ (1 / (p : ℝ)) * M_arg ^ ((4 : ℝ) * (1 / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * M_arg ^ ((4 : ℝ) / (p : ℝ)) := by unfold Cdiv; rw [mul_one_div]; ring
  have hτ5_le : (τ_div : ℝ) ^ 5 ≤ Cdiv ^ 5 * M_arg ^ (5 * δ / 6) := by
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_le 5
    rw [mul_pow, ← Real.rpow_mul_natCast hMpos.le] at h5
    refine h5.trans ?_
    have hexp : (4 : ℝ) / (p : ℝ) * ((5 : ℕ) : ℝ) ≤ 5 * δ / 6 := by
      calc
        (4 : ℝ) / (p : ℝ) * ((5 : ℕ) : ℝ) = (20 : ℝ) / (p : ℝ) := by push_cast; ring
        _ ≤ 5 * δ / 6 := h20p_le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hexp) (by positivity)
  have hlog_bound (x : ℝ) (hx1 : 1 ≤ x) (hx2 : x ≤ 64 * Ca * M_arg) :
      1 + Real.log x ≤ Clog * M_arg ^ (δ / 6) := by
    have hlog1 : Real.log x ≤ Real.log (64 * Ca) + Real.log M_arg := by
      have h := Real.log_le_log (by linarith) hx2
      rwa [Real.log_mul (by positivity) hMpos.ne'] at h
    have hlogM : Real.log M_arg ≤ (δ / 6)⁻¹ * M_arg ^ (δ / 6) :=
      log_le_rpow_const (by linarith) M_arg hM1
    have hMδ1 : 1 ≤ M_arg ^ (δ / 6) := Real.one_le_rpow hM1 (by linarith)
    have hlog64_nn : 0 ≤ Real.log (64 * Ca) := Real.log_nonneg (by linarith)
    unfold Clog
    nlinarith
  have hLlogY_le : 1 + Real.log (max 1 (1 / (aY * Q_lev))) ≤ Clog * M_arg ^ (δ / 6) :=
    hlog_bound _ (le_max_left _ _) (max_le (by nlinarith) h1aYQ_le)
  have hlog2B_le : 1 + Real.log (2 * B) ≤ Clog * M_arg ^ (δ / 6) := by
    refine hlog_bound (2 * B) (by linarith) ?_
    have hBM : B ≤ M_arg := by
      unfold M_arg
      have : 1 * B * 1 ≤ Q_lev * B * (scale : ℝ) := by gcongr
      linarith
    nlinarith
  -- Apply `WeightedSide` on each tuple and `sum_weightedPrice_zero_le`.
  have hsum_wside :
      (∑ τ ∈ Tuples,
        ∫ i, Y₂ ^ (2 * a τ i) *
          ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
            Bspec τ i n‖ ^ 2 ∂(μ τ 0)) ≤
      ∑ τ ∈ Tuples,
        weightedPrice ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ) Y₂ 0 S
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) := by
    refine Finset.sum_le_sum fun τ hτm => ?_
    have hwb := (hWside τ hτm Y₂ hY1 0 S hS_pos
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))).2
    have hpkt_simp :
        (fun i => Y₂ ^ (2 * a τ i) *
          ‖packet (Bspec τ) S (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) 0 i‖ ^ 2) =
        (fun i => Y₂ ^ (2 * a τ i) *
          ‖∑ n ∈ S, bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
            Bspec τ i n‖ ^ 2) := by
      funext i; simp [packet]
    rwa [hpkt_simp] at hwb
  set D_g : ℝ := max 1 ((T₀ : ℝ) ^ 2 / B)
  set T₁ : ℝ := Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2))
  set T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
  set Q_bd : ℝ :=
    15552 * Kχ ^ 2 * Kw ^ 4 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * T₁ +
    bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
      (τ_div : ℝ) ^ 5 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (T₁ + T₂Y)
  have hT1_nn : 0 ≤ T₁ := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2Y_nn : 0 ≤ T₂Y := by unfold T₂Y D_g; positivity
  have hQbd_nn : 0 ≤ Q_bd := by
    have h1 : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
    have h2 : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev)))]
    unfold Q_bd; positivity
  have hN_pos_τ : ∀ τ ∈ Tuples, 0 < (τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2) := by
    intro τ hτm
    have hp := hTuples τ hτm
    have h0 : 0 < T₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
    have h1 : 0 < τ.1 := lt_of_lt_of_le h0 hp.1
    have h2 : 0 < τ.2.1 := lt_of_lt_of_le h0 hp.2.2.1
    have h3 : 0 < τ.2.2.1 := lt_of_lt_of_le h0 hp.2.2.2.2.1
    have h4 : 0 < τ.2.2.2 := lt_of_lt_of_le h0 hp.2.2.2.2.2.2.1
    positivity
  have hprice := sum_weightedPrice_zero_le Tuples
    (fun τ => (τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) hN_pos_τ ετ hετ hY1 hS_pos
    (fun τ => bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))
    hQbd_nn (fun ε' hε' U d hU hd_lo =>
      bilDiff_positiveCost_sum_le hT₀ hscale hB1 hB2 hN1 hN2 hY1 hKχ hKw hU hd_lo
        hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
        Tuples hTuples ε' hε' (le_max_left _ _) (le_max_right _ _) hτ_bd)
  refine (hsum_wside.trans hprice).trans ?_
  -- Absorb `τ_div⁵ * L_log` into `M_arg ^ δ` and `N₀ + 1 / aY ≤ (1 + Ca) * (N₀ * Y₂)`.
  have hτ_ge1 : (1 : ℝ) ≤ (τ_div : ℝ) := by
    have h1 : 1 ≤ X_Y := by
      have : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀
      exact le_trans (by omega) (le_max_left _ _)
    exact_mod_cast (by simpa using hτ_bd 1 zero_lt_one h1 : 1 ≤ τ_div)
  have hτ25 : (τ_div : ℝ) ^ 2 ≤ (τ_div : ℝ) ^ 5 := by
    have h3 : (1 : ℝ) ≤ (τ_div : ℝ) ^ 3 := one_le_pow₀ hτ_ge1
    exact (le_mul_of_one_le_right (sq_nonneg _) h3).trans_eq (by ring)
  have hpf1 : 1 ≤ phaseFactor B N₀ α β scale T₀ ^ 2 :=
    one_le_pow₀ (one_le_phaseFactor hBpos.le hNpos.le)
  have hsc21 : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
  have hMδ_split : M_arg ^ (5 * δ / 6) * M_arg ^ (δ / 6) = M_arg ^ δ := by
    rw [← Real.rpow_add hMpos]
    congr 1; ring
  have hT2Y_le : T₂Y ≤ (1 + Ca) * (B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev) := by
    unfold T₂Y
    rw [haY_inv]
    have hNY : N₀ + Ca * Y₂ * N₀ ≤ (1 + Ca) * (N₀ * Y₂) :=
      (add_le_add (le_mul_of_one_le_right hNpos.le hY1) le_rfl).trans_eq (by ring)
    calc
      B ^ 2 * D_g ^ 2 * (N₀ + Ca * Y₂ * N₀) / Q_lev
          ≤ B ^ 2 * D_g ^ 2 * ((1 + Ca) * (N₀ * Y₂)) / Q_lev := by gcongr
      _ = (1 + Ca) * (B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev) := by ring
  set T₂ : ℝ := B ^ 2 * D_g ^ 2 * (N₀ * Y₂) / Q_lev
  have hT2_nn : 0 ≤ T₂ := by unfold T₂ D_g; positivity
  have hpart1 :
      15552 * Kχ ^ 2 * Kw ^ 4 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * T₁ ≤
        15552 * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
          M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by
    have hlog2_nn : 0 ≤ 1 + Real.log (2 * B) :=
      by exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
    calc
      15552 * Kχ ^ 2 * Kw ^ 4 * (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) * T₁
          = 15552 * Kχ ^ 2 * Kw ^ 4 * 1 * ((τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B))) * 1 * T₁ := by ring
      _ ≤ 15552 * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            ((Cdiv ^ 5 * M_arg ^ (5 * δ / 6)) * (Clog * M_arg ^ (δ / 6))) *
            (scale : ℝ) ^ 2 * (T₁ + T₂) := by
          have hmul_τ : (τ_div : ℝ) ^ 2 * (1 + Real.log (2 * B)) ≤
              (Cdiv ^ 5 * M_arg ^ (5 * δ / 6)) * (Clog * M_arg ^ (δ / 6)) :=
            mul_le_mul (hτ25.trans hτ5_le) hlog2B_le hlog2_nn (by positivity)
          have hT12 : T₁ ≤ T₁ + T₂ := le_add_of_nonneg_right hT2_nn
          gcongr
      _ = 15552 * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (M_arg ^ (5 * δ / 6) * M_arg ^ (δ / 6)) * (scale : ℝ) ^ 2 * (T₁ + T₂) := by ring
      _ = 15552 * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by rw [hMδ_split]
  have hpart2 :
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
        (τ_div : ℝ) ^ 5 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (T₁ + T₂Y) ≤
        bilOffConst * (1 + Ca) * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 *
          phaseFactor B N₀ α β scale T₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by
    have hL_nn : 0 ≤ 1 + Real.log (max 1 (1 / (aY * Q_lev))) :=
      by exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left (1 : ℝ) (1 / (aY * Q_lev))))
    have hT_le : T₁ + T₂Y ≤ (1 + Ca) * (T₁ + T₂) :=
      (add_le_add (le_mul_of_one_le_left hT1_nn (show 1 ≤ 1 + Ca by linarith only [hCa_ge1])) hT2Y_le).trans_eq (by ring)
    calc
      bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
          (τ_div : ℝ) ^ 5 * (1 + Real.log (max 1 (1 / (aY * Q_lev)))) * (scale : ℝ) ^ 2 * (T₁ + T₂Y)
          ≤ bilOffConst * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
              (Cdiv ^ 5 * M_arg ^ (5 * δ / 6)) * (Clog * M_arg ^ (δ / 6)) * (scale : ℝ) ^ 2 *
              ((1 + Ca) * (T₁ + T₂)) := by gcongr
      _ = bilOffConst * (1 + Ca) * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 *
            phaseFactor B N₀ α β scale T₀ ^ 2 * (M_arg ^ (5 * δ / 6) * M_arg ^ (δ / 6)) *
            (scale : ℝ) ^ 2 * (T₁ + T₂) := by ring
      _ = bilOffConst * (1 + Ca) * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 *
            phaseFactor B N₀ α β scale T₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by
        rw [hMδ_split]
  calc
    R15Spec.priceConstant * Q_bd
        ≤ R15Spec.priceConstant *
            (15552 * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
              M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) +
            bilOffConst * (1 + Ca) * Cdiv ^ 5 * Clog * Kχ ^ 2 * Kw ^ 4 *
              phaseFactor B N₀ α β scale T₀ ^ 2 * M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hPC.le
    _ = C * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
          M_arg ^ δ * (scale : ℝ) ^ 2 * (T₁ + T₂) := by unfold C; ring

/-- Specialization of `bilDiff_sieve` directly to `∂((P τ).μd 0)` (matching `watt_smooth_sieve_discrete`
verbatim, for BOTH `P.B` and `P.B'` from `WeightedTrace.weighted_resolution`). -/
theorem bilDiff_sieve_discrete {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T₀ scale : ℕ) (B N₀ Y₂ Kχ Kw α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ T₀ → 1 ≤ scale →
        let Q_lev : ℝ := (T₀ : ℝ) ^ 4
        1 ≤ B → B ≤ 4 * (T₀ : ℝ) ^ 2 →
        1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ →
        (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ∀ (Tuples : Finset (ℕ × ℕ × ℕ × ℕ)),
          (∀ τ ∈ Tuples,
            T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
            T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
            (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1)) →
        ∀ (Ω : (ℕ × ℕ × ℕ × ℕ) → Type) [∀ τ, MeasurableSpace (Ω τ)]
          (μd μc : ∀ τ, ℕ → Measure (Ω τ))
          (Bspec : ∀ τ, Ω τ → ℕ → ℂ) (a : ∀ τ, Ω τ → ℝ) (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ),
          (∀ τ ∈ Tuples, |ετ τ| = 1) →
          (∀ τ ∈ Tuples,
            WeightedSide ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ)
              (fun j => μd τ j + μc τ j) (Bspec τ) (a τ)) →
        (∑ τ ∈ Tuples,
          ∫ i, Y₂ ^ (2 * a τ i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
                Bspec τ i n‖ ^ 2 ∂(μd τ 0)) ≤
          C * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) +
              B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  obtain ⟨C, hC, hmain⟩ := bilDiff_sieve hδ
  refine ⟨C, hC, ?_⟩
  intro T₀ scale B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hT₀ hscale Q_lev hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Tuples hTuples
    Ω _ μd μc Bspec a ετ hετ hWside
  have hle :
      (∑ τ ∈ Tuples,
        ∫ i, Y₂ ^ (2 * a τ i) *
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
              Bspec τ i n‖ ^ 2 ∂(μd τ 0)) ≤
      ∑ τ ∈ Tuples,
        ∫ i, Y₂ ^ (2 * a τ i) *
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
              Bspec τ i n‖ ^ 2 ∂(μd τ 0 + μc τ 0) := by
    refine Finset.sum_le_sum fun τ hτm => ?_
    have hS_pos : ∀ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    have hint := (hWside τ hτm Y₂ hY1 0 (Finset.Icc 1 ⌊2 * N₀⌋₊) hS_pos
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1))).1
    have hpkt_simp :
        (fun i => Y₂ ^ (2 * a τ i) *
          ‖packet (Bspec τ) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1)) 0 i‖ ^ 2) =
        (fun i => Y₂ ^ (2 * a τ i) *
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
              Bspec τ i n‖ ^ 2) := by
      funext i; simp [packet]
    rw [hpkt_simp] at hint
    exact integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint
  exact hle.trans (hmain T₀ scale B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hT₀ hscale hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Tuples hTuples
    Ω (fun τ j => μd τ j + μc τ j) Bspec a ετ hετ hWside)

/-- Corollary of `bilDiff_sieve_discrete` matching the Contract 2 envelope
`(scale : ℝ) ^ 4 * (Q_lev * B ^ 2 * min 1 (N₀ / (scale * B * T₀ ^ 2)) + B ^ 4 * (max 1 (T₀ ^ 2 / B)) ^ 4 * (N₀ * Y₂) / Q_lev ^ 2)`. -/
theorem bilDiff_sieve_discrete_contract {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T₀ scale : ℕ) (B N₀ Y₂ Kχ Kw α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ T₀ → 1 ≤ scale →
        let Q_lev : ℝ := (T₀ : ℝ) ^ 4
        1 ≤ B → B ≤ 4 * (T₀ : ℝ) ^ 2 →
        1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (T₀ : ℝ) ^ 2 →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ →
        (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ →
        (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ∀ (Tuples : Finset (ℕ × ℕ × ℕ × ℕ)),
          (∀ τ ∈ Tuples,
            T₀ ≤ τ.1 ∧ τ.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.1 ∧ τ.2.1 ≤ 2 * T₀ ∧
            T₀ ≤ τ.2.2.1 ∧ τ.2.2.1 ≤ 2 * T₀ ∧ T₀ ≤ τ.2.2.2 ∧ τ.2.2.2 ≤ 2 * T₀ ∧
            (τ.2.1 * τ.2.2.2).Coprime (τ.1 * τ.2.2.1)) →
        ∀ (Ω : (ℕ × ℕ × ℕ × ℕ) → Type) [∀ τ, MeasurableSpace (Ω τ)]
          (μd μc : ∀ τ, ℕ → Measure (Ω τ))
          (Bspec : ∀ τ, Ω τ → ℕ → ℂ) (a : ∀ τ, Ω τ → ℝ) (ετ : (ℕ × ℕ × ℕ × ℕ) → ℤ),
          (∀ τ ∈ Tuples, |ετ τ| = 1) →
          (∀ τ ∈ Tuples,
            WeightedSide ((τ.1 * τ.2.1) * (τ.2.2.1 * τ.2.2.2)) (ετ τ)
              (fun j => μd τ j + μc τ j) (Bspec τ) (a τ)) →
        (∑ τ ∈ Tuples,
          ∫ i, Y₂ ^ (2 * a τ i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              bilDiffCoeff χ W₁ W₂ B N₀ α β scale (τ.2.1 * τ.2.2.2) (τ.1 * τ.2.2.1) n *
                Bspec τ i n‖ ^ 2 ∂(μd τ 0)) ≤
          C * Kχ ^ 2 * Kw ^ 4 * phaseFactor B N₀ α β scale T₀ ^ 2 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 4 *
            (Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) +
              B ^ 4 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 4 * (N₀ * Y₂) / Q_lev ^ 2) := by
  obtain ⟨C, hC, hmain⟩ := bilDiff_sieve_discrete hδ
  refine ⟨C, hC, ?_⟩
  intro T₀ scale B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hT₀ hscale Q_lev hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Tuples hTuples
    Ω _ μd μc Bspec a ετ hετ hWside
  refine (hmain T₀ scale B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hT₀ hscale hB1 hB2 hN1 hN2 hY1 hYQ hKχ hKw
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv Tuples hTuples
    Ω μd μc Bspec a ετ hετ hWside).trans ?_
  have hBpos : 0 < B := by linarith
  have hT0pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT₀
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hsc24 : (scale : ℝ) ^ 2 ≤ (scale : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
    nlinarith [sq_nonneg (scale : ℝ)]
  have hQ_le_BD2 : Q_lev ≤ B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 := by
    have h1 : (T₀ : ℝ) ^ 2 ≤ B * max 1 ((T₀ : ℝ) ^ 2 / B) := by
      rw [mul_max_of_nonneg _ _ hBpos.le, mul_div_cancel₀ _ hBpos.ne']
      exact le_max_right _ _
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    unfold Q_lev
    linarith [show ((T₀ : ℝ) ^ 2) ^ 2 = (T₀ : ℝ) ^ 4 by ring,
      show (B * max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 = B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 by ring]
  have hT2_le :
      B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (N₀ * Y₂) / Q_lev ≤
        B ^ 4 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 4 * (N₀ * Y₂) / Q_lev ^ 2 := by
    have hrew :
        B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (N₀ * Y₂) / Q_lev =
          (B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * Q_lev) * (N₀ * Y₂) / Q_lev ^ 2 := by
      field_simp [hQpos.ne']
    rw [hrew]
    have hnum :
        B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * Q_lev ≤
          B ^ 4 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hQ_le_BD2 (show 0 ≤ B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 by positivity)
      linarith [show B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2) =
        B ^ 4 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 4 by ring]
    gcongr
  have hM_nn : 0 ≤ (Q_lev * B * (scale : ℝ)) ^ δ := Real.rpow_nonneg (by positivity) δ
  have hT1_nn : 0 ≤ Q_lev * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (T₀ : ℝ) ^ 2)) :=
    mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2_nn : 0 ≤ B ^ 2 * (max 1 ((T₀ : ℝ) ^ 2 / B)) ^ 2 * (N₀ * Y₂) / Q_lev := by positivity
  gcongr

end Bfi47Spec.Bilinear
end

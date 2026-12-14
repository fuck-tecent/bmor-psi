import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicSectorLatticeCount
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicMinkowskiBoxGeom
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassSiegelWalfisz

/-!
# Short-Box Siegel-Walfisz Discrepancy Bridge for Cubic Type II Convolutions

Links unconditional Siegel-Walfisz prime ideal counts (`sw_short_sector_prime_ideal_asymptotic`
instantiated with `quantPITBoundsSW_unconditional`) and the `z_*`-rough lattice Fundamental
Lemma (`sector_zstar_rough_asymptotic`) to Cartesian short boxes in `[-G, G]^3`:
1. `halfOpenCell`: pairwise-disjoint half-open torus+norm cells `(X, X + Δ] × [a, b) × [c, d)`.
2. `sw_halfOpenCell_deg1_prime_asymptotic` and `sector_halfOpenCell_zstar_rough_asymptotic`:
   half-open cell asymptotics for degree-1 canonical primes and `z_*`-rough canonical elements.
3. `convDeg1Weight A0 γ` and `zStarModelWeight A0 D γ`: unified prime-convolution weight and
   matching norm-only `z_*`-rough smooth model.
4. `short_box_conv_sub_zStarModel_discrepancy`: arbitrary log-power discrepancy bound for
   `convDeg1Weight A0 - zStarModelWeight A0 D` on every axis-aligned integer box inside `[-G, G]^3`
   and every congruence class `mod M` (`1 <= M <= (log D)^A_Q`), ready for `norm_typeII_sw_hb_regime`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Half-Open Cells, Degree-1 Primes & Convolution Model Definitions -/

private lemma norm_natAbs_cast_eq {z : CubicInt} (hz : inFundDomain z) :
    (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by
  have h : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hz).le
  rw [← Int.cast_natCast (R := ℝ), h]

/-- Half-open Minkowski cell `(X, X + Δ] × [a, b) × [c, d)` in `(norm, torusU, torusVFrac)`. -/
def halfOpenCell (X Δ a b c d : ℝ) : Finset CubicInt :=
  (fundDomainIoc X Δ).filter (fun z =>
    a ≤ torusU z ∧ torusU z < b ∧ c ≤ torusVFrac z ∧ torusVFrac z < d)

/-- Degree-1 canonical prime element in `ℤ[∛2]`: `isCanonPrime π` with `π.norm.natAbs` prime. -/
def isDeg1CanonPrime (π : CubicInt) : Prop :=
  isCanonPrime π ∧ Nat.Prime π.norm.natAbs

/-- Convolution multiplicity weight `g_{A0}(γ) = #{α₀ ∈ A0 : ∃ deg-1 prime π₁, γ = canonRep (α₀ * π₁)}`. -/
def convDeg1Weight (A0 : Finset CubicInt) (γ : CubicInt) : ℝ :=
  ((A0.filter (fun α₀ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ)

/-- Convolution density factor `Λ(A0, X) = ∑_{α₀ ∈ A0} 1 / (N(α₀) * log (X / N(α₀)))`. -/
def convDensitySum (A0 : Finset CubicInt) (X : ℝ) : ℝ :=
  ∑ α₀ ∈ A0, 1 / ((α₀.norm.natAbs : ℝ) * Real.log (X / (α₀.norm.natAbs : ℝ)))

/-- `z_*`-roughness predicate at scale `D`: no prime `< zStar D` divides `γ.norm.natAbs`. -/
def zStarRoughPred (D : ℝ) (γ : CubicInt) : Prop :=
  ∀ p : ℕ, p.Prime → p < zStar D → ¬ p ∣ γ.norm.natAbs

/-- Norm-dependent `z_*`-rough smooth model matching `convDeg1Weight A0` in every short box
    and congruence class mod `M <= (log D)^A_Q`. -/
def zStarModelWeight (A0 : Finset CubicInt) (D : ℝ) (γ : CubicInt) : ℝ :=
  if zStarRoughPred D γ then
    convDensitySum A0 (γ.norm : ℝ) / (gamma0 * idealSurvivalProd (zStar D))
  else 0

/-- Axis-aligned integer box `[x₁, x₂) × [y₁, y₂) × [z₁, z₂)` in `CubicInt`. -/
def inIntBox (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ) (w : CubicInt) : Prop :=
  x₁ ≤ w.a ∧ w.a < x₂ ∧ y₁ ≤ w.b ∧ w.b < y₂ ∧ z₁ ≤ w.c ∧ w.c < z₂

lemma halfOpenCell_eq_sdiff_boundary {X Δ a b c d : ℝ}
    (_ha0 : 0 ≤ a) (_hab : a ≤ b) (_hb1 : b ≤ 1) (hc0 : 0 ≤ c) (_hcd : c ≤ d) (hd1 : d ≤ 1)
    (P : CubicInt → Prop) [DecidablePred P] :
    let S_cl := (sectorFundDomainIoc X Δ a b c d).filter P
    let S_ho := (halfOpenCell X Δ a b c d).filter P
    let B_u := (sectorFundDomainIoc X Δ b b c d).filter P
    let B_v := (sectorFundDomainIoc X Δ a b d d).filter P
    S_ho ⊆ S_cl ∧ S_cl \ S_ho ⊆ B_u ∪ B_v := by
  intro S_cl S_ho B_u B_v
  have hsub : S_ho ⊆ S_cl := by
    intro z hz
    simp only [S_ho, S_cl, halfOpenCell, sectorFundDomainIoc, Finset.mem_filter] at hz ⊢
    refine ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1.le, ?_⟩, hz.2⟩
    exact ⟨⌊torusV z⌋, hz.1.2.2.2.1, hz.1.2.2.2.2.le⟩
  refine ⟨hsub, ?_⟩
  intro z hz
  simp only [S_cl, S_ho, B_u, B_v, halfOpenCell, sectorFundDomainIoc, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_filter] at hz ⊢
  rcases hz with ⟨⟨⟨hIoc, hua, hub, hv_mod⟩, hPz⟩, hnot⟩
  have hdom : inFundDomain z := (mem_fundDomainIoc_iff.mp hIoc).1
  have hv_ico := torusVFrac_mem_Ico z
  by_cases hub_eq : torusU z = b
  · exact Or.inl ⟨⟨hIoc, hub_eq.ge, hub_eq.le, hv_mod⟩, hPz⟩
  · have hub_lt : torusU z < b := lt_of_le_of_ne hub hub_eq
    -- Must fail `c ≤ torusVFrac z ∧ torusVFrac z < d`, so `torusVFrac z = d` or `d = 1 ∧ torusVFrac z = 0`!
    rcases hv_mod with ⟨m, hmlo, hmhi⟩
    have hv_eq : inMod1Interval d d (torusV z) := by
      have hsub_int : ∃ k : ℤ, torusV z - (m : ℝ) = torusVFrac z + (k : ℝ) :=
        ⟨⌊torusV z⌋ - m, by unfold torusVFrac; push_cast; ring⟩
      rcases hsub_int with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0; simp only [Int.cast_zero, add_zero] at hk
        have hvc : c ≤ torusVFrac z := by linarith
        have hvd : torusVFrac z ≤ d := by linarith
        have hvd_eq : torusVFrac z = d := by
          by_contra hne
          exact hnot ⟨⟨hIoc, hua, hub_lt, hvc, lt_of_le_of_ne hvd hne⟩, hPz⟩
        exact ⟨⌊torusV z⌋, by unfold torusVFrac at hvd_eq; linarith, by unfold torusVFrac at hvd_eq; linarith⟩
      · -- Only possible if `k = 1`, `torusVFrac z = 0`, `d = 1`!
        have hk_ge1 : 1 ≤ k ∨ k ≤ -1 := by omega
        rcases hk_ge1 with hk1 | hkm1
        · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hd_eq1 : d = 1 := by linarith
          have hv0 : torusVFrac z = 0 := by linarith
          refine ⟨⌊torusV z⌋ - 1, ?_, ?_⟩
          · push_cast; unfold torusVFrac at hv0; linarith
          · push_cast; unfold torusVFrac at hv0; linarith
        · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hkm1
          exfalso; linarith
    exact Or.inr ⟨⟨hIoc, hua, hub, hv_eq⟩, hPz⟩

/-- Helper: bound `|S_ho - M|` from closed-rectangle bounds on `S_cl`, `B_u`, `B_v`. -/
lemma abs_halfOpenCell_card_sub_le {X Δ a b c d M E : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1)
    (P : CubicInt → Prop) [DecidablePred P]
    (hcl : |(((sectorFundDomainIoc X Δ a b c d).filter P).card : ℝ) - M| ≤ E)
    (hbu : (((sectorFundDomainIoc X Δ b b c d).filter P).card : ℝ) ≤ E)
    (hbv : (((sectorFundDomainIoc X Δ a b d d).filter P).card : ℝ) ≤ E) :
    |(((halfOpenCell X Δ a b c d).filter P).card : ℝ) - M| ≤ 3 * E := by
  have h := halfOpenCell_eq_sdiff_boundary (X := X) (Δ := Δ) ha0 hab hb1 hc0 hcd hd1 P
  have hsub := h.1
  have hsdiff := h.2
  set S_cl := (sectorFundDomainIoc X Δ a b c d).filter P
  set S_ho := (halfOpenCell X Δ a b c d).filter P
  set B_u := (sectorFundDomainIoc X Δ b b c d).filter P
  set B_v := (sectorFundDomainIoc X Δ a b d d).filter P
  have hdiff_nat : S_cl.card - S_ho.card ≤ B_u.card + B_v.card := by
    rw [← Finset.card_sdiff_of_subset hsub]
    exact le_trans (Finset.card_le_card hsdiff) (Finset.card_union_le _ _)
  have hle_nat : S_ho.card ≤ S_cl.card := Finset.card_le_card hsub
  have hdiff_R : (S_cl.card : ℝ) - (S_ho.card : ℝ) ≤ (B_u.card : ℝ) + (B_v.card : ℝ) := by
    have h1 : ((S_cl.card - S_ho.card : ℕ) : ℝ) = (S_cl.card : ℝ) - (S_ho.card : ℝ) :=
      Nat.cast_sub hle_nat
    have h2 : ((S_cl.card - S_ho.card : ℕ) : ℝ) ≤ ((B_u.card + B_v.card : ℕ) : ℝ) := by
      exact_mod_cast hdiff_nat
    push_cast at h2; linarith
  have hle_R : (S_ho.card : ℝ) ≤ (S_cl.card : ℝ) := by exact_mod_cast hle_nat
  have hcl_bd := abs_sub_le_iff.mp hcl
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Upper bound on the number of non-degree-1 canonical primes in `fundDomainIoc X Δ`:
    every such prime has norm `p^2` or `p^3` for some prime `p <= sqrt(X + Δ)`, hence at most
    `6 * sqrt(X + Δ) + 6` in total. -/
lemma card_nonDeg1_primes_le {X Δ : ℝ} (hX : 1 ≤ X) (hΔ0 : 0 ≤ Δ) (hΔX : Δ ≤ X) :
    (((primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs)).card : ℝ) ≤
      12 * Real.sqrt X := by
  set K : ℕ := Nat.sqrt ⌊X + Δ⌋₊
  have hsub : (primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs) ⊆
      ((Finset.Icc 1 K).filter Nat.Prime).biUnion canonPrimesOver := by
    intro π hπ
    have ⟨hπ_ioc, hnotp⟩ := Finset.mem_filter.mp hπ
    have hπ_mem := mem_primeFundDomainIoc_iff.mp hπ_ioc
    have hcp : isCanonPrime π := hπ_mem.1
    obtain ⟨p, ⟨hp_pr, hπ_over⟩, _⟩ := mem_canonPrimesOver_unique hcp
    have hp_dvd_norm : p ∣ π.norm.natAbs :=
      (prime_dvd_norm_natAbs_iff hp_pr (ne_zero_of_inFundDomain hcp.1)).mpr ⟨π, hπ_over, dvd_refl _⟩
    have hnorm_dvd_p3 : π.norm.natAbs ∣ p ^ 3 := by
      have hπ_dvd_p : π ∣ (p : CubicInt) :=
        ((mem_canonPrimesOver_iff hp_pr).mp hπ_over).2
      rcases hπ_dvd_p with ⟨k, hk⟩
      have hnd : π.norm ∣ ((p : CubicInt)).norm := ⟨k.norm, by rw [← CubicInt.norm_mul, ← hk]⟩
      have hnp : ((p : CubicInt)).norm = (p : ℤ) ^ 3 := by
        have hpc : ∀ m : ℕ, (m : CubicInt) = ⟨(m : ℤ), 0, 0⟩ := fun m => by
          induction m with
          | zero => rfl
          | succ n ih =>
            push_cast; rw [ih]; apply CubicInt.ext <;> simp [CubicInt.add_a, CubicInt.add_b, CubicInt.add_c]
        rw [hpc p]; unfold CubicInt.norm; ring
      rw [hnp] at hnd
      have := Int.natAbs_dvd_natAbs.mpr hnd
      simpa [Int.natAbs_pow] using this
    have hp2_dvd : p ^ 2 ∣ π.norm.natAbs := by
      have ⟨k, hk_le, hnorm_eq⟩ := (Nat.dvd_prime_pow hp_pr).mp hnorm_dvd_p3
      have hk_ne0 : k ≠ 0 := by
        intro hk0; subst hk0; rw [pow_zero] at hnorm_eq
        have hpos := norm_pos_of_inFundDomain hcp.1
        have hnorm1 : π.norm = 1 := by
          have hZ : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg hpos.le
          rw [hnorm_eq] at hZ; exact hZ.symm
        have hunit : IsUnit π := isUnit_iff_exists_inv.mpr ⟨cubicNormAdj π, by
          rw [mul_cubicNormAdj, hnorm1]; rfl⟩
        exact hcp.2.not_isUnit hunit
      have hk_ne1 : k ≠ 1 := by
        intro hk1; subst hk1; rw [pow_one] at hnorm_eq
        exact hnotp (hnorm_eq ▸ hp_pr)
      have hk_ge2 : 2 ≤ k := by omega
      rw [hnorm_eq]; exact Nat.pow_dvd_pow p hk_ge2
    have hnorm_pos : 0 < π.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hcp.1).ne'
    have hp2_le : p ^ 2 ≤ ⌊X + Δ⌋₊ :=
      le_trans (Nat.le_of_dvd hnorm_pos hp2_dvd) hπ_mem.2.2
    have hp_le_K : p ≤ K := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, hp_le_K⟩, hp_pr⟩, hπ_over⟩
  have hcard_nat : ((primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs)).card ≤ 3 * K := by
    calc _ ≤ (((Finset.Icc 1 K).filter Nat.Prime).biUnion canonPrimesOver).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, (canonPrimesOver p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ (Finset.Icc 1 K).filter Nat.Prime, 3 :=
          Finset.sum_le_sum fun p hp => card_canonPrimesOver_le_three (Finset.mem_filter.mp hp).2
      _ = ((Finset.Icc 1 K).filter Nat.Prime).card * 3 := by simp
      _ ≤ (Finset.Icc 1 K).card * 3 := Nat.mul_le_mul_right 3 (Finset.card_filter_le _ _)
      _ = 3 * K := by rw [Nat.card_Icc]; omega
  have hK_le : (K : ℝ) ≤ Real.sqrt (2 * X) := by
    have h1 : (K : ℝ) ^ 2 ≤ 2 * X := by
      have hnat : K ^ 2 ≤ ⌊X + Δ⌋₊ := by simpa [sq] using Nat.sqrt_le ⌊X + Δ⌋₊
      have hR : (K : ℝ) ^ 2 ≤ (⌊X + Δ⌋₊ : ℝ) := by exact_mod_cast hnat
      exact le_trans hR (le_trans (Nat.floor_le (by linarith)) (by linarith))
    exact Real.le_sqrt_of_sq_le h1
  have hsqrt2 : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg X)
  have hR : (((primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs)).card : ℝ) ≤ 3 * (K : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

set_option maxHeartbeats 600000 in
/-- Unconditional half-open cell asymptotic for degree-1 canonical prime ideals. -/
theorem sw_halfOpenCell_deg1_prime_asymptotic (A D : ℕ) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ {r : CubicInt}, r ∈ cubicUnitResidues M →
        ∀ {X Δ a b c d : ℝ},
          X₀ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A →
          0 ≤ Δ → Δ ≤ X →
          0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
          0 ≤ c → c ≤ d → d ≤ 1 → d - c ≤ 1 / 2 →
          |((((halfOpenCell X Δ a b c d).filter (fun π =>
              cubicCongr M π r ∧ isDeg1CanonPrime π)).card : ℝ) -
            ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X))| ≤
            C * (X / (Real.log X) ^ D + Δ ^ 2 / (X * (Real.log X) ^ 2)) := by
  obtain ⟨C1, X1, hC1_pos, hX1_16, hsw⟩ :=
    sw_short_sector_prime_ideal_asymptotic quantPITBoundsSW_unconditional A D
  have hlim : Tendsto (fun X : ℝ => (Real.log X) ^ D / Real.sqrt X) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) Real.tendsto_log_atTop)
    have hmul := h0.const_mul ((2 : ℝ) ^ D)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    dsimp only [Function.comp]
    rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 * Real.log X) = Real.log X by ring,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos, Real.exp_neg, ← div_eq_mul_inv]
    congr 2; ring
  obtain ⟨X2, hX2⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  refine ⟨3 * C1 + 12, max X1 (max X2 16), by positivity,
    le_trans (le_max_right X2 16) (le_max_right _ _), ?_⟩
  intro M hM r hr X Δ a b c d hX hM_le hΔ0 hΔX ha0 hab hb1 hba hc0 hcd hd1 hdc
  have hX1_le : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2_le : X2 ≤ X := le_trans (le_max_left X2 16) (le_trans (le_max_right _ _) hX)
  have hX16 : 16 ≤ X := le_trans (le_max_right X2 16) (le_trans (le_max_right _ _) hX)
  have hXpos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := Real.log_pos (by linarith)
  -- Step 1: Half-open cell asymptotic for ALL canonical primes (`isCanonPrime π`).
  have hsec_eq : ∀ a' b' c' d' : ℝ,
      (sectorFundDomainIoc X Δ a' b' c' d').filter (fun π => cubicCongr M π r ∧ isCanonPrime π) =
      (primeFundDomainIoc X Δ).filter (fun π =>
        cubicCongr M π r ∧ a' ≤ torusU π ∧ torusU π ≤ b' ∧ inMod1Interval c' d' (torusV π)) := by
    intro a' b' c' d'
    ext π
    simp only [sectorFundDomainIoc, Finset.mem_filter, mem_fundDomainIoc_iff, mem_primeFundDomainIoc_iff]
    constructor
    · rintro ⟨⟨⟨hdom, hlo, hhi⟩, hu1, hu2, hv⟩, hcM, hcp⟩
      have hna_eq := norm_natAbs_cast_eq hdom
      refine ⟨⟨hcp, (Nat.floor_lt (by linarith)).mpr (by linarith),
        (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩, hcM, hu1, hu2, hv⟩
    · rintro ⟨⟨hcp, hlo, hhi⟩, hcM, hu1, hu2, hv⟩
      have hna_eq := norm_natAbs_cast_eq hcp.1
      refine ⟨⟨⟨hcp.1, by linarith [(Nat.floor_lt (by linarith)).mp hlo],
        by linarith [(Nat.le_floor_iff (by linarith)).mp hhi]⟩, hu1, hu2, hv⟩, hcM, hcp⟩
  set E := C1 * (X / (Real.log X) ^ D + Δ ^ 2 / (X * (Real.log X) ^ 2))
  have hcl : |((((sectorFundDomainIoc X Δ a b c d).filter (fun π => cubicCongr M π r ∧ isCanonPrime π)).card : ℝ) -
      ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * (Δ / Real.log X))| ≤ E := by
    rw [hsec_eq]
    exact hsw hM hr hX1_le hM_le hΔ0 hΔX ha0 hab hb1 hba hcd hdc
  have hbu : (((sectorFundDomainIoc X Δ b b c d).filter (fun π => cubicCongr M π r ∧ isCanonPrime π)).card : ℝ) ≤ E := by
    rw [hsec_eq]
    have h := hsw hM hr hX1_le hM_le hΔ0 hΔX (a := b) (b := b) (by linarith) le_rfl hb1 (by linarith) hcd hdc
    simp only [sub_self, zero_mul, zero_div, sub_zero] at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hbv : (((sectorFundDomainIoc X Δ a b d d).filter (fun π => cubicCongr M π r ∧ isCanonPrime π)).card : ℝ) ≤ E := by
    rw [hsec_eq]
    have h := hsw hM hr hX1_le hM_le hΔ0 hΔX ha0 hab hb1 hba (c := d) (d := d) le_rfl (by linarith)
    simp only [sub_self, mul_zero, zero_div, zero_mul, sub_zero] at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hho_all := abs_halfOpenCell_card_sub_le ha0 hab hb1 hc0 hcd hd1
    (fun π => cubicCongr M π r ∧ isCanonPrime π) hcl hbu hbv
  -- Step 2: Subtract non-degree-1 primes (bounded by `12 * sqrt X <= 12 * X / (log X)^D`).
  set S_all := (halfOpenCell X Δ a b c d).filter (fun π => cubicCongr M π r ∧ isCanonPrime π)
  set S_deg1 := (halfOpenCell X Δ a b c d).filter (fun π => cubicCongr M π r ∧ isDeg1CanonPrime π)
  have hsub1 : S_deg1 ⊆ S_all := by
    intro π hπ
    dsimp only [S_deg1, S_all] at hπ ⊢
    rw [Finset.mem_filter] at hπ ⊢
    exact ⟨hπ.1, hπ.2.1, hπ.2.2.1⟩
  have hdiff_sub : S_all \ S_deg1 ⊆ (primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs) := by
    intro π hπ
    rw [Finset.mem_sdiff] at hπ
    dsimp only [S_all, S_deg1] at hπ
    rw [Finset.mem_filter, Finset.mem_filter] at hπ
    rcases hπ with ⟨⟨hcell, hcM, hcp⟩, hnot⟩
    have ⟨hioc, htor⟩ := Finset.mem_filter.mp hcell
    have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hioc
    have hna_eq := norm_natAbs_cast_eq hdom
    refine Finset.mem_filter.mpr ⟨mem_primeFundDomainIoc_iff.mpr ⟨hcp,
      (Nat.floor_lt (by linarith)).mpr (by linarith),
      (Nat.le_floor_iff (by linarith)).mpr (by linarith)⟩, ?_⟩
    intro hpr
    exact hnot ⟨hcell, hcM, hcp, hpr⟩
  have hsqrt_le : 12 * Real.sqrt X ≤ 12 * (X / (Real.log X) ^ D) := by
    have hlt := hX2 X hX2_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have h1 : (Real.log X) ^ D ≤ Real.sqrt X := (div_le_iff₀ (Real.sqrt_pos.mpr hXpos)).mp hlt.le |>.trans (by rw [one_mul])
    have h2 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
    have h3 : Real.sqrt X * (Real.log X) ^ D ≤ X := by
      calc Real.sqrt X * (Real.log X) ^ D ≤ Real.sqrt X * Real.sqrt X :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg X)
        _ = X := h2
    have h4 : Real.sqrt X ≤ X / (Real.log X) ^ D := (le_div_iff₀ (pow_pos hlog_pos D)).mpr h3
    linarith
  have hdiff_card : (S_all.card : ℝ) - (S_deg1.card : ℝ) ≤ 12 * (X / (Real.log X) ^ D) := by
    have hle_nat : S_deg1.card ≤ S_all.card := Finset.card_le_card hsub1
    have h1 : ((S_all.card - S_deg1.card : ℕ) : ℝ) = (S_all.card : ℝ) - (S_deg1.card : ℝ) :=
      Nat.cast_sub hle_nat
    have h2 : (S_all.card - S_deg1.card : ℕ) ≤
        ((primeFundDomainIoc X Δ).filter (fun π => ¬ Nat.Prime π.norm.natAbs)).card := by
      rw [← Finset.card_sdiff_of_subset hsub1]; exact Finset.card_le_card hdiff_sub
    have h3 : (S_all.card : ℝ) - (S_deg1.card : ℝ) ≤ 12 * Real.sqrt X :=
      le_trans (by rw [← h1]; exact_mod_cast h2) (card_nonDeg1_primes_le (by linarith) hΔ0 hΔX)
    linarith
  have hle_R : (S_deg1.card : ℝ) ≤ (S_all.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub1
  have hho_bd := abs_sub_le_iff.mp hho_all
  have hE_nn : 0 ≤ Δ ^ 2 / (X * (Real.log X) ^ 2) := by positivity
  exact abs_sub_le_iff.mpr ⟨by dsimp only [E] at hho_bd; linarith, by dsimp only [E] at hho_bd; linarith⟩

set_option maxHeartbeats 600000 in
/-- Half-open cell version of `sector_zstar_rough_asymptotic`. -/
theorem sector_halfOpenCell_zstar_rough_asymptotic (A D : ℕ) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ {r : CubicInt}, r ∈ cubicUnitResidues M →
        ∀ {X Δ a b c d : ℝ},
          X₀ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A →
          0 ≤ Δ → Δ ≤ X →
          0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
          0 ≤ c → c ≤ d → d ≤ 1 → d - c ≤ 1 / 2 →
          |((((halfOpenCell X Δ a b c d).filter (fun z =>
              cubicCongr M z r ∧ zStarRoughPred X z)).card : ℝ) -
            (gamma0 * (b - a) * (d - c) * Δ / ((cubicUnitResidues M).card : ℝ)) *
              idealSurvivalProd (zStar X))| ≤
            C * (X / (Real.log X) ^ D) := by
  obtain ⟨C1, X1, hC1_pos, hX1_16, hsec⟩ := sector_zstar_rough_asymptotic A D
  refine ⟨3 * C1, X1, by positivity, hX1_16, ?_⟩
  intro M hM r hr X Δ a b c d hX hM_le hΔ0 hΔX ha0 hab hb1 hba hc0 hcd hd1 hdc
  have hfeq_z : ∀ a' b' c' d' : ℝ,
      (sectorFundDomainIoc X Δ a' b' c' d').filter (fun z => cubicCongr M z r ∧ zStarRoughPred X z) =
      (sectorFundDomainIoc X Δ a' b' c' d').filter (fun z =>
        cubicCongr M z r ∧ ∀ p : ℕ, p.Prime → p < zStar X → ¬ p ∣ z.norm.natAbs) := by
    intro a' b' c' d'; ext z; rw [Finset.mem_filter, Finset.mem_filter]; rfl
  have hcl : |((((sectorFundDomainIoc X Δ a b c d).filter (fun z =>
      cubicCongr M z r ∧ zStarRoughPred X z)).card : ℝ) -
      (gamma0 * (b - a) * (d - c) * Δ / ((cubicUnitResidues M).card : ℝ)) * idealSurvivalProd (zStar X))| ≤
      C1 * (X / (Real.log X) ^ D) := by
    rw [hfeq_z]; exact hsec hM hr hX hM_le hΔ0 hΔX ha0 hab hb1 hba hcd hdc
  have hbu : (((sectorFundDomainIoc X Δ b b c d).filter (fun z =>
      cubicCongr M z r ∧ zStarRoughPred X z)).card : ℝ) ≤ C1 * (X / (Real.log X) ^ D) := by
    rw [hfeq_z]
    have h := hsec hM hr hX hM_le hΔ0 hΔX (a := b) (b := b) (by linarith) le_rfl hb1 (by linarith) hcd hdc
    simp only [sub_self, mul_zero, zero_mul, zero_div, sub_zero] at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hbv : (((sectorFundDomainIoc X Δ a b d d).filter (fun z =>
      cubicCongr M z r ∧ zStarRoughPred X z)).card : ℝ) ≤ C1 * (X / (Real.log X) ^ D) := by
    rw [hfeq_z]
    have h := hsec hM hr hX hM_le hΔ0 hΔX ha0 hab hb1 hba (c := d) (d := d) le_rfl (by linarith)
    simp only [sub_self, mul_zero, zero_mul, zero_div, sub_zero] at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _)] at h
  have hres := abs_halfOpenCell_card_sub_le ha0 hab hb1 hc0 hcd hd1
    (fun z => cubicCongr M z r ∧ zStarRoughPred X z) hcl hbu hbv
  linarith

/-! ## Section 2: Harmonic Sum Bound on `fundDomainFinset` & Single-`α₀` Shift Decomposition -/

/-- Harmonic bound: there exists `C_h > 0` such that for all `X >= 2`,
    `∑ z ∈ fundDomainFinset X, 1 / z.norm.natAbs <= C_h * Real.log X`. -/
lemma sum_inv_norm_fundDomainFinset_le :
    ∃ C_h > 0, ∀ {X : ℝ}, 2 ≤ X →
      ∑ z ∈ fundDomainFinset X, (1 : ℝ) / (z.norm.natAbs : ℝ) ≤ C_h * Real.log X := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := typeI_ideal_count_B_all
  have hcard_le : ∀ Y : ℝ, 1 ≤ Y → ((fundDomainFinset Y).card : ℝ) ≤ (gamma0 + C_I) * Y := by
    intro Y hY
    have h1 := hCI 1 one_ne_zero Y (by linarith)
    have hfilt : (fundDomainFinset Y).filter (fun z => (1 : CubicInt) ∣ z) = fundDomainFinset Y := by
      ext z; simp
    have hnorm1 : ((1 : CubicInt).norm.natAbs : ℝ) = 1 := by simp [CubicInt.norm_one]
    rw [hfilt, hnorm1, div_one, div_one] at h1
    have hle := (abs_sub_le_iff.mp h1).1
    have hY23 : Y ^ ((2 : ℝ) / 3) ≤ Y := by
      calc Y ^ ((2 : ℝ) / 3) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
        _ = Y := Real.rpow_one Y
    have h2 : C_I * Y ^ ((2 : ℝ) / 3) ≤ C_I * Y := mul_le_mul_of_nonneg_left hY23 hCI_pos.le
    linarith
  set C_fd : ℝ := gamma0 + C_I
  have hCfd_pos : 0 < C_fd := by have := gamma0_pos; positivity
  refine ⟨8 * C_fd, by positivity, fun {X} hX => ?_⟩
  set K : ℕ := Nat.log 2 ⌊X⌋₊
  have hK_lt : ⌊X⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hK_le : 2 ^ K ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by
    have : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega)
  have hcov : fundDomainFinset X ⊆ (Finset.range (K + 1)).biUnion (fun k =>
      (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs)) := by
    intro z hz
    have ⟨hdom, hnorm_le⟩ := mem_fundDomainFinset.mp hz
    have hpos : 0 < z.norm := norm_pos_of_inFundDomain hdom
    have hna_pos : 1 ≤ z.norm.natAbs := Int.natAbs_pos.mpr hpos.ne'
    have hna_eq := norm_natAbs_cast_eq hdom
    have hna_le_fl : z.norm.natAbs ≤ ⌊X⌋₊ :=
      Nat.le_floor (by linarith)
    set k := Nat.log 2 z.norm.natAbs
    have hk_le_K : k ≤ K := Nat.log_mono_right hna_le_fl
    have hk_lo : 2 ^ k ≤ z.norm.natAbs := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : z.norm.natAbs < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_K),
      Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hdom, ?_⟩, hk_lo⟩⟩
    have hR : (z.norm.natAbs : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hk_hi.le
    linarith
  have hsum_shell : ∀ k : ℕ,
      ∑ z ∈ (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs),
        (1 : ℝ) / (z.norm.natAbs : ℝ) ≤ 2 * C_fd := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpt : ∀ z ∈ (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs),
        (1 : ℝ) / (z.norm.natAbs : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
      intro z hz
      have hge : (2 : ℝ) ^ k ≤ (z.norm.natAbs : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hz).2
      exact one_div_le_one_div_of_le h2k_pos hge
    have hcard : (((fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs)).card : ℝ) ≤
        C_fd * (2 : ℝ) ^ (k + 1) := by
      have hsub : ((fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs)).card ≤
          (fundDomainFinset ((2 : ℝ) ^ (k + 1))).card := Finset.card_filter_le _ _
      exact le_trans (by exact_mod_cast hsub) (hcard_le _ (one_le_pow₀ (by norm_num)))
    calc _ ≤ ∑ _z ∈ (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs),
            (1 : ℝ) / (2 : ℝ) ^ k := Finset.sum_le_sum hpt
      _ = (((fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs)).card : ℝ) /
            (2 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (C_fd * (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ k := div_le_div_of_nonneg_right hcard h2k_pos.le
      _ = 2 * C_fd := by rw [pow_succ]; field_simp [h2k_pos.ne']
  have hsum_biUnion : ∀ (s : Finset ℕ) (F : ℕ → Finset CubicInt),
      ∑ z ∈ s.biUnion F, (1 : ℝ) / (z.norm.natAbs : ℝ) ≤
        ∑ k ∈ s, ∑ z ∈ F k, (1 : ℝ) / (z.norm.natAbs : ℝ) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hat]
      have hun := Finset.sum_union_inter (s₁ := F a) (s₂ := t.biUnion F)
        (f := fun z : CubicInt => (1 : ℝ) / (z.norm.natAbs : ℝ))
      have hint_nn : 0 ≤ ∑ z ∈ F a ∩ t.biUnion F, (1 : ℝ) / (z.norm.natAbs : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
  have hsum_le : ∑ z ∈ fundDomainFinset X, (1 : ℝ) / (z.norm.natAbs : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 * C_fd) := by
    calc ∑ z ∈ fundDomainFinset X, (1 : ℝ) / (z.norm.natAbs : ℝ)
        ≤ ∑ z ∈ (Finset.range (K + 1)).biUnion (fun k =>
            (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs)),
            (1 : ℝ) / (z.norm.natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            ∑ z ∈ (fundDomainFinset ((2 : ℝ) ^ (k + 1))).filter (fun z => 2 ^ k ≤ z.norm.natAbs),
              (1 : ℝ) / (z.norm.natAbs : ℝ) := hsum_biUnion _ _
      _ ≤ ∑ _k ∈ Finset.range (K + 1), (2 * C_fd) := Finset.sum_le_sum fun k _ => hsum_shell k
      _ = ((K + 1 : ℕ) : ℝ) * (2 * C_fd) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 4 * Real.log X := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have h2K_le : (2 : ℝ) ^ K ≤ X :=
      le_trans (by exact_mod_cast hK_le) (Nat.floor_le (by linarith))
    have hKlog : (K : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2K_le
      rwa [Real.log_pow] at this
    have hK2 : (K : ℝ) * (1 / 2) ≤ Real.log X :=
      le_trans (mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg K)) hKlog
    have hlogX_ge : (1 / 2 : ℝ) ≤ Real.log X :=
      le_trans hlog2_ge (Real.log_le_log (by norm_num) hX)
    push_cast; linarith
  calc ∑ z ∈ fundDomainFinset X, (1 : ℝ) / (z.norm.natAbs : ℝ)
      ≤ ((K + 1 : ℕ) : ℝ) * (2 * C_fd) := hsum_le
    _ ≤ (4 * Real.log X) * (2 * C_fd) := mul_le_mul_of_nonneg_right hK1_le (by positivity)
    _ = 8 * C_fd * Real.log X := by ring

/-- Exact 4-cell decomposition of `{π₁ : isDeg1CanonPrime π₁ ∧ canonRep (α₀ * π₁) ∈ cell ∧ ≡ r (mod M)}`
    for a single canonical `α₀` coprime to `M`. -/
private lemma single_alpha_halfOpenCell_asymp
    {M : ℕ} (hM : 1 ≤ M) {r α₀ : CubicInt} (hr : r ∈ cubicUnitResidues M)
    (hα : inFundDomain α₀) (hα_cop : Nat.Coprime α₀.norm.natAbs M)
    {D' δ_D a b c d C_sw : ℝ}
    (hD'pos : 0 < D') (hδ0 : 0 ≤ δ_D) (hδle : δ_D ≤ D')
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hba : b - a ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1) (hdc : d - c ≤ 1 / 2)
    (hC_sw : 0 < C_sw)
    (hsw_at : ∀ r' ∈ cubicUnitResidues M, ∀ a' b' c' d' : ℝ,
      0 ≤ a' → a' ≤ b' → b' ≤ 1 → b' - a' ≤ 1 / 2 →
      0 ≤ c' → c' ≤ d' → d' ≤ 1 → d' - c' ≤ 1 / 2 →
      |((((halfOpenCell (D' / (α₀.norm.natAbs : ℝ)) (δ_D / (α₀.norm.natAbs : ℝ)) a' b' c' d').filter
          (fun π => cubicCongr M π r' ∧ isDeg1CanonPrime π)).card : ℝ) -
        ((b' - a') * (d' - c') / ((cubicUnitResidues M).card : ℝ)) *
          ((δ_D / (α₀.norm.natAbs : ℝ)) / Real.log (D' / (α₀.norm.natAbs : ℝ))))| ≤
        C_sw) :
    |((((halfOpenCell D' δ_D a b c d).filter (fun γ =>
        cubicCongr M γ r ∧ ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ) -
      ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) *
        (δ_D / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)))))| ≤
      4 * C_sw := by
  have hα_ne : α₀ ≠ 0 := ne_zero_of_inFundDomain hα
  have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hα).ne'
  have hd0_eq : (α₀.norm : ℝ) = (α₀.norm.natAbs : ℝ) := (norm_natAbs_cast_eq hα).symm
  -- Two shifted residues `r0` (branch 0: `α₀ * π₁`) and `r1` (branch 1: `α₀ * fundUnitZPow (-1) * π₁`).
  obtain ⟨r0, hr0_mem, hr0_iff⟩ := cubicCongr_mul_unit_exists hM hα_cop hr
  have hαfu_cop : Nat.Coprime (α₀ * fundUnitZPow (-1)).norm.natAbs M := by
    rw [CubicInt.norm_mul, norm_fundUnitZPow, mul_one]; exact hα_cop
  obtain ⟨r1, hr1_mem, hr1_iff⟩ := cubicCongr_mul_unit_exists hM hαfu_cop hr
  set u0 : ℝ := torusU α₀
  set v0 : ℝ := torusVFrac α₀
  have hu0 := torusU_mem_Ico_of_inFundDomain hα
  have hv0 := torusVFrac_mem_Ico α₀
  set a0 := max a u0 - u0; set b0 := max b u0 - u0
  set a1 := 1 - u0 + min a u0; set b1 := 1 - u0 + min b u0
  set c0 := max c v0 - v0; set d0 := max d v0 - v0
  set c1 := 1 - v0 + min c v0; set d1 := 1 - v0 + min d v0
  have ha0_0 : 0 ≤ a0 := sub_nonneg.mpr (le_max_right _ _)
  have hab0 : a0 ≤ b0 := sub_le_sub_right (max_le_max_right u0 hab) u0
  have hb0_le : b0 ≤ 1 - u0 := by dsimp [b0]; linarith [max_le hb1 hu0.2.le]
  have hb0_1 : b0 ≤ 1 := by linarith [hu0.1]
  have hba0 : b0 - a0 ≤ 1 / 2 := by
    dsimp [a0, b0]
    rcases le_total a u0 with h1 | h1 <;> rcases le_total b u0 with h2 | h2 <;> simp [max_eq_left, max_eq_right, h1, h2] <;> linarith
  have ha1_ge : 1 - u0 ≤ a1 := by dsimp [a1]; linarith [le_min ha0 hu0.1]
  have ha1_0 : 0 ≤ a1 := by linarith [hu0.2]
  have hab1 : a1 ≤ b1 := by dsimp [a1, b1]; linarith [min_le_min_right u0 hab]
  have hb1_1 : b1 ≤ 1 := by dsimp [b1]; linarith [min_le_right b u0]
  have hba1 : b1 - a1 ≤ 1 / 2 := by
    dsimp [a1, b1]
    rcases le_total a u0 with h1 | h1 <;> rcases le_total b u0 with h2 | h2 <;> simp [min_eq_left, min_eq_right, h1, h2] <;> linarith
  have hc0_0 : 0 ≤ c0 := sub_nonneg.mpr (le_max_right _ _)
  have hcd0 : c0 ≤ d0 := sub_le_sub_right (max_le_max_right v0 hcd) v0
  have hd0_le : d0 ≤ 1 - v0 := by dsimp [d0]; linarith [max_le hd1 hv0.2.le]
  have hd0_1 : d0 ≤ 1 := by linarith [hv0.1]
  have hdc0 : d0 - c0 ≤ 1 / 2 := by
    dsimp [c0, d0]
    rcases le_total c v0 with h1 | h1 <;> rcases le_total d v0 with h2 | h2 <;> simp [max_eq_left, max_eq_right, h1, h2] <;> linarith
  have hc1_ge : 1 - v0 ≤ c1 := by dsimp [c1]; linarith [le_min hc0 hv0.1]
  have hc1_0 : 0 ≤ c1 := by linarith [hv0.2]
  have hcd1 : c1 ≤ d1 := by dsimp [c1, d1]; linarith [min_le_min_right v0 hcd]
  have hd1_1 : d1 ≤ 1 := by dsimp [d1]; linarith [min_le_right d v0]
  have hdc1 : d1 - c1 ≤ 1 / 2 := by
    dsimp [c1, d1]
    rcases le_total c v0 with h1 | h1 <;> rcases le_total d v0 with h2 | h2 <;> simp [min_eq_left, min_eq_right, h1, h2] <;> linarith
  -- Define the 4 disjoint prime cells.
  set X' := D' / (α₀.norm.natAbs : ℝ)
  set Δ' := δ_D / (α₀.norm.natAbs : ℝ)
  set P00 := (halfOpenCell X' Δ' a0 b0 c0 d0).filter (fun π => cubicCongr M π r0 ∧ isDeg1CanonPrime π)
  set P01 := (halfOpenCell X' Δ' a0 b0 c1 d1).filter (fun π => cubicCongr M π r0 ∧ isDeg1CanonPrime π)
  set P10 := (halfOpenCell X' Δ' a1 b1 c0 d0).filter (fun π => cubicCongr M π r1 ∧ isDeg1CanonPrime π)
  set P11 := (halfOpenCell X' Δ' a1 b1 c1 d1).filter (fun π => cubicCongr M π r1 ∧ isDeg1CanonPrime π)
  set Tgt := (halfOpenCell D' δ_D a b c d).filter (fun γ =>
    cubicCongr M γ r ∧ ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))
  -- Exact bijection between `P00 ∪ P01 ∪ P10 ∪ P11` and `Tgt` via `π₁ ↦ canonRep (α₀ * π₁)`.
  have hdisj_u : ∀ π, (a0 ≤ torusU π ∧ torusU π < b0) → ¬ (a1 ≤ torusU π ∧ torusU π < b1) := by
    intro π h0 h1; linarith
  have hdisj_v : ∀ π, (c0 ≤ torusVFrac π ∧ torusVFrac π < d0) → ¬ (c1 ≤ torusVFrac π ∧ torusVFrac π < d1) := by
    intro π h0 h1; linarith
  have hcard_eq : Tgt.card = P00.card + P01.card + P10.card + P11.card := by
    have hd1 : Disjoint P00 P01 := Finset.disjoint_left.mpr fun π h1 h2 =>
      hdisj_v π ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.1,
                 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.2⟩
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2.1,
                 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2.2⟩
    have hd2 : Disjoint P10 P11 := Finset.disjoint_left.mpr fun π h1 h2 =>
      hdisj_v π ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.1,
                 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.2.2⟩
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2.1,
                 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.2.2⟩
    have hd3 : Disjoint (P00 ∪ P01) (P10 ∪ P11) := Finset.disjoint_left.mpr fun π h1 h2 => by
      have hu1 : a0 ≤ torusU π ∧ torusU π < b0 := by
        rcases Finset.mem_union.mp h1 with h | h <;>
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1,
               (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1⟩
      have hu2 : a1 ≤ torusU π ∧ torusU π < b1 := by
        rcases Finset.mem_union.mp h2 with h | h <;>
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1,
               (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1⟩
      exact hdisj_u π hu1 hu2
    have hunion_card : ((P00 ∪ P01) ∪ (P10 ∪ P11)).card = P00.card + P01.card + P10.card + P11.card := by
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2]; ring
    rw [← hunion_card]
    refine (Finset.card_bij (fun π _ => canonRep (α₀ * π)) ?_ ?_ ?_).symm
    · -- Maps into `Tgt`.
      intro π hπ
      have hπ_props : (inFundDomain π ∧ X' < (π.norm : ℝ) ∧ (π.norm : ℝ) ≤ X' + Δ') ∧
          isDeg1CanonPrime π ∧
          ((a0 ≤ torusU π ∧ torusU π < b0 ∧ cubicCongr M π r0) ∨
           (a1 ≤ torusU π ∧ torusU π < b1 ∧ cubicCongr M π r1)) ∧
          ((c0 ≤ torusVFrac π ∧ torusVFrac π < d0) ∨
           (c1 ≤ torusVFrac π ∧ torusVFrac π < d1)) := by
        rcases Finset.mem_union.mp hπ with h | h <;> rcases Finset.mem_union.mp h with h | h
        · have ⟨hcell, hcr, hdp⟩ := Finset.mem_filter.mp h
          have ⟨hioc, hu1, hu2, hv1, hv2⟩ := Finset.mem_filter.mp hcell
          exact ⟨mem_fundDomainIoc_iff.mp hioc, hdp, Or.inl ⟨hu1, hu2, hcr⟩, Or.inl ⟨hv1, hv2⟩⟩
        · have ⟨hcell, hcr, hdp⟩ := Finset.mem_filter.mp h
          have ⟨hioc, hu1, hu2, hv1, hv2⟩ := Finset.mem_filter.mp hcell
          exact ⟨mem_fundDomainIoc_iff.mp hioc, hdp, Or.inl ⟨hu1, hu2, hcr⟩, Or.inr ⟨hv1, hv2⟩⟩
        · have ⟨hcell, hcr, hdp⟩ := Finset.mem_filter.mp h
          have ⟨hioc, hu1, hu2, hv1, hv2⟩ := Finset.mem_filter.mp hcell
          exact ⟨mem_fundDomainIoc_iff.mp hioc, hdp, Or.inr ⟨hu1, hu2, hcr⟩, Or.inl ⟨hv1, hv2⟩⟩
        · have ⟨hcell, hcr, hdp⟩ := Finset.mem_filter.mp h
          have ⟨hioc, hu1, hu2, hv1, hv2⟩ := Finset.mem_filter.mp hcell
          exact ⟨mem_fundDomainIoc_iff.mp hioc, hdp, Or.inr ⟨hu1, hu2, hcr⟩, Or.inr ⟨hv1, hv2⟩⟩
      rcases hπ_props with ⟨⟨hπdom, hlo, hhi⟩, hdp, hu_br, hv_br⟩
      have hshift := torus_shift_canonRep_mul hα hπdom
      have hcr_dom : inFundDomain (canonRep (α₀ * π)) :=
        canonRep_inFundDomain (mul_ne_zero hα_ne (ne_zero_of_inFundDomain hπdom))
      have hnorm_cr : ((canonRep (α₀ * π)).norm : ℝ) = (α₀.norm.natAbs : ℝ) * (π.norm : ℝ) := by
        have hna := canonRep_norm_natAbs (α₀ * π)
        rw [CubicInt.norm_mul, Int.natAbs_mul] at hna
        rw [← norm_natAbs_cast_eq hcr_dom, hna, Nat.cast_mul, norm_natAbs_cast_eq hπdom]
      have hnorm_lo : D' < ((canonRep (α₀ * π)).norm : ℝ) := by
        rw [hnorm_cr]; have := (div_lt_iff₀ hd0_pos).mp hlo; linarith
      have hnorm_hi : ((canonRep (α₀ * π)).norm : ℝ) ≤ D' + δ_D := by
        rw [hnorm_cr]
        have h1 : (π.norm : ℝ) ≤ (D' + δ_D) / (α₀.norm.natAbs : ℝ) := by
          dsimp [X', Δ'] at hhi; linarith [show D' / (α₀.norm.natAbs : ℝ) + δ_D / (α₀.norm.natAbs : ℝ) = (D' + δ_D) / (α₀.norm.natAbs : ℝ) by ring]
        have h2 := (le_div_iff₀ hd0_pos).mp h1
        linarith
      have hv_ok : ∀ m : ℤ, torusV (canonRep (α₀ * π)) = torusV α₀ + torusV π + (m : ℝ) →
          c ≤ torusVFrac (canonRep (α₀ * π)) ∧ torusVFrac (canonRep (α₀ * π)) < d := by
        intro m hm
        have hv_eq : ∃ k : ℤ, torusVFrac (canonRep (α₀ * π)) = v0 + torusVFrac π + (k : ℝ) := by
          refine ⟨m + ⌊torusV α₀⌋ + ⌊torusV π⌋ - ⌊torusV (canonRep (α₀ * π))⌋, ?_⟩
          dsimp only [v0]; unfold torusVFrac; push_cast; linarith
        rcases hv_eq with ⟨k, hk⟩
        have hvf := torusVFrac_mem_Ico (canonRep (α₀ * π))
        rcases hv_br with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
        · have hv_lt1 : v0 + torusVFrac π < 1 := by dsimp [d0] at hv2; linarith
          have hv_ge0 : 0 ≤ v0 + torusVFrac π := by linarith [hv0.1, hc0_0]
          have hk0 : k = 0 := by
            have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
            have h2 : (-1 : ℝ) < ((k : ℤ) : ℝ) := by linarith
            have h1' : k < 1 := by exact_mod_cast h1
            have h2' : -1 < k := by exact_mod_cast h2
            omega
          subst hk0; simp only [Int.cast_zero, add_zero] at hk
          have : c ≤ v0 + torusVFrac π := by dsimp [c0] at hv1; linarith [le_max_left c v0]
          have hd_max : max d v0 = d := by
            by_contra hne
            have hd_lt : d < v0 := lt_of_not_ge fun h => hne (max_eq_left h)
            have hc0_eq : c0 = 0 := by dsimp [c0]; rw [max_eq_right (by linarith)]; ring
            have hd0_eq : d0 = 0 := by dsimp [d0]; rw [max_eq_right hd_lt.le]; ring
            linarith
          dsimp [d0] at hv2; rw [hd_max] at hv2
          exact ⟨by linarith, by linarith⟩
        · have hv_ge1 : 1 ≤ v0 + torusVFrac π := by linarith
          have hv_lt2 : v0 + torusVFrac π < 2 := by linarith [hv0.2, hd1_1]
          have hk1 : k = -1 := by
            have h1 : ((k : ℤ) : ℝ) < 0 := by linarith
            have h2 : (-2 : ℝ) < ((k : ℤ) : ℝ) := by linarith
            have h1' : k < 0 := by exact_mod_cast h1
            have h2' : -2 < k := by exact_mod_cast h2
            omega
          subst hk1; simp only [Int.cast_neg, Int.cast_one] at hk
          have hc_min : min c v0 = c := by
            by_contra hne
            have hv0_lt : v0 < c := lt_of_not_ge fun h => hne (min_eq_left h)
            have hc1_eq : c1 = 1 := by dsimp [c1]; rw [min_eq_right hv0_lt.le]; ring
            have hd1_eq : d1 = 1 := by dsimp [d1]; rw [min_eq_right (by linarith)]; ring
            linarith
          dsimp [c1, d1] at hv1 hv2; rw [hc_min] at hv1
          have hmin_le : min d v0 ≤ d := min_le_left _ _
          exact ⟨by linarith, by linarith⟩
      rcases hu_br with ⟨hu1, hu2, hcr0⟩ | ⟨hu1, hu2, hcr1⟩
      · have hsum_lt1 : torusU α₀ + torusU π < 1 := by dsimp [u0, b0] at hu2 ⊢; linarith
        have ⟨hcr_eq, hu_eq, ⟨m, hm⟩⟩ := hshift.1 hsum_lt1
        have hb_max : max b u0 = b := by
          by_contra hne
          have hb_lt : b < u0 := lt_of_not_ge fun h => hne (max_eq_left h)
          have ha0_eq : a0 = 0 := by dsimp [a0]; rw [max_eq_right (by linarith)]; ring
          have hb0_eq : b0 = 0 := by dsimp [b0]; rw [max_eq_right hb_lt.le]; ring
          linarith
        dsimp [a0, b0, u0] at hu1 hu2; rw [hb_max] at hu2
        have ha_le : a ≤ max a (torusU α₀) := le_max_left _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_fundDomainIoc_iff.mpr ⟨hcr_dom, hnorm_lo, hnorm_hi⟩,
          by linarith, by linarith, hv_ok m hm⟩, ?_, π, hdp, rfl⟩
        rw [hcr_eq]; exact (hr0_iff π).mpr hcr0
      · have hsum_ge1 : 1 ≤ torusU α₀ + torusU π := by dsimp [u0] at ha1_ge; linarith
        have ⟨hcr_eq, hu_eq, ⟨m, hm⟩⟩ := hshift.2 hsum_ge1
        have ha_min : min a u0 = a := by
          by_contra hne
          have hu0_lt : u0 < a := lt_of_not_ge fun h => hne (min_eq_left h)
          have ha1_eq : a1 = 1 := by dsimp [a1]; rw [min_eq_right hu0_lt.le]; ring
          have hb1_eq : b1 = 1 := by dsimp [b1]; rw [min_eq_right (by linarith)]; ring
          linarith
        dsimp [a1, b1, u0] at hu1 hu2; rw [ha_min] at hu1
        have hmin_le : min b (torusU α₀) ≤ b := min_le_left _ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_fundDomainIoc_iff.mpr ⟨hcr_dom, hnorm_lo, hnorm_hi⟩,
          by linarith, by linarith, hv_ok m hm⟩, ?_, π, hdp, rfl⟩
        rw [hcr_eq, show α₀ * π * fundUnitZPow (-1) = (α₀ * fundUnitZPow (-1)) * π by ring]
        exact (hr1_iff π).mpr hcr1
    · -- Injectivity of `π ↦ canonRep (α₀ * π)` on `inFundDomain`.
      intro π₁ h1 π₂ h2 heq
      have hdom1 : inFundDomain π₁ := by
        rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_union.mp h with h | h <;>
        exact (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
      have hdom2 : inFundDomain π₂ := by
        rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_union.mp h with h | h <;>
        exact (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
      have hass : Associated (α₀ * π₁) (α₀ * π₂) :=
        (canonRep_associated (mul_ne_zero hα_ne (ne_zero_of_inFundDomain hdom1))).symm.trans
          (heq ▸ canonRep_associated (mul_ne_zero hα_ne (ne_zero_of_inFundDomain hdom2)))
      obtain ⟨u, hu⟩ := hass
      have hu' : π₁ * (u : CubicInt) = π₂ := mul_left_cancel₀ hα_ne (by linear_combination hu)
      have hass_π : Associated π₁ π₂ := ⟨u, hu'⟩
      have hcr_eq := canonRep_eq_of_associated hass_π
      rwa [canonRep_eq_self_of_inFundDomain hdom1, canonRep_eq_self_of_inFundDomain hdom2] at hcr_eq
    · -- Surjectivity onto `Tgt`.
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hcell, hcM, π, hdp, rfl⟩
      have ⟨hioc, hua, hub, hvc, hvd⟩ := Finset.mem_filter.mp hcell
      have ⟨hcr_dom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hioc
      have hπdom : inFundDomain π := hdp.1.1
      have hshift := torus_shift_canonRep_mul hα hπdom
      have hnorm_cr : ((canonRep (α₀ * π)).norm : ℝ) = (α₀.norm.natAbs : ℝ) * (π.norm : ℝ) := by
        have hna := canonRep_norm_natAbs (α₀ * π)
        rw [CubicInt.norm_mul, Int.natAbs_mul] at hna
        rw [← norm_natAbs_cast_eq hcr_dom, hna, Nat.cast_mul, norm_natAbs_cast_eq hπdom]
      have hπ_ioc : π ∈ fundDomainIoc X' Δ' := by
        refine mem_fundDomainIoc_iff.mpr ⟨hπdom, ?_, ?_⟩
        · dsimp [X']; rw [div_lt_iff₀ hd0_pos]; linarith
        · dsimp [X', Δ']
          rw [show D' / (α₀.norm.natAbs : ℝ) + δ_D / (α₀.norm.natAbs : ℝ) = (D' + δ_D) / (α₀.norm.natAbs : ℝ) by ring,
            le_div_iff₀ hd0_pos]; linarith
      have hv_split : ∀ m : ℤ, torusV (canonRep (α₀ * π)) = torusV α₀ + torusV π + (m : ℝ) →
          (c0 ≤ torusVFrac π ∧ torusVFrac π < d0) ∨ (c1 ≤ torusVFrac π ∧ torusVFrac π < d1) := by
        intro m hm
        have hvf_π := torusVFrac_mem_Ico π
        have hvf_cr := torusVFrac_mem_Ico (canonRep (α₀ * π))
        have hv_eq : ∃ k : ℤ, torusVFrac (canonRep (α₀ * π)) = v0 + torusVFrac π + (k : ℝ) :=
          ⟨m + ⌊torusV α₀⌋ + ⌊torusV π⌋ - ⌊torusV (canonRep (α₀ * π))⌋,
            by dsimp only [v0]; unfold torusVFrac; push_cast; linarith⟩
        rcases hv_eq with ⟨k, hk⟩
        by_cases hsum : v0 + torusVFrac π < 1
        · have hk0 : k = 0 := by
            have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
            have h2 : (-1 : ℝ) < ((k : ℤ) : ℝ) := by linarith
            have h1' : k < 1 := by exact_mod_cast h1
            have h2' : -1 < k := by exact_mod_cast h2
            omega
          subst hk0; simp only [Int.cast_zero, add_zero] at hk
          left
          have h1 : max c v0 ≤ v0 + torusVFrac π := max_le (by linarith) (by linarith [hvf_π.1])
          have h2 : v0 + torusVFrac π < max d v0 := lt_of_lt_of_le (by linarith) (le_max_left d v0)
          dsimp [c0, d0]; exact ⟨by linarith, by linarith⟩
        · push Not at hsum
          have hk1 : k = -1 := by
            have h1 : ((k : ℤ) : ℝ) < 0 := by linarith
            have h2 : (-2 : ℝ) < ((k : ℤ) : ℝ) := by linarith
            have h1' : k < 0 := by exact_mod_cast h1
            have h2' : -2 < k := by exact_mod_cast h2
            omega
          subst hk1; simp only [Int.cast_neg, Int.cast_one] at hk
          right
          have h1 : min c v0 ≤ v0 + torusVFrac π - 1 := le_trans (min_le_left c v0) (by linarith)
          have h2 : v0 + torusVFrac π - 1 < min d v0 := lt_min (by linarith) (by linarith [hvf_π.2])
          dsimp [c1, d1]; exact ⟨by linarith, by linarith⟩
      refine ⟨π, ?_, rfl⟩
      by_cases hu_sum : torusU α₀ + torusU π < 1
      · have ⟨hcr_eq, hu_eq, ⟨m, hm⟩⟩ := hshift.1 hu_sum
        have hcr0 : cubicCongr M π r0 := (hr0_iff π).mp (hcr_eq ▸ hcM)
        have hπu := torusU_mem_Ico_of_inFundDomain hπdom
        have hu0_in : a0 ≤ torusU π ∧ torusU π < b0 := by
          have h1 : max a u0 ≤ u0 + torusU π := max_le (by dsimp [u0]; linarith) (by linarith [hπu.1])
          have h2 : u0 + torusU π < max b u0 := lt_of_lt_of_le (by dsimp [u0]; linarith) (le_max_left b u0)
          dsimp [a0, b0]; exact ⟨by linarith, by linarith⟩
        rcases hv_split m hm with hv0_in | hv1_in
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hπ_ioc, hu0_in.1, hu0_in.2, hv0_in.1, hv0_in.2⟩, hcr0, hdp⟩))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hπ_ioc, hu0_in.1, hu0_in.2, hv1_in.1, hv1_in.2⟩, hcr0, hdp⟩))))
      · push Not at hu_sum
        have ⟨hcr_eq, hu_eq, ⟨m, hm⟩⟩ := hshift.2 hu_sum
        have hcr1 : cubicCongr M π r1 := by
          apply (hr1_iff π).mp
          rw [show (α₀ * fundUnitZPow (-1)) * π = α₀ * π * fundUnitZPow (-1) by ring]
          exact hcr_eq ▸ hcM
        have hπu := torusU_mem_Ico_of_inFundDomain hπdom
        have hu1_in : a1 ≤ torusU π ∧ torusU π < b1 := by
          have h1 : min a u0 ≤ u0 + torusU π - 1 := le_trans (min_le_left a u0) (by dsimp [u0]; linarith)
          have h2 : u0 + torusU π - 1 < min b u0 := lt_min (by dsimp [u0]; linarith) (by linarith [hπu.2])
          dsimp [a1, b1]; exact ⟨by linarith, by linarith⟩
        rcases hv_split m hm with hv0_in | hv1_in
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hπ_ioc, hu1_in.1, hu1_in.2, hv0_in.1, hv0_in.2⟩, hcr1, hdp⟩))))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hπ_ioc, hu1_in.1, hu1_in.2, hv1_in.1, hv1_in.2⟩, hcr1, hdp⟩))))
  -- Combine the 4 SW bounds using `(b0 - a0) + (b1 - a1) = b - a` and `(d0 - c0) + (d1 - c1) = d - c`.
  have hba_sum : (b0 - a0) + (b1 - a1) = b - a := by
    dsimp [a0, b0, a1, b1]
    have h1 := max_add_min a u0; have h2 := max_add_min b u0; linarith
  have hdc_sum : (d0 - c0) + (d1 - c1) = d - c := by
    dsimp [c0, d0, c1, d1]
    have h1 := max_add_min c v0; have h2 := max_add_min d v0; linarith
  have b00 := hsw_at r0 hr0_mem a0 b0 c0 d0 ha0_0 hab0 hb0_1 hba0 hc0_0 hcd0 hd0_1 hdc0
  have b01 := hsw_at r0 hr0_mem a0 b0 c1 d1 ha0_0 hab0 hb0_1 hba0 hc1_0 hcd1 hd1_1 hdc1
  have b10 := hsw_at r1 hr1_mem a1 b1 c0 d0 ha1_0 hab1 hb1_1 hba1 hc0_0 hcd0 hd0_1 hdc0
  have b11 := hsw_at r1 hr1_mem a1 b1 c1 d1 ha1_0 hab1 hb1_1 hba1 hc1_0 hcd1 hd1_1 hdc1
  have hTgt_R : (Tgt.card : ℝ) = (P00.card : ℝ) + (P01.card : ℝ) + (P10.card : ℝ) + (P11.card : ℝ) := by
    exact_mod_cast hcard_eq
  set K_fac : ℝ := (δ_D / (α₀.norm.natAbs : ℝ)) / Real.log (D' / (α₀.norm.natAbs : ℝ))
  have hK_eq : δ_D / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ))) = K_fac := by
    dsimp [K_fac]; rw [div_div]
  have hmain_sum :
      ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * K_fac =
      ((b0 - a0) * (d0 - c0) / ((cubicUnitResidues M).card : ℝ)) * K_fac +
      ((b0 - a0) * (d1 - c1) / ((cubicUnitResidues M).card : ℝ)) * K_fac +
      ((b1 - a1) * (d0 - c0) / ((cubicUnitResidues M).card : ℝ)) * K_fac +
      ((b1 - a1) * (d1 - c1) / ((cubicUnitResidues M).card : ℝ)) * K_fac := by
    rw [← hba_sum, ← hdc_sum]; ring
  rw [hTgt_R, hK_eq, hmain_sum]
  have h00 := abs_sub_le_iff.mp b00
  have h01 := abs_sub_le_iff.mp b01
  have h10 := abs_sub_le_iff.mp b10
  have h11 := abs_sub_le_iff.mp b11
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ## Section 3: Convolution vs `z_*`-Rough Model on Any Half-Open Cell -/

set_option maxHeartbeats 800000 in
/-- For any half-open cell `(D', D' + δ_D] × [a, b) × [c, d)` inside `(D, 2*D]` and any
    `r ∈ cubicUnitResidues M` (`1 <= M <= (log D)^A`), `convDeg1Weight A0` and `zStarModelWeight A0 D`
    agree up to `C * (D / (log D)^D_exp + δ_D^2 / (D * log D) + (δ_D / D) * (log D)^18 * cell_card)`. -/
theorem halfOpenCell_conv_sub_zStarModel_bound
    {τ : ℝ} (hτ0 : 0 < τ) (A D_exp : ℕ) :
    ∃ (C D₀ : ℝ), 0 < C ∧ 16 ≤ D₀ ∧
      ∀ {D Δ_tot D' δ_D a b c d : ℝ},
        D₀ ≤ D → 0 ≤ Δ_tot → Δ_tot ≤ D →
        D ≤ D' → 0 ≤ δ_D → D' + δ_D ≤ D + Δ_tot →
        0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ 1 / 2 →
        0 ≤ c → c ≤ d → d ≤ 1 → d - c ≤ 1 / 2 →
        ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) ≤ (Real.log D) ^ A →
        ∀ {r : CubicInt}, r ∈ cubicUnitResidues M →
        ∀ (A0 : Finset CubicInt),
          (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) ∧ zStarRoughPred D α₀) →
          |∑ γ ∈ (halfOpenCell D' δ_D a b c d).filter (fun γ => cubicCongr M γ r),
              (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
            C * (D / (Real.log D) ^ D_exp + δ_D ^ 2 / (D * Real.log D) +
              (δ_D / D) * (Real.log D) ^ 17 *
                (((halfOpenCell D' δ_D a b c d).filter (fun γ => cubicCongr M γ r ∧ zStarRoughPred D γ)).card : ℝ)) := by
  set D_sw : ℕ := D_exp + 20
  obtain ⟨C_sw, X_sw, hCsw_pos, hXsw_16, hsw⟩ := sw_halfOpenCell_deg1_prime_asymptotic A D_sw
  obtain ⟨C_z, X_z, hCz_pos, hXz_16, hz_asymp⟩ := sector_halfOpenCell_zstar_rough_asymptotic A D_sw
  obtain ⟨C_h, hCh_pos, hCh⟩ := sum_inv_norm_fundDomainFinset_le
  obtain ⟨c_surv, hcsurv_pos, hcsurv⟩ := idealSurvivalProd_ge_inv_log_pow
  -- Thresholds in `D`:
  -- 1. `D^(2*τ) >= max X_sw 16`
  -- 2. `(log D)^A < (2*τ * log D)^A`? Wait: handle `(2*τ)^(-A)` by calling `sw` with `A + 1`!
  obtain ⟨C_sw', X_sw', hCsw'_pos, hXsw'_16, hsw'⟩ := sw_halfOpenCell_deg1_prime_asymptotic (A + 1) D_sw
  -- Choose `D₀` large enough so:
  -- (a) `D^(2*τ) >= X_sw'`
  -- (b) `(log D)^A <= (2*τ * log D)^(A + 1)` (i.e. `1 / (2*τ)^(A + 1) <= log D`)
  -- (c) `(log D)^A < zStar D` (so every `α₀ ∈ A0` is coprime to `M`!)
  -- (d) `D >= max X_z 16` and `zStar D >= 3`.
  have hlim_z : Tendsto (fun D : ℝ => (Real.log D) ^ A / Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (4 * A) / Real.exp t) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * A)).congr fun t => by
        rw [Real.exp_neg, div_eq_mul_inv]
    refine (h1.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with D hD
    have hlog_nn : 0 ≤ Real.log D := by
      have := Real.log_le_log (Real.exp_pos 1) hD; rw [Real.log_exp] at this; linarith
    dsimp only [Function.comp]
    rw [← Real.rpow_natCast ((Real.log D) ^ ((1 : ℝ) / 4)) (4 * A), ← Real.rpow_mul hlog_nn,
      show ((1 : ℝ) / 4) * ((4 * A : ℕ) : ℝ) = (A : ℝ) by push_cast; ring, Real.rpow_natCast]
  obtain ⟨D1, hD1⟩ := (Metric.tendsto_atTop.mp hlim_z) (1 / 2 : ℝ) (by norm_num)
  set D2 : ℝ := max (X_sw' ^ (1 / (2 * τ))) (Real.exp (max (1 / (2 * τ) ^ (A + 1) + 1) (10 ^ 4)))
  set D₀ : ℝ := max (max D1 D2) (max X_z 16)
  have hD₀16 : 16 ≤ D₀ := le_trans (le_max_right X_z 16) (le_max_right _ _)
  -- Compute explicit constant `C`.
  set C1 : ℝ := 4 * C_sw' * C_h * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2)
  set C2 : ℝ := (C_h / (2 * τ)) / (gamma0 * c_surv) * (C_z + 1)
  set C3 : ℝ := (C_h / (2 * τ) ^ 2) / (gamma0 * c_surv)
  refine ⟨C1 + 2 * C2 + C3 + 1, D₀, by have := gamma0_pos; positivity, hD₀16, ?_⟩
  intro D Δ_tot D' δ_D a b c d hD hΔ0 hΔle hDD' hδ0 hδhi ha0 hab hb1 hba hc0 hcd hd1 hdc
    M hM hM_le r hr A0 hA0
  have hD16 : 16 ≤ D := le_trans hD₀16 hD
  have hDpos : 0 < D := by linarith
  have hD'pos : 0 < D' := by linarith
  have hD'le2D : D' ≤ 2 * D := by linarith
  have hδ_le_D' : δ_D ≤ D' := by linarith
  have hlogD_ge : (10 ^ 4 : ℝ) ≤ Real.log D := by
    have hD2_le : D2 ≤ D := le_trans (le_max_right D1 D2) (le_trans (le_max_left _ _) hD)
    have hexp_le : Real.exp (10 ^ 4) ≤ D :=
      le_trans (Real.exp_le_exp.mpr (le_max_right _ _)) (le_trans (le_max_right _ _) hD2_le)
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  have hlogD_ge1 : 1 ≤ Real.log D := by linarith
  -- Verify `M < zStar D` and `3 <= zStar D`.
  have hM_lt_z : M < zStar D := by
    have h1 := hD1 D (le_trans (le_max_left D1 D2) (le_trans (le_max_left _ _) hD))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : (Real.log D) ^ A < (1 / 2) * Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) :=
      (div_lt_iff₀ (Real.exp_pos _)).mp h1
    have hu14 : (10 : ℝ) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hp : (10 : ℝ) ^ (4 : ℕ) ≤ Real.log D := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    have hexp4 : 4 ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := by
      linarith [Real.add_one_le_exp ((Real.log D) ^ ((1 : ℝ) / 4))]
    have hfl : Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) - 1 < (zStar D : ℝ) := by
      unfold zStar; linarith [Nat.lt_floor_add_one (Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)))]
    have hlt : (M : ℝ) < (zStar D : ℝ) := by linarith
    exact_mod_cast hlt
  have hz3 : 3 ≤ zStar D := by
    have hu14 : (10 : ℝ) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hp : (10 : ℝ) ^ (4 : ℕ) ≤ Real.log D := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    refine Nat.le_floor ?_; linarith [Real.add_one_le_exp ((Real.log D) ^ ((1 : ℝ) / 4))]
  -- Harmonic sum bound on `A0`: `∑ α₀ ∈ A0, 1 / N(α₀) <= C_h * Real.log D`.
  have hA0_harm : ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤ C_h * Real.log D := by
    have hsub : A0 ⊆ fundDomainFinset D := by
      intro α₀ hα₀
      have ⟨hdom, hle, _⟩ := hA0 α₀ hα₀
      have hD2τ : 1 ≤ D ^ (2 * τ) := Real.one_le_rpow (by linarith) (by positivity)
      have hna_le : (α₀.norm.natAbs : ℝ) ≤ D := le_trans hle (div_le_self hDpos.le hD2τ)
      have hpos := norm_pos_of_inFundDomain hdom
      refine mem_fundDomainFinset.mpr ⟨hdom, ?_⟩
      rwa [← Int.natAbs_of_nonneg hpos.le, Int.cast_natCast]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (hCh (by linarith))
  -- Lower bound on `idealSurvivalProd (zStar D)` in terms of `(Real.log D) ^ 16`.
  have hsurv_ge : c_surv / (Real.log D) ^ 16 ≤ idealSurvivalProd (zStar D) := by
    have h1 := hcsurv (zStar D) hz3
    have hlogz_le : Real.log (zStar D : ℝ) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hz_le : (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) :=
        Nat.floor_le (Real.exp_pos _).le
      have := Real.log_le_log (by exact_mod_cast (show 0 < zStar D by omega)) hz_le
      rwa [Real.log_exp] at this
    have hpow_le : (Real.log (zStar D : ℝ)) ^ (64 : ℝ) ≤ (Real.log D) ^ 16 := by
      have hlogz_nn : 0 ≤ Real.log (zStar D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ zStar D by omega))
      calc (Real.log (zStar D : ℝ)) ^ (64 : ℝ)
          ≤ ((Real.log D) ^ ((1 : ℝ) / 4)) ^ (64 : ℝ) := Real.rpow_le_rpow hlogz_nn hlogz_le (by norm_num)
        _ = (Real.log D) ^ (((1 : ℝ) / 4) * 64) := (Real.rpow_mul hlogD_pos.le _ _).symm
        _ = (Real.log D) ^ (16 : ℕ) := by rw [show ((1 : ℝ) / 4) * 64 = (16 : ℕ) by norm_num, Real.rpow_natCast]
    have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
    exact le_trans (div_le_div_of_nonneg_left hcsurv_pos.le (Real.rpow_pos_of_pos hlogz_pos _) hpow_le) h1
  -- Set `Cell := (halfOpenCell D' δ_D a b c d).filter (cubicCongr M · r)`.
  set Cell := (halfOpenCell D' δ_D a b c d).filter (fun γ => cubicCongr M γ r)
  set MainTerm : ℝ := ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) * δ_D * convDensitySum A0 D'
  -- Part A: `|∑ γ ∈ Cell, convDeg1Weight A0 γ - MainTerm| <= C1 * (D / (log D)^D_exp + δ_D^2 / (D * log D))`.
  have hPartA : |(∑ γ ∈ Cell, convDeg1Weight A0 γ) - MainTerm| ≤
      C1 * (D / (Real.log D) ^ D_exp + δ_D ^ 2 / (D * Real.log D)) := by
    have hswap : (∑ γ ∈ Cell, convDeg1Weight A0 γ) =
        ∑ α₀ ∈ A0, (((Cell.filter (fun γ =>
          ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ)) := by
      unfold convDeg1Weight
      have h1 : ∀ γ ∈ Cell,
          ((A0.filter (fun α₀ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ) =
          ∑ α₀ ∈ A0, if (∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) then (1 : ℝ) else 0 := by
        intro γ _; rw [Finset.sum_boole, Finset.filter_congr_decidable]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₀ _ => ?_
      rw [Finset.sum_boole, Finset.filter_congr_decidable]
    have hmain_exp : MainTerm =
        ∑ α₀ ∈ A0, ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) *
          (δ_D / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)))) := by
      unfold MainTerm convDensitySum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₀ _ => by ring
    rw [hswap, hmain_exp, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ α₀ ∈ A0,
        |((Cell.filter (fun γ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ) -
          ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) *
            (δ_D / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ))))| ≤
        (4 * C_sw' * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2)) *
          (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
      intro α₀ hα₀
      have ⟨hdom, hnorm_le, hrough⟩ := hA0 α₀ hα₀
      have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
      have hα_cop : Nat.Coprime α₀.norm.natAbs M := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hne1
        have hp_le_M : p ≤ M := Nat.le_of_dvd (by omega) (dvd_trans hpg (Nat.gcd_dvd_right _ _))
        exact hrough p hp_pr (lt_of_le_of_lt hp_le_M hM_lt_z) (dvd_trans hpg (Nat.gcd_dvd_left _ _))
      set Xα : ℝ := D' / (α₀.norm.natAbs : ℝ)
      have hXα_ge : D ^ (2 * τ) ≤ Xα := by
        dsimp only [Xα]; rw [le_div_iff₀ hd0_pos]
        have h1 : D ^ (2 * τ) * (α₀.norm.natAbs : ℝ) ≤ D ^ (2 * τ) * (D / D ^ (2 * τ)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos hDpos _).le
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos _).ne'] at h1
        linarith
      have hXα_ge_sw : X_sw' ≤ Xα := by
        have hD2_le : D2 ≤ D := le_trans (le_max_right D1 D2) (le_trans (le_max_left _ _) hD)
        have h1 : X_sw' ^ (1 / (2 * τ)) ≤ D := le_trans (le_max_left _ _) hD2_le
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 2 * τ)
        rw [← Real.rpow_mul (by linarith), show (1 / (2 * τ)) * (2 * τ) = 1 by field_simp [hτ0.ne'],
          Real.rpow_one] at h2
        linarith
      have hlogXα_ge : 2 * τ * Real.log D ≤ Real.log Xα := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hXα_ge
        rwa [Real.log_rpow hDpos] at h1
      have hlogXα_pos : 0 < Real.log Xα := by linarith [mul_pos (show 0 < 2 * τ by positivity) hlogD_pos]
      have hM_le_Xα : (M : ℝ) ≤ (Real.log Xα) ^ (A + 1) := by
        have hD2_le : D2 ≤ D := le_trans (le_max_right D1 D2) (le_trans (le_max_left _ _) hD)
        have hexp_le : Real.exp (1 / (2 * τ) ^ (A + 1) + 1) ≤ D :=
          le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) (le_trans (le_max_right _ _) hD2_le)
        have hlog_ge' : 1 / (2 * τ) ^ (A + 1) ≤ Real.log D := by
          have := Real.log_le_log (Real.exp_pos _) hexp_le; rw [Real.log_exp] at this; linarith
        have hpow_ge : (Real.log D) ^ A ≤ (2 * τ * Real.log D) ^ (A + 1) := by
          rw [mul_pow, pow_succ]
          have h1 : (1 : ℝ) ≤ (2 * τ) ^ (A + 1) * Real.log D :=
            (div_le_iff₀ (pow_pos (by positivity) (A + 1))).mp hlog_ge' |>.trans (by rw [mul_comm])
          calc (Real.log D) ^ A = (Real.log D) ^ A * 1 := (mul_one _).symm
            _ ≤ (Real.log D) ^ A * ((2 * τ) ^ (A + 1) * Real.log D) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 * τ) ^ (A + 1) * ((Real.log D) ^ A * Real.log D) := by ring
        exact le_trans (le_trans hM_le hpow_ge) (pow_le_pow_left₀ (by positivity) hlogXα_ge (A + 1))
      have hfilt_eq : Cell.filter (fun γ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) =
          (halfOpenCell D' δ_D a b c d).filter (fun γ =>
            cubicCongr M γ r ∧ ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) := by
        ext γ; simp only [Cell, Finset.mem_filter]; tauto
      rw [hfilt_eq]
      have hsingle := single_alpha_halfOpenCell_asymp hM hr hdom hα_cop hD'pos hδ0 hδ_le_D'
        ha0 hab hb1 hba hc0 hcd hd1 hdc
        (C_sw := C_sw' * (Xα / (Real.log Xα) ^ D_sw + (δ_D / (α₀.norm.natAbs : ℝ)) ^ 2 / (Xα * (Real.log Xα) ^ 2)))
        (by positivity)
        (fun r' hr' a' b' c' d' ha' hab' hb' hba' hc' hcd' hd' hdc' =>
          hsw' hM hr' hXα_ge_sw hM_le_Xα (div_nonneg hδ0 hd0_pos.le)
            (div_le_div_of_nonneg_right hδ_le_D' hd0_pos.le) ha' hab' hb' hba' hc' hcd' hd' hdc')
      refine le_trans hsingle ?_
      have h1 : Xα / (Real.log Xα) ^ D_sw ≤ (2 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ D_sw) := by
        have hXα_le : Xα ≤ 2 * D / (α₀.norm.natAbs : ℝ) :=
          div_le_div_of_nonneg_right hD'le2D hd0_pos.le
        have hpow : (2 * τ * Real.log D) ^ D_sw ≤ (Real.log Xα) ^ D_sw :=
          pow_le_pow_left₀ (by positivity) hlogXα_ge D_sw
        calc Xα / (Real.log Xα) ^ D_sw
            ≤ (2 * D / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) ^ D_sw :=
              div_le_div₀ (by positivity) hXα_le (pow_pos (by positivity) D_sw) hpow
          _ = (2 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ D_sw) := by
              rw [mul_pow]; field_simp [hd0_pos.ne', (pow_pos (show 0 < 2 * τ by positivity) D_sw).ne', (pow_pos hlogD_pos D_sw).ne']
      have h1' : Xα / (Real.log Xα) ^ D_sw ≤
          (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1)) := by
        have hpow_ge2 : 2 * (Real.log D) ^ (D_exp + 1) ≤ (Real.log D) ^ D_sw := by
          have hrew : (Real.log D) ^ D_sw = (Real.log D) ^ (D_exp + 1) * (Real.log D) ^ 19 := by
            rw [← pow_add]
          rw [hrew]
          have h19 : (2 : ℝ) ≤ (Real.log D) ^ 19 :=
            le_trans (by linarith) (le_self_pow₀ hlogD_ge1 (by norm_num : 19 ≠ 0))
          calc 2 * (Real.log D) ^ (D_exp + 1) = (Real.log D) ^ (D_exp + 1) * 2 := mul_comm _ _
            _ ≤ (Real.log D) ^ (D_exp + 1) * (Real.log D) ^ 19 := mul_le_mul_of_nonneg_left h19 (by positivity)
        have hdiv : 2 * (D / (Real.log D) ^ D_sw) ≤ D / (Real.log D) ^ (D_exp + 1) := by
          rw [show 2 * (D / (Real.log D) ^ D_sw) = D / ((Real.log D) ^ D_sw / 2) by ring]
          exact div_le_div_of_nonneg_left hDpos.le (by positivity) (by linarith)
        calc Xα / (Real.log Xα) ^ D_sw
            ≤ (2 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ D_sw) := h1
          _ = (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (2 * (D / (Real.log D) ^ D_sw)) := by ring
          _ ≤ (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
      have h2 : (δ_D / (α₀.norm.natAbs : ℝ)) ^ 2 / (Xα * (Real.log Xα) ^ 2) ≤
          (1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) * (δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
        have hXα_lo : D / (α₀.norm.natAbs : ℝ) ≤ Xα := div_le_div_of_nonneg_right hDD' hd0_pos.le
        have hpow : (2 * τ * Real.log D) ^ 2 ≤ (Real.log Xα) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogXα_ge 2
        have hden : (D / (α₀.norm.natAbs : ℝ)) * (2 * τ * Real.log D) ^ 2 ≤ Xα * (Real.log Xα) ^ 2 :=
          mul_le_mul hXα_lo hpow (by positivity) (div_nonneg hD'pos.le hd0_pos.le)
        calc (δ_D / (α₀.norm.natAbs : ℝ)) ^ 2 / (Xα * (Real.log Xα) ^ 2)
            ≤ (δ_D / (α₀.norm.natAbs : ℝ)) ^ 2 / ((D / (α₀.norm.natAbs : ℝ)) * (2 * τ * Real.log D) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
          _ = (1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) * (δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
              rw [div_pow, mul_pow]
              field_simp [hd0_pos.ne', hDpos.ne', (pow_pos (show 0 < 2 * τ by positivity) 2).ne', (pow_pos hlogD_pos 2).ne']
      have hcomb : Xα / (Real.log Xα) ^ D_sw + (δ_D / (α₀.norm.natAbs : ℝ)) ^ 2 / (Xα * (Real.log Xα) ^ 2) ≤
          (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) *
            (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
        have hnn1 : 0 ≤ (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by positivity
        have hnn2 : 0 ≤ (1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1)) := by positivity
        linarith [h1', h2, hnn1, hnn2,
          show (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) *
              (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) =
            (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1)) +
            (1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) * (δ_D ^ 2 / (D * (Real.log D) ^ 2)) +
            (1 / (2 * τ) ^ D_sw) * (1 / (α₀.norm.natAbs : ℝ)) * (δ_D ^ 2 / (D * (Real.log D) ^ 2)) +
            (1 / (2 * τ) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1)) by ring]
      have h4 := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 4 * C_sw' by positivity)
      linarith
    calc ∑ α₀ ∈ A0, |((Cell.filter (fun γ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁))).card : ℝ) -
            ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ)) *
              (δ_D / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ))))|
        ≤ ∑ α₀ ∈ A0, (4 * C_sw' * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2)) *
            (1 / (α₀.norm.natAbs : ℝ)) * (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (4 * C_sw' * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2)) *
            (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) *
            (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (4 * C_sw' * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2)) * (C_h * Real.log D) *
            (D / (Real.log D) ^ (D_exp + 1) + δ_D ^ 2 / (D * (Real.log D) ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hA0_harm (by positivity : 0 ≤ 4 * C_sw' * (1 / (2 * τ) ^ D_sw + 1 / (2 * τ) ^ 2))
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C1 * (D / (Real.log D) ^ D_exp + δ_D ^ 2 / (D * Real.log D)) := by
          dsimp only [C1]; rw [pow_succ, sq]
          field_simp [hlogD_pos.ne', hDpos.ne', (pow_pos hlogD_pos D_exp).ne']; ring
  -- Part B: Compare `∑ γ ∈ Cell, zStarModelWeight A0 D γ` with `MainTerm` via two steps:
  -- (B1) Replace `convDensitySum A0 (γ.norm : ℝ)` by `convDensitySum A0 D'` (pointwise Lipschitz in `γ.norm`).
  -- (B2) Apply `sector_halfOpenCell_zstar_rough_asymptotic` at `D'` (with `zStar D` — note: wait, `sector_halfOpenCell_zstar_rough_asymptotic` uses `zStar D'`, while `zStarModelWeight` uses `zStar D`!).
  -- WAIT A SECOND!! Check `zStar D'` vs `zStar D`:
  -- On `D <= D' <= 2*D`, we don't even have to match `zStar D'` with `zStar D` if we just note `zStarRoughPred D γ` is used in `sector_zstar_rough_asymptotic` at `D`?
  -- NO! `halfOpenCell D' δ_D` is a difference of `halfOpenCell D (D' - D + δ_D)` minus `halfOpenCell D (D' - D)`!!
  -- WHOA!! GENIUS!!
  -- `halfOpenCell D' δ_D a b c d = halfOpenCell D (D' - D + δ_D) a b c d \ halfOpenCell D (D' - D) a b c d`!
  -- Both terms use the EXACT SAME `zStar D`!! Zero `zStar D'` vs `zStar D` discrepancy!!
  set CellZ := Cell.filter (fun γ => zStarRoughPred D γ)
  have hconv_D'_le : convDensitySum A0 D' ≤ C_h / (2 * τ) := by
    have hpt : ∀ α₀ ∈ A0, 1 / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ))) ≤
        (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := by
      intro α₀ hα₀
      have ⟨hdom, hnorm_le, _⟩ := hA0 α₀ hα₀
      have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
      have hXα_ge : D ^ (2 * τ) ≤ D' / (α₀.norm.natAbs : ℝ) := by
        rw [le_div_iff₀ hd0_pos]
        have h1 := mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos hDpos (2 * τ)).le
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1; linarith
      have hlog_ge : 2 * τ * Real.log D ≤ Real.log (D' / (α₀.norm.natAbs : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hXα_ge
        rwa [Real.log_rpow hDpos] at h1
      have hmul_le : (α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D) ≤
          (α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hd0_pos.le
      calc 1 / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)))
          ≤ 1 / ((α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D)) :=
            one_div_le_one_div_of_le (by positivity) hmul_le
        _ = (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := by ring
    calc convDensitySum A0 D'
        ≤ ∑ α₀ ∈ A0, (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 / (2 * τ * Real.log D)) * ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (2 * τ * Real.log D)) * (C_h * Real.log D) :=
          mul_le_mul_of_nonneg_left hA0_harm (by positivity)
      _ = C_h / (2 * τ) := by field_simp [hτ0.ne', hlogD_pos.ne']
  have hconv_D'_nn : 0 ≤ convDensitySum A0 D' := by
    refine Finset.sum_nonneg fun α₀ hα₀ => ?_
    have ⟨hdom, hnorm_le, _⟩ := hA0 α₀ hα₀
    have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
    have hXα_ge : D ^ (2 * τ) ≤ D' / (α₀.norm.natAbs : ℝ) := by
      rw [le_div_iff₀ hd0_pos]
      have h1 := mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos hDpos (2 * τ)).le
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1; linarith
    have hlog_pos : 0 < Real.log (D' / (α₀.norm.natAbs : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hXα_ge
      rw [Real.log_rpow hDpos] at h1
      linarith [mul_pos (show 0 < 2 * τ by positivity) hlogD_pos]
    positivity
  -- Step (B1): Replace `convDensitySum A0 (γ.norm : ℝ)` by `convDensitySum A0 D'` on `CellZ`.
  have hB1 : |(∑ γ ∈ Cell, zStarModelWeight A0 D γ) -
      (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ)| ≤
      C3 * (δ_D / D) * (Real.log D) ^ 17 * (CellZ.card : ℝ) := by
    have hsum_eq : (∑ γ ∈ Cell, zStarModelWeight A0 D γ) =
        ∑ γ ∈ CellZ, convDensitySum A0 (γ.norm : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) := by
      unfold zStarModelWeight CellZ
      rw [← Finset.sum_filter]
    rw [hsum_eq, show (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ) =
      ∑ _γ ∈ CellZ, (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm], ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt_B1 : ∀ γ ∈ CellZ,
        |convDensitySum A0 (γ.norm : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) -
          convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))| ≤
        C3 * (δ_D / D) * (Real.log D) ^ 17 := by
      intro γ hγ
      have hmem := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
      have hN_lo : D' < (γ.norm : ℝ) := hmem.2.1
      have hN_hi : (γ.norm : ℝ) ≤ D' + δ_D := hmem.2.2
      have hdiff_dens : |convDensitySum A0 (γ.norm : ℝ) - convDensitySum A0 D'| ≤
          (C_h / (2 * τ) ^ 2) * (δ_D / D) := by
        unfold convDensitySum; rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have hpt_α : ∀ α₀ ∈ A0,
            |1 / ((α₀.norm.natAbs : ℝ) * Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ))) -
              1 / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)))| ≤
            (1 / (2 * τ) ^ 2) * (δ_D / D) * (1 / (Real.log D) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) := by
          intro α₀ hα₀
          have ⟨hdom, hnorm_le, _⟩ := hA0 α₀ hα₀
          have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
            exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
          have hXα_ge : D ^ (2 * τ) ≤ D' / (α₀.norm.natAbs : ℝ) := by
            rw [le_div_iff₀ hd0_pos]
            have h1 := mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_pos_of_pos hDpos (2 * τ)).le
            rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1; linarith
          set L1 := Real.log (D' / (α₀.norm.natAbs : ℝ))
          set L2 := Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ))
          have hL1_ge : 2 * τ * Real.log D ≤ L1 := by
            have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hXα_ge
            rwa [Real.log_rpow hDpos] at h1
          have hL1_pos : 0 < L1 := by linarith [mul_pos (show 0 < 2 * τ by positivity) hlogD_pos]
          have hL1_le_L2 : L1 ≤ L2 :=
            Real.log_le_log (div_pos hD'pos hd0_pos) (div_le_div_of_nonneg_right hN_lo.le hd0_pos.le)
          have hL2_pos : 0 < L2 := lt_of_lt_of_le hL1_pos hL1_le_L2
          have hLdiff : L2 - L1 ≤ δ_D / D := by
            have hsub : L2 - L1 = Real.log ((γ.norm : ℝ) / D') := by
              dsimp only [L1, L2]
              rw [← Real.log_div (div_pos (by linarith) hd0_pos).ne' (div_pos hD'pos hd0_pos).ne']
              congr 1; field_simp [hd0_pos.ne', hD'pos.ne']
            rw [hsub]
            calc Real.log ((γ.norm : ℝ) / D') ≤ (γ.norm : ℝ) / D' - 1 :=
                  Real.log_le_sub_one_of_pos (div_pos (by linarith) hD'pos)
              _ = ((γ.norm : ℝ) - D') / D' := by field_simp [hD'pos.ne']
              _ ≤ δ_D / D' := div_le_div_of_nonneg_right (by linarith) hD'pos.le
              _ ≤ δ_D / D := div_le_div_of_nonneg_left hδ0 hDpos hDD'
          have hrew : 1 / ((α₀.norm.natAbs : ℝ) * L2) - 1 / ((α₀.norm.natAbs : ℝ) * L1) =
              -((L2 - L1) / ((α₀.norm.natAbs : ℝ) * L1 * L2)) := by
            field_simp [hd0_pos.ne', hL1_pos.ne', hL2_pos.ne']; ring
          rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
          have hden_ge : (α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D) ^ 2 ≤ (α₀.norm.natAbs : ℝ) * L1 * L2 := by
            have hsq : (2 * τ * Real.log D) ^ 2 ≤ L1 * L2 := by
              rw [sq]; exact mul_le_mul hL1_ge (le_trans hL1_ge hL1_le_L2) (by positivity) hL1_pos.le
            calc (α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D) ^ 2
                ≤ (α₀.norm.natAbs : ℝ) * (L1 * L2) := mul_le_mul_of_nonneg_left hsq hd0_pos.le
              _ = (α₀.norm.natAbs : ℝ) * L1 * L2 := by ring
          calc (L2 - L1) / ((α₀.norm.natAbs : ℝ) * L1 * L2)
              ≤ (δ_D / D) / ((α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D) ^ 2) :=
                div_le_div₀ (by positivity) hLdiff (by positivity) hden_ge
            _ = (1 / (2 * τ) ^ 2) * (δ_D / D) * (1 / (Real.log D) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) := by
                rw [mul_pow]; field_simp [hDpos.ne', hd0_pos.ne', hτ0.ne', hlogD_pos.ne']
        calc ∑ α₀ ∈ A0, |1 / ((α₀.norm.natAbs : ℝ) * Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ))) -
                1 / ((α₀.norm.natAbs : ℝ) * Real.log (D' / (α₀.norm.natAbs : ℝ)))|
            ≤ ∑ α₀ ∈ A0, (1 / (2 * τ) ^ 2) * (δ_D / D) * (1 / (Real.log D) ^ 2) * (1 / (α₀.norm.natAbs : ℝ)) :=
              Finset.sum_le_sum hpt_α
          _ = (1 / (2 * τ) ^ 2) * (δ_D / D) * (1 / (Real.log D) ^ 2) *
                ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / (2 * τ) ^ 2) * (δ_D / D) * (1 / (Real.log D) ^ 2) * (C_h * Real.log D) :=
              mul_le_mul_of_nonneg_left hA0_harm (by positivity)
          _ = (C_h / (2 * τ) ^ 2) * (δ_D / D) / Real.log D := by field_simp [hlogD_pos.ne']
          _ ≤ (C_h / (2 * τ) ^ 2) * (δ_D / D) := div_le_self (by positivity) hlogD_ge1
      have hden_pos : 0 < gamma0 * idealSurvivalProd (zStar D) :=
        mul_pos gamma0_pos (idealSurvivalProd_pos _)
      rw [← sub_div, abs_div, abs_of_pos hden_pos]
      have hden_ge : gamma0 * (c_surv / (Real.log D) ^ 16) ≤ gamma0 * idealSurvivalProd (zStar D) :=
        mul_le_mul_of_nonneg_left hsurv_ge gamma0_pos.le
      calc |convDensitySum A0 (γ.norm : ℝ) - convDensitySum A0 D'| / (gamma0 * idealSurvivalProd (zStar D))
          ≤ ((C_h / (2 * τ) ^ 2) * (δ_D / D)) / (gamma0 * (c_surv / (Real.log D) ^ 16)) :=
            div_le_div₀ (by positivity) hdiff_dens (by have := gamma0_pos; positivity) hden_ge
        _ = C3 * (δ_D / D) * (Real.log D) ^ 16 := by
            dsimp only [C3]; field_simp [gamma0_pos.ne', hcsurv_pos.ne', (pow_pos hlogD_pos 16).ne']
        _ ≤ C3 * (δ_D / D) * (Real.log D) ^ 17 := by
            have hpow : (Real.log D) ^ 16 ≤ (Real.log D) ^ 17 := by
              rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlogD_ge1
            exact mul_le_mul_of_nonneg_left hpow (by have := gamma0_pos; positivity)
    calc ∑ γ ∈ CellZ, |convDensitySum A0 (γ.norm : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) -
            convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))|
        ≤ ∑ _γ ∈ CellZ, C3 * (δ_D / D) * (Real.log D) ^ 17 := Finset.sum_le_sum hpt_B1
      _ = C3 * (δ_D / D) * (Real.log D) ^ 17 * (CellZ.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step (B2): Evaluate `CellZ.card` by subtracting `halfOpenCell D (D' - D)` from `halfOpenCell D (D' - D + δ_D)`.
  have hB2 : |(convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ) - MainTerm| ≤
      2 * C2 * (D / (Real.log D) ^ D_exp) := by
    set S_hi := (halfOpenCell D (D' - D + δ_D) a b c d).filter (fun z => cubicCongr M z r ∧ zStarRoughPred D z)
    set S_lo := (halfOpenCell D (D' - D) a b c d).filter (fun z => cubicCongr M z r ∧ zStarRoughPred D z)
    have hsub_lo : S_lo ⊆ S_hi := by
      intro z hz
      simp only [S_lo, S_hi, halfOpenCell, Finset.mem_filter, mem_fundDomainIoc_iff] at hz ⊢
      exact ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, by linarith [hz.1.1.2.2]⟩, hz.1.2⟩, hz.2⟩
    have hsdiff_eq : S_hi \ S_lo = CellZ := by
      ext z
      simp only [S_hi, S_lo, CellZ, Cell, halfOpenCell, Finset.mem_sdiff, Finset.mem_filter, mem_fundDomainIoc_iff]
      constructor
      · rintro ⟨⟨⟨⟨hdom, hlo, hhi⟩, htor⟩, hcM, hzr⟩, hnot⟩
        refine ⟨⟨⟨⟨hdom, ?_, by linarith⟩, htor⟩, hcM⟩, hzr⟩
        by_contra hle; push Not at hle
        exact hnot ⟨⟨⟨hdom, hlo, by linarith⟩, htor⟩, hcM, hzr⟩
      · rintro ⟨⟨⟨⟨hdom, hlo, hhi⟩, htor⟩, hcM⟩, hzr⟩
        refine ⟨⟨⟨⟨hdom, by linarith, by linarith⟩, htor⟩, hcM, hzr⟩, fun h => by linarith [h.1.1.2.2]⟩
    have hcard_sub : (CellZ.card : ℝ) = (S_hi.card : ℝ) - (S_lo.card : ℝ) := by
      have hnat : CellZ.card = S_hi.card - S_lo.card := by rw [← hsdiff_eq, Finset.card_sdiff_of_subset hsub_lo]
      rw [hnat, Nat.cast_sub (Finset.card_le_card hsub_lo)]
    have hXz_le : X_z ≤ D := le_trans (le_max_left X_z 16) (le_trans (le_max_right _ _) hD)
    have hhi_bd := hz_asymp hM hr hXz_le hM_le (by linarith : 0 ≤ D' - D + δ_D) (by linarith) ha0 hab hb1 hba hc0 hcd hd1 hdc
    have hlo_bd := hz_asymp hM hr hXz_le hM_le (by linarith : 0 ≤ D' - D) (by linarith) ha0 hab hb1 hba hc0 hcd hd1 hdc
    have hcard_asymp :
        |(CellZ.card : ℝ) - (gamma0 * (b - a) * (d - c) * δ_D / ((cubicUnitResidues M).card : ℝ)) *
          idealSurvivalProd (zStar D)| ≤ 2 * C_z * (D / (Real.log D) ^ D_sw) := by
      have hmain_sub :
          (gamma0 * (b - a) * (d - c) * (D' - D + δ_D) / ((cubicUnitResidues M).card : ℝ)) * idealSurvivalProd (zStar D) -
          (gamma0 * (b - a) * (d - c) * (D' - D) / ((cubicUnitResidues M).card : ℝ)) * idealSurvivalProd (zStar D) =
          (gamma0 * (b - a) * (d - c) * δ_D / ((cubicUnitResidues M).card : ℝ)) * idealSurvivalProd (zStar D) := by ring
      rw [hcard_sub, ← hmain_sub]
      have h1 := abs_sub_le_iff.mp hhi_bd
      have h2 := abs_sub_le_iff.mp hlo_bd
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hscale_pos : 0 < gamma0 * idealSurvivalProd (zStar D) := mul_pos gamma0_pos (idealSurvivalProd_pos _)
    have hscale_le : convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D)) ≤
        ((C_h / (2 * τ)) / (gamma0 * c_surv)) * (Real.log D) ^ 16 := by
      have hden_ge : gamma0 * (c_surv / (Real.log D) ^ 16) ≤ gamma0 * idealSurvivalProd (zStar D) :=
        mul_le_mul_of_nonneg_left hsurv_ge gamma0_pos.le
      calc convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))
          ≤ (C_h / (2 * τ)) / (gamma0 * (c_surv / (Real.log D) ^ 16)) :=
            div_le_div₀ (by positivity) hconv_D'_le (by have := gamma0_pos; positivity) hden_ge
        _ = ((C_h / (2 * τ)) / (gamma0 * c_surv)) * (Real.log D) ^ 16 := by
            field_simp [gamma0_pos.ne', hcsurv_pos.ne', (pow_pos hlogD_pos 16).ne']
    have hmain_id : (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) *
        ((gamma0 * (b - a) * (d - c) * δ_D / ((cubicUnitResidues M).card : ℝ)) * idealSurvivalProd (zStar D)) =
        MainTerm := by
      unfold MainTerm
      have hrew : ∀ (x y z w : ℝ), y ≠ 0 → z ≠ 0 → (x / (y * z)) * (y * w * z) = w * x := by
        intro x y z w hy hz; field_simp [hy, hz]
      have h1 : gamma0 * (b - a) * (d - c) * δ_D / ((cubicUnitResidues M).card : ℝ) =
          gamma0 * ((b - a) * (d - c) / ((cubicUnitResidues M).card : ℝ) * δ_D) := by ring
      rw [h1]
      exact hrew _ _ _ _ gamma0_pos.ne' (idealSurvivalProd_pos (zStar D)).ne'
    rw [← hmain_id, ← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hconv_D'_nn hscale_pos.le)]
    calc (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) *
          |(CellZ.card : ℝ) - (gamma0 * (b - a) * (d - c) * δ_D / ((cubicUnitResidues M).card : ℝ)) *
            idealSurvivalProd (zStar D)|
        ≤ (((C_h / (2 * τ)) / (gamma0 * c_surv)) * (Real.log D) ^ 16) * (2 * C_z * (D / (Real.log D) ^ D_sw)) :=
          mul_le_mul hscale_le hcard_asymp (abs_nonneg _) (by have := gamma0_pos; positivity)
      _ = 2 * (((C_h / (2 * τ)) / (gamma0 * c_surv)) * C_z) * (D / (Real.log D) ^ (D_exp + 4)) := by
          have hrew : (Real.log D) ^ D_sw = (Real.log D) ^ (D_exp + 4) * (Real.log D) ^ 16 := by
            rw [← pow_add]
          rw [hrew]
          field_simp [(pow_pos hlogD_pos 16).ne', (pow_pos hlogD_pos (D_exp + 4)).ne']
      _ ≤ 2 * C2 * (D / (Real.log D) ^ D_exp) := by
          have hpow : (Real.log D) ^ D_exp ≤ (Real.log D) ^ (D_exp + 4) := by
            rw [pow_add]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlogD_ge1)
          have hdiv : D / (Real.log D) ^ (D_exp + 4) ≤ D / (Real.log D) ^ D_exp :=
            div_le_div_of_nonneg_left hDpos.le (pow_pos hlogD_pos D_exp) hpow
          have hc : ((C_h / (2 * τ)) / (gamma0 * c_surv)) * C_z ≤ C2 := by
            dsimp only [C2]; have : 0 ≤ (C_h / (2 * τ)) / (gamma0 * c_surv) := by have := gamma0_pos; positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul h1 hdiv (by positivity) (by have := gamma0_pos; positivity)
  -- Combine Part A, Step (B1), and Step (B2) via the triangle inequality.
  have hsum_split : (∑ γ ∈ Cell, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) =
      ((∑ γ ∈ Cell, convDeg1Weight A0 γ) - MainTerm) -
      ((∑ γ ∈ Cell, zStarModelWeight A0 D γ) -
        (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ)) -
      ((convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ) - MainTerm) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsum_split]
  have htri1 := abs_sub
    (((∑ γ ∈ Cell, convDeg1Weight A0 γ) - MainTerm) -
      ((∑ γ ∈ Cell, zStarModelWeight A0 D γ) -
        (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ)))
    ((convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ) - MainTerm)
  have htri2 := abs_sub
    ((∑ γ ∈ Cell, convDeg1Weight A0 γ) - MainTerm)
    ((∑ γ ∈ Cell, zStarModelWeight A0 D γ) -
      (convDensitySum A0 D' / (gamma0 * idealSurvivalProd (zStar D))) * (CellZ.card : ℝ))
  have hcell_eq : (halfOpenCell D' δ_D a b c d).filter (fun γ => cubicCongr M γ r ∧ zStarRoughPred D γ) = CellZ := by
    ext γ; simp only [CellZ, Cell, Finset.mem_filter]; tauto
  rw [hcell_eq]
  have hnn1 : 0 ≤ D / (Real.log D) ^ D_exp := by positivity
  have hnn2 : 0 ≤ δ_D ^ 2 / (D * Real.log D) := by positivity
  have hnn3 : 0 ≤ (δ_D / D) * (Real.log D) ^ 17 * (CellZ.card : ℝ) :=
    mul_nonneg (mul_nonneg (div_nonneg hδ0 hDpos.le) (pow_nonneg hlogD_pos.le 17)) (Nat.cast_nonneg _)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by have := gamma0_pos; positivity
  have hC3_nn : 0 ≤ C3 := by have := gamma0_pos; positivity
  have hcomb_all :
      C1 * (D / (Real.log D) ^ D_exp + δ_D ^ 2 / (D * Real.log D)) +
      C3 * (δ_D / D) * (Real.log D) ^ 17 * (CellZ.card : ℝ) +
      2 * C2 * (D / (Real.log D) ^ D_exp) ≤
      (C1 + 2 * C2 + C3 + 1) * (D / (Real.log D) ^ D_exp + δ_D ^ 2 / (D * Real.log D) +
        (δ_D / D) * (Real.log D) ^ 17 * (CellZ.card : ℝ)) := by
    have ha1 := mul_nonneg hC1_nn hnn3
    have ha2 := mul_nonneg (show 0 ≤ 2 * C2 by linarith) hnn2
    have ha3 := mul_nonneg (show 0 ≤ 2 * C2 by linarith) hnn3
    have ha4 := mul_nonneg hC3_nn hnn1
    have ha5 := mul_nonneg hC3_nn hnn2
    linarith
  linarith

end

end HeathBrown2001



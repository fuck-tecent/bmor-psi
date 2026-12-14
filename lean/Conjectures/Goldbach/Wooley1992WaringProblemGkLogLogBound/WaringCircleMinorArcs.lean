import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsAux
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.PermissibleExponents
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingPrep
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingAux
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingIter

/-!
# Smooth Weyl Sum Minor-Arc `L^∞` Bound for Wooley (1992)

Proves the Brüdern-Wooley / Vaughan minor-arc `L^∞` saving for smooth Weyl sums
`smoothWeylSum k P₁ R α` from Wooley's permissible exponents (`IsPermissible`):
- `norm_vaughan_block_le`: single `(d, ϖ)` Vaughan block bound via Dirichlet decoupling,
  Jensen/Hölder, `minorArc_spacing_card_le`, and `discrete_sum_weightedSmooth_le`.
- `minorArc_smoothWeylSum_bound_of_delta`: general minor-arc saving `1 / (20 * u)`
  from `IsPermissible k u Δ` with `Δ ≤ 1 / 40`.
- `minorArc_smoothWeylSum_bound_wooley` & `minorArc_smoothWeylSum_bound_wooley_self`:
  unconditional Wooley minor-arc bound with saving `1 / (100 * k * log k)`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 3: Vaughan Block Bound and General Minor-Arc Theorem -/

/-- Bridge between `WaringCircleAssembly.smoothSet` and `SmoothNumbers.smoothSet`. -/
private theorem smoothSet_eq_core (P R : ℕ) :
    smoothSet P R = Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothSet P R := by
  ext n
  simp only [smoothSet, Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothSet,
    Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]

/-- Bridge between `WaringCircleAssembly.smoothMeanValue` and `EfficientDifferencingPrep.smoothMeanValue`. -/
private theorem smoothMeanValue_eq_core (k s P R : ℕ) :
    smoothMeanValue k s P R =
      Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue k s P R := by
  unfold smoothMeanValue Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue
  apply intervalIntegral.integral_congr
  intro α _
  refine congrArg (fun z : ℂ => ‖z‖ ^ (2 * s)) ?_
  unfold smoothWeylSum Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothWeylSum
  rw [smoothSet_eq_core]
  rfl

/-- Bound a single `(d, ϖ)` Vaughan bilinear block via Dirichlet decoupling, Jensen/Hölder,
`minorArc_spacing_card_le`, and `discrete_sum_weightedSmooth_le`. -/
theorem norm_vaughan_block_le
    {k u P₁ M R d ϖ q X : ℕ} {a : ℤ} {α : ℝ}
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hku : k + 1 ≤ 2 * u)
    (hM : 1 ≤ M) (hMP : M ≤ P₁) (hR : 1 ≤ R) (hd1 : 1 ≤ d) (hdM : d ≤ M)
    (hϖR : ϖ ≤ R) (hq : 1 ≤ q) (hX : 1 ≤ X) (hX_ge : P₁ / (M + 1) ≤ X)
    (hcop_aq : Nat.Coprime a.natAbs q)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (2 * ((M * R : ℕ) : ℝ) ^ k))
    (hminor : M * R < q ∨ (M : ℝ) / (P₁ : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) :
    let ξ : ℝ := (1 / 4) * min ((q : ℝ)⁻¹) (((M : ℝ) / (P₁ : ℝ)) ^ k)
    let V := (Finset.Ioc (M / d) ((M / d) * R)).filter
      (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M / d ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q)
    let S := (smoothSet X ϖ).filter (fun m => Nat.Coprime m q)
    ‖∑ v ∈ V, ∑ m ∈ S.filter (fun m => m ≤ (P₁ / d) / v),
        eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k))‖ ≤
      (1 + Real.log (X : ℝ)) *
        (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
          (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
          (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
          smoothMeanValue k u X R) ^ ((1 : ℝ) / (2 * (u : ℝ))) := by
  intro ξ V S
  have hP₁_pos : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast (by omega : 0 < P₁)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hξ_pos : 0 < ξ := by
    dsimp only [ξ]
    exact mul_pos (by norm_num) (lt_min (inv_pos.mpr hq_pos) (pow_pos (div_pos hM_pos hP₁_pos) k))
  have hξ_le : ξ ≤ 1 / 2 := by
    dsimp only [ξ]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have hmin : min ((q : ℝ)⁻¹) (((M : ℝ) / (P₁ : ℝ)) ^ k) ≤ 1 := (min_le_left _ _).trans hinv
    linarith
  have hS_Icc : S ⊆ Finset.Icc 1 X := fun m hm => by
    have h1 := mem_smoothSet_iff.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Icc.mpr ⟨h1.1, h1.2.1⟩
  have hS_sub : S ⊆ smoothSet X R := fun m hm => by
    have h1 := mem_smoothSet_iff.mp (Finset.mem_filter.mp hm).1
    exact mem_smoothSet_iff.mpr ⟨h1.1, h1.2.1, fun p hp hpd => (h1.2.2 p hp hpd).trans hϖR⟩
  have hU_le : ∀ v ∈ V, (P₁ / d) / v ≤ X := by
    intro v hv
    have hv_gt : M / d < v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).1
    have hM_lt : M < d * (M / d + 1) := by
      have := Nat.div_add_mod M d
      have := Nat.mod_lt M (by omega : 0 < d)
      linarith [Nat.mul_add d (M / d) 1]
    calc (P₁ / d) / v = P₁ / (d * v) := Nat.div_div_eq_div_mul P₁ d v
      _ ≤ P₁ / (d * (M / d + 1)) := Nat.div_le_div_left (Nat.mul_le_mul_left d (by omega)) (by omega)
      _ ≤ P₁ / (M + 1) := Nat.div_le_div_left (by omega) (by omega)
      _ ≤ X := hX_ge
  set B_pow : ℝ := ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
      (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
      (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
      smoothMeanValue k u X R
  have hsm_nn : 0 ≤ smoothMeanValue k u X R := by
    unfold smoothMeanValue
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have hB_pow_nn : 0 ≤ B_pow := by
    dsimp only [B_pow]
    positivity
  set B : ℝ := B_pow ^ ((1 : ℝ) / (2 * (u : ℝ)))
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hB_pow_nn _
  have hB_bound : ∀ θ : ℝ,
      ∑ v ∈ V, ‖∑ m ∈ S, eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k)) * eAdd (θ * (m : ℝ))‖ ≤ B := by
    intro θ
    by_cases hV_empty : V = ∅
    · simp [hV_empty, hB_nn]
    have hV_ne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV_empty
    have hV_card_pos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV_ne.card_pos
    -- Apply discrete_sum_weightedSmooth_le to V with pts v = α * ((v * d : ℕ) : ℝ)^k
    let c : ℕ → ℂ := fun m => eAdd (θ * (m : ℝ))
    let pts : ℕ → ℝ := fun v => α * ((v * d : ℕ) : ℝ) ^ k
    have hc : ∀ m ∈ S, ‖c m‖ ≤ 1 := fun m _ => by dsimp only [c]; rw [norm_eAdd]
    have hV_sub_Ioc : V ⊆ (Finset.Ioc (M / d) (M * R / d)).filter (fun v => Nat.Coprime v q) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hv_Ioc := Finset.mem_Ioc.mp hv'.1
      have hmul_le : (M / d) * R ≤ M * R / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        calc (M / d) * R * d = (d * (M / d)) * R := by ring
          _ ≤ M * R := Nat.mul_le_mul_right R (Nat.mul_div_le M d)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hv_Ioc.1, hv_Ioc.2.trans hmul_le⟩, hv'.2.2.2.2⟩
    have hmult : ∀ γ : ℝ, (V.filter (fun v => distToInt (pts v - γ) ≤ ξ / 2)).card ≤
        2 * (2 * k ^ 2) ^ q.primeFactors.card * d ^ k := by
      intro γ
      have hsub : V.filter (fun v => distToInt (pts v - γ) ≤ ξ / 2) ⊆
          (Finset.Ioc (M / d) (M * R / d)).filter (fun v =>
            Nat.Coprime v q ∧ distToInt (α * ((v * d : ℕ) : ℝ) ^ k - γ) ≤ ξ / 2) := by
        intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hv2 := Finset.mem_filter.mp (hV_sub_Ioc hv'.1)
        exact Finset.mem_filter.mpr ⟨hv2.1, hv2.2, hv'.2⟩
      exact (Finset.card_le_card hsub).trans
        (minorArc_spacing_card_le hk hM hMP hR hd1 hdM hq hcop_aq happrox hminor)
    have hdisc := discrete_sum_weightedSmooth_le k u X R hu hX S hS_sub c hc V pts hξ_pos hξ_le hmult
    have hsum_eq : ∑ v ∈ V, ‖∑ m ∈ S, eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k)) * eAdd (θ * (m : ℝ))‖ ^ (2 * u) =
        ∑ v ∈ V, ‖∑ m ∈ S, c m * eAdd (pts v * ((m ^ k : ℕ) : ℝ))‖ ^ (2 * u) := by
      apply Finset.sum_congr rfl
      intro v _
      refine congrArg (fun z : ℂ => ‖z‖ ^ (2 * u)) ?_
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [c, pts]
      rw [mul_comm]
      refine congrArg (fun z : ℂ => eAdd (θ * (m : ℝ)) * z) (congrArg eAdd ?_)
      push_cast
      ring
    -- Jensen inequality: (∑_{v ∈ V} g v)^(2u) ≤ V.card^(2u - 1) * ∑_{v ∈ V} (g v)^(2u)
    let g : ℕ → ℝ := fun v =>
      ‖∑ m ∈ S, eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k)) * eAdd (θ * (m : ℝ))‖
    have hg_nn : ∀ v ∈ V, 0 ≤ g v := fun v _ => norm_nonneg _
    have hjensen : (∑ v ∈ V, g v) ^ (2 * u) ≤ (V.card : ℝ) ^ (2 * u - 1) * ∑ v ∈ V, (g v) ^ (2 * u) := by
      have hconv := ConvexOn.map_sum_le (convexOn_pow (2 * u))
        (t := V) (w := fun _ => (V.card : ℝ)⁻¹) (p := g)
        (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hV_card_pos.ne'])
        (fun v hv => Set.mem_Ici.mpr (hg_nn v hv))
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      rw [mul_pow, inv_pow] at hconv
      have hpow_pos : (0 : ℝ) < (V.card : ℝ) ^ (2 * u) := pow_pos hV_card_pos _
      have hmul := mul_le_mul_of_nonneg_left hconv hpow_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      have hpow_split : (V.card : ℝ) ^ (2 * u) * (V.card : ℝ)⁻¹ = (V.card : ℝ) ^ (2 * u - 1) := by
        have h2u : 2 * u = (2 * u - 1) + 1 := by omega
        conv_lhs => rw [h2u, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hV_card_pos.ne', mul_one]
      rw [← mul_assoc, hpow_split] at hmul
      exact hmul
    -- Bound V.card ≤ M * R / d ≤ (M * R : ℝ) / d, and cancel d^k against d^(2u - 1)
    have hV_card_le : (V.card : ℝ) ≤ (M : ℝ) * (R : ℝ) / (d : ℝ) := by
      have hsub2 : V ⊆ Finset.Icc 1 (M * R / d) := fun v hv => by
        have hv2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hV_sub_Ioc hv)).1
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt hv2.1), hv2.2⟩
      have h1 : V.card ≤ M * R / d := (Finset.card_le_card hsub2).trans (by simp)
      have h2 : ((M * R / d : ℕ) : ℝ) ≤ (M : ℝ) * (R : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (M * R) d)
      exact (Nat.cast_le.mpr h1).trans h2
    have hcard_d_cancel : (V.card : ℝ) ^ (2 * u - 1) * ((d : ℝ) ^ k) ≤ ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) := by
      have h1 : (V.card : ℝ) ^ (2 * u - 1) ≤ ((M : ℝ) * (R : ℝ) / (d : ℝ)) ^ (2 * u - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hV_card_le _
      rw [div_pow] at h1
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hdk_le : (d : ℝ) ^ k ≤ (d : ℝ) ^ (2 * u - 1) := pow_le_pow_right₀ hd1_r (by omega)
      calc (V.card : ℝ) ^ (2 * u - 1) * (d : ℝ) ^ k
          ≤ (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) / (d : ℝ) ^ (2 * u - 1)) * (d : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) / (d : ℝ) ^ (2 * u - 1)) * (d : ℝ) ^ (2 * u - 1) :=
            mul_le_mul_of_nonneg_left hdk_le (by positivity)
        _ = ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) :=
            div_mul_cancel₀ _ (pow_pos hd_pos _).ne'
    have hpow_le : (∑ v ∈ V, g v) ^ (2 * u) ≤ B_pow := by
      have hdisc' : ∑ v ∈ V, (g v) ^ (2 * u) ≤
          ((2 * (2 * k ^ 2) ^ q.primeFactors.card * d ^ k : ℕ) : ℝ) *
            (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
        rw [hsum_eq]; exact hdisc
      calc (∑ v ∈ V, g v) ^ (2 * u)
          ≤ (V.card : ℝ) ^ (2 * u - 1) * ∑ v ∈ V, (g v) ^ (2 * u) := hjensen
        _ ≤ (V.card : ℝ) ^ (2 * u - 1) *
              (((2 * (2 * k ^ 2) ^ q.primeFactors.card * d ^ k : ℕ) : ℝ) *
                (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R) :=
            mul_le_mul_of_nonneg_left hdisc' (by positivity)
        _ = ((V.card : ℝ) ^ (2 * u - 1) * (d : ℝ) ^ k) *
              (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
              (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
            push_cast; ring
        _ ≤ ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
              (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
              (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
            have hfac_nn : 0 ≤ (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
                (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R := by
              positivity
            have := mul_le_mul_of_nonneg_right hcard_d_cancel hfac_nn
            linarith
    have hsum_nn : 0 ≤ ∑ v ∈ V, g v := Finset.sum_nonneg hg_nn
    have h2u_pos : (0 : ℝ) < (2 * (u : ℝ)) := by positivity
    calc ∑ v ∈ V, g v
        = ((∑ v ∈ V, g v) ^ ((2 * u : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 * (u : ℝ))) := by
          rw [← Real.rpow_mul hsum_nn]
          have h1 : ((2 * u : ℕ) : ℝ) * (1 / (2 * (u : ℝ))) = 1 := by
            push_cast; field_simp [hu_pos.ne']
          rw [h1, Real.rpow_one]
      _ = ((∑ v ∈ V, g v) ^ (2 * u)) ^ ((1 : ℝ) / (2 * (u : ℝ))) := by
          rw [Real.rpow_natCast]
      _ ≤ B_pow ^ ((1 : ℝ) / (2 * (u : ℝ))) :=
          Real.rpow_le_rpow (pow_nonneg hsum_nn _) hpow_le (by positivity)
  have hdec := norm_sum_trunc_le_dirichlet V S X hX hS_Icc (fun v => (P₁ / d) / v) hU_le
    (fun v m => eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k))) B hB_nn hB_bound
  simpa only [mul_comm] using hdec

set_option maxHeartbeats 600000 in
/-- General minor-arc `L^∞` saving for smooth Weyl sums from a permissible exponent
`Δ ≤ 1 / 40` at order `u` with `k + 1 ≤ 2 * u`. Gives saving `P₁ ^ (1 - 1 / (20 * u))`
uniformly for `c_scale * P ≤ P₁ ≤ P` and `Q ≥ P^(1/4) / 2`. -/
theorem minorArc_smoothWeylSum_bound_of_delta
    {k u : ℕ} {Δ c_scale : ℝ}
    (hk : 3 ≤ k) (hu : 1 ≤ u) (hku : k + 1 ≤ 2 * u)
    (hperm : IsPermissible k u Δ) (hΔ : Δ ≤ 1 / 40)
    (hc_pos : 0 < c_scale) (hc_le : c_scale ≤ 1) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
          ∀ (P P₁ Q : ℕ) (α : ℝ),
            P₀ ≤ P →
            c_scale * (P : ℝ) ≤ (P₁ : ℝ) → P₁ ≤ P →
            ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) →
            (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, Nat.Coprime a.natAbs q →
              (Q : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) →
            ‖smoothWeylSum k P₁ (Nat.floor ((P₁ : ℝ) ^ η)) α‖ ≤
              C * (P₁ : ℝ) ^ ((1 : ℝ) - 1 / (20 * (u : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  obtain ⟨η₀, hη₀_pos, hη₀_le, hη₀_spec⟩ := hperm (1 / 100) (by norm_num)
  refine ⟨min (η₀ / 2) (1 / (200 * (u : ℝ))), ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (by positivity)
  · exact (min_le_left _ _).trans (by linarith)
  intro η hη_pos hη_le
  have hη_le_half : η ≤ η₀ / 2 := hη_le.trans (min_le_left _ _)
  have hη_le_u : η ≤ 1 / (200 * (u : ℝ)) := hη_le.trans (min_le_right _ _)
  have hη_le_200 : η ≤ 1 / 200 := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    exact hη_le_u.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
  obtain ⟨C_m, hCm_pos, hCm⟩ := hη₀_spec (2 * η) (by linarith) (by linarith)
  obtain ⟨K_fr, hKfr_pos, hKfr⟩ := card_qFriableSet_le_rpow (C := 3 * (k : ℝ))
    (ε := 1 / (1000 * (u : ℝ))) (by positivity) (by positivity)
  obtain ⟨K_om, hKom_pos, hKom⟩ := pow_card_primeFactors_le_rpow (B := 2 * k ^ 2)
    (by nlinarith) (ε := 1 / (1000 * (k : ℝ))) (by positivity)
  -- Helper: 1 + log x ≤ C_log * x ^ (1 / (1000 * u)) for all x ≥ 1
  set δ_log : ℝ := 1 / (1000 * (u : ℝ))
  have hδlog_pos : 0 < δ_log := by dsimp only [δ_log]; positivity
  set C_log : ℝ := 1 + 1 / δ_log
  have hClog_pos : 0 < C_log := by dsimp only [C_log]; positivity
  have hlog_bound : ∀ x : ℝ, 1 ≤ x → 1 + Real.log x ≤ C_log * x ^ δ_log := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log (x ^ δ_log) ≤ x ^ δ_log := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)).trans (by linarith)
    rw [Real.log_rpow hx_pos] at h1
    have h2 : Real.log x ≤ (1 / δ_log) * x ^ δ_log := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδlog_pos]
      linarith
    have h3 : 1 ≤ x ^ δ_log := Real.one_le_rpow hx hδlog_pos.le
    dsimp only [C_log]; nlinarith
  -- Choose threshold P₀ large enough for all asymptotic inequalities
  set T1 : ℝ := max (100000 / c_scale) ((4 / c_scale ^ k) ^ (20 : ℝ))
  set P₀ : ℕ := max 100000 (Nat.ceil T1 + 1)
  -- Compute explicit constant C using Δ_eff = max Δ 0 ≤ 1 / 40
  set Δ_eff : ℝ := max Δ 0
  have hΔeff_nn : 0 ≤ Δ_eff := le_max_right Δ 0
  have hΔ_le_eff : Δ ≤ Δ_eff := le_max_left Δ 0
  have hΔeff_le : Δ_eff ≤ 1 / 40 := max_le hΔ (by norm_num)
  set C_base : ℝ := (2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) *
      ((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
      (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) ^ ((1 : ℝ) / (2 * (u : ℝ)))
  have hCbase_pos : 0 < C_base := by
    dsimp only [C_base]
    apply Real.rpow_pos_of_pos
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  set C : ℝ := 1 + 2 * K_fr + K_fr * C_log * C_base
  refine ⟨C, by dsimp only [C]; positivity, P₀, by dsimp only [P₀]; omega, ?_⟩
  intro P P₁ Q α hP_ge hP1_ge hP1_le hQ_ge hminor_α
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by dsimp only [P₀] at hP_ge; omega : 0 < P)
  have hP_ge_T1 : T1 ≤ (P : ℝ) := by
    have h1 : (Nat.ceil T1 : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (le_trans (by dsimp only [P₀]; omega : Nat.ceil T1 ≤ P₀) hP_ge)
    exact (Nat.le_ceil T1).trans h1
  have hP1_ge_100000 : (100000 : ℝ) ≤ (P₁ : ℝ) := by
    have h1 : 100000 / c_scale ≤ (P : ℝ) := (le_max_left _ _).trans hP_ge_T1
    have h2 : 100000 ≤ c_scale * (P : ℝ) := by
      rwa [div_le_iff₀ hc_pos, mul_comm] at h1
    linarith
  have hP1_nat : 100000 ≤ P₁ := by exact_mod_cast hP1_ge_100000
  have hP1_pos : (0 : ℝ) < (P₁ : ℝ) := by linarith
  have hP1_ge1 : (1 : ℝ) ≤ (P₁ : ℝ) := by linarith
  set M : ℕ := Nat.floor ((P₁ : ℝ) ^ ((1 : ℝ) / 5))
  set R : ℕ := Nat.floor ((P₁ : ℝ) ^ η)
  set X : ℕ := P₁ / (M + 1)
  -- Basic bounds on M, R, X
  have hP1_15_ge : (10 : ℝ) ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 : (10 : ℝ) ^ (5 : ℕ) ≤ (P₁ : ℝ) := by norm_num; linarith
    calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hM_le_rpow : (M : ℝ) ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hM_ge_half : (1 / 2 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5) ≤ (M : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((P₁ : ℝ) ^ ((1 : ℝ) / 5))
    linarith
  have hM_ge_5 : 5 ≤ M := by
    have h1 : (5 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le_P1 : M ≤ P₁ := by
    have h1 : (M : ℝ) ≤ (P₁ : ℝ) := hM_le_rpow.trans
      ((Real.rpow_le_rpow_of_exponent_le hP1_ge1 (by norm_num : (1 : ℝ) / 5 ≤ 1)).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hR_le_rpow : (R : ℝ) ≤ (P₁ : ℝ) ^ η := Nat.floor_le (by positivity)
  have hR_ge1 : 1 ≤ R := by
    have h1 : (1 : ℝ) ≤ (P₁ : ℝ) ^ η := Real.one_le_rpow hP1_ge1 hη_pos.le
    exact Nat.le_floor h1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_ge1
  have hX_le_P1M : (X : ℝ) ≤ (P₁ : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have h1 : X * M ≤ P₁ := by
      calc X * M ≤ X * (M + 1) := Nat.mul_le_mul_left X (Nat.le_succ M)
        _ = (M + 1) * (P₁ / (M + 1)) := by ring
        _ ≤ P₁ := Nat.mul_div_le P₁ (M + 1)
    exact_mod_cast h1
  have hP1M_le : (P₁ : ℝ) / (M : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [div_le_iff₀ hM_pos]
    calc (P₁ : ℝ) = (P₁ : ℝ) ^ ((4 : ℝ) / 5 + (1 : ℝ) / 5) := by norm_num
      _ = (P₁ : ℝ) ^ ((4 : ℝ) / 5) * (P₁ : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_add hP1_pos _ _
      _ = (2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5)) * ((1 / 2 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) := by ring
      _ ≤ (2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5)) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge_half (by positivity)
  have hX_le : (X : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5) := hX_le_P1M.trans hP1M_le
  have hX_ge_sqrt : (P₁ : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) := by
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((1 : ℝ) / 5) := by
      push_cast; linarith
    have hP1_310 : (3 : ℝ) ≤ (P₁ : ℝ) ^ ((3 : ℝ) / 10) := by
      have h1 : (3 : ℝ) ^ (10 : ℕ) ≤ (P₁ : ℝ) ^ (3 : ℕ) := by
        have h310 : (3 : ℝ) ^ (10 : ℕ) = 59049 := by norm_num
        rw [h310]
        have : (100000 : ℝ) ≤ (P₁ : ℝ) ^ (3 : ℕ) := by
          calc (100000 : ℝ) ≤ (P₁ : ℝ) := hP1_ge_100000
            _ = (P₁ : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (P₁ : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ hP1_ge1 (by norm_num)
        linarith
      calc (3 : ℝ) = ((3 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((P₁ : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (P₁ : ℝ) ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP1_pos.le]; norm_num
    have hdiv_ge : (P₁ : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (P₁ : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_ge : (1 : ℝ) ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hP1_ge1 (by norm_num)
      calc ((P₁ : ℝ) ^ ((1 : ℝ) / 2) + 1) * ((M + 1 : ℕ) : ℝ)
          ≤ (2 * (P₁ : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) :=
            mul_le_mul (by linarith) hM1_le (by positivity) (by positivity)
        _ = 4 * (P₁ : ℝ) ^ ((7 : ℝ) / 10) := by
            rw [show 2 * (P₁ : ℝ) ^ ((1 : ℝ) / 2) * (2 * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) =
              4 * ((P₁ : ℝ) ^ ((1 : ℝ) / 2) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) by ring,
              ← Real.rpow_add hP1_pos]; norm_num
        _ ≤ (P₁ : ℝ) ^ ((3 : ℝ) / 10) * (P₁ : ℝ) ^ ((7 : ℝ) / 10) := by
            have h4_le : (4 : ℝ) ≤ (P₁ : ℝ) ^ ((3 : ℝ) / 10) := by
              have h1 : (4 : ℝ) ^ (10 : ℕ) ≤ (P₁ : ℝ) ^ (3 : ℕ) := by
                have h410 : (4 : ℝ) ^ (10 : ℕ) = 1048576 := by norm_num
                rw [h410]
                have : (100000 : ℝ) ^ (3 : ℕ) ≤ (P₁ : ℝ) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ (by norm_num) hP1_ge_100000 3
                linarith [show (100000 : ℝ) ^ (3 : ℕ) = 1000000000000000 by norm_num]
              calc (4 : ℝ) = ((4 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ ((P₁ : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 10) :=
                    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
                _ = (P₁ : ℝ) ^ ((3 : ℝ) / 10) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hP1_pos.le]; norm_num
            exact mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = (P₁ : ℝ) := by rw [← Real.rpow_add hP1_pos]; norm_num
    have hX_div : (P₁ : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 < (X : ℝ) := by
      have hrem : P₁ < (X + 1) * (M + 1) := by
        have hdm := Nat.div_add_mod P₁ (M + 1)
        have hml := Nat.mod_lt P₁ (by omega : 0 < M + 1)
        have hmul : (X + 1) * (M + 1) = (M + 1) * X + (M + 1) := by ring
        dsimp only [X] at hmul ⊢
        omega
      have hrem_r : (P₁ : ℝ) < ((X : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hrem
      have hdiv_lt : (P₁ : ℝ) / ((M + 1 : ℕ) : ℝ) < (X : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity)).mpr hrem_r
      linarith
    linarith
  have hX_ge1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := (Real.one_le_rpow hP1_ge1 (by norm_num)).trans hX_ge_sqrt
    exact_mod_cast h1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_ge1
  have hR_le_X2η : R ≤ Nat.floor ((X : ℝ) ^ (2 * η)) := by
    apply Nat.floor_mono
    calc (P₁ : ℝ) ^ η = ((P₁ : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 * η) := by
          rw [← Real.rpow_mul hP1_pos.le]; congr 1; ring
      _ ≤ (X : ℝ) ^ (2 * η) := Real.rpow_le_rpow (by positivity) hX_ge_sqrt (by linarith)
  -- Dirichlet approximation with Q_dir = 2 * (M * R)^k
  set Q_dir : ℕ := 2 * (M * R) ^ k
  have hQdir_pos : 1 ≤ Q_dir := by
    dsimp only [Q_dir]; exact Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos (by omega) hR_ge1) k)
  obtain ⟨q, a, hq1, hq_le, hcop_aq, happrox_dir⟩ := dirichlet_approx α hQdir_pos
  have happrox : |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (2 * ((M * R : ℕ) : ℝ) ^ k) := by
    simpa only [Q_dir, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using happrox_dir
  -- Verify minor-arc condition hminor for (q, a)
  have hMR_le_Q : M * R ≤ Q := by
    have hMR_r : ((M * R : ℕ) : ℝ) ≤ (Q : ℝ) := by
      have hP_140 : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 40) := by
        have h1 : (2 : ℝ) ^ (40 : ℕ) ≤ (P : ℝ) := by
          have hP_ge_4 : ((4 / c_scale ^ k) ^ (20 : ℝ)) ≤ (P : ℝ) := (le_max_right _ _).trans hP_ge_T1
          have hc_pow : c_scale ^ k ≤ 1 := pow_le_one₀ hc_pos.le hc_le
          have h4_le : (4 : ℝ) ≤ 4 / c_scale ^ k := by
            rw [le_div_iff₀ (pow_pos hc_pos k)]; nlinarith
          have h420 : (2 : ℝ) ^ (40 : ℕ) ≤ (4 / c_scale ^ k) ^ (20 : ℝ) := by
            have h240 : (2 : ℝ) ^ (40 : ℕ) = (4 : ℝ) ^ (20 : ℕ) := by norm_num
            rw [h240, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow (by norm_num) h4_le (by norm_num)
          exact h420.trans hP_ge_4
        calc (2 : ℝ) = ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (P : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      calc ((M * R : ℕ) : ℝ) = (M : ℝ) * (R : ℝ) := by push_cast; rfl
        _ ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) * (P₁ : ℝ) ^ η := mul_le_mul hM_le_rpow hR_le_rpow (by positivity) (by positivity)
        _ = (P₁ : ℝ) ^ ((1 : ℝ) / 5 + η) := (Real.rpow_add hP1_pos _ _).symm
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 5 + η) := Real.rpow_le_rpow hP1_pos.le (by exact_mod_cast hP1_le) (by linarith)
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 4 - (1 : ℝ) / 40) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by dsimp only [P₀] at hP_ge; omega : 1 ≤ P))
              (by linarith)
        _ = (P : ℝ) ^ ((1 : ℝ) / 4) / (P : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_sub hP_pos _ _
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 4) / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hP_140
        _ ≤ (Q : ℝ) := hQ_ge
    exact_mod_cast hMR_r
  have hminor : M * R < q ∨ (M : ℝ) / (P₁ : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)| := by
    rcases lt_or_ge Q q with hQ_lt | hq_le_Q
    · exact Or.inl (lt_of_le_of_lt hMR_le_Q hQ_lt)
    · right
      have h1 := hminor_α q hq1 hq_le_Q a hcop_aq
      have h2 : (M : ℝ) / (P₁ : ℝ) ^ k ≤ (Q : ℝ) / (P : ℝ) ^ k := by
        have hP_120 : 2 / c_scale ^ k ≤ (P : ℝ) ^ ((1 : ℝ) / 20) := by
          have hP_ge_4 : ((4 / c_scale ^ k) ^ (20 : ℝ)) ≤ (P : ℝ) := (le_max_right _ _).trans hP_ge_T1
          have h2_le : 2 / c_scale ^ k ≤ 4 / c_scale ^ k :=
            div_le_div_of_nonneg_right (by norm_num) (pow_pos hc_pos k).le
          calc 2 / c_scale ^ k ≤ 4 / c_scale ^ k := h2_le
            _ = ((4 / c_scale ^ k) ^ (20 : ℝ)) ^ ((1 : ℝ) / 20) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (P : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hP_ge_4 (by norm_num)
        have hP1k : (c_scale * (P : ℝ)) ^ k ≤ (P₁ : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hP1_ge k
        calc (M : ℝ) / (P₁ : ℝ) ^ k
            ≤ (P : ℝ) ^ ((1 : ℝ) / 5) / (c_scale ^ k * (P : ℝ) ^ k) := by
              rw [← mul_pow]
              exact div_le_div₀ (by positivity)
                (hM_le_rpow.trans (Real.rpow_le_rpow hP1_pos.le (by exact_mod_cast hP1_le) (by norm_num)))
                (pow_pos (by positivity) k) hP1k
          _ = ((1 / c_scale ^ k) * (P : ℝ) ^ ((1 : ℝ) / 5)) / (P : ℝ) ^ k := by ring
          _ ≤ (((P : ℝ) ^ ((1 : ℝ) / 4)) / 2) / (P : ℝ) ^ k := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hmul : (2 / c_scale ^ k) * (P : ℝ) ^ ((1 : ℝ) / 5) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := by
                calc (2 / c_scale ^ k) * (P : ℝ) ^ ((1 : ℝ) / 5)
                    ≤ (P : ℝ) ^ ((1 : ℝ) / 20) * (P : ℝ) ^ ((1 : ℝ) / 5) :=
                      mul_le_mul_of_nonneg_right hP_120 (by positivity)
                  _ = (P : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hP_pos]; norm_num
              have hmul' : 2 * ((1 / c_scale ^ k) * (P : ℝ) ^ ((1 : ℝ) / 5)) =
                  (2 / c_scale ^ k) * (P : ℝ) ^ ((1 : ℝ) / 5) := by ring
              linarith
          _ ≤ (Q : ℝ) / (P : ℝ) ^ k := div_le_div_of_nonneg_right hQ_ge (by positivity)
      exact lt_of_le_of_lt h2 h1
  -- Bounds on q in terms of P₁ and M
  have hq_le_rpow : (q : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 + η)) := by
    calc (q : ℝ) ≤ ((2 * (M * R) ^ k : ℕ) : ℝ) := by exact_mod_cast hq_le
      _ = 2 * ((M : ℝ) * (R : ℝ)) ^ k := by push_cast; rfl
      _ ≤ 2 * ((P₁ : ℝ) ^ ((1 : ℝ) / 5) * (P₁ : ℝ) ^ η) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul hM_le_rpow hR_le_rpow (by positivity) (by positivity)) k) (by norm_num)
      _ = 2 * ((P₁ : ℝ) ^ ((1 : ℝ) / 5 + η)) ^ (k : ℝ) := by
          rw [← Real.rpow_add hP1_pos, Real.rpow_natCast]
      _ = 2 * (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 + η)) := by
          rw [← Real.rpow_mul hP1_pos.le]; congr 2; ring
  have hq_le_P1k : (q : ℝ) ≤ 2 * (P₁ : ℝ) ^ (k : ℝ) := by
    refine hq_le_rpow.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hexp : (k : ℝ) * ((1 : ℝ) / 5 + η) ≤ (k : ℝ) := by
      calc (k : ℝ) * ((1 : ℝ) / 5 + η) ≤ (k : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
        _ = (k : ℝ) := mul_one _
    exact Real.rpow_le_rpow_of_exponent_le hP1_ge1 hexp
  have hq_le_P1_3k : (q : ℝ) ≤ (P₁ : ℝ) ^ (3 * (k : ℝ)) := by
    have h2_le : (2 : ℝ) ≤ (P₁ : ℝ) ^ (2 * (k : ℝ)) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (2 : ℝ) ≤ (P₁ : ℝ) := by linarith
        _ = (P₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (P₁ : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1_ge1 (by linarith)
    calc (q : ℝ) ≤ 2 * (P₁ : ℝ) ^ (k : ℝ) := hq_le_P1k
      _ ≤ (P₁ : ℝ) ^ (2 * (k : ℝ)) * (P₁ : ℝ) ^ (k : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (P₁ : ℝ) ^ (3 * (k : ℝ)) := by rw [← Real.rpow_add hP1_pos]; congr 1; ring
  have hq_le_M_3k : (q : ℝ) ≤ (M : ℝ) ^ (3 * (k : ℝ)) := by
    have hM3k_ge : (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5) ≤ (M : ℝ) ^ (3 * (k : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((1 / 8 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) := by linarith [hP1_15_ge]
      have h2 : (1 : ℝ) ≤ ((1 / 8 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) ^ k := one_le_pow₀ h1
      have h3 : ((1 / 2 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 * k) =
          ((1 / 8 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) ^ k * (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5) := by
        rw [mul_pow, mul_pow, pow_mul, show ((1 / 2 : ℝ) ^ 3) = (1 / 8 : ℝ) by norm_num]
        rw [mul_assoc]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hP1_pos.le,
          ← Real.rpow_mul hP1_pos.le, ← Real.rpow_add hP1_pos]
        congr 1; push_cast; ring
      calc (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5)
          = 1 * (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5) := (one_mul _).symm
        _ ≤ ((1 / 8 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) ^ k * (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((1 / 2 : ℝ) * (P₁ : ℝ) ^ ((1 : ℝ) / 5)) ^ (3 * k) := h3.symm
        _ ≤ (M : ℝ) ^ (3 * k) := pow_le_pow_left₀ (by positivity) hM_ge_half _
        _ = (M : ℝ) ^ (3 * (k : ℝ)) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have h2_le_P1 : (2 : ℝ) ≤ (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 - η)) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hexp : (1 : ℝ) / 5 ≤ (k : ℝ) * ((1 : ℝ) / 5 - η) := by nlinarith
      calc (2 : ℝ) ≤ (10 : ℝ) := by norm_num
        _ ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) := hP1_15_ge
        _ ≤ (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 - η)) := Real.rpow_le_rpow_of_exponent_le hP1_ge1 hexp
    calc (q : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 + η)) := hq_le_rpow
      _ ≤ (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 - η)) * (P₁ : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 5 + η)) :=
          mul_le_mul_of_nonneg_right h2_le_P1 (by positivity)
      _ = (P₁ : ℝ) ^ ((2 : ℝ) * (k : ℝ) / 5) := by rw [← Real.rpow_add hP1_pos]; congr 1; ring
      _ ≤ (M : ℝ) ^ (3 * (k : ℝ)) := hM3k_ge
  -- Apply friable split
  have hsplit := norm_smoothWeylSum_friable_split k P₁ M R q (by omega) hq1 α
  -- Bound S1, S2, S3
  set exp_target : ℝ := 1 - 1 / (20 * (u : ℝ))
  have hexp_ge_95 : (19 : ℝ) / 20 ≤ exp_target := by
    dsimp only [exp_target]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have : 1 / (20 * (u : ℝ)) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  -- S1 ≤ P₁ ^ exp_target
  have hS1_le : (M : ℝ) ≤ (P₁ : ℝ) ^ exp_target :=
    hM_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hP1_ge1 (by linarith))
  -- S2 ≤ 2 * K_fr * P₁ ^ exp_target
  have hS2_le : ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ) ≤
      2 * K_fr * (P₁ : ℝ) ^ exp_target := by
    have hfr1 := hKfr P₁ q (by omega) hq1 hq_le_P1_3k
    have hdiv_le : ((P₁ / M : ℕ) : ℝ) ≤ 2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5) := by
      have h1 : ((P₁ / M : ℕ) : ℝ) ≤ (P₁ : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le P₁ M)
      exact h1.trans hP1M_le
    calc ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ)
        ≤ (K_fr * (P₁ : ℝ) ^ (1 / (1000 * (u : ℝ)))) * (2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5)) :=
          mul_le_mul hfr1 hdiv_le (by positivity) (by positivity)
      _ = 2 * K_fr * (P₁ : ℝ) ^ ((4 : ℝ) / 5 + 1 / (1000 * (u : ℝ))) := by
          rw [show K_fr * (P₁ : ℝ) ^ (1 / (1000 * (u : ℝ))) * (2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5)) =
            2 * K_fr * ((P₁ : ℝ) ^ ((4 : ℝ) / 5) * (P₁ : ℝ) ^ (1 / (1000 * (u : ℝ)))) by ring,
            ← Real.rpow_add hP1_pos]
      _ ≤ 2 * K_fr * (P₁ : ℝ) ^ exp_target := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hP1_ge1
          have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
          have : 1 / (1000 * (u : ℝ)) ≤ 1 / 1000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
  -- Bound S3: for each d ∈ Dset, partition by Vaughan and sum norm_vaughan_block_le
  set Dset := (qFriableSet M q).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ R)
  set ξ : ℝ := (1 / 4) * min ((q : ℝ)⁻¹) (((M : ℝ) / (P₁ : ℝ)) ^ k)
  -- Bound 2 / ξ + 8 * π * u * X^k ≤ (16 + 8 * π * u) * 2^k * (P₁^(4/5))^k
  have hq_le_2P1M : (q : ℝ) ≤ 2 * ((P₁ : ℝ) / (M : ℝ)) ^ k := by
    have hMR_le_P1M : ((M : ℝ) * (R : ℝ)) ≤ (P₁ : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      calc (M : ℝ) * (R : ℝ) * (M : ℝ)
          ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) * (P₁ : ℝ) ^ η * (P₁ : ℝ) ^ ((1 : ℝ) / 5) :=
            mul_le_mul (mul_le_mul hM_le_rpow hR_le_rpow (by positivity) (by positivity))
              hM_le_rpow (by positivity) (by positivity)
        _ = (P₁ : ℝ) ^ ((2 : ℝ) / 5 + η) := by
            rw [mul_assoc, ← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos]; congr 1; ring
        _ ≤ (P₁ : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1_ge1 (by linarith)
        _ = (P₁ : ℝ) := Real.rpow_one _
    calc (q : ℝ) ≤ ((2 * (M * R) ^ k : ℕ) : ℝ) := by exact_mod_cast hq_le
      _ = 2 * ((M : ℝ) * (R : ℝ)) ^ k := by push_cast; rfl
      _ ≤ 2 * ((P₁ : ℝ) / (M : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMR_le_P1M k) (by norm_num)
  have h2div_ξ : 2 / ξ ≤ 16 * ((P₁ : ℝ) / (M : ℝ)) ^ k := by
    have hξ_ge : (1 / 8 : ℝ) * (((P₁ : ℝ) / (M : ℝ)) ^ k)⁻¹ ≤ ξ := by
      dsimp only [ξ]
      have h1 : (1 / 2 : ℝ) * (((P₁ : ℝ) / (M : ℝ)) ^ k)⁻¹ ≤ (q : ℝ)⁻¹ := by
        rw [one_div, ← mul_inv, mul_comm]
        exact inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by linarith [hq_le_2P1M])
      have h2 : (1 / 2 : ℝ) * (((P₁ : ℝ) / (M : ℝ)) ^ k)⁻¹ ≤ ((M : ℝ) / (P₁ : ℝ)) ^ k := by
        have heq : (((P₁ : ℝ) / (M : ℝ)) ^ k)⁻¹ = ((M : ℝ) / (P₁ : ℝ)) ^ k := by
          rw [← inv_pow, inv_div]
        rw [heq]; linarith [pow_nonneg (div_nonneg hM_pos.le hP1_pos.le) k]
      have hmin := le_min h1 h2
      linarith
    have hξ_pos : 0 < ξ := lt_of_lt_of_le (by positivity) hξ_ge
    rw [div_le_iff₀ hξ_pos]
    calc (2 : ℝ) = (16 * ((P₁ : ℝ) / (M : ℝ)) ^ k) * ((1 / 8 : ℝ) * (((P₁ : ℝ) / (M : ℝ)) ^ k)⁻¹) := by
          field_simp [(pow_pos (div_pos hP1_pos hM_pos) k).ne']; ring
      _ ≤ (16 * ((P₁ : ℝ) / (M : ℝ)) ^ k) * ξ := mul_le_mul_of_nonneg_left hξ_ge (by positivity)
  have hxi_term : 2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k ≤
      ((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) * ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k := by
    have h1 : ((P₁ : ℝ) / (M : ℝ)) ^ k ≤ (2 : ℝ) ^ k * ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hP1M_le k
    have h2 : (X : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hX_le k
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16)
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * Real.pi * (u : ℝ))
    linarith [h2div_ξ, h1', h2']
  -- Bound smoothMeanValue k u X R
  have hsm_bound : smoothMeanValue k u X R ≤
      (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) *
        ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) := by
    rw [smoothMeanValue_eq_core]
    have h1 := smoothMeanValue_mono_R (k := k) (s := u) (P := X) hR_le_X2η
    have h2 := hCm X hX_ge1
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge1
    have hexp_nn : 0 ≤ (2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100 := by
      have hku_r : (k : ℝ) + 1 ≤ 2 * (u : ℝ) := by exact_mod_cast hku
      linarith
    have hX_pow : (X : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ + 1 / 100) ≤
        (X : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hX_le_pow : (X : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) ≤
        (2 * (P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) :=
      Real.rpow_le_rpow (by positivity) hX_le hexp_nn
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hX_le_pow
    calc Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue k u X R
        ≤ Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.smoothMeanValue k u X
            (Nat.floor ((X : ℝ) ^ (2 * η))) := h1
      _ ≤ C_m * (X : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ + 1 / 100) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2
      _ ≤ C_m * ((2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) *
            ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) :=
          mul_le_mul_of_nonneg_left (hX_pow.trans hX_le_pow) hCm_pos.le
      _ = (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) *
            ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) := by ring
  -- Bound (2 * k^2)^ω(q) ≤ K_om * 2^(1/(1000*k)) * P₁^(1/1000)
  have hom_bound : ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card ≤
      (K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ)))) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000) := by
    have h1 := hKom q hq1
    have h2 : (q : ℝ) ^ (1 / (1000 * (k : ℝ))) ≤
        (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000) := by
      calc (q : ℝ) ^ (1 / (1000 * (k : ℝ)))
          ≤ (2 * (P₁ : ℝ) ^ (k : ℝ)) ^ (1 / (1000 * (k : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hq_le_P1k (by positivity)
        _ = (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) * ((P₁ : ℝ) ^ (k : ℝ)) ^ (1 / (1000 * (k : ℝ))) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000) := by
            rw [← Real.rpow_mul hP1_pos.le]
            congr 2; field_simp [hk_pos.ne']
    calc ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card
        ≤ K_om * (q : ℝ) ^ (1 / (1000 * (k : ℝ))) := h1
      _ ≤ K_om * ((2 : ℝ) ^ (1 / (1000 * (k : ℝ))) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left h2 hKom_pos.le
      _ = (K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ)))) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000) := by ring
  -- Uniform bound on each (d, ϖ) block
  set exp_inner : ℝ :=
    ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) + (1 : ℝ) / 1000 +
      (4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)
  have hMR_pow : ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) ≤
      (P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) := by
    have hMR_le : (M : ℝ) * (R : ℝ) ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5 + η) := by
      calc (M : ℝ) * (R : ℝ) ≤ (P₁ : ℝ) ^ ((1 : ℝ) / 5) * (P₁ : ℝ) ^ η :=
            mul_le_mul hM_le_rpow hR_le_rpow (by positivity) (by positivity)
        _ = (P₁ : ℝ) ^ ((1 : ℝ) / 5 + η) := (Real.rpow_add hP1_pos _ _).symm
    calc ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1)
        ≤ ((P₁ : ℝ) ^ ((1 : ℝ) / 5 + η)) ^ (2 * u - 1) :=
          pow_le_pow_left₀ (by positivity) hMR_le _
      _ = (P₁ : ℝ) ^ (((2 * u - 1 : ℕ) : ℝ) * ((1 : ℝ) / 5 + η)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP1_pos.le]; congr 1; ring
      _ ≤ (P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) := by
          apply Real.rpow_le_rpow_of_exponent_le hP1_ge1
          have h2u1 : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * u)]; push_cast; rfl
          rw [h2u1]; linarith [hη_pos]
  have hprod_inner :
      ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
        (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
        (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
        smoothMeanValue k u X R ≤
      (2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) *
        ((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
        (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
        (P₁ : ℝ) ^ exp_inner := by
    have hsm_nn : 0 ≤ smoothMeanValue k u X R := by
      unfold smoothMeanValue
      exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
    have hξ_pos : 0 < ξ := by
      dsimp only [ξ]
      exact mul_pos (by norm_num) (lt_min (inv_pos.mpr (by exact_mod_cast hq1))
        (pow_pos (div_pos hM_pos hP1_pos) k))
    have hP1_45_prod :
        ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k *
          ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100) =
        (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)) := by
      rw [← Real.rpow_natCast ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) k,
        ← Real.rpow_add (Real.rpow_pos_of_pos hP1_pos _), ← Real.rpow_mul hP1_pos.le]
      congr 1; ring
    have hP1_all :
        (P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) *
          (P₁ : ℝ) ^ ((1 : ℝ) / 1000) *
          (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)) =
        (P₁ : ℝ) ^ exp_inner := by
      dsimp only [exp_inner]
      rw [← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos]
    have hstep1 :
        ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) * (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) ≤
        (2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ)))) *
          ((P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000)) := by
      have h1 := mul_le_mul hMR_pow (mul_le_mul_of_nonneg_left hom_bound (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by positivity)
      linarith
    have hstep2 :
        (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R ≤
        (((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
          (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
          (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)) := by
      have h1 := mul_le_mul hxi_term hsm_bound hsm_nn (by positivity)
      calc (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R
          ≤ (((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) * ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k) *
              ((C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) *
                ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) := h1
        _ = (((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
              (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
              (((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ k *
                ((P₁ : ℝ) ^ ((4 : ℝ) / 5)) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100)) := by ring
        _ = (((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
              (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
              (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)) := by rw [hP1_45_prod]
    have hcomb := mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
    calc ((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
            (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
            (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
            smoothMeanValue k u X R
        = (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) * (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card)) *
            ((2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) * smoothMeanValue k u X R) := by ring
      _ ≤ ((2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ)))) *
            ((P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) * (P₁ : ℝ) ^ ((1 : ℝ) / 1000))) *
            ((((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
              (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
              (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100))) := hcomb
      _ = (2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) *
            ((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
            (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
            ((P₁ : ℝ) ^ ((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) *
              (P₁ : ℝ) ^ ((1 : ℝ) / 1000) *
              (P₁ : ℝ) ^ ((4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100))) := by ring
      _ = _ := by rw [hP1_all]
  have hblock_uniform : ∀ d ∈ Dset,
      ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
        eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖ ≤
      (R : ℝ) * (1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ)))) := by
    intro d hd
    have hd_fr := mem_qFriableSet_iff.mp (Finset.mem_filter.mp hd).1
    have hMd_pos : 1 ≤ M / d := Nat.div_pos hd_fr.2.1 (by omega)
    have hX_ge_d : (P₁ / d) / (M / d + 1) ≤ X := by
      have hM_lt : M < d * (M / d + 1) := by
        have := Nat.div_add_mod M d
        have := Nat.mod_lt M (by omega : 0 < d)
        linarith [Nat.mul_add d (M / d) 1]
      calc (P₁ / d) / (M / d + 1) = P₁ / (d * (M / d + 1)) := Nat.div_div_eq_div_mul P₁ d (M / d + 1)
        _ ≤ P₁ / (M + 1) := Nat.div_le_div_left (by omega) (by omega)
        _ = X := rfl
    rw [sum_coprime_smooth_vaughan_partition (P₁ / d) (M / d) R q X hMd_pos hX_ge_d
      (fun m => eAdd (α * (((d * m : ℕ) : ℝ) ^ k)))]
    have hcard_P : (((Finset.Icc 2 R).filter Nat.Prime).card : ℝ) ≤ (R : ℝ) := by
      have hsub : (Finset.Icc 2 R).filter Nat.Prime ⊆ Finset.Icc 1 R := fun p hp => by
        have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, hp'.2⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hper_ϖ : ∀ ϖ ∈ (Finset.Icc 2 R).filter Nat.Prime,
        ‖∑ v ∈ (Finset.Ioc (M / d) ((M / d) * R)).filter
            (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M / d ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q),
          ∑ m ∈ ((smoothSet X ϖ).filter (fun m => Nat.Coprime m q)).filter (fun m => m ≤ (P₁ / d) / v),
            eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k))‖ ≤
        (1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ)))) := by
      intro ϖ hϖ
      have hϖR : ϖ ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hϖ).1).2
      have hblk := norm_vaughan_block_le (by omega) hu hku (by omega) hM_le_P1 hR_ge1
        hd_fr.1 hd_fr.2.1 hϖR hq1 hX_ge1 le_rfl hcop_aq happrox hminor
      have hlog_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
        have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX_ge1)
        linarith
      have hrpow_le :
          (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
            (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
            (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
            smoothMeanValue k u X R) ^ ((1 : ℝ) / (2 * (u : ℝ))) ≤
          C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))) := by
        have hsm_nn : 0 ≤ smoothMeanValue k u X R := by
          unfold smoothMeanValue
          exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
        have hξ_pos : 0 < ξ := by
          dsimp only [ξ]
          exact mul_pos (by norm_num) (lt_min (inv_pos.mpr (by exact_mod_cast hq1))
            (pow_pos (div_pos hM_pos hP1_pos) k))
        calc (((M : ℝ) * (R : ℝ)) ^ (2 * u - 1) *
                (2 * ((2 * k ^ 2 : ℕ) : ℝ) ^ q.primeFactors.card) *
                (2 / ξ + 8 * Real.pi * (u : ℝ) * (X : ℝ) ^ k) *
                smoothMeanValue k u X R) ^ ((1 : ℝ) / (2 * (u : ℝ)))
            ≤ ((2 * K_om * (2 : ℝ) ^ (1 / (1000 * (k : ℝ))) *
                ((16 + 8 * Real.pi * (u : ℝ)) * (2 : ℝ) ^ k) *
                (C_m * (2 : ℝ) ^ ((2 * (u : ℝ)) - (k : ℝ) + Δ_eff + 1 / 100))) *
                (P₁ : ℝ) ^ exp_inner) ^ ((1 : ℝ) / (2 * (u : ℝ))) :=
              Real.rpow_le_rpow (by positivity) hprod_inner (by positivity)
          _ = C_base * ((P₁ : ℝ) ^ exp_inner) ^ ((1 : ℝ) / (2 * (u : ℝ))) := by
              rw [Real.mul_rpow (by have := Real.pi_pos; positivity) (by positivity)]
          _ = C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))) := by
              rw [← Real.rpow_mul hP1_pos.le, mul_one_div]
      exact hblk.trans (mul_le_mul_of_nonneg_left hrpow_le hlog_nn)
    calc ‖∑ ϖ ∈ (Finset.Icc 2 R).filter Nat.Prime,
            ∑ v ∈ (Finset.Ioc (M / d) ((M / d) * R)).filter
              (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M / d ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q),
            ∑ m ∈ ((smoothSet X ϖ).filter (fun m => Nat.Coprime m q)).filter (fun m => m ≤ (P₁ / d) / v),
              eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k))‖
        ≤ ∑ ϖ ∈ (Finset.Icc 2 R).filter Nat.Prime,
            ‖∑ v ∈ (Finset.Ioc (M / d) ((M / d) * R)).filter
              (fun v => v.minFac = ϖ ∧ v / ϖ ≤ M / d ∧ (∀ p ∈ v.primeFactors, p ≤ R) ∧ Nat.Coprime v q),
            ∑ m ∈ ((smoothSet X ϖ).filter (fun m => Nat.Coprime m q)).filter (fun m => m ≤ (P₁ / d) / v),
              eAdd (α * (((d * (v * m) : ℕ) : ℝ) ^ k))‖ := norm_sum_le _ _
      _ ≤ ∑ _ϖ ∈ (Finset.Icc 2 R).filter Nat.Prime,
            ((1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) :=
          Finset.sum_le_sum hper_ϖ
      _ = (((Finset.Icc 2 R).filter Nat.Prime).card : ℝ) *
            ((1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * ((1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) :=
          mul_le_mul_of_nonneg_right hcard_P (by
            have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX_ge1)
            positivity)
      _ = (R : ℝ) * (1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ)))) := by ring
  -- Sum over d ∈ Dset and collect all P₁ exponents
  have hS3_le :
      ∑ d ∈ Dset,
        ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
          eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖ ≤
      K_fr * C_log * C_base * (P₁ : ℝ) ^ exp_target := by
    have hD_card : (Dset.card : ℝ) ≤ K_fr * (P₁ : ℝ) ^ δ_log := by
      have h1 : Dset.card ≤ (qFriableSet M q).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 := hKfr M q (by omega) hq1 hq_le_M_3k
      have hM_le_P1_r : (M : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hM_le_P1
      calc (Dset.card : ℝ) ≤ ((qFriableSet M q).card : ℝ) := by exact_mod_cast h1
        _ ≤ K_fr * (M : ℝ) ^ δ_log := h2
        _ ≤ K_fr * (P₁ : ℝ) ^ δ_log :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hM_le_P1_r hδlog_pos.le) hKfr_pos.le
    have hlog_X : 1 + Real.log (X : ℝ) ≤ C_log * (P₁ : ℝ) ^ δ_log := by
      have hX_le_P1 : (X : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast Nat.div_le_self P₁ (M + 1)
      exact (add_le_add (le_refl 1) (Real.log_le_log hX_pos hX_le_P1)).trans (hlog_bound (P₁ : ℝ) hP1_ge1)
    have hexp_final : δ_log + η + δ_log + exp_inner / (2 * (u : ℝ)) ≤ exp_target := by
      dsimp only [δ_log, exp_inner, exp_target]
      have h1 : (2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η + (1 : ℝ) / 1000 +
          (4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100) ≤
          2 * (u : ℝ) - 1 / 5 + 1 / 100 + 29 / 1000 := by
        have h2uη : 2 * (u : ℝ) * η ≤ 1 / 100 := by
          have := mul_le_mul_of_nonneg_left hη_le_u (by positivity : (0 : ℝ) ≤ 2 * (u : ℝ))
          have hsimp : 2 * (u : ℝ) * (1 / (200 * (u : ℝ))) = 1 / 100 := by field_simp [hu_pos.ne']; ring
          linarith
        linarith [hΔeff_le]
      have hdiv : (((2 * (u : ℝ) - 1) / 5 + 2 * (u : ℝ) * η) + (1 : ℝ) / 1000 +
          (4 : ℝ) / 5 * (2 * (u : ℝ) + Δ_eff + 1 / 100)) / (2 * (u : ℝ)) ≤
          1 - (161 : ℝ) / (2000 * (u : ℝ)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (u : ℝ))]
        have hsimp : (1 - (161 : ℝ) / (2000 * (u : ℝ))) * (2 * (u : ℝ)) = 2 * (u : ℝ) - 161 / 1000 := by
          field_simp [hu_pos.ne']; ring
        linarith
      have hsum_rem : 1 / (1000 * (u : ℝ)) + η + 1 / (1000 * (u : ℝ)) ≤ 14 / (2000 * (u : ℝ)) := by
        have h2 : 1 / (1000 * (u : ℝ)) + 1 / (200 * (u : ℝ)) + 1 / (1000 * (u : ℝ)) =
            14 / (2000 * (u : ℝ)) := by
          field_simp [hu_pos.ne']; ring
        linarith [hη_le_u]
      have hcmp : 14 / (2000 * (u : ℝ)) + (1 - 161 / (2000 * (u : ℝ))) ≤ 1 - 1 / (20 * (u : ℝ)) := by
        have hdiff : (1 - 1 / (20 * (u : ℝ))) - (14 / (2000 * (u : ℝ)) + (1 - 161 / (2000 * (u : ℝ)))) =
            47 / (2000 * (u : ℝ)) := by
          field_simp [hu_pos.ne']; ring
        have : 0 ≤ 47 / (2000 * (u : ℝ)) := by positivity
        linarith
      linarith
    calc ∑ d ∈ Dset,
            ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
              eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖
        ≤ ∑ _d ∈ Dset, ((R : ℝ) * (1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) :=
          Finset.sum_le_sum hblock_uniform
      _ = (Dset.card : ℝ) * ((R : ℝ) * (1 + Real.log (X : ℝ)) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_fr * (P₁ : ℝ) ^ δ_log) *
            (((P₁ : ℝ) ^ η) * (C_log * (P₁ : ℝ) ^ δ_log) * (C_base * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ))))) := by
          apply mul_le_mul hD_card _ (by
            have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX_ge1)
            positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hR_le_rpow hlog_X (by
            have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX_ge1)
            linarith) (by positivity)
      _ = K_fr * C_log * C_base *
            ((P₁ : ℝ) ^ δ_log * (P₁ : ℝ) ^ η * (P₁ : ℝ) ^ δ_log * (P₁ : ℝ) ^ (exp_inner / (2 * (u : ℝ)))) := by ring
      _ = K_fr * C_log * C_base * (P₁ : ℝ) ^ (δ_log + η + δ_log + exp_inner / (2 * (u : ℝ))) := by
          rw [← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos, ← Real.rpow_add hP1_pos]
      _ ≤ K_fr * C_log * C_base * (P₁ : ℝ) ^ exp_target :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1_ge1 hexp_final) (by positivity)
  calc ‖smoothWeylSum k P₁ R α‖
      ≤ (M : ℝ) + ((qFriableSet P₁ q).card : ℝ) * ((P₁ / M : ℕ) : ℝ) +
          ∑ d ∈ Dset,
            ‖∑ m ∈ (smoothSet (P₁ / d) R).filter (fun m => M / d < m ∧ Nat.Coprime m q),
              eAdd (α * (((d * m : ℕ) : ℝ) ^ k))‖ := hsplit
    _ ≤ (P₁ : ℝ) ^ exp_target + 2 * K_fr * (P₁ : ℝ) ^ exp_target +
          K_fr * C_log * C_base * (P₁ : ℝ) ^ exp_target :=
        (add_le_add (add_le_add hS1_le hS2_le) hS3_le)
    _ = C * (P₁ : ℝ) ^ exp_target := by dsimp only [C]; ring

/-! ## Section 4: Wooley Minor-Arc `L^∞` Specialization -/

/-- Wooley's unconditional minor-arc `L^∞` bound for smooth Weyl sums (`k ≥ 3`):
for `c_scale * P ≤ P₁ ≤ P` and `Q ≥ P^(1/4) / 2`, on minor arcs
`‖smoothWeylSum k P₁ ⌊P₁^η⌋ α‖ ≤ C * P₁ ^ (1 - 1 / (100 * k * log k))`. -/
theorem minorArc_smoothWeylSum_bound_wooley
    {k : ℕ} (hk : 3 ≤ k) {c_scale : ℝ} (hc_pos : 0 < c_scale) (hc_le : c_scale ≤ 1) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
          ∀ (P P₁ Q : ℕ) (α : ℝ),
            P₀ ≤ P →
            c_scale * (P : ℝ) ≤ (P₁ : ℝ) → P₁ ≤ P →
            ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) →
            (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, Nat.Coprime a.natAbs q →
              (Q : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) →
            ‖smoothWeylSum k P₁ (Nat.floor ((P₁ : ℝ) ^ η)) α‖ ≤
              C * (P₁ : ℝ) ^ ((1 : ℝ) - 1 / (100 * (k : ℝ) * Real.log (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (1 : ℝ) < Real.log (k : ℝ) := one_lt_log_of_three_le hk
  set u : ℕ := Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + 5) * 3 / 4)
  have hu_ge : (k : ℝ) * (Real.log (k : ℝ) + 5) * 3 / 4 ≤ (u : ℝ) := Nat.le_ceil _
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) < (u : ℝ) := by nlinarith
    exact_mod_cast h1.le
  have hku : k + 1 ≤ 2 * u := by
    have h1 : (k : ℝ) + 1 ≤ 2 * (u : ℝ) := by nlinarith
    exact_mod_cast h1
  have hΔ_le : wooleyDeltaCk k u ≤ 1 / 40 := by
    unfold wooleyDeltaCk wooleyCk
    have hc0 : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      linarith
    have hc1 : 1 - 1 / (k : ℝ) ≤ 1 := by
      have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      linarith
    have hc_ge : (2 : ℝ) / 3 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      linarith
    have h1 := wooleyDelta_le_exp hk hc0 hc1 u
    have hexp_arg : 1 - 2 * (1 - 1 / (k : ℝ)) * (u : ℝ) / (k : ℝ) ≤ -(Real.log (k : ℝ) + 4) := by
      have hmul : (Real.log (k : ℝ) + 5) * (k : ℝ) ≤ 2 * (1 - 1 / (k : ℝ)) * (u : ℝ) := by
        calc (Real.log (k : ℝ) + 5) * (k : ℝ)
            = (4 / 3 : ℝ) * ((k : ℝ) * (Real.log (k : ℝ) + 5) * 3 / 4) := by ring
          _ ≤ (2 * (1 - 1 / (k : ℝ))) * (u : ℝ) :=
              mul_le_mul (by linarith) hu_ge (by positivity) (by positivity)
      have hdiv : Real.log (k : ℝ) + 5 ≤ 2 * (1 - 1 / (k : ℝ)) * (u : ℝ) / (k : ℝ) := by
        rwa [le_div_iff₀ hk_pos]
      linarith
    have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 40 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he4 : (40 : ℝ) ≤ Real.exp 4 := by
        have h4 : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [← h4]
        calc (40 : ℝ) ≤ (2.7 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he1.le 4
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he4
    calc wooleyDelta k (1 - 1 / (k : ℝ)) u
        ≤ (k : ℝ) * Real.exp (1 - 2 * (1 - 1 / (k : ℝ)) * (u : ℝ) / (k : ℝ)) := h1
      _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
      _ = (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * Real.exp (-4)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-4) := by
          rw [Real.exp_neg, Real.exp_log hk_pos, ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
      _ ≤ 1 / 40 := hexp4
  have hu_le : (u : ℝ) ≤ 5 * (k : ℝ) * Real.log (k : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) * (Real.log (k : ℝ) + 5) * 3 / 4 by positivity)
    nlinarith
  obtain ⟨η₁, hη₁_pos, hη₁_le, hbound⟩ :=
    minorArc_smoothWeylSum_bound_of_delta hk hu1 hku (wooley_permissible_exponent hk u) hΔ_le hc_pos hc_le
  refine ⟨η₁, hη₁_pos, hη₁_le, fun η hη_pos hη_le => ?_⟩
  obtain ⟨C, hC_pos, P₀, hP₀, hmain⟩ := hbound η hη_pos hη_le
  refine ⟨C, hC_pos, max P₀ (Nat.ceil (1 / c_scale) + 1), by omega, ?_⟩
  intro P P₁ Q α hP hP1_ge hP1_le hQ_ge hminor_α
  have hP1_ge1 : (1 : ℝ) ≤ (P₁ : ℝ) := by
    have h1 : (Nat.ceil (1 / c_scale) : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by omega) hP)
    have h2 : 1 / c_scale ≤ (P : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : 1 ≤ c_scale * (P : ℝ) := by rwa [div_le_iff₀ hc_pos, mul_comm] at h2
    linarith
  have h1 := hmain P P₁ Q α (le_trans (le_max_left _ _) hP) hP1_ge hP1_le hQ_ge hminor_α
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1_ge1 ?_) hC_pos.le)
  have hdiv : 1 / (100 * (k : ℝ) * Real.log (k : ℝ)) ≤ 1 / (20 * (u : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < 20 * u))]
    nlinarith
  linarith

/-- One-parameter corollary (`P₁ = P`, `Q = ⌊P^(1/4)⌋`) of `minorArc_smoothWeylSum_bound_wooley`. -/
theorem minorArc_smoothWeylSum_bound_wooley_self {k : ℕ} (hk : 3 ≤ k) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₁ →
        ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
          ∀ (P : ℕ) (α : ℝ),
            P₀ ≤ P →
            let Q := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 4))
            (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, Nat.Coprime a.natAbs q →
              (Q : ℝ) / (P : ℝ) ^ k < |(q : ℝ) * α - (a : ℝ)|) →
            ‖smoothWeylSum k P (Nat.floor ((P : ℝ) ^ η)) α‖ ≤
              C * (P : ℝ) ^ ((1 : ℝ) - 1 / (100 * (k : ℝ) * Real.log (k : ℝ))) := by
  obtain ⟨η₁, hη₁_pos, hη₁_le, hbound⟩ :=
    minorArc_smoothWeylSum_bound_wooley hk (c_scale := 1) (by norm_num) le_rfl
  refine ⟨η₁, hη₁_pos, hη₁_le, fun η hη_pos hη_le => ?_⟩
  obtain ⟨C, hC_pos, P₀, hP₀, hmain⟩ := hbound η hη_pos hη_le
  refine ⟨C, hC_pos, max P₀ 16, by omega, fun P α hP => ?_⟩
  intro Q hminor_α
  have hP16 : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hP)
  have hP14_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (P : ℝ) := by
      calc (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
        _ ≤ (P : ℝ) := hP16
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ_ge : ((P : ℝ) ^ ((1 : ℝ) / 4)) / 2 ≤ (Q : ℝ) := by
    have h1 := Nat.sub_one_lt_floor ((P : ℝ) ^ ((1 : ℝ) / 4))
    dsimp only [Q]; linarith
  exact hmain P P Q α (le_trans (le_max_left _ _) hP) (by simp) le_rfl hQ_ge hminor_α

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs

/-!
# Auxiliary Analytic Estimates for Chen (1978) / Wu (2004)

Provides:
1. `eulerProd_asymp_general`: Euler product asymptotic for all `1 ≤ d ≤ N` and any `α > 0`.
2. `primeCount`, `primeCount_le_asymp`, `prime_recip_strip_le`, `prime_recip_thin_strip_le`,
   `primeBand_recip_sum_bounds`: uniform PNT prime counting and thin-strip reciprocal bounds.
3. `sigma_recip_bounds` and `Theta_ge_lower`: Wu (2004) Lemma 3.3 bounds on `sigmaWeight` and `Theta`.
4. `singularFactor_le_truncated_sing`: comparison of `2 * singularFactor N 1` with its truncation at `log N`.
-/

namespace Chen1978

open Filter MeasureTheory Topology Finset
open scoped BigOperators Classical

/-! ### 1. General Euler Product Asymptotic (`1 ≤ d ≤ N`, arbitrary `α > 0`) -/

lemma card_primeFactors_ge_rpow_le_of_le {N d : ℕ} {α z : ℝ}
    (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hα : 0 < α) (hz : (N : ℝ) ^ α ≤ z) :
    (((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))).card ≤ Nat.floor (2 / α) := by
  set S : Finset ℕ := ((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ))
  have hNd_pos : 0 < N * d := Nat.mul_pos (by omega) (by omega)
  have hNd_le : (N * d : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have hnat : N * d ≤ N * N := Nat.mul_le_mul_left N hdN
    have hR : ((N * d : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
    exact hR
  have hdvd : (∏ p ∈ S, p) ∣ N * d := by
    have hsub : S ⊆ (N * d).primeFactors := Finset.filter_subset _ _
    have hprod_dvd : (∏ p ∈ S, p) ∣ ∏ p ∈ (N * d).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset S (N * d).primeFactors id hsub
    exact hprod_dvd.trans (Nat.prod_primeFactors_dvd (N * d))
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (N * d : ℝ) := by
    have hnat : (∏ p ∈ S, p) ≤ N * d := Nat.le_of_dvd hNd_pos hdvd
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hz
  have hpow_le : z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    calc z ^ S.card = ∏ _p ∈ S, z := (Finset.prod_const z).symm
      _ ≤ ∏ p ∈ S, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => hz_pos.le) (fun p hp => (Finset.mem_filter.mp hp).2)
  have hNpow : (N : ℝ) ^ (α * (S.card : ℝ)) ≤ (N : ℝ) ^ (2 : ℝ) := by
    calc (N : ℝ) ^ (α * (S.card : ℝ))
        = ((N : ℝ) ^ α) ^ (S.card : ℕ) := by
          rw [Real.rpow_mul hN_pos.le, Real.rpow_natCast]
      _ ≤ z ^ S.card := pow_le_pow_left₀ (Real.rpow_pos_of_pos hN_pos _).le hz S.card
      _ ≤ (N : ℝ) ^ (2 : ℝ) := hpow_le.trans (hprod_le.trans hNd_le)
  have hexp_le : α * (S.card : ℝ) ≤ 2 := (Real.rpow_le_rpow_left_iff hN_gt1).mp hNpow
  have hcard_le : (S.card : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hα]; linarith
  exact Nat.le_floor hcard_le

lemma tendsto_twinConst_partial_nat :
    Tendsto
      (fun n : ℕ => ∏ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 ChenCore.twinConst) := by
  let g : ℕ → ℝ := fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hhp_p : HasProd (fun p : Nat.Primes => g (p : ℕ)) ChenCore.twinConst :=
    ChenCore.multipliable_twinConst.hasProd
  have hhp_n : HasProd (fun n : ℕ => if n.Prime then g n else 1) ChenCore.twinConst :=
    (Nat.Primes.hasProd_iff_hasProd_ite g).mp hhp_p
  refine hhp_n.tendsto_prod_nat.congr fun n => ?_
  dsimp only [g]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h1 : p.Prime <;> by_cases h2 : 2 < p <;> simp [h1, h2]

private lemma tendsto_twinConst_partial_real :
    Tendsto
      (fun z : ℝ => ∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2))
      atTop (𝓝 ChenCore.twinConst) := by
  have hceil_atTop : Tendsto (fun z : ℝ => Nat.ceil z) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun z hz => by
      have h1 : (N : ℝ) ≤ (Nat.ceil z : ℝ) := hz.trans (Nat.le_ceil z)
      exact_mod_cast h1⟩
  exact tendsto_twinConst_partial_nat.comp hceil_atTop

private lemma eulerProd_chenG_ratio_eq_aux {N d : ℕ} {z : ℝ} (hNd : N * d ≠ 0) (hz : 2 < z) :
    BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) /
      (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) =
    ((∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst) *
    ((Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime, (1 - 1 / (p : ℝ))) /
        Real.exp (-Real.eulerMascheroniConstant)) *
    (∏ p ∈ ((N * d).primeFactors.filter (2 < ·)).filter (fun p : ℕ => z ≤ (p : ℝ)),
        ((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
  set Pgt2 : Finset ℕ := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p)
  set Pall : Finset ℕ := (Finset.range (Nat.ceil z)).filter Nat.Prime
  set Dgt2 : Finset ℕ := (N * d).primeFactors.filter (2 < ·)
  set Dlt : Finset ℕ := Dgt2.filter (fun p => (p : ℝ) < z)
  set Dge : Finset ℕ := Dgt2.filter (fun p => z ≤ (p : ℝ))
  have hPall_eq : Pall = insert 2 Pgt2 := by
    ext p
    simp only [Pall, Pgt2, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨hpz, hpp⟩
      rcases eq_or_lt_of_le hpp.two_le with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨hpz, hpp, hgt⟩
    · rintro (rfl | ⟨hpz, hpp, _⟩)
      · exact ⟨Nat.lt_ceil.mpr (by exact_mod_cast hz), Nat.prime_two⟩
      · exact ⟨hpz, hpp⟩
  have h2not : 2 ∉ Pgt2 := by simp [Pgt2]
  have hPall_prod : ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) =
      (1 / 2 : ℝ) * ∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)) := by
    rw [hPall_eq, Finset.prod_insert h2not]
    norm_num
  have hPgt2_split : Pgt2 = ChenCore.siftPrimes N d z ∪ Dlt := by
    ext p
    simp only [Pgt2, ChenCore.siftPrimes, Dlt, Dgt2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpz, hpp, hp2⟩
      by_cases hdvd : p ∣ N * d
      · exact Or.inr ⟨⟨⟨hpp, hdvd, hNd⟩, hp2⟩, Nat.lt_ceil.mp hpz⟩
      · exact Or.inl ⟨hpz, hpp, hp2, hdvd⟩
    · rintro (⟨hpz, hpp, hp2, _⟩ | ⟨⟨⟨hpp, _, _⟩, hp2⟩, hpz⟩)
      · exact ⟨hpz, hpp, hp2⟩
      · exact ⟨Nat.lt_ceil.mpr hpz, hpp, hp2⟩
  have hPgt2_disj : Disjoint (ChenCore.siftPrimes N d z) Dlt := by
    rw [Finset.disjoint_left]
    intro p hs hd
    have hndvd := (Finset.mem_filter.mp hs).2.2.2
    have hdvd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).2.1
    exact hndvd hdvd
  have hDgt2_split : Dgt2 = Dlt ∪ Dge := by
    ext p
    simp only [Dlt, Dge, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_ge (p : ℝ) z with hlt | hge
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hge⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hDgt2_disj : Disjoint Dlt Dge := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hfactor : ∀ p ∈ Pgt2,
      (1 - ChenCore.chenG p) = (1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 - 1 / (p : ℝ)) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hPgt2_prod : (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
      (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ Pgt2, (1 - ChenCore.chenG p) =
        ∏ p ∈ Pgt2, ((1 - 1 / ((p : ℝ) - 1) ^ 2) * (1 - 1 / (p : ℝ))) :=
      Finset.prod_congr rfl hfactor
    rw [← h1, hPgt2_split, Finset.prod_union hPgt2_disj]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hDlt_cancel : (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hDge_cancel : (∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
      (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hDge_ne : (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDge_cancel; norm_num at hDge_cancel
  have hsf_eq : ChenCore.singularFactor N d =
      ChenCore.twinConst * (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold ChenCore.singularFactor
    change ChenCore.twinConst * ∏ p ∈ Dgt2, (((p : ℝ) - 1) / ((p : ℝ) - 2)) = _
    rw [hDgt2_split, Finset.prod_union hDgt2_disj, mul_assoc]
  have htc_ne : ChenCore.twinConst ≠ 0 := ChenCore.twinConst_pos.ne'
  have hexp_ne : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  have hlogz_ne : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hDlt_inv : (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDlt_cancel; norm_num at hDlt_cancel
  have hE_eq : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) =
      (∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (2 * ∏ p ∈ Pall, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold BuchstabSwitching.eulerProd
    have hmul : (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) =
        ((∏ p ∈ Pgt2, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ Pgt2, (1 - 1 / (p : ℝ)))) *
          (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      calc ∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)
          = (∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
              ((∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1))) *
               (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2)))) := by rw [hDlt_cancel, mul_one]
        _ = ((∏ p ∈ ChenCore.siftPrimes N d z, (1 - ChenCore.chenG p)) *
              (∏ p ∈ Dlt, (((p : ℝ) - 2) / ((p : ℝ) - 1)))) *
              (∏ p ∈ Dlt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by ring
        _ = _ := by rw [hPgt2_prod]
    rw [hmul, hPall_prod]
    ring
  rw [hE_eq, hsf_eq]
  have hge_inv : (∏ p ∈ Dge, (((p : ℝ) - 2) / ((p : ℝ) - 1))) =
      (∏ p ∈ Dge, (((p : ℝ) - 1) / ((p : ℝ) - 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hDge_cancel
  rw [hge_inv]
  field_simp [htc_ne, hexp_ne, hlogz_ne, hDlt_inv, hDge_ne]

/-- Uniform ratio asymptotic for `eulerProd ChenCore.chenG (siftPrimes N d z)` over all
`1 ≤ d ≤ N` and `z ∈ [N^α, N]`. -/
theorem eulerProd_ratio_asymp_general {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ z : ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ z → z ≤ (N : ℝ) →
      |BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) /
          (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) - 1| ≤ ε := by
  set δ : ℝ := min (1 / 4) (ε / 10)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hF1_lim : Tendsto
      (fun z : ℝ => (∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
        (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst) atTop (𝓝 1) := by
    have h := tendsto_twinConst_partial_real.div_const ChenCore.twinConst
    rwa [div_self ChenCore.twinConst_pos.ne'] at h
  have hF2_lim : Tendsto
      (fun z : ℝ => (Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
        (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)) atTop (𝓝 1) := by
    have h := ChenMertens.mertens_third_asymptotic.div_const (Real.exp (-Real.eulerMascheroniConstant))
    rwa [div_self (Real.exp_pos _).ne'] at h
  rw [Metric.tendsto_atTop] at hF1_lim hF2_lim
  obtain ⟨Z₁, hZ₁⟩ := hF1_lim δ hδ
  obtain ⟨Z₂, hZ₂⟩ := hF2_lim δ hδ
  set K : ℕ := Nat.floor (2 / α)
  set Z₃ : ℝ := ((K : ℝ) + 1) / δ + 2
  set Z : ℝ := max 4 (max Z₁ (max Z₂ Z₃))
  have hZ4 : 4 ≤ Z := le_max_left _ _
  have hZpos : 0 < Z := by linarith
  set N₀ : ℕ := max 4 (Nat.ceil (Z ^ (α⁻¹)))
  refine ⟨N₀, le_max_left _ _, fun N d z hN hd1 hdN hz_lo _hz_hi => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hZ_le_z : Z ≤ z := by
    have hNge : Z ^ (α⁻¹) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Z ^ (α⁻¹)) ≤ N := (le_max_right _ _).trans hN
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    calc Z = (Z ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul hZpos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hZpos.le _) hNge hα.le
      _ ≤ z := hz_lo
  have hz4 : 4 ≤ z := hZ4.trans hZ_le_z
  have hNd_ne : N * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [eulerProd_chenG_ratio_eq_aux hNd_ne (by linarith)]
  set F1 := (∏ p ∈ (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2)) / ChenCore.twinConst
  set F2 := (Real.log z * ∏ p ∈ (Finset.range (Nat.ceil z)).filter Nat.Prime,
      (1 - 1 / (p : ℝ))) / Real.exp (-Real.eulerMascheroniConstant)
  set Dge := ((N * d).primeFactors.filter (2 < ·)).filter (fun p : ℕ => z ≤ (p : ℝ))
  set F3 := ∏ p ∈ Dge, ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hF1 : |F1 - 1| ≤ δ := by
    have := hZ₁ z (((le_max_left _ _).trans (le_max_right _ _)).trans hZ_le_z)
    rw [Real.dist_eq] at this; exact this.le
  have hF2 : |F2 - 1| ≤ δ := by
    have := hZ₂ z ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hZ_le_z)
    rw [Real.dist_eq] at this; exact this.le
  have hF3_le1 : F3 ≤ 1 := by
    calc F3 ≤ ∏ _p ∈ Dge, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            exact div_nonneg (by linarith) (by linarith)
          · have hp2 : (2 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            rw [div_le_one (by linarith)]; linarith
      _ = 1 := Finset.prod_const_one
  have hcardK : Dge.card ≤ K := by
    have hsub : Dge ⊆ ((N * d).primeFactors).filter (fun p : ℕ => z ≤ (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
    exact (Finset.card_le_card hsub).trans (card_primeFactors_ge_rpow_le_of_le hN2 hd1 hdN hα hz_lo)
  have hbase_nn : 0 ≤ 1 - 1 / (z - 1) := by
    have : 1 / (z - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase_le1 : 1 - 1 / (z - 1) ≤ 1 := by
    have : 0 ≤ 1 / (z - 1) := one_div_nonneg.mpr (by linarith)
    linarith
  have hF3_ge : (1 - 1 / (z - 1)) ^ K ≤ F3 := by
    calc (1 - 1 / (z - 1)) ^ K
        ≤ (1 - 1 / (z - 1)) ^ Dge.card := pow_le_pow_of_le_one hbase_nn hbase_le1 hcardK
      _ = ∏ _p ∈ Dge, (1 - 1 / (z - 1)) := (Finset.prod_const _).symm
      _ ≤ F3 := by
          refine Finset.prod_le_prod₀ (fun _ _ => hbase_nn) fun p hp => ?_
          have hpz : z ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
          have hp1 : 0 < (p : ℝ) - 1 := by linarith
          have heq : ((p : ℝ) - 2) / ((p : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) := by
            field_simp [hp1.ne']; ring
          rw [heq]
          have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / (z - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
  have hF3 : |F3 - 1| ≤ δ := by
    have hZ3_le : Z₃ ≤ z :=
      (le_max_right Z₂ Z₃).trans
        ((le_max_right Z₁ (max Z₂ Z₃)).trans ((le_max_right 4 (max Z₁ (max Z₂ Z₃))).trans hZ_le_z))
    have hbern := one_add_mul_le_pow (a := -(1 / (z - 1))) (by
      have : 1 / (z - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith) K
    have hbern' : 1 - (K : ℝ) / (z - 1) ≤ (1 - 1 / (z - 1)) ^ K := by
      have hl : 1 + (K : ℝ) * (-(1 / (z - 1))) = 1 - (K : ℝ) / (z - 1) := by ring
      have hr : 1 + -(1 / (z - 1)) = 1 - 1 / (z - 1) := by ring
      rwa [hl, hr] at hbern
    have hK_le : (K : ℝ) / (z - 1) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : ((K : ℝ) + 1) / δ ≤ z - 1 := by dsimp only [Z₃] at hZ3_le; linarith
      have h2 : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
      calc (K : ℝ) ≤ (K : ℝ) + 1 := h2
        _ = δ * (((K : ℝ) + 1) / δ) := by field_simp [hδ.ne']
        _ ≤ δ * (z - 1) := mul_le_mul_of_nonneg_left h1 hδ.le
    rw [abs_le]
    constructor <;> linarith
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ ≤ ε / 10 := min_le_right _ _
  have hF1b := abs_le.mp hF1
  have hF2b := abs_le.mp hF2
  have hF3b := abs_le.mp hF3
  have hprod_id : F1 * F2 * F3 - 1 =
      (F1 - 1) * F2 * F3 + (F2 - 1) * F3 + (F3 - 1) := by ring
  rw [hprod_id]
  have hF2_abs : |F2| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
  have hF3_abs : |F3| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ht1 : |(F1 - 1) * F2 * F3| ≤ (5 / 4) * δ := by
    rw [abs_mul, abs_mul]
    calc |F1 - 1| * |F2| * |F3| ≤ δ * (5 / 4) * 1 := by gcongr
      _ = (5 / 4) * δ := by ring
  have ht2 : |(F2 - 1) * F3| ≤ δ := by
    rw [abs_mul]
    calc |F2 - 1| * |F3| ≤ δ * 1 := by gcongr
      _ = δ := mul_one _
  have htri1 := abs_add_le ((F1 - 1) * F2 * F3 + (F2 - 1) * F3) (F3 - 1)
  have htri2 := abs_add_le ((F1 - 1) * F2 * F3) ((F2 - 1) * F3)
  linarith

/-- Required Theorem 1: Euler product asymptotic for all `1 ≤ d ≤ N` and any fixed exponent `α > 0`. -/
theorem eulerProd_asymp_general {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ z : ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ z → z ≤ (N : ℝ) →
      |BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) -
          2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z| ≤
        ε * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z) := by
  obtain ⟨N₀, hN₀4, hN₀⟩ := eulerProd_ratio_asymp_general hα hε
  refine ⟨N₀, hN₀4, fun N d z hN hd1 hdN hz_lo hz_hi => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hz1 : 1 < z := lt_of_lt_of_le (Real.one_lt_rpow hN_gt1 hα) hz_lo
  set M := 2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hM_pos : 0 < M :=
    div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N d))
      (Real.exp_pos _)) (Real.log_pos hz1)
  have h := hN₀ N d z hN hd1 hdN hz_lo hz_hi
  have heq : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) - M =
      (BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) / M - 1) * M := by
    field_simp [hM_pos.ne']
  rw [heq, abs_mul, abs_of_pos hM_pos]
  exact mul_le_mul_of_nonneg_right h hM_pos.le

/-! ### 2. Prime Counting, Thin Strips, and Lemma 3.3 (Wu 2004) -/

/-- Real-valued prime counting function `π(X) = #{p ≤ X : p prime}`. -/
noncomputable def primeCount (X : ℝ) : ℝ :=
  (((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).card : ℝ)

lemma primeCount_nonneg (X : ℝ) : 0 ≤ primeCount X := by
  unfold primeCount; positivity

/-- Upper asymptotic `li2 X ≤ (1 + δ) * (X / log X)` for sufficiently large real `X`. -/
lemma li2_le_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ChenCore.li2 X ≤ (1 + δ) * (X / Real.log X) := by
  set L₀ : ℝ := max 5 (2 * (1 + δ) / δ)
  set X₀ : ℝ := Real.exp L₀
  have hL0_ge5 : 5 ≤ L₀ := le_max_left _ _
  have hX0_ge4 : 4 ≤ X₀ := by
    have h1 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    have h2 : Real.exp 5 ≤ X₀ := Real.exp_le_exp.mpr hL0_ge5
    linarith
  refine ⟨X₀, hX0_ge4, fun X hX => ?_⟩
  have hXe5 : Real.exp 5 ≤ X := (Real.exp_le_exp.mpr hL0_ge5).trans hX
  have hlogX : L₀ ≤ Real.log X := by
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos L₀) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_sub2 : 0 < Real.log X - 2 := by linarith
  have hX_pos : 0 < X := by linarith
  have hli_eq : ChenCore.li2 X = ∫ t in (2 : ℝ)..X, 1 / Real.log t := by
    rw [PrimeBV.li2_eq_integral (by linarith)]
    refine intervalIntegral.integral_congr fun u _ => (one_div _).symm
  have hlt := BuchstabSwitching.offsetLogIntegral_lt_div_log_sub_two hXe5
  rw [hli_eq]
  refine hlt.le.trans ?_
  have hrat : Real.log X ≤ (1 + δ) * (Real.log X - 2) := by
    have h1 : 2 * (1 + δ) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX
    have h2 : 2 * (1 + δ) ≤ δ * Real.log X := by
      have := mul_le_mul_of_nonneg_left h1 hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    linarith
  rw [show (1 + δ) * (X / Real.log X) = ((1 + δ) * X) / Real.log X by ring,
    div_le_div_iff₀ hlogX_sub2 hlogX_pos]
  nlinarith

/-- Uniform PNT upper bound `primeCount X ≤ (1 + δ) * (X / log X)` for `X ≥ N^α`. -/
theorem primeCount_le_asymp {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ X : ℝ, (N : ℝ) ^ α ≤ X →
      primeCount X ≤ (1 + δ) * (X / Real.log X) := by
  obtain ⟨C, hC, hpnt⟩ := PrimeBV.pnt_li2_error 2 (by norm_num)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hpnt
  obtain ⟨X₂, hX₂4, hX₂⟩ := li2_le_asymp (half_pos hδ)
  set X₃ : ℝ := Real.exp (2 * C / δ + 1)
  set X₀ : ℝ := max (max X₁ X₂) X₃
  have hX0_ge4 : 4 ≤ X₀ := hX₂4.trans ((le_max_right X₁ X₂).trans (le_max_left _ _))
  have hX0_pos : 0 < X₀ := by linarith
  set N₀ : ℕ := max 4 (Nat.ceil (X₀ ^ (α⁻¹)))
  refine ⟨N₀, le_max_left _ _, fun N hN X hX => ?_⟩
  have hX0_le : X₀ ≤ X := by
    have hNge : X₀ ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc X₀ = (X₀ ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul hX0_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hX0_pos.le _) hNge hα.le
      _ ≤ X := hX
  have hX1_le : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX0_le
  have hX2_le : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX0_le
  have hX3_le : X₃ ≤ X := (le_max_right _ _).trans hX0_le
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : 2 * C / δ + 1 ≤ Real.log X := by
    calc 2 * C / δ + 1 = Real.log (Real.exp (2 * C / δ + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX3_le
  have hlogX_pos : 0 < Real.log X := by
    have : 0 < 2 * C / δ := by positivity
    linarith
  have h1 := (abs_le.mp (hX₁ X hX1_le)).2
  have h2 := hX₂ X hX2_le
  have herr : C * X * (Real.log X) ^ (-(2 : ℝ)) ≤ (δ / 2) * (X / Real.log X) := by
    rw [Real.rpow_neg hlogX_pos.le, show (Real.log X) ^ (2 : ℝ) = (Real.log X) ^ (2 : ℕ) by norm_cast,
      ← div_eq_mul_inv]
    rw [show (δ / 2) * (X / Real.log X) = ((δ / 2) * X) / Real.log X by ring,
      div_le_div_iff₀ (sq_pos_of_pos hlogX_pos) hlogX_pos]
    have hmul : C ≤ (δ / 2) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hlogX_ge (by positivity : 0 ≤ δ / 2)
      have hsimp : (δ / 2) * (2 * C / δ + 1) = C + δ / 2 := by field_simp [hδ.ne']
      linarith
    have hsq : C * X * Real.log X ≤ ((δ / 2) * Real.log X) * X * Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hX_pos.le) hlogX_pos.le
    linarith [show ((δ / 2) * Real.log X) * X * Real.log X = (δ / 2) * X * (Real.log X) ^ 2 by ring]
  change primeCount X - ChenCore.li2 X ≤ C * X * (Real.log X) ^ (-(2 : ℝ)) at h1
  linarith

lemma card_primes_Ico_le_sub {lo hi : ℝ} (hlo : 2 ≤ lo) (hle : lo ≤ hi) :
    (((Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime).card : ℝ) ≤
      primeCount hi - primeCount (lo - 1) := by
  set S := (Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime
  set A := (Finset.Icc 1 ⌊hi⌋₊).filter Nat.Prime
  set B := (Finset.Icc 1 ⌊lo - 1⌋₊).filter Nat.Prime
  have hBA : B ⊆ A := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp1, hplo⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hplo.trans (Nat.floor_mono (by linarith))⟩, hpp⟩
  have hsub : S ⊆ A \ B := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
    rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
    have hlo_p : lo ≤ (p : ℝ) := Nat.ceil_le.mp h1
    have hp_hi : (p : ℝ) < hi := Nat.lt_ceil.mp h2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hp_hi.le⟩, hpp⟩, ?_⟩
    intro hpB
    have hle_fl : p ≤ ⌊lo - 1⌋₊ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpB).1).2
    have hle_R : (p : ℝ) ≤ lo - 1 :=
      (by exact_mod_cast hle_fl : (p : ℝ) ≤ (⌊lo - 1⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    linarith
  have hcard : S.card ≤ A.card - B.card := by
    rw [← Finset.card_sdiff_of_subset hBA]
    exact Finset.card_le_card hsub
  have hBleA : B.card ≤ A.card := Finset.card_le_card hBA
  have hR : (S.card : ℝ) ≤ ((A.card - B.card : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub hBleA] at hR
  exact hR

lemma sub_le_card_primes_Ico {lo hi : ℝ} (_hlo : 1 ≤ lo) (hhi : 1 ≤ hi) :
    primeCount (hi - 1) - primeCount lo ≤
      (((Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime).card : ℝ) := by
  set S := (Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime
  set A := (Finset.Icc 1 ⌊hi - 1⌋₊).filter Nat.Prime
  set B := (Finset.Icc 1 ⌊lo⌋₊).filter Nat.Prime
  have hsub : A \ B ⊆ S := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpnotB⟩
    rcases Finset.mem_filter.mp hpA with ⟨hI, hpp⟩
    rcases Finset.mem_Icc.mp hI with ⟨hp1, hphi⟩
    have hp_lt_hi : (p : ℝ) < hi := by
      have h1 : (p : ℝ) ≤ hi - 1 :=
        (by exact_mod_cast hphi : (p : ℝ) ≤ (⌊hi - 1⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
      linarith
    have hlo_le_p : lo ≤ (p : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hfl : p ≤ ⌊lo⌋₊ := Nat.le_floor hlt.le
      exact hpnotB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hfl⟩, hpp⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo_le_p, Nat.lt_ceil.mpr hp_lt_hi⟩, hpp⟩
  have hcard1 : A.card ≤ (A \ B).card + B.card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hcard2 : (A \ B).card ≤ S.card := Finset.card_le_card hsub
  have hR : (A.card : ℝ) ≤ (S.card : ℝ) + (B.card : ℝ) := by exact_mod_cast (hcard1.trans (Nat.add_le_add_right hcard2 _))
  change (A.card : ℝ) - (B.card : ℝ) ≤ (S.card : ℝ)
  linarith

/-- General PNT upper bound on prime reciprocal sums over any interval `[lo, hi) ⊆ [N^α, N]`. -/
theorem prime_recip_strip_le {α A : ℝ} (hα : 0 < α) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ lo hi : ℝ,
        (N : ℝ) ^ α ≤ lo → lo ≤ hi → hi ≤ (N : ℝ) →
        ∑ p ∈ (Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          C * ((hi - lo) / (lo * Real.log (N : ℝ)) + (hi / lo) * (Real.log (N : ℝ)) ^ (-A)) := by
  obtain ⟨Cp, hCp, hpnt⟩ := PrimeBV.pnt_li2_error A hA
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hpnt
  set Knat : ℕ := Nat.ceil A
  obtain ⟨Nlog, hNlog4, hNlog⟩ :=
    SieveDirect.exists_nat_log_pow_le_rpow (c := 1) (α := α) zero_lt_one hα Knat
  set X₀ : ℝ := max 4 (X₁ + 1)
  have hX0_pos : 0 < X₀ := by linarith [le_max_left 4 (X₁ + 1)]
  set N₁ : ℕ := max 4 (Nat.ceil (X₀ ^ (α⁻¹)))
  set N₂ : ℕ := Nat.ceil ((4 : ℝ) ^ ((α / 2)⁻¹))
  set N₀ : ℕ := max Nlog (max N₁ N₂)
  set C : ℝ := max (2 / α) (2 / α + 2 * Cp * (2 / α) ^ A)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, N₀, le_trans hNlog4 (le_max_left _ _), fun N hN lo hi hlo hle hhi => ?_⟩
  have hN4 : 4 ≤ N := hNlog4.trans ((le_max_left _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNgt1
  have hX0_le : X₀ ≤ lo := by
    have hNge : X₀ ^ (α⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    calc X₀ = (X₀ ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul hX0_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hX0_pos.le _) hNge hα.le
      _ ≤ lo := hlo
  have hlo4 : 4 ≤ lo := (le_max_left _ _).trans hX0_le
  have hlo_sub1_geX1 : X₁ ≤ lo - 1 := by
    have := (le_max_right 4 (X₁ + 1)).trans hX0_le; linarith
  have hhi_geX1 : X₁ ≤ hi := by linarith
  have hlo_pos : 0 < lo := by linarith
  have hhi_pos : 0 < hi := by linarith
  have hNa2 : 4 ≤ (N : ℝ) ^ (α / 2) := by
    have hNge : (4 : ℝ) ^ ((α / 2)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    calc (4 : ℝ) = ((4 : ℝ) ^ ((α / 2)⁻¹)) ^ (α / 2) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hNge (by positivity)
  have hlo_sub1_ge : (N : ℝ) ^ (α / 2) ≤ lo - 1 := by
    have hpow : (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) = (N : ℝ) ^ α := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    nlinarith [Real.rpow_pos_of_pos hNpos (α / 2)]
  have hlog_lo1 : (α / 2) * Real.log (N : ℝ) ≤ Real.log (lo - 1) := by
    calc (α / 2) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (α / 2)) := (Real.log_rpow hNpos _).symm
      _ ≤ Real.log (lo - 1) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hlo_sub1_ge
  have hlog_hi : (α / 2) * Real.log (N : ℝ) ≤ Real.log hi :=
    hlog_lo1.trans (Real.log_le_log (by linarith) (by linarith))
  have hlog_lo1_pos : 0 < Real.log (lo - 1) := by
    have : 0 < (α / 2) * Real.log (N : ℝ) := by positivity
    linarith
  have hlog_hi_pos : 0 < Real.log hi := by
    have : 0 < (α / 2) * Real.log (N : ℝ) := by positivity
    linarith
  set S := (Finset.Ico (Nat.ceil lo) (Nat.ceil hi)).filter Nat.Prime
  have hsum_le_card : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) / lo := by
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S, (1 : ℝ) / lo := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpl : lo ≤ (p : ℝ) := Nat.ceil_le.mp (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le hlo_pos hpl
      _ = (S.card : ℝ) / lo := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard_le := card_primes_Ico_le_sub (by linarith : 2 ≤ lo) hle
  have hpnt_hi := (abs_le.mp (hX₁ hi hhi_geX1)).2
  have hpnt_lo := (abs_le.mp (hX₁ (lo - 1) hlo_sub1_geX1)).1
  have hli_diff : ChenCore.li2 hi - ChenCore.li2 (lo - 1) ≤ (hi - lo + 1) / Real.log (lo - 1) := by
    rw [PrimeBV.li2_eq_integral (by linarith), PrimeBV.li2_eq_integral (by linarith)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc (μ := volume) (by linarith : (2 : ℝ) ≤ lo - 1))
      ((PrimeBV.continuousOn_inv_log (by linarith : (1 : ℝ) < lo - 1)).intervalIntegrable_of_Icc (μ := volume) (by linarith : lo - 1 ≤ hi))
    have heq : (∫ u in (2 : ℝ)..hi, (Real.log u)⁻¹) - (∫ u in (2 : ℝ)..(lo - 1), (Real.log u)⁻¹) =
        ∫ u in (lo - 1)..hi, (Real.log u)⁻¹ := by linarith
    rw [heq]
    have hi_int : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume (lo - 1) hi :=
      (PrimeBV.continuousOn_inv_log (by linarith : (1 : ℝ) < lo - 1)).intervalIntegrable_of_Icc (by linarith)
    calc ∫ u in (lo - 1)..hi, (Real.log u)⁻¹
        ≤ ∫ _u in (lo - 1)..hi, (Real.log (lo - 1))⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) hi_int intervalIntegrable_const fun u hu =>
            inv_anti₀ hlog_lo1_pos (Real.log_le_log (by linarith) hu.1)
      _ = (hi - (lo - 1)) * (Real.log (lo - 1))⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (hi - lo + 1) / Real.log (lo - 1) := by rw [div_eq_mul_inv]; ring
  have hrpow_bd : ∀ X : ℝ, (α / 2) * Real.log (N : ℝ) ≤ Real.log X →
      (Real.log X) ^ (-A) ≤ (2 / α) ^ A * (Real.log (N : ℝ)) ^ (-A) := by
    intro X hXlog
    have hXlog_pos : 0 < Real.log X := by
      have : 0 < (α / 2) * Real.log (N : ℝ) := by positivity
      linarith
    rw [Real.rpow_neg hXlog_pos.le, Real.rpow_neg hlogN.le]
    have h1 : ((α / 2) * Real.log (N : ℝ)) ^ A ≤ (Real.log X) ^ A :=
      Real.rpow_le_rpow (by positivity) hXlog hA.le
    rw [Real.mul_rpow (by positivity) hlogN.le] at h1
    have h2 := inv_anti₀ (by positivity : 0 < (α / 2) ^ A * (Real.log (N : ℝ)) ^ A) h1
    rw [mul_inv, show ((α / 2) ^ A)⁻¹ = (2 / α) ^ A by
      rw [← Real.inv_rpow (by positivity), show (α / 2)⁻¹ = 2 / α by field_simp]] at h2
    exact h2
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact he.le.trans (by exact_mod_cast hN4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  have h1_div_lo : 1 / lo ≤ (hi / lo) * (Real.log (N : ℝ)) ^ (-A) := by
    have hK_ge : A ≤ (Knat : ℝ) := Nat.le_ceil A
    have hpowA : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ Knat := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogN_ge1 hK_ge
    have hNpow : (Real.log (N : ℝ)) ^ Knat ≤ (N : ℝ) ^ α := by
      simpa using hNlog N ((le_max_left _ _).trans hN)
    have hA_le_lo : (Real.log (N : ℝ)) ^ A ≤ lo := (hpowA.trans hNpow).trans hlo
    have hinv_lo : 1 / lo ≤ (Real.log (N : ℝ)) ^ (-A) := by
      rw [Real.rpow_neg hlogN.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogN A) hA_le_lo
    have h1_le_hl : 1 ≤ hi / lo := (one_le_div hlo_pos).mpr hle
    calc 1 / lo ≤ (Real.log (N : ℝ)) ^ (-A) := hinv_lo
      _ = 1 * (Real.log (N : ℝ)) ^ (-A) := (one_mul _).symm
      _ ≤ (hi / lo) * (Real.log (N : ℝ)) ^ (-A) :=
          mul_le_mul_of_nonneg_right h1_le_hl (Real.rpow_nonneg hlogN.le _)
  have hcard_bd : (S.card : ℝ) ≤
      (2 / α) * ((hi - lo) / Real.log (N : ℝ)) + (2 / α) * (1 / Real.log (N : ℝ)) +
        2 * Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A) := by
    have hmain : (hi - lo + 1) / Real.log (lo - 1) ≤
        (2 / α) * ((hi - lo) / Real.log (N : ℝ)) + (2 / α) * (1 / Real.log (N : ℝ)) := by
      have h1 : (hi - lo + 1) / Real.log (lo - 1) ≤ (hi - lo + 1) / ((α / 2) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hlog_lo1
      refine h1.trans_eq ?_
      field_simp [hα.ne', hlogN.ne']
    have herr1 : Cp * hi * (Real.log hi) ^ (-A) ≤
        Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A) := by
      have h := mul_le_mul_of_nonneg_left (hrpow_bd hi hlog_hi) (by positivity : 0 ≤ Cp * hi)
      linarith [show Cp * hi * ((2 / α) ^ A * (Real.log (N : ℝ)) ^ (-A)) =
        Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A) by ring]
    have herr2 : Cp * (lo - 1) * (Real.log (lo - 1)) ^ (-A) ≤
        Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A) := by
      have h1 : Cp * (lo - 1) ≤ Cp * hi := by nlinarith
      have h2 := mul_le_mul h1 (hrpow_bd (lo - 1) hlog_lo1) (Real.rpow_nonneg hlog_lo1_pos.le _) (by positivity)
      linarith [show Cp * hi * ((2 / α) ^ A * (Real.log (N : ℝ)) ^ (-A)) =
        Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A) by ring]
    change primeCount hi - ChenCore.li2 hi ≤ Cp * hi * (Real.log hi) ^ (-A) at hpnt_hi
    change -(Cp * (lo - 1) * (Real.log (lo - 1)) ^ (-A)) ≤ primeCount (lo - 1) - ChenCore.li2 (lo - 1) at hpnt_lo
    linarith
  have hdiv_bd : (S.card : ℝ) / lo ≤
      (2 / α) * ((hi - lo) / (lo * Real.log (N : ℝ))) +
        (2 / α + 2 * Cp * (2 / α) ^ A) * ((hi / lo) * (Real.log (N : ℝ)) ^ (-A)) := by
    have h1 := div_le_div_of_nonneg_right hcard_bd hlo_pos.le
    have hterm2 : (2 / α) * (1 / Real.log (N : ℝ)) / lo ≤
        (2 / α) * ((hi / lo) * (Real.log (N : ℝ)) ^ (-A)) := by
      have hinvlog : 1 / Real.log (N : ℝ) ≤ 1 := by rw [div_le_one hlogN]; exact hlogN_ge1
      have hmul : (2 / α) * (1 / Real.log (N : ℝ)) / lo ≤ (2 / α) * (1 / lo) := by
        rw [show (2 / α) * (1 / Real.log (N : ℝ)) / lo = (2 / α) * (1 / lo) * (1 / Real.log (N : ℝ)) by ring]
        exact mul_le_of_le_one_right (by positivity) hinvlog
      exact hmul.trans (mul_le_mul_of_nonneg_left h1_div_lo (by positivity))
    have hrew : ((2 / α) * ((hi - lo) / Real.log (N : ℝ)) + (2 / α) * (1 / Real.log (N : ℝ)) +
        2 * Cp * (2 / α) ^ A * hi * (Real.log (N : ℝ)) ^ (-A)) / lo =
        (2 / α) * ((hi - lo) / (lo * Real.log (N : ℝ))) + (2 / α) * (1 / Real.log (N : ℝ)) / lo +
        2 * Cp * (2 / α) ^ A * ((hi / lo) * (Real.log (N : ℝ)) ^ (-A)) := by
      ring
    rw [hrew] at h1
    linarith
  have hC1 : 2 / α ≤ C := le_max_left _ _
  have hC2 : 2 / α + 2 * Cp * (2 / α) ^ A ≤ C := le_max_right _ _
  have ht1 : (2 / α) * ((hi - lo) / (lo * Real.log (N : ℝ))) ≤
      C * ((hi - lo) / (lo * Real.log (N : ℝ))) :=
    mul_le_mul_of_nonneg_right hC1 (div_nonneg (by linarith) (by positivity))
  have ht2 : (2 / α + 2 * Cp * (2 / α) ^ A) * ((hi / lo) * (Real.log (N : ℝ)) ^ (-A)) ≤
      C * ((hi / lo) * (Real.log (N : ℝ)) ^ (-A)) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  linarith

/-- Thin-strip prime reciprocal sum upper bound on `[Y, Y * (1 + η))` with PNT exponent `A = 20`. -/
theorem prime_recip_thin_strip_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Y η : ℝ,
        (N : ℝ) ^ α ≤ Y → 0 ≤ η → Y * (1 + η) ≤ (N : ℝ) →
        ∑ p ∈ (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (1 + η)))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          C * (η / Real.log (N : ℝ) + (1 + η) * (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := by
  obtain ⟨C, hC, N₀, hN₀4, hstrip⟩ := prime_recip_strip_le hα (by norm_num : (0 : ℝ) < 20)
  refine ⟨C, hC, N₀, hN₀4, fun N hN Y η hY hη hhi => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos α) hY
  have hle : Y ≤ Y * (1 + η) := by nlinarith
  have h := hstrip N hN Y (Y * (1 + η)) hY hle hhi
  have h1 : (Y * (1 + η) - Y) / (Y * Real.log (N : ℝ)) = η / Real.log (N : ℝ) := by
    have hYne : Y ≠ 0 := hYpos.ne'
    field_simp
    ring
  have h2 : Y * (1 + η) / Y = 1 + η := by
    have hYne : Y ≠ 0 := hYpos.ne'
    field_simp
  rwa [h1, h2] at h

/-- Uniform two-sided bounds on `∑_{p ∈ primeBand N (V / Δgrid N) V} 1/p` for `V ∈ [N^α, N]`. -/
theorem primeBand_recip_sum_bounds {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ V : ℝ,
      (N : ℝ) ^ α ≤ V → V ≤ (N : ℝ) →
      (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤
          ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ) ≤ 1 := by
  obtain ⟨Cs, hCs, Ns, hNs4, hstrip⟩ := prime_recip_strip_le (half_pos hα) (by norm_num : (0 : ℝ) < 10)
  obtain ⟨Cp, hCp, hpnt⟩ := PrimeBV.pnt_li2_error 10 (by norm_num)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hpnt
  obtain ⟨Nlog1, hNlog1_4, hNlog1⟩ :=
    SieveDirect.exists_nat_log_pow_le_rpow (c := 1 / 16) (α := α) (by norm_num) hα 4
  obtain ⟨Nlog2, hNlog2_4, hNlog2⟩ :=
    SieveDirect.exists_nat_log_pow_le_rpow (c := Real.log 2 / 8) (α := α)
      (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hα 6
  set L_ub : ℝ := max (max 2 (3 * Cs)) (16 * Cp * (2 / α) ^ (10 : ℕ))
  set N_exp : ℕ := max 4 (Nat.ceil (Real.exp L_ub))
  set X_lo : ℝ := max 8 (2 * (X₁ + 2))
  have hXlo_pos : 0 < X_lo := by linarith [le_max_left 8 (2 * (X₁ + 2))]
  set N_pow1 : ℕ := Nat.ceil (X_lo ^ (α⁻¹))
  set N_pow2 : ℕ := Nat.ceil ((4 : ℝ) ^ ((α / 2)⁻¹))
  set N₀ : ℕ := max Ns (max Nlog1 (max Nlog2 (max N_exp (max N_pow1 N_pow2))))
  refine ⟨N₀, le_trans hNs4 (le_max_left _ _), fun N hN V hVlo hVhi => ?_⟩
  have hN_s : Ns ≤ N := (le_max_left _ _).trans hN
  have hN_l1 : Nlog1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_l2 : Nlog2 ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_exp : N_exp ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_p1 : N_pow1 ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hN_p2 : N_pow2 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hN4 : 4 ≤ N := hNs4.trans hN_s
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge_Lub : L_ub ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L_ub ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_exp)
    calc L_ub = Real.log (Real.exp L_ub) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := ((le_max_left 2 (3 * Cs)).trans (le_max_left _ _)).trans hlogN_ge_Lub
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hΔ_gt1 : 1 < Δgrid N := Δgrid_gt_one (by omega)
  have hΔ_pos : 0 < Δgrid N := by linarith
  have hΔ_le2 : Δgrid N ≤ 2 := by
    unfold Δgrid
    have hL4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
      exact one_le_pow₀ this
    have : 1 / (Real.log (N : ℝ)) ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL4
    linarith
  have hXlo_leV : X_lo ≤ V := by
    have h1 : X_lo ^ (α⁻¹) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_p1)
    calc X_lo = (X_lo ^ (α⁻¹)) ^ α := by
          rw [← Real.rpow_mul hXlo_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hXlo_pos.le _) h1 hα.le
      _ ≤ V := hVlo
  have hV8 : 8 ≤ V := (le_max_left _ _).trans hXlo_leV
  have hVpos : 0 < V := by linarith
  have hVΔ_ge_halfV : V / 2 ≤ V / Δgrid N :=
    div_le_div_of_nonneg_left hVpos.le hΔ_pos hΔ_le2
  have hNa2_ge4 : 4 ≤ (N : ℝ) ^ (α / 2) := by
    have h1 : (4 : ℝ) ^ ((α / 2)⁻¹) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_p2)
    calc (4 : ℝ) = ((4 : ℝ) ^ ((α / 2)⁻¹)) ^ (α / 2) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hVΔ_ge_Na2 : (N : ℝ) ^ (α / 2) ≤ V / Δgrid N := by
    have hpow : (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) = (N : ℝ) ^ α := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have h1 : (N : ℝ) ^ (α / 2) ≤ V / 2 := by nlinarith [Real.rpow_pos_of_pos hNpos (α / 2)]
    exact h1.trans hVΔ_ge_halfV
  have hVΔ_le_V : V / Δgrid N ≤ V := div_le_self hVpos.le hΔ_gt1.le
  constructor
  · -- Lower bound
    set S_all := (Finset.Ico (Nat.ceil (V / Δgrid N)) (Nat.ceil V)).filter Nat.Prime
    have hsub : S_all \ N.primeFactors ⊆ primeBand N (V / Δgrid N) V := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpnotN⟩
      rcases Finset.mem_filter.mp hpS with ⟨hI, hpp⟩
      rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
      have hplo : V / Δgrid N ≤ (p : ℝ) := Nat.ceil_le.mp h1
      have hphi : (p : ℝ) < V := Nat.lt_ceil.mp h2
      have hp_leN : p ≤ N := by exact_mod_cast (hphi.le.trans hVhi)
      have hp_gt2 : 2 < p := by
        have h4 : (4 : ℝ) ≤ V / Δgrid N := by linarith
        have : (2 : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast this
      have hpndvd : ¬ p ∣ N := fun hdvd =>
        hpnotN (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hp_leN⟩, hpp, hp_gt2, hpndvd, hplo, hphi⟩
    have hcard_ge : (S_all.card : ℝ) - (N.primeFactors.card : ℝ) ≤
        ((primeBand N (V / Δgrid N) V).card : ℝ) := by
      have h1 : S_all.card ≤ (S_all \ N.primeFactors).card + N.primeFactors.card := by
        have ha := Finset.card_sdiff_add_card_inter S_all N.primeFactors
        have hb : (S_all ∩ N.primeFactors).card ≤ N.primeFactors.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : (S_all \ N.primeFactors).card ≤ (primeBand N (V / Δgrid N) V).card :=
        Finset.card_le_card hsub
      have hR : (S_all.card : ℝ) ≤ ((primeBand N (V / Δgrid N) V).card : ℝ) + (N.primeFactors.card : ℝ) := by
        exact_mod_cast (h1.trans (Nat.add_le_add_right h2 _))
      linarith
    have hVΔ_geX1 : X₁ ≤ V / Δgrid N := by
      have h1 : 2 * (X₁ + 2) ≤ V := (le_max_right _ _).trans hXlo_leV
      linarith
    have hVsub1_geX1 : X₁ ≤ V - 1 := by
      have h1 : 2 * (X₁ + 2) ≤ V := (le_max_right _ _).trans hXlo_leV
      linarith
    have hS_lo := sub_le_card_primes_Ico (by linarith : 1 ≤ V / Δgrid N) (by linarith : 1 ≤ V)
    have hpnt1 := (abs_le.mp (hX₁ (V - 1) hVsub1_geX1)).1
    have hpnt2 := (abs_le.mp (hX₁ (V / Δgrid N) hVΔ_geX1)).2
    have hV_gap : V - V / Δgrid N = V / ((Real.log (N : ℝ)) ^ 4 + 1) := by
      unfold Δgrid
      have hL4 : (Real.log (N : ℝ)) ^ 4 ≠ 0 := by positivity
      have hL41 : (Real.log (N : ℝ)) ^ 4 + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hL4_le_V : (Real.log (N : ℝ)) ^ 4 ≤ (1 / 16) * V :=
      (hNlog1 N hN_l1).trans (mul_le_mul_of_nonneg_left hVlo (by norm_num))
    have h1_le_gap : 1 ≤ (1 / 4) * (V - V / Δgrid N) := by
      rw [hV_gap]
      have hL41 : (Real.log (N : ℝ)) ^ 4 + 1 ≤ 2 * (Real.log (N : ℝ)) ^ 4 := by
        have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
        linarith
      have hdiv : V / (2 * (Real.log (N : ℝ)) ^ 4) ≤ V / ((Real.log (N : ℝ)) ^ 4 + 1) :=
        div_le_div_of_nonneg_left hVpos.le (by positivity) hL41
      have hge8 : 8 ≤ V / (2 * (Real.log (N : ℝ)) ^ 4) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hVΔ_le_Vsub1 : V / Δgrid N ≤ V - 1 := by linarith
    have hli_lb : (3 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 ≤
        ChenCore.li2 (V - 1) - ChenCore.li2 (V / Δgrid N) := by
      rw [PrimeBV.li2_eq_integral (by linarith), PrimeBV.li2_eq_integral (by linarith)]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc (μ := volume) (by linarith : (2 : ℝ) ≤ V / Δgrid N))
        ((PrimeBV.continuousOn_inv_log (by linarith : (1 : ℝ) < V / Δgrid N)).intervalIntegrable_of_Icc (μ := volume) hVΔ_le_Vsub1)
      have heq : (∫ u in (2 : ℝ)..(V - 1), (Real.log u)⁻¹) - (∫ u in (2 : ℝ)..(V / Δgrid N), (Real.log u)⁻¹) =
          ∫ u in (V / Δgrid N)..(V - 1), (Real.log u)⁻¹ := by linarith
      rw [heq]
      have hi_int : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume (V / Δgrid N) (V - 1) :=
        (PrimeBV.continuousOn_inv_log (by linarith : (1 : ℝ) < V / Δgrid N)).intervalIntegrable_of_Icc hVΔ_le_Vsub1
      have hmono : ∫ _u in (V / Δgrid N)..(V - 1), (Real.log (N : ℝ))⁻¹ ≤
          ∫ u in (V / Δgrid N)..(V - 1), (Real.log u)⁻¹ :=
        intervalIntegral.integral_mono_on hVΔ_le_Vsub1 intervalIntegrable_const hi_int fun u hu =>
          inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2]))
      rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hmono
      refine le_trans ?_ hmono
      have hgap34 : (3 / 4) * (V - V / Δgrid N) ≤ (V - 1) - V / Δgrid N := by linarith
      have hL41 : (Real.log (N : ℝ)) ^ 4 + 1 ≤ 2 * (Real.log (N : ℝ)) ^ 4 := by
        have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
        linarith
      have hgap_lb : (3 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 4 ≤ (V - 1) - V / Δgrid N := by
        have h1 : V / (2 * (Real.log (N : ℝ)) ^ 4) ≤ V - V / Δgrid N := by
          rw [hV_gap]; exact div_le_div_of_nonneg_left hVpos.le (by positivity) hL41
        linarith [show (3 / 4 : ℝ) * (V / (2 * (Real.log (N : ℝ)) ^ 4)) =
          (3 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 4 by ring]
      have hdiv := div_le_div_of_nonneg_right hgap_lb hlogN_pos.le
      rwa [div_div, ← pow_succ] at hdiv
    have hlog_VΔ : (α / 2) * Real.log (N : ℝ) ≤ Real.log (V / Δgrid N) := by
      calc (α / 2) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ (α / 2)) := (Real.log_rpow hNpos _).symm
        _ ≤ Real.log (V / Δgrid N) := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hVΔ_ge_Na2
    have hlog_Vsub1 : (α / 2) * Real.log (N : ℝ) ≤ Real.log (V - 1) :=
      hlog_VΔ.trans (Real.log_le_log (by linarith) hVΔ_le_Vsub1)
    have hpnt_err_le : ∀ X : ℝ, (α / 2) * Real.log (N : ℝ) ≤ Real.log X → X ≤ V →
        Cp * X * (Real.log X) ^ (-(10 : ℝ)) ≤ (1 / 16 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 := by
      intro X hXlog hXV
      have hXlog_pos : 0 < Real.log X := by
        have : 0 < (α / 2) * Real.log (N : ℝ) := by positivity
        linarith
      have h1 : (Real.log X) ^ (-(10 : ℝ)) ≤ (2 / α) ^ (10 : ℕ) / (Real.log (N : ℝ)) ^ 10 := by
        rw [Real.rpow_neg hXlog_pos.le,
          show (Real.log X) ^ (10 : ℝ) = (Real.log X) ^ (10 : ℕ) by norm_cast]
        have hpow : ((α / 2) * Real.log (N : ℝ)) ^ (10 : ℕ) ≤ (Real.log X) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hXlog 10
        have hinv := inv_anti₀ (by positivity : 0 < ((α / 2) * Real.log (N : ℝ)) ^ 10) hpow
        refine hinv.trans_eq ?_
        rw [mul_pow, mul_inv, show ((α / 2) ^ (10 : ℕ))⁻¹ = (2 / α) ^ (10 : ℕ) by
          rw [← inv_pow, show (α / 2)⁻¹ = 2 / α by field_simp], ← div_eq_mul_inv]
      have hL5 : 16 * Cp * (2 / α) ^ (10 : ℕ) ≤ (Real.log (N : ℝ)) ^ 5 := by
        have hge : 16 * Cp * (2 / α) ^ (10 : ℕ) ≤ Real.log (N : ℝ) :=
          (le_max_right _ _).trans hlogN_ge_Lub
        have hpow5 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
          have h1L : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
          calc Real.log (N : ℝ) = Real.log (N : ℝ) * 1 := (mul_one _).symm
            _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left h1L hlogN_pos.le
            _ = (Real.log (N : ℝ)) ^ 5 := by ring
        exact hge.trans hpow5
      have hmul1 : Cp * X * (Real.log X) ^ (-(10 : ℝ)) ≤
          Cp * V * ((2 / α) ^ (10 : ℕ) / (Real.log (N : ℝ)) ^ 10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXV hCp.le) h1 (Real.rpow_nonneg hXlog_pos.le _) (by positivity)
      refine hmul1.trans ?_
      rw [show Cp * V * ((2 / α) ^ (10 : ℕ) / (Real.log (N : ℝ)) ^ 10) =
          (Cp * (2 / α) ^ (10 : ℕ) * V) / (Real.log (N : ℝ)) ^ 10 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hL10 : (Real.log (N : ℝ)) ^ 10 = (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ 5 := by ring
      rw [hL10]
      have hstep := mul_le_mul_of_nonneg_right hL5 (by positivity : 0 ≤ (1 / 16 : ℝ) * V * (Real.log (N : ℝ)) ^ 5)
      linarith [show 16 * Cp * (2 / α) ^ (10 : ℕ) * ((1 / 16 : ℝ) * V * (Real.log (N : ℝ)) ^ 5) =
          Cp * (2 / α) ^ (10 : ℕ) * V * (Real.log (N : ℝ)) ^ 5 by ring,
        show (Real.log (N : ℝ)) ^ 5 * ((1 / 16 : ℝ) * V * (Real.log (N : ℝ)) ^ 5) =
          (1 / 16 : ℝ) * V * ((Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ 5) by ring]
    have herrA := hpnt_err_le (V - 1) hlog_Vsub1 (by linarith)
    have herrB := hpnt_err_le (V / Δgrid N) hlog_VΔ hVΔ_le_V
    have hpf_le : (N.primeFactors.card : ℝ) ≤ (1 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 := by
      have h1 : (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        (by exact_mod_cast SieveDirect.primeFactors_card_le_log2 (by omega) :
          (N.primeFactors.card : ℝ) ≤ (Nat.log 2 N : ℝ)).trans
          (SieveDirect.nat_log2_le_real_log_div (by omega))
      have h2 := hNlog2 N hN_l2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine h1.trans ?_
      rw [div_le_div_iff₀ hlog2_pos (by positivity)]
      have hL6 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 6 := by ring
      rw [hL6]
      calc (Real.log (N : ℝ)) ^ 6 ≤ Real.log 2 / 8 * (N : ℝ) ^ α := h2
        _ ≤ Real.log 2 / 8 * V := mul_le_mul_of_nonneg_left hVlo (by positivity)
        _ = (1 / 8 : ℝ) * V * Real.log 2 := by ring
    change -(Cp * (V - 1) * (Real.log (V - 1)) ^ (-(10 : ℝ))) ≤
      primeCount (V - 1) - ChenCore.li2 (V - 1) at hpnt1
    change primeCount (V / Δgrid N) - ChenCore.li2 (V / Δgrid N) ≤
      Cp * (V / Δgrid N) * (Real.log (V / Δgrid N)) ^ (-(10 : ℝ)) at hpnt2
    change primeCount (V - 1) - primeCount (V / Δgrid N) ≤ (S_all.card : ℝ) at hS_lo
    have hcard_lb : (1 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 ≤
        ((primeBand N (V / Δgrid N) V).card : ℝ) := by
      linarith [show (3 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 -
          (1 / 16 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 -
          (1 / 16 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 -
          (1 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 =
          (1 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5 by ring]
    have hsum_ge : ((primeBand N (V / Δgrid N) V).card : ℝ) / V ≤
        ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ) := by
      calc ((primeBand N (V / Δgrid N) V).card : ℝ) / V
          = ∑ _p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / V := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpp := (Finset.mem_filter.mp hp).2.1
            have hphi := (Finset.mem_filter.mp hp).2.2.2.2.2
            exact one_div_le_one_div_of_le (by exact_mod_cast hpp.pos) hphi.le
    refine le_trans ?_ hsum_ge
    rw [show (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ 5 = ((1 / 8 : ℝ) * V / (Real.log (N : ℝ)) ^ 5) / V by
      field_simp [hVpos.ne']]
    exact div_le_div_of_nonneg_right hcard_lb hVpos.le
  · -- Upper bound
    have hsub : primeBand N (V / Δgrid N) V ⊆
        (Finset.Ico (Nat.ceil (V / Δgrid N)) (Nat.ceil V)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hpp, _, _, hplo, hphi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hplo, Nat.lt_ceil.mpr hphi⟩, hpp⟩
    have h1 : ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ico (Nat.ceil (V / Δgrid N)) (Nat.ceil V)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 := hstrip N hN_s (V / Δgrid N) V hVΔ_ge_Na2 hVΔ_le_V hVhi
    have hterm1 : (V - V / Δgrid N) / ((V / Δgrid N) * Real.log (N : ℝ)) =
        1 / (Real.log (N : ℝ)) ^ 5 := by
      unfold Δgrid
      have hVne : V ≠ 0 := hVpos.ne'
      have hLne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
      have hL41 : (Real.log (N : ℝ)) ^ 4 + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hterm2 : V / (V / Δgrid N) = Δgrid N := by
      field_simp [hVpos.ne', hΔ_pos.ne']
    rw [hterm1, hterm2] at h2
    have hL5_ge : 3 * Cs ≤ (Real.log (N : ℝ)) ^ 5 := by
      have hge : 3 * Cs ≤ Real.log (N : ℝ) :=
        ((le_max_right 2 (3 * Cs)).trans (le_max_left _ _)).trans hlogN_ge_Lub
      have hpow5 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
        have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith [show (Real.log (N : ℝ)) ^ 5 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 4 by ring]
      exact hge.trans hpow5
    have hL10_le : (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤ 1 / (Real.log (N : ℝ)) ^ 5 := by
      rw [Real.rpow_neg hlogN_pos.le, ← one_div,
        show (Real.log (N : ℝ)) ^ (10 : ℝ) = (Real.log (N : ℝ)) ^ (10 : ℕ) by norm_cast]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := one_le_pow₀ (by linarith)
      nlinarith [show (Real.log (N : ℝ)) ^ 10 = (Real.log (N : ℝ)) ^ 5 * (Real.log (N : ℝ)) ^ 5 by ring]
    have hcomb : Cs * (1 / (Real.log (N : ℝ)) ^ 5 + Δgrid N * (Real.log (N : ℝ)) ^ (-(10 : ℝ))) ≤ 1 := by
      have hle3 : 1 / (Real.log (N : ℝ)) ^ 5 + Δgrid N * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤
          3 / (Real.log (N : ℝ)) ^ 5 := by
        have hm : Δgrid N * (Real.log (N : ℝ)) ^ (-(10 : ℝ)) ≤ 2 * (1 / (Real.log (N : ℝ)) ^ 5) :=
          mul_le_mul hΔ_le2 hL10_le (Real.rpow_nonneg hlogN_pos.le _) (by norm_num)
        linarith [show 1 / (Real.log (N : ℝ)) ^ 5 + 2 * (1 / (Real.log (N : ℝ)) ^ 5) =
          3 / (Real.log (N : ℝ)) ^ 5 by ring]
      calc Cs * (1 / (Real.log (N : ℝ)) ^ 5 + Δgrid N * (Real.log (N : ℝ)) ^ (-(10 : ℝ)))
          ≤ Cs * (3 / (Real.log (N : ℝ)) ^ 5) := mul_le_mul_of_nonneg_left hle3 hCs.le
        _ = (3 * Cs) / (Real.log (N : ℝ)) ^ 5 := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hL5_ge
    exact h1.trans (h2.trans hcomb)

/-- Product factorization of `∑ d ∈ Icc 1 N, sigmaWeight N Vs d / d`. -/
lemma sigmaWeight_recip_sum_eq_prod {N : ℕ} (hN : 2 ≤ N) :
    ∀ Vs : List ℝ, (∀ V ∈ Vs, 1 ≤ V) → Vs.prod ≤ (N : ℝ) →
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d / (d : ℝ) =
        (Vs.map (fun V => ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ))).prod
  | [], _, _ => by
      simp only [List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single 1]
      · simp [sigmaWeight]
      · intro d _ hd1; simp [sigmaWeight, hd1]
      · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
  | V :: rest, hV1, hprod => by
      have hVge1 : 1 ≤ V := hV1 V List.mem_cons_self
      have hVpos : 0 < V := by linarith
      have hrest1 : ∀ W ∈ rest, 1 ≤ W := fun W hW => hV1 W (List.mem_cons_of_mem V hW)
      have hrest_pos : ∀ W ∈ rest, 0 < W := fun W hW => by linarith [hrest1 W hW]
      have hrest_prod_ge1 : 1 ≤ rest.prod := by
        clear hprod hV1 hVge1 hVpos hrest_pos
        induction rest with
        | nil => simp
        | cons W ws ih =>
            simp only [List.prod_cons]
            have h1 := hrest1 W List.mem_cons_self
            have h2 := ih (fun U hU => hrest1 U (List.mem_cons_of_mem W hU))
            nlinarith
      have hrest_prod_le : rest.prod ≤ (N : ℝ) := by
        rw [List.prod_cons] at hprod
        nlinarith
      have hrew_lhs : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (V :: rest) d / (d : ℝ) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (V :: rest) d * (d : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      rw [hrew_lhs, sum_sigmaWeight_cons hN hVpos hrest_pos (by simpa [List.prod_cons] using hprod) (fun d => (d : ℝ)⁻¹)]
      simp only [Nat.cast_mul, mul_inv, List.map_cons, List.prod_cons]
      have hinner : ∀ p ∈ primeBand N (V / Δgrid N) V,
          ∑ q ∈ Finset.Icc 1 N, sigmaWeight N rest q * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) =
            ((1 : ℝ) / (p : ℝ)) * ∑ q ∈ Finset.Icc 1 N, sigmaWeight N rest q / (q : ℝ) := by
        intro p _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
        sigmaWeight_recip_sum_eq_prod hN rest hrest1 hrest_prod_le]

/-- Required Theorem 2a (Wu 2004 Lemma 3.3): uniform bounds on `∑ σ(d) / d` for `spec : FactorSpec k N`. -/
theorem sigma_recip_bounds (k : ℕ) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N,
        c_lo / (Real.log (N : ℝ)) ^ (5 * k) ≤
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / (d : ℝ) ∧
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / (d : ℝ) ≤ c_hi := by
  have hα : 0 < δ₀ ^ (1 + k) := pow_pos δ₀_pos _
  obtain ⟨N₁, hN₁4, hband⟩ := primeBand_recip_sum_bounds hα
  refine ⟨(1 / 8 : ℝ) ^ k, 1, by positivity, zero_lt_one, N₁, hN₁4, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact he.le.trans (by exact_mod_cast hN4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  have hV1 : ∀ V ∈ spec.Vs, 1 ≤ V := fun V hV => (Wlevel_ge_one k hN1).trans (spec.ge_W V hV)
  have hprod_le : spec.Vs.prod ≤ (N : ℝ) := (spec.prod_le_Q hN1).trans (Qlevel_le_self hN1)
  have hV_le_N : ∀ V ∈ spec.Vs, V ≤ (N : ℝ) := by
    intro V hV
    have hle_prod : ∀ l : List ℝ, (∀ W ∈ l, 1 ≤ W) → ∀ U ∈ l, U ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons a t ih =>
          intro hall U hU
          simp only [List.prod_cons]
          have ha1 := hall a List.mem_cons_self
          have ht1 : ∀ W ∈ t, 1 ≤ W := fun W hW => hall W (List.mem_cons_of_mem a hW)
          have htprod : 1 ≤ t.prod := by
            clear ih hU hall a ha1
            induction t with
            | nil => simp
            | cons x xs ihx =>
                simp only [List.prod_cons]
                nlinarith [ht1 x List.mem_cons_self, ihx (fun W hW => ht1 W (List.mem_cons_of_mem x hW))]
          rcases List.mem_cons.mp hU with rfl | hUt
          · nlinarith
          · exact (ih ht1 U hUt).trans (by nlinarith)
    exact (hle_prod spec.Vs hV1 V hV).trans hprod_le
  rw [sigmaWeight_recip_sum_eq_prod hN2 spec.Vs hV1 hprod_le]
  set f : ℝ → ℝ := fun V => ∑ p ∈ primeBand N (V / Δgrid N) V, (1 : ℝ) / (p : ℝ)
  set loB : ℝ := (1 / 8 : ℝ) / (Real.log (N : ℝ)) ^ 5
  have hloB_pos : 0 < loB := by dsimp [loB]; positivity
  have hloB_le1 : loB ≤ 1 := by
    dsimp [loB]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := one_le_pow₀ hlogN_ge1
    linarith
  have hf_bounds : ∀ V ∈ spec.Vs, loB ≤ f V ∧ f V ≤ 1 := fun V hV =>
    hband N hN V (spec.ge_W V hV) (hV_le_N V hV)
  have hprod_bounds : ∀ l : List ℝ, (∀ V ∈ l, loB ≤ f V ∧ f V ≤ 1) →
      loB ^ l.length ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro hall
        have ha := hall a List.mem_cons_self
        have ht := ih fun W hW => hall W (List.mem_cons_of_mem a hW)
        simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
        constructor
        · exact mul_le_mul ha.1 ht.1 (pow_nonneg hloB_pos.le _) (hloB_pos.le.trans ha.1)
        · calc f a * (t.map f).prod ≤ 1 * 1 :=
                mul_le_mul ha.2 ht.2 (le_trans (pow_nonneg hloB_pos.le _) ht.1) zero_le_one
            _ = 1 := one_mul 1
  obtain ⟨hlo_len, hhi_one⟩ := hprod_bounds spec.Vs hf_bounds
  refine ⟨?_, hhi_one⟩
  calc (1 / 8 : ℝ) ^ k / (Real.log (N : ℝ)) ^ (5 * k)
      = loB ^ k := by
        symm; dsimp only [loB]; rw [div_pow, ← pow_mul]
    _ ≤ loB ^ spec.Vs.length := pow_le_pow_of_le_one hloB_pos.le hloB_le1 spec.len_le
    _ ≤ (spec.Vs.map f).prod := hlo_len

/-- Required Theorem 2b (Wu 2004 Lemma 3.3): lower bound on `Theta N spec.Vs` (hence `0 < Theta`). -/
theorem Theta_ge_lower (k : ℕ) :
    ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N,
        c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2) ≤ Theta N spec.Vs := by
  obtain ⟨c_lo, _, hc_lo, _, N₀, hN₀4, hsig⟩ := sigma_recip_bounds k
  refine ⟨c_lo, hc_lo, N₀, hN₀4, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hli_lb : (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤ ChenCore.li2 (N : ℝ) := by
    rw [PrimeBV.li2_eq_integral hNge2]
    have hi : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 (N : ℝ) :=
      (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hNge2
    have hmono : ∫ _u in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ))⁻¹ ≤
        ∫ u in (2 : ℝ)..(N : ℝ), (Real.log u)⁻¹ :=
      intervalIntegral.integral_mono_on hNge2 intervalIntegrable_const hi fun u hu =>
        inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hmono
    refine le_trans ?_ hmono
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    exact div_le_div_of_nonneg_right (by linarith) hlogN.le
  have hsum_lb : (1 / (2 * Real.log (N : ℝ))) *
        (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d / (d : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 N,
        sigmaWeight N spec.Vs d * ChenCore.singularFactor N d /
          ((d.totient : ℝ) * Real.log (dBar N d)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    by_cases hw0 : sigmaWeight N spec.Vs d = 0
    · simp [hw0]
    · have hw_nn : 0 ≤ sigmaWeight N spec.Vs d := sigmaWeight_nonneg N spec.Vs d
      have hsf : (1 / 2 : ℝ) ≤ ChenCore.singularFactor N d := ChenCore.singularFactor_ge_half N d
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have htot_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have hdBar_gt1 : 1 < dBar N d := by
        have hW : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw0
        have hW1 : 1 < Wlevel k N := by
          unfold Wlevel
          exact Real.one_lt_rpow (by linarith) (pow_pos δ₀_pos _)
        exact lt_of_lt_of_le hW1 hW
      have hlog_dBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      have hlog_dBar_le : Real.log (dBar N d) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by linarith) hdBar_leN
      have hnum : sigmaWeight N spec.Vs d * (1 / 2 : ℝ) ≤
          sigmaWeight N spec.Vs d * ChenCore.singularFactor N d :=
        mul_le_mul_of_nonneg_left hsf hw_nn
      have hden : (d.totient : ℝ) * Real.log (dBar N d) ≤ (d : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul htot_le hlog_dBar_le hlog_dBar_pos.le hdpos.le
      calc (1 / (2 * Real.log (N : ℝ))) * (sigmaWeight N spec.Vs d / (d : ℝ))
          = (sigmaWeight N spec.Vs d * (1 / 2 : ℝ)) / ((d : ℝ) * Real.log (N : ℝ)) := by ring
        _ ≤ (sigmaWeight N spec.Vs d * ChenCore.singularFactor N d) /
              ((d.totient : ℝ) * Real.log (dBar N d)) :=
            div_le_div₀ (by positivity) hnum (mul_pos htot_pos hlog_dBar_pos) hden
  have hsig_lo := (hsig N hN spec).1
  unfold Theta
  have h4li : 2 * (N : ℝ) / Real.log (N : ℝ) ≤ 4 * ChenCore.li2 (N : ℝ) := by
    linarith [show 4 * ((1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) = 2 * (N : ℝ) / Real.log (N : ℝ) by ring]
  have hmul : (2 * (N : ℝ) / Real.log (N : ℝ)) *
      ((1 / (2 * Real.log (N : ℝ))) * (c_lo / (Real.log (N : ℝ)) ^ (5 * k))) ≤
      4 * ChenCore.li2 (N : ℝ) *
        ∑ d ∈ Finset.Icc 1 N,
          sigmaWeight N spec.Vs d * ChenCore.singularFactor N d /
            ((d.totient : ℝ) * Real.log (dBar N d)) := by
    refine mul_le_mul h4li ?_ (by positivity) (mul_nonneg (by norm_num) (PrimeBV.li2_nonneg _))
    exact (mul_le_mul_of_nonneg_left hsig_lo (by positivity)).trans hsum_lb
  refine le_trans ?_ hmul
  have hpow : (Real.log (N : ℝ)) ^ (5 * k + 2) =
      (Real.log (N : ℝ)) ^ (5 * k) * (Real.log (N : ℝ)) ^ 2 := by rw [pow_add]
  rw [hpow]
  field_simp [hlogN.ne']
  ring_nf
  exact le_rfl

lemma Theta_pos_of_lower (k : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N, 0 < Theta N spec.Vs := by
  obtain ⟨c_lo, hc_lo, N₀, hN₀4, hTh⟩ := Theta_ge_lower k
  refine ⟨N₀, hN₀4, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  exact lt_of_lt_of_le (by positivity) (hTh N hN spec)

/-! ### 3. Truncated Singular Series Comparison -/

/-- Required Theorem 5: `2 * singularFactor N 1 ≤ (1 + ε) * sing` where `sing` truncates
both the twin-prime product and the divisor product at `P = max 3 ⌊log N⌋₊`. -/
theorem singularFactor_le_truncated_sing {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      2 * ChenCore.singularFactor N 1 ≤ (1 + ε) * sing := by
  set δ : ℝ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set L₀ : ℝ := max 6 (2 * Real.exp (2 / δ) + 2)
  set N₀ : ℕ := max 16 (Nat.ceil (Real.exp L₀))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  intro P sing
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : L₀ ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge6 : 6 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge
  have hP_ge3 : 3 ≤ P := le_max_left _ _
  have hP_ge_log : Real.log (N : ℝ) - 1 ≤ (P : ℝ) := by
    have h1 : (Nat.floor (Real.log (N : ℝ)) : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_max_right 3 _
    linarith [Nat.lt_floor_add_one (Real.log (N : ℝ))]
  have hP_sub1_ge : Real.log (N : ℝ) / 2 ≤ (P : ℝ) - 1 := by linarith
  have hP_ge_exp : Real.exp (2 / δ) ≤ (P : ℝ) := by
    have h1 : 2 * Real.exp (2 / δ) + 2 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlogN_ge
    have h2 : 0 < Real.exp (2 / δ) := Real.exp_pos _
    linarith
  have hlogP_ge : 2 / δ ≤ Real.log (P : ℝ) := by
    calc 2 / δ = Real.log (Real.exp (2 / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log (P : ℝ) := Real.log_le_log (Real.exp_pos _) hP_ge_exp
  have hlogP_pos : 0 < Real.log (P : ℝ) := lt_of_lt_of_le (by positivity) hlogP_ge
  have htwin_le : ChenCore.twinConst ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    refine le_of_tendsto tendsto_twinConst_partial_nat ?_
    filter_upwards [Filter.eventually_ge_atTop (P + 1)] with n hn
    have hsub : (Finset.Icc 3 P).filter Nat.Prime ⊆
        (Finset.range n).filter (fun p => p.Prime ∧ 2 < p) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp3, hpP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, by omega⟩
    rw [← Finset.prod_sdiff hsub]
    have hrest_le1 : ∏ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ 2 < p) \
        (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
      calc _ ≤ ∏ _p ∈ _, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2
              have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
              linarith
            · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
              linarith
        _ = 1 := Finset.prod_const_one
    have hkeep_nn : 0 ≤ ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    exact mul_le_of_le_one_left hkeep_nn hrest_le1
  set Dall := (N * 1).primeFactors.filter (2 < ·)
  set Dle := (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N)
  set Dgt := Dall.filter (fun p => P < p)
  have hDsplit : Dall = Dle ∪ Dgt := by
    ext p
    simp only [Dall, Dle, Dgt, mul_one, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpp, hpdvd, hN0⟩, hp2⟩
      rcases le_or_gt p P with hle | hgt
      · exact Or.inl ⟨⟨by omega, hle⟩, hpp, hpdvd⟩
      · exact Or.inr ⟨⟨⟨hpp, hpdvd, hN0⟩, hp2⟩, hgt⟩
    · rintro (⟨⟨hp3, _⟩, hpp, hpdvd⟩ | ⟨h1, _⟩)
      · exact ⟨⟨hpp, hpdvd, by omega⟩, by omega⟩
      · exact h1
  have hDdisj : Disjoint Dle Dgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hle : p ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hgt : P < p := (Finset.mem_filter.mp h2).2
    omega
  have hDgt_card : (Dgt.card : ℝ) ≤ Real.log (N : ℝ) / Real.log (P : ℝ) := by
    have hdvd : (∏ p ∈ Dgt, p) ∣ N := by
      have hsub : Dgt ⊆ N.primeFactors := by
        intro p hp
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        rwa [mul_one] at this
      exact (Finset.prod_dvd_prod_of_subset Dgt N.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd N)
    have hprod_le : (∏ p ∈ Dgt, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    have hPpow : (P : ℝ) ^ Dgt.card ≤ (N : ℝ) := by
      calc (P : ℝ) ^ Dgt.card = ∏ _p ∈ Dgt, (P : ℝ) := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ Dgt, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => by
            exact_mod_cast (Finset.mem_filter.mp hp).2.le
        _ ≤ (N : ℝ) := hprod_le
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (P : ℝ) ^ Dgt.card) hPpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlogP_pos).mpr hlog
  have hDgt_prod : ∏ p ∈ Dgt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + ε := by
    have h1 : ∏ p ∈ Dgt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
        ∏ _p ∈ Dgt, Real.exp (1 / ((P : ℝ) - 1)) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact div_nonneg (by linarith) (by linarith)
      · have hpP : (P : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have hP2 : (2 : ℝ) ≤ (P : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge3
          linarith
        have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
          field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
        rw [heq]
        have hinv : 1 / ((p : ℝ) - 2) ≤ 1 / ((P : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        exact (by linarith : 1 / ((p : ℝ) - 2) + 1 ≤ 1 / ((P : ℝ) - 1) + 1).trans (Real.add_one_le_exp _)
    rw [Finset.prod_const, ← Real.exp_nat_mul] at h1
    refine h1.trans ?_
    calc Real.exp ((Dgt.card : ℝ) * (1 / ((P : ℝ) - 1)))
        ≤ Real.exp δ := by
          refine Real.exp_le_exp.mpr ?_
          have hPsub_pos : (0 : ℝ) < (P : ℝ) - 1 := by linarith
          have hratio : Real.log (N : ℝ) / ((P : ℝ) - 1) ≤ 2 := by
            rw [div_le_iff₀ hPsub_pos]; linarith
          calc (Dgt.card : ℝ) * (1 / ((P : ℝ) - 1))
              ≤ (Real.log (N : ℝ) / Real.log (P : ℝ)) * (1 / ((P : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_right hDgt_card (by positivity)
            _ = (Real.log (N : ℝ) / ((P : ℝ) - 1)) / Real.log (P : ℝ) := by ring
            _ ≤ 2 / Real.log (P : ℝ) := div_le_div_of_nonneg_right hratio hlogP_pos.le
            _ ≤ δ := by
                rw [div_le_iff₀ hlogP_pos]
                have := mul_le_mul_of_nonneg_left hlogP_ge hδ.le
                rwa [mul_div_cancel₀ _ hδ.ne'] at this
      _ = 1 + ε := Real.exp_log (by linarith)
  have hDle_nn : 0 ≤ ∏ p ∈ Dle, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact div_nonneg (by linarith) (by linarith)
  have hsf_eq : ChenCore.singularFactor N 1 =
      ChenCore.twinConst * (∏ p ∈ Dle, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
        (∏ p ∈ Dgt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold ChenCore.singularFactor
    change ChenCore.twinConst * (∏ p ∈ Dall, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = _
    rw [hDsplit, Finset.prod_union hDdisj, mul_assoc]
  have hDgt_nn : 0 ≤ ∏ p ∈ Dgt, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact div_nonneg (by linarith) (by linarith)
  rw [hsf_eq]
  have hmul1 : ChenCore.twinConst * (∏ p ∈ Dle, (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
      (∏ p ∈ Dgt, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ≤
      (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
      (∏ p ∈ Dle, (((p : ℝ) - 1) / ((p : ℝ) - 2))) * (1 + ε) := by
    have h1 := mul_le_mul_of_nonneg_right htwin_le hDle_nn
    exact mul_le_mul h1 hDgt_prod hDgt_nn (mul_nonneg (ChenCore.twinConst_pos.le.trans htwin_le) hDle_nn)
  dsimp only [sing]
  linarith

end Chen1978

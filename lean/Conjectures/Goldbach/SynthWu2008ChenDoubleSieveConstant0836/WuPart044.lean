import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart041
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart042

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKFloorReduction

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wellFactorable_signedError_sq_le_floor_extracted_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4 * M * T z = x →
      ε ≤ ν → ν ≤ 1 / 10+ε/10 → T z = x ^ ν →
      ∀ U : Finset ℕ,
      (∀ m ∈ U, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      ∀ α c : ℕ → ℝ,
      (∀ m ∈ U, |α m| ≤ (fouvryTau i m : ℝ)) →
      SignedWellFactorable j (x ^ ((5 - 5 * ν) / 9 - ε)) c →
      let L := x ^ ((5 - 5 * ν) / 9 - ε)
      let R₀ := x ^ c2RExponent ν ε
      let S₀ := x ^ c2SExponent ν ε
      R₀ * S₀ = L ∧
        ∃ γ ζ : ℕ → ℝ,
          factorSupported R₀ γ ∧ factorSupported S₀ ζ ∧
          (∀ r, |γ r| ≤ (fouvryTau j r : ℝ)) ∧
          (∀ s, |ζ s| ≤ (fouvryTau j s : ℝ)) ∧ c = factorConvolution γ ζ ∧
          ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
            signedError U (N z) (Ioc 0 ⌊L⌋₊) α (β z) c a ^ 2 ≤
              8 * (∑ m ∈ U, α m ^ 2) *
                wMaskedFactorExtractedTruncated M (wFloorCutoff M (x ^ η)) (N z)
                  (Ioc 0 ⌊L⌋₊) (betaClean (β z) a)
                  (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
                  γ ζ a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) +
                x ^ 2 / Real.log x ^ A := by
  filter_upwards [
    wellFactorable_signedError_sq_le_five_small_extracted_kscale
      (i := i) (j := j) (A + 2) hSW hT hN hβ hCscale hε hη,
    wMaskedTruncated_ceil_sub_floor_alpha_log_payment i k (j + j) (A + 2) hη,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (3 : ℝ)]
    with x hentry hdiff hx hlog
  intro z M ν hM hscale hεν hν hpower U hU α c hα hc
  obtain ⟨hRS, γ, ζ, hγs, hζs, hγ, hζ, hec, he⟩ :=
    hentry z M ν hM hscale hεν hν hpower U
      (Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊) hU (Subset.refl _) α c hα hc
  refine ⟨hRS, γ, ζ, hγs, hζs, hγ, hζ, hec, ?_⟩
  intro a ha hax
  have hM0 : 0 < M := by linarith
  have hMx : 2 * M ≤ x := by nlinarith [hT z]
  have hTx : 2 * T z ≤ x := by nlinarith [hT z]
  have hLx : x ^ ((5 - 5 * ν) / 9 - ε) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx
        (show (5 - 5 * ν) / 9 - ε ≤ 1 by linarith)
  have hUx : U ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hU m hm).2.trans hMx)⟩
    have hp : (0 : ℝ) < m := by have := (hU m hm).1; linarith
    exact_mod_cast hp
  have hNx : N z ⊆ Ioc 0 ⌊x⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hN z n hn).2.trans hTx)⟩
    have hp : (0 : ℝ) < n := by have := (hN z n hn).1; have := hT z; linarith
    exact_mod_cast hp
  have hQx : Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊ ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.floor_mono hLx)
  have hclean : ∀ n ∈ N z, |betaClean (β z) a n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn => (abs_betaClean_le _ _ _).trans (hβ z n hn)
  have hweight : ∀ q, |factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)) q| ≤
      (fouvryTau (j + j) q : ℝ) :=
    factorConvolution_abs_le j j γ _ hγ
      (fun s => (abs_betaLowOmega_le ζ (highOmegaCutoff x) s).trans (hζ s))
  have hd := hdiff M hM0 U (N z)
    (Ioc 0 ⌊x ^ ((5 - 5 * ν) / 9 - ε)⌋₊) hUx hNx hQx α
    (betaClean (β z) a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
    hα hclean (fun q _ => hweight q) a (c2FiveSmallMask x η)
  rw [wMaskedTruncated_eq_factorExtracted_of_eq hγs hζs rfl,
    wMaskedTruncated_eq_factorExtracted_of_eq hγs hζs rfl] at hd
  have hα0 : 0 ≤ ∑ m ∈ U, α m ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hd' := (mul_le_mul_of_nonneg_left (le_abs_self _) hα0).trans hd
  have hpay : 9 * (x ^ 2 / Real.log x ^ (A + 2)) ≤ x ^ 2 / Real.log x ^ A := by
    rw [pow_add, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log x))).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
      (show 0 ≤ Real.log x ^ 2 - 9 by nlinarith)]
  have he' := he a ha hax
  nlinarith

theorem wellFactorable_signedError_sq_le_floor_key_kscale
    {ι : Type*} {κ k i j : ℕ} (A : ℕ)
    {T : ι → ℝ} {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β) (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, ∀ n ∈ N z, T z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T z)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ))
    {Cscale ε η : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ι, ∀ M ν : ℝ,
      1 ≤ M → 4 * M * T z = x →
      ε ≤ ν → ν ≤ 1 / 10+ε/10 → T z = x ^ ν →
      ∀ U : Finset ℕ,
      (∀ m ∈ U, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      ∀ α c : ℕ → ℝ,
      (∀ m ∈ U, |α m| ≤ (fouvryTau i m : ℝ)) →
      SignedWellFactorable j (x ^ ((5 - 5 * ν) / 9 - ε)) c →
      let L := x ^ ((5 - 5 * ν) / 9 - ε)
      let R₀ := x ^ c2RExponent ν ε
      let S₀ := x ^ c2SExponent ν ε
      let J := Nat.log 2 ⌈L ^ 2 / M * x ^ η⌉₊
      R₀ * S₀ = L ∧
        ∃ γ ζ : ℕ → ℝ,
          factorSupported R₀ γ ∧ factorSupported S₀ ζ ∧
          (∀ r, |γ r| ≤ (fouvryTau j r : ℝ)) ∧
          (∀ s, |ζ s| ≤ (fouvryTau j s : ℝ)) ∧ c = factorConvolution γ ζ ∧
          ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| ≤ Cscale*x →
            ∃ b ≤ J, ∃ y ∈ Set.Icc (1 / 2 : ℝ) 3,
              ∃ K ∈ wExtractedKeyBox (x ^ η),
                signedError U (N z) (Ioc 0 ⌊L⌋₊) α (β z) c a ^ 2 ≤
                  3072 * M * (∑ m ∈ U, α m ^ 2) * (J + 1 : ℕ) * (x ^ η) ^ 7 *
                    ‖wExtractedKeyExponential (wFloorCutoff M (x ^ η)) (N z)
                      (Ioc 0 ⌊L⌋₊) (betaClean (β z) a)
                      (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
                      γ ζ a (c2FiveSmallMask x η) R₀ S₀ (highOmegaCutoff x) b K (M * y)‖ +
                    x ^ 2 / Real.log x ^ A := by
  filter_upwards [wellFactorable_signedError_sq_le_floor_extracted_kscale
    (i := i) (j := j) A hSW hT hN hβ hCscale hε hη,
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro z M ν hM he hεν hν hTν U hU α c hα hc
  obtain ⟨hRS, γ, ζ, hγ, hζ, hγτ, hζτ, hcγ, ha⟩ :=
    hx z M ν hM he hεν hν hTν U hU α c hα hc
  refine ⟨hRS, γ, ζ, hγ, hζ, hγτ, hζτ, hcγ, ?_⟩
  intro a ha0 hax
  obtain ⟨b, hb, y, hy, K, hK, hk⟩ := wMaskedFactorExtractedTruncated_key_bound_of_cutoff_le
    (lt_of_lt_of_le zero_lt_one hM) (Real.rpow_nonneg (by linarith) η)
    (Real.rpow_nonneg (by linarith : 0 ≤ x) ((5 - 5 * ν) / 9 - ε))
    (wFloorCutoff M (x ^ η)) (fun q _ r _ => wFloorCutoff_le_uniformCutoff M (x ^ η) q r)
    (N z) (betaClean (β z) a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
    γ ζ a x η (x ^ c2RExponent ν ε) (x ^ c2SExponent ν ε)
    (highOmegaCutoff x) (Real.one_le_rpow hx1 hη.le)
  refine ⟨b, hb, y, hy, K, hK, (ha a ha0 hax).trans (add_le_add ?_ le_rfl)⟩
  have hb' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk)
    (show 0 ≤ 8 * (∑ m ∈ U, α m ^ 2) from by positivity)
  convert hb' using 1
  ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDirectAnalyticLosses

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem direct_variation_le {Z : ℝ} (hZ : 1 ≤ Z) :
    wAnalyticVariationConstant Z ≤
      (2048 * (6 + 2 * Real.pi)^5 * 113^5) * Z^5 := by
  unfold wAnalyticVariationConstant
  calc
    _ ≤ 2048 * (6 + 2 * Real.pi)^5 * (113*Z)^5 := by gcongr; linarith
    _ = _ := by ring

theorem direct_coordinate_bound {x L M η : ℝ}
    (hx : 2 ≤ x) (hL0 : 0 ≤ L) (hL : L ≤ x) (hM : 1 ≤ M)
    (_hη : 0 ≤ η) (hη1 : η ≤ 1)
    (N : Finset ℕ) (hN : ∀ n ∈ N, (n : ℝ) ≤ x)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    wAnalyticCoordinateBound (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊) a P R S ξ ≤
      ⌈x^(4 : ℝ)⌉₊ := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hZ : 0 ≤ x^η := Real.rpow_nonneg hx0.le η
  have hZx : x^η ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hη1
  have hxx : x ≤ x^(4 : ℝ) := by
    calc
      x = x^(1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hb : L^2/M*x^η ≤ x^(4 : ℝ) := by
    calc
      _ ≤ L^2*x^η := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hM0).mpr (le_mul_of_one_le_right (sq_nonneg L) hM)) hZ
      _ ≤ x^2*x := by gcongr
      _ = x^(3 : ℝ) := by rw [Real.rpow_ofNat]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hf := wExtractedMaxFrequency_le_of_cutoff_le hM0 hZ hL0
    (wFloorCutoff M (x^η)) (fun q _ r _ => wFloorCutoff_le_uniformCutoff M (x^η) q r)
    N a P R S ξ
  unfold wAnalyticCoordinateBound
  apply max_le (hf.trans (Nat.ceil_mono hb))
  apply max_le
  · apply Finset.sup_le
    intro q hq
    exact_mod_cast (((Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans (Nat.floor_le hL0)).trans
      (hL.trans hxx)).trans (Nat.le_ceil (x^(4 : ℝ)))
  · apply Finset.sup_le
    intro n hn
    exact_mod_cast ((hN n hn).trans hxx).trans (Nat.le_ceil (x^(4 : ℝ)))

theorem direct_dyadic_card_le {x L M η : ℝ}
    (hx : 2 ≤ x) (hL0 : 0 ≤ L) (hL : L ≤ x) (hM : 1 ≤ M)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (N : Finset ℕ) (hN : ∀ n ∈ N, 0 < n) (hNX : ∀ n ∈ N, (n : ℝ) ≤ x)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) :
    (((wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊) a P R S ξ b K).image
      wAnalyticDyadicKey).card : ℝ) ≤ (2 + 4*Real.log x/Real.log 2)^5 := by
  have hQ : ∀ q ∈ Ioc 0 ⌊L⌋₊, 0 < q := fun _ hq => (mem_Ioc.mp hq).1
  have hc := wExtractedKeyFiber_dyadic_card_le (H := wFloorCutoff M (x^η)) hN hQ a P R S ξ b K
  have hb := direct_coordinate_bound hx hL0 hL hM hη hη1 N hNX a P R S ξ
  have hn := Nat.add_le_add_right (Nat.log_mono_right (b := 2) hb) 1
  have hpow := Nat.pow_le_pow_left hn 5
  have hr : (((wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊)
      a P R S ξ b K).image wAnalyticDyadicKey).card : ℝ) ≤
      ((Nat.log 2 ⌈x^(4 : ℝ)⌉₊ + 1 : ℕ) : ℝ)^5 := by exact_mod_cast hc.trans hpow
  exact hr.trans (pow_le_pow_left₀ (by positivity)
    (log_two_ceil_rpow_bound (by linarith) (by norm_num : (0 : ℝ) ≤ 4)) 5)

theorem direct_log_cost_subpower (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      (2 + 4*Real.log x/Real.log 2)^p ≤ C*x^δ := by
  obtain ⟨B, hB, hb⟩ := betaClean_log_pow_le_const_rpow p hδ
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(6/Real.log 2)^p*B, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hlog2 : Real.log x ≤ Real.log (2*x) :=
    Real.log_le_log hx0 (by linarith)
  have hbase : 2 + 4*Real.log x/Real.log 2 ≤ (6/Real.log 2)*Real.log (2*x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ht).2
    have he : (4*Real.log x/Real.log 2)*Real.log 2 = 4*Real.log x :=
      div_mul_cancel₀ _ ht.ne'
    nlinarith
  calc
    _ ≤ ((6/Real.log 2)*Real.log (2*x))^p :=
      pow_le_pow_left₀ (by positivity [Real.log_nonneg hx1]) hbase p
    _ = (6/Real.log 2)^p * Real.log (2*x)^p := mul_pow _ _ _
    _ ≤ (6/Real.log 2)^p * (B*x^δ) := mul_le_mul_of_nonneg_left (hb x hx1) (by positivity)
    _ = _ := by ring

theorem direct_analytic_prefactor_subpower {η δ : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x L M : ℝ), 2 ≤ x → 0 ≤ L → L ≤ x → 1 ≤ M →
      ∀ (N : Finset ℕ), (∀ n ∈ N, 0 < n) → (∀ n ∈ N, (n : ℝ) ≤ x) →
      ∀ (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey),
      (Nat.log 2 ⌈L^2/M*x^η⌉₊ + 1 : ℕ) * (x^η)^7 * wAnalyticVariationConstant (x^η) *
        (((wExtractedKeyFiber (wFloorCutoff M (x^η)) N (Ioc 0 ⌊L⌋₊)
          a P R S ξ b K).image wAnalyticDyadicKey).card : ℝ) ≤ C*x^(12*η+δ) := by
  obtain ⟨B, hB, hb⟩ := direct_log_cost_subpower 6 hδ
  let V : ℝ := 2048 * (6 + 2 * Real.pi)^5 * 113^5
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨V*B, mul_pos hV hB, ?_⟩
  intro x L M hx hL0 hL hM N hN hNX a P R S ξ b K
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZ : 1 ≤ x^η := Real.one_le_rpow hx1 hη
  have hv := direct_variation_le hZ
  have hv0 := wAnalyticVariationConstant_nonneg (show 0 ≤ x^η by positivity)
  have hc := direct_dyadic_card_le hx hL0 hL hM hη hη1 N hN hNX a P R S ξ b K
  have hj : ((Nat.log 2 ⌈L^2/M*x^η⌉₊ + 1 : ℕ) : ℝ) ≤
      2+4*Real.log x/Real.log 2 := by
    apply (fullLevel_frequency_count_bound hx1 hL0 hL hM hη).trans
    gcongr
    linarith
  have hp : (x^η)^12 = x^(12*η) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  calc
    _ ≤ (2+4*Real.log x/Real.log 2)*(x^η)^7 * (V*(x^η)^5) *
        (2+4*Real.log x/Real.log 2)^5 := by gcongr
    _ = V*(x^η)^12*(2+4*Real.log x/Real.log 2)^6 := by ring
    _ ≤ V*(x^η)^12*(B*x^δ) := mul_le_mul_of_nonneg_left (hb x hx) (by positivity)
    _ = (V*B)*x^(12*η+δ) := by rw [hp, Real.rpow_add hx0]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSScalar

open scoped Classical BigOperators

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_sourceL_le_logK
    {D K C1 Θ : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    suzukiSourceL D K ≤
      (Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|) * Real.log K := by
  have _ := hΘ
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K := by
    calc
      Real.log C1 ≤ |Real.log C1| := le_abs_self _
      _ ≤ |Real.log C1| * Real.log K := by
        nlinarith [abs_nonneg (Real.log C1)]
  have hloglog2 : -Real.log (Real.log 2) ≤
      |Real.log (Real.log 2)| * Real.log K := by
    calc
      -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
      _ ≤ |Real.log (Real.log 2)| * Real.log K := by
        nlinarith [abs_nonneg (Real.log (Real.log 2))]
  unfold suzukiSourceL
  rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
  nlinarith

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_sourceSigma_le_Kbound
    {D K C1 Θ d : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) (hd : 0 < d)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    sourceSigma D d ≤
      (C1 ^ (1 / d)) *
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log (Real.log 27 / Real.log 2 + 1)|)
        * K ^ (Θ / d) * Real.log K := by
  have _ := hΘ
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hC1pow : 0 < C1 ^ (1 / d) := Real.rpow_pos_of_pos hC1 _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by
    dsimp [R]
    positivity
  have hpow : (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := by
    exact Real.rpow_le_rpow hlogD.le hsmall (by positivity : 0 ≤ 1 / d)
  have hpow' : (Real.log D) ^ (1 / d) ≤ C1 ^ (1 / d) * K ^ (Θ / d) := by
    calc
      (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := hpow
      _ = C1 ^ (1 / d) * K ^ (Θ / d) := by
        rw [Real.mul_rpow hC1.le (Real.rpow_nonneg hK0.le _),
          ← Real.rpow_mul hK0.le]
        congr 2
        field_simp [hd.ne']
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hll : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogterm :
      Real.log (Real.log (27 * D)) ≤
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K := by
    have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K := by
      calc
        Real.log C1 ≤ |Real.log C1| := le_abs_self _
        _ ≤ |Real.log C1| * Real.log K := by
          nlinarith [abs_nonneg (Real.log C1)]
    have hlogR : Real.log R ≤ |Real.log R| * Real.log K := by
      calc
        Real.log R ≤ |Real.log R| := le_abs_self _
        _ ≤ |Real.log R| * Real.log K := by
          nlinarith [abs_nonneg (Real.log R)]
    have hloglog2 : -Real.log (Real.log 2) ≤
        |Real.log (Real.log 2)| * Real.log K := by
      calc
        -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
        _ ≤ |Real.log (Real.log 2)| * Real.log K := by
          nlinarith [abs_nonneg (Real.log (Real.log 2))]
    have hbonus : 0 ≤ |Real.log (Real.log 2)| * Real.log K := by positivity
    nlinarith [hll, hloglogD]
  unfold sourceSigma
  calc
    (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) ≤
        (C1 ^ (1 / d) * K ^ (Θ / d)) *
          ((Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K) := by
      gcongr
      exact (Real.log_pos hlog27D_one).le
    _ = _ := by
      dsimp [R]
      ring

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_log_gain_of_growth_with_constant
    {D K s d C1 Θ A : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 1 < s)
    (hC1 : 0 < C1)
    (hchain : Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) *
      (Real.log s) ^ (2 * Θ))
    (hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ)) :
    s * (Real.log (Real.log (3 * K)) +
        2 * Real.log (Real.log (3 * s)) + A) ≤
      s * Real.log (1 + s ^ d / Real.log D) := by
  have _ := hC1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogK3 : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlogs3 : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs
  let B : ℝ := Real.exp A * (Real.log (3 * K) * (Real.log (3 * s)) ^ 2)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hdenBound : Real.log D * B ≤ s ^ d := by
    have hchain' := mul_le_mul_of_nonneg_right hchain hB.le
    have hpowid : s ^ d = s ^ (d - 2 * Θ) * s ^ (2 * Θ) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    rw [hpowid]
    dsimp [B] at hchain' ⊢
    have hsPow : 0 ≤ s ^ (2 * Θ) := Real.rpow_nonneg hs0.le _
    calc
      Real.log D *
          (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) ≤
          (C1 * 16 ^ Θ * s ^ (2 * Θ) * Real.log s ^ (2 * Θ)) *
            (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) := hchain'
      _ = ((Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
            (Real.log (3 * K) * Real.log (3 * s) ^ 2)) * s ^ (2 * Θ) := by ring
      _ ≤ s ^ (d - 2 * Θ) * s ^ (2 * Θ) :=
        mul_le_mul_of_nonneg_right hgrowth hsPow
  have hratio : B ≤ s ^ d / Real.log D := by
    exact (le_div_iff₀ hlogD).2 (by simpa [mul_comm] using hdenBound)
  have hBone : B ≤ 1 + s ^ d / Real.log D :=
    hratio.trans (le_add_of_nonneg_left (by norm_num))
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have hlog := Real.log_le_log hB hBone
  have hlogB : Real.log B = A + Real.log (Real.log (3 * K)) +
      2 * Real.log (Real.log (3 * s)) := by
    dsimp [B]
    rw [Real.log_mul (Real.exp_ne_zero A)
      (ne_of_gt (mul_pos hlogK3 (sq_pos_of_pos hlogs3))),
      Real.log_exp, Real.log_mul (ne_of_gt hlogK3)
        (ne_of_gt (sq_pos_of_pos hlogs3)), Real.log_pow]
    ring
  rw [hlogB] at hlog
  apply mul_le_mul_of_nonneg_left _ hs0.le
  linarith

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_log_gain_with_constant_eventually
    {d C1 Θ A : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log K ≤ 4 * Real.log s →
      Real.log D ≤ C1 * K ^ Θ →
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + A) ≤
        s * Real.log (1 + s ^ d / Real.log D) := by
  let B : ℝ := 32 * Real.exp A * C1 * (16 : ℝ) ^ Θ
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have htail := (isLittleO_log_rpow_rpow_atTop (2 * Θ + 3) hgap).bound
    (show (0 : ℝ) < 1 / (B + 1) by positivity)
  have hsqrtLarge := (isLittleO_log_rpow_rpow_atTop 3 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hS : ∀ᶠ t : ℝ in atTop,
      B * (Real.log t) ^ (2 * Θ + 3) ≤ t ^ (d - 2 * Θ) := by
    filter_upwards [htail, Filter.eventually_ge_atTop 2] with t htail' ht2
    have ht0 : 0 < t := by linarith
    have hpow : 0 ≤ t ^ (d - 2 * Θ) := Real.rpow_nonneg ht0.le _
    change |(Real.log t) ^ (2 * Θ + 3)| ≤
      1 / (B + 1) * |t ^ (d - 2 * Θ)| at htail'
    rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _),
      abs_of_nonneg hpow] at htail'
    have hscaled := mul_le_mul_of_nonneg_left htail' hBpos.le
    have hfrac : B * (1 / (B + 1)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one (add_pos_of_pos_of_nonneg hBpos zero_le_one)).2
        (le_add_of_nonneg_right zero_le_one)
    calc
      B * (Real.log t) ^ (2 * Θ + 3) ≤
          (B * (1 / (B + 1))) * t ^ (d - 2 * Θ) := by nlinarith
      _ ≤ 1 * t ^ (d - 2 * Θ) := mul_le_mul_of_nonneg_right hfrac hpow
      _ = _ := one_mul _
  rcases eventually_atTop.1 hS with ⟨S0, hS0⟩
  have hsqrtS : ∀ᶠ K : ℝ in atTop, S0 ≤ Real.sqrt K / Real.log K := by
    have hM0 : 0 ≤ max S0 4 := le_trans (by norm_num) (le_max_right S0 4)
    have hlarge :=
      (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
        (show (0 : ℝ) < 1 / (max S0 4 + 1) by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlarge]
        with K hKone hlogK1' hlarge'
    have hK0 : 0 < K := by linarith
    have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1'
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (max S0 4 + 1) * |K ^ (1 / 2 : ℝ)| at hlarge'
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hlarge'
    have hscaled := mul_le_mul_of_nonneg_left hlarge' hM0
    have hfrac : max S0 4 / (max S0 4 + 1) ≤ 1 :=
      (div_le_one (by positivity : 0 < max S0 4 + 1)).2 (by linarith)
    have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    have hmain : max S0 4 * Real.log K ≤ Real.sqrt K := by
      calc
        _ ≤ max S0 4 * (1 / (max S0 4 + 1) * Real.sqrt K) := hscaled
        _ = (max S0 4 / (max S0 4 + 1)) * Real.sqrt K := by field_simp
        _ ≤ 1 * Real.sqrt K := mul_le_mul_of_nonneg_right hfrac hsqrt0
        _ = _ := one_mul _
    apply (le_div_iff₀ hlogK).2
    exact (mul_le_mul_of_nonneg_right (le_max_left S0 4) hlogK.le).trans hmain
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      claim145_caseA_highS_log_relation_eventually, hsqrtS]
      with K hK3 hlogK1 hrel hsqrtSK
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hlogrel hsmall
  have hD1 : 1 < D := by linarith
  have hs1 : 1 < s := by linarith
  have hlog3s : Real.log (3 * s) ≤ 2 * Real.log s := by
    have hs0 : 0 < s := by linarith
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hs0)]
    have hlog3le : Real.log 3 ≤ Real.log s :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hs0 (by linarith : (3 : ℝ) ≤ s)
    linarith
  have hlog3s0 : 0 ≤ Real.log (3 * s) := (Real.log_pos (by nlinarith)).le
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : 0 < K))]
    have hlog3le : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) (by linarith : 0 < K)
        (by linarith : (3 : ℝ) ≤ K)
    linarith
  have hBbound :
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤ 32 * (Real.log s) ^ 3 := by
    have hsq : (Real.log (3 * s)) ^ 2 ≤ 4 * (Real.log s) ^ 2 := by
      have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
      have hh := (sq_le_sq₀ hlog3s0 (by positivity : 0 ≤ 2 * Real.log s)).2 hlog3s
      nlinarith
    calc
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤
          (2 * Real.log K) * (4 * (Real.log s) ^ 2) := by
        gcongr
      _ ≤ (8 * Real.log s) * (4 * (Real.log s) ^ 2) := by
        have hsq0 : 0 ≤ 4 * (Real.log s) ^ 2 := by positivity
        nlinarith
      _ = 32 * (Real.log s) ^ 3 := by ring
  have hchain := claim145_caseA_highS_power_chain hK1 hsqrt hlogrel hC1.le hΘ hsmall
  have hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ) := by
    have hfront : 0 ≤ Real.exp A * C1 * (16 : ℝ) ^ Θ * (Real.log s) ^ (2 * Θ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le hC1.le)
        (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsGrow :
        B * (Real.log s) ^ (2 * Θ + 3) ≤ s ^ (d - 2 * Θ) :=
      hS0 s (hsqrtSK.trans hsqrt)
    have hpowSplit :
        (Real.log s) ^ (2 * Θ) * (32 * (Real.log s) ^ 3) =
          32 * (Real.log s) ^ (2 * Θ + 3) := by
      calc
        _ = 32 * ((Real.log s) ^ (2 * Θ) * (Real.log s) ^ 3) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (Real.log s) 3,
            ← Real.rpow_add (Real.log_pos (by linarith : 1 < s))]
          norm_num
    calc
      (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (Real.log (3 * K) * Real.log (3 * s) ^ 2) ≤
        (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (32 * (Real.log s) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hBbound hfront
      _ = B * (Real.log s) ^ (2 * Θ + 3) := by
        dsimp [B]
        calc
          _ = (Real.exp A * C1 * 16 ^ Θ) *
              (Real.log s ^ (2 * Θ) * (32 * Real.log s ^ 3)) := by ring
          _ = _ := by rw [hpowSplit]; ring
      _ ≤ s ^ (d - 2 * Θ) := hsGrow
  exact claim145_caseA_highS_log_gain_of_growth_with_constant
    hD1 hK1 hs1 hC1 hchain hgrowth

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_exp_le_profile
    {D K s d C : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 4 ≤ s)
    (hL1 : 1 ≤ suzukiSourceL D K)
    (hsourceLarge : Real.exp 1 * suzukiSourceL D K ≤ s - 2)
    (hLprod : suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s))
    (hgain :
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + (C + 3 + Real.log 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D)) :
    Real.exp
        (suzukiSourceL D K +
          (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
      (1 + s ^ d / Real.log D) ^ s * proposition131iiLowerProfile C s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hLs : suzukiSourceL D K ≤ s := by
    have hE : 1 ≤ Real.exp 1 := (Real.one_le_exp zero_le_one)
    have hL0 : 0 ≤ suzukiSourceL D K := by linarith
    have hmul : suzukiSourceL D K ≤ Real.exp 1 * suzukiSourceL D K := by
      nlinarith [mul_le_mul_of_nonneg_right hE hL0]
    linarith
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    have hsHalf : s / 2 ≤ s - 2 := by linarith
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hlogL0 : 0 ≤ Real.log (suzukiSourceL D K) := Real.log_nonneg hL1
  have hlog3K : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlog3s : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlogL :
      Real.log (suzukiSourceL D K) ≤
        Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hL1) hLprod
    rw [Real.log_mul (ne_of_gt hlog3K) (ne_of_gt hlog3s)] at h
    exact h
  have htwoLogs : 2 * Real.log s ≤ s := by
    have hsdiv : 0 < s / 2 := by positivity
    have hlogdiv := Real.log_le_sub_one_of_pos hsdiv
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    have hlogeq : Real.log s = Real.log 2 + Real.log (s / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : s / 2 ≠ 0)]
      congr 1
      ring
    rw [hlogeq]
    nlinarith
  have hExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * (Real.log (Real.log (3 * K)) +
          Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
          s * Real.log s := by
    have hstep :
        suzukiSourceL D K +
            (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
          suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) := by
      have h1 : (s - 2) * Real.log (suzukiSourceL D K) ≤ s * Real.log (suzukiSourceL D K) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hlogL0
      have h2 : -(s - 2) * Real.log (s - 2) ≤ -(s - 2) * (Real.log s - Real.log 2) := by
        nlinarith
      nlinarith
    have hstep' :
        suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) ≤
          s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s -
            s * Real.log s := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith [hLs, htwoLogs]
    have hstep'' :
        s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s - s * Real.log s ≤
          s * (Real.log (Real.log (3 * K)) +
            Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
            s * Real.log s := by
      have hm := mul_le_mul_of_nonneg_left hlogL hs0.le
      nlinarith
    exact hstep.trans <| hstep'.trans hstep''
  have hfinalExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D) -
          s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s := by
    have := hgain
    nlinarith [hExp]
  apply Real.exp_le_exp.mpr at hfinalExp
  unfold proposition131iiLowerProfile
  calc
    _ ≤ Real.exp (s * Real.log (1 + s ^ d / Real.log D) -
        s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) := hfinalExp
    _ = _ := by
      have hlogD : 0 < Real.log D := Real.log_pos hD
      have hbase : 0 < 1 + s ^ d / Real.log D := by
        have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs0.le _
        positivity
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_front_factor_eventually_uniform_in_S
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
        s * (Real.log D) ^ (-Δ) := by
  have hd0 : 0 < d := by linarith
  let Aσ : ℝ :=
    (C1 ^ (1 / d)) *
      (Θ + |Real.log C1| + |Real.log (Real.log 2)| +
        |Real.log (Real.log 27 / Real.log 2 + 1)|)
  have hAσ : 0 ≤ Aσ := by dsimp [Aσ]; positivity
  have hpowGap : 0 < (d - 2 * Θ) / (2 * d) := by positivity
  have hdom0 := (isLittleO_log_rpow_rpow_atTop 2 hpowGap).bound
    (show (0 : ℝ) < 1 / (Aσ + 1) by positivity)
  have hdom : ∀ᶠ K : ℝ in atTop,
      Aσ * (Real.log K) ^ 2 ≤ K ^ ((d - 2 * Θ) / (2 * d)) := by
    filter_upwards [hdom0, eventually_ge_atTop (1 : ℝ)] with K hK hK1
    have hpow0 : 0 ≤ K ^ ((d - 2 * Θ) / (2 * d)) :=
      Real.rpow_nonneg (by linarith) _
    change |(Real.log K) ^ (2 : ℝ)| ≤
      1 / (Aσ + 1) * |K ^ ((d - 2 * Θ) / (2 * d))| at hK
    rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow0] at hK
    have hscaled := mul_le_mul_of_nonneg_left hK hAσ
    have hfrac : Aσ * (1 / (Aσ + 1)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one (add_pos_of_nonneg_of_pos hAσ zero_lt_one)).2
        (le_add_of_nonneg_right zero_le_one)
    calc
      Aσ * (Real.log K) ^ 2 ≤
          (Aσ * (1 / (Aσ + 1))) * K ^ ((d - 2 * Θ) / (2 * d)) := by
            nlinarith
      _ ≤ 1 * K ^ ((d - 2 * Θ) / (2 * d)) :=
        mul_le_mul_of_nonneg_right hfrac hpow0
      _ = _ := one_mul _
  let Q : ℝ := 3 * |Real.log C1| + |Real.log (Real.log 2)| + 3 * Θ + 2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hprefLog0 := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (4 * (Q + 1)) by positivity)
  have hpref0 : ∀ᶠ K : ℝ in atTop, ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Q), hprefLog0]
      with K hK3 hlogK1 hsqrtQ hsmallLog
    have hK0 : 0 < K := by linarith
    have hK1 : 1 < K := by linarith
    have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
    have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (4 * (Q + 1)) * |K ^ (1 / 2 : ℝ)| at hsmallLog
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallLog
    have hscaled := mul_le_mul_of_nonneg_left hsmallLog hQ0
    have hfrac : Q / (Q + 1) ≤ 1 :=
      (div_le_one (by positivity : 0 < Q + 1)).2 (by linarith)
    have hQlog : Q * Real.log K ≤ Real.sqrt K / 4 := by
      calc
        _ ≤ Q * (1 / (4 * (Q + 1)) * Real.sqrt K) := hscaled
        _ = (Q / (Q + 1)) * (Real.sqrt K / 4) := by field_simp
        _ ≤ 1 * (Real.sqrt K / 4) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = _ := one_mul _
    have hQ : Q ≤ Real.sqrt K / 4 := by nlinarith
    intro D hD hsmall
    have hD1 : 1 < D := by linarith
    have hlogD : 0 < Real.log D := Real.log_pos hD1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
    have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
      have hh := Real.log_le_log hlogD hsmall
      rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
      exact hh
    have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
      have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      have hpart : K / Real.log 2 ≤ 2 * K := by
        apply (div_le_iff₀ hlog2).2
        nlinarith
      nlinarith [sq_nonneg (K - 3)]
    have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
      have hbpos : 0 < 1 + K / Real.log 2 := by positivity
      have hh := Real.log_le_log hbpos hbaseK
      rw [Real.log_pow] at hh
      simpa using hh
    have hc0 : 0 ≤ 2 + Δ := by linarith
    have hc3 : 2 + Δ ≤ 3 := by linarith
    have hmain := mul_le_mul_of_nonneg_left hloglogD hc0
    have hCterm : (2 + Δ) * Real.log C1 ≤ 3 * |Real.log C1| := by
      calc
        _ ≤ (2 + Δ) * |Real.log C1| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hc0
        _ ≤ _ := mul_le_mul_of_nonneg_right hc3 (abs_nonneg _)
    have hΘterm : (2 + Δ) * (Θ * Real.log K) ≤ 3 * Θ * Real.log K := by
      nlinarith [mul_le_mul_of_nonneg_right hc3
        (mul_nonneg hΘ hlogK.le)]
    let P := (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ)
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hlogP : Real.log P ≤ Q * (Real.log K + 1) := by
      dsimp [P]
      rw [Real.log_mul (by positivity : Real.log D / Real.log 2 *
          (1 + K / Real.log 2) ≠ 0) (by positivity : Real.log D ^ (1 + Δ) ≠ 0),
        Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
          (by positivity : 1 + K / Real.log 2 ≠ 0),
        Real.log_div hlogD.ne' hlog2.ne', Real.log_rpow hlogD]
      have hid : Real.log (Real.log D) - Real.log (Real.log 2) +
          Real.log (1 + K / Real.log 2) + (1 + Δ) * Real.log (Real.log D) =
          (2 + Δ) * Real.log (Real.log D) + Real.log (1 + K / Real.log 2) -
            Real.log (Real.log 2) := by ring
      rw [hid]
      have hmain' : (2 + Δ) * Real.log (Real.log D) ≤
          3 * |Real.log C1| + 3 * Θ * Real.log K := by
        calc
          _ ≤ (2 + Δ) * Real.log C1 + (2 + Δ) * (Θ * Real.log K) := by
            nlinarith [hmain]
          _ ≤ _ := by nlinarith [hCterm, hΘterm]
      have hCscale : 3 * |Real.log C1| ≤
          3 * |Real.log C1| * Real.log K := by
        nlinarith [mul_le_mul_of_nonneg_left hlogK1
          (show 0 ≤ 3 * |Real.log C1| by positivity)]
      have hAscale : |Real.log (Real.log 2)| ≤
          |Real.log (Real.log 2)| * Real.log K := by
        nlinarith [mul_le_mul_of_nonneg_left hlogK1
          (abs_nonneg (Real.log (Real.log 2)))]
      have hsimple : (2 + Δ) * Real.log (Real.log D) +
          Real.log (1 + K / Real.log 2) - Real.log (Real.log 2) ≤
          Q * Real.log K := by
        dsimp [Q]
        nlinarith [hmain', hlogbase, hCscale, hAscale,
          neg_le_abs (Real.log (Real.log 2))]
      exact hsimple.trans (by nlinarith [mul_nonneg hQ0 hlogK.le])
    calc
      P = Real.exp (Real.log P) := (Real.exp_log hPpos).symm
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        exact hlogP.trans (by nlinarith [hQlog, hQ])
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hdom, hpref0]
      with K hK3 hlogK1 hdomK hpref0K
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall
  have hσbound :=
    claim145_caseA_highS_sourceSigma_le_Kbound (D := D) (K := K) (C1 := C1)
      (Θ := Θ) (d := d) hD hK3 hlogK1 hC1 hΘ hd0 hsmall
  have hsigmaMain : sourceSigma D d ≤ Real.sqrt K / Real.log K := by
    calc
      sourceSigma D d ≤ Aσ * K ^ (Θ / d) * Real.log K := by
        simpa [Aσ] using hσbound
      _ ≤ K ^ ((d - 2 * Θ) / (2 * d)) *
          (K ^ (Θ / d) / Real.log K) := by
        have hscale : 0 ≤ K ^ (Θ / d) / Real.log K := by positivity
        have hh := mul_le_mul_of_nonneg_right hdomK hscale
        rw [show Aσ * K ^ (Θ / d) * Real.log K =
          (Aσ * Real.log K ^ 2) * (K ^ (Θ / d) / Real.log K) by
            field_simp [hlogK.ne']]
        exact hh
      _ = Real.sqrt K / Real.log K := by
        have hsum : (d - 2 * Θ) / (2 * d) + Θ / d = (1 / 2 : ℝ) := by
          field_simp [hd0.ne']
          ring
        rw [show K ^ ((d - 2 * Θ) / (2 * d)) *
            (K ^ (Θ / d) / Real.log K) =
            (K ^ ((d - 2 * Θ) / (2 * d)) * K ^ (Θ / d)) / Real.log K by ring,
          ← Real.rpow_add (by linarith : 0 < K), hsum, Real.sqrt_eq_rpow]
  have hsigmaLe : sourceSigma D d ≤ s := hsigmaMain.trans hsqrt
  have hprefBase :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) :=
    hpref0K D hD hsmall
  have hlocalFactor :=
    claim14_5VProduct_lower_of_localProduct (S := S) (D := D) (K := K) hD hlocal
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hσpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    have hinner : 1 < Real.log (27 * D) := by
      rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
      nlinarith [Real.exp_one_lt_three]
    exact mul_pos (Real.rpow_pos_of_pos hlogD _) (Real.log_pos hinner)
  have haux :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d ≤
        s * Real.exp (Real.sqrt K) := by
    calc
      _ ≤ Real.exp (Real.sqrt K / 2) * s := by gcongr
      _ ≤ s * Real.exp (Real.sqrt K) := by
        have he : Real.exp (Real.sqrt K / 2) ≤ Real.exp (Real.sqrt K) := by
          exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg K])
        nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ s)]
  let R := (Real.log D / Real.log 2) * (1 + K / Real.log 2)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hdenpos : 0 < R * (Real.log D) ^ (1 + Δ) * sourceSigma D d := by
    positivity
  have hdiv : 1 ≤ (s * Real.exp (Real.sqrt K)) /
      (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d) :=
    (le_div_iff₀ hdenpos).2 (by simpa [R] using haux)
  have hscaleR : R ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by
    have hh := mul_le_mul_of_nonneg_left hdiv hRpos.le
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * ((s * Real.exp (Real.sqrt K)) /
          (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d)) := hh
      _ = _ := by
        dsimp [R]
        rw [Real.rpow_neg hlogD.le, Real.rpow_add hlogD, Real.rpow_one]
        field_simp [hlogD.ne', hσpos.ne',
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hscale0 : 0 ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by positivity
  have hV : 0 ≤ claim14_5VProduct S D := by
    dsimp [claim14_5VProduct]
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
      (Nat.mem_primeFactors.mp hpS).2.1).le
  calc
    1 ≤ claim14_5VProduct S D *
        ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := hlocalFactor
    _ ≤ claim14_5VProduct S D *
        ((Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
          (Real.log D) ^ (-Δ)) := by
      dsimp [R] at hscaleR
      exact mul_le_mul_of_nonneg_left hscaleR hV
    _ = _ := by ring

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_habsorb_eventually_uniform_in_S
    {d Δ C1 Θ C : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ suzukiSourceL D K →
      Real.exp 1 * suzukiSourceL D K ≤ s - 2 →
      suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s) →
      Real.exp
          (suzukiSourceL D K + (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
        claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) := by
  filter_upwards [claim145_caseA_highS_log_gain_with_constant_eventually
      (d := d) (C1 := C1) (Θ := Θ) (A := C + 3 + Real.log 2)
      hC1 hΘ hgap,
    claim145_caseA_highS_front_factor_eventually_uniform_in_S hC1 hΘ hΔ0 hΔ1 hgap,
    claim145_caseA_highS_log_relation_eventually]
      with K hgainK hfrontK hrelK
  refine ⟨hgainK.1, ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall hL1 hsourceLarge hLprod
  have hlogrel : Real.log K ≤ 4 * Real.log s := hrelK.2 s hsqrt
  have hgain' := hgainK.2 D s hD hs hsqrt hlogrel hsmall
  have hexp := claim145_caseA_highS_exp_le_profile
    (D := D) (K := K) (s := s) (d := d) (C := C)
    (by linarith) (by linarith) hs hL1 hsourceLarge hLprod hgain'
  have hfront := hfrontK.2 S D s hlocal hD hs hsqrt hsmall
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have htail0 : 0 ≤ (1 + s ^ d / Real.log D) ^ s *
      proposition131iiLowerProfile C s := by
    exact mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.exp_pos _).le
  calc
    _ ≤ (1 + s ^ d / Real.log D) ^ s *
        proposition131iiLowerProfile C s := hexp
    _ ≤ (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          s * (Real.log D) ^ (-Δ)) *
        ((1 + s ^ d / Real.log D) ^ s *
          proposition131iiLowerProfile C s) := by
      calc
        _ = 1 * ((1 + s ^ d / Real.log D) ^ s *
            proposition131iiLowerProfile C s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfront htail0
    _ = _ := by ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSSourceLarge

open scoped Classical BigOperators

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_highS_sourceLarge_eventually
    {C1 Θ : ℝ} (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2 := by
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  let B : ℝ := Real.exp 1 * A + 2
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (B + 1) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlo] with K hK3 hlogK1 hloK
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpow0 : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  change |Real.log K ^ (2 : ℝ)| ≤
    1 / (B + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow0,
    ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hB.le
  have hfrac : B * (1 / (B + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (add_pos_of_pos_of_nonneg hB zero_le_one)).2
      (le_add_of_nonneg_right zero_le_one)
  have hroot : B * (Real.log K) ^ 2 ≤ Real.sqrt K := by
    calc
      B * (Real.log K) ^ 2 ≤
          (B * (1 / (B + 1))) * Real.sqrt K := by nlinarith
      _ ≤ 1 * Real.sqrt K := mul_le_mul_of_nonneg_right hfrac hsqrt0
      _ = Real.sqrt K := one_mul _
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hsmall
  have hLD := claim145_caseA_highS_sourceL_le_logK
    (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
    (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
  have hmain : Real.exp 1 * suzukiSourceL (D : ℝ) K + 2 ≤
      Real.sqrt K / Real.log K := by
    apply (le_div_iff₀ hlogK).2
    have hA0 : 0 ≤ A := hA.le
    have hlogK0 : 0 ≤ Real.log K := hlogK.le
    have hLD' : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
        Real.exp 1 * A * Real.log K := by
      calc
        Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
            Real.exp 1 * (A * Real.log K) :=
          mul_le_mul_of_nonneg_left hLD (Real.exp_pos 1).le
        _ = Real.exp 1 * A * Real.log K := by ring
    have hleft :
        (Real.exp 1 * suzukiSourceL (D : ℝ) K + 2) * Real.log K ≤
          B * (Real.log K) ^ 2 := by
      dsimp [B]
      nlinarith
    exact hleft.trans hroot
  linarith

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSFinal

open scoped Classical BigOperators

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

theorem claim145_sqrt_div_log_eventually_ge (M : ℝ) :
    ∀ᶠ K : ℝ in atTop, max M 4 ≤ Real.sqrt K / Real.log K := by
  let A : ℝ := max M 4
  have hA : 0 ≤ A := by dsimp [A]; exact le_trans (by norm_num) (le_max_right M 4)
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (A + 1) by positivity)
  filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with K hloK hlogK1 hK0
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  change |Real.log K ^ (1 : ℝ)| ≤
    1 / (A + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_one, abs_of_nonneg hlogK.le,
    abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hA
  have hfrac : A * (1 / (A + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (add_pos_of_nonneg_of_pos hA zero_lt_one)).2
      (le_add_of_nonneg_right zero_le_one)
  have hmain : A * Real.log K ≤ Real.sqrt K := by
    calc
      A * Real.log K ≤ (A * (1 / (A + 1))) * Real.sqrt K := by
        nlinarith
      _ ≤ 1 * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg K)
      _ = Real.sqrt K := one_mul _
  exact (le_div_iff₀ hlogK).2 hmain

set_option maxHeartbeats 2000000 in

theorem claim145_caseA_highS_actual_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 1 := by
  obtain ⟨C, M, hC, hM3, hprop⟩ :=
    proposition131iiUniformQuantitativeLower_of_source hH
  have hsource := claim145_caseA_highS_sourceLarge_eventually hC1 hΘ
  have habsorb := claim145_caseA_highS_habsorb_eventually_uniform_in_S
    (d := d) (Δ := Δ) (C1 := C1) (Θ := Θ) (C := C)
      hC1 hΘ hΔ0 hΔ1 hgap
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hcoordinate := claim145_sqrt_div_log_eventually_ge (max M (Real.exp A / 3))
  have hclosed : ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧
      ∀ (S : BoundingSieve) (N D : ℕ) (s : ℝ),
        HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s 1 := by
    filter_upwards [hsource, habsorb, hcoordinate,
      eventually_ge_atTop (3 : ℝ)] with K hsourceK habsorbK hcoordinateK hK3
    refine ⟨hsourceK.1, ?_⟩
    intro S N D s hlocal hD hs hsqrt hsmall
    have hs4 : 4 ≤ s :=
      (le_max_right (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt)
    have hMs : M ≤ s :=
      (le_max_left M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hexpAs : Real.exp A / 3 ≤ s :=
      (le_max_right M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hsourceLarge := hsourceK.2 D s hD hs hsqrt hsmall
    have hL1 : 1 ≤ suzukiSourceL (D : ℝ) K := by
      have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogD : Real.log 2 ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 2) hDreal
      have hfirst : 0 ≤ Real.log (Real.log (D : ℝ) / Real.log 2) := by
        exact Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogD))
      have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hK0 : 0 ≤ K := by linarith
      have hKdiv : K ≤ K / Real.log 2 := by
        exact (le_div_iff₀ hlog2).2 (mul_le_of_le_one_right hK0 hlog2le)
      have hexp : Real.exp 1 ≤ 1 + K / Real.log 2 := by
        linarith [Real.exp_one_lt_three]
      have hsecond : 1 ≤ Real.log (1 + K / Real.log 2) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      unfold suzukiSourceL
      linarith
    have hLprod : suzukiSourceL (D : ℝ) K ≤
        Real.log (3 * K) * Real.log (3 * s) := by
      have hlogK1 : 1 ≤ Real.log K := by
        have hexpK : Real.exp 1 ≤ K := le_trans Real.exp_one_lt_three.le hK3
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexpK
      have hLD := claim145_caseA_highS_sourceL_le_logK
        (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
        (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
      have hexpAle : Real.exp A ≤ 3 * s := by nlinarith
      have hAlog : A ≤ Real.log (3 * s) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos A) hexpAle
      have hlogK0 : 0 ≤ Real.log K := zero_le_one.trans hlogK1
      have hlog3s0 : 0 ≤ Real.log (3 * s) :=
        Real.log_nonneg (by nlinarith)
      have hlogK3 : Real.log K ≤ Real.log (3 * K) := by
        have hKpos : 0 < K := by linarith
        exact Real.strictMonoOn_log.monotoneOn hKpos
          (show 0 < 3 * K by nlinarith) (by nlinarith)
      calc
        suzukiSourceL (D : ℝ) K ≤ A * Real.log K := by simpa [A] using hLD
        _ ≤ Real.log (3 * s) * Real.log K :=
          mul_le_mul_of_nonneg_right hAlog hlogK0
        _ ≤ Real.log (3 * s) * Real.log (3 * K) :=
          mul_le_mul_of_nonneg_left hlogK3 hlog3s0
        _ = Real.log (3 * K) * Real.log (3 * s) := by ring
    have hscalar := habsorbK.2 S (D : ℝ) s hlocal
      (by exact_mod_cast hD) hs4 hsqrt hsmall hL1 hsourceLarge hLprod
    exact suzukiLemma14_3_le_claim145Scale_of_scalar_at
      (σ := sourceSigma (D : ℝ) d) (C := C) (M := M) (C145 := 1)
      S H hlocal hD (sourceSigma_pos_of_nat_two_le hD) hs hMs
      (by linarith) (by norm_num) hprop hsourceLarge
      (by simpa only [one_mul] using hscalar)
  rcases eventually_atTop.1 hclosed with ⟨K0, hK0⟩
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro S K N D s hK hlocal hD hs hsqrt hsmall
  exact (hK0 K ((le_max_right 2 K0).trans hK)).2 S N D s
    hlocal hD hs hsqrt hsmall

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseALowSFinal

open scoped Classical BigOperators

open Filter Topology Asymptotics Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

def Claim145CaseALowSSourceSigmaPrefactor
    (d Δ C1 Θ C : ℝ) : Prop :=
  ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
    s ≤ Real.sqrt K / Real.log K →
    Real.log D ≤ C1 * K ^ Θ →
    (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
        sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
      Real.exp (Real.sqrt K / 2)

set_option maxHeartbeats 1600000 in

theorem proposition131iiUniformQuantitativeLower_from_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (s : ℝ), 2 ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C₀, M, hC₀, hM, htail⟩
  have hcompact : IsCompact (Icc (2 : ℝ) M) := isCompact_Icc
  have hnonempty : (Icc (2 : ℝ) M).Nonempty := ⟨2, le_rfl, by linarith⟩
  have hcont : ∀ sign : ErrorSign, ContinuousOn (H.T sign) (Icc (2 : ℝ) M) := by
    intro sign
    exact (hH.toSection13HatContract.continuous sign).mono (by
      intro s hs
      show 0 < s
      linarith [hs.1])
  choose xmin hxmin hmin using fun sign =>
    hcompact.exists_isMinOn hnonempty (hcont sign)
  let δ : ℝ := min (H.T ErrorSign.plus (xmin ErrorSign.plus))
    (H.T ErrorSign.minus (xmin ErrorSign.minus))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min
      (hH.toSection13HatContract.positive ErrorSign.plus _ (by linarith [(hxmin ErrorSign.plus).1]))
      (hH.toSection13HatContract.positive ErrorSign.minus _ (by linarith [(hxmin ErrorSign.minus).1]))
  have hδle : ∀ sign : ErrorSign, ∀ s ∈ Icc (2 : ℝ) M, δ ≤ H.T sign s := by
    intro sign s hs
    cases sign with
    | plus =>
        exact (min_le_left _ _).trans (hmin ErrorSign.plus hs)
    | minus =>
        exact (min_le_right _ _).trans (hmin ErrorSign.minus hs)
  let C : ℝ := max C₀ (max 0 (-Real.log δ / 2))
  have hC : 0 ≤ C := (le_max_left 0 _).trans (le_max_right C₀ _)
  refine ⟨C, hC, ?_⟩
  intro sign s hs
  by_cases hsM : M ≤ s
  · have hprof := htail sign s hsM
    unfold proposition131iiLowerProfile at hprof ⊢
    apply hprof.trans'
    apply Real.exp_le_exp.mpr
    have hC₀C : C₀ ≤ C := le_max_left _ _
    nlinarith
  · have hsI : s ∈ Icc (2 : ℝ) M := ⟨hs, le_of_not_ge hsM⟩
    unfold proposition131iiLowerProfile
    have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
      apply Real.log_nonneg
      have hlog6 : 1 ≤ Real.log 6 := by
        exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)).2
          (Real.exp_one_lt_d9.trans (by norm_num)) |>.le
      have hm : Real.log 6 ≤ Real.log (3 * s) :=
        Real.strictMonoOn_log.monotoneOn
          (show (0 : ℝ) < 6 by norm_num)
          (show (0 : ℝ) < 3 * s by nlinarith)
          (show (6 : ℝ) ≤ 3 * s by nlinarith)
      exact hlog6.trans hm
    have hClog : -Real.log δ / 2 ≤ C :=
      (le_max_right 0 (-Real.log δ / 2)).trans (le_max_right C₀ _)
    calc
      Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) ≤
          Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = δ := Real.exp_log hδ
      _ ≤ H.T sign s := hδle sign s hsI

set_option maxHeartbeats 1600000 in

theorem one_le_claim145_local_factor_mul_vProduct
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
      claim14_5VProduct S (D : ℝ) := by
  simpa only [mul_comm (claim14_5VProduct S (D : ℝ))] using
    (claim14_5VProduct_lower_of_localProduct
      (S := S) (D := (D : ℝ)) (K := K) (by exact_mod_cast hD) hlocal)

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_lowS_target_le_equation14_6_lower
    (S : BoundingSieve) {D : ℕ} {d Δ K s C : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hpref :
      (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma (D : ℝ) d * (Real.log (D : ℝ)) ^ (1 + Δ) *
            Real.exp (C * s) ≤ Real.exp (Real.sqrt K / 2)) :
    Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
        Real.sqrt K / 2) ≤
      claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
  let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  let σ := sourceSigma (D : ℝ) d
  let L := Real.log (D : ℝ)
  let X := Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
    Real.sqrt K / 2)
  let P := σ * L ^ (1 + Δ) * Real.exp (C * s)
  let V := claim14_5VProduct S (D : ℝ)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hσ : 0 < σ := by dsimp [σ]; exact sourceSigma_pos_of_nat_two_le hD
  have hP : 0 < P := by dsimp [P]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hRV : 1 ≤ R * V := by
    simpa [R, V, mul_assoc] using one_le_claim145_local_factor_mul_vProduct S hlocal hD
  have hPV : P ≤ V * Real.exp (Real.sqrt K / 2) := by
    have hP_RP : P ≤ (R * V) * P := by nlinarith [mul_le_mul_of_nonneg_right hRV hP.le]
    have hmult := mul_le_mul_of_nonneg_right hpref (show 0 ≤ V by
      dsimp [V, claim14_5VProduct]
      apply Finset.prod_nonneg
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
        (Nat.mem_primeFactors.mp hpS).2.1).le)
    dsimp [R, P] at hP_RP hmult
    dsimp [V]
    nlinarith
  have hquot : X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := by
    apply (le_div_iff₀ hP).2
    nlinarith [mul_le_mul_of_nonneg_left hPV hX.le]
  have hbase : 1 ≤ (1 + s ^ d / L) ^ s * s := by
    have hb : 1 ≤ 1 + s ^ d / L := by
      have : 0 ≤ s ^ d / L := div_nonneg (Real.rpow_nonneg (by linarith) _) hL.le
      linarith
    have hp : 1 ≤ (1 + s ^ d / L) ^ s := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num) hb (by linarith)
    nlinarith
  calc
    X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := hquot
    _ = V * (Real.exp (Real.sqrt K) / (L * σ)) *
          proposition131iiLowerProfile C s * L ^ (-Δ) := by
      rw [div_eq_iff hP.ne']
      have hexpLeft : X * Real.exp (Real.sqrt K / 2) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        dsimp [X]
        rw [← Real.exp_add]
        congr 1
        ring
      have hexpRight : Real.exp (Real.sqrt K) *
            proposition131iiLowerProfile C s * Real.exp (C * s) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        unfold proposition131iiLowerProfile
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hpow : L ^ (-Δ) * L ^ (1 + Δ) = L := by
        rw [← Real.rpow_add hL]
        convert Real.rpow_one L using 1; ring
      calc
        X * (V * Real.exp (Real.sqrt K / 2)) =
            V * Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
              Real.sqrt K) := by rw [show X * (V * Real.exp (Real.sqrt K / 2)) =
              V * (X * Real.exp (Real.sqrt K / 2)) by ring, hexpLeft]
        _ = (V * (Real.exp (Real.sqrt K) / (L * σ)) *
              proposition131iiLowerProfile C s * L ^ (-Δ)) * P := by
            dsimp [P]
            rw [show (V * (Real.exp (Real.sqrt K) / (L * σ)) *
                proposition131iiLowerProfile C s * L ^ (-Δ)) *
                (σ * L ^ (1 + Δ) * Real.exp (C * s)) =
              V * (Real.exp (Real.sqrt K) * proposition131iiLowerProfile C s *
                Real.exp (C * s)) * (L ^ (-Δ) * L ^ (1 + Δ)) *
                (σ / (L * σ)) by ring]
            rw [hexpRight, hpow]
            field_simp [hL.ne', hσ.ne']
    _ ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) *
          ((1 + s ^ d / L) ^ s * s * proposition131iiLowerProfile C s) *
          L ^ (-Δ) := by
      have hV : 0 ≤ V := by
        dsimp [V, claim14_5VProduct]
        apply Finset.prod_nonneg
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
          (Nat.mem_primeFactors.mp hpS).2.1).le
      have hprof : 0 ≤ proposition131iiLowerProfile C s := Real.exp_pos _ |>.le
      have hfront : 0 ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) := by positivity
      have htail : 0 ≤ L ^ (-Δ) := Real.rpow_nonneg hL.le _
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbase hprof) hfront,
        mul_nonneg (mul_nonneg hfront hprof) htail]
    _ = _ := by dsimp [V, L, σ]

set_option maxHeartbeats 1600000 in

theorem claim145_caseA_lowS_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 1 := by
  rcases claim145_caseA_lowS_bigOScalarTarget C1 Θ with ⟨A, KA, hA, hKA, hbigO⟩
  rcases proposition131iiUniformQuantitativeLower_from_two hH with ⟨C, hC, hprop⟩
  have hcmp := claim145_caseA_lowS_exponent_comparison_eventually hA
  have hpre : Claim145CaseALowSSourceSigmaPrefactor d Δ C1 Θ C := by
    simpa only [Claim145CaseALowSSourceSigmaPrefactor, mul_assoc,
      mul_left_comm, mul_comm] using
      (claim145_caseA_lowS_146_prefactor_eventually hC1 hΘ hd hsource hΔ0 hΔ1 hC)
  have hall : ∀ᶠ K : ℝ in atTop,
      KA ≤ K ∧ (2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K →
        Real.exp (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
          A * (Real.log K + s)) ≤
        Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
          Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
          Real.exp (Real.sqrt K / 2)) :=
    (eventually_ge_atTop KA).and (hcmp.and hpre)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact hKA.trans (hK0 K0 le_rfl).1
  · intro S K N D s hK hlocal hD hs hsupper hsmall
    have hkdata := hK0 K hK
    have htail := claim145_caseA_lowS_lemma14_3_upper (N := N) S hlocal hD rfl hs
    have hfirst := hbigO D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      hkdata.1 hD rfl hs hsupper hsmall
    have hsecond := hkdata.2.1.2 s hs hsupper
    have htarget := claim145_caseA_lowS_target_le_equation14_6_lower
      S hlocal hD hs (hkdata.2.2.2 (D : ℝ) s (by exact_mod_cast hD)
        hs hsupper hsmall)
    have hlower := claim14_5Scale_lower_of_proposition131ii
      S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ)
        (σ := sourceSigma (D : ℝ) d) (K := K) (C := C) (M := 2) (s := s)
        (by exact_mod_cast (show 1 < D by omega))
        (sourceSigma_pos_of_nat_two_le hD) (by linarith) hs
        (fun sign t ht => hprop sign t ht)
    unfold ActualClaim145BoundAt
    simpa only [one_mul] using
      htail.trans (hfirst.trans (hsecond.trans (htarget.trans hlower)))

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SourceFinal

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

theorem exists_claim145_caseA_closed_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1 : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 CA : ℝ, 2 ≤ K0 ∧ 0 < CA ∧
      ∀ S : BoundingSieve,
        Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA := by
  obtain ⟨Klow, hKlow, hlow⟩ := claim145_caseA_lowS_actual_uniform_in_S H hH
    hC1.le hΘ (by linarith) hsource hΔ0.le hΔ1.le
  obtain ⟨Khigh, hKhigh, hhigh⟩ := claim145_caseA_highS_actual_uniform_in_S H hH
    hC1 hΘ.le hΔ0.le hΔ1.le hgap
  let K0 : ℝ := max Klow Khigh
  have hK0 : 2 ≤ K0 := hKlow.trans (le_max_left _ _)
  obtain ⟨Cbounded, hCbounded, hbounded⟩ :=
    exists_claim14_5Bound_caseA_boundedK_uniform_in_S H hH hd2 hC1.le hΘ.le
      (show 1 ≤ K0 by linarith)
  let CA : ℝ := max Cbounded 1
  have hCA : 0 < CA := hCbounded.trans_le (le_max_left _ _)
  refine ⟨K0, CA, hK0, hCA, ?_⟩
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro K N D s hK hKK hlocal hD hs hsmall
    have hb := hbounded S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      (by linarith) hKK hlocal hD rfl hs hsmall
    have hb' : ActualClaim145BoundAt S H N D d Δ K s Cbounded := by
      simpa only [ActualClaim145BoundAt, Claim14_5Bound, Nat.ceil_natCast] using hb
    exact hb'.mono_constant S H hH hD hs (le_max_left _ _)
  · intro K N D s hKK hlocal hD hs hsupper hsmall
    have hKlowK : Klow ≤ K := (le_max_left Klow Khigh).trans hKK
    exact (hlow S K N D s hKlowK hlocal hD hs hsupper hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
  · intro K N D s hKK hlocal hD hs hslower hsmall
    have hKhighK : Khigh ≤ K := (le_max_right Klow Khigh).trans hKK
    exact (hhigh S K N D s hKhighK hlocal hD hs hslower hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)

set_option maxHeartbeats 1600000 in

theorem claim145_source_actual_of_uniform_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ C1min CB : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1pos : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ)
    (hC1 : C1min ≤ C1)
    (hB : ∀ S : BoundingSieve, Claim145CaseBClosed S H d Δ Θ C1min CB) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s →
        (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
          sourceSigma (D : ℝ) d ≤ s) →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨K0, CA, _hK0, hCA, hallA⟩ :=
    exists_claim145_caseA_closed_uniform_in_S H hH hd2 hC1pos hΘ hsource
      hΔ0 hΔ1 hgap
  refine ⟨max CA CB, hCA.trans_le (le_max_left _ _), ?_⟩
  intro S K N D s hK hlocal hD hs hregime
  rcases hallA S with ⟨hbounded, hlow, hhigh⟩
  exact claim145_actual_of_closed_source_branches S H hH hC1 hK hlocal hD hs
    hbounded hlow hhigh (hB S) hregime

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SourceParameters

namespace MathlibNt.SieveTheory

structure Claim145SourceParameterPacket (Δ₀ Δ d Θ : ℝ) : Prop where
  delta0_le_one : Δ₀ ≤ 1
  delta_nonneg : 0 ≤ Δ
  d_pos : 0 < d
  theta_pos : 0 < Θ
  equation14_3 : 2 / d < 1 / Θ
  equation14_4 : 2 / Θ + 3 / d < Δ₀ - Δ

theorem Claim145SourceParameterPacket.two_lt_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hgap_le : Δ₀ - Δ ≤ 1 := by linarith [h.delta0_le_one, h.delta_nonneg]
  have htwo_div : 2 / Θ < 1 := by linarith [h.equation14_4]
  rw [div_lt_iff₀ h.theta_pos] at htwo_div
  simpa using htwo_div

theorem Claim145SourceParameterPacket.one_le_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    1 ≤ Θ := (show (1 : ℝ) < 2 by norm_num).trans h.two_lt_theta |>.le

theorem Claim145SourceParameterPacket.highS_gap
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    0 < d - 2 * Θ := by
  have := h.equation14_3
  rw [div_lt_div_iff₀ h.d_pos h.theta_pos] at this
  linarith

structure SuzukiClaim145SourceParameters (d Δ Θ : ℝ) : Prop where
  hDelta_pos : 0 < Δ
  hDelta_lt : Δ < 1
  h14_1 : 7 / (1 - Δ) < d
  hTheta_pos : 0 < Θ
  h14_3 : 2 / d < 1 / Θ
  h14_4 : 2 / Θ + 3 / d < 1 - Δ

namespace SuzukiClaim145SourceParameters

variable {d Δ Θ : ℝ}

theorem d_pos (h : SuzukiClaim145SourceParameters d Δ Θ) : 0 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr h.hDelta_lt
  exact (div_pos (by norm_num) hden).trans h.h14_1

theorem two_lt_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hfrac : 2 / Θ < 1 := by linarith [h.h14_4, h.hDelta_pos]
  simpa only [one_mul] using (div_lt_iff₀ h.hTheta_pos).mp hfrac

theorem one_le_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 1 ≤ Θ :=
  h.two_lt_theta.le.trans' (by norm_num)

theorem toGeneric (h : SuzukiClaim145SourceParameters d Δ Θ) :
    Claim145SourceParameterPacket 1 Δ d Θ where
  delta0_le_one := le_rfl
  delta_nonneg := h.hDelta_pos.le
  d_pos := h.d_pos
  theta_pos := h.hTheta_pos
  equation14_3 := h.h14_3
  equation14_4 := by simpa using h.h14_4

end SuzukiClaim145SourceParameters

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SourceLargeLogFixedThreshold

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

theorem exists_sourceLargeLog_fixedThreshold
    {Θ : ℝ} (hΘ : 0 < Θ) (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D := by
  let C1min : ℝ := max 1 (Real.log D0)
  refine ⟨C1min, le_max_left _ _, ?_⟩
  intro C1 K D hC1 hK hD hlarge
  have hC10 : 0 ≤ C1 := by
    exact (show (0 : ℝ) ≤ 1 by norm_num).trans ((le_max_left _ _).trans hC1)
  have hKpow : 1 ≤ K ^ Θ :=
    Real.one_le_rpow (by linarith) hΘ.le
  have hlog : Real.log D0 < Real.log D := by
    calc
      Real.log D0 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log D := hlarge
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hD0, Real.exp_log hD] at hexp
  exact hexp

theorem exists_sourceLargeLog_fixedThreshold_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D :=
  exists_sourceLargeLog_fixedThreshold hsrc.hTheta_pos D0 hD0

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIISourceLargeLogUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology Asymptotics

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3600000 in

noncomputable def caseIIConcreteRoundedRelativeBracketSourceLarge
    (N : ℕ) (D d Δ σ K : ℝ) : ℝ :=
  (1 + 3 * K / Real.log D) *
      (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3 +
    caseIIEndpointRelativeCoeffSourceLarge N D Δ σ K

set_option maxHeartbeats 3600000 in

private theorem wu406_sourceLargeLog_core_decay
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧ ∀ (C1 K D : ℝ),
      C1min ≤ C1 → 2 ≤ K → 2 ≤ D → C1 * K ^ Θ < Real.log D →
      M * K ^ 2 * sourceSigma D d ^ 2 * (Real.log D) ^ (Δ - 1) ≤
        5 * (1 - Δ) / 32 := by
  let β : ℝ := 1 - Δ
  have hβ : 0 < β := sub_pos.mpr hsrc.hDelta_lt
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  let η : ℝ := β - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η, β]
    linarith [hsrc.h14_4]
  let B : ℝ := max 1 (128 * M / (5 * β))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let Xpow : ℝ := B ^ (1 / η)
  have hXpow0 : 0 ≤ Xpow := Real.rpow_nonneg hB0.le _
  have hdom0 :=
    (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 / d by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max 2 (Real.log 27)) (max Xlog Xpow)
  have hC1 : 1 ≤ C1min := by
    exact (show (1 : ℝ) ≤ 2 by norm_num).trans
      ((le_max_left 2 (Real.log 27)).trans (le_max_left _ _))
  refine ⟨C1min, hC1, ?_⟩
  intro C1 K D hC1C hK hD2 hlarge
  let x : ℝ := Real.log D
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1.trans hC1C))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1C.trans_lt hxC1
  have hx2 : 2 < x :=
    (le_max_left 2 (Real.log 27)).trans_lt
      ((le_max_left (max 2 (Real.log 27)) _).trans_lt hxMin)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x :=
    (le_max_right 2 (Real.log 27)).trans
      ((le_max_left (max 2 (Real.log 27)) _).trans hxMin.le)
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hinner_le : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinner_pos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hll_le : Real.log (Real.log (27 * D)) ≤ 2 * Real.log x := by
    have h := Real.log_le_log hinner_pos hinner_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2.le
    linarith
  have hlogdom : (Real.log x) ^ 2 ≤ x ^ (1 / d) := by
    have hXlogMin : Xlog ≤ C1min :=
      (le_max_left Xlog Xpow).trans (le_max_right _ _)
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (2 : ℝ)| ≤ 1 * |x ^ (1 / d)| at h
    rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h
    exact h
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := by
    have hinner1 : 1 ≤ Real.log (27 * D) := by
      rw [hlog27D]
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      linarith
    exact Real.log_nonneg hinner1
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hllsq : Real.log (Real.log (27 * D)) ^ 2 ≤
      4 * (Real.log x) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (Real.log (27 * D)) - 2 * Real.log x)]
  have hsigSq : sourceSigma D d ^ 2 ≤ 4 * x ^ (3 / d) := by
    calc
      sourceSigma D d ^ 2 =
          (x ^ (1 / d)) ^ 2 * Real.log (Real.log (27 * D)) ^ 2 := by
        simp only [sourceSigma, x]
        ring
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * (Real.log x) ^ 2) := by
        gcongr
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * x ^ (1 / d)) := by
        gcongr
      _ = 4 * x ^ (3 / d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        calc
          x ^ (1 / d * (2 : ℝ)) * (4 * x ^ (1 / d)) =
              4 * (x ^ (1 / d * 2) * x ^ (1 / d)) := by ring
          _ = 4 * x ^ (1 / d * 2 + 1 / d) := by rw [Real.rpow_add hx0]
          _ = 4 * x ^ (3 / d) := by congr 2; ring
  have hKTheta : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1.trans hC1C) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKTheta.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hpow
  have hprod : K ^ 2 * sourceSigma D d ^ 2 ≤
      4 * x ^ (2 / Θ + 3 / d) := by
    calc
      K ^ 2 * sourceSigma D d ^ 2 ≤
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) :=
        mul_le_mul hKsq hsigSq (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = 4 * x ^ (2 / Θ + 3 / d) := by
        calc
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) =
              4 * (x ^ (2 / Θ) * x ^ (3 / d)) := by ring
          _ = 4 * x ^ (2 / Θ + 3 / d) := by rw [Real.rpow_add hx0]
  have hdecay : x ^ (-η) ≤ 1 / B := by
    have hXpowMin : Xpow ≤ C1min :=
      (le_max_right Xlog Xpow).trans (le_max_right _ _)
    have hXpowx : Xpow ≤ x := hXpowMin.trans hxMin.le
    have hp := Real.rpow_le_rpow hXpow0 hXpowx hη.le
    have hpId : Xpow ^ η = B := by
      dsimp [Xpow]
      rw [← Real.rpow_mul hB0.le]
      have : (1 / η) * η = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hpId] at hp
    have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le]
    simpa only [one_div] using one_div_le_one_div_of_le hB0 hp
  have hpowid :
      x ^ (2 / Θ + 3 / d) * x ^ (Δ - 1) = x ^ (-η) := by
    rw [← Real.rpow_add hx0]
    congr 1
    dsimp [η, β]
    ring
  have hMB : 4 * M / B ≤ 5 * β / 32 := by
    have hcoef : 128 * M / (5 * β) ≤ B := le_max_right _ _
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ 5 * β / 32 by positivity)
    have hBpos : 0 < B := hB0
    apply (div_le_iff₀ hBpos).2
    calc
      4 * M = (128 * M / (5 * β)) * (5 * β / 32) := by
        field_simp
        ring
      _ ≤ B * (5 * β / 32) := hscaled
    nlinarith
  change M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) ≤ _
  calc
    M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) =
        M * (K ^ 2 * sourceSigma D d ^ 2) * x ^ (Δ - 1) := by ring
    _ ≤ M * (4 * x ^ (2 / Θ + 3 / d)) * x ^ (Δ - 1) := by
      gcongr
    _ = 4 * M * x ^ (-η) := by rw [← hpowid]; ring
    _ ≤ 4 * M * (1 / B) := by gcongr
    _ = 4 * M / B := by ring
    _ ≤ 5 * (1 - Δ) / 32 := by simpa [β] using hMB

set_option maxHeartbeats 3600000 in

private theorem wu406_perturbation_three_le_one_add_seven_ratio_sourceLarge
    {D d : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hsmall : 3 ^ d ≤ Real.log D) :
    perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / Real.log D) := by
  have _ := hd
  let u : ℝ := 3 ^ d / Real.log D
  have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
  have hu1 : u ≤ 1 := (div_le_one hlog).2 hsmall
  have hu2 : u ^ 2 ≤ u := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have hu3 : u ^ 3 ≤ u := by
    calc
      u ^ 3 = u ^ 2 * u := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_right hu2 hu0
      _ ≤ u := by nlinarith
  rw [perturbation]
  norm_num [Real.rpow_natCast]
  dsimp [u] at *
  nlinarith

set_option maxHeartbeats 3600000 in

theorem exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K : ℝ) (N D : ℕ),
        C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Odd N → 3 ≤ N →
        27 * (1 - Δ) / (32 * sourceSigma (D : ℝ) d) ≤
          1 - caseIIConcreteRoundedRelativeBracketSourceLarge
            N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K := by
  obtain ⟨L3, L2, hL3, hL2, hLayers⟩ := caseII_endpoint_source_layers_uniform hH
  let rΔ : ℝ := ((3 : ℝ) / 2) ^ Δ
  let p : ℝ := 3 ^ d
  let J : ℝ := 3 + 28 * p
  let M : ℝ := 9 * L3 + 72 * L2 + 864 * rΔ + 27 + J
  have hr0 : 0 ≤ rΔ := by dsimp [rΔ]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨Cdec, hCdec, hdec⟩ := wu406_sourceLargeLog_core_decay hsrc M hM0
  let C1min : ℝ := max Cdec (max (Real.exp 1) p)
  have hCmin : 1 ≤ C1min := hCdec.trans (le_max_left _ _)
  refine ⟨C1min, hCmin, ?_⟩
  intro C1 K N D hC1 hK hD hlarge hN hN3
  let x : ℝ := Real.log (D : ℝ)
  let σ : ℝ := sourceSigma (D : ℝ) d
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hx0 : 0 < x := by simpa [x] using Real.log_pos hDreal1
  have hCdecC : Cdec ≤ C1 := (le_max_left _ _).trans hC1
  have hxC : C1 < x := by
    have hK0 : 0 < K := by linarith
    have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hsrc.hTheta_pos.le
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hCmin.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxExp : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hxp : p < x :=
    ((le_max_right (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hxExp.le
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hCmin.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hTheta1 : 1 ≤ Θ := hsrc.one_le_theta
  have hKlePow : K ≤ K ^ Θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK1 hTheta1
  have hKx : K ≤ x := hKlePow.trans hKΘ.le
  have hfac : 1 + 3 * K / x ≤ 4 := by
    have hratio : K / x ≤ 1 := (div_le_one hx0).2 hKx
    calc
      1 + 3 * K / x = 1 + 3 * (K / x) := by ring
      _ ≤ 1 + 3 * 1 := by gcongr
      _ = 4 := by norm_num
  have hfac0 : 0 ≤ 1 + 3 * K / x := by positivity
  have hDexp : Real.exp (Real.exp 1) ≤ (D : ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (D : ℝ))).mp
    simpa [x] using hxExp.le
  have hσ1 : 1 < σ := by
    simpa [σ, sourceSigma, SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma] using
      SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma_gt_one_of_large hsrc.d_pos hDexp
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply Real.rpow_nonneg
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ1.le
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply Real.rpow_le_one
    · rw [sub_nonneg, div_le_one hσ0]
      exact hσ1.le
    · linarith [one_div_pos.mpr hσ0]
    · linarith [hsrc.hDelta_lt]
  have hpow0 : 0 ≤ x ^ (Δ - 1) := Real.rpow_nonneg hx0.le _
  have hinvpow : x⁻¹ ≤ x ^ (Δ - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hsrc.hDelta_pos])
  obtain ⟨hLayer3, hLayer2⟩ := hLayers N hN hN3
  have hNm : (N - 1) % 2 = 0 := by
    have := Nat.odd_iff.mp hN
    omega
  have hLayer2nonneg : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hA0 :
      caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K ≤
        9 * K * L3 + 72 * K ^ 2 * σ * L2 := by
    unfold caseIIAlgebraicEndpointCoeffSourceLarge
    change 9 * K * finiteSourceLayer 1 2 N 3 +
      18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ _
    have hfirst : 9 * K * finiteSourceLayer 1 2 N 3 ≤ 9 * K * L3 := by
      exact mul_le_mul_of_nonneg_left hLayer3 (by positivity)
    have hsecond :
        18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤
          72 * K ^ 2 * σ * L2 := by
      calc
        _ ≤ 18 * K ^ 2 * σ * 4 * L2 := by
          have hpos : 0 ≤ 18 * K ^ 2 * σ := by positivity
          have hterm2 : (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ 4 * L2 := by
            nlinarith [hLayer2, hfac, hLayer2nonneg]
          nlinarith
        _ = 72 * K ^ 2 * σ * L2 := by ring
    linarith
  have hQ :
      caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K ≤
        864 * K ^ 2 * rΔ := by
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    change 216 * K ^ 2 * (1 + 3 * K / x) * ((3 : ℝ) / 2) ^ Δ ≤ _
    calc
      _ ≤ 216 * K ^ 2 * 4 * rΔ := by gcongr
      _ = 864 * K ^ 2 * rΔ := by ring
  have hbaseUnit : 1 ≤ K * σ := by nlinarith
  let T : ℝ := K ^ 2 * σ ^ 2 * x ^ (Δ - 1)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hEndScaled :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by
    unfold caseIIEndpointRelativeCoeffSourceLarge
    change (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
      σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
      27 * K * x ^ (Δ - 1)) * σ ≤ _
    have h0 : 9 * K * L3 * x ^ (Δ - 1) * σ ≤ 9 * L3 * T := by
      dsimp [T]
      have hL3pos : 0 ≤ 9 * L3 * x ^ (Δ - 1) := by positivity
      have hKsigma : K * σ ≤ K ^ 2 * σ ^ 2 := by
        nlinarith [sq_nonneg (K * σ - 1)]
      calc
        9 * K * L3 * x ^ (Δ - 1) * σ = (9 * L3 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (9 * L3 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma hL3pos
        _ = 9 * L3 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h1 : 72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ = 72 * L2 * T := by
      dsimp [T]
      ring
    have hqinv :
        σ * (864 * K ^ 2 * rΔ) / x * σ ≤ 864 * rΔ * T := by
      rw [div_eq_mul_inv]
      dsimp [T]
      have h864pos : 0 ≤ 864 * rΔ * K ^ 2 * σ ^ 2 := by positivity
      calc
        σ * (864 * K ^ 2 * rΔ) * x⁻¹ * σ =
            864 * rΔ * K ^ 2 * σ ^ 2 * x⁻¹ := by ring
        _ ≤ 864 * rΔ * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow h864pos
        _ = 864 * rΔ * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h2 : 27 * K * x ^ (Δ - 1) * σ ≤ 27 * T := by
      dsimp [T]
      have h27pos : 0 ≤ 27 * x ^ (Δ - 1) := by positivity
      have hKsigma : K * σ ≤ K ^ 2 * σ ^ 2 := by
        nlinarith [sq_nonneg (K * σ - 1)]
      calc
        27 * K * x ^ (Δ - 1) * σ = (27 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (27 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma h27pos
        _ = 27 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    calc
      (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
          27 * K * x ^ (Δ - 1)) * σ =
        caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) * σ +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ (9 * K * L3 + 72 * K ^ 2 * σ * L2) * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by
        gcongr
      _ = 9 * K * L3 * x ^ (Δ - 1) * σ +
          72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ 9 * L3 * T + 72 * L2 * T + 864 * rΔ * T + 27 * T := by
        exact add_le_add (add_le_add (add_le_add h0 h1.le) hqinv) h2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by ring
  have hpLog : 3 ^ d ≤ Real.log (D : ℝ) := by simpa [p, x] using hxp.le
  have hpert := wu406_perturbation_three_le_one_add_seven_ratio_sourceLarge
    (D := (D : ℝ)) (d := d) (by simpa [x] using hx0) hsrc.d_pos.le hpLog
  let fac : ℝ := 1 + 3 * K / x
  have hmainPert : fac * c * perturbation (D : ℝ) d 0 3 ≤
      fac * c * (1 + 7 * (p / x)) := by
    exact mul_le_mul_of_nonneg_left hpert (mul_nonneg hfac0 hc0)
  have hexcess : fac * (1 + 7 * (p / x)) - 1 ≤ J * K / x := by
    have hxinv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hxinv1 : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx1
    have hcross : x⁻¹ * x⁻¹ ≤ x⁻¹ := mul_le_of_le_one_left hxinv0 hxinv1
    dsimp [fac, J]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hcros := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ 21 * K * p by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 7 * p by positivity)]
  have hIntegral :
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
        J * T := by
    have hraw :
        (1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c ≤ J * K / x := by
      calc
        _ ≤ fac * c * (1 + 7 * (p / x)) - c := by
          simpa [fac] using sub_le_sub_right hmainPert c
        _ = c * (fac * (1 + 7 * (p / x)) - 1) := by ring
        _ ≤ fac * (1 + 7 * (p / x)) - 1 := by
          apply mul_le_of_le_one_left _ hc1
          have hfac1 : 1 ≤ fac := by
            have : 0 ≤ 3 * K / x := by positivity
            dsimp [fac]; linarith
          have hsecond1 : 1 ≤ 1 + 7 * (p / x) := by
            have : 0 ≤ 7 * (p / x) := by positivity
            linarith
          have := mul_le_mul hfac1 hsecond1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
          nlinarith
        _ ≤ J * K / x := hexcess
    have hs := mul_le_mul_of_nonneg_right hraw hσ0.le
    have hunitSq : K * σ ≤ K ^ 2 * σ ^ 2 := by
      nlinarith [sq_nonneg (K * σ - 1)]
    dsimp [T]
    calc
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
          (J * K / x) * σ := hs
      _ = J * (K * σ) * x⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ J * (K ^ 2 * σ ^ 2) * x⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hunitSq (by positivity)) (by positivity)
      _ ≤ J * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow (by positivity)
      _ = J * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  have hTotalScaled :
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ ≤
          M * T := by
    have hEnd2 : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := hEndScaled
    have hInt2 : ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤ J * T := hIntegral
    calc
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ =
        caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ := by ring
      _ ≤ (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T + J * T := add_le_add hEnd2 hInt2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27 + J) * T := by ring
      _ = M * T := by rfl
  have hCore := hdec C1 K (D : ℝ) hCdecC hK hDreal hlarge
  have hCore' : M * T ≤ 5 * (1 - Δ) / 32 := by
    have hTotal : M * T = M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := by
      dsimp [T]
      ring
    have hCoreRe : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) ≤ 5 * (1 - Δ) / 32 := by
      have hd1 : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) = M * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := by ring
      rw [hd1]
      exact hCore
    rw [hTotal]
    exact hCoreRe
  have hExcess :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := by
    apply (le_div_iff₀ (show 0 < 32 * σ by positivity)).2
    nlinarith [hTotalScaled.trans hCore']
  have hGap : (1 - Δ) / σ ≤ 1 - c := by
    simpa [c] using rpow_contraction_gap
      hsrc.hDelta_pos hsrc.hDelta_lt hσ1
  change 27 * (1 - Δ) / (32 * σ) ≤
    1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 +
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K)
  have ht : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := hExcess
  calc
    27 * (1 - Δ) / (32 * σ) = (1 - Δ) / σ - 5 * (1 - Δ) / (32 * σ) := by ring
    _ ≤ 1 - c - 5 * (1 - Δ) / (32 * σ) := by linarith [hGap]
    _ ≤ 1 - c - (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K + ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) := by linarith [ht]
    _ = 1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 + caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeLogUniform

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

theorem exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log D →
        K ^ 2 * sourceSigma D d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma D d) *
            Real.log (Real.log D) /
            (Real.log D) ^ (1 - Δ) ≤ 1 := by
  let η : ℝ := 1 - Δ - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η]
    linarith [hsrc.h14_4]
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  have hinvd : 1 / d ≤ 1 := by
    have hd7 : 7 < d := by
      have hβ : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
      have hβlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
      have hquot : 7 < 7 / (1 - Δ) := by
        apply (lt_div_iff₀ hβ).2
        nlinarith
      exact hquot.trans hsrc.h14_1
    have hd1 : 1 < d := by linarith
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd1
    norm_num at h ⊢
    exact h.le
  have hdom0 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hδ).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max (Real.exp 1) (max (Real.log 27) 2)) Xlog
  have hC1min : 1 ≤ C1min := by
    exact (Real.one_le_exp (by norm_num)).trans
      ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
        (le_max_left _ _))
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 K D hC1 hK hD2 hlarge
  let x : ℝ := Real.log D
  let q : ℝ := Real.log x
  let ell : ℝ := Real.log (Real.log (27 * D))
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1min.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1.trans_lt hxC1
  have hxe : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
      (le_max_left _ _)).trans_lt hxMin
  have hx27 : Real.log 27 ≤ x :=
    ((le_max_left (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx2 : 2 ≤ x :=
    ((le_max_right (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx : 0 < x := (Real.exp_pos 1).trans hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxe.le
  have hq1 : 1 ≤ q := by
    dsimp [q]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe.le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    dsimp [x]
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hinnerPos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    positivity
  have hell : 0 < ell := by
    dsimp [ell]
    apply Real.log_pos
    rw [hlog27D]
    have h27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinnerLower : x ≤ Real.log (27 * D) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hellLower : q ≤ ell := by
    dsimp [q, ell]
    exact Real.strictMonoOn_log.monotoneOn hx hinnerPos hinnerLower
  have hell1 : 1 ≤ ell := hq1.trans hellLower
  have hinnerUpper : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hellUpper : ell ≤ 2 * q := by
    have h := Real.log_le_log hinnerPos hinnerUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    have hlog2le : Real.log 2 ≤ q := by
      dsimp [q]
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    dsimp [ell, q] at h ⊢
    linarith
  have hsigma : 0 < sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    positivity
  have hsigma1 : 1 ≤ sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    have hxp : 1 ≤ x ^ (1 / d) := Real.one_le_rpow hx1 (by positivity)
    have hxp0 : 0 ≤ x ^ (1 / d) := Real.rpow_nonneg hx.le _
    nlinarith [mul_le_mul hxp hell1 zero_le_one hxp0]
  have hlogScalar0 : 0 ≤ Real.log (Real.exp 1 * sourceSigma D d) := by
    apply Real.log_nonneg
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul hexp1 hsigma1 zero_le_one (Real.exp_pos 1).le]
  have hlogScalar : Real.log (Real.exp 1 * sourceSigma D d) ≤ 3 * q := by
    have hlogell : Real.log ell ≤ ell - 1 := Real.log_le_sub_one_of_pos hell
    have hexpand : Real.log (Real.exp 1 * sourceSigma D d) =
        1 + (1 / d) * q + Real.log ell := by
      rw [Real.log_mul (Real.exp_ne_zero 1) hsigma.ne', Real.log_exp]
      dsimp [sourceSigma]
      rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hell.ne',
        Real.log_rpow hx]
      rw [show Real.log x = q by rfl]
      ring
    rw [hexpand]
    have hterm : (1 / d) * q ≤ q := mul_le_of_le_one_left hq.le hinvd
    linarith
  have hellcube : ell ^ 3 ≤ 8 * q ^ 3 := by
    calc
      ell ^ 3 ≤ (2 * q) ^ 3 := by gcongr
      _ = 8 * q ^ 3 := by ring
  have hpacket : ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
      32 * q ^ 5 := by
    calc
      ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
          (8 * q ^ 3) * (3 * q) * q := by gcongr
      _ ≤ 32 * q ^ 5 := by nlinarith [sq_nonneg (q ^ 2)]
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1min.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKΘ.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hp
  have hlogpow : 32 * q ^ 5 ≤ x ^ δ := by
    have hXlogMin : Xlog ≤ C1min := le_max_right _ _
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (5 : ℝ)| ≤ (1 / 32) * |x ^ δ| at h
    rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    norm_num [Real.rpow_natCast] at h
    nlinarith
  have hxpow3 : (x ^ (1 / d)) ^ 3 = x ^ (3 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hfront : x ^ (2 / Θ) * x ^ (3 / d) /
      x ^ (1 - Δ) = x ^ (-η) := by
    rw [← Real.rpow_add hx, div_eq_mul_inv, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    congr 1
    dsimp [η]
    ring
  have halgebra :
      K ^ 2 * sourceSigma D d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma D d) * q /
          x ^ (1 - Δ) =
        (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
          (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
    dsimp [sourceSigma, ell]
    rw [mul_pow, hxpow3]
    ring
  rw [show Real.log (Real.log D) = q by rfl,
    show Real.log D = x by rfl, halgebra]
  have hright0 : 0 ≤ ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q := by
    positivity
  have hden0 : 0 < x ^ (1 - Δ) := Real.rpow_pos_of_pos hx _
  calc
    (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) ≤
      (x ^ (2 / Θ) * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
          gcongr
    _ = x ^ (-η) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by rw [hfront]
    _ ≤ x ^ (-η) * (32 * q ^ 5) := by gcongr
    _ ≤ x ^ (-η) * x ^ δ := by gcongr
    _ = x ^ (-δ) := by
      rw [← Real.rpow_add hx]
      congr 1
      dsimp [δ]
      linarith
    _ ≤ x ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = 1 := by simp

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIOddSuccessorSameC

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem caseII_sameC_of_relative_and_endpoint_gap
    {sourceSum V B₀ finiteLayer scale bracket : ℝ}
    (hB₀ : B₀ ≤ V * (scale * (1 - bracket)))
    (hrelative : sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket)) :
    sourceSum ≤ V * (finiteLayer + scale) := by
  calc
    sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket) := hrelative
    _ ≤ V * (scale * (1 - bracket)) +
          V * (finiteLayer + scale * bracket) := add_le_add_left hB₀ _
    _ = V * (finiteLayer + scale) := by ring

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIEndpointGap

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

noncomputable def caseIIOddClaim145Endpoint
    (S : BoundingSieve) (d : ℝ) (N D : ℕ) : ℝ :=
  suzukiActualT S N D
    ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊

end MathlibNt.SieveTheory

end

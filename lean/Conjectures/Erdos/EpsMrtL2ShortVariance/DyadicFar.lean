import Conjectures.Erdos.EpsMrtL2ShortVariance.AtypicalPairs
import Conjectures.Erdos.EpsMrtL2ShortVariance.AuxiliaryEnergy
import Conjectures.Erdos.EpsMrtL2ShortVariance.BandCount
import Conjectures.Erdos.EpsMrtL2ShortVariance.Masks
import Conjectures.Erdos.EpsMrtL2ShortVariance.SelectedSamples

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

private theorem typical_cut_polynomial (J : ℕ) (pSet : ℕ → Finset ℕ) (f : ℕ → ℂ)
    (N : ℕ) (t : ℝ) :
    angularMellinPolynomial (Ioc N (2 * N)) f t -
      angularMellinPolynomial (Ioc N (2 * N)) (mrtTypicalCoefficient (range J) pSet f) t =
      angularMellinPolynomial ((Ioc N (2 * N)).filter (fun n => ¬mrtTypical (range J) pSet n)) f t := by
  rw [← angularMellinPolynomial_sub]
  unfold angularMellinPolynomial
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : mrtTypical (range J) pSet n <;> simp [mrtTypicalCoefficient, hn]

private theorem auxiliary_extend_typical (J : ℕ) (pSet : ℕ → Finset ℕ) (Q : Finset ℕ)
    (f : ℕ → ℂ) :
    let p' := fun j => if j = J then Q else pSet j
    mrtTypicalCoefficient (insert J (range J)) p' f =
      fun n => if ¬mrtPrimeAvoids Q n then mrtTypicalCoefficient (range J) pSet f n else 0 := by
  dsimp only
  funext n
  have he : mrtTypical (insert J (range J)) (fun j => if j = J then Q else pSet j) n ↔
      ¬mrtPrimeAvoids Q n ∧ mrtTypical (range J) pSet n := by
    unfold mrtTypical
    rw [forall_mem_insert]
    simp only [ite_true]
    unfold mrtPrimeAvoids
    push Not
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    by_cases hj : j ∈ range J
    · have hnJ : j ≠ J := (mem_range.mp hj).ne
      simp [hj, hnJ]
    · simp [hj]
  simp only [mrtTypicalCoefficient, he, ite_and]

private theorem auxiliary_extend_disjoint {J : ℕ} {pSet : ℕ → Finset ℕ} {Q : Finset ℕ}
    (hD : Set.PairwiseDisjoint (range J : Set ℕ) pSet)
    (hQ : ∀ i ∈ range J, Disjoint Q (pSet i)) :
    Set.PairwiseDisjoint (insert J (range J) : Finset ℕ) (fun j => if j = J then Q else pSet j) := by
  intro i hi j hj hij
  change i ∈ insert J (range J) at hi
  change j ∈ insert J (range J) at hj
  change Disjoint (if i = J then Q else pSet i) (if j = J then Q else pSet j)
  rcases mem_insert.mp hi with rfl | hi
  · have hj' := (mem_insert.mp hj).resolve_left hij.symm
    simpa only [ite_true, ite_eq_right hij.symm] using hQ j hj'
  · have hi' : i ≠ J := (mem_range.mp hi).ne
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [ite_eq_right hi', ite_true] using (hQ i hi).symm
    · have hj' : j ≠ J := (mem_range.mp hj).ne
      simpa only [ite_eq_right hi', ite_eq_right hj', Function.onFun] using hD hi hj hij

private theorem log_cofactor_scale {X N : ℝ} (hX : 2 ≤ X) (hN : 1 < N) (hNX : N ≤ 2 * X) :
    (Real.log X) ^ (-(81 / 2000 : ℝ)) ≤ 2 * (Real.log N) ^ (-(81 / 2000 : ℝ)) := by
  have hx : 0 < Real.log X := Real.log_pos (by linarith)
  have hn : 0 < Real.log N := Real.log_pos hN
  have hlog := Real.log_le_log (show 0 < N by linarith) hNX
  rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at hlog
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
  have hh : Real.log N / 2 ≤ Real.log X := by linarith
  calc
    _ ≤ (Real.log N / 2) ^ (-(81 / 2000 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num)
    _ = (2 : ℝ) ^ (81 / 2000 : ℝ) * (Real.log N) ^ (-(81 / 2000 : ℝ)) := by
      rw [Real.div_rpow hn.le (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
        div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

set_option maxHeartbeats 1700000 in
theorem dyadic_far_energy :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ),
      N₀ ≤ N → X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
      ∀ P Q : ℝ, 2 * Real.exp 1 ≤ P → 2 ≤ Real.log P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      let L := Real.log (N : ℝ)
      let J := mellinBandCount Q (Real.sqrt L) hQ
      let R := mrtBaseResolution P Q (1 / 12)
      8 ≤ J → 2 ≤ R → R ≤ L ^ (1250 : ℝ) →
      8192 * (Real.log (Real.log Q) + 1) ≤ (1 / 12 : ℝ) * Real.log P →
      ∀ (H : ℝ) (Δ : ℕ), 1 ≤ H → H ^ 2 ≤ (Δ : ℝ) → Real.log (Δ : ℝ) ≤ P * Real.log 2 →
      ∀ (f : ℕ → ℂ), f 1 = 1 → (∀ n, ‖f n‖ ≤ 1) → Multiplicative f →
      ∀ t₀ : ℝ, |t₀| ≤ X →
      (∀ u : ℝ, |u| ≤ X → distanceSquared f ⌊4 * X⌋₊ t₀ ≤ distanceSquared f ⌊4 * X⌋₊ u) →
      ∀ (E : Set ℝ) (T : ℝ), MeasurableSet E → 0 < T → T ≤ X / 2 → E ⊆ Set.Ioc (-T) T →
      (∀ t ∈ E, Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t₀ ∨
        Real.log (4 * X) ^ 8 + 1 ≤ |t - t₀|) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2 * N)) f t‖ ^ 2) ≤
        C * ((Real.log P / Real.log Q) ^ 2 + 1 / L ^ (1 / 50 : ℝ) + 1 / H +
          T / N + 1 / P + (1 + T * Q / N) / R) := by
  obtain ⟨Cₐ, hCₐ, hAux⟩ := auxiliary_typical_energy
  obtain ⟨Cᵦ, hCᵦ, hAuxBad⟩ := auxiliary_missing_density
  obtain ⟨Cₚ, hCₚ, hPair⟩ := atypical_shift_count
  obtain ⟨C𝒸, hC𝒸, hCof⟩ := typical_cofactor_away_from_center
  let V := 2 * Cₐ * (1 + (2 * C𝒸) ^ 2) + 48 * Real.exp 1 * Cᵦ
  let C := 4 * V + 100000 * Real.exp 2 + 100 * Real.exp 1 * (1 + Cₚ)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hAux.and (hAuxBad.and (hPair.and
    ((tendsto_natCast_atTop_atTop.eventually selected_band_samples).and
      ((hlog.eventually (selected_mask_count_subpower (η := 1 / 10000) (by norm_num))).and
        ((hlog.eventually auxiliary_ranges).and ((hlog.eventually_ge_atTop 4).and
          (eventually_ge_atTop (2 : ℕ)))))))))
  refine ⟨C, N₀, by unfold C V; positivity, ?_⟩
  filter_upwards [hCof, eventually_ge_atTop (2 : ℝ)] with X hCof hX
  intro N hN hNX hXN P Q hP hLP hPQ hQ
  dsimp only
  let L := Real.log (N : ℝ)
  let J := mellinBandCount Q (Real.sqrt L) hQ
  let D := canonicalMellinBands P Q (1 / 12)
  let R := mrtBaseResolution P Q (1 / 12)
  obtain ⟨hAux, hAuxBad, hPair, hSamples, hMask, hRange, hL, hN₂⟩ := hN₀ N hN
  intro hJ hR hRcap hRbudget H Δ hH hΔ hΔlog f hf₁ hf hfm t₀ ht₀ hmin E T hEm hT hTX hET hsep
  have hNr₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : 0 < N := by omega
  have hNr : 0 < (N : ℝ) := by linarith
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hTN : T ≤ (N : ℝ) := hTX.trans hNX
  have hTdiv : T / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hTN
  change 8 ≤ J at hJ
  have hJpos : 0 < J := by omega
  have hP₂ : 2 ≤ P := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hvalid := canonicalMellinBands_valid (η := 1 / 12) hP hPQ (by linarith : 1 < Real.log P)
    hR (selected_mellin_bands_fit Q (N : ℝ) hQ hNr hL)
  have hfB : OneBounded f := fun n _ => hf n
  let W := mrtTypicalCoefficient (range J) D.primes f
  let U := E ∩ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J
  have hUm : MeasurableSet U :=
    hEm.inter (mrt_no_small_band_measurable _ _ _ (D.polynomial_continuous f) _)
  have hUE : U ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans hET
  have hUC (S : Finset ℝ) (hSU : ∀ t ∈ S, t ∈ U)
      (hSS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
      (S.card : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) :=
    hSamples P Q (by linarith) hQ hJ hR hRcap f hfB S
      (fun t ht => (abs_le.mpr ⟨(hUE (hSU t ht)).1.le, (hUE (hSU t ht)).2⟩).trans hTN)
      hSS (fun t ht => (hSU t ht).2)
  let Qₐ := auxiliaryPrimes L
  let Rₐ := auxiliaryResolution L
  let K := mrtLogBins Rₐ (auxiliaryLower L) (auxiliaryUpper L)
  let pSet := fun j => if j = J then Qₐ else D.primes j
  have hPr : ∀ j ∈ insert J (range J), ∀ p ∈ pSet j, p.Prime := by
    intro j hj p hp
    rcases mem_insert.mp hj with rfl | hj
    · simp only [pSet, ite_true] at hp
      exact mrtPrimeBand_prime hp
    · simp only [pSet, ite_eq_right (mem_range.mp hj).ne] at hp
      exact hvalid.prime j hj p hp
  have hSep : ∀ i ∈ range J, Disjoint Qₐ (D.primes i) := by
    intro i hi
    have ha : Real.sqrt L < L ^ auxiliaryAlpha := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < L)
        (show (1 / 2 : ℝ) < auxiliaryAlpha by norm_num [auxiliaryAlpha])
    apply disjoint_left.mpr
    intro p hp hp'
    have hlo := (mrtPrimeBand_bounds (by linarith [hRange.1]) (by linarith [hRange.1, hRange.2.1]) hp).1
    have hU := mellinBandCount_good Q (Real.sqrt L) hQ (mem_range.mp hi)
    have hhi := (mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp').2
    change auxiliaryLower L < (p : ℝ) at hlo
    exact (not_lt_of_ge ((hhi.trans hU).trans (Real.exp_le_exp.mpr ha.le))) hlo
  have hpSet : pSet J = Qₐ := by simp [pSet]
  have herase : (insert J (range J)).erase J = range J := by simp
  have hW : mrtTypicalCoefficient ((insert J (range J)).erase J) pSet f = W := by
    rw [herase]
    funext n
    have he : mrtTypical (range J) pSet n ↔ mrtTypical (range J) D.primes n := by
      unfold mrtTypical
      apply forall_congr'
      intro i
      by_cases hi : i ∈ range J
      · simp [hi, pSet, (mem_range.mp hi).ne]
      · simp [hi]
    exact if_congr he rfl rfl
  have hMask' : (2 : ℝ) ^ J ≤ L ^ (1 / 20000 : ℝ) := by
    have hh := hMask Q hQ
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm J 2, ← Real.rpow_mul_natCast hL₀.le]
    norm_num
    exact hh
  have hb₀ : ∀ k ∈ K, ∀ t ∈ U, ‖mrtCofactorPolynomial Qₐ
      (mrtTypicalCoefficient ((insert J (range J)).erase J) pSet f) N (mrtPrimeLogLower Rₐ k) t‖ ≤
      (2 * C𝒸) * L ^ (-(809 / 20000 : ℝ)) := by
    intro k hk t ht
    let a := mrtPrimeLogLower Rₐ k
    have hRₐ : 0 < Rₐ := Real.rpow_pos_of_pos hL₀ _
    have ha₁ : 1 ≤ a := mrt_prime_log_lower_one hRₐ k
    have ha : a ≤ (N : ℝ) ^ (1 / 60 : ℝ) := by
      have haQ := mrt_prime_log_lower_le_upper hRₐ (by linarith [hRange.1, hRange.2.1])
        (mem_Icc.mp hk).2
      exact haQ.trans (hRange.2.2.trans_eq (by rw [Real.rpow_def_of_pos hNr]; congr 1; ring))
    have haX : a ≤ X ^ (1 / 10 : ℝ) := by
      have hXX : (N : ℝ) ≤ X ^ 2 := by
        have hx := mul_nonneg (show 0 ≤ X - 2 by linarith) (show 0 ≤ X by linarith)
        nlinarith only [hXN, hx]
      calc
        _ ≤ (X ^ (2 : ℕ)) ^ (1 / 60 : ℝ) := ha.trans (Real.rpow_le_rpow hNr.le hXX (by norm_num))
        _ ≤ _ := by
          rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ X)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have htX := (abs_le.mpr ⟨(hUE ht).1.le, (hUE ht).2⟩).trans hTX
    have hb := hCof f hf₁ hfm hfB t₀ ht₀ hmin N a hNX hXN ha₁ haX (range J) D.primes Qₐ
      hvalid.prime (fun _ hp => mrtPrimeBand_prime hp) t htX (hsep t ht.1)
    rw [hW]
    calc
      _ ≤ (2 : ℝ) ^ J * C𝒸 * (Real.log X) ^ (-(81 / 2000 : ℝ)) := by simpa only [card_range] using hb
      _ ≤ L ^ (1 / 20000 : ℝ) * C𝒸 * (2 * L ^ (-(81 / 2000 : ℝ))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hMask' hC𝒸.le) (log_cofactor_scale hX hNr₁ hXN)
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
          (mul_nonneg (Real.rpow_nonneg hL₀.le _) hC𝒸.le)
      _ = _ := by
        rw [show L ^ (1 / 20000 : ℝ) * C𝒸 * (2 * L ^ (-(81 / 2000 : ℝ))) =
          (2 * C𝒸) * (L ^ (1 / 20000 : ℝ) * L ^ (-(81 / 2000 : ℝ))) by ring,
          ← Real.rpow_add hL₀]
        norm_num
  have hau := hAux (insert J (range J)) pSet J (mem_insert_self _ _) hpSet hPr
    (auxiliary_extend_disjoint hvalid.disjoint hSep) f hfm hfB U T (2 * C𝒸)
    hUm hT hTN (by positivity) hUE hUC hb₀
  have hAuxF : (∀ n, ‖W n‖ ≤ 1) := by
    intro n
    by_cases hn : mrtTypical (range J) D.primes n <;> simp [W, mrtTypicalCoefficient, hn, hf n]
  have hrestrict := angularMellin_energy_of_restriction
    (fun n => ¬mrtPrimeAvoids Qₐ n) W hAuxF hNpos hT hUE
  have hcut : (fun n => @ite ℂ (¬mrtPrimeAvoids Qₐ n) (Classical.propDecidable _) (W n) 0) =
      mrtTypicalCoefficient (insert J (range J)) pSet f := by
    calc
      _ = (fun n => if ¬mrtPrimeAvoids Qₐ n then W n else 0) := by
        funext n
        by_cases hn : mrtPrimeAvoids Qₐ n <;> simp [hn]
      _ = _ := (auxiliary_extend_typical J D.primes Qₐ f).symm
  rw [hcut, mul_div_assoc] at hrestrict
  simp only [not_not] at hrestrict
  have hUenergy : (∫ t in U, ‖angularMellinPolynomial (Ioc N (2 * N)) W t‖ ^ 2) ≤
      V / L ^ (1 / 50 : ℝ) := by
    have hh := hAuxBad N
    have hc : (↑(((Ioc N (2 * N)).filter
        (mrtPrimeAvoids Qₐ)).card) : ℝ) / N ≤ Cᵦ / L ^ (1 / 50 : ℝ) := by
      simpa only [two_mul, Qₐ, auxiliaryPrimes] using hh
    have hm := mul_le_mul
      (show 16 * Real.exp 1 * (T / (N : ℝ) + 2) ≤ 48 * Real.exp 1 from by
        nlinarith only [mul_le_mul_of_nonneg_left hTdiv (Real.exp_pos 1).le])
      hc (by positivity) (by positivity)
    calc
      _ ≤ _ := hrestrict
      _ ≤ 2 * (Cₐ * (1 + (2 * C𝒸) ^ 2) / L ^ (1 / 50 : ℝ)) +
          48 * Real.exp 1 * (Cᵦ / L ^ (1 / 50 : ℝ)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hau (by norm_num)) hm
      _ = _ := by unfold V; ring
  let S := (Ioc N (2 * N)).filter (fun n => ¬mrtTypical (range J) D.primes n)
  let rho := Cₚ * (Real.log P / Real.log Q) ^ 2 + 2 / L ^ (1 / 50 : ℝ)
  have hPair' (d : ℕ) (hd : 0 < d) (hdΔ : d ≤ Δ) :
      (positiveShiftCount S d : ℝ) ≤ N * rho :=
    hPair P Q (1 / 12) hP₂ (by linarith) hPQ hQ d hd
      ((Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdΔ)).trans hΔlog)
  have hSenergy := pair_count_mellin_energy S f hNpos (filter_subset _ _) hfB hH hΔ
    (show 0 ≤ rho by unfold rho; positivity) hT.le hTN hPair'
  have hmain := canonical_mellin_energy_bound hJpos hP hLP hPQ (by norm_num : 0 < (1 / 12 : ℝ))
    (by norm_num : (1 / 12 : ℝ) ≤ 1 / 12) hRbudget hR hNpos
    (selected_mellin_bands_fit Q (N : ℝ) hQ hNr hL) f hfm hfB hT hEm hET
  have he := mrt_restricted_energy_split (angularMellinPolynomial (Ioc N (2 * N)) f)
    (angularMellinPolynomial (Ioc N (2 * N)) W) (angularMellinPolynomial_continuous _ _)
    (angularMellinPolynomial_continuous _ _) hT.le hET
  have hecut (t : ℝ) : angularMellinPolynomial (Ioc N (2 * N)) f t -
      angularMellinPolynomial (Ioc N (2 * N)) W t = angularMellinPolynomial S f t :=
    typical_cut_polynomial J D.primes f N t
  simp_rw [hecut] at he
  have hR₀ : 0 < R := by linarith
  have hQ₀ : 0 ≤ Q := by linarith [hPQ, hP₂]
  have hP₀ : 0 < P := by linarith
  have hE₀ : 2816 * Real.exp 1 * (T / (N : ℝ) + 1) * (8 / P + 4 / R) ≤
      2816 * Real.exp 1 * (2 * (8 / P + 4 / R)) := by
    rw [mul_assoc (2816 * Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (by gcongr; linarith) (by positivity)
  have hPterm : 2 * (T / (N : ℝ) + 1) / P ≤ 4 / P :=
    div_le_div_of_nonneg_right (by linarith) hP₀.le
  have hmain' : (∫ u in E, ‖angularMellinPolynomial (Ioc N (2 * N)) W u‖ ^ 2) ≤
      V / L ^ (1 / 50 : ℝ) + 2816 * Real.exp 1 * (2 * (8 / P + 4 / R)) +
        1024 * Real.exp 2 * (T * Q / N + 1) * R⁻¹ + 4 / P :=
    hmain.trans (add_le_add (add_le_add (add_le_add hUenergy hE₀) le_rfl) hPterm)
  have hXt : 1 / R ≤ (1 + T * Q / N) / R :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR₀.le
  apply he.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hSenergy (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hmain' (by norm_num : (0 : ℝ) ≤ 2))).trans
  let rateBand := (Real.log P / Real.log Q) ^ 2
  let rateLog := 1 / L ^ (1 / 50 : ℝ)
  let rateLength := 1 / H
  let rateTime := T / (N : ℝ)
  let ratePrime := 1 / P
  let rateMesh := (1 + T * Q / N) / R
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have hExp₀ := (Real.exp_pos 1).le
  have hExp₂ := (Real.exp_pos 2).le
  have hExp : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hExp₁ := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
  have hPair₀ := mul_nonneg hExp₀ hCₚ.le
  have hBand : 40 * Real.exp 1 * Cₚ ≤ C := by
    unfold C
    nlinarith only [hV₀, hExp₀, hExp₂, hPair₀]
  have hLog : 80 * Real.exp 1 + 2 * V ≤ C := by
    unfold C
    nlinarith only [hV₀, hExp₀, hExp₂, hPair₀]
  have hLength : 36 * Real.exp 1 ≤ C := by
    unfold C
    nlinarith only [hV₀, hExp₀, hExp₂, hPair₀]
  have hTime : 4 * Real.exp 1 ≤ C := by linarith only [hLength, hExp₀]
  have hPrime : 90112 * Real.exp 1 + 8 ≤ C := by
    unfold C
    nlinarith only [hV₀, hExp₀, hExp, hExp₁, hPair₀]
  have hMesh : 45056 * Real.exp 1 + 2048 * Real.exp 2 ≤ C := by
    unfold C
    nlinarith only [hV₀, hExp₀, hExp₂, hExp, hPair₀]
  have hMesh' : 45056 * Real.exp 1 * (1 / R) + 2048 * Real.exp 2 * rateMesh ≤ C * rateMesh := by
    calc
      _ ≤ 45056 * Real.exp 1 * rateMesh + 2048 * Real.exp 2 * rateMesh := by
        exact add_le_add (mul_le_mul_of_nonneg_left hXt (by positivity)) le_rfl
      _ = (45056 * Real.exp 1 + 2048 * Real.exp 2) * rateMesh := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMesh (by unfold rateMesh; positivity)
  calc
    _ = 40 * Real.exp 1 * Cₚ * rateBand + (80 * Real.exp 1 + 2 * V) * rateLog +
        36 * Real.exp 1 * rateLength + 4 * Real.exp 1 * rateTime +
        (90112 * Real.exp 1 + 8) * ratePrime +
        (45056 * Real.exp 1 * (1 / R) + 2048 * Real.exp 2 * rateMesh) := by
      dsimp only [rho, rateBand, rateLog, rateLength, rateTime, ratePrime, rateMesh]
      ring
    _ ≤ C * rateBand + C * rateLog + C * rateLength + C * rateTime +
        C * ratePrime + C * rateMesh := by
      apply add_le_add _ hMesh'
      gcongr
    _ = _ := by
      change _ = C * (rateBand + rateLog + rateLength + rateTime + ratePrime + rateMesh)
      ring

end

end MrtShortVariance

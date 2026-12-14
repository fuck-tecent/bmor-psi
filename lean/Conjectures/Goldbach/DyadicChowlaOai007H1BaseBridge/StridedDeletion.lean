import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.OddPrimeBijection
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai35
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai37

/-!
Uniform-in-s deletion cost estimate for shifts h = 2^s with excluded prime set E = {2}.
Adapts CanonicalShiftedDeletion from OpenAI Family 007 (openai/math commit 231fff3d,
Apache License 2.0) using the odd-prime residue bijection for prohibited density.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_strided_canonical_rare_deletion
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W C : ℝ) (_hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL (by linarith) (dyadicExcluded_dvd s)
      let padding := canonicalPairPadding Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) padding
          site (a + x.val)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_shifted_actual_prohibited_deletion_uniform hP
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  have hWone : 1 ≤ W := by linarith
  let E : Finset ℕ := {2}
  filter_upwards [hb E W C hW hC, hP.eventually_strided_prohibited_density_uniform W hWone,
    hP.eventually_actual_pool_masses E W hWone, eventually_ge_atTop (4800 : ℝ)]
      with L hb hd hm hlarge
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hWone (dyadicExcluded_dvd s)
  let padding := canonicalPairPadding Q M eligible
  let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hWone (dyadicExcluded_dvd s)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (prime_trace_degree_budget W L hWone hL).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hjle : (J : ℝ) ≤ ((J + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J M
    exact hjle.trans hJM
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card (2 ^ s) J M E (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) (dyadicExcluded_dvd s)
      hL hη hηone he
  have hpadding (d : ℕ) (_hd : d ∈ primeTupleDivisors P) :
      padding d ⊆ retainedPrimeDivisors data.Q := by
    intro q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  have hqdegree (d : ℕ) (_hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    have hM : q.primeFactors.card ≤ M := (mem_filter.mp (mem_filter.mp hq).1).2
    have hMr : (q.primeFactors.card : ℝ) ≤ M := by exact_mod_cast hM
    exact hMr.trans (prime_trace_degree_budget W L hWone hL).2
  have hpairs (d : ℕ) (hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (d, q) ∈ data.pairs := by
    have hmf := mem_filter.mp hq
    have hq' := mem_filter.mp hmf.1
    exact (actualProhibitedPrimeFamily_pairs (2 ^ s) J M E (L ^ (199 / 200 : ℝ)) W L eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) (dyadicExcluded_dvd s) d q).mpr
      ⟨hd, hq'.1, hq'.2, hmf.2⟩
  intro T hT hTcap site a N hN
  have ht := hb (2 ^ s) M ⌊Real.exp L⌋₊ ⌊L ^ (1 / 10 : ℝ)⌋₊ (J + M) data rfl rfl hB
    hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair data.whole_factor_card_le
    (hd hL eligible s) hJ (primeTupleDivisors P) subset_rfl padding hpadding hqdegree hpairs
    T hT hTcap site a N hN
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hT)
    (Real.exp_pos (-(L ^ 9))).le
  linarith

theorem ModFiveThetaInput.eventually_strided_variable_rare_deletion
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W C : ℝ) (_hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, uniformAverage (fun x : Fin (N j) =>
        shiftedProhibitedRow
          (canonicalTraceFamily (2 ^ s) E W L (eligible j) hL (by linarith) (dyadicExcluded_dvd s))
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) (canonicalPairPadding Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hP.eventually_strided_canonical_rare_deletion hBr
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  filter_upwards [hb W C hW hC] with L hb
  intro s hL η hη hηone bins eligible he hbins
  dsimp only
  intro site a N hN
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  let T : ℝ := bins.card
  let E : Finset ℕ := {2}
  let cost := fun j : ℤ => uniformAverage (fun x : Fin (N j) =>
    shiftedProhibitedRow
      (canonicalTraceFamily (2 ^ s) E W L (eligible j) hL (by linarith) (dyadicExcluded_dvd s))
      ⌊L ^ (1 / 10 : ℝ)⌋₊
      (primeTupleDivisors (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
      (canonicalPairPadding (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊ (eligible j))
      (site j) (a j + x.val))
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have heach (j : ℤ) (hj : j ∈ bins) : T * cost j ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) :=
    hb s hL η hη hηone (eligible j) (he j hj) T hT.le hbins (site j) (a j) (N j) (hN j hj)
  have hsum : T * (∑ j ∈ bins, cost j) ≤
      T * (Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, (Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  exact le_of_mul_le_mul_left hsum hT

theorem BravermanDepth22Input.eventually_strided_shifted_source_deletion_uniform
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W Cbins : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ Cbins),
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η K : ℝ), 0 < η → η ≤ 1 → 0 < K →
      ∀ (bins : Finset ℤ) (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop),
      (bins.card : ℝ) ≤ Real.exp (Cbins * Real.log L) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      canonicalShiftedSourceDeletion (2 ^ s) E W L η K hL (by linarith) (dyadicExcluded_dvd s)
          bins c eligible site a N /
        (paddingTiltNormalizer (paddingPrimeSupply E L) * ∏ j, primeHarmonicMass (P j)) ≤
        (2 : ℝ) ^ J * (C / K + L ^ (-100 : ℝ) + Real.exp (-2 * W * J)) +
          2 * Real.exp (-L ^ (9 / 10 : ℝ)) := by
  obtain ⟨Ap, hAp, hp⟩ := hBr.eventually_shifted_padding_deletion_uniform hP
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_shifted_tuple_degree_deletion
  obtain ⟨Ar, hAr, hr⟩ := hP.eventually_strided_variable_rare_deletion hBr
  let A := Ap + Ad + Ar
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro W Cbins hW hC
  let E : Finset ℕ := {2}
  obtain ⟨Cp, hCp, hp⟩ := hp E
  refine ⟨Cp, hCp, ?_⟩
  filter_upwards [hp, hd, hr W Cbins hW hC, hP.eventually_actual_pool_masses E W (by linarith),
    eventually_deletion_comparison_error Cbins hC, eventually_ge_atTop (4800 : ℝ)]
      with L hp hd hr hm herr hlarge
  intro s hL η K hη hηone hK bins c eligible hbins helig hbin site a N hN
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let D := primeTupleDivisors P
  let data := canonicalTraceFamily (2 ^ s) E W L (fun _ _ => False) hL (by linarith) (dyadicExcluded_dvd s)
  let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L (fun _ _ => False) hL (by linarith)
    (dyadicExcluded_dvd s)
  let bad := fun j n => ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (canonicalTraceFamily (2 ^ s) E W L (eligible j) hL (by linarith)
      (dyadicExcluded_dvd s)).pairs) n
  let S := paddingTiltNormalizer Q
  let V := ∏ j, primeHarmonicMass (P j)
  let pad := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q
      ((a j + x.val : ℤ) + site j d q))
  let deg := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
    uniformAverage (fun x : Fin (N j) =>
      positiveDegreeCost (primeTuplePool P) d.primeFactors W q ((a j + x.val : ℤ) + site j d q))
  let rare := ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
    uniformAverage (fun x : Fin (N j) => actualPaddingCoefficient q *
      positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
        if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
          then 1 else 0)
  have hN' (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hN j hj)
  have hprime : ∀ j, ∀ p ∈ P j, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l) :=
    centeredPrimeBands_disjoint _ _ _ _ (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hx := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hx
    rw [hempty] at hx
    norm_num [primeHarmonicMass] at hx
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have ht := (prime_trace_degree_budget W L (by linarith) hL).1
    have hj : (J : ℝ) ≤ ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right J ⌊100 * Real.log L⌋₊
    have hl : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact hj.trans (ht.trans (by nlinarith))
  have hR : R ⊆ retainedPrimeDivisors data.Q := filter_subset _ _
  have hdegree : ∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    intro q hq
    have hx : (q.primeFactors.card : ℝ) ≤ (⌊100 * Real.log L⌋₊ : ℝ) := by
      exact_mod_cast (mem_filter.mp hq).2
    exact hx.trans (prime_trace_degree_budget W L (by linarith) hL).2
  have hpad := hp (2 ^ s) J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data rfl hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint hJ D subset_rfl R hR hdegree
      bins η K c hη hηone hK site a N (hN' Ap (by dsimp [A]; omega))
  have hdeg := hd (2 ^ s) J ⌊100 * Real.log L⌋₊ ⌊Real.exp L⌋₊ data hB hpool
    (Nat.floor_le (Real.exp_pos _).le) P rfl hprime hdisjoint W hW
      (fun j => (hm.2.1 j).2.1) hJ
      (by have ht := primeSupplyCount_mul_bound W L (by linarith) hL; nlinarith [Real.log_nonneg hL])
      D subset_rfl R hR hdegree bins η c hη site a N (hN' Ad (by dsimp [A]; omega))
  have hrare := hr s hL η hη hηone bins eligible helig hbins site a N
    (hN' Ar (by dsimp [A]; omega))
  have hrare' : rare ≤ Real.exp (-L ^ (9 / 10 : ℝ)) +
      bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
    simpa only [shiftedProhibitedRow, uniformAverage_finset_sum, canonicalPairPadding] using hrare
  have hS : 1 ≤ S := paddingTiltNormalizer_one_le Q
  have hV : 1 ≤ V := by
    apply one_le_prod₀
    intro j _
    exact (hm.2.1 j).1
  have hDcard : (D.card : ℝ) ≤ Real.exp (2 * L) := by
    have hc : D.card ≤ Fintype.card ((j : Fin J) → P j) := by
      exact (card_image_le).trans_eq card_univ
    have ht := primeTuple_card_le P hprime hdisjoint ⌊Real.exp (2 * L)⌋₊ (fun d =>
      centeredPrimeTuple_upper E _ W L J
        (Real.rpow_pos_of_pos (zero_le_one.trans_lt (by linarith)) _) (by linarith)
        (primeSupplyScale_endpoint W L (by linarith) hL) (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact (show (D.card : ℝ) ≤ (⌊Real.exp (2 * L)⌋₊ : ℝ) by exact_mod_cast hc.trans ht).trans
      (Nat.floor_le (Real.exp_pos _).le)
  have herror := herr bins.card D.card R.card S V (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hbins hDcard (boundedPaddingDivisors_card E L hL) hS hV
  have hsplit := shifted_source_deletion_split (primeTuplePool P) Q D R bins η c L K W
    eligible bad (fun j hj d _ q _ => hbin j hj d q) site a N
  have hpad' : pad ≤ S * V * (2 : ℝ) ^ J * (Cp / K + L ^ (-100 : ℝ)) +
      2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change pad / S ≤ (2 : ℝ) ^ J * V * (Cp / K + L ^ (-100 : ℝ)) +
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9))) / S at hpad
    have hx := (div_le_iff₀ (show 0 < S from paddingTiltNormalizer_pos Q)).mp hpad
    rw [add_mul, div_mul_cancel₀ _ (show 0 < S from paddingTiltNormalizer_pos Q).ne'] at hx
    nlinarith
  have hdeg' : deg ≤ S * V * (2 : ℝ) ^ J * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
    change deg ≤ ((2 : ℝ) ^ J * V) * S * Real.exp (-2 * W * J) +
      bins.card * D.card * R.card * Real.exp (-(L ^ 9)) at hdeg
    convert hdeg using 1; ring
  have hn := normalize_three_deletion_costs
    (canonicalShiftedSourceDeletion (2 ^ s) E W L η K hL (by linarith) (dyadicExcluded_dvd s)
      bins c eligible site a N)
    pad deg rare S V ((2 : ℝ) ^ J) (Cp / K + L ^ (-100 : ℝ))
      (Real.exp (-2 * W * J)) (Real.exp (-L ^ (9 / 10 : ℝ)))
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * D.card * R.card * Real.exp (-(L ^ 9)))
      (bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)))
    hS hV (Real.exp_pos _).le hsplit hpad' hdeg' hrare'
  have heq :
      (2 * bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * D.card * R.card * Real.exp (-(L ^ 9)) +
        bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9))) /
        (S * V) ≤ Real.exp (-L ^ (9 / 10 : ℝ)) := by
    convert herror using 1; ring
  change _ / (S * V) ≤ _
  linarith

end TwoPointCorrelations
end DyadicChowlaOai007

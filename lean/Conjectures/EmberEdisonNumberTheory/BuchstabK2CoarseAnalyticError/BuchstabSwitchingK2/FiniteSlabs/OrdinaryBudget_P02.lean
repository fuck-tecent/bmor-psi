import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.FoldedHead
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

noncomputable section

theorem rosser_lower_sieve_bound (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {cap : ℕ} (hcap : maxPrimeCost allPrimes ≤ cap) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) -
      |rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN| ≤
      sievedVonMangoldt mode N Z := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup := by
    have hsub : primesN.Sublist allPrimes := List.filter_sublist
    exact hnodup.sublist (hsub.map Prod.fst)

  have hpoint :
      ∑ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) ≤
      sievedVonMangoldt mode N Z := by
    unfold sievedVonMangoldt
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp hn).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).2 cap (hfilt.2.trans hcap)
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1
      apply propext
      constructor
      · intro h r hr hrN hrZ hrdvd
        have hrmem : r ∈ allPrimes.map Prod.fst := (hcover r hr hrN).mp hrZ
        rcases List.mem_map.mp hrmem with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        apply h q hqN
        simp only [Sn, Finset.mem_filter, List.mem_toFinset]
        exact ⟨List.mem_map.mpr ⟨q, hqN, rfl⟩, hrdvd⟩
      · intro h q hq hqSn
        simp only [Sn, Finset.mem_filter, List.mem_toFinset] at hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ hqSn.2
    have hsandR : (rosserWeight true cap primesN Sn : ℝ) ≤
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc
      vonMangoldtWeight mode N n * (rosserWeight true cap primesN Sn : ℝ)
          ≤ vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0) :=
            mul_le_mul_of_nonneg_left hsandR hw_nn
      _ = if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0 := by
            split_ifs <;> ring

  have hexpand :
      (∑ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSum mode N d) true cap primesN := by
    have h1 : ∀ n ∈ Finset.range N,
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if d ∣ N - n then vonMangoldtWeight mode N n else 0) true cap primesN := by
      intro n _
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        true cap 1 (one_dvd _) (fun q _ => Nat.coprime_one_right q.1)
      simp only [one_mul] at heval
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
    unfold progressionSum
    rw [Finset.sum_filter]
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSum mode N d) true cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN +
        rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN := by
    have hfun : (fun d => progressionSum mode N d) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient d : ℝ)) + progressionRem mode N d := by
      ext d; unfold progressionRem; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]

  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]
    rw [div_lt_one (by linarith)]
    linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) 1 (fun q _ => Nat.coprime_one_right q.1) hmult_tot).2
    cap (hfilt.2.trans hcap)
  simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one, one_mul] at hmain

  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp : q.1.Prime := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hZ_nn : 0 ≤ Z := le_trans (Nat.cast_nonneg q.1) hqZ
      have hfl : q.1 ≤ Nat.floor Z := (Nat.le_floor_iff hZ_nn).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hle : p ≤ Nat.floor Z := by lia
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp hle
      have hmem := (hcover p hpp hpnd).mp hpZ
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩

  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).2 cap hcap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hXV_nn : 0 ≤ modeVolumeX mode (N : ℝ) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le) hVN_pos.le
  have hmain_ge :
      modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) ≤
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (rosserExpectedGap gAll allPrimes).2 cap ≤
      1 - (rosserExpectedGap gAll primesN).2 cap) hXV_nn
    linarith
  have hrem_abs : -|rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN| ≤
      rosserDivisorSum (fun d => progressionRem mode N d) true cap primesN := neg_abs_le _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

theorem rosser_lower_sieve_bound_coprime (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {cap : ℕ} (hcap : maxPrimeCost allPrimes ≤ cap) (K : ℕ) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) -
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN| ≤
      sievedVonMangoldt mode N Z := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hpoint :
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) ≤
      sievedVonMangoldt mode N Z := by
    have hsub_le :
        ∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n ≤ sievedVonMangoldt mode N Z := by
      unfold sievedVonMangoldt
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    refine le_trans ?_ hsub_le
    rw [Finset.sum_filter (s := (Finset.range N).filter (fun n => Nat.Coprime n K))]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).2 cap (hfilt.2.trans hcap)
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (rosserWeight true cap primesN Sn : ℝ) ≤
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc vonMangoldtWeight mode N n * (rosserWeight true cap primesN Sn : ℝ)
        ≤ vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0) :=
          mul_le_mul_of_nonneg_left hsandR hw_nn
      _ = if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0 := by
          split_ifs <;> ring
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSumCoprime mode N K d) true cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K),
        vonMangoldtWeight mode N n *
          (rosserWeight true cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if d ∣ N - n then vonMangoldtWeight mode N n else 0) true cap primesN := by
      intro n _
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        true cap 1 (one_dvd _) (fun q _ => Nat.coprime_one_right q.1)
      simp only [one_mul] at heval
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) true cap
    unfold progressionSumCoprime
    rw [← Finset.sum_filter]
    congr 1; ext n; simp only [Finset.mem_filter]; tauto
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSumCoprime mode N K d) true cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN +
        rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN := by
    have hfun : (fun d => progressionSumCoprime mode N K d) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient d : ℝ)) + progressionRemCoprime mode N K d := by
      ext d; unfold progressionRemCoprime; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]

  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]
    rw [div_lt_one (by linarith)]
    linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) 1 (fun q _ => Nat.coprime_one_right q.1) hmult_tot).2
    cap (hfilt.2.trans hcap)
  simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one, one_mul] at hmain

  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp : q.1.Prime := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hZ_nn : 0 ≤ Z := le_trans (Nat.cast_nonneg q.1) hqZ
      have hfl : q.1 ≤ Nat.floor Z := (Nat.le_floor_iff hZ_nn).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hle : p ≤ Nat.floor Z := by lia
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp hle
      have hmem := (hcover p hpp hpnd).mp hpZ
      rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩

  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).2 cap hcap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hXV_nn : 0 ≤ modeVolumeX mode (N : ℝ) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le) hVN_pos.le
  have hmain_ge :
      modeVolumeX mode (N : ℝ) * sieveVolume N Z * (1 - (rosserExpectedGap gAll allPrimes).2 cap) ≤
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient d : ℝ)) true cap primesN := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (rosserExpectedGap gAll allPrimes).2 cap ≤
      1 - (rosserExpectedGap gAll primesN).2 cap) hXV_nn
    linarith
  have hrem_abs : -|rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN| ≤
      rosserDivisorSum (fun d => progressionRemCoprime mode N K d) true cap primesN := neg_abs_le _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

theorem rosser_upper_sieve_bound (mode : WeightMode) {N : ℕ} (heven : Even N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {q₀ : ℕ} (hq₀_cop : ∀ q ∈ allPrimes, Nat.Coprime q.1 q₀)
    (cap : ℕ) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    sievedVonMangoldtDvd mode N Z q₀ ≤
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) +
      |rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN| := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hq₀_copN : ∀ q ∈ primesN, Nat.Coprime q.1 q₀ := fun q hq =>
    hq₀_cop q (List.mem_of_mem_filter hq)

  have hpoint :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        ∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
          vonMangoldtWeight mode N n *
            (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) := by
    unfold sievedVonMangoldtDvd
    have hsplit_f :
        (Finset.range N).filter (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) =
        ((Finset.range N).filter (fun n => q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hsplit_f, Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).1 cap
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (rosserWeight false cap primesN Sn : ℝ) := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc
      (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
          = vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
            split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (rosserWeight false cap primesN Sn : ℝ) :=
            mul_le_mul_of_nonneg_left hsandR hw_nn

  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSum mode N (q₀ * d)) false cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) false cap primesN := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        false cap q₀ hq₀_dvd hq₀_copN
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
    unfold progressionSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : q₀ * d ∣ N - n
    · have h2 : q₀ ∣ N - n := dvd_trans (dvd_mul_right q₀ d) h1
      simp [h1, h2]
    · simp [h1]
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSum mode N (q₀ * d)) false cap primesN =
        modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN +
        rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN := by
    have hfun : (fun d => progressionSum mode N (q₀ * d)) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient (q₀ * d) : ℝ)) +
          progressionRem mode N (q₀ * d) := by
      ext d; unfold progressionRem; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]

  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) q₀ hq₀_copN hmult_tot).1 cap
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1; ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg q.1) hqZ)).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases List.mem_map.mp ((hcover p hpp hpnd).mp hpZ) with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩

  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).1 cap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + (rosserExpectedGap gAll primesN).1 cap ≤
      1 + (rosserExpectedGap gAll allPrimes).1 cap) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) * sieveVolume N Z * (1 + (rosserExpectedGap gAll primesN).1 cap)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll primesN).1 cap) := by ring
    linarith
  have hrem_abs : rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN ≤
      |rosserDivisorSum (fun d => progressionRem mode N (q₀ * d)) false cap primesN| := le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

theorem rosser_upper_sieve_bound_coprime (mode : WeightMode) {N : ℕ} (heven : Even N)
    (hN : 1 ≤ N) {Z : ℝ}
    {allPrimes : List (ℕ × ℕ)} (hsorted : SortedCosts allPrimes)
    (hprimes : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1)
    (hnodup : (allPrimes.map Prod.fst).Nodup)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ r ∈ allPrimes.map Prod.fst))
    {q₀ : ℕ} (hq₀_cop : ∀ q ∈ allPrimes, Nat.Coprime q.1 q₀)
    (cap : ℕ) {K : ℕ} (hK : K ≠ 0) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let primesN := allPrimes.filter (fun q => decide (¬ q.1 ∣ N))
    sievedVonMangoldtDvd mode N Z q₀ ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + (rosserExpectedGap gAll allPrimes).1 cap) +
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN| := by
  intro gAll primesN
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hfilt := sortedCosts_filter (P := fun q => decide (¬ q.1 ∣ N)) hsorted
  have hprimesN_p : ∀ q ∈ primesN, q.1.Prime := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).1
  have hprimesN_3 : ∀ q ∈ primesN, 3 ≤ q.1 := fun q hq =>
    (hprimes q (List.mem_of_mem_filter hq)).2
  have hnodupN : (primesN.map Prod.fst).Nodup :=
    hnodup.sublist (List.filter_sublist.map Prod.fst)
  have hq₀_copN : ∀ q ∈ primesN, Nat.Coprime q.1 q₀ := fun q hq =>
    hq₀_cop q (List.mem_of_mem_filter hq)
  have hsplit_K :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n) +
        modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
    unfold sievedVonMangoldtDvd
    set A := (Finset.range N).filter
      (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
    have hpart := (Finset.sum_filter_add_sum_filter_not A (fun n => Nat.Coprime n K)
      (fun n => vonMangoldtWeight mode N n)).symm
    have hcop_eq : A.filter (fun n => Nat.Coprime n K) =
        ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [A, Finset.mem_filter]; tauto
    have hnot_le : (∑ n ∈ A.filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [A, Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    rw [hpart, hcop_eq]
    exact add_le_add le_rfl (hnot_le.trans (sum_vonMangoldtWeight_not_coprime_le mode hN hK))
  have hpoint :
      (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
        (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
        vonMangoldtWeight mode N n) ≤
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
    have hsand := (rosser_sandwich primesN hfilt.1 Sn).1 cap
    have hind_eq : (unsievedIndicator primesN Sn : ℝ) =
        if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then 1 else 0 := by
      unfold unsievedIndicator
      rw [Int.cast_ite, Int.cast_one, Int.cast_zero]
      congr 1; apply propext; constructor
      · intro h r hr hrN hrZ hrdvd
        rcases List.mem_map.mp ((hcover r hr hrN).mp hrZ) with ⟨q, hq, rfl⟩
        have hqN : q ∈ primesN := List.mem_filter.mpr ⟨hq, decide_eq_true hrN⟩
        exact h q hqN (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hqN, rfl⟩), hrdvd⟩)
      · intro h q hq hqSn
        have hq_all := List.mem_filter.mp hq
        have hq_ndvd : ¬ q.1 ∣ N := of_decide_eq_true hq_all.2
        have hq_prime : q.1.Prime := (hprimes q hq_all.1).1
        have hq_leZ : (q.1 : ℝ) ≤ Z := (hcover q.1 hq_prime hq_ndvd).mpr (List.mem_map.mpr ⟨q, hq_all.1, rfl⟩)
        exact h q.1 hq_prime hq_ndvd hq_leZ (Finset.mem_filter.mp hqSn).2
    have hsandR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (rosserWeight false cap primesN Sn : ℝ) := by
      rw [← hind_eq]; exact_mod_cast hsand
    calc (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
        = vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
          split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (rosserWeight false cap primesN Sn : ℝ) :=
          mul_le_mul_of_nonneg_left hsandR hw_nn
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ)) =
      rosserDivisorSum (fun d => progressionSumCoprime mode N K (q₀ * d)) false cap primesN := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (rosserWeight false cap primesN ((primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)) : ℝ) =
        rosserDivisorSum (fun d => if q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) false cap primesN := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2.2
      set Sn := (primesN.map Prod.fst).toFinset.filter (fun p => p ∣ N - n)
      have heval := rosserDivisorSum_eval_eq_rosserWeight primesN hprimesN_p hnodupN (N - n) Sn
        (fun q hq => by
          simp only [Sn, Finset.mem_filter, List.mem_toFinset]
          exact ⟨fun h => h.2, fun hd => ⟨List.mem_map.mpr ⟨q, hq, rfl⟩, hd⟩⟩)
        false cap q₀ hq₀_dvd hq₀_copN
      rw [← heval, ← rosserDivisorSum_const_mul]
      refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← rosserDivisorSum_finset_sum]
    refine rosserDivisorSum_congr primesN (fun d _ => ?_) false cap
    unfold progressionSumCoprime
    rw [← Finset.sum_filter]
    congr 1; ext n; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnr, hnc, _⟩, hqd⟩; exact ⟨hnr, hnc, hqd⟩
    · rintro ⟨hnr, hnc, hqd⟩; exact ⟨⟨hnr, hnc, dvd_trans (dvd_mul_right q₀ d) hqd⟩, hqd⟩
  have hsplit_rem :
      rosserDivisorSum (fun d => progressionSumCoprime mode N K (q₀ * d)) false cap primesN =
        modeVolumeX mode (N : ℝ) * rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN +
        rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN := by
    have hfun : (fun d => progressionSumCoprime mode N K (q₀ * d)) =
        fun d => modeVolumeX mode (N : ℝ) * (1 / (Nat.totient (q₀ * d) : ℝ)) + progressionRemCoprime mode N K (q₀ * d) := by
      ext d; unfold progressionRemCoprime; ring
    rw [hfun, rosserDivisorSum_add, rosserDivisorSum_const_mul]

  have hgN : ∀ q ∈ primesN, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := fun q hq => by
    have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hprimesN_3 q hq
    refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
    dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
  have hmult_tot : ∀ q ∈ primesN, ∀ d : ℕ, Nat.Coprime q.1 d →
      (1 : ℝ) / (Nat.totient (q.1 * d) : ℝ) = gAll q.1 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro q hq d hcop
    rw [Nat.totient_mul hcop, Nat.totient_prime (hprimesN_p q hq)]
    have h1 : 1 ≤ q.1 := (hprimesN_p q hq).one_le
    rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
  have hmain := (rosserDivisorSum_mult_eq_expectedGap gAll primesN hfilt.1 hprimesN_p hnodupN hgN
    (fun d => 1 / (Nat.totient d : ℝ)) q₀ hq₀_copN hmult_tot).1 cap
  have hprod_eq : (primesN.map (fun q => 1 - gAll q.1)).prod = sieveVolume N Z := by
    unfold sieveVolume
    have hmap : (primesN.map (fun q => 1 - gAll q.1)).prod =
        ((primesN.map Prod.fst).map (fun p => 1 - gAll p)).prod := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.prod_toFinset _ hnodupN]
    congr 1; ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      have hqf := List.mem_filter.mp hq
      have hqp := (hprimes q hqf.1).1
      have hqnd : ¬ q.1 ∣ N := of_decide_eq_true hqf.2
      have hqZ := (hcover q.1 hqp hqnd).mpr (List.mem_map.mpr ⟨q, hqf.1, rfl⟩)
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg q.1) hqZ)).mpr hqZ
      exact ⟨by lia, hqp, hqnd⟩
    · rintro ⟨hpfl, hpp, hpnd⟩
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have := hpp.pos; lia
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases List.mem_map.mp ((hcover p hpp hpnd).mp hpZ) with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hpnd⟩, rfl⟩

  have hmono := (rosserExpectedGap_le_one_and_deletion_mono
    (g₁ := fun p => if decide (¬ p ∣ N) then gAll p else 0) (g₂ := gAll) allPrimes hsorted
    (fun q hq => by
      have h3 : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (hprimes q hq).2
      refine ⟨by by_cases h : ¬ q.1 ∣ N <;> simp [h], div_nonneg zero_le_one (by linarith), ?_⟩
      dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith)).1 cap
  rw [rosserExpectedGap_deletion_eq_filter] at hmono
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          rosserDivisorSum (fun d => 1 / (Nat.totient (q₀ * d) : ℝ)) false cap primesN ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll allPrimes).1 cap) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + (rosserExpectedGap gAll primesN).1 cap ≤
      1 + (rosserExpectedGap gAll allPrimes).1 cap) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) * sieveVolume N Z * (1 + (rosserExpectedGap gAll primesN).1 cap)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + (rosserExpectedGap gAll primesN).1 cap) := by ring
    linarith
  have hrem_abs : rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN ≤
      |rosserDivisorSum (fun d => progressionRemCoprime mode N K (q₀ * d)) false cap primesN| := le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

mutual

def treeDivisorSum (ps : ℕ → ℕ) (f : ℕ → ℝ) : OddStoppingTree → ℝ
  | .evenNode accepted => f 1 - treeDivisorSumAccepted ps f accepted

def treeDivisorSumAccepted (ps : ℕ → ℕ) (f : ℕ → ℝ) : List (ℕ × List OddStoppingTree) → ℝ
  | [] => 0
  | (j, subs) :: rest =>
    (f (ps j) - treeDivisorSumSubs ps (fun d => f (ps j * d)) 0 subs) +
      treeDivisorSumAccepted ps f rest

def treeDivisorSumSubs (ps : ℕ → ℕ) (f : ℕ → ℝ) (k : ℕ) : List OddStoppingTree → ℝ
  | [] => 0
  | sub :: rest =>
    treeDivisorSum ps (fun d => f (ps k * d)) sub + treeDivisorSumSubs ps f (k + 1) rest

end

mutual

theorem treeDivisorSum_zero (ps : ℕ → ℕ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun _ => 0) T = 0
  | .evenNode accepted => by simp [treeDivisorSum, treeDivisorSumAccepted_zero ps accepted]

theorem treeDivisorSumAccepted_zero (ps : ℕ → ℕ) : ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun _ => 0) acc = 0
  | [] => rfl
  | (_, subs) :: rest => by
    simp [treeDivisorSumAccepted, treeDivisorSumSubs_zero ps 0 subs, treeDivisorSumAccepted_zero ps rest]

theorem treeDivisorSumSubs_zero (ps : ℕ → ℕ) (k : ℕ) : ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun _ => 0) k subs = 0
  | [] => rfl
  | sub :: rest => by
    simp [treeDivisorSumSubs, treeDivisorSum_zero ps sub, treeDivisorSumSubs_zero ps (k + 1) rest]

end

mutual

theorem treeDivisorSum_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun d => f₁ d + f₂ d) T =
      treeDivisorSum ps f₁ T + treeDivisorSum ps f₂ T
  | .evenNode accepted => by
    simp only [treeDivisorSum, treeDivisorSumAccepted_add ps f₁ f₂ accepted]; ring

theorem treeDivisorSumAccepted_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) :
    ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun d => f₁ d + f₂ d) acc =
      treeDivisorSumAccepted ps f₁ acc + treeDivisorSumAccepted ps f₂ acc
  | [] => by simp [treeDivisorSumAccepted]
  | (j, subs) :: rest => by
    simp only [treeDivisorSumAccepted,
      treeDivisorSumSubs_add ps (fun d => f₁ (ps j * d)) (fun d => f₂ (ps j * d)) 0 subs,
      treeDivisorSumAccepted_add ps f₁ f₂ rest]
    ring

theorem treeDivisorSumSubs_add (ps : ℕ → ℕ) (f₁ f₂ : ℕ → ℝ) (k : ℕ) :
    ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun d => f₁ d + f₂ d) k subs =
      treeDivisorSumSubs ps f₁ k subs + treeDivisorSumSubs ps f₂ k subs
  | [] => by simp [treeDivisorSumSubs]
  | sub :: rest => by
    simp only [treeDivisorSumSubs,
      treeDivisorSum_add ps (fun d => f₁ (ps k * d)) (fun d => f₂ (ps k * d)) sub,
      treeDivisorSumSubs_add ps f₁ f₂ (k + 1) rest]
    ring

end

mutual

theorem treeDivisorSum_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) : ∀ T : OddStoppingTree,
    treeDivisorSum ps (fun d => c * f d) T = c * treeDivisorSum ps f T
  | .evenNode accepted => by
    simp only [treeDivisorSum, treeDivisorSumAccepted_const_mul ps c f accepted]; ring

theorem treeDivisorSumAccepted_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ∀ acc : List (ℕ × List OddStoppingTree),
    treeDivisorSumAccepted ps (fun d => c * f d) acc = c * treeDivisorSumAccepted ps f acc
  | [] => by simp [treeDivisorSumAccepted]
  | (j, subs) :: rest => by
    simp only [treeDivisorSumAccepted,
      treeDivisorSumSubs_const_mul ps c (fun d => f (ps j * d)) 0 subs,
      treeDivisorSumAccepted_const_mul ps c f rest]
    ring

theorem treeDivisorSumSubs_const_mul (ps : ℕ → ℕ) (c : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    ∀ subs : List OddStoppingTree,
    treeDivisorSumSubs ps (fun d => c * f d) k subs = c * treeDivisorSumSubs ps f k subs
  | [] => by simp [treeDivisorSumSubs]
  | sub :: rest => by
    simp only [treeDivisorSumSubs,
      treeDivisorSum_const_mul ps c (fun d => f (ps k * d)) sub,
      treeDivisorSumSubs_const_mul ps c f (k + 1) rest]
    ring

end

theorem treeDivisorSum_finset_sum {ι : Type*} (ps : ℕ → ℕ) (s : Finset ι) (F : ι → ℕ → ℝ)
    (T : OddStoppingTree) :
    treeDivisorSum ps (fun d => ∑ x ∈ s, F x d) T = ∑ x ∈ s, treeDivisorSum ps (F x) T := by
  induction s using Finset.induction_on with
  | empty => simp [treeDivisorSum_zero]
  | @insert a s ha ih =>
    have heq : (fun d => ∑ x ∈ insert a s, F x d) = fun d => F a d + ∑ x ∈ s, F x d := by
      ext d; exact Finset.sum_insert ha
    rw [heq, treeDivisorSum_add, ih, Finset.sum_insert ha]

mutual

private theorem treeDivisorSum_congr (ps : ℕ → ℕ) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (f₁ f₂ : ℕ → ℝ),
      OddStoppingTree.checkWellFormed limitIdx T = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range limitIdx, ps i) → f₁ d = f₂ d) →
      treeDivisorSum ps f₁ T = treeDivisorSum ps f₂ T
  | .evenNode accepted, limitIdx, f₁, f₂, hwf, hcongr => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeDivisorSum]
    rw [hcongr 1 (one_dvd _), treeDivisorSumAccepted_congr ps accepted limitIdx f₁ f₂ hwf.2 hcongr]

private theorem treeDivisorSumAccepted_congr (ps : ℕ → ℕ) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ) (f₁ f₂ : ℕ → ℝ),
      OddStoppingTree.checkAccepted limitIdx acc = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range limitIdx, ps i) → f₁ d = f₂ d) →
      treeDivisorSumAccepted ps f₁ acc = treeDivisorSumAccepted ps f₂ acc
  | [], _, _, _, _, _ => rfl
  | (j, subs) :: rest, limitIdx, f₁, f₂, hacc, hcongr => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hpsj_dvd : ps j ∣ ∏ i ∈ Finset.range limitIdx, ps i :=
      Finset.dvd_prod_of_mem ps (Finset.mem_range.mpr hjlt)
    have hmul_congr : ∀ d : ℕ, d ∣ (∏ i ∈ Finset.range j, ps i) → f₁ (ps j * d) = f₂ (ps j * d) := by
      intro d hd
      apply hcongr (ps j * d)
      have hsplit : (∏ i ∈ Finset.range (j + 1), ps i) ∣ ∏ i ∈ Finset.range limitIdx, ps i :=
        Finset.prod_dvd_prod_of_subset _ _ ps (Finset.range_mono (Nat.succ_le_of_lt hjlt))
      rw [Finset.prod_range_succ, mul_comm] at hsplit
      exact dvd_trans (mul_dvd_mul_left (ps j) hd) hsplit
    simp only [treeDivisorSumAccepted]
    rw [hcongr (ps j) hpsj_dvd,
      treeDivisorSumSubs_congr ps subs 0 j (fun d => f₁ (ps j * d)) (fun d => f₂ (ps j * d))
        (by lia) hsubs hmul_congr,
      treeDivisorSumAccepted_congr ps rest limitIdx f₁ f₂ hrest hcongr]

private theorem treeDivisorSumSubs_congr (ps : ℕ → ℕ) :
    ∀ (subs : List OddStoppingTree) (k bound : ℕ) (f₁ f₂ : ℕ → ℝ),
      k + subs.length ≤ bound →
      OddStoppingTree.checkSubs k subs = true →
      (∀ d : ℕ, d ∣ (∏ i ∈ Finset.range bound, ps i) → f₁ d = f₂ d) →
      treeDivisorSumSubs ps f₁ k subs = treeDivisorSumSubs ps f₂ k subs
  | [], _, _, _, _, _, _, _ => rfl
  | sub :: rest, k, bound, f₁, f₂, hle, hsubs, hcongr => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hmul_congr : ∀ d : ℕ, d ∣ (∏ i ∈ Finset.range k, ps i) → f₁ (ps k * d) = f₂ (ps k * d) := by
      intro d hd
      apply hcongr (ps k * d)
      have hsplit : (∏ i ∈ Finset.range (k + 1), ps i) ∣ ∏ i ∈ Finset.range bound, ps i :=
        Finset.prod_dvd_prod_of_subset _ _ ps (Finset.range_mono (by lia))
      rw [Finset.prod_range_succ, mul_comm] at hsplit
      exact dvd_trans (mul_dvd_mul_left (ps k) hd) hsplit
    simp only [treeDivisorSumSubs]
    rw [treeDivisorSum_congr ps sub k (fun d => f₁ (ps k * d)) (fun d => f₂ (ps k * d)) hsubs.1 hmul_congr,
      treeDivisorSumSubs_congr ps rest (k + 1) bound f₁ f₂ (by lia) hsubs.2 hcongr]

end

mutual

private theorem treeDivisorSum_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (T : OddStoppingTree) (limitIdx base : ℕ),
      limitIdx ≤ M → OddStoppingTree.checkWellFormed limitIdx T = true →
      base ∣ m → (∀ i < limitIdx, Nat.Coprime (ps i) base) →
      treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) T =
        (OddStoppingTree.evalTree S T : ℝ)
  | .evenNode accepted, limitIdx, base, hle, hwf, hbase, hcop => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    simp only [treeDivisorSum, OddStoppingTree.evalTree, mul_one, Int.cast_sub, Int.cast_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.coprime_one_left N, hbase⟩),
      treeDivisorSumAccepted_eval_aux ps N m S M hp hinj hS accepted limitIdx base hle hwf.2 hbase hcop]

private theorem treeDivisorSumAccepted_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx base : ℕ),
      limitIdx ≤ M → OddStoppingTree.checkAccepted limitIdx acc = true →
      base ∣ m → (∀ i < limitIdx, Nat.Coprime (ps i) base) →
      treeDivisorSumAccepted ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) acc =
        (OddStoppingTree.evalAccepted S acc : ℝ)
  | [], _, _, _, _, _, _ => by simp [treeDivisorSumAccepted, OddStoppingTree.evalAccepted]
  | (j, subs) :: rest, limitIdx, base, hle, hacc, hbase, hcop => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hjM : j < M := lt_of_lt_of_le hjlt hle
    have hpj : (ps j).Prime := hp j hjM
    have hcop_j : Nat.Coprime (ps j) base := hcop j hjlt
    simp only [treeDivisorSumAccepted, OddStoppingTree.evalAccepted, Int.cast_add]
    rw [treeDivisorSumAccepted_eval_aux ps N m S M hp hinj hS rest limitIdx base hle hrest hbase hcop]
    congr 1
    by_cases hjS : j ∈ S
    · obtain ⟨hndN, hjdvd⟩ := (hS j hjM).mp hjS
      have hcopN : Nat.Coprime (ps j) N := hpj.coprime_iff_not_dvd.mpr hndN
      have hbd : base * ps j ∣ m := hcop_j.symm.mul_dvd_of_dvd_of_dvd hbase hjdvd
      have hcop_sub : ∀ i < j, Nat.Coprime (ps i) (base * ps j) := fun i hi => by
        have hpi := hp i (lt_trans hi hjM)
        have hne := hinj i (lt_trans hi hjM) j hjM (Nat.ne_of_lt hi)
        exact (hcop i (lt_trans hi hjlt)).mul_right
          (hpi.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpi hpj).mp hd))
      have hrew : (fun d => if Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m then (1 : ℝ) else 0) =
          fun d => if Nat.Coprime d N ∧ (base * ps j) * d ∣ m then (1 : ℝ) else 0 := by
        ext d
        have hc : Nat.Coprime (ps j * d) N ↔ Nat.Coprime d N :=
          ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => hcopN.mul_left h⟩
        simp only [hc, mul_assoc]
      simp only [hjS, ↓reduceIte, Int.cast_sub, Int.cast_one]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcopN, hbd⟩), hrew,
        treeDivisorSumSubs_eval_aux ps N m S M hp hinj hS subs 0 j (base * ps j)
        (by lia) (by lia) hsubs hbd hcop_sub]
    · have hnot : ¬ (Nat.Coprime (ps j) N ∧ base * ps j ∣ m) := by
        rintro ⟨hcN, hbd⟩
        apply hjS
        refine (hS j hjM).mpr ⟨fun hd => ?_, dvd_trans (dvd_mul_left (ps j) base) hbd⟩
        exact (hpj.coprime_iff_not_dvd.mp hcN) hd
      have hzero : (fun d => if Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m then (1 : ℝ) else 0) =
          fun _ => 0 := by
        ext d
        have hf : ¬ (Nat.Coprime (ps j * d) N ∧ base * (ps j * d) ∣ m) := by
          rintro ⟨hcN, hbd⟩
          exact hnot ⟨(Nat.coprime_mul_iff_left.mp hcN).1,
            dvd_trans ⟨d, by ring⟩ hbd⟩
        simp [hf]
      simp only [hjS, hnot, ↓reduceIte, Int.cast_zero]
      rw [hzero, treeDivisorSumSubs_zero, sub_zero]

private theorem treeDivisorSumSubs_eval_aux (ps : ℕ → ℕ) (N m : ℕ) (S : Finset ℕ) (M : ℕ)
    (hp : ∀ i < M, (ps i).Prime) (hinj : ∀ i < M, ∀ j < M, i ≠ j → ps i ≠ ps j)
    (hS : ∀ i < M, i ∈ S ↔ (¬ ps i ∣ N ∧ ps i ∣ m)) :
    ∀ (subs : List OddStoppingTree) (k bound base : ℕ),
      bound ≤ M → k + subs.length ≤ bound → OddStoppingTree.checkSubs k subs = true →
      base ∣ m → (∀ i < bound, Nat.Coprime (ps i) base) →
      treeDivisorSumSubs ps (fun d => if Nat.Coprime d N ∧ base * d ∣ m then (1 : ℝ) else 0) k subs =
        (OddStoppingTree.evalSubs S k subs : ℝ)
  | [], _, _, _, _, _, _, _, _ => by simp [treeDivisorSumSubs, OddStoppingTree.evalSubs]
  | sub :: rest, k, bound, base, hbm, hle, hsubs, hbase, hcop => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hkb : k < bound := by lia
    have hkM : k < M := lt_of_lt_of_le hkb hbm
    have hpk : (ps k).Prime := hp k hkM
    have hcop_k : Nat.Coprime (ps k) base := hcop k hkb
    simp only [treeDivisorSumSubs, OddStoppingTree.evalSubs, Int.cast_add]
    rw [treeDivisorSumSubs_eval_aux ps N m S M hp hinj hS rest (k + 1) bound base hbm (by lia) hsubs.2 hbase hcop]
    congr 1
    by_cases hkS : k ∈ S
    · obtain ⟨hndN, hkdvd⟩ := (hS k hkM).mp hkS
      have hcopN : Nat.Coprime (ps k) N := hpk.coprime_iff_not_dvd.mpr hndN
      have hbd : base * ps k ∣ m := hcop_k.symm.mul_dvd_of_dvd_of_dvd hbase hkdvd
      have hcop_sub : ∀ i < k, Nat.Coprime (ps i) (base * ps k) := fun i hi => by
        have hpi := hp i (lt_trans hi hkM)
        have hne := hinj i (lt_trans hi hkM) k hkM (Nat.ne_of_lt hi)
        exact (hcop i (lt_trans hi hkb)).mul_right
          (hpi.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpi hpk).mp hd))
      have hrew : (fun d => if Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m then (1 : ℝ) else 0) =
          fun d => if Nat.Coprime d N ∧ (base * ps k) * d ∣ m then (1 : ℝ) else 0 := by
        ext d
        have hc : Nat.Coprime (ps k * d) N ↔ Nat.Coprime d N :=
          ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => hcopN.mul_left h⟩
        simp only [hc, mul_assoc]
      simp only [hkS, ↓reduceIte]
      rw [hrew, treeDivisorSum_eval_aux ps N m S M hp hinj hS sub k (base * ps k)
        (le_of_lt hkM) hsubs.1 hbd hcop_sub]
    · have hzero : (fun d => if Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m then (1 : ℝ) else 0) =
          fun _ => 0 := by
        ext d
        have hf : ¬ (Nat.Coprime (ps k * d) N ∧ base * (ps k * d) ∣ m) := by
          rintro ⟨hcN, hbd⟩
          apply hkS
          refine (hS k hkM).mpr ⟨fun hd => (hpk.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcN).1) hd,
            dvd_trans ⟨base * d, by ring⟩ hbd⟩
        simp [hf]
      simp only [hkS, ↓reduceIte, Int.cast_zero]
      rw [hzero, treeDivisorSum_zero]

end

private theorem prod_sub_telescope (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, g k * (∏ i ∈ Finset.range k, (1 - g i)) =
      1 - ∏ i ∈ Finset.range m, (1 - g i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
    ring

private theorem prod_range_mul_Ico (f : ℕ → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    (∏ k ∈ Finset.range j, f k) * (∏ k ∈ Finset.Ico j m, f k) =
      ∏ k ∈ Finset.range m, f k := by
  rw [← Finset.prod_union]
  · congr 1
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    lia
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    lia

mutual

private theorem treeDivisorSum_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (T : OddStoppingTree) (limitIdx : ℕ) (h : ℕ → ℝ),
      limitIdx ≤ totalPrimes → OddStoppingTree.checkWellFormed limitIdx T = true →
      (∀ i < limitIdx, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) → h (ps i * d) = g i * h d) →
      treeDivisorSum ps h T =
        h 1 * ((∏ k ∈ Finset.range limitIdx, (1 - g k)) +
          (∏ k ∈ Finset.range totalPrimes, (1 - g k)) *
            OddStoppingTree.normalizedTreeGap g totalPrimes limitIdx T)
  | .evenNode accepted, limitIdx, h, hle, hwf, hmult => by
    simp only [OddStoppingTree.checkWellFormed, Bool.and_eq_true] at hwf
    have hnodup : (accepted.map Prod.fst).Nodup := OddStoppingTree.nodup_of_distinctNat _ hwf.1
    have hbound : ∀ j ∈ accepted.map Prod.fst, j < limitIdx :=
      OddStoppingTree.bound_of_checkAccepted accepted limitIdx hwf.2
    rw [treeDivisorSum, OddStoppingTree.normalizedTreeGap,
      treeDivisorSumAccepted_mult_aux ps g totalPrimes hp hinj hg accepted limitIdx h hle hwf.2 hmult]

    set accIdx := accepted.map Prod.fst
    set V := fun r => ∏ k ∈ Finset.range r, (1 - g k)
    have hVm_loc :
        V totalPrimes * OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx =
          ∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0 := by
      unfold OddStoppingTree.localRejectedGap
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjtot : j < totalPrimes := lt_of_lt_of_le (Finset.mem_range.mp hj) hle
      cases accIdx.contains j
      · simp only [Bool.not_false, ↓reduceIte]
        have hIco_pos : 0 < ∏ k ∈ Finset.Ico j totalPrimes, (1 - g k) :=
          Finset.prod_pos fun k hk => by linarith [(hg k (Finset.mem_Ico.mp hk).2).2]
        have hfac : V totalPrimes = V j * ∏ k ∈ Finset.Ico j totalPrimes, (1 - g k) :=
          (prod_range_mul_Ico (fun k => 1 - g k) hjtot.le).symm
        rw [hfac]
        field_simp [hIco_pos.ne']
      · simp
    have hpart :
        (accIdx.map (fun j => g j * V j)).sum +
          (∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0) =
          1 - V limitIdx := by
      rw [← prod_sub_telescope g limitIdx]
      have hacc_fin : (accIdx.map (fun j => g j * V j)).sum =
          ∑ j ∈ accIdx.toFinset, g j * V j := (List.sum_toFinset _ hnodup).symm
      rw [hacc_fin]
      have hsplit : (∑ j ∈ Finset.range limitIdx, g j * V j) =
          (∑ j ∈ Finset.range limitIdx, if !(accIdx.contains j) then g j * V j else 0) +
          (∑ j ∈ Finset.range limitIdx, if accIdx.contains j then g j * V j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by cases accIdx.contains j <;> simp
      have hin : (∑ j ∈ Finset.range limitIdx, if accIdx.contains j then g j * V j else 0) =
          ∑ j ∈ accIdx.toFinset, g j * V j := by
        rw [← Finset.sum_filter]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range, List.contains_eq_mem,
          decide_eq_true_eq, List.mem_toFinset]
        exact ⟨fun hx => hx.2, fun hx => ⟨hbound j hx, hx⟩⟩
      linarith
    have hV_eq : V totalPrimes * OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx +
        (accIdx.map (fun j => g j * V j)).sum = 1 - V limitIdx := by linarith
    calc
      h 1 - h 1 * ((accIdx.map (fun j => g j * V j)).sum -
          V totalPrimes * OddStoppingTree.gapAccepted g totalPrimes accepted)
          = h 1 * ((1 - (accIdx.map (fun j => g j * V j)).sum) +
              V totalPrimes * OddStoppingTree.gapAccepted g totalPrimes accepted) := by ring
      _ = h 1 * (V limitIdx + V totalPrimes *
            (OddStoppingTree.localRejectedGap g totalPrimes limitIdx accIdx +
              OddStoppingTree.gapAccepted g totalPrimes accepted)) := by
            congr 1; linarith

private theorem treeDivisorSumAccepted_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (acc : List (ℕ × List OddStoppingTree)) (limitIdx : ℕ) (h : ℕ → ℝ),
      limitIdx ≤ totalPrimes → OddStoppingTree.checkAccepted limitIdx acc = true →
      (∀ i < limitIdx, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) → h (ps i * d) = g i * h d) →
      treeDivisorSumAccepted ps h acc =
        h 1 * (((acc.map Prod.fst).map (fun j => g j * (∏ k ∈ Finset.range j, (1 - g k)))).sum -
          (∏ k ∈ Finset.range totalPrimes, (1 - g k)) *
            OddStoppingTree.gapAccepted g totalPrimes acc)
  | [], _, _, _, _, _ => by simp [treeDivisorSumAccepted, OddStoppingTree.gapAccepted]
  | (j, subs) :: rest, limitIdx, h, hle, hacc, hmult => by
    simp only [OddStoppingTree.checkAccepted, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨⟨⟨hjlt, hlen⟩, hsubs⟩, hrest⟩ := hacc
    have hpsj : h (ps j) = g j * h 1 := by
      simpa using hmult j hjlt 1 (one_dvd _)
    have hscale : treeDivisorSumSubs ps (fun d => h (ps j * d)) 0 subs =
        g j * treeDivisorSumSubs ps h 0 subs := by
      rw [← treeDivisorSumSubs_const_mul]
      exact treeDivisorSumSubs_congr ps subs 0 j (fun d => h (ps j * d)) (fun d => g j * h d)
        (by lia) hsubs (fun d hd => hmult j hjlt d hd)
    have hsubs_eq := treeDivisorSumSubs_mult_aux ps g totalPrimes hp hinj hg subs 0 j h
      (le_trans hjlt.le hle) (by lia) hsubs (fun i hi => hmult i (lt_trans hi hjlt))
    have htele : ∑ k ∈ Finset.Ico 0 (0 + subs.length), g k * (∏ i ∈ Finset.range k, (1 - g i)) =
        1 - ∏ i ∈ Finset.range j, (1 - g i) := by
      rw [zero_add, hlen]
      have hIco : Finset.Ico 0 j = Finset.range j := by ext x; simp
      rw [hIco]
      exact prod_sub_telescope g j
    rw [htele] at hsubs_eq
    have hrest_eq := treeDivisorSumAccepted_mult_aux ps g totalPrimes hp hinj hg rest limitIdx h
      hle hrest hmult
    simp only [treeDivisorSumAccepted, OddStoppingTree.gapAccepted, List.map_cons, List.sum_cons]
    rw [hpsj, hscale, hsubs_eq, hrest_eq]
    ring

private theorem treeDivisorSumSubs_mult_aux (ps : ℕ → ℕ) (g : ℕ → ℝ) (totalPrimes : ℕ)
    (hp : ∀ i < totalPrimes, (ps i).Prime)
    (hinj : ∀ i < totalPrimes, ∀ j < totalPrimes, i ≠ j → ps i ≠ ps j)
    (hg : ∀ i < totalPrimes, 0 ≤ g i ∧ g i < 1) :
    ∀ (subs : List OddStoppingTree) (k bound : ℕ) (h : ℕ → ℝ),
      bound ≤ totalPrimes → k + subs.length ≤ bound → OddStoppingTree.checkSubs k subs = true →
      (∀ i < bound, ∀ d : ℕ, d ∣ (∏ r ∈ Finset.range i, ps r) → h (ps i * d) = g i * h d) →
      treeDivisorSumSubs ps h k subs =
        h 1 * ((∑ r ∈ Finset.Ico k (k + subs.length), g r * (∏ i ∈ Finset.range r, (1 - g i))) +
          (∏ i ∈ Finset.range totalPrimes, (1 - g i)) *
            OddStoppingTree.gapSubs g totalPrimes k subs)
  | [], k, _, _, _, _, _, _ => by simp [treeDivisorSumSubs, OddStoppingTree.gapSubs]
  | sub :: rest, k, bound, h, hbm, hle, hsubs, hmult => by
    simp only [List.length_cons] at hle
    simp only [OddStoppingTree.checkSubs, Bool.and_eq_true] at hsubs
    have hkb : k < bound := by lia
    have hscale : treeDivisorSum ps (fun d => h (ps k * d)) sub = g k * treeDivisorSum ps h sub := by
      rw [← treeDivisorSum_const_mul]
      exact treeDivisorSum_congr ps sub k (fun d => h (ps k * d)) (fun d => g k * h d)
        hsubs.1 (fun d hd => hmult k hkb d hd)
    have hsub_eq := treeDivisorSum_mult_aux ps g totalPrimes hp hinj hg sub k h
      (le_trans hkb.le hbm) hsubs.1 (fun i hi => hmult i (lt_trans hi hkb))
    have hrest_eq := treeDivisorSumSubs_mult_aux ps g totalPrimes hp hinj hg rest (k + 1) bound h
      hbm (by lia) hsubs.2 hmult
    have hIco_split :
        (∑ r ∈ Finset.Ico k (k + (rest.length + 1)), g r * (∏ i ∈ Finset.range r, (1 - g i))) =
          g k * (∏ i ∈ Finset.range k, (1 - g i)) +
          ∑ r ∈ Finset.Ico (k + 1) ((k + 1) + rest.length), g r * (∏ i ∈ Finset.range r, (1 - g i)) := by
      have hset : Finset.Ico k (k + (rest.length + 1)) =
          insert k (Finset.Ico (k + 1) ((k + 1) + rest.length)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
      rw [hset, Finset.sum_insert (by simp)]
    simp only [treeDivisorSumSubs, OddStoppingTree.gapSubs, List.length_cons]
    rw [hscale, hsub_eq, hrest_eq, hIco_split]
    ring

end

theorem pruned_tree_sieve_bound (mode : WeightMode) {N m wCap : ℕ} (heven : Even N) {Z : ℝ}
    (T : OddStoppingTree) (hwf : OddStoppingTree.WellFormed m T)
    (hwcap : OddStoppingTree.treeExactMaxWeight m T ≤ wCap)
    (ps : ℕ → ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i)
    (hinj : ∀ i < m, ∀ j < m, i ≠ j → ps i ≠ ps j)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ ∃ i < m, ps i = r))
    {q₀ : ℕ} (hq₀_cop : ∀ i < m, Nat.Coprime (ps i) q₀) :
    let gAll : ℕ → ℝ := fun i => 1 / ((ps i : ℝ) - 1)
    (∀ S : Finset ℕ, |OddStoppingTree.evalTree S T| ≤ (wCap : ℤ)) ∧
    sievedVonMangoldtDvd mode N Z q₀ ≤
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + OddStoppingTree.normalizedTreeGap gAll m m T) +
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T| := by
  intro gAll
  refine ⟨fun S => (OddStoppingTree.abs_evalTree_le_treeExactMaxWeight m T hwf S).trans
      (by exact_mod_cast hwcap), ?_⟩
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z

  have hpoint :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        ∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
          vonMangoldtWeight mode N n *
            (OddStoppingTree.evalTree
              ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) := by
    unfold sievedVonMangoldtDvd
    have hsplit_f :
        (Finset.range N).filter (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) =
        ((Finset.range N).filter (fun n => q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hsplit_f, Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
    have hind := OddStoppingTree.indicator_le_evalTree m T hwf Sn
    have heq_iff : (Sn ∩ Finset.range m = ∅) ↔
        ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n := by
      constructor
      · intro hempty r hr hrN hrZ hrdvd
        rcases (hcover r hr hrN).mp hrZ with ⟨i, him, rfl⟩
        have hmem : i ∈ Sn ∩ Finset.range m :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hrN, hrdvd⟩,
            Finset.mem_range.mpr him⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hiS := (Finset.mem_inter.mp hi).1
        simp only [Sn, Finset.mem_filter, Finset.mem_range] at hiS
        have hpi := (hp i hiS.1).1
        have hpZ : (ps i : ℝ) ≤ Z := (hcover (ps i) hpi hiS.2.1).mpr ⟨i, hiS.1, rfl⟩
        exact h (ps i) hpi hiS.2.1 hpZ hiS.2.2
    have hindR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (OddStoppingTree.evalTree Sn T : ℝ) := by
      rw [← heq_iff]
      by_cases hE : Sn ∩ Finset.range m = ∅
      · simp only [hE, ↓reduceIte] at hind ⊢; exact_mod_cast hind
      · simp only [hE, ↓reduceIte] at hind ⊢; exact_mod_cast hind
    calc
      (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
          = vonMangoldtWeight mode N n *
              (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
            split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (OddStoppingTree.evalTree Sn T : ℝ) :=
            mul_le_mul_of_nonneg_left hindR hw_nn

  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ)) =
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) T := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) =
        treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) T := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2
      set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
      have heval := treeDivisorSum_eval_aux ps N (N - n) Sn m (fun i hi => (hp i hi).1) hinj
        (fun i hi => by simp [Sn, hi]) T m q₀ le_rfl hwf hq₀_dvd hq₀_cop
      rw [← heval, ← treeDivisorSum_const_mul]
      refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← treeDivisorSum_finset_sum]
    refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
    by_cases hcN : Nat.Coprime d N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcN)]
      simp only [eq_true hcN, true_and]
      unfold progressionSum
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h1 : q₀ * d ∣ N - n
      · have h2 : q₀ ∣ N - n := dvd_trans (dvd_mul_right q₀ d) h1
        simp [h1, h2]
      · simp [h1]
    · simp only [hcN, false_and, ite_false]
      exact Finset.sum_const_zero

  have hsplit_rem :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) T =
        modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T +
        treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T := by
    have hfun : (fun d => if Nat.Coprime d N then progressionSum mode N (q₀ * d) else 0) =
        fun d => modeVolumeX mode (N : ℝ) *
            (if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) +
          (if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) := by
      ext d; unfold progressionRem; split_ifs <;> ring
    rw [hfun, treeDivisorSum_add, treeDivisorSum_const_mul]

  let gN : ℕ → ℝ := fun i => if ps i ∣ N then 0 else gAll i
  have hgN : ∀ i < m, 0 ≤ gN i ∧ gN i ≤ gAll i ∧ gAll i < 1 := fun i hi => by
    have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hp i hi).2
    have hgAll_nn : 0 ≤ gAll i := div_nonneg zero_le_one (by linarith)
    have hgAll_lt : gAll i < 1 := by dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
    dsimp [gN]; split_ifs
    · exact ⟨le_rfl, hgAll_nn, hgAll_lt⟩
    · exact ⟨hgAll_nn, le_rfl, hgAll_lt⟩
  have hmult : ∀ i < m, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) →
      (if Nat.Coprime (ps i * d) N then (1 : ℝ) / (Nat.totient (q₀ * (ps i * d)) : ℝ) else 0) =
        gN i * (if Nat.Coprime d N then (1 : ℝ) / (Nat.totient (q₀ * d) : ℝ) else 0) := by
    intro i hi d hd
    have hpi : (ps i).Prime := (hp i hi).1
    have hcop_prod : Nat.Coprime (ps i) (∏ k ∈ Finset.range i, ps k) := by
      refine Nat.Coprime.prod_right fun k hk => ?_
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) hi
      have hne := hinj i hi k hkm (Nat.ne_of_gt (Finset.mem_range.mp hk))
      exact hpi.coprime_iff_not_dvd.mpr fun hdv =>
        hne ((Nat.prime_dvd_prime_iff_eq hpi (hp k hkm).1).mp hdv)
    have hcop_d : Nat.Coprime (ps i) d := Nat.Coprime.coprime_dvd_right hd hcop_prod
    have hcop_q0d : Nat.Coprime (ps i) (q₀ * d) := (hq₀_cop i hi).mul_right hcop_d
    by_cases hdivN : ps i ∣ N
    · have hnotc : ¬ Nat.Coprime (ps i * d) N := fun hc =>
        (hpi.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1) hdivN
      simp [gN, hdivN, hnotc]
    · have hcpi : Nat.Coprime (ps i) N := hpi.coprime_iff_not_dvd.mpr hdivN
      have hciff : Nat.Coprime (ps i * d) N ↔ Nat.Coprime d N :=
        ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2, fun hc => hcpi.mul_left hc⟩
      simp only [gN, hdivN, ↓reduceIte, hciff]
      split_ifs with hcdN
      · rw [show q₀ * (ps i * d) = ps i * (q₀ * d) by ring,
          Nat.totient_mul hcop_q0d, Nat.totient_prime hpi]
        have h1 : 1 ≤ ps i := hpi.one_le
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
      · ring
  have hmain := treeDivisorSum_mult_aux ps gN m (fun i hi => (hp i hi).1) hinj
    (fun i hi => ⟨(hgN i hi).1, lt_of_le_of_lt (hgN i hi).2.1 (hgN i hi).2.2⟩)
    T m (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0)
    le_rfl hwf hmult
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.coprime_one_left N)), mul_one] at hmain

  have hprod_eq : (∏ k ∈ Finset.range m, (1 - gN k)) = sieveVolume N Z := by
    have hsplit_gN : (∏ k ∈ Finset.range m, (1 - gN k)) =
        ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun i => ¬ ps i ∣ N)]
      have h1 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gN k)) =
          ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) :=
        Finset.prod_congr rfl fun k hk => by simp [gN, (Finset.mem_filter.mp hk).2]
      have h2 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ¬ ps i ∣ N), (1 - gN k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hd : ps k ∣ N := not_not.mp (Finset.mem_filter.mp hk).2
          simp [gN, hd]
      rw [h1, h2, mul_one]
    rw [hsplit_gN]
    unfold sieveVolume
    refine Finset.prod_nbij ps ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hpk := (hp k hk.1).1
      have hpZ : (ps k : ℝ) ≤ Z := (hcover (ps k) hpk hk.2).mpr ⟨k, hk.1, rfl⟩
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hpZ)).mpr hpZ
      exact ⟨by lia, hpk, hk.2⟩
    · intro i hi j hj heq
      by_contra hne
      exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne heq
    · intro p hp_mem
      have hp_f := Finset.mem_filter.mp (Finset.mem_coe.mp hp_mem)
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hlt := Finset.mem_range.mp hp_f.1
          have := hp_f.2.1.pos; lia
        have hlt := Finset.mem_range.mp hp_f.1
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases (hcover p hp_f.2.1 hp_f.2.2).mp hpZ with ⟨i, him, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hp_f.2.2⟩), rfl⟩
    · intro k _; rfl

  have hgap_mono := (OddStoppingTree.normalizedTreeGap_mono hgN T m le_rfl hwf).2
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gAll m m T) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 + OddStoppingTree.normalizedTreeGap gN m m T ≤
        1 + OddStoppingTree.normalizedTreeGap gAll m m T) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) *
          (sieveVolume N Z + sieveVolume N Z * OddStoppingTree.normalizedTreeGap gN m m T)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gN m m T) := by ring
    linarith
  have hrem_abs :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T ≤
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRem mode N (q₀ * d) else 0) T| :=
    le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

theorem pruned_tree_sieve_bound_coprime (mode : WeightMode) {N m wCap : ℕ} (heven : Even N)
    (hN : 1 ≤ N) {Z : ℝ}
    (T : OddStoppingTree) (hwf : OddStoppingTree.WellFormed m T)
    (hwcap : OddStoppingTree.treeExactMaxWeight m T ≤ wCap)
    (ps : ℕ → ℕ)
    (hp : ∀ i < m, (ps i).Prime ∧ 3 ≤ ps i)
    (hinj : ∀ i < m, ∀ j < m, i ≠ j → ps i ≠ ps j)
    (hcover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Z ↔ ∃ i < m, ps i = r))
    {q₀ : ℕ} (hq₀_cop : ∀ i < m, Nat.Coprime (ps i) q₀)
    {K : ℕ} (hK : K ≠ 0) :
    let gAll : ℕ → ℝ := fun i => 1 / ((ps i : ℝ) - 1)
    sievedVonMangoldtDvd mode N Z q₀ ≤
      modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) +
      (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
        (1 + OddStoppingTree.normalizedTreeGap gAll m m T) +
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T| := by
  intro gAll
  have _ := hwcap
  have hVN_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hsplit_K :
      sievedVonMangoldtDvd mode N Z q₀ ≤
        (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
          vonMangoldtWeight mode N n) +
        modeWeightMax mode * Real.log (N : ℝ) * (K.primeFactors.card : ℝ) := by
    unfold sievedVonMangoldtDvd
    set A := (Finset.range N).filter
      (fun n => q₀ ∣ N - n ∧ ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n)
    have hpart := (Finset.sum_filter_add_sum_filter_not A (fun n => Nat.Coprime n K)
      (fun n => vonMangoldtWeight mode N n)).symm
    have hcop_eq : A.filter (fun n => Nat.Coprime n K) =
        ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
          (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n) := by
      ext n; simp only [A, Finset.mem_filter]; tauto
    have hnot_le : (∑ n ∈ A.filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n) ≤
        ∑ n ∈ (Finset.range N).filter (fun n => ¬ Nat.Coprime n K), vonMangoldtWeight mode N n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro n hn; simp only [A, Finset.mem_filter] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      · intro n hn _; exact vonMangoldtWeight_nonneg mode (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    rw [hpart, hcop_eq]
    exact add_le_add le_rfl (hnot_le.trans (sum_vonMangoldtWeight_not_coprime_le mode hN hK))
  have hpoint :
      (∑ n ∈ ((Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n)).filter
        (fun n => ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n),
        vonMangoldtWeight mode N n) ≤
      ∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1).le
    have hw_nn : 0 ≤ vonMangoldtWeight mode N n := vonMangoldtWeight_nonneg mode hnN
    set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
    have hind := OddStoppingTree.indicator_le_evalTree m T hwf Sn
    have heq_iff : (Sn ∩ Finset.range m = ∅) ↔
        ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n := by
      constructor
      · intro hempty r hr hrN hrZ hrdvd
        rcases (hcover r hr hrN).mp hrZ with ⟨i, him, rfl⟩
        have hmem : i ∈ Sn ∩ Finset.range m :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hrN, hrdvd⟩,
            Finset.mem_range.mpr him⟩
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hiS := (Finset.mem_inter.mp hi).1
        simp only [Sn, Finset.mem_filter, Finset.mem_range] at hiS
        have hpi := (hp i hiS.1).1
        have hpZ : (ps i : ℝ) ≤ Z := (hcover (ps i) hpi hiS.2.1).mpr ⟨i, hiS.1, rfl⟩
        exact h (ps i) hpi hiS.2.1 hpZ hiS.2.2
    have hindR : (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) ≤
        (OddStoppingTree.evalTree Sn T : ℝ) := by
      rw [← heq_iff]; split_ifs at hind ⊢ <;> exact_mod_cast hind
    calc (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then vonMangoldtWeight mode N n else 0)
        = vonMangoldtWeight mode N n *
            (if ∀ r : ℕ, r.Prime → ¬ r ∣ N → (r : ℝ) ≤ Z → ¬ r ∣ N - n then (1 : ℝ) else 0) := by
          split_ifs <;> ring
      _ ≤ vonMangoldtWeight mode N n * (OddStoppingTree.evalTree Sn T : ℝ) :=
          mul_le_mul_of_nonneg_left hindR hw_nn
  have hexpand :
      (∑ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ)) =
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) T := by
    have h1 : ∀ n ∈ (Finset.range N).filter (fun n => Nat.Coprime n K ∧ q₀ ∣ N - n),
        vonMangoldtWeight mode N n *
          (OddStoppingTree.evalTree
            ((Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)) T : ℝ) =
        treeDivisorSum ps (fun d => if Nat.Coprime d N ∧ q₀ * d ∣ N - n then vonMangoldtWeight mode N n else 0) T := by
      intro n hn
      have hq₀_dvd : q₀ ∣ N - n := (Finset.mem_filter.mp hn).2.2
      set Sn := (Finset.range m).filter (fun i => ¬ ps i ∣ N ∧ ps i ∣ N - n)
      have heval := treeDivisorSum_eval_aux ps N (N - n) Sn m (fun i hi => (hp i hi).1) hinj
        (fun i hi => by simp [Sn, hi]) T m q₀ le_rfl hwf hq₀_dvd hq₀_cop
      rw [← heval, ← treeDivisorSum_const_mul]
      refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← treeDivisorSum_finset_sum]
    refine treeDivisorSum_congr ps T m _ _ hwf (fun d _ => ?_)
    by_cases hcN : Nat.Coprime d N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcN)]
      simp only [eq_true hcN, true_and]
      unfold progressionSumCoprime
      rw [← Finset.sum_filter]
      congr 1; ext n; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hnr, hnc, _⟩, hqd⟩; exact ⟨hnr, hnc, hqd⟩
      · rintro ⟨hnr, hnc, hqd⟩; exact ⟨⟨hnr, hnc, dvd_trans (dvd_mul_right q₀ d) hqd⟩, hqd⟩
    · simp only [hcN, false_and, ite_false]; exact Finset.sum_const_zero
  have hsplit_rem :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) T =
        modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T +
        treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T := by
    have hfun : (fun d => if Nat.Coprime d N then progressionSumCoprime mode N K (q₀ * d) else 0) =
        fun d => modeVolumeX mode (N : ℝ) *
            (if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) +
          (if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) := by
      ext d; unfold progressionRemCoprime; split_ifs <;> ring
    rw [hfun, treeDivisorSum_add, treeDivisorSum_const_mul]
  let gN : ℕ → ℝ := fun i => if ps i ∣ N then 0 else gAll i
  have hgN : ∀ i < m, 0 ≤ gN i ∧ gN i ≤ gAll i ∧ gAll i < 1 := fun i hi => by
    have h3 : (3 : ℝ) ≤ (ps i : ℝ) := by exact_mod_cast (hp i hi).2
    have hgAll_nn : 0 ≤ gAll i := div_nonneg zero_le_one (by linarith)
    have hgAll_lt : gAll i < 1 := by dsimp [gAll]; rw [div_lt_one (by linarith)]; linarith
    dsimp [gN]; split_ifs
    · exact ⟨le_rfl, hgAll_nn, hgAll_lt⟩
    · exact ⟨hgAll_nn, le_rfl, hgAll_lt⟩
  have hmult : ∀ i < m, ∀ d : ℕ, d ∣ (∏ k ∈ Finset.range i, ps k) →
      (if Nat.Coprime (ps i * d) N then (1 : ℝ) / (Nat.totient (q₀ * (ps i * d)) : ℝ) else 0) =
        gN i * (if Nat.Coprime d N then (1 : ℝ) / (Nat.totient (q₀ * d) : ℝ) else 0) := by
    intro i hi d hd
    have hpi : (ps i).Prime := (hp i hi).1
    have hcop_prod : Nat.Coprime (ps i) (∏ k ∈ Finset.range i, ps k) := by
      refine Nat.Coprime.prod_right fun k hk => ?_
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) hi
      have hne := hinj i hi k hkm (Nat.ne_of_gt (Finset.mem_range.mp hk))
      exact hpi.coprime_iff_not_dvd.mpr fun hdv =>
        hne ((Nat.prime_dvd_prime_iff_eq hpi (hp k hkm).1).mp hdv)
    have hcop_d : Nat.Coprime (ps i) d := Nat.Coprime.coprime_dvd_right hd hcop_prod
    have hcop_q0d : Nat.Coprime (ps i) (q₀ * d) := (hq₀_cop i hi).mul_right hcop_d
    by_cases hdivN : ps i ∣ N
    · have hnotc : ¬ Nat.Coprime (ps i * d) N := fun hc =>
        (hpi.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hc).1) hdivN
      simp [gN, hdivN, hnotc]
    · have hcpi : Nat.Coprime (ps i) N := hpi.coprime_iff_not_dvd.mpr hdivN
      have hciff : Nat.Coprime (ps i * d) N ↔ Nat.Coprime d N :=
        ⟨fun hc => (Nat.coprime_mul_iff_left.mp hc).2, fun hc => hcpi.mul_left hc⟩
      simp only [gN, hdivN, ↓reduceIte, hciff]
      split_ifs with hcdN
      · rw [show q₀ * (ps i * d) = ps i * (q₀ * d) by ring,
          Nat.totient_mul hcop_q0d, Nat.totient_prime hpi]
        have h1 : 1 ≤ ps i := hpi.one_le
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, one_div_mul_one_div]
      · ring
  have hmain := treeDivisorSum_mult_aux ps gN m (fun i hi => (hp i hi).1) hinj
    (fun i hi => ⟨(hgN i hi).1, lt_of_le_of_lt (hgN i hi).2.1 (hgN i hi).2.2⟩)
    T m (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0)
    le_rfl hwf hmult
  rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.coprime_one_left N)), mul_one] at hmain

  have hprod_eq : (∏ k ∈ Finset.range m, (1 - gN k)) = sieveVolume N Z := by
    have hsplit_gN : (∏ k ∈ Finset.range m, (1 - gN k)) =
        ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun i => ¬ ps i ∣ N)]
      have h1 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gN k)) =
          ∏ k ∈ (Finset.range m).filter (fun i => ¬ ps i ∣ N), (1 - gAll k) :=
        Finset.prod_congr rfl fun k hk => by simp [gN, (Finset.mem_filter.mp hk).2]
      have h2 : (∏ k ∈ (Finset.range m).filter (fun i => ¬ ¬ ps i ∣ N), (1 - gN k)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hd : ps k ∣ N := not_not.mp (Finset.mem_filter.mp hk).2
          simp [gN, hd]
      rw [h1, h2, mul_one]
    rw [hsplit_gN]
    unfold sieveVolume
    refine Finset.prod_nbij ps ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hpk := (hp k hk.1).1
      have hpZ : (ps k : ℝ) ≤ Z := (hcover (ps k) hpk hk.2).mpr ⟨k, hk.1, rfl⟩
      have hfl := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hpZ)).mpr hpZ
      exact ⟨by lia, hpk, hk.2⟩
    · intro i hi j hj heq
      by_contra hne
      exact hinj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne heq
    · intro p hp_mem
      have hp_f := Finset.mem_filter.mp (Finset.mem_coe.mp hp_mem)
      have hpZ : (p : ℝ) ≤ Z := by
        have hZ_nn : 0 ≤ Z := by
          by_contra hneg
          have hfl0 : Nat.floor Z = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
          have hlt := Finset.mem_range.mp hp_f.1
          have := hp_f.2.1.pos; lia
        have hlt := Finset.mem_range.mp hp_f.1
        exact (Nat.le_floor_iff hZ_nn).mp (by lia)
      rcases (hcover p hp_f.2.1 hp_f.2.2).mp hpZ with ⟨i, him, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hp_f.2.2⟩), rfl⟩
    · intro k _; rfl

  have hgap_mono := (OddStoppingTree.normalizedTreeGap_mono hgN T m le_rfl hwf).2
  have hcoeff_nn : 0 ≤ (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z :=
    mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg N) (modeNormConst_pos mode).le)
      (Nat.cast_nonneg _)) hVN_pos.le
  have hmain_le :
      modeVolumeX mode (N : ℝ) *
          treeDivisorSum ps (fun d => if Nat.Coprime d N then 1 / (Nat.totient (q₀ * d) : ℝ) else 0) T ≤
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gAll m m T) := by
    rw [hmain, hprod_eq]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 + OddStoppingTree.normalizedTreeGap gN m m T ≤
        1 + OddStoppingTree.normalizedTreeGap gAll m m T) hcoeff_nn
    have hrew : modeVolumeX mode (N : ℝ) *
        (1 / (Nat.totient q₀ : ℝ) *
          (sieveVolume N Z + sieveVolume N Z * OddStoppingTree.normalizedTreeGap gN m m T)) =
        (modeVolumeX mode (N : ℝ) / (Nat.totient q₀ : ℝ)) * sieveVolume N Z *
          (1 + OddStoppingTree.normalizedTreeGap gN m m T) := by ring
    linarith
  have hrem_abs :
      treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T ≤
        |treeDivisorSum ps (fun d => if Nat.Coprime d N then progressionRemCoprime mode N K (q₀ * d) else 0) T| :=
    le_abs_self _
  rw [hexpand, hsplit_rem] at hpoint
  linarith

theorem iterate_fullConductorSum_deletions (coeff weight : Finset ℕ → ℝ) (δ : ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hδ : ∀ p ∈ E, 0 ≤ δ p ∧ δ p ≤ 1)
    (hw : ∀ u ⊆ E, 0 ≤ weight u)
    (hstep : ∀ p ∈ E, ∀ u ⊆ E.erase p, δ p * weight u ≤ weight (insert p u)) :
    (∏ p ∈ R, δ p) *
        fullConductorSum (upperConductorCoeff coeff (E \ R)) weight (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) weight E := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hR' : R ⊆ E := fun q hq => hR (Finset.mem_insert_of_mem hq)
    have hpE : p ∈ E := hR (Finset.mem_insert_self p R)
    have hpMem : p ∈ E \ R := Finset.mem_sdiff.mpr ⟨hpE, hp⟩
    have hset : E \ insert p R = (E \ R).erase p := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hsub : (E \ R).erase p ⊆ E.erase p := by
      intro q hq
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hm).1⟩
    have herase := fullConductorSum_erase_le hpMem coeff weight (hδ p hpE).1 (hδ p hpE).2
      (fun u hu => hw u (hu.trans Finset.sdiff_subset))
      (fun u hu => hstep p hpE u (hu.trans hsub))
    have hprod_nonneg : 0 ≤ ∏ q ∈ R, δ q :=
      Finset.prod_nonneg fun q hq => (hδ q (hR' hq)).1
    rw [hset, Finset.prod_insert hp, mul_comm (δ p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left herase hprod_nonneg).trans (ih hR')

theorem folded_phi_star_deletion_contraction (coeff : Finset ℕ → ℝ) (factor : Finset ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hE3 : ∀ p ∈ E, 3 ≤ p)
    (hf_nn : ∀ u ⊆ E, 0 ≤ factor u)
    (hf_mono : ∀ p ∈ E, ∀ u ⊆ E.erase p, factor u ≤ factor (insert p u)) :
    let δ : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
    let w : Finset ℕ → ℝ := fun u => (∏ q ∈ u, ((q : ℝ) - 2)) * factor u
    (∏ p ∈ R, δ p) * fullConductorSum (upperConductorCoeff coeff (E \ R)) w (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) w E := by
  intro δ w
  apply iterate_fullConductorSum_deletions coeff w δ E R hR
  · intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  · intro u hu
    dsimp [w]
    refine mul_nonneg (Finset.prod_nonneg fun q hq => ?_) (hf_nn u hu)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q (hu hq)
    linarith
  · intro p hp u hu
    have hp_not : p ∉ u := fun hmem => (Finset.mem_erase.mp (hu hmem)).1 rfl
    have hprod_nn : 0 ≤ ∏ q ∈ u, ((q : ℝ) - 2) :=
      Finset.prod_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q ((hu.trans (Finset.erase_subset p E)) hq)
        linarith
    have hstep_p : δ p ≤ (p : ℝ) - 2 := phi_star_deletion_step (hE3 p hp)
    have hp2_nn : 0 ≤ (p : ℝ) - 2 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
      linarith
    dsimp [w]
    rw [Finset.prod_insert hp_not]
    calc
      δ p * ((∏ q ∈ u, ((q : ℝ) - 2)) * factor u)
          ≤ ((p : ℝ) - 2) * ((∏ q ∈ u, ((q : ℝ) - 2)) * factor u) :=
            mul_le_mul_of_nonneg_right hstep_p (mul_nonneg hprod_nn (hf_nn u (hu.trans (Finset.erase_subset p E))))
      _ = (((p : ℝ) - 2) * ∏ q ∈ u, ((q : ℝ) - 2)) * factor u := by ring
      _ ≤ (((p : ℝ) - 2) * ∏ q ∈ u, ((q : ℝ) - 2)) * factor (insert p u) :=
            mul_le_mul_of_nonneg_left (hf_mono p hp u hu) (mul_nonneg hp2_nn hprod_nn)

theorem folded_abs_deletion_contraction (coeff : Finset ℕ → ℝ) (factor : Finset ℕ → ℝ)
    (E R : Finset ℕ) (hR : R ⊆ E) (hE3 : ∀ p ∈ E, 3 ≤ p)
    (hf_nn : ∀ u ⊆ E, 0 ≤ factor u)
    (hf_mono : ∀ p ∈ E, ∀ u ⊆ E.erase p, factor u ≤ factor (insert p u)) :
    let δ : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1)
    let w : Finset ℕ → ℝ := fun u => (∏ q ∈ u, ((q : ℝ) - 1)) * factor u
    (∏ p ∈ R, δ p) * fullConductorSum (upperConductorCoeff coeff (E \ R)) w (E \ R) ≤
      fullConductorSum (upperConductorCoeff coeff E) w E := by
  intro δ w
  apply iterate_fullConductorSum_deletions coeff w δ E R hR
  · intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  · intro u hu
    dsimp [w]
    refine mul_nonneg (Finset.prod_nonneg fun q hq => ?_) (hf_nn u hu)
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q (hu hq)
    linarith
  · intro p hp u hu
    have hp_not : p ∉ u := fun hmem => (Finset.mem_erase.mp (hu hmem)).1 rfl
    have hprod_nn : 0 ≤ ∏ q ∈ u, ((q : ℝ) - 1) :=
      Finset.prod_nonneg fun q hq => by
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hE3 q ((hu.trans (Finset.erase_subset p E)) hq)
        linarith
    have hstep_p : δ p ≤ (p : ℝ) - 1 := by
      have := phi_star_deletion_step (hE3 p hp); dsimp [δ]; linarith
    have hp1_nn : 0 ≤ (p : ℝ) - 1 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE3 p hp
      linarith
    dsimp [w]
    rw [Finset.prod_insert hp_not]
    calc
      δ p * ((∏ q ∈ u, ((q : ℝ) - 1)) * factor u)
          ≤ ((p : ℝ) - 1) * ((∏ q ∈ u, ((q : ℝ) - 1)) * factor u) :=
            mul_le_mul_of_nonneg_right hstep_p (mul_nonneg hprod_nn (hf_nn u (hu.trans (Finset.erase_subset p E))))
      _ = (((p : ℝ) - 1) * ∏ q ∈ u, ((q : ℝ) - 1)) * factor u := by ring
      _ ≤ (((p : ℝ) - 1) * ∏ q ∈ u, ((q : ℝ) - 1)) * factor (insert p u) :=
            mul_le_mul_of_nonneg_left (hf_mono p hp u hu) (mul_nonneg hp1_nn hprod_nn)

theorem folded_conductor_div_VN_le {S_N S_all δProd v VNz : ℝ}
    (hS_N : 0 ≤ S_N) (_hδ : 0 < δProd) (hv : 0 < v) (hVN : 0 < VNz)
    (hcontract : δProd * S_N ≤ S_all) (hvol : v ≤ VNz * δProd) :
    S_N / VNz ≤ S_all / v := by
  rw [div_le_div_iff₀ hVN hv]
  calc
    S_N * v ≤ S_N * (VNz * δProd) := mul_le_mul_of_nonneg_left hvol hS_N
    _ = (δProd * S_N) * VNz := by ring
    _ ≤ S_all * VNz := mul_le_mul_of_nonneg_right hcontract hVN.le

def tokenListLen : List ℕ → ℕ
  | [] => 0
  | tok :: rest => tok % 512 + tokenListLen rest

def witRunTreeLen : WitRunTree → ℕ
  | .empty => 0
  | .leaf toks => tokenListLen toks
  | .branch l r => witRunTreeLen l + witRunTreeLen r

def InRunLoop (remLen j₀ rowIdx₀ step j rowIdx : ℕ) : Prop :=
  ∃ t < remLen, j = j₀ + t ∧ rowIdx = rowIdx₀ + t * step

def InTokenList : ℕ → List ℕ → ℕ → ℕ → Prop
  | _, [], _, _ => False
  | j₀, tok :: rest, j, rowIdx =>
    InRunLoop (tok % 512) j₀ (tok / 512 / 2) (tok / 512 % 2) j rowIdx ∨
    InTokenList (j₀ + tok % 512) rest j rowIdx

def InWitRunTree : ℕ → WitRunTree → ℕ → ℕ → Prop
  | _, .empty, _, _ => False
  | j₀, .leaf toks, j, rowIdx => InTokenList j₀ toks j rowIdx
  | j₀, .branch l r, j, rowIdx =>
    InWitRunTree j₀ l j rowIdx ∨ InWitRunTree (j₀ + witRunTreeLen l) r j rowIdx

def CellUsesRow (c : FiniteCellCert) (pPower j rowIdx : ℕ) : Prop :=
  (pPower = 1 ∧ InWitRunTree (c.zBin + 1) c.firstWits j rowIdx) ∨
  (pPower = 2 ∧ InWitRunTree (c.zBin + 1) c.squareWits j rowIdx)

structure PrimeGridHyp (grids : SharedPrimeGrids) (grid : SharedPrimeGrid)
    (dpTab : DpRowTab) (c : FiniteCellCert) (N : ℕ) : Type where

  allPrimes  : List (ℕ × ℕ)
  hSorted    : SortedCosts allPrimes
  hPrimes3   : ∀ q ∈ allPrimes, q.1.Prime ∧ 3 ≤ q.1
  hPrimesLe  : ∀ q ∈ allPrimes, (q.1 : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  hPrimeCost : ∀ q ∈ allPrimes, (q.1 : ℝ) ≤ Real.exp ((q.2 : ℝ) / (c.stepInv : ℝ))
  hNodup     : (allPrimes.map Prod.fst).Nodup
  hMaxCost   : maxPrimeCost allPrimes ≤ c.zBin
  hCover     : ∀ r : ℕ, r.Prime → ¬ r ∣ N →
    ((r : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ↔ r ∈ allPrimes.map Prod.fst)

  volReal : ℝ
  hVolPos : 0 < volReal
  hVolLo  : volReal ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))

  hUnit : SciHi.MemUpper
    ((modeNormConst c.mode / volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) c.unitSci

  foldBlockLen : ℕ
  foldCoprimeMod : ℕ
  hFoldCoprimeNe : foldCoprimeMod ≠ 0
  hFoldCoprimeCard : c.ordFoldPrime ≠ 0 → foldCoprimeMod.primeFactors.card ≤ foldBlockLen
  hFoldDelUnit : c.ordFoldPrime ≠ 0 →
    SciHi.MemUpper
      ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        (foldBlockLen : ℝ) / volReal) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) c.foldDelUnitSci
  hTreeChainUnit :
    SciHi.MemUpper
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) c.treeChainUnitSci
  hTreeDelUnit :
    SciHi.MemUpper
      ((modeWeightMax c.mode * modeNormConst c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) /
        volReal) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)))) c.treeDelUnitSci

  hTail :
    (((c.bNum : ℝ) / (c.bDen : ℝ)) / (2 * volReal)) *
      (∑ q ∈ largePrimesReal N (Real.exp (((c.ordCap / 2 : ℕ) : ℝ) / (c.stepInv : ℝ))),
        (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ (c.tailHi : ℝ) / (SCALE : ℝ)
  hEndpoint :
    ((3 * modeWeightMax c.mode * modeNormConst c.mode * ((c.aNum : ℝ) / (c.aDen : ℝ)) /
      volReal) *
      Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) ≤ (c.endpointOrdHi : ℝ) / (SCALE : ℝ)

  hBinCount : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    SciHi.MemUpper ((primeBinSet N c.stepInv j).card : ℝ) box.countSci
  hBinMass1 : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient q : ℝ)) ≤
      (box.massHi : ℝ) / (SCALE : ℝ)
  hBinMass2 : ∀ j box, 1 ≤ j → j ≤ max c.yBin (c.ordCap / 2) → grid.bins.get j = some box →
    (∑ q ∈ primeBinSet N c.stepInv j, (1 : ℝ) / (Nat.totient (q ^ 2) : ℝ)) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ)

  hLowerGap :
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).2 c.lowerCap ≤
      (c.lowerGapHi : ℝ) / (SCALE : ℝ)
  hLowerCount : c.lowerMode = 0 →
    SciHi.MemUpper (rosserSupportCount true c.lowerCap allPrimes : ℝ) c.lowerCountSci

  hPlainRow : ∀ rowIdx dpId k gapHi countSci,
    dpTab.get rowIdx = some (.plain dpId k gapHi countSci) → dpId = c.dpCfgId →
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).1 k ≤ (gapHi : ℝ) / (SCALE : ℝ) ∧
    SciHi.MemUpper (rosserSupportCount false k allPrimes : ℝ) countSci
  hFoldedGap : ∀ rowIdx dpId k md gapHi fCountSci fDegSci,
    dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci) → dpId = c.dpCfgId →
    (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) allPrimes).1 k ≤ (gapHi : ℝ) / (SCALE : ℝ)

  treeOf    : ℕ → OddStoppingTree
  treePrime : ℕ → ℕ
  hPrunedNumPrimes : ∀ pPower j rowIdx md treeIdx totNoExtraHi tm,
    CellUsesRow c pPower j rowIdx →
    dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
    grids.treeMetaTab.get treeIdx = some tm →
    tm.numPrimes = allPrimes.length
  hTreeEntry : ∀ treeIdx tm, grids.treeMetaTab.get treeIdx = some tm →
    c.zBin ≤ 6 * c.stepInv →
    tm.numPrimes = allPrimes.length →
      OddStoppingTree.WellFormed tm.numPrimes (treeOf treeIdx) ∧
      OddStoppingTree.treeExactMaxWeight tm.numPrimes (treeOf treeIdx) ≤ tm.wCap ∧
      (∀ i < tm.numPrimes, (treePrime i).Prime ∧ 3 ≤ treePrime i) ∧
      (∀ i < tm.numPrimes, (treePrime i : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ∧
      (∀ i < tm.numPrimes, ∀ j < tm.numPrimes, i ≠ j → treePrime i ≠ treePrime j) ∧
      (∀ r : ℕ, r.Prime → ¬ r ∣ N →
        ((r : ℝ) ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) ↔ ∃ i < tm.numPrimes, treePrime i = r)) ∧
      OddStoppingTree.normalizedTreeGap (fun i => 1 / ((treePrime i : ℝ) - 1)) tm.numPrimes tm.numPrimes
        (treeOf treeIdx) ≤ (tm.gapHi : ℝ) / (SCALE : ℝ)

structure ProgressionBoundHyp (grids : SharedPrimeGrids) (grid : SharedPrimeGrid)
    (dpTab : DpRowTab) (c : FiniteCellCert) (N : ℕ)
    (hGrid : PrimeGridHyp grids grid dpTab c N) : Prop where

  hPlainLower : c.lowerMode = 0 →
    0 ≤ ordCoeffAt grid c c.lowerCap ∧
    ∀ d : ℕ, RosserDivisor true c.lowerCap (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N))) d →
      |progressionRem c.mode N d| ≤
        ((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)

  hPlainUpper : ∀ j pPower k, c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) → pPower * j + k ≤ c.ordCap →
    0 ≤ ordCoeffAt grid c (k + pPower * j) ∧
    ∀ q ∈ primeBinSet N c.stepInv j,
      ∀ d : ℕ, RosserDivisor false k (hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))) d →
        |progressionRem c.mode N (q ^ pPower * d)| ≤
          ((ordCoeffAt grid c (k + pPower * j) : ℝ) / (SCALE : ℝ)) * Real.sqrt (N : ℝ)

  hFoldedLower1 : c.lowerMode = 1 →
    0 ≤ ordCoeffAt grid c c.lowerCap ∧
    |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod d) true c.lowerCap
      (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N)))| /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((ordCoeffAt grid c c.lowerCap : ℝ) / (SCALE : ℝ)) * c.lowerFoldCntSci.val))
  hFoldedLower2 : c.lowerMode = 2 → c.mode = .quad →
    |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod d) true c.lowerCap
      (hGrid.allPrimes.filter (fun q => decide (¬ q.1 ∣ N)))| /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((((GridI.ofRatParts 3 5).hi + c.extraHi : ℤ) : ℝ) / (SCALE : ℝ)) * c.lowerFoldCntSci.val +
          modeDegSlope .quad c.stepInv * c.lowerFoldDegSci.val))

  hFoldedUpper : ∀ j box rowIdx dpId k md gapHi fCountSci fDegSci pPower,
    c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) →
    grid.bins.get j = some box →
    dpTab.get rowIdx = some (.folded dpId k md gapHi fCountSci fDegSci) →
    dpId = c.dpCfgId → pPower * j + k ≤ c.ordCap → c.ordFoldPrime ≠ 0 →
    md ≤ 2 → (md = 1 → c.mode = .quad) → (md = 2 → c.mode = .quad) →
    let primesN := hGrid.allPrimes.filter (fun r => decide (¬ r.1 ∣ N))
    let qCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then qBaseNoExtraOf box pPower false + c.extraHi
      else ordCoeffAt grid c (pPower * j + k)
    0 ≤ qCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |rosserDivisorSum (fun d => progressionRemCoprime c.mode N hGrid.foldCoprimeMod (q ^ pPower * d)) false k primesN|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 0 then ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val
           else ((qCoeff : ℝ) / (SCALE : ℝ)) * fCountSci.val +
                modeDegSlope c.mode c.stepInv * fDegSci.val)))

  hPrunedUpper : ∀ j box rowIdx treeIdx tm md totNoExtraHi pPower,
    c.zBin + 1 ≤ j → (pPower = 1 ∨ pPower = 2) → pPower * j ≤ c.ordCap →
    grid.bins.get j = some box →
    dpTab.get rowIdx = some (.pruned md treeIdx totNoExtraHi) →
    CellUsesRow c pPower j rowIdx →
    grids.treeMetaTab.get treeIdx = some tm →
    c.zBin ≤ 6 * c.stepInv → md ≤ 2 → (md = 2 → c.mode = .quad) →
    tm.numPrimes = hGrid.allPrimes.length →
    let T := hGrid.treeOf treeIdx
    let ps := hGrid.treePrime
    let exCh : ℕ := if tm.numPrimes > 16 then tm.numPrimes - 16 else 0
    let baseCoeff : ℤ :=
      if md = 2 then qBaseNoExtraOf box pPower true + c.extraHi
      else if md = 1 then
        match c.mode with
        | .quad => qBaseNoExtraOf box pPower false + c.extraHi
        | .linear => linearOrdCoeffHi c.bNum c.bDen (pPower * j) c.stepInv
      else totNoExtraHi + (match c.mode with | .quad => c.extraHi | .linear => 0)
    let chReal : ℝ :=
      (modeWeightMax c.mode * ((c.bNum : ℝ) / (c.bDen : ℝ)) *
        Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) * ((tm.wCap * exCh : ℕ) : ℝ)
    0 ≤ baseCoeff ∧
    (∑ q ∈ primeBinSet N c.stepInv j,
      |treeDivisorSum ps (fun d => if Nat.Coprime d N then
        progressionRemCoprime c.mode N (treeCoprimeMod ps tm.numPrimes N) (q ^ pPower * d) else 0) T|) /
      (modeVolumeX c.mode (N : ℝ) * sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))) ≤
      (((modeNormConst c.mode / hGrid.volReal) *
          Real.exp (-((c.aNum : ℝ) / (c.aDen : ℝ)) / 2)) *
        (((primeBinSet N c.stepInv j).card : ℝ) *
          (if md = 2 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.primMass.val +
               modeLogSlope c.mode * tm.logPrim.val)
           else if md = 1 then
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val +
               modeLogSlope c.mode * tm.logAbs.val)
           else
             (((baseCoeff : ℝ) / (SCALE : ℝ) + chReal) * tm.absMass.val))))

private theorem sciHi_mant_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.mant := by
  unfold SciHi.isWF at ha
  simp only [bleInt_eq, bltInt_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ha
  rcases ha with ⟨hm, _⟩ | ⟨hm, _⟩
  · lia
  · have hS := SCALE_nonneg; lia

theorem sciHi_val_nonneg_of_isWF {a : SciHi} (ha : a.isWF = true) : 0 ≤ a.val :=
  mul_nonneg (by exact_mod_cast sciHi_mant_nonneg_of_isWF ha) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) _)

theorem sciHi_self_mem_of_isWF {a : SciHi} (ha : a.isWF = true) :
    SciHi.MemUpper a.val a :=
  ⟨sciHi_mant_nonneg_of_isWF ha, le_rfl⟩

theorem coprime_bin_pow_of_gt_zBin {N stepInv zBin j pPower q r : ℕ}
    (hsi : 0 < stepInv) (hj : zBin + 1 ≤ j)
    (hq : q ∈ primeBinSet N stepInv j) (hr_prime : r.Prime)
    (hrZ : (r : ℝ) ≤ Real.exp ((zBin : ℝ) / (stepInv : ℝ))) :
    Nat.Coprime r (q ^ pPower) := by
  simp only [primeBinSet, Finset.mem_filter] at hq
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  have hle : (zBin : ℝ) / (stepInv : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by lia : zBin ≤ j - 1)) hsiR.le
  have hr_lt_q : (r : ℝ) < (q : ℝ) :=
    lt_of_le_of_lt (hrZ.trans (Real.exp_le_exp.mpr hle)) hq.2.2.2.1
  have hr_ne_q : r ≠ q := fun heq => by subst heq; linarith
  have hcop : Nat.Coprime r q :=
    hr_prime.coprime_iff_not_dvd.mpr fun hd =>
      hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr_prime hq.2.1).mp hd)
  exact hcop.pow_right pPower

theorem sqrt_div_XV_le_unit (mode : WeightMode) {N : ℕ} (hN : 0 < N)
    {a v VNz : ℝ} (hlo : a ≤ Real.log (N : ℝ)) (hv : 0 < v) (hvol : v ≤ VNz) :
    Real.sqrt (N : ℝ) / (modeVolumeX mode (N : ℝ) * VNz) ≤
      (modeNormConst mode / v) * Real.exp (-a / 2) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hVN : 0 < VNz := lt_of_lt_of_le hv hvol
  have hnc := modeNormConst_pos mode
  have hsqrt_eq : Real.sqrt (N : ℝ) / (N : ℝ) = Real.exp (-Real.log (N : ℝ) / 2) := by
    have hsq : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      have h2 : Real.exp (Real.log (N : ℝ) / 2) ^ 2 = (N : ℝ) := by
        rw [← Real.exp_nat_mul]
        have he : ((2 : ℕ) : ℝ) * (Real.log (N : ℝ) / 2) = Real.log (N : ℝ) := by push_cast; ring
        rw [he, Real.exp_log hNR]
      conv_rhs => rw [← h2]
      rw [Real.sqrt_sq (Real.exp_pos _).le]
    have hneg : Real.exp (-Real.log (N : ℝ) / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show -Real.log (N : ℝ) / 2 = -(Real.log (N : ℝ) / 2) by ring, Real.exp_neg, hsq]
    rw [hneg]
    have hsp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    have hm : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR.le
    field_simp [hsp.ne', hNR.ne']
    linarith
  have hexp_le : Real.exp (-Real.log (N : ℝ) / 2) ≤ Real.exp (-a / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hdiv_v : modeNormConst mode / VNz ≤ modeNormConst mode / v :=
    div_le_div_of_nonneg_left hnc.le hv hvol
  have hlhs : Real.sqrt (N : ℝ) / (modeVolumeX mode (N : ℝ) * VNz) =
      (modeNormConst mode / VNz) * (Real.sqrt (N : ℝ) / (N : ℝ)) := by
    unfold modeVolumeX; field_simp [hnc.ne', hNR.ne', hVN.ne']
  rw [hlhs, hsqrt_eq]
  exact mul_le_mul hdiv_v hexp_le (Real.exp_pos _).le (div_nonneg hnc.le hv.le)

theorem of_ite_none_eq_some {α : Type*} {P : Prop} [Decidable P] {o : Option α} {x : α}
    (h : (if P then none else o) = some x) : ¬ P ∧ o = some x := by
  by_cases hP : P
  · simp [hP] at h
  · exact ⟨hP, by simpa [hP] using h⟩

theorem of_option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (o >>= f) = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

end

end BuchstabSwitchingK2.FiniteSlabs

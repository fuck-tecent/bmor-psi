import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators

private theorem firstMoment_generic (I H : Finset ℕ) (b : ℕ → ℕ → Prop) [DecidableRel b] (w : ℕ → ℝ) :
    (∑ n ∈ H, ∑ q ∈ I.filter (b n), w q) =
      ∑ q ∈ I, w q * ((H.filter (fun n => b n q)).card : ℝ) := by
  classical
  rw [Finset.sum_comm' (s := H) (t := fun n => I.filter (b n)) (t' := I)
      (s' := fun q => H.filter (fun n => b n q))]
  · simp [mul_comm]
  · intro n q
    simp [and_assoc, and_left_comm, and_comm]

private theorem secondMoment_generic (I H : Finset ℕ) (b : ℕ → ℕ → Prop) [DecidableRel b] :
    (∑ q ∈ I, ((H.filter (fun n => b n q)).card : ℝ) *
      (((H.filter (fun n => b n q)).card : ℝ) - 1)) =
    ∑ p ∈ H.offDiag, ((I.filter (fun q => b p.1 q ∧ b p.2 q)).card : ℝ) := by
  classical
  have hc (F : Finset ℕ) : ((F.offDiag).card : ℝ) = (F.card : ℝ) * ((F.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  calc
    _ = ∑ q ∈ I, ((H.filter (fun n => b n q)).offDiag.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hc]
    _ = ∑ q ∈ I, ∑ p ∈ H.offDiag, if b p.1 q ∧ b p.2 q then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      have heq : (H.filter (fun n => b n q)).offDiag =
          H.offDiag.filter (fun p => b p.1 q ∧ b p.2 q) := by
        ext p
        rcases p with ⟨n₁, n₂⟩
        simp [Finset.mem_offDiag, Finset.mem_filter, and_assoc, and_left_comm, and_comm]
      rw [heq, ← Finset.sum_filter]
      simp
    _ = ∑ p ∈ H.offDiag, ∑ q ∈ I, if b p.1 q ∧ b p.2 q then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ p ∈ H.offDiag, ((I.filter (fun q => b p.1 q ∧ b p.2 q)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp

private theorem common_mod_dvd_abs (q n₁ n₂ a : ℕ)
    (h₁ : n₁ % q = a % q) (h₂ : n₂ % q = a % q) :
    q ∣ Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) := by
  have hm : n₁ ≡ n₂ [MOD q] := by
    change n₁ % q = n₂ % q
    rw [h₁, h₂]
  have hd : (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := Nat.modEq_iff_dvd.mp hm
  have hd' : (q : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    have hneg : (n₁ : ℤ) - (n₂ : ℤ) = -((n₂ : ℤ) - (n₁ : ℤ)) := by ring
    rw [hneg]
    exact Int.dvd_neg.mpr hd
  exact Int.natCast_dvd.mp hd'

private theorem pair_count_le_sup (N : ℕ) (I : Finset ℕ) (a : ℕ → ℕ)
    (n₁ n₂ : ℕ) (hDiff : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ∈ Finset.Ico 1 N) :
    (I.filter (fun q => n₁ % q = a q % q ∧ n₂ % q = a q % q)).card ≤
      (Finset.Ico 1 N).sup (fun h => (I.filter (fun q => q ∣ h)).card) := by
  calc
    (I.filter (fun q => n₁ % q = a q % q ∧ n₂ % q = a q % q)).card ≤
        (I.filter (fun q => q ∣ Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)))).card := by
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, common_mod_dvd_abs q n₁ n₂ (a q) hq.2.1 hq.2.2⟩
    _ ≤ (Finset.Ico 1 N).sup (fun h => (I.filter (fun q => q ∣ h)).card) :=
      Finset.le_sup (f := fun h => (I.filter (fun q => q ∣ h)).card) hDiff

private theorem abs_diff_in_Ico {N n₁ n₂ : ℕ} (h₁ : n₁ ∈ Finset.Icc 1 N)
    (h₂ : n₂ ∈ Finset.Icc 1 N) (hne : n₁ ≠ n₂) :
    Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ∈ Finset.Ico 1 N := by
  simp only [Finset.mem_Icc, Finset.mem_Ico] at h₁ h₂ ⊢
  rcases le_total n₁ n₂ with h | h
  · have hsub : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) = n₂ - n₁ := by
      have : (n₁ : ℤ) - (n₂ : ℤ) = -((n₂ - n₁ : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · have hsub : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) = n₁ - n₂ := by
      have : (n₁ : ℤ) - (n₂ : ℤ) = ((n₁ - n₂ : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast]
    omega

private theorem weighted_second_bound (I H : Finset ℕ) (b : ℕ → ℕ → Prop) [DecidableRel b]
    (w : ℕ → ℝ) (D : ℕ)
    (hw1 : ∀ q ∈ I, w q ≤ 1)
    (hpair : ∀ p ∈ H.offDiag,
      (I.filter (fun q => b p.1 q ∧ b p.2 q)).card ≤ D) :
    (∑ q ∈ I, w q * ((H.filter (fun n => b n q)).card : ℝ) *
      (((H.filter (fun n => b n q)).card : ℝ) - 1)) ≤ (H.card : ℝ) ^ 2 * D := by
  classical
  let k := fun q => ((H.filter (fun n => b n q)).card : ℝ)
  have hprod : ∀ q ∈ I, 0 ≤ k q * (k q - 1) := by
    intro q _
    dsimp [k]
    by_cases hz : (H.filter (fun n => b n q)).card = 0
    · simp [hz]
    · have h1 : 1 ≤ (H.filter (fun n => b n q)).card := Nat.one_le_iff_ne_zero.mpr hz
      have h1r : (1 : ℝ) ≤ ((H.filter (fun n => b n q)).card : ℝ) := by exact_mod_cast h1
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1r)
  calc
    _ ≤ ∑ q ∈ I, k q * (k q - 1) := by
      apply Finset.sum_le_sum
      intro q hq
      dsimp [k]
      have hp := hprod q hq
      have h := mul_le_mul_of_nonneg_right (hw1 q hq) hp
      linarith [show w q * ((H.filter (fun n => b n q)).card : ℝ) *
        (((H.filter (fun n => b n q)).card : ℝ) - 1) =
        w q * (((H.filter (fun n => b n q)).card : ℝ) *
          (((H.filter (fun n => b n q)).card : ℝ) - 1)) by ring]
    _ = ∑ p ∈ H.offDiag, ((I.filter (fun q => b p.1 q ∧ b p.2 q)).card : ℝ) := by
      simpa [k] using secondMoment_generic I H b
    _ ≤ ∑ _p ∈ H.offDiag, (D : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact_mod_cast hpair p hp
    _ = (H.offDiag.card : ℝ) * D := by simp
    _ ≤ (H.card : ℝ) ^ 2 * D := by
      have hd : H.offDiag.card ≤ H.card * H.card := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      have hdR : (H.offDiag.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by
        have hm : (H.offDiag.card : ℝ) ≤ (H.card : ℝ) * (H.card : ℝ) := by exact_mod_cast hd
        simpa [pow_two] using hm
      exact mul_le_mul_of_nonneg_right hdR (Nat.cast_nonneg D)

private theorem moment_algebra (I : Finset ℕ) (w k : ℕ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * k i) ^ 2 ≤
      (∑ i ∈ I, w i) * ((∑ i ∈ I, w i * k i) +
        (∑ i ∈ I, w i * k i * (k i - 1))) := by
  have hcauchy : (∑ i ∈ I, w i * k i) ^ 2 ≤
      (∑ i ∈ I, w i) * (∑ i ∈ I, w i * k i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * k i)
    have h1 : ∑ i ∈ I, Real.sqrt (w i) * (Real.sqrt (w i) * k i) = ∑ i ∈ I, w i * k i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have h2 : ∑ i ∈ I, Real.sqrt (w i) ^ 2 = ∑ i ∈ I, w i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Real.sq_sqrt (hw i hi)
    have h3 : ∑ i ∈ I, (Real.sqrt (w i) * k i) ^ 2 = ∑ i ∈ I, w i * k i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [h1, h2, h3] at hcs
    exact hcs
  have hsum : (∑ i ∈ I, w i * k i ^ 2) =
      (∑ i ∈ I, w i * k i) + (∑ i ∈ I, w i * k i * (k i - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum] at hcauchy
  exact hcauchy

private lemma tailRealEnd (C D S M H : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hsecond : S ^ 2 ≤ C * (S + M))
    (hMbound : M ≤ H ^ 2 * D)
    (hthreshold : H * Real.sqrt (2 * C * D) ≤ S) : S ≤ 2 * C := by
  have harg : 0 ≤ 2 * C * D := by positivity
  have hroot : 0 ≤ Real.sqrt (2 * C * D) := Real.sqrt_nonneg _
  have hx : 0 ≤ H * Real.sqrt (2 * C * D) := mul_nonneg hH hroot
  have hsquare : (H * Real.sqrt (2 * C * D)) ^ 2 ≤ S ^ 2 := by
    nlinarith only [hthreshold, hx, hS]
  have hrad : (Real.sqrt (2 * C * D)) ^ 2 = 2 * C * D := Real.sq_sqrt harg
  have hprod : H ^ 2 * (2 * C * D) ≤ S ^ 2 := by
    rw [mul_pow, hrad] at hsquare
    exact hsquare
  have hCM : C * M ≤ S ^ 2 / 2 := by
    have hCmul : C * M ≤ C * (H ^ 2 * D) := mul_le_mul_of_nonneg_left hMbound hC
    linarith [show C * (H ^ 2 * D) = H ^ 2 * (2 * C * D) / 2 by ring]
  have hquad : S ^ 2 ≤ 2 * C * S := by
    have h1 : C * (S + M) = C * S + C * M := by ring
    linarith only [hsecond, h1, hCM]
  by_contra hn
  have hbad : 2 * C < S := by linarith only [hn]
  have hCs : 0 ≤ 2 * C := by linarith only [hC]
  have hspos : 0 < S := lt_of_le_of_lt hCs hbad
  have hmpos : 0 < S * (S - 2 * C) := mul_pos hspos (by linarith only [hbad])
  nlinarith only [hmpos, hquad]

theorem Conjectures.TwinPrimes.VaughanWeightedHitTail : (by
  classical
  exact
    ∀ N Q : ℕ, 2≤N → 0<Q → ∀ (a : ℕ → ℕ) (c : ℕ → ℝ), (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q ∧ |c q| ≤ 1) →
        let I := Finset.Ioc Q (2*Q)
        let C := ∑ q ∈ I, |c q|
        let D := (Finset.Ico 1 N).sup (fun h => (I.filter (fun q => q ∣ h)).card)
        let d := fun n : ℕ => ∑ q ∈ I.filter (fun q => n % q = (a q) % q), |c q|
        let H := (Finset.Icc 1 N).filter (fun n => max 1 (Real.sqrt (2*C*(D : ℝ))) < d n)
        (∑ n ∈ H, d n) + (H.card : ℝ) ≤ 4*C) := by
  classical
  intro N Q _hN _hQ a c hc
  dsimp only
  set I : Finset ℕ := Finset.Ioc Q (2 * Q)
  set C : ℝ := ∑ q ∈ I, |c q|
  set D : ℕ := (Finset.Ico 1 N).sup (fun h => (I.filter (fun q => q ∣ h)).card)
  let b : ℕ → ℕ → Prop := fun n q => n % q = (a q) % q
  let d : ℕ → ℝ := fun n => ∑ q ∈ I.filter (b n), |c q|
  set H : Finset ℕ := (Finset.Icc 1 N).filter (fun n => max 1 (Real.sqrt (2 * C * (D : ℝ))) < d n)
  let S : ℝ := ∑ n ∈ H, d n
  let k : ℕ → ℝ := fun q => ((H.filter (fun n => b n q)).card : ℝ)
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun q _ => abs_nonneg (c q))
  have hS_eq : S = ∑ q ∈ I, |c q| * k q :=
    firstMoment_generic I H b (fun q => |c q|)
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun q _ => abs_nonneg (c q)))
  have hM : ∑ q ∈ I, |c q| * k q * (k q - 1) ≤ (H.card : ℝ) ^ 2 * (D : ℝ) := by
    apply weighted_second_bound I H b (fun q => |c q|) D
    · intro q hq; exact (hc q hq).2
    · intro p hp
      rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
      have h1 : p.1 ∈ Finset.Icc 1 N := (Finset.mem_filter.1 hp1).1
      have h2 : p.2 ∈ Finset.Icc 1 N := (Finset.mem_filter.1 hp2).1
      exact pair_count_le_sup N I a p.1 p.2 (abs_diff_in_Ico h1 h2 hne)
  have hsecond : S ^ 2 ≤ C * (S + ∑ q ∈ I, |c q| * k q * (k q - 1)) := by
    rw [hS_eq]
    exact moment_algebra I (fun q => |c q|) k (fun q _ => abs_nonneg (c q))
  have hH_le_S : (H.card : ℝ) ≤ S := by
    have h1 : ∑ _n ∈ H, (1 : ℝ) ≤ ∑ n ∈ H, d n := by
      apply Finset.sum_le_sum
      intro n hn
      have hlt := (Finset.mem_filter.1 hn).2
      exact le_trans (le_max_left 1 _) (le_of_lt hlt)
    simpa [S] using h1
  have hthresh : (H.card : ℝ) * Real.sqrt (2 * C * (D : ℝ)) ≤ S := by
    have h1 : ∑ _n ∈ H, Real.sqrt (2 * C * (D : ℝ)) ≤ ∑ n ∈ H, d n := by
      apply Finset.sum_le_sum
      intro n hn
      have hlt := (Finset.mem_filter.1 hn).2
      exact le_trans (le_max_right 1 _) (le_of_lt hlt)
    simpa [S] using h1
  have hS_le : S ≤ 2 * C :=
    tailRealEnd C (D : ℝ) S (∑ q ∈ I, |c q| * k q * (k q - 1)) (H.card : ℝ)
      hC0 (Nat.cast_nonneg D) hS0 (Nat.cast_nonneg H.card) hsecond hM hthresh
  change S + (H.card : ℝ) ≤ 4 * C
  linarith only [hH_le_S, hS_le]

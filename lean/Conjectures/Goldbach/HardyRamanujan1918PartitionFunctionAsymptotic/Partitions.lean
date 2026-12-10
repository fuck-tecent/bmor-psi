import Mathlib
import Conjectures.Goldbach.HardyRamanujan1918PartitionFunctionAsymptotic.InfiniteProducts

/-
Copyright (c) 2026 contributors to lixiang90's Analytic Number Theory project. All rights reserved.
Adapted from Partitions. Licensed under Apache 2.0.
-/

noncomputable section

open Finset Filter Asymptotics Topology MeasureTheory

open scoped BigOperators Nat PowerSeries PowerSeries.WithPiTopology

namespace GoldbachPartition

section PartitionCount

def partitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

def restrictedPartitionCount (n m : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (· ≤ m))

@[simp]
theorem restrictedPartitionCount_zero_left (m : ℕ) : restrictedPartitionCount 0 m = 1 := by
  rw [restrictedPartitionCount]
  have huniv : Nat.Partition.restricted 0 (· ≤ m) = Finset.univ := by
    ext p
    simp [Nat.Partition.restricted]
  rw [huniv, Finset.card_univ, Fintype.card_unique]

@[simp]
theorem restrictedPartitionCount_zero_right {n : ℕ} (hn : 1 ≤ n) :
    restrictedPartitionCount n 0 = 0 := by
  rw [restrictedPartitionCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have ha0 := p.parts_pos ha
  have hale := hp a ha
  omega

theorem restrictedPartitionCount_le (n m : ℕ) :
    restrictedPartitionCount n m ≤ partitionCount n := by
  rw [restrictedPartitionCount, partitionCount, ← Finset.card_univ]
  exact Finset.card_le_univ _

theorem restrictedPartitionCount_eq_of_le {n m : ℕ} (hnm : n ≤ m) :
    restrictedPartitionCount n m = partitionCount n := by
  rw [restrictedPartitionCount, partitionCount, ← Finset.card_univ]
  congr 1
  ext p
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans hnm

theorem restrictedPartitionCount_succ (n m : ℕ) :
    restrictedPartitionCount n (m + 1) =
      restrictedPartitionCount n m +
        (if m + 1 ≤ n then restrictedPartitionCount (n - (m + 1)) (m + 1) else 0) := by
  classical
  set S := Nat.Partition.restricted n (· ≤ m + 1)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p : Nat.Partition n => m + 1 ∈ p.parts)
  have hnot : S.filter (fun p => m + 1 ∉ p.parts) = Nat.Partition.restricted n (· ≤ m) := by
    ext p
    simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hnotmem⟩ i hi
      have h1 := hle i hi
      have hne : i ≠ m + 1 := fun h => hnotmem (h ▸ hi)
      omega
    · intro hle
      refine ⟨fun i hi => (hle i hi).trans (Nat.le_succ m), fun hmem => ?_⟩
      have := hle (m + 1) hmem
      omega
  have hmem : #(S.filter (fun p => m + 1 ∈ p.parts)) =
      if m + 1 ≤ n then restrictedPartitionCount (n - (m + 1)) (m + 1) else 0 := by
    split_ifs with hmn
    · rw [restrictedPartitionCount]
      refine Finset.card_bij
        (fun p hp =>
          let hp' : m + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
          Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m + 1) hmn ⟨p, hp'⟩)
        ?_ ?_ ?_
      · intro p hp
        simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        have hip : i ∈ p.parts :=
          Multiset.mem_of_le (Multiset.erase_le (m + 1) p.parts) hi
        exact hp.1 i hip
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : m + 1 ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
        have hp₂' : m + 1 ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
        have hinj := (Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m + 1) hmn).injective heq
        exact congrArg Subtype.val hinj
      · intro q hq
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let e := Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ m + 1) hmn
        refine ⟨(e.symm q).1, ?_, ?_⟩
        · simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i hi => ?_, (e.symm q).2⟩
          rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hi
          rcases Multiset.mem_cons.mp hi with rfl | hiq
          · exact le_rfl
          · exact hq i hiq
        · exact Equiv.apply_symm_apply e q
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' : m + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
      exact hmn (Nat.Partition.le_of_mem_parts hp')
  simp_rw [restrictedPartitionCount] at hmem ⊢
  rw [← hsplit, add_comm, hnot, hmem]

end PartitionCount

section GeneratingFunction

def partitionGenFun (z : ℂ) : ℂ :=
  (∏' k : ℕ, (1 - z ^ (k + 1)))⁻¹

def partitionGenFunReal (x : ℝ) : ℝ :=
  (∏' k : ℕ, (1 - x ^ (k + 1)))⁻¹

theorem summable_norm_neg_pow_succ {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ => ‖-z ^ (k + 1)‖ := by
  have hgeom : Summable fun k : ℕ => ‖z‖ ^ k := summable_geometric_of_lt_one (norm_nonneg _) hz
  simpa [norm_neg, norm_pow, pow_succ] using hgeom.mul_right ‖z‖

theorem multipliable_one_sub_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Multipliable fun k : ℕ => (1 : ℂ) - z ^ (k + 1) := by
  simpa [sub_eq_add_neg] using
    GoldbachPartition.Products.multipliable_one_add_of_summable_norm
      (summable_norm_neg_pow_succ hz)

theorem tprod_one_sub_pow_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    ∏' k : ℕ, ((1 : ℂ) - z ^ (k + 1)) ≠ 0 := by
  have hne : ∀ k : ℕ, (1 : ℂ) + (-z ^ (k + 1)) ≠ 0 := by
    intro k hk
    have hnorm : ‖z‖ ^ (k + 1) = 1 := by
      have h1 : z ^ (k + 1) = 1 := by linear_combination -hk
      simpa [norm_pow] using congrArg norm h1
    have hlt : ‖z‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero k)
    linarith
  simpa [sub_eq_add_neg] using
    GoldbachPartition.Products.tprod_one_add_ne_zero
      (summable_norm_neg_pow_succ hz) hne

theorem multipliable_one_sub_pow_real {x : ℝ} (hx : |x| < 1) :
    Multipliable fun k : ℕ => (1 : ℝ) - x ^ (k + 1) := by
  have hgeom : Summable fun k : ℕ => ‖-x ^ (k + 1)‖ := by
    have hg : Summable fun k : ℕ => |x| ^ k := summable_geometric_of_lt_one (abs_nonneg _) hx
    simpa [Real.norm_eq_abs, abs_neg, abs_pow, pow_succ] using hg.mul_right |x|
  simpa [sub_eq_add_neg] using
    GoldbachPartition.Products.multipliable_one_add_of_summable_norm hgeom

theorem tprod_one_sub_pow_real_ne_zero {x : ℝ} (hx : |x| < 1) :
    ∏' k : ℕ, ((1 : ℝ) - x ^ (k + 1)) ≠ 0 := by
  have hne : ∀ k : ℕ, (1 : ℝ) + (-x ^ (k + 1)) ≠ 0 := by
    intro k hk
    have h1 : |x| ^ (k + 1) = 1 := by
      have : x ^ (k + 1) = 1 := by linarith
      simpa [abs_pow] using congrArg abs this
    have hlt : |x| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg _) hx (Nat.succ_ne_zero k)
    linarith
  have hgeom : Summable fun k : ℕ => ‖-x ^ (k + 1)‖ := by
    have hg : Summable fun k : ℕ => |x| ^ k := summable_geometric_of_lt_one (abs_nonneg _) hx
    simpa [Real.norm_eq_abs, abs_neg, abs_pow, pow_succ] using hg.mul_right |x|
  simpa [sub_eq_add_neg] using
    GoldbachPartition.Products.tprod_one_add_ne_zero hgeom hne

theorem partitionGenFun_ofReal {x : ℝ} (hx : |x| < 1) :
    partitionGenFun (x : ℂ) = (partitionGenFunReal x : ℂ) := by
  unfold partitionGenFun partitionGenFunReal
  have hm := multipliable_one_sub_pow_real hx
  have hprod : HasProd (fun k : ℕ => ((1 : ℂ) - (x : ℂ) ^ (k + 1)))
      ((∏' k : ℕ, ((1 : ℝ) - x ^ (k + 1)) : ℝ) : ℂ) := by
    have hc := (Complex.continuous_ofReal.tendsto _).comp hm.hasProd
    refine hc.congr fun s => ?_
    simp only [Function.comp_apply, Complex.ofReal_prod, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
  rw [hprod.tprod_eq]
  push_cast
  rfl

theorem partitionGenFun_eq_tprod_inv {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ => ((1 : ℂ) - z ^ (k + 1))⁻¹) (partitionGenFun z) := by
  have hm := multipliable_one_sub_pow hz
  have hnez := tprod_one_sub_pow_ne_zero hz
  have hinv := (continuousAt_inv₀ hnez).tendsto.comp hm.hasProd
  refine hinv.congr fun s => ?_
  simp [Finset.prod_inv_distrib]

theorem restrictedPartitionCount_succ_eq_sum_dvd (n M : ℕ) :
    restrictedPartitionCount n (M + 1) =
      ∑ a ∈ Finset.range (n + 1),
        restrictedPartitionCount a M * (if M + 1 ∣ n - a then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [restrictedPartitionCount_succ]
    rw [Finset.sum_range_succ, Nat.sub_self]
    simp only [dvd_zero, ↓reduceIte, mul_one]
    rw [add_comm]
    congr 1
    by_cases hmn : M + 1 ≤ n
    · simp only [hmn, ↓reduceIte]
      have hlt : n - (M + 1) < n := by omega
      rw [ih (n - (M + 1)) hlt]
      have hsplit : Finset.range n =
          Finset.range (n - (M + 1) + 1) ∪ Finset.Ico (n - (M + 1) + 1) n := by
        ext a; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n - (M + 1) + 1)) (Finset.Ico (n - (M + 1) + 1) n) := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ a ∈ Finset.Ico (n - (M + 1) + 1) n,
          restrictedPartitionCount a M * (if M + 1 ∣ n - a then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_Ico] at ha
        have hnot : ¬ M + 1 ∣ n - a := by
          intro ⟨q, hq⟩
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · omega
          · have : M + 1 ≤ n - a := by
              rw [hq]; exact Nat.le_mul_of_pos_right _ hqpos
            omega
        simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have ha_le : a ≤ n - (M + 1) := by omega
      have hdvd_iff : M + 1 ∣ n - a ↔ M + 1 ∣ (n - (M + 1)) - a := by
        have heq : n - a = (M + 1) + (n - (M + 1) - a) := by omega
        rw [heq, Nat.dvd_add_self_left]
      simp [hdvd_iff]
    · simp only [hmn, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hnot : ¬ M + 1 ∣ n - a := by
        intro ⟨q, hq⟩
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · omega
        · have : M + 1 ≤ n - a := by
            rw [hq]; exact Nat.le_mul_of_pos_right _ hqpos
          omega
      simp [hnot]

theorem hasSum_restrictedPartitionCount (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (restrictedPartitionCount n M : ℂ) * z ^ n)
      (∏ k ∈ Finset.range M, ((1 : ℂ) - z ^ (k + 1))⁻¹) ∧
    Summable (fun n : ℕ => ‖(restrictedPartitionCount n M : ℂ) * z ^ n‖) := by
  induction M with
  | zero =>
    have hs : HasSum (fun n : ℕ => (restrictedPartitionCount n 0 : ℂ) * z ^ n) 1 := by
      have hs0 := hasSum_single (0 : ℕ) (f := fun n : ℕ => (restrictedPartitionCount n 0 : ℂ) * z ^ n)
        fun n hn => by simp [restrictedPartitionCount_zero_right (Nat.one_le_iff_ne_zero.mpr hn)]
      simpa using hs0
    have hnorm : Summable (fun n : ℕ => ‖(restrictedPartitionCount n 0 : ℂ) * z ^ n‖) := by
      refine (hasSum_single (0 : ℕ)
        (f := fun n : ℕ => ‖(restrictedPartitionCount n 0 : ℂ) * z ^ n‖) fun n hn => ?_).summable
      simp [restrictedPartitionCount_zero_right (Nat.one_le_iff_ne_zero.mpr hn)]
    exact ⟨by simpa using hs, hnorm⟩
  | succ M ih =>
    obtain ⟨ih_sum, ih_norm⟩ := ih
    let g : ℕ → ℂ := fun b => (if M + 1 ∣ b then (1 : ℂ) else 0) * z ^ b
    have hg_norm : Summable fun b : ℕ => ‖g b‖ := by
      have hgeom : Summable fun b : ℕ => ‖z‖ ^ b := summable_geometric_of_lt_one (norm_nonneg _) hz
      refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun b => ?_
      dsimp [g]
      rw [norm_mul, norm_pow]
      split_ifs
      · simp
      · simp [pow_nonneg (norm_nonneg z)]
    have hg_sum : HasSum g ((1 : ℂ) - z ^ (M + 1))⁻¹ := by
      have hpow : ‖z ^ (M + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero M)
      have hgeom : HasSum (fun j : ℕ => (z ^ (M + 1)) ^ j) ((1 : ℂ) - z ^ (M + 1))⁻¹ :=
        hasSum_geometric_of_norm_lt_one hpow
      refine (Function.Injective.hasSum_iff (g := fun j : ℕ => (M + 1) * j) (f := g) ?_ ?_).mp ?_
      · intro a b hab
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) hab
      · intro b hb
        simp only [Set.mem_range, not_exists] at hb
        have hnot : ¬ M + 1 ∣ b := fun ⟨j, hj⟩ => hb j hj.symm
        simp [g, hnot]
      · refine hgeom.congr_fun fun j => ?_
        simp [g, pow_mul]
    have hmul := hasSum_sum_range_mul_of_summable_norm ih_norm hg_norm
    have hmul_norm := summable_norm_sum_mul_range_of_summable_norm ih_norm hg_norm
    have heq_fn : (fun n : ℕ => ∑ a ∈ Finset.range (n + 1),
        ((restrictedPartitionCount a M : ℂ) * z ^ a) * g (n - a)) =
        (fun n : ℕ => (restrictedPartitionCount n (M + 1) : ℂ) * z ^ n) := by
      ext n
      calc ∑ a ∈ Finset.range (n + 1),
            ((restrictedPartitionCount a M : ℂ) * z ^ a) * g (n - a)
          = ∑ a ∈ Finset.range (n + 1),
              ((restrictedPartitionCount a M * (if M + 1 ∣ n - a then 1 else 0) : ℕ) : ℂ) *
                z ^ n := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            dsimp [g]
            split_ifs with hdvd
            · push_cast
              rw [one_mul, mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' han]
            · simp
        _ = (restrictedPartitionCount n (M + 1) : ℂ) * z ^ n := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, restrictedPartitionCount_succ_eq_sum_dvd]
    have hmul' : HasSum (fun n : ℕ => (restrictedPartitionCount n (M + 1) : ℂ) * z ^ n)
        ((∑' n : ℕ, (restrictedPartitionCount n M : ℂ) * z ^ n) * ∑' n : ℕ, g n) :=
      heq_fn ▸ hmul
    have hmul_norm' : Summable fun n : ℕ => ‖(restrictedPartitionCount n (M + 1) : ℂ) * z ^ n‖ := by
      refine hmul_norm.congr fun n => ?_
      exact congrArg norm (congrFun heq_fn n)
    rw [ih_sum.tsum_eq, hg_sum.tsum_eq] at hmul'
    rw [Finset.prod_range_succ]
    exact ⟨hmul', hmul_norm'⟩

theorem summable_partitionCount_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => (partitionCount n : ℝ) * r ^ n := by
  have hrC : ‖(r : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, (partitionCount n : ℝ) * r ^ n ≤
      (∏' k : ℕ, ((1 : ℝ) - r ^ (k + 1)))⁻¹ := by
    intro N
    obtain ⟨hsum, _⟩ := hasSum_restrictedPartitionCount N hrC
    have hsumR : HasSum (fun n : ℕ => (restrictedPartitionCount n N : ℝ) * r ^ n)
        (∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1))⁻¹) := by
      have hprodC : (∏ k ∈ Finset.range N, ((1 : ℂ) - (r : ℂ) ^ (k + 1))⁻¹) =
          ((∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1))⁻¹ : ℝ) : ℂ) := by
        simp only [Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_pow]
      rw [hprodC] at hsum
      have hc := (Complex.continuous_re.tendsto _).comp hsum
      rw [Complex.ofReal_re] at hc
      exact hc.congr fun s => by
        simp only [Function.comp_apply, Complex.re_sum, ← Complex.ofReal_natCast,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hle1 : ∑ n ∈ Finset.range N, (partitionCount n : ℝ) * r ^ n =
        ∑ n ∈ Finset.range N, (restrictedPartitionCount n N : ℝ) * r ^ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : n ≤ N := (Finset.mem_range.mp hn).le
      rw [restrictedPartitionCount_eq_of_le hnN]
    have hle2 : ∑ n ∈ Finset.range N, (restrictedPartitionCount n N : ℝ) * r ^ n ≤
        ∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1))⁻¹ := by
      exact hsumR.summable.sum_le_tsum (Finset.range N)
        (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) |>.trans_eq hsumR.tsum_eq
    have hle3 : ∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1))⁻¹ ≤
        (∏' k : ℕ, ((1 : ℝ) - r ^ (k + 1)))⁻¹ := by
      have hm := multipliable_one_sub_pow_real (by rwa [abs_of_nonneg hr0])
      have hpos : 0 < ∏' k : ℕ, ((1 : ℝ) - r ^ (k + 1)) := by
        have hne := tprod_one_sub_pow_real_ne_zero (by rwa [abs_of_nonneg hr0])
        have hnonneg : 0 ≤ ∏' k : ℕ, ((1 : ℝ) - r ^ (k + 1)) := by
          refine ge_of_tendsto hm.hasProd (Eventually.of_forall fun s => Finset.prod_nonneg fun k _ => ?_)
          have : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
          linarith
        exact lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hprod_le : ∏' k : ℕ, ((1 : ℝ) - r ^ (k + 1)) ≤
          ∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1)) := by
        refine le_of_tendsto hm.hasProd ?_
        refine Filter.eventually_atTop.mpr ⟨Finset.range N, fun s hs => ?_⟩
        rw [← Finset.prod_sdiff hs]
        have htail : ∏ k ∈ s \ Finset.range N, ((1 : ℝ) - r ^ (k + 1)) ≤ 1 := by
          refine Finset.prod_le_one₀ (fun k _ => ?_) (fun k _ => ?_)
          · have hpow : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
            linarith
          · have hpow : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 (k + 1)
            linarith
        have hfront : 0 ≤ ∏ k ∈ Finset.range N, ((1 : ℝ) - r ^ (k + 1)) :=
          Finset.prod_nonneg fun k _ => by have hpow : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le; linarith
        calc (∏ k ∈ s \ Finset.range N, (1 - r ^ (k + 1))) *
              ∏ k ∈ Finset.range N, (1 - r ^ (k + 1))
            ≤ 1 * ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) :=
              mul_le_mul_of_nonneg_right htail hfront
          _ = ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) := one_mul _
      rw [Finset.prod_inv_distrib]
      exact inv_anti₀ hpos hprod_le
    exact hle1.le.trans (hle2.trans hle3)
  exact summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) hbound

theorem summable_norm_partitionCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(partitionCount n : ℂ) * z ^ n‖ := by
  have hs := summable_partitionCount_mul_pow_real (norm_nonneg z) hz
  simpa [norm_mul, norm_pow] using hs

theorem summable_partitionCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => (partitionCount n : ℂ) * z ^ n :=
  (summable_norm_partitionCount_mul_pow hz).of_norm

theorem hasSum_partitionCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (partitionCount n : ℂ) * z ^ n) (partitionGenFun z) := by
  have hs := summable_partitionCount_mul_pow hz
  suffices h : ∑' n : ℕ, (partitionCount n : ℂ) * z ^ n = partitionGenFun z by
    rw [← h]; exact hs.hasSum
  have hprod : Tendsto (fun M : ℕ => ∏ k ∈ Finset.range M, ((1 : ℂ) - z ^ (k + 1))⁻¹)
      atTop (𝓝 (partitionGenFun z)) :=
    (partitionGenFun_eq_tprod_inv hz).tendsto_prod_nat
  have hsum_tendsto :
      Tendsto (fun M : ℕ => ∑' n : ℕ, (restrictedPartitionCount n M : ℂ) * z ^ n)
        atTop (𝓝 (∑' n : ℕ, (partitionCount n : ℂ) * z ^ n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsR := summable_partitionCount_mul_pow_real (norm_nonneg z) hz
    have htail_lim : Tendsto (fun M : ℕ =>
        (∑' n : ℕ, (partitionCount n : ℝ) * ‖z‖ ^ n) -
          ∑ n ∈ Finset.range M, (partitionCount n : ℝ) * ‖z‖ ^ n) atTop (𝓝 0) := by
      have hpart : Tendsto (fun M : ℕ =>
          ∑ n ∈ Finset.range M, (partitionCount n : ℝ) * ‖z‖ ^ n)
          atTop (𝓝 (∑' n : ℕ, (partitionCount n : ℝ) * ‖z‖ ^ n)) :=
        hsR.hasSum.tendsto_sum_nat
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, (partitionCount n : ℝ) * ‖z‖ ^ n)).sub hpart
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail_lim) ε hε
    refine ⟨M₀, fun M hM => ?_⟩
    obtain ⟨hM_sum, hM_norm⟩ := hasSum_restrictedPartitionCount M hz
    have hM_summable : Summable fun n : ℕ => (restrictedPartitionCount n M : ℂ) * z ^ n :=
      hM_sum.summable
    have hdiff :
        (∑' n : ℕ, (restrictedPartitionCount n M : ℂ) * z ^ n) -
          (∑' n : ℕ, (partitionCount n : ℂ) * z ^ n) =
        ∑' n : ℕ, ((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n := by
      rw [← hM_summable.tsum_sub hs]
      refine tsum_congr fun n => by ring
    rw [dist_eq_norm, hdiff]
    have hnorm_sum :
        ‖∑' n : ℕ, ((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n‖ ≤
          ∑' n : ℕ, (if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) := by
      have hterm_le : ∀ n : ℕ,
          ‖((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n‖ ≤
            (if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) := by
        intro n
        by_cases hnM : M ≤ n
        · simp only [hnM, ↓reduceIte, norm_mul, norm_pow]
          have hsub_le : ‖(restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)‖ ≤
              (partitionCount n : ℝ) := by
            have hleR : (restrictedPartitionCount n M : ℝ) ≤ partitionCount n := by
              exact_mod_cast restrictedPartitionCount_le n M
            have hcast : ((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) =
                (((restrictedPartitionCount n M : ℝ) - partitionCount n : ℝ) : ℂ) := by
              norm_cast
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hleR)]
            have h0 : (0 : ℝ) ≤ restrictedPartitionCount n M := Nat.cast_nonneg _
            linarith
          exact mul_le_mul_of_nonneg_right hsub_le (pow_nonneg (norm_nonneg _) _)
        · have hn_lt : n ≤ M := by omega
          simp only [hnM, ↓reduceIte]
          rw [restrictedPartitionCount_eq_of_le hn_lt]
          simp
      have hs_ite : Summable fun n : ℕ => if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0 :=
        hsR.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs; exact le_rfl; positivity)
      have hs_diff_norm :
          Summable fun n : ℕ => ‖((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n‖ :=
        hs_ite.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      calc ‖∑' n : ℕ, ((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n‖
          ≤ ∑' n : ℕ, ‖((restrictedPartitionCount n M : ℂ) - (partitionCount n : ℂ)) * z ^ n‖ :=
            norm_tsum_le_tsum_norm hs_diff_norm
        _ ≤ ∑' n : ℕ, (if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) :=
            hs_diff_norm.tsum_le_tsum hterm_le hs_ite
    have htail_eq :
        ∑' n : ℕ, (if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) =
          (∑' n : ℕ, (partitionCount n : ℝ) * ‖z‖ ^ n) -
            ∑ n ∈ Finset.range M, (partitionCount n : ℝ) * ‖z‖ ^ n := by
      have hsum_add := hsR.sum_add_tsum_nat_add M
      have hite_shift :
          ∑' n : ℕ, (if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) =
            ∑' n : ℕ, (partitionCount (n + M) : ℝ) * ‖z‖ ^ (n + M) := by
        have h1 : ∀ n : ℕ, (if M ≤ n + M then (partitionCount (n + M) : ℝ) * ‖z‖ ^ (n + M) else 0) =
            (partitionCount (n + M) : ℝ) * ‖z‖ ^ (n + M) := fun n => by
          simp only [Nat.le_add_left M n, ↓reduceIte]
        have hinj : Function.Injective (fun n : ℕ => n + M) := fun a b h => Nat.add_right_cancel h
        have hsupp : Function.support (fun n : ℕ =>
            if M ≤ n then (partitionCount n : ℝ) * ‖z‖ ^ n else 0) ⊆
              Set.range (fun k : ℕ => k + M) := by
          intro n hn
          rw [Function.mem_support] at hn
          by_cases hle : M ≤ n
          · exact ⟨n - M, Nat.sub_add_cancel hle⟩
          · simp [hle] at hn
        have heq := (Function.Injective.tsum_eq hinj hsupp).symm
        simpa [h1] using heq
      rw [hite_shift]
      linarith
    have hM_dist := hM₀ M hM
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by
      have := hsR.sum_le_tsum (Finset.range M) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg z) n))
      linarith)] at hM_dist
    linarith
  have heq_seq : (fun M : ℕ => ∑' n : ℕ, (restrictedPartitionCount n M : ℂ) * z ^ n) =
      (fun M : ℕ => ∏ k ∈ Finset.range M, ((1 : ℂ) - z ^ (k + 1))⁻¹) := by
    ext M
    exact (hasSum_restrictedPartitionCount M hz).1.tsum_eq
  rw [heq_seq] at hsum_tendsto
  exact tendsto_nhds_unique hsum_tendsto hprod

theorem tsum_partitionCount_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (partitionCount n : ℂ) * z ^ n = (∏' k : ℕ, ((1 : ℂ) - z ^ (k + 1)))⁻¹ :=
  (hasSum_partitionCount_mul_pow hz).tsum_eq

theorem hasSum_partitionCount_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (partitionCount n : ℝ) * x ^ n) (partitionGenFunReal x) := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hsum := hasSum_partitionCount_mul_pow hxC
  rw [partitionGenFun_ofReal hx] at hsum
  have hc := (Complex.continuous_re.tendsto _).comp hsum
  rw [Complex.ofReal_re] at hc
  exact hc.congr fun s => by
    simp only [Function.comp_apply, Complex.re_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem tsum_partitionCount_mul_pow_real {x : ℝ} (hx : |x| < 1) :
    ∑' n : ℕ, (partitionCount n : ℝ) * x ^ n = (∏' k : ℕ, ((1 : ℝ) - x ^ (k + 1)))⁻¹ :=
  (hasSum_partitionCount_mul_pow_real hx).tsum_eq

end GeneratingFunction

section AsymptoticBounds

theorem partitionGenFunReal_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < partitionGenFunReal x := by
  have hx : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hm := multipliable_one_sub_pow_real hx
  have hne := tprod_one_sub_pow_real_ne_zero hx
  have hnonneg : 0 ≤ ∏' k : ℕ, ((1 : ℝ) - x ^ (k + 1)) := by
    refine ge_of_tendsto hm.hasProd (Eventually.of_forall fun s => Finset.prod_nonneg fun k _ => ?_)
    have : x ^ (k + 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    linarith
  have hpos : 0 < ∏' k : ℕ, ((1 : ℝ) - x ^ (k + 1)) := lt_of_le_of_ne hnonneg (Ne.symm hne)
  exact inv_pos.mpr hpos

end AsymptoticBounds

section CircleMethodAndRademacher

private def eChar (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * α * Complex.I)

private lemma intervalIntegral_eChar_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, eChar (α * (m : ℝ)) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm, eChar]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := 2 * Real.pi * (m : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Int.cast_ne_zero.mpr hm))
        Complex.I_ne_zero
    let F : ℝ → ℂ := fun α => eChar (α * (m : ℝ)) / c
    have he_eq : ∀ α : ℝ, eChar (α * (m : ℝ)) = Complex.exp (c * (α : ℂ)) := fun α => by
      dsimp [eChar, c]; congr 1; push_cast; ring
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eChar (α * (m : ℝ))) α := by
      intro α _
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) α :=
        ((hasDerivAt_id α).ofReal_comp).const_mul c
      have hF : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (α : ℂ)) * (c * 1) / c) α := hlin.cexp.div_const c
      have hF_eq : (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) = F := by
        ext t; simp [F, he_eq t]
      rw [hF_eq] at hF
      convert hF using 1
      rw [he_eq α, mul_one, mul_div_cancel_right₀ _ hc]
    have hint : IntervalIntegrable (fun α : ℝ => eChar (α * (m : ℝ))) volume 0 1 := by
      have hcont : Continuous fun α : ℝ => eChar (α * (m : ℝ)) := by
        dsimp [eChar]; fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : eChar ((1 : ℝ) * (m : ℝ)) = 1 := by
      dsimp [eChar]
      push_cast
      rw [one_mul, show (2 : ℂ) * Real.pi * (m : ℂ) * Complex.I =
          (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have h0 : eChar ((0 : ℝ) * (m : ℝ)) = 1 := by simp [eChar]
    dsimp [F]
    rw [h1, h0, sub_self]

theorem partitionCount_eq_intervalIntegral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (partitionCount n : ℂ) =
      (r : ℂ) ^ (-(n : ℤ)) *
        ∫ θ in (0 : ℝ)..1,
          partitionGenFun ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) *
            Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I) := by
  let f : ℝ → ℂ := fun θ =>
    (r : ℂ) ^ (-(n : ℤ)) *
      partitionGenFun ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) *
      Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I)
  let S : ℕ → ℝ → ℂ := fun N θ =>
    (r : ℂ) ^ (-(n : ℤ)) *
      (∑ m ∈ Finset.range N,
        (partitionCount m : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ m) *
      Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I)
  have hnorm_z : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ = r := by
    intro θ
    have hexp_eq : (2 * Real.pi * (θ : ℂ) * Complex.I) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hexp_eq,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsR := summable_partitionCount_mul_pow_real hr0.le hr1
  have hunif : TendstoUniformlyOn S f atTop (Set.uIcc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hrn_pos : 0 < r ^ (-(n : ℤ)) := zpow_pos hr0 _
    have htail_lim : Tendsto (fun N : ℕ =>
        (∑' m : ℕ, (partitionCount m : ℝ) * r ^ m) -
          ∑ m ∈ Finset.range N, (partitionCount m : ℝ) * r ^ m) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, (partitionCount m : ℝ) * r ^ m)).sub
        hsR.hasSum.tendsto_sum_nat
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / r ^ (-(n : ℤ))) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN θ _ => ?_⟩
    have hz : ‖(r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ < 1 := by
      rw [hnorm_z θ]; exact hr1
    have hgen := tsum_partitionCount_mul_pow hz
    have hsC := summable_partitionCount_mul_pow hz
    have hsub_sum :
        partitionGenFun ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) -
          ∑ m ∈ Finset.range N,
            (partitionCount m : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ m =
          ∑' k : ℕ, (partitionCount (k + N) : ℂ) *
            ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N) := by
      rw [partitionGenFun, ← hgen, ← hsC.sum_add_tsum_nat_add N]
      ring
    have hnorm_e : ‖Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I)‖ = 1 := by
      have hexp_eq : (-2 * Real.pi * ((n : ℝ) : ℂ) * (θ : ℂ) * Complex.I) =
          ((-2 * Real.pi * n * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp_eq, Complex.norm_exp_ofReal_mul_I]
    have hnorm_rn : ‖(r : ℂ) ^ (-(n : ℤ))‖ = r ^ (-(n : ℤ)) := by
      rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hdiff_eq : f θ - S N θ =
        (r : ℂ) ^ (-(n : ℤ)) *
          (partitionGenFun ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) -
            ∑ m ∈ Finset.range N,
              (partitionCount m : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ m) *
          Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I) := by
      dsimp [f, S]; ring
    rw [dist_eq_norm, hdiff_eq, norm_mul, norm_mul, hnorm_rn, hnorm_e, mul_one,
        hsub_sum]
    have hshift_R : Summable fun k : ℕ => (partitionCount (k + N) : ℝ) * r ^ (k + N) :=
      (summable_nat_add_iff N).mpr hsR
    have hshift_C : Summable fun k : ℕ => ‖(partitionCount (k + N) : ℂ) *
        ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N)‖ := by
      refine hshift_R.congr fun k => ?_
      rw [norm_mul, norm_pow, hnorm_z θ, Complex.norm_natCast]
    have hnorm_le :
        ‖∑' k : ℕ, (partitionCount (k + N) : ℂ) *
            ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N)‖ ≤
          (∑' m : ℕ, (partitionCount m : ℝ) * r ^ m) -
            ∑ m ∈ Finset.range N, (partitionCount m : ℝ) * r ^ m := by
      calc ‖∑' k : ℕ, (partitionCount (k + N) : ℂ) *
              ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖(partitionCount (k + N) : ℂ) *
              ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N)‖ :=
            norm_tsum_le_tsum_norm hshift_C
        _ = ∑' k : ℕ, (partitionCount (k + N) : ℝ) * r ^ (k + N) := by
            refine tsum_congr fun k => ?_
            rw [norm_mul, norm_pow, hnorm_z θ, Complex.norm_natCast]
        _ = (∑' m : ℕ, (partitionCount m : ℝ) * r ^ m) -
              ∑ m ∈ Finset.range N, (partitionCount m : ℝ) * r ^ m := by
            have := hsR.sum_add_tsum_nat_add N
            linarith
    have hN0 := hN₀ N hN
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by
      have := hsR.sum_le_tsum (Finset.range N) fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)
      linarith)] at hN0
    calc r ^ (-(n : ℤ)) * ‖∑' k : ℕ, (partitionCount (k + N) : ℂ) *
            ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) ^ (k + N)‖
        ≤ r ^ (-(n : ℤ)) * ((∑' m : ℕ, (partitionCount m : ℝ) * r ^ m) -
            ∑ m ∈ Finset.range N, (partitionCount m : ℝ) * r ^ m) :=
          mul_le_mul_of_nonneg_left hnorm_le hrn_pos.le
      _ < r ^ (-(n : ℤ)) * (ε / r ^ (-(n : ℤ))) := mul_lt_mul_of_pos_left hN0 hrn_pos
      _ = ε := mul_div_cancel₀ _ hrn_pos.ne'
  have hcontS : ∀ N : ℕ, ContinuousOn (S N) (Set.uIcc 0 1) := by
    intro N
    refine Continuous.continuousOn ?_
    dsimp [S]
    have harg1 : Continuous fun θ : ℝ => (r : ℂ) * Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) :=
      continuous_const.fun_mul (Complex.continuous_exp.comp
        ((continuous_const.fun_mul Complex.continuous_ofReal).fun_mul continuous_const))
    have hsum : Continuous fun θ : ℝ =>
        ∑ m ∈ Finset.range N, (partitionCount m : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)) ^ m := by
      have hrec : ∀ s : Finset ℕ, Continuous fun θ : ℝ =>
          ∑ m ∈ s, (partitionCount m : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)) ^ m := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert m s hm ih =>
          simp_rw [Finset.sum_insert hm]
          exact (continuous_const.fun_mul (harg1.pow m)).fun_add ih
      exact hrec (Finset.range N)
    have harg2 : Continuous fun θ : ℝ => Complex.exp (-2 * Real.pi * (n : ℝ) * (θ : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((continuous_const.fun_mul Complex.continuous_ofReal).fun_mul continuous_const)
    exact (continuous_const.fun_mul hsum).fun_mul harg2
  have htend_int : Tendsto (fun N : ℕ => ∫ θ in (0 : ℝ)..1, S N θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, f θ)) :=
    hunif.tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall hcontS)
  have hS_val : ∀ N : ℕ, n < N → ∫ θ in (0 : ℝ)..1, S N θ = (partitionCount n : ℂ) := by
    intro N hN
    have hexpand : ∀ θ : ℝ, S N θ = ∑ m ∈ Finset.range N,
        ((partitionCount m : ℂ) * (r : ℂ) ^ ((m : ℤ) - n)) * eChar (θ * (((m : ℤ) - n : ℤ) : ℝ)) := by
      intro θ
      dsimp [S, eChar]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : ((r : ℂ) * Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)) ^ m =
          (r : ℂ) ^ m * Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul,
            show (m : ℕ) * (2 * Real.pi * (θ : ℂ) * Complex.I) =
              2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I by ring]
      have hr_pow : (r : ℂ) ^ (-(n : ℤ)) * (r : ℂ) ^ m = (r : ℂ) ^ ((m : ℤ) - n) := by
        rw [← zpow_natCast (r : ℂ) m, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hr0.ne')]
        exact congrArg ((r : ℂ) ^ ·) (by omega)
      have hexp_mul : Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * (n : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp (2 * Real.pi * ((θ * (((m : ℤ) - n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        exact congrArg Complex.exp (by push_cast; ring)
      rw [h1]
      calc (r : ℂ) ^ (-(n : ℤ)) *
            ((partitionCount m : ℂ) *
              ((r : ℂ) ^ m * Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I))) *
            Complex.exp (-2 * Real.pi * (n : ℂ) * (θ : ℂ) * Complex.I)
          = (partitionCount m : ℂ) * ((r : ℂ) ^ (-(n : ℤ)) * (r : ℂ) ^ m) *
              (Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-2 * Real.pi * (n : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        _ = (partitionCount m : ℂ) * (r : ℂ) ^ ((m : ℤ) - n) *
              Complex.exp (2 * Real.pi * ((θ * (((m : ℤ) - n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [hr_pow, hexp_mul]
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ m ∈ Finset.range N,
          ∫ θ in (0 : ℝ)..1, ((partitionCount m : ℂ) * (r : ℂ) ^ ((m : ℤ) - n)) *
            eChar (θ * (((m : ℤ) - n : ℤ) : ℝ)) =
            if m = n then (partitionCount n : ℂ) else 0 := by
        intro m _
        rw [intervalIntegral.integral_const_mul, intervalIntegral_eChar_int ((m : ℤ) - n)]
        by_cases hmn : m = n
        · subst hmn; simp
        · have hz : (m : ℤ) - n ≠ 0 := by omega
          simp [hz, hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hN, ↓reduceIte]
    · intro m _
      have hcont : Continuous fun θ : ℝ =>
          ((partitionCount m : ℂ) * (r : ℂ) ^ ((m : ℤ) - n)) *
            eChar (θ * (((m : ℤ) - n : ℤ) : ℝ)) :=
        continuous_const.fun_mul (Complex.continuous_exp.comp
          ((continuous_const.fun_mul (Complex.continuous_ofReal.comp
            (continuous_id.fun_mul continuous_const))).fun_mul continuous_const))
      exact hcont.intervalIntegrable 0 1
  have htend_const : Tendsto (fun N : ℕ => ∫ θ in (0 : ℝ)..1, S N θ) atTop (𝓝 (partitionCount n : ℂ)) :=
    tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => hS_val N (by omega)
  have heq_int : ∫ θ in (0 : ℝ)..1, f θ = (partitionCount n : ℂ) :=
    tendsto_nhds_unique htend_int htend_const
  have heq_f : ∀ θ : ℝ, f θ = (r : ℂ) ^ (-(n : ℤ)) *
      (partitionGenFun ((r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)) *
        Complex.exp (-2 * Real.pi * (n : ℝ) * θ * Complex.I)) := fun θ => by
    dsimp [f]; ring
  simp_rw [heq_f] at heq_int
  rw [← heq_int, intervalIntegral.integral_const_mul]

theorem norm_one_sub_mul_cexp_sq (r θ : ℝ) :
    ‖(1 : ℂ) - (r : ℂ) * Complex.exp (2 * Real.pi * θ * Complex.I)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * (Real.sin (Real.pi * θ)) ^ 2 := by
  have hexp : Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) =
      (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    have h := Complex.exp_mul_I (2 * Real.pi * (θ : ℂ))
    rw [show 2 * Real.pi * (θ : ℂ) * Complex.I = (2 * Real.pi * (θ : ℂ)) * Complex.I by ring, h]
    push_cast; rfl
  rw [hexp, Complex.sq_norm]
  have hre : ((1 : ℂ) - (r : ℂ) * ((Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).re = 1 - r * Real.cos (2 * Real.pi * θ) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, zero_mul, add_zero]
  have him : ((1 : ℂ) - (r : ℂ) * ((Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I)).im = -(r * Real.sin (2 * Real.pi * θ)) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_mul, zero_add, zero_sub]
  rw [Complex.normSq_apply, hre, him]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul', Real.cos_sq']
    ring
  have htrig : Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  calc (1 - r * Real.cos (2 * Real.pi * θ)) * (1 - r * Real.cos (2 * Real.pi * θ)) +
        -(r * Real.sin (2 * Real.pi * θ)) * -(r * Real.sin (2 * Real.pi * θ))
      = 1 - 2 * r * Real.cos (2 * Real.pi * θ) +
          r ^ 2 * (Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2) := by ring
    _ = 1 - 2 * r * (1 - 2 * Real.sin (Real.pi * θ) ^ 2) + r ^ 2 * 1 := by rw [htrig, hcos]
    _ = (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * θ) ^ 2 := by ring

def hardyRamanujanMainTerm (n : ℕ) : ℝ :=
  (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))

def HardyRamanujanAsymptotic : Prop :=
  (fun n : ℕ => (partitionCount n : ℝ)) ~[Filter.atTop] hardyRamanujanMainTerm

end CircleMethodAndRademacher

end GoldbachPartition

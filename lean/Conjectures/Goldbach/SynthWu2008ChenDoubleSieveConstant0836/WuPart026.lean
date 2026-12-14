import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart021
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart022

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSignedSieve

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

private theorem wu1730_primeProduct_eq_one_iff (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : S.prod id = 1 ↔ S = ∅ := by
  constructor
  · intro h
    have hf : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS
    simpa only [h, Nat.primeFactors_one] using hf.symm
  · rintro rfl
    exact Finset.prod_empty

theorem sum_powerset_partition (N B : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ s ∈ N.powerset, f (s \ B) (s ∩ B)) =
      ∑ r ∈ (N \ B).powerset, ∑ a ∈ (N ∩ B).powerset, f r a := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s \ B, s ∩ B)) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (by
      intro p hp
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩),
      Finset.mem_powerset.mpr (by
        intro p hp
        exact mem_inter.mpr ⟨hsub (mem_inter.mp hp).1, (mem_inter.mp hp).2⟩)⟩
  · intro s _ t _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hu := congrArg₂ (fun (s t : Finset ℕ) => s ∪ t) h₁ h₂
    simpa only [sdiff_union_inter] using hu
  · rintro ⟨r, a⟩ h
    obtain ⟨hr, ha⟩ := Finset.mem_product.mp h
    have hr' := Finset.mem_powerset.mp hr
    have ha' := Finset.mem_powerset.mp ha
    refine ⟨r ∪ a, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_sdiff.mp (hr' hp)).1
      · exact (mem_inter.mp (ha' hp)).1
    · apply Prod.ext <;> ext p <;> simp only [mem_sdiff, mem_union, mem_inter]
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
  · intro s _
    rfl

private theorem wu1730_normalizedSet_powerset_bounds (R : Finset ℕ) (D : ℝ)
    (b c : ℕ → ℝ) (hR : ∀ p ∈ R, p.Prime) (hD : 1 < D)
    (hcut : ∀ p ∈ R, (p : ℝ) < D)
    (hb : ∀ p ∈ R, 0 ≤ b p)
    (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p) :
    (∑ r ∈ R.powerset, normalizedLowerSet b c D r) ≤
        (if R = ∅ then 1 else 0) ∧
      (if R = ∅ then 1 else 0) ≤
        ∑ r ∈ R.powerset, normalizedUpperSet b c D r := by
  have hsf := SmallRosser.primeProduct_squarefree R hR
  have hpf : (R.prod id).primeFactors = R := by
    simpa only [id_eq] using Nat.primeFactors_prod hR
  have hlo := SmallRosser.lowerWeight_divisor_sum hsf
    (fun p hp => hcut p (hpf ▸ hp)) (dvd_refl (R.prod id))
  have hhi : (if R.prod id = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ (R.prod id).divisors, SmallRosser.upperWeight (R.prod id) D d := by
    simp_rw [SmallRosser.upperWeight_eq_producer]
    exact LinearSieve.upperRosserWeight_divisor_sum
      (LinearSieve.upperRosserWeight_certificate hsf hsf.ne_zero
        (Nat.lt_ceil.mpr (by simpa using hD))
        (fun p hp => Nat.lt_ceil.mpr (hcut p (hpf ▸ hp)))) (dvd_refl _)
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    wu1730_primeProduct_eq_one_iff R hR] at hlo hhi
  constructor
  · refine (Finset.sum_le_sum (fun r hr => ?_)).trans hlo
    rw [SmallRosser.lowerWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact normalizedLowerSet_le_setWeight
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))
  · refine hhi.trans (Finset.sum_le_sum (fun r hr => ?_))
    rw [SmallRosser.upperWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact upperSetWeight_le_normalizedUpperSet
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))

private theorem wu1730_smallWeight_powerset_bounds (P A : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    (∑ a ∈ A.powerset, SmallRosser.lowerSmallWeight P D ε (a.prod id)) ≤
        (if A = ∅ then 1 else 0) ∧
      (if A = ∅ then 1 else 0) ≤
        ∑ a ∈ A.powerset, SmallRosser.upperSmallWeight P D ε (a.prod id) := by
  have hprime : ∀ p ∈ A, p.Prime := fun p hp =>
    SmallRosser.smallPrimes_prime P D ε p (hA hp)
  have hsf := SmallRosser.primeProduct_squarefree A hprime
  have hpf : (A.prod id).primeFactors = A := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  have hdvd : A.prod id ∣ (geometricSmallPrimes P D ε).prod id :=
    Finset.prod_dvd_prod_of_subset A _ id hA
  have hlo := SmallRosser.lowerSmallWeight_divisor_sum P
    (by linarith : 1 ≤ D) hε.le hε1 hdvd
  have hhi := SmallRosser.upperSmallWeight_divisor_sum_of_le_one P hD hε hε1 hdvd
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    wu1730_primeProduct_eq_one_iff A hprime] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem normalizedSignedSet_small_sum_bounds (P A r : Finset ℕ)
    {D ε : ℝ} (b c : ℕ → ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    normalizedLowerSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤
      normalizedLowerSet b c D r * (if A = ∅ then 1 else 0) ∧
    normalizedUpperSet b c D r * (if A = ∅ then 1 else 0) ≤
      normalizedUpperSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)) := by
  obtain ⟨hlo, hhi⟩ := wu1730_smallWeight_powerset_bounds P A hD hε hε1 hA
  by_cases heven : Even r.card
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, ite_false,
      ite_true, heven, not_true_eq_false,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, ite_false,
      ite_true, heven, not_false_eq_true,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all

theorem signedFamilyAggregate_divisor_sum_partition (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    (∑ d ∈ n.divisors, signedFamilyAggregate upper P D ε label d) =
      ∑ r ∈ (n.primeFactors \ geometricSmallPrimes P D ε).powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
        ∑ a ∈ (n.primeFactors ∩ geometricSmallPrimes P D ε).powerset,
          signedSmallWeight upper P D ε r.card (a.prod id) := by
  rw [SmallRosser.sum_divisors_eq_sum_powerset hn]
  calc
    _ = ∑ s ∈ n.primeFactors.powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
          (s \ geometricSmallPrimes P D ε) *
        signedSmallWeight upper P D ε (s \ geometricSmallPrimes P D ε).card
          ((s ∩ geometricSmallPrimes P D ε).prod id) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := mem_powerset.mp hs
      have hprime : ∀ p ∈ s, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
      have hpf : (s.prod id).primeFactors = s := by
        simpa only [id_eq] using Nat.primeFactors_prod hprime
      simpa only [hpf] using signedFamilyAggregate_squarefree_normalized
        upper P label hD hε hlabel hhead
        (SmallRosser.primeProduct_squarefree s hprime)
        (by simpa only [hpf] using hs'.trans hsub)
    _ = _ := by
      simpa only [Finset.mul_sum] using
        sum_powerset_partition n.primeFactors (geometricSmallPrimes P D ε)
          (fun r a =>
            normalizedSignedSet upper
              (fun p => geometricLower D ε (ε ^ 9) (label p))
              (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
            signedSmallWeight upper P D ε r.card (a.prod id))

private theorem wu1730_partition_empty_indicator (N B : Finset ℕ) :
    (if N \ B = ∅ then (1 : ℝ) else 0) * (if N ∩ B = ∅ then 1 else 0) =
      if N = ∅ then 1 else 0 := by
  have h : N = ∅ ↔ N \ B = ∅ ∧ N ∩ B = ∅ := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hr, ha⟩
      rw [← sdiff_union_inter N B, hr, ha, union_empty]
  by_cases hr : N \ B = ∅ <;> by_cases ha : N ∩ B = ∅ <;> simp [h, hr, ha]

private theorem wu1730_geometric_rough_cutoff (P : Finset ℕ) {D ε : ℝ}
    (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < D := by
  intro p hp
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hθ1 : ε ^ 9 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have htop := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.2
  rw [geometricLower_succ (by linarith : 0 ≤ D)] at htop
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (geometricLower_one_le (ε := ε) hD1 hθ (label p))
    (show 1 + ε ^ 9 ≤ (2 : ℝ) by linarith)
  rw [Real.rpow_two] at hpow
  exact htop.trans_le hpow |>.trans (hhead p hp)

theorem signedFamilyAggregate_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : n ∣ P.prod id) :
    (∑ d ∈ n.divisors, signedFamilyAggregate false P D ε label d) ≤
        (if n = 1 then 1 else 0) ∧
      (if n = 1 then 1 else 0) ≤
        ∑ d ∈ n.divisors, signedFamilyAggregate true P D ε label d := by
  have hM := SmallRosser.primeProduct_squarefree P hP
  have hsf := Squarefree.squarefree_of_dvd hn hM
  have hpf : (P.prod id).primeFactors = P := by
    simpa only [id_eq] using Nat.primeFactors_prod hP
  have hsub : n.primeFactors ⊆ P := hpf ▸ Nat.primeFactors_mono hn hM.ne_zero
  let B := geometricSmallPrimes P D ε
  let R := n.primeFactors \ B
  let A := n.primeFactors ∩ B
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  have hR : R ⊆ P \ B := by
    intro p hp
    exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have hA : A ⊆ B := inter_subset_right
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hbox : ∀ p ∈ R, b p ≤ (p : ℝ) ∧ (p : ℝ) ≤ c p := by
    intro p hp
    have h := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p (hR hp))).2.2
    rw [geometricLower_succ (by linarith : 0 ≤ D)] at h
    exact ⟨h.1, h.2.le⟩
  obtain ⟨hlo, hhi⟩ := wu1730_normalizedSet_powerset_bounds R D b c
    (fun p hp => hP p (mem_sdiff.mp (hR hp)).1) (by linarith)
    (fun p hp => wu1730_geometric_rough_cutoff P label hD hε hεsmall hlabel hhead p (hR hp))
    (fun p _ => (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD1 hθ (label p)))
    (fun p hp => (hbox p hp).1) (fun p hp => (hbox p hp).2)
  have hbranch := fun r => normalizedSignedSet_small_sum_bounds P A r b c
    hD hε (by linarith) hA
  have hn1 : n.primeFactors = ∅ ↔ n = 1 := by
    rw [Nat.primeFactors_eq_empty]
    simp only [hsf.ne_zero, false_or]
  have hind :
      (if R = ∅ then (1 : ℝ) else 0) * (if A = ∅ then 1 else 0) =
        if n = 1 then 1 else 0 := by
    simpa only [R, A, hn1] using wu1730_partition_empty_indicator n.primeFactors B
  have hnonneg : (0 : ℝ) ≤ if A = ∅ then 1 else 0 := by split <;> norm_num
  rw [signedFamilyAggregate_divisor_sum_partition false P label hD hε hlabel hhead
      hsf hsub,
    signedFamilyAggregate_divisor_sum_partition true P label hD hε hlabel hhead
      hsf hsub]
  change (∑ r ∈ R.powerset, normalizedLowerSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤ _ ∧
    _ ≤ ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)
  constructor
  · calc
      _ ≤ ∑ r ∈ R.powerset, normalizedLowerSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_le_sum (fun r _ => (hbranch r).1)
      _ = (∑ r ∈ R.powerset, normalizedLowerSet b c D r) *
          (if A = ∅ then 1 else 0) := (Finset.sum_mul ..).symm
      _ ≤ (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) :=
        mul_le_mul_of_nonneg_right hlo hnonneg
      _ = _ := hind
  · calc
      _ = (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) := hind.symm
      _ ≤ (∑ r ∈ R.powerset, normalizedUpperSet b c D r) *
          (if A = ∅ then 1 else 0) := mul_le_mul_of_nonneg_right hhi hnonneg
      _ = ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (fun r _ => (hbranch r).2)

theorem signedFamilyAggregate_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε label d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε label d :=
  signedFamilyAggregate_divisor_sum_bounds P hP label hD hε hεsmall hlabel hhead
    (Nat.gcd_dvd_right n (P.prod id))

noncomputable def geometricSieveLabel (D ε : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0

private theorem wu1730_exists_geometric_upper {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (p : ℕ) : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p : ℝ) hD
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / ε ^ 2)
    (show (1 : ℝ) < 1 + ε ^ 9 by linarith [pow_pos hε 9])
  have hexp : (m : ℝ) < ε ^ 2 * (1 + ε ^ 9) ^ j := by
    have h := (div_lt_iff₀ hε2).mp hj
    nlinarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt hD hexp
  rw [Real.rpow_natCast] at hpow
  exact ⟨j, (hm.trans hpow).trans_le
    (geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le _) (Nat.le_succ j))⟩

theorem geometricSieveLabel_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (geometricSieveLabel D ε p) := by
  intro p hp
  obtain ⟨hpP, hpB⟩ := mem_sdiff.mp hp
  have hprime := hP p hpP
  have hbase : geometricLower D ε (ε ^ 9) 0 ≤ (p : ℝ) := by
    have hnot : ¬ (p : ℝ) < D ^ (ε ^ 2) := by
      intro h
      exact hpB (mem_filter.mpr ⟨hpP, hprime, h⟩)
    simpa only [geometricLower, pow_zero, mul_one] using le_of_not_gt hnot
  have hex := wu1730_exists_geometric_upper hD hε p
  rw [geometricSieveLabel, dite_eq_left hex, mem_geometricPrimeBox]
  refine ⟨hpP, hprime, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hzero | hpos
  · simpa only [hzero] using hbase
  · have hmin := Nat.find_min hex (Nat.sub_one_lt_of_lt hpos)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact le_of_not_gt hmin

theorem geometricSieveLabel_head_lt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) ^ 2 < D := by
  intro p hp
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
    (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
  have hnonneg : 0 ≤ geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
  have hsq := pow_le_pow_left₀ hnonneg hlo 2
  have hpnonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt := Real.sq_sqrt (show 0 ≤ D by linarith)
  have hlt := hcut p hp
  nlinarith [Real.sqrt_nonneg D]

theorem signedFamilyAggregate_canonical_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε (geometricSieveLabel D ε) d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε (geometricSieveLabel D ε) d :=
  signedFamilyAggregate_gcd_divisor_sum_bounds P hP (geometricSieveLabel D ε)
    hD hε hεsmall (geometricSieveLabel_mem P hP (by linarith) hε)
    (geometricSieveLabel_head_lt P hP (by linarith) hε hcut) n

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFExternalParameters

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

noncomputable def outerInternalLevel (Q ε : ℝ) : ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹

theorem outer_dilation_bounds {ε : ℝ} (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    1 < 1 + ε + ε ^ 9 ∧ 1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧
      1 + ε + ε ^ 9 < 3 / 2 := by
  have hp : ε ^ 9 ≤ ε := by
    have h8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    calc
      ε ^ 9 = ε ^ 8 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h8 hε.le
      _ = ε := one_mul _
  have hp0 : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  constructor
  · linarith
  constructor <;> linarith

theorem outerInternalLevel_pos {Q ε : ℝ} (hQ : 0 < Q) :
    0 < outerInternalLevel Q ε :=
  Real.rpow_pos_of_pos hQ _

theorem outerInternalLevel_level {Q ε : ℝ} (hQ : 0 ≤ Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    outerInternalLevel Q ε ^ (1 + ε + ε ^ 9) = Q := by
  have hc : 1 + ε + ε ^ 9 ≠ 0 := by
    linarith [(outer_dilation_bounds hε hεsmall).1]
  rw [outerInternalLevel, ← Real.rpow_mul hQ, inv_mul_cancel₀ hc, Real.rpow_one]

theorem outerInternalLevel_log {Q ε : ℝ} (hQ : 0 < Q) :
    Real.log (outerInternalLevel Q ε) = Real.log Q / (1 + ε + ε ^ 9) := by
  rw [outerInternalLevel, Real.log_rpow hQ]
  ring

theorem outerInternalLevel_ge_threshold {D₀ Q ε : ℝ} (hD₀ : 0 ≤ D₀)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hQ : D₀ ^ (1 + ε + ε ^ 9) ≤ Q) :
    D₀ ≤ outerInternalLevel Q ε := by
  have hc : 0 < 1 + ε + ε ^ 9 := by
    linarith [(outer_dilation_bounds hε hεsmall).1]
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hD₀ _) hQ (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_mul hD₀, mul_inv_cancel₀ hc.ne', Real.rpow_one] at hp
  exact hp

theorem outerInternalLevel_coordinate {Q ε z : ℝ} (hQ : 0 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    Real.log Q / Real.log z =
      (1 + ε + ε ^ 9) * (Real.log (outerInternalLevel Q ε) / Real.log z) := by
  have hc : 1 + ε + ε ^ 9 ≠ 0 := by
    linarith [(outer_dilation_bounds hε hεsmall).1]
  rw [outerInternalLevel_log hQ]
  field_simp

theorem sieve_coordinate_ge_two {Q z : ℝ} (hQ : 0 < Q)
    (hz : 2 ≤ z) (hzQ : z ≤ Real.sqrt Q) :
    2 ≤ Real.log Q / Real.log z := by
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hzsq : z ^ 2 ≤ Q := by nlinarith [Real.sq_sqrt hQ.le]
  have hlogs := Real.log_le_log (pow_pos (by linarith : 0 < z) 2) hzsq
  rw [Real.log_pow] at hlogs
  exact (le_div_iff₀ hzlog).mpr (by norm_num at hlogs ⊢; linarith)

theorem outer_edge_coordinate {Q ε z : ℝ} (hQ : 1 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) (hz : 2 ≤ z)
    (hzQ : z ≤ Real.sqrt Q) (hedge : Real.sqrt (outerInternalLevel Q ε) < z) :
    2 ≤ Real.log Q / Real.log z ∧
      Real.log Q / Real.log z < 2 * (1 + ε + ε ^ 9) := by
  have hDpos := outerInternalLevel_pos (ε := ε) (by linarith : 0 < Q)
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog := Real.log_lt_log (Real.sqrt_pos.mpr hDpos) hedge
  rw [Real.log_sqrt hDpos.le, outerInternalLevel_log (by linarith : 0 < Q)] at hlog
  have hc : 0 < 1 + ε + ε ^ 9 := by
    linarith [(outer_dilation_bounds hε hεsmall).1]
  refine ⟨sieve_coordinate_ge_two (by linarith) hz hzQ, ?_⟩
  apply (div_lt_iff₀ hzlog).mpr
  have hh := (div_lt_iff₀ hc).mp (show Real.log Q / (1 + ε + ε ^ 9) <
    2 * Real.log z by linarith)
  nlinarith

theorem outerInternalLevel_error {Q ε K : ℝ} (hQ : 1 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        Real.log (outerInternalLevel Q ε) ^ (-(1 / 3 : ℝ)) ≤
      2 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        Real.log Q ^ (-(1 / 3 : ℝ))) := by
  have hc1 : 1 ≤ 1 + ε + ε ^ 9 := (outer_dilation_bounds hε hεsmall).1.le
  have hc0 : 0 ≤ 1 + ε + ε ^ 9 := by linarith
  have hc2 : 1 + ε + ε ^ 9 ≤ 2 := by
    linarith [(outer_dilation_bounds hε hεsmall).2.2]
  have hcp : (1 + ε + ε ^ 9) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc
      _ ≤ (1 + ε + ε ^ 9) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      _ ≤ 2 := by simpa only [Real.rpow_one] using hc2
  have hlog : 0 ≤ Real.log Q := (Real.log_pos hQ).le
  have hpow : Real.log (outerInternalLevel Q ε) ^ (-(1 / 3 : ℝ)) ≤
      2 * Real.log Q ^ (-(1 / 3 : ℝ)) := by
    rw [outerInternalLevel_log (by linarith : 0 < Q), Real.div_rpow hlog hc0,
      Real.rpow_neg hc0, div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcp
      (Real.rpow_nonneg hlog (-(1 / 3 : ℝ)))]
  have hh := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) by positivity)
  nlinarith

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFUnmaskedSupport

private theorem wu1758_wuArithmeticScalarValueLiLiuPrereqWFUnmaskedSupport (f : ArithmeticFunction ℝ) (c : ℝ) (n : ℕ) :
    (c • f) n = c • f n :=
  smul_apply f c n


namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

theorem signedSmallWeight_squarefree (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r n : ℕ) (hn : signedSmallWeight upper P D ε r n ≠ 0) : Squarefree n := by
  unfold signedSmallWeight at hn
  split at hn
  · exact SmallRosser.upperSmallWeight_squarefree hn
  · exact SmallRosser.lowerSmallWeight_squarefree hn

theorem separated_mul_not_small_prime_sq {B C : Finset ℕ}
    {f g : ArithmeticFunction ℝ} (hBC : Disjoint B C)
    (hg : PrimeSupported C g) (hf : ∀ n, f n ≠ 0 → Squarefree n)
    {n p : ℕ} (hn : (f * g) n ≠ 0) (hp : p.Prime) (hpB : p ∈ B) :
    ¬ p ^ 2 ∣ n := by
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨d, hd, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hfg
  have hb0 : d.2 ≠ 0 := by
    rintro hz
    exact hgd (by simp [hz])
  have hpb : ¬ p ∣ d.2 := by
    intro hdiv
    exact Finset.disjoint_left.mp hBC hpB
      (hg d.2 hgd (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hb0⟩))
  have hcop : (p ^ 2).Coprime d.2 := (hp.coprime_pow_of_not_dvd hpb).symm
  intro hsq
  rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1] at hsq
  have hsmall := hcop.dvd_of_dvd_mul_right hsq
  exact (Nat.squarefree_iff_prime_squarefree.mp (hf d.1 hfd) p hp)
    (by simpa only [pow_two] using hsmall)

theorem signedFamilyTerm_not_small_prime_sq (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n p : ℕ} (hn : signedFamilyTerm upper P D ε t n ≠ 0)
    (hp : p.Prime) (hps : p ∈ geometricSmallPrimes P D ε) : ¬ p ^ 2 ∣ n := by
  have hc :
      (signedSmallWeight upper P D ε t.length *
        boxProduct t.toFinset (geometricPrimeBox P D ε (ε ^ 9)) t.count) n ≠ 0 := by
    intro hz
    exact hn (by simp only [signedFamilyTerm, wu1758_wuArithmeticScalarValueLiLiuPrereqWFUnmaskedSupport, smul_eq_mul,
      geometricBoxTerm, hz, mul_zero])
  exact separated_mul_not_small_prime_sq
    (geometricSmallPrimes_disjoint P hD (pow_nonneg hε _) t.toFinset)
    (boxProduct_primeSupported _ _ _)
    (signedSmallWeight_squarefree upper P D ε t.length) hc hp hps

theorem signedFamilyTerm_squarefree_dvd_primorial (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (t : List ℕ) {n : ℕ}
    (hn : signedFamilyTerm upper P D ε t n ≠ 0) (hsf : Squarefree n) :
    n ∣ P.prod id := by
  have hsub := signedFamilyTerm_primeSupported upper P D ε t n hn
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsf] using
    Finset.prod_dvd_prod_of_subset n.primeFactors P id hsub

theorem signedFamilyTerm_exceptional_support (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n : ℕ} (hn : signedFamilyTerm upper P D ε t n ≠ 0)
    (hnot : ¬ n ∣ P.prod id) :
    ∃ p ∈ P \ geometricSmallPrimes P D ε, p.Prime ∧
      D ^ (ε ^ 2) ≤ (p : ℝ) ∧ p ^ 2 ∣ n := by
  have hnsf : ¬ Squarefree n :=
    fun hs => hnot (signedFamilyTerm_squarefree_dvd_primorial upper P D ε t hn hs)
  rw [Nat.squarefree_iff_prime_squarefree] at hnsf
  push Not at hnsf
  obtain ⟨p, hp, hsq⟩ := hnsf
  have hsq' : p ^ 2 ∣ n := by simpa only [pow_two] using hsq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hpP := signedFamilyTerm_primeSupported upper P D ε t n hn
    (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hsq, hn0⟩)
  have hps : p ∉ geometricSmallPrimes P D ε := by
    intro hmem
    exact signedFamilyTerm_not_small_prime_sq upper P t hD hε hn hp hmem hsq'
  have hlo : D ^ (ε ^ 2) ≤ (p : ℝ) := by
    by_contra h
    exact hps (Finset.mem_filter.mpr ⟨hpP, hp, lt_of_not_ge h⟩)
  exact ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hps⟩, hp, hlo, hsq'⟩

theorem signedFamilyTerm_exceptional_mass_le (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (t : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (ht : t ∈ signedTags upper P D ε label) (T : ℕ) :
    (∑ n ∈ (Icc 1 T).filter (fun n => ¬ n ∣ P.prod id),
      |signedFamilyTerm upper P D ε t n| * (n.totient : ℝ)⁻¹) ≤
        (4 / D ^ (ε ^ 2)) * (1 + Real.log T) ^ 2 := by
  let R := P \ geometricSmallPrimes P D ε
  let R' := R.filter Nat.Prime
  have hf := signedTags_common_wellFactorable upper P label hD hε hεsmall t ht
  have hsub : ∀ n ∈ (Icc 1 T).filter (fun n => ¬ n ∣ P.prod id),
      signedFamilyTerm upper P D ε t n ≠ 0 → n ∈ PrimeSquareMass.badModuli T R' := by
    intro n hn hfn
    obtain ⟨p, hp, hprime, _, hsq⟩ := signedFamilyTerm_exceptional_support upper P t
      (by linarith) hε.le hfn (mem_filter.mp hn).2
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
      p, mem_filter.mpr ⟨hp, hprime⟩, hsq⟩
  calc
    _ ≤ ∑ n ∈ PrimeSquareMass.badModuli T R', (n.totient : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
        (s := ((Icc 1 T).filter (fun n => ¬ n ∣ P.prod id)).filter
          (fun n => signedFamilyTerm upper P D ε t n ≠ 0)) ?_ ?_
        |>.trans' ?_
      · intro n hn
        exact hsub n (mem_filter.mp hn).1 (mem_filter.mp hn).2
      · intro n _ _
        positivity
      · calc
          _ = ∑ n ∈ ((Icc 1 T).filter (fun n => ¬ n ∣ P.prod id)).filter
              (fun n => signedFamilyTerm upper P D ε t n ≠ 0),
              |signedFamilyTerm upper P D ε t n| * (n.totient : ℝ)⁻¹ := by
            simp only [sum_filter]
            apply sum_congr rfl
            intro n _
            split_ifs <;> simp_all
          _ ≤ _ := sum_le_sum fun n _ => by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hf.2.1 n) (by positivity : 0 ≤ (n.totient : ℝ)⁻¹)
    _ ≤ _ := PrimeSquareMass.badModuli_mass_le_log T R' (D ^ (ε ^ 2))
      (Real.rpow_pos_of_pos (by linarith) _) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have hR := mem_sdiff.mp hp'.1
        by_contra h
        exact hR.2 (mem_filter.mpr ⟨hR.1, hp'.2, lt_of_not_ge h⟩))

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFTagCardinality

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset LiLiuPrereqWFAdmissibility

open scoped Classical

namespace TagCardinality

def words (J : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | R + 1 => insert [] (((range J) ×ˢ words J R).image fun p => p.1 :: p.2)

theorem mem_words {J R : ℕ} {t : List ℕ}
    (hlen : t.length ≤ R) (hlabel : ∀ j ∈ t, j < J) : t ∈ words J R := by
  induction R generalizing t with
  | zero =>
      have ht : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simp [ht, words]
  | succ R ih =>
      cases t with
      | nil => simp [words]
      | cons j t =>
          apply mem_insert_of_mem
          apply mem_image.mpr
          refine ⟨(j, t), mem_product.mpr ⟨mem_range.mpr (hlabel j (by simp)), ?_⟩, rfl⟩
          exact ih (by simpa using hlen) (fun k hk => hlabel k (by simp [hk]))

theorem card_words_le (J R : ℕ) : (words J R).card ≤ (J + 1) ^ R := by
  induction R with
  | zero => simp [words]
  | succ R ih =>
      calc
        (words J (R + 1)).card ≤
            (((range J) ×ˢ words J R).image fun p => p.1 :: p.2).card + 1 :=
          card_insert_le _ _
        _ ≤ ((range J) ×ˢ words J R).card + 1 :=
          Nat.add_le_add_right (card_image_le) 1
        _ = J * (words J R).card + 1 := by rw [card_product, card_range]
        _ ≤ J * (J + 1) ^ R + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left J ih) 1
        _ ≤ (J + 1) ^ (R + 1) := by
          have hone : 1 ≤ (J + 1) ^ R := Nat.one_le_pow R (J + 1) (by omega)
          rw [pow_succ]
          nlinarith

theorem accepted_prod_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    (t.map (geometricLower D ε (ε ^ 9))).prod < D := by
  rcases h with ⟨hadm, htest⟩
  split_ifs at htest with hloose
  · exact htest
  · refine lt_of_le_of_lt (List.prod_map_le_prod_map₀ _ _
        (fun j hj => (by norm_num : (0 : ℝ) ≤ 1).trans (hadm.one_le j hj))
        (fun j _ => geometricLower_monotone hD (pow_nonneg hε 9)
          (Nat.le_succ j))) htest.2.1

theorem accepted_length_le {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    t.length ≤ ⌊(ε⁻¹) ^ 2⌋₊ := by
  have hlo : ∀ j ∈ t, D ^ (ε ^ 2) ≤ geometricLower D ε (ε ^ 9) j := by
    intro j _
    simpa [geometricLower] using
      geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le 9) (Nat.zero_le j)
  have hp := List.prod_map_le_prod_map₀ (fun _ : ℕ => D ^ (ε ^ 2))
    (geometricLower D ε (ε ^ 9))
    (fun _ _ => Real.rpow_nonneg (by linarith) _) hlo
  have hpow : D ^ (ε ^ 2 * (t.length : ℝ)) < D ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul (by linarith : 0 ≤ D), Real.rpow_natCast]
    simpa using hp.trans_lt (accepted_prod_lt hD.le hε.le h)
  have hlen : ε ^ 2 * (t.length : ℝ) < 1 :=
    (Real.rpow_lt_rpow_left_iff hD).mp hpow
  apply (Nat.le_floor_iff (sq_nonneg ε⁻¹)).mpr
  have heq : ε ^ 2 * (ε⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_pos_of_pos hε]

theorem accepted_label_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t)
    {j : ℕ} (hj : j ∈ t) :
    j < ⌊(ε⁻¹) ^ 11⌋₊ + 1 := by
  obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp hj
  have hhead := h.1.head_sq_lt (by omega)
  have hle := h.1.decreasing 0 i (by omega) hi (Nat.zero_le i)
  have hjone := h.1.one_le j hj
  have hheadone := h.1.one_le t[0] (List.getElem_mem (by omega))
  have hjlt : geometricLower D ε (ε ^ 9) j < D := by
    rw [hij] at hle
    nlinarith
  have hexp : ε ^ 2 * (1 + ε ^ 9) ^ j < 1 := by
    apply (Real.rpow_lt_rpow_left_iff hD).mp
    simpa [geometricLower] using hjlt
  have hbern := one_add_mul_le_pow (a := ε ^ 9)
    (by linarith [pow_pos hε 9] : -2 ≤ ε ^ 9) j
  have hmul : (j : ℝ) * ε ^ 11 < 1 := by
    have hm := mul_le_mul_of_nonneg_left hbern (sq_nonneg ε)
    nlinarith [sq_nonneg ε, show ε ^ 2 * ε ^ 9 = ε ^ 11 by ring]
  have heq : ε ^ 11 * (ε⁻¹) ^ 11 = 1 := by field_simp
  have hjbound : (j : ℝ) ≤ (ε⁻¹) ^ 11 := by
    nlinarith [pow_pos hε 11]
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hjbound)

end TagCardinality

theorem signedTags_card_le_uniform (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) :
    (signedTags upper P D ε label).card ≤
      (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
  calc
    (signedTags upper P D ε label).card ≤
        (TagCardinality.words (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊).card := by
      apply card_le_card
      intro t ht
      have h := (mem_filter.mp ht).2
      exact TagCardinality.mem_words (TagCardinality.accepted_length_le hD hε h)
        (fun _ hj => TagCardinality.accepted_label_lt hD hε h hj)
    _ ≤ (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        TagCardinality.card_words_le (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFTagCardinalityExp

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open scoped Classical

namespace TagCardinality

theorem log_le_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhalf := Real.log_le_sub_one_of_pos (by positivity : 0 < t / 2)
  rw [Real.log_div (ne_of_gt ht) (by norm_num)] at hhalf
  linarith

theorem uniformBound_lt_exp {t : ℝ} (ht : 1 ≤ t) :
    (((⌊t ^ 11⌋₊ + 2) ^ ⌊t ^ 2⌋₊ : ℕ) : ℝ) < Real.exp (8 * t ^ 3) := by
  have htpos : 0 < t := by linarith
  have hone : 1 ≤ t ^ 11 := one_le_pow₀ ht
  have hbase : (⌊t ^ 11⌋₊ : ℝ) + 2 ≤ 3 * t ^ 11 := by
    have hf := Nat.floor_le (pow_nonneg htpos.le 11)
    linarith
  have hbasepos : 0 < (⌊t ^ 11⌋₊ : ℝ) + 2 := by positivity
  have hlogbase : Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤ 2 + 11 * (t / 2) := by
    have hm := Real.log_le_log hbasepos hbase
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt (pow_pos htpos 11)),
      Real.log_pow] at hm
    have hthree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hhalf := log_le_half htpos
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hlognonneg : 0 ≤ Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) := by
    apply Real.log_nonneg
    have hn : (0 : ℝ) ≤ ⌊t ^ 11⌋₊ := Nat.cast_nonneg _
    linarith
  have hR : (⌊t ^ 2⌋₊ : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hlog :
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) < 8 * t ^ 3 := by
    calc
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤
          t ^ 2 * (2 + 11 * (t / 2)) :=
        mul_le_mul hR hlogbase hlognonneg (sq_nonneg t)
      _ < t ^ 2 * (8 * t) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos htpos)
      _ = 8 * t ^ 3 := by ring
  apply (Real.log_lt_iff_lt_exp (by positivity)).mp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow] using hlog

end TagCardinality

theorem signedTags_card_lt_exp (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) := by
  have ht : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hεone
  exact lt_of_le_of_lt (by exact_mod_cast signedTags_card_le_uniform upper P label hD hε)
    (TagCardinality.uniformBound_lt_exp ht)

theorem signedTags_card_lt_exp_source (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) :=
  signedTags_card_lt_exp upper P label (by linarith) hε (by linarith)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.Switching.Weights

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

def exactDiv (q k n : ℕ) : Prop :=
  q ^ k ∣ n ∧ ¬ q ^ (k + 1) ∣ n

set_option maxHeartbeats 6000000 in

noncomputable def primePowerSum (n z y : ℕ) : ℝ :=
  ((range y).filter (fun q => q.Prime ∧ z ≤ q ∧
    ∃ k : ℕ, 1 ≤ k ∧ exactDiv q k n)).sum (fun q =>

      (n.factorization q : ℝ))

set_option maxHeartbeats 6000000 in

noncomputable def tripleFactorCount (n z y : ℕ) : ℝ :=
  (Finset.card ((Finset.range (n + 1)).filter (fun p₁ =>
    p₁.Prime ∧ z ≤ p₁ ∧ p₁ < y ∧
    ∃ p₂ p₃, p₂.Prime ∧ p₃.Prime ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧
      p₁ * p₂ * p₃ = n ∧ p₁ < p₂ ∧ p₂ ≤ p₃)) : ℝ)

set_option maxHeartbeats 6000000 in

noncomputable def chenWCandidates (N : ℕ) : Finset ℕ :=
  let z := Nat.floor ((N : ℝ) ^ (1/10 : ℝ))
  let y := Nat.floor ((N : ℝ) ^ (1/3 : ℝ))
  (Finset.range N).filter (fun p =>
    p.Prime ∧
    (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (N - p)) ∧
    (Finset.card ((Finset.range (y + 1)).filter (fun q =>
      q.Prime ∧ z < q ∧ q ≤ y ∧ q ∣ (N - p))) ≤ 1))

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenZ (N : ℕ) : ℕ :=
  max 2 (Nat.floor ((N : ℝ) ^ (1 / 10 : ℝ)))

namespace Internal

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

namespace Internal

end Internal

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.CorrectedSievePanBridge

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenY (N : ℕ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenCandidates (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p =>
    p.Prime ∧ 2 ≤ N - p ∧
      ∀ r : ℕ, r.Prime → r < correctedChenZ N → ¬ r ∣ N - p)

namespace Internal

end Internal

set_option maxHeartbeats 6000000 in

theorem moebius_sq_eq_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2) = 1 := by
  have hz : (ArithmeticFunction.moebius d : ℤ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_sq, ite_eq_left hd]
  exact_mod_cast hz

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.WeightedCounting

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenPenalty (N p : ℕ) : ℝ :=
  primePowerSum (N - p) (correctedChenZ N) (correctedChenY N) +
    tripleFactorCount (N - p) (correctedChenZ N) (correctedChenY N)

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenOmega (N : ℕ) : ℝ :=
  (correctedChenCandidates N).sum (correctedChenPenalty N)

set_option maxHeartbeats 6000000 in

def CorrectedChenAnalyticPositivity : Prop :=
  ∀ N : ℕ, Even N → 1000 ≤ N →
    0 < ((correctedChenCandidates N).card : ℝ) - correctedChenOmega N / 2

set_option maxHeartbeats 6000000 in

noncomputable def jurkatRichertInnerIntegral (u : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..u - 1, Real.log (t - 1) / t

namespace Internal

end Internal

set_option maxHeartbeats 6000000 in

noncomputable def correctedChenQ1Count (N : ℕ) : ℝ :=
  (correctedChenCandidates N).sum (fun p =>
    ((Finset.range (correctedChenY N)).filter
      (fun q => q.Prime ∧ correctedChenZ N ≤ q ∧ q ∣ N - p)).card)

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.SourceSieve

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

noncomputable def jurkatRichertDistinctWeightedCount (N : ℕ) : ℝ :=
  ((correctedChenCandidates N).card : ℝ) - correctedChenQ1Count N / 2

namespace Internal

end Internal

set_option maxHeartbeats 6000000 in

noncomputable def jurkatRichertSourceMediumPrimeCount (N p : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun q : ℕ =>
    q.Prime ∧ (N : ℝ) ^ (1 / 10 : ℝ) < (q : ℝ) ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧ q ∣ N - p)).card

set_option maxHeartbeats 6000000 in

noncomputable def jurkatRichertUpperLinearSieveFactor (s : ℝ) : ℝ :=
  if s ≤ 3 then
    2 * Real.exp Real.eulerMascheroniConstant / s
  else
    2 * Real.exp Real.eulerMascheroniConstant / s *
      (1 + jurkatRichertInnerIntegral s)

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.SuzukiPrimeSums

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

def HasDimensionOneLocalProductBound (S : BoundingSieve) (K : ℝ) : Prop :=
  ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
      Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)

set_option maxHeartbeats 6000000 in

noncomputable def suzukiLocalRatio
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    (1 - S.nu p)⁻¹

set_option maxHeartbeats 6000000 in

theorem suzuki_supportedPrimes_real_eq_inter_Ico
    (S : BoundingSieve) {w z : ℝ} (_hw : 0 ≤ w) (_hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors ∩ Finset.Ico ⌈w⌉₊ ⌈z⌉₊ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  rw [Nat.ceil_le, Nat.lt_ceil]

set_option maxHeartbeats 6000000 in

theorem suzuki_supportedPrimes_real_eq_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => ⌈w⌉₊ ≤ p ∧ p < ⌈z⌉₊) := by
  rw [suzuki_supportedPrimes_real_eq_inter_Ico S hw hz]
  ext p
  simp

set_option maxHeartbeats 6000000 in

noncomputable def suzukiDimensionOneError
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  suzukiLocalRatio S w z - Real.log z / Real.log w

set_option maxHeartbeats 6000000 in

theorem suzukiDimensionOneError_le
    {S : BoundingSieve} {K w z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    suzukiDimensionOneError S w z ≤
      K / Real.log w * (Real.log z / Real.log w) := by
  have h := hlocal w z hw hwz
  unfold suzukiDimensionOneError suzukiLocalRatio
  calc
    (∏ p ∈ S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - S.nu p)⁻¹) - Real.log z / Real.log w ≤
      (Real.log z / Real.log w * (1 + K / Real.log w)) -
        Real.log z / Real.log w := sub_le_sub_right h _
    _ = K / Real.log w * (Real.log z / Real.log w) := by ring

set_option maxHeartbeats 6000000 in

noncomputable def suzukiLemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    S.nu p *
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
      H (Real.log D / Real.log p)

set_option maxHeartbeats 6000000 in

noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun q => q < z)

set_option maxHeartbeats 6000000 in

noncomputable def suzukiSuffixRatio (S : BoundingSieve) (z n : ℕ) : ℝ :=
  ∏ q ∈ (suzukiSupportedBelow S z).filter (fun q => n ≤ q), (1 - S.nu q)⁻¹

set_option maxHeartbeats 6000000 in

theorem suzukiLocalRatio_eq_suzukiSuffixRatio_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    suzukiLocalRatio S w z = suzukiSuffixRatio S ⌈z⌉₊ ⌈w⌉₊ := by
  unfold suzukiLocalRatio suzukiSuffixRatio suzukiSupportedBelow
  rw [suzuki_supportedPrimes_real_eq_ceil S hw hz]
  congr 1
  ext p
  simp [and_assoc, and_left_comm, and_comm]

set_option maxHeartbeats 6000000 in

theorem suzukiLocalRatio_nat_right
    (S : BoundingSieve) {w : ℝ} (z : ℕ) (hw : 0 ≤ w) :
    suzukiLocalRatio S w (z : ℝ) = suzukiSuffixRatio S z ⌈w⌉₊ := by
  simpa using suzukiLocalRatio_eq_suzukiSuffixRatio_ceil S hw
    (Nat.cast_nonneg z : (0 : ℝ) ≤ z)

set_option maxHeartbeats 6000000 in

noncomputable def suzukiPrimeSumNat
    (S : BoundingSieve) (w z : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => w ≤ p),
    S.nu p * suzukiSuffixRatio S z p * F p

set_option maxHeartbeats 6000000 in

theorem finiteAbelIdentity (R F : ℕ → ℝ) (w z : ℕ) (hwz : w ≤ z) :
    (∑ n ∈ Ico w z, (R n - R (n + 1)) * F n) =
      R w * F w - R z * F z +
        ∑ n ∈ Ico (w + 1) (z + 1), R n * (F n - F (n - 1)) := by
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ z hwz ih =>
      rw [sum_Ico_succ_top hwz]
      rw [sum_Ico_succ_top (Nat.succ_le_succ hwz)]
      rw [ih]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring

set_option maxHeartbeats 6000000 in

noncomputable def suzukiSupportedPrimeNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  ((S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)).sort (· ≤ ·)).map
    (fun p : ℕ => (p : ℝ))

set_option maxHeartbeats 6000000 in

noncomputable def suzukiFiniteNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  w :: suzukiSupportedPrimeNodes S w z ++ [z]

set_option maxHeartbeats 6000000 in

noncomputable def suzukiFiniteNodeAtom
    (S : BoundingSieve) (z x y : ℝ) : ℝ :=
  suzukiLocalRatio S x z - suzukiLocalRatio S y z

set_option maxHeartbeats 6000000 in

noncomputable def suzukiFinitePrimeAtom
    (S : BoundingSieve) (z : ℝ) (p : ℕ) : ℝ :=
  S.nu p * suzukiLocalRatio S p z

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodeAtom_eq_primeAtom
    (S : BoundingSieve) (z y : ℝ) (p : ℕ)
    (hp : p ∈ S.prodPrimes.primeFactors) (hpz : (p : ℝ) < z)
    (hpy : (p : ℝ) < y)
    (hgap : ∀ q ∈ S.prodPrimes.primeFactors,
      p < q → (q : ℝ) < y → False) :
    suzukiFiniteNodeAtom S z p y = suzukiFinitePrimeAtom S z p := by
  classical
  let tail := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => y ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hfilter :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) =
        insert p tail := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, tail]
    constructor
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨hq, ?_, hqz⟩
        have hpqNat : p ≤ q := by exact_mod_cast hpq
        have hpq' : p < q := lt_of_le_of_ne hpqNat (Ne.symm hqp)
        by_contra hqy
        exact hgap q hq hpq' (lt_of_not_ge hqy)
    · rintro (rfl | ⟨hq, hyq, hqz⟩)
      · exact ⟨hp, le_rfl, hpz⟩
      · exact ⟨hq, hpy.le.trans hyq, hqz⟩
  have hpnot : p ∉ tail := by
    simp [tail, not_le.mpr hpy]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
  have hden : 1 - S.nu p ≠ 0 :=
    ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hprime hpdiv))
  rw [suzukiFiniteNodeAtom, suzukiFinitePrimeAtom,
    suzukiLocalRatio, suzukiLocalRatio, hfilter,
    Finset.prod_insert hpnot]
  field_simp
  ring

set_option maxHeartbeats 6000000 in

@[simp] theorem suzukiLocalRatio_self
    (S : BoundingSieve) (z : ℝ) :
    suzukiLocalRatio S z z = 1 := by
  have hempty :
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
    ext p
    simp
  rw [suzukiLocalRatio, hempty]
  simp

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodeAbel
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodes, LinearSieve.finiteNodeAbel]
  simp only [suzukiLocalRatio_self, one_mul]

set_option maxHeartbeats 6000000 in

noncomputable def suzukiFiniteNodeAtomSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: xs =>
      suzukiFiniteNodeAtom S z x y * g x +
        suzukiFiniteNodeAtomSum S z g (y :: xs)
  | _ => 0

set_option maxHeartbeats 6000000 in

lemma suzukiFiniteNodeAtomSum_eq
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) :
    suzukiFiniteNodeAtomSum S z g nodes =
      LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [suzukiFiniteNodeAtomSum, LinearSieve.finiteNodeAtomSum, suzukiFiniteNodeAtom,
            ih]

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodeAbel_atoms
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    suzukiFiniteNodeAtomSum S z g (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodeAtomSum_eq]
  exact suzukiFiniteNodeAbel S w z g

set_option maxHeartbeats 6000000 in

private theorem wu229_suzukiFiniteNodeAtomSum_tail_eq_primeSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x : ℕ)
    (hx : x ∈ S.prodPrimes.primeFactors) (hxz : (x : ℝ) < z) :
    ∀ s : Finset ℕ,
      s = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) →
      suzukiFiniteNodeAtomSum S z g
          ((x : ℝ) :: (s.sort (· ≤ ·)).map (fun q : ℕ => (q : ℝ)) ++ [z]) =
        suzukiFinitePrimeAtom S z x * g x +
          ∑ q ∈ s, suzukiFinitePrimeAtom S z q * g q := by
  classical
  intro s
  revert x
  refine Finset.strongInductionOn s ?_
  intro s ih x hx hxz hs
  by_cases hne : s.Nonempty
  · let y : ℕ := s.min' hne
    have hy_mem : y ∈ s := Finset.min'_mem s hne
    have hy_data : y ∈ S.prodPrimes.primeFactors ∧
        (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < z := by
      rw [hs] at hy_mem
      exact Finset.mem_filter.mp hy_mem
    have hxy_nat : x < y := by exact_mod_cast hy_data.2.1
    have hy_min : ∀ q ∈ s, y ≤ q := by
      intro q hq
      exact Finset.min'_le s q hq
    have hy_not : y ∉ s.erase y := by simp
    have hcons : Finset.cons y (s.erase y) hy_not = s := by
      ext q
      simp [hy_mem]
    have hsort : s.sort (· ≤ ·) = y :: (s.erase y).sort (· ≤ ·) := by
      calc
        s.sort (· ≤ ·) = (Finset.cons y (s.erase y) hy_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = y :: (s.erase y).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hy_min q (Finset.mem_of_mem_erase hq)) hy_not
    have hedge : suzukiFiniteNodeAtom S z x y = suzukiFinitePrimeAtom S z x := by
      apply suzukiFiniteNodeAtom_eq_primeAtom S z y x hx hxz hy_data.2.1
      intro q hq hxq hqy
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, lt_trans (by exact_mod_cast hqy) hy_data.2.2⟩
      have hyq : y ≤ q := hy_min q hqs
      exact (not_lt_of_ge (by exact_mod_cast hyq : (y : ℝ) ≤ (q : ℝ))) hqy
    have herase : s.erase y = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (y : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqs : q ∈ s := Finset.mem_of_mem_erase hq
        have hqne : q ≠ y := (Finset.mem_erase.mp hq).1
        have hyq : y < q := lt_of_le_of_ne (hy_min q hqs) (Ne.symm hqne)
        rw [hs] at hqs
        have hqd := Finset.mem_filter.mp hqs
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hyq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hxy : (x : ℝ) < (y : ℝ) := hy_data.2.1
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hqd.1, lt_trans hxy hqd.2.1, hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqy
          subst q
          exact (lt_irrefl (y : ℝ)) hqd.2.1, hqs⟩
    have herase_ssubset : s.erase y ⊂ s := Finset.erase_ssubset hy_mem
    have htail := ih (s.erase y) herase_ssubset y
      hy_data.1 hy_data.2.2 herase
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑y :: (((s.erase y).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z y * g y +
          ∑ q ∈ s.erase y, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hedge, htail']
    congr 1
    rw [add_comm, Finset.sum_erase_add s
      (fun q => suzukiFinitePrimeAtom S z q * g q) hy_mem]
  · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hgap : ∀ q ∈ S.prodPrimes.primeFactors,
        x < q → (q : ℝ) < z → False := by
      intro q hq hxq hqz
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, hqz⟩
      simp [hs_empty] at hqs
    have hedge := suzukiFiniteNodeAtom_eq_primeAtom S z z x hx hxz hxz hgap
    simp [hs_empty, suzukiFiniteNodeAtomSum, hedge]

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) (_hwz : w ≤ z) :
    suzukiFiniteNodeAtomSum S z (fun x => H (Real.log D / Real.log x))
        (suzukiFiniteNodes S w z) =
      suzukiLemmaEightSixPrimeSum S D w z H := by
  classical
  let carrier : Finset ℕ := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  change suzukiFiniteNodeAtomSum S z g
      (w :: (carrier.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ)) ++ [z]) = _
  by_cases hne : carrier.Nonempty
  · let p : ℕ := carrier.min' hne
    have hp_mem : p ∈ carrier := Finset.min'_mem carrier hne
    have hp_data : p ∈ S.prodPrimes.primeFactors ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
      dsimp [carrier] at hp_mem
      exact Finset.mem_filter.mp hp_mem
    have hp_min : ∀ q ∈ carrier, p ≤ q := by
      intro q hq
      exact Finset.min'_le carrier q hq
    have hp_not : p ∉ carrier.erase p := by simp
    have hcons : Finset.cons p (carrier.erase p) hp_not = carrier := by
      ext q
      simp [hp_mem]
    have hsort : carrier.sort (· ≤ ·) = p :: (carrier.erase p).sort (· ≤ ·) := by
      calc
        carrier.sort (· ≤ ·) =
            (Finset.cons p (carrier.erase p) hp_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = p :: (carrier.erase p).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hp_min q (Finset.mem_of_mem_erase hq)) hp_not
    have hfilter :
        S.prodPrimes.primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) =
          S.prodPrimes.primeFactors.filter
            (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := by simpa [carrier] using hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          by exact_mod_cast hp_min q hqc, (Finset.mem_filter.mp hq).2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqd.1, hp_data.2.1.trans hqd.2.1, hqd.2.2⟩
    have hfirst : suzukiFiniteNodeAtom S z w p = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hfilter]
      ring
    have herase : carrier.erase p = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := Finset.mem_of_mem_erase hq
        have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hpq : p < q := lt_of_le_of_ne (hp_min q hqc) (Ne.symm hqne)
        have hqd : q ∈ S.prodPrimes.primeFactors ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
          simpa [carrier] using hqc
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hpq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hqc : q ∈ carrier := by
          dsimp [carrier]
          exact Finset.mem_filter.mpr ⟨hqd.1,
            hp_data.2.1.trans (le_of_lt hqd.2.1), hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqp
          subst q
          exact (lt_irrefl (p : ℝ)) hqd.2.1, hqc⟩
    have htail := wu229_suzukiFiniteNodeAtomSum_tail_eq_primeSum S z g p
      hp_data.1 hp_data.2.2 (carrier.erase p) herase
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hfirst, zero_mul, zero_add]
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑p :: (((carrier.erase p).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z p * g p +
          ∑ q ∈ carrier.erase p, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [htail']
    rw [add_comm, Finset.sum_erase_add carrier
      (fun q => suzukiFinitePrimeAtom S z q * g q) hp_mem]
    unfold suzukiFinitePrimeAtom suzukiLocalRatio
    unfold suzukiLemmaEightSixPrimeSum
    simp [carrier, g, Nat.cast_le, mul_assoc]
  · have hc_empty : carrier = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hw_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      simpa [carrier] using hc_empty
    have hz_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      ext p
      simp
    have hedge : suzukiFiniteNodeAtom S z w z = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hw_filter, hz_filter]
      simp
    simp [hc_empty, carrier, suzukiFiniteNodeAtomSum, hedge, suzukiLemmaEightSixPrimeSum]

set_option maxHeartbeats 6000000 in

theorem transformedH_monotoneOn
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw : 1 < w) (_hwz : w ≤ z)
    (hcoord : ∀ x ∈ Set.Icc w z, Real.log D / Real.log x ∈ Set.Icc s σ)
    (hH : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ)) :
    MonotoneOn (fun x => H (Real.log D / Real.log x)) (Set.Icc w z) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hw hx.1
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn (by exact hx1.trans' zero_lt_one)
      (by exact hy1.trans' zero_lt_one) hxy
  let tx := Real.log D / Real.log x
  let ty := Real.log D / Real.log y
  have htx : tx ∈ Set.Icc s σ := hcoord x hx
  have hty : ty ∈ Set.Icc s σ := hcoord y hy
  have htypos : 0 < ty := div_pos hlogD hlogy
  have htyle : ty ≤ tx := by
    dsimp [tx, ty]
    apply (div_le_div_iff₀ hlogy hlogx).2
    nlinarith
  have hprod : H tx * tx ≤ H ty * ty := hHt hty htx htyle
  have hHx : 0 ≤ H tx := hH tx htx
  have haux : H tx * ty ≤ H tx * tx := mul_le_mul_of_nonneg_left htyle hHx
  have := le_trans haux hprod
  nlinarith

set_option maxHeartbeats 6000000 in

theorem suzukiSupportedPrimeNodes_pairwise
    (S : BoundingSieve) (w z : ℝ) :
    (suzukiSupportedPrimeNodes S w z).Pairwise (· ≤ ·) := by
  classical
  rw [suzukiSupportedPrimeNodes, List.pairwise_map]
  apply (Multiset.pairwise_sort _ (· ≤ ·)).imp
  intro a b hab
  exact_mod_cast hab

set_option maxHeartbeats 6000000 in

theorem mem_suzukiSupportedPrimeNodes
    {S : BoundingSieve} {w z x : ℝ}
    (hx : x ∈ suzukiSupportedPrimeNodes S w z) : w ≤ x ∧ x < z := by
  classical
  rw [suzukiSupportedPrimeNodes, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [Finset.mem_sort, Finset.mem_filter] at hp
  exact hp.2

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodes_pairwise
    (S : BoundingSieve) {w z : ℝ} (hwz : w ≤ z) :
    (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) := by
  classical
  unfold suzukiFiniteNodes
  apply List.pairwise_cons.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases (List.mem_append.mp hx) with hx | hx
    · exact (mem_suzukiSupportedPrimeNodes hx).1
    · have : x = z := by simpa using hx
      subst x
      exact hwz
  apply List.pairwise_append.mpr
  refine ⟨suzukiSupportedPrimeNodes_pairwise S w z, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    exact (mem_suzukiSupportedPrimeNodes hx).2.le

set_option maxHeartbeats 6000000 in

theorem mem_suzukiFiniteNodes_Icc
    {S : BoundingSieve} {w z x : ℝ} (hwz : w ≤ z)
    (hx : x ∈ suzukiFiniteNodes S w z) : x ∈ Set.Icc w z := by
  unfold suzukiFiniteNodes at hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with hxpre | hxz
  · rcases hxpre with rfl | hx
    · exact ⟨le_rfl, hwz⟩
    · exact ⟨(mem_suzukiSupportedPrimeNodes hx).1,
        (mem_suzukiSupportedPrimeNodes hx).2.le⟩
  · have : x = z := by simpa using hxz
    subst x
    exact ⟨hwz, le_rfl⟩

set_option maxHeartbeats 6000000 in

theorem pairwise_imp_of_mem {α : Type*} {R T : α → α → Prop} {l : List α}
    (hR : l.Pairwise R)
    (hT : ∀ x ∈ l, ∀ y ∈ l, R x y → T x y) : l.Pairwise T := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.pairwise_cons] at hR ⊢
      refine ⟨?_, ih hR.2 ?_⟩
      · intro b hb
        exact hT a (by simp) b (by simp [hb]) (hR.1 b hb)
      · intro x hx y hy hxy
        exact hT x (by simp [hx]) y (by simp [hy]) hxy

set_option maxHeartbeats 6000000 in

@[simp] theorem suzukiDimensionOneError_self
    (S : BoundingSieve) {z : ℝ} (hz : Real.log z ≠ 0) :
    suzukiDimensionOneError S z z = 0 := by
  simp [suzukiDimensionOneError, suzukiLocalRatio_self, hz]

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteNodeAbel_mainRatio_errorVariation
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        (suzukiDimensionOneError S w z * g w -
          suzukiDimensionOneError S z z * g z +
          LinearSieve.finiteNodeVariationSum
            (fun x => suzukiDimensionOneError S x z) g
            (suzukiFiniteNodes S w z)) := by
  unfold suzukiFiniteNodes
  apply LinearSieve.finiteNodeAbel_mainRatio_errorVariation
  intro x
  simp only [suzukiDimensionOneError, LinearSieve.finiteNodeLogRatio]
  ring

set_option maxHeartbeats 6000000 in

theorem suzukiLemmaEightSixPrimeSum_mainErrorSplit
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ)
    (hwz : w ≤ z) (hz : Real.log z ≠ 0) :
    suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z
        (fun x => H (Real.log D / Real.log x)) (suzukiFiniteNodes S w z) +
      (suzukiDimensionOneError S w z * H (Real.log D / Real.log w) +
        LinearSieve.finiteNodeVariationSum
          (fun x => suzukiDimensionOneError S x z)
          (fun x => H (Real.log D / Real.log x))
          (suzukiFiniteNodes S w z)) := by
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum S D w z H hwz,
    suzukiFiniteNodeAtomSum_eq,
    suzukiFiniteNodeAbel_mainRatio_errorVariation,
    suzukiDimensionOneError_self S hz, zero_mul, sub_zero]

set_option maxHeartbeats 6000000 in

noncomputable def suzukiFiniteErrorVariation
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  let E := fun x => suzukiDimensionOneError S x z
  let g := fun x => H (Real.log D / Real.log x)
  E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z)

set_option maxHeartbeats 6000000 in

theorem suzukiFiniteErrorVariation_le
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w) (hwz : w ≤ z)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiFiniteErrorVariation S D w z H ≤ 2 * K * H s / Real.log w := by
  let t : ℝ → ℝ := fun x => Real.log D / Real.log x
  let g : ℝ → ℝ := fun x => H (t x)
  let E : ℝ → ℝ := fun x => suzukiDimensionOneError S x z
  have hσ : 0 < σ := hs.trans_le hsσ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos hz1
  have hend : t w = σ ∧ t z = s := ⟨
    SuzukiPowerCoordinates.coordinate_at_lower hD (hs.trans_le hsσ) hw,
    SuzukiPowerCoordinates.coordinate_at_upper hD hs hz⟩
  have htw : t w = σ := hend.1
  have htz : t z = s := hend.2
  have hcoord : ∀ x ∈ Set.Icc w z, t x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  have hnodes : ∀ x ∈ suzukiFiniteNodes S w z, x ∈ Set.Icc w z := by
    intro x hx
    exact mem_suzukiFiniteNodes_Icc hwz hx
  have hpair : (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) :=
    suzukiFiniteNodes_pairwise S hwz
  let C : ℝ := K / (s * Real.log D)
  let B : ℝ → ℝ := fun x => C * (t x)^2
  have hC0 : 0 ≤ C := div_nonneg hK (mul_nonneg hs.le hlogD.le)
  have hlogz_formula : Real.log z = Real.log D / s := by
    have hD0 : 0 < D := lt_trans (by norm_num) hD
    rw [hz, Real.log_rpow hD0]
    ring
  have hEmono : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => E y * (g y - g x) ≤ B y * (g y - g x)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hinc : 0 ≤ g y - g x :=
      sub_nonneg.mpr
        (transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt hxi hyi hxy)
    have hy2 : 2 ≤ y := hw2.trans hyi.1
    have hEraw := suzukiDimensionOneError_le hlocal hy2 hyi.2
    have hE : E y ≤ B y := by
      dsimp [E, B, C, t]
      calc
        suzukiDimensionOneError S y z ≤ K / Real.log y * (Real.log z / Real.log y) := hEraw
        _ = K / (s * Real.log D) * (Real.log D / Real.log y)^2 := by
          rw [hlogz_formula]
          field_simp
    exact mul_le_mul_of_nonneg_right hE hinc
  have hvarmono := LinearSieve.finiteNodeVariationSum_mono_of_pairwise E B g
    (suzukiFiniteNodes S w z) hEmono
  have hquadEdge : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => ((t x)^2 - (t y)^2) * g x ≤
        (2 * (s * H s)) * (t x - t y)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have htxi := hcoord x hxi
    have htyi := hcoord y hyi
    have hx1 : 1 < x := hw1.trans_le hxi.1
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hy0 : 0 < y := lt_trans zero_lt_one hy1
    have hlogxy : Real.log x ≤ Real.log y :=
      Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
    have htytx : t y ≤ t x := by
      dsimp [t]
      apply (div_le_div_iff₀ (Real.log_pos hy1) (Real.log_pos hx1)).2
      nlinarith
    have htx0 : 0 ≤ t x := hs.le.trans htxi.1
    have hdiff0 : 0 ≤ t x - t y := sub_nonneg.mpr htytx
    have hHx0 : 0 ≤ H (t x) := hH0 _ htxi
    have hprod_xs : t x * H (t x) ≤ s * H s := by
      have hp := hHt (show s ∈ Set.Icc s σ from ⟨le_rfl, hsσ⟩) htxi htxi.1
      nlinarith
    have hsum : (t x + t y) * H (t x) ≤ 2 * (s * H s) := by
      have hsum0 : t x + t y ≤ 2 * t x := by linarith
      have hh := mul_le_mul_of_nonneg_right hsum0 hHx0
      nlinarith
    calc
      ((t x)^2 - (t y)^2) * g x =
          (t x - t y) * ((t x + t y) * H (t x)) := by
        dsimp [g]
        ring
      _ ≤ (t x - t y) * (2 * (s * H s)) :=
        mul_le_mul_of_nonneg_left hsum hdiff0
      _ = (2 * (s * H s)) * (t x - t y) := by ring
  have hatom := LinearSieve.finiteNodeAtomSum_le_telescope (fun x => (t x)^2) g t
    (2 * (s * H s)) w z (suzukiSupportedPrimeNodes S w z) hquadEdge
  rw [htw, htz] at hatom
  have hquad : σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
      (suzukiFiniteNodes S w z) ≤ 2 * s * σ * H s := by
    have habel := LinearSieve.finiteNodeAbel (fun x => (t x)^2) g w z
      (suzukiSupportedPrimeNodes S w z)
    change LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) =
      (t w)^2 * g w - (t z)^2 * g z +
        LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) at habel
    simp only [htw, htz] at habel
    have hgw : g w = H σ := by dsimp [g]; rw [htw]
    have hgz : g z = H s := by dsimp [g]; rw [htz]
    rw [hgw, hgz] at habel
    calc
      σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) =
          LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) +
            s^2 * H s := by
          rw [habel]
          ring
      _ ≤ (2 * (s * H s)) * (σ - s) + s^2 * H s := by
        simpa [suzukiFiniteNodes] using add_le_add_right hatom (s^2 * H s)
      _ ≤ 2 * s * σ * H s := by
        have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
        nlinarith [mul_nonneg hs.le hHs0]
  have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
  have hHw0 : 0 ≤ g w := by
    dsimp [g]
    rw [htw]
    exact hH0 σ ⟨hsσ, le_rfl⟩
  have hEw_raw := suzukiDimensionOneError_le hlocal hw2 hwz
  have hEw : E w ≤ B w := by
    dsimp [E, B, C, t]
    calc
      suzukiDimensionOneError S w z ≤ K / Real.log w * (Real.log z / Real.log w) := hEw_raw
      _ = K / (s * Real.log D) * (Real.log D / Real.log w)^2 := by
        rw [hlogz_formula]
        field_simp
  have hboundary : E w * g w ≤ B w * g w :=
    mul_le_mul_of_nonneg_right hEw hHw0
  unfold suzukiFiniteErrorVariation
  dsimp only
  change E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤ _
  calc
    E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤
        B w * g w + LinearSieve.finiteNodeVariationSum B g (suzukiFiniteNodes S w z) := by
      exact add_le_add hboundary hvarmono
    _ = C * (σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z)) := by
      dsimp [B, g]
      rw [htw]
      have hscale := LinearSieve.finiteNodeVariationSum_smul_left C (fun x => (t x)^2) g
        (suzukiFiniteNodes S w z)
      rw [hscale]
      ring
    _ ≤ C * (2 * s * σ * H s) := mul_le_mul_of_nonneg_left hquad hC0
    _ = 2 * K * H s / Real.log w := by
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := lt_trans (by norm_num) hD
        rw [hw, Real.log_rpow hD0]
        ring
      dsimp [C]
      rw [hlogw_formula]
      field_simp

set_option maxHeartbeats 6000000 in

theorem suzukiLemmaEightSixDimensionOne
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSixPrimeSum S D w z H ≤
      (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
  have hord := SuzukiPowerCoordinates.endpoints_order hD hs hsσ hz hw
  have hw1 : 1 < w := hord.1
  have hwz : w ≤ z := hord.2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos hz1)
  have hcoord : ∀ x ∈ Set.Icc w z,
      Real.log D / Real.log x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  have hg : MonotoneOn g (Set.Icc w z) := by
    exact transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt
  have hmain0 := LinearSieve.finiteNodeMainRatioSum_le_integral g
    (suzukiSupportedPrimeNodes S w z) hw1 hwz
    (suzukiFiniteNodes_pairwise S hwz) hg
  have hmain : LinearSieve.finiteNodeMainRatioSum z g
      (suzukiFiniteNodes S w z) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
    simpa only [suzukiFiniteNodes] using hmain0
  have hmainNorm :=
    SuzukiMainTermNormalization.stieltjesMainTerm_changeOfVariables
      (D := D) (w := w) (z := z) (s := s) (σ := σ) (H := H)
      hD hs hsσ hz hw hHcont
  have herr := suzukiFiniteErrorVariation_le
    (S := S) (D := D) (w := w) (z := z) (s := s) (σ := σ) (K := K) (H := H)
    hD hw2 hwz hs hsσ hz hw hH0 hHt hK hlocal
  have hsplit := suzukiLemmaEightSixPrimeSum_mainErrorSplit S D w z H hwz hlogz
  change suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        suzukiFiniteErrorVariation S D w z H at hsplit
  calc
    suzukiLemmaEightSixPrimeSum S D w z H =
        LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
          suzukiFiniteErrorVariation S D w z H := hsplit
    _ ≤ (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) +
          2 * K * H s / Real.log w := add_le_add hmain herr
    _ = (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
      have hn : (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) =
          (1 / s) * ∫ t in s..σ, H t := by
        simpa only [g] using hmainNorm
      exact congrArg (fun r : ℝ => r + 2 * K * H s / Real.log w) hn

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.ResidualComparison

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

def UpperRosserBoundaryScreenedResidualComparison
    (S : BoundingSieve) (z : ℝ) (q k : ℕ) (ε c s₁ : ℝ) : Prop :=
  ∀ ⦃Δ s b : ℝ⦄ ⦃P : Finset ℕ⦄,
    1 < Δ →
    s = Real.log Δ / Real.log z →
    s ≤ s₁ →
    P ⊆ S.prodPrimes.primeFactors →
    q ∉ P →
    q.Prime →
    (∀ p ∈ P, p.Prime) →
    (∀ p ∈ P, q ≤ p) →
    (∀ p ∈ P, Real.log p / Real.log z < b) →
    c ≤ Real.log q / Real.log z →
    b ≤ 1 →
    LinearSieve.upperRosserBoundaryChainsFixedDepthDensity
        (fun p => S.nu p / (1 - S.nu p)) (Nat.floor Δ + 1) q P k ≤
      LinearSieve.upperRosserBoundaryMassAux k s
        (Real.log q / Real.log z) b + ε

set_option maxHeartbeats 6000000 in

theorem UpperRosserBoundaryScreenedResidualComparison.mono
    {S : BoundingSieve} {z : ℝ} {q k : ℕ} {ε c d s₁ : ℝ}
    (hdc : d ≤ c)
    (hcomparison :
      UpperRosserBoundaryScreenedResidualComparison S z q k ε d s₁) :
    UpperRosserBoundaryScreenedResidualComparison S z q k ε c s₁ := by
  intro Δ s b P hΔ hs hsUpper hP hqs hqprime hprime hqmin hupper hqscreen hb
  exact hcomparison hΔ hs hsUpper hP hqs hqprime hprime hqmin hupper
    (hdc.trans hqscreen) hb

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.Switching.PrimePenaltyAsymptotics

open scoped ArithmeticFunction.Moebius

open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset

open MeasureTheory intervalIntegral

open scoped Classical

open scoped Asymptotics

namespace Internal

end Internal

open Internal

set_option maxHeartbeats 6000000 in

def DimensionOneUpperRosserDensityFundamentalLemma : Prop :=
  ∀ K ρ : ℝ, 1 < K → 0 < ρ →
    ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
      z₀ ≤ z → 2 ≤ z → 0 < Δ →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log Δ / Real.log z →
      3 / 2 ≤ s → s ≤ 4 →
      S.mainSum
          (LinearSieve.upperRosserWeight S.prodPrimes (Nat.floor Δ + 1)) ≤
        (jurkatRichertUpperLinearSieveFactor s + ρ) *
          AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma87DimensionOne

open scoped Classical BigOperators

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

set_option maxHeartbeats 800000 in

noncomputable def suzukiLemmaEightSevenPrimeSum
    (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v),
    S.nu p *
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
      H (Real.log D / Real.log p)

set_option maxHeartbeats 800000 in

private theorem wu243_suzuki_suffix_product_split
    (S : BoundingSieve) {p : ℕ} {v z : ℝ}
    (hpv : (p : ℝ) < v) (hvz : v ≤ z) :
    (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) =
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v), (1 - S.nu q)⁻¹) *
      suzukiLocalRatio S v z := by
  classical
  let A := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v)
  let B := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => v ≤ (q : ℝ) ∧ (q : ℝ) < z)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    have hA := Finset.mem_filter.mp hqA
    have hB := Finset.mem_filter.mp hqB
    exact (not_lt_of_ge hB.2.1) hA.2.2
  have hcup : A ∪ B = C := by
    ext q
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, hpq, hqv⟩ | ⟨hq, hvq, hqz⟩)
      · exact ⟨hq, hpq, hqv.trans_le hvz⟩
      · exact ⟨hq, by exact_mod_cast (le_trans (le_of_lt hpv) hvq), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqv : (q : ℝ) < v
      · exact Or.inl ⟨hq, hpq, hqv⟩
      · exact Or.inr ⟨hq, le_of_not_gt hqv, hqz⟩
  unfold suzukiLocalRatio
  change (∏ q ∈ C, (1 - S.nu q)⁻¹) =
    (∏ q ∈ A, (1 - S.nu q)⁻¹) * (∏ q ∈ B, (1 - S.nu q)⁻¹)
  rw [← hcup, Finset.prod_union hdis]

set_option maxHeartbeats 800000 in

theorem suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul
    (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) (hvz : v ≤ z) :
    suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H := by
  classical
  unfold suzukiLemmaEightSevenPrimeSum suzukiLemmaEightSixPrimeSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).2.2
  rw [wu243_suzuki_suffix_product_split S hpv hvz]
  ring

set_option maxHeartbeats 800000 in

private theorem wu243_suzukiLocalRatio_nonneg
    (S : BoundingSieve) (v z : ℝ) : 0 ≤ suzukiLocalRatio S v z := by
  classical
  unfold suzukiLocalRatio
  apply Finset.prod_nonneg
  intro p hp
  have hpS := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact inv_nonneg.mpr (sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le)

set_option maxHeartbeats 800000 in

private theorem wu243_exponent_pos_of_two_le_rpow
    {D x a : ℝ} (hD : 1 < D) (hx : 2 ≤ x) (ha : x = D ^ (1 / a)) :
    0 < a := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have halog : Real.log x = Real.log D / a := by
    rw [ha, Real.log_rpow hD0]
    ring
  have hdiv : 0 < Real.log D / a := halog ▸ hlogx
  rcases (div_pos_iff.mp hdiv) with h | h
  · exact h.2
  · exact False.elim ((not_lt_of_ge hlogD.le) h.1)

set_option maxHeartbeats 800000 in

private theorem wu243_coordinate_orders
    {D z v w s τ σ : ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ)) :
    0 < s ∧ 0 < τ ∧ 0 < σ ∧ s ≤ τ ∧ τ ≤ σ := by
  have hs := wu243_exponent_pos_of_two_le_rpow hD hz2 hz
  have hτ := wu243_exponent_pos_of_two_le_rpow hD hv2 hv
  have hσ := wu243_exponent_pos_of_two_le_rpow hD hw2 hw
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogs : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogτ : Real.log v = Real.log D / τ := by
    rw [hv, Real.log_rpow hD0]
    ring
  have hlogσ : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw2
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv2
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz2
  have hlog_wv : Real.log w ≤ Real.log v :=
    Real.strictMonoOn_log.monotoneOn hw0 hv0 hwv
  have hlog_vz : Real.log v ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn hv0 hz0 hvz
  have hsτ : s ≤ τ := by
    rw [hlogτ, hlogs] at hlog_vz
    have hmul := (div_le_div_iff₀ hτ hs).mp hlog_vz
    nlinarith
  have hτσ : τ ≤ σ := by
    rw [hlogσ, hlogτ] at hlog_wv
    have hmul := (div_le_div_iff₀ hσ hτ).mp hlog_wv
    nlinarith
  exact ⟨hs, hτ, hσ, hsτ, hτσ⟩

set_option maxHeartbeats 800000 in

theorem suzukiLemmaEightSevenDimensionOne
    {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z H ≤
      (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
  have hord := wu243_coordinate_orders hD hz2 hv2 hw2 hwv hvz hz hv hw
  rcases hord with ⟨hs, hτ, hσ, hsτ, hτσ⟩
  have h86 := suzukiLemmaEightSixDimensionOne hD hw2 hτ hτσ hv hw
    hHcont hH0 hHt (show 0 ≤ K by linarith) hlocal
  have hratio0 := wu243_suzukiLocalRatio_nonneg S v z
  have hfac := suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul S D w v z H hvz
  rw [hfac]
  calc
    suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H ≤
        suzukiLocalRatio S v z *
          ((1 / τ) * (∫ t in τ..σ, H t) + 2 * K * H τ / Real.log w) :=
      mul_le_mul_of_nonneg_left h86 hratio0
    _ ≤ (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
      let I : ℝ := ∫ t in τ..σ, H t
      have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
      have hv1 : 1 < v := lt_of_lt_of_le (by norm_num) hv2
      have hlogw : 0 < Real.log w := Real.log_pos hw1
      have hlogv : 0 < Real.log v := Real.log_pos hv1
      have hHτ0 : 0 ≤ H τ := hH0 τ ⟨le_rfl, hτσ⟩
      have hI0 : 0 ≤ I := by
        dsimp [I]
        exact intervalIntegral.integral_nonneg hτσ hH0
      have hHle : ∀ t ∈ Set.Icc τ σ, H t ≤ H τ := by
        intro t ht
        have ht0 : 0 < t := hτ.trans_le ht.1
        have hHt0 : 0 ≤ H t := hH0 t ht
        have hprod := hHt (show τ ∈ Set.Icc τ σ from ⟨le_rfl, hτσ⟩) ht ht.1
        have hscale : H t * τ ≤ H t * t :=
          mul_le_mul_of_nonneg_left ht.1 hHt0
        have : H t * τ ≤ H τ * τ := by nlinarith
        nlinarith
      have hIle : I ≤ H τ * (σ - τ) := by
        have hmono := intervalIntegral.integral_mono_on hτσ
          (hHcont.intervalIntegrable τ σ)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => H τ) volume τ σ)
          hHle
        simpa [I, mul_comm] using hmono
      have hratio : suzukiLocalRatio S v z ≤
          (τ / s) * (1 + K / Real.log v) := by
        have hloc := hlocal v z hv2 hvz
        unfold suzukiLocalRatio
        calc
          (∏ p ∈ S.prodPrimes.primeFactors.filter
              (fun p : ℕ => v ≤ (p : ℝ) ∧ (p : ℝ) < z),
              (1 - S.nu p)⁻¹) ≤
              Real.log z / Real.log v * (1 + K / Real.log v) := hloc
          _ = (τ / s) * (1 + K / Real.log v) := by
            have hD0 : 0 < D := zero_lt_one.trans hD
            have hlogs : Real.log z = Real.log D / s := by
              rw [hz, Real.log_rpow hD0]
              ring
            have hlogτ : Real.log v = Real.log D / τ := by
              rw [hv, Real.log_rpow hD0]
              ring
            rw [hlogs, hlogτ]
            field_simp [ne_of_gt (Real.log_pos hD)]
      have hB0 : 0 ≤ (1 / τ) * I + 2 * K * H τ / Real.log w := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hratio hB0
      have hlogv_formula : Real.log v = Real.log D / τ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hv, Real.log_rpow hD0]
        ring
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hw, Real.log_rpow hD0]
        ring
      have hcross : K / Real.log v * (I / s) ≤
          (K * H τ / Real.log w) * (τ / s) := by
        have hK0 : 0 ≤ K := by linarith
        have hστ : σ - τ ≤ σ := by linarith
        have hIσ : I ≤ H τ * σ :=
          hIle.trans (mul_le_mul_of_nonneg_left hστ hHτ0)
        let C : ℝ := K * τ / (Real.log D * s)
        have hC0 : 0 ≤ C := by
          dsimp [C]
          exact div_nonneg (mul_nonneg hK0 hτ.le)
            (mul_nonneg (Real.log_pos hD).le hs.le)
        have hmulI := mul_le_mul_of_nonneg_left hIσ hC0
        rw [hlogv_formula, hlogw_formula]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        have hσ0' : σ ≠ 0 := ne_of_gt hσ
        have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
        calc
          K / (Real.log D / τ) * (I / s) = C * I := by
            dsimp [C]
            field_simp
          _ ≤ C * (H τ * σ) := hmulI
          _ = (K * H τ / (Real.log D / σ)) * (τ / s) := by
            dsimp [C]
            field_simp
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hlog2v : Real.log 2 ≤ Real.log v := by
        exact Real.strictMonoOn_log.monotoneOn (by norm_num)
          (zero_lt_one.trans hv1) hv2
      have hlogv23 : (2 / 3 : ℝ) < Real.log v := hlog2.trans_le hlog2v
      have honeK : 1 + K / Real.log v ≤ 2 * K := by
        have hdiv : K / Real.log v ≤ (3 / 2 : ℝ) * K := by
          rw [div_le_iff₀ hlogv]
          have hK0 : 0 ≤ K := by linarith
          nlinarith
        linarith
      have hA0 : 0 ≤ τ / s := div_nonneg hτ.le hs.le
      have herr0 : 0 ≤ 2 * K * H τ / Real.log w := by positivity
      have herrScale :
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
            (4 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hm := mul_le_mul_of_nonneg_left honeK hA0
        have hm' := mul_le_mul_of_nonneg_right hm herr0
        calc
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
              ((τ / s) * (2 * K)) * (2 * K * H τ / Real.log w) := hm'
          _ = (4 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      have hcoarse :
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) ≤
            (6 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hunit : 0 ≤ (H τ / Real.log w) * (τ / s) := by positivity
        have hK0 : 0 ≤ K := by linarith
        calc
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) =
              (K + 4 * K^2) * ((H τ / Real.log w) * (τ / s)) := by ring
          _ ≤ (6 * K^2) * ((H τ / Real.log w) * (τ / s)) := by
            apply mul_le_mul_of_nonneg_right _ hunit
            nlinarith
          _ = (6 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      calc
        suzukiLocalRatio S v z *
            ((1 / τ) * I + 2 * K * H τ / Real.log w) ≤
            (τ / s) * (1 + K / Real.log v) *
              ((1 / τ) * I + 2 * K * H τ / Real.log w) := hmul
        _ = (1 / s) * I + K / Real.log v * (I / s) +
              (τ / s) * (1 + K / Real.log v) *
                (2 * K * H τ / Real.log w) := by
              field_simp
        _ ≤ (1 / s) * I +
              (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) := by
            nlinarith
        _ ≤ (1 / s) * I +
              (6 * K^2 * H τ / Real.log w) * (τ / s) := by
            linarith
        _ = _ := rfl

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAssembly

open scoped Classical BigOperators

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

noncomputable def claim14_5VProduct (S : BoundingSieve) (x : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x),
    (1 - S.nu p)

set_option maxHeartbeats 800000 in

noncomputable def claim14_5Scale
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    (D d Δ σ K s : ℝ) : ℝ :=
  claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
    errorEnvelope H N D d s * (Real.log D) ^ (-Δ)

set_option maxHeartbeats 800000 in

def Claim14_5Bound
    (Tdisc : ℕ → ℝ → ℝ → ℝ) (S : BoundingSieve) (H : Section13HatLayers)
    (N : ℕ) (D z d Δ σ K s C145 : ℝ) : Prop :=
  Tdisc N D z ≤ C145 * claim14_5Scale S H N D d Δ σ K s

set_option maxHeartbeats 800000 in

def Claim14_5Regime (β D σ C1 K ΘK s : ℝ) : Prop :=
  β ≤ s ∧ (Real.log D ≤ C1 * K ^ ΘK ∨ σ ≤ s)

set_option maxHeartbeats 800000 in

noncomputable def qDClamp
    (H : Section13HatLayers) (sign : ErrorSign)
    (D d Δ τ t : ℝ) : ℝ :=
  qD H sign D d Δ (max τ t)

set_option maxHeartbeats 800000 in

@[simp] theorem qDClamp_eq_of_le
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ)
    {τ t : ℝ} (hτt : τ ≤ t) :
    qDClamp H sign D d Δ τ t = qD H sign D d Δ t := by
  simp [qDClamp, max_eq_right hτt]

set_option maxHeartbeats 800000 in

theorem one_div_mul_lambda_eq_errorEnvelope
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    (1 / s) * lambda H (ErrorSign.ofDepth N) D d 0 s =
      errorEnvelope H N D d s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LowerSuzukiDiscreteBridge

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def lowerSuzukiDiscreteKernel
    (S : BoundingSieve) (D z k q : ℕ) : ℝ :=
  lowerRosserBoundaryChainsFixedPairDepth0Density S.nu D q
    ((suzukiSupportedBelow S z).filter (fun p => q < p)) k

noncomputable def lowerSuzukiNormalizedLayer
    (S : BoundingSieve) (D w z k : ℕ) : ℝ :=
  suzukiPrimeSumNat S w z (lowerSuzukiDiscreteKernel S D z k)

theorem lowerSuzukiNormalizedLayer_eq_primeSum
    (S : BoundingSieve) (D w z k : ℕ) :
    lowerSuzukiNormalizedLayer S D w z k =
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => w ≤ q),
        S.nu q * suzukiSuffixRatio S z q *
          lowerSuzukiDiscreteKernel S D z k q := by
  rfl

private theorem wu232_lowerSuzuki_residualCarrier
    (S : BoundingSieve) {z q p₁ : ℕ} (hp₁z : p₁ < z) :
    ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
        (fun p => p < p₁) =
      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
  ext p
  simp only [suzukiSupportedBelow, mem_filter]
  constructor
  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩

theorem lowerSuzukiDiscreteKernel_succ
    (S : BoundingSieve) {D z q : ℕ}
    (hq : q ∈ suzukiSupportedBelow S z) (k : ℕ) :
    lowerSuzukiDiscreteKernel S D z (k + 1) q =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
        ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
            (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          S.nu p₀ * S.nu p₁ *
            lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqS : q ∈ S.prodPrimes.primeFactors := (mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqnot : q ∉ P := by simp [P]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (mem_filter.mp hp).2.le
  rw [lowerSuzukiDiscreteKernel]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    S.nu hqnot hqprime hprime hqmin k]
  apply sum_congr rfl
  intro p₀ hp₀
  apply sum_congr rfl
  intro p₁ hp₁
  have hp₁P : p₁ ∈ P := (mem_filter.mp hp₁).1
  have hp₁z : p₁ < z := (mem_filter.mp (mem_filter.mp hp₁P).1).2
  rw [lowerSuzukiDiscreteKernel, wu232_lowerSuzuki_residualCarrier S hp₁z]

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerLemma86

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open Set

noncomputable section

private theorem wu251_suzukiParityDomainOne_upperClosed {β : ℝ} {N : ℕ} :
    ∀ {x y : ℝ}, x ∈ suzukiParityDomainOne β N → x ≤ y →
      y ∈ suzukiParityDomainOne β N := by
  intro x y hx hxy
  by_cases hpar : N % 2 = 1
  · simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · have hzero : N % 2 = 0 := by omega
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hzero] at hx ⊢
    exact hx.trans hxy

noncomputable def finiteSourceLayerOneClamp
    (β : ℝ) (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 β N (max s t)

@[simp] theorem finiteSourceLayerOneClamp_eq_of_le
    (β : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
    finiteSourceLayerOneClamp β N s t = finiteSourceLayer 1 β N t := by
  simp [finiteSourceLayerOneClamp, max_eq_right hst]

theorem finiteSourceLayerOneClamp_continuous
    {β s : ℝ} (hβ : 1 < β) (N : ℕ)
    (hsdom : s ∈ suzukiParityDomainOne β N) :
    Continuous (finiteSourceLayerOneClamp β N s) := by
  unfold finiteSourceLayerOneClamp
  apply (finiteSourceLayer_continuousOn_parityDomain hβ N).comp_continuous
    (continuous_const.max continuous_id)
  intro t
  exact wu251_suzukiParityDomainOne_upperClosed hsdom (le_max_left s t)

end

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open MeasureTheory intervalIntegral

open SuzukiFiniteContinuousLayers

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseOne

open scoped Classical BigOperators Interval

open Finset

namespace MathlibNt.SieveTheory

namespace SwitchingPrinciple

open SuzukiFiniteContinuousLayers

noncomputable def suzukiYOne (D β : ℝ) : ℝ := D ^ (1 / (β + 1))

noncomputable def suzukiVOneNormalized
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiLemmaEightSixPrimeSum S D (suzukiYOne D β) z (fun _ => 1)

noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - S.nu p)

noncomputable def suzukiVOne
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiVProduct S z * suzukiVOneNormalized S D β z

theorem suzukiVProduct_pos (S : BoundingSieve) (z : ℝ) :
    0 < suzukiVProduct S z := by
  unfold suzukiVProduct
  apply Finset.prod_pos
  intro p hp
  have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)

theorem suzukiVOneNormalized_eq_localRatio_sub_one
    (S : BoundingSieve) (D β z : ℝ)
    (hyz : suzukiYOne D β ≤ z) :
    suzukiVOneNormalized S D β z =
      suzukiLocalRatio S (suzukiYOne D β) z - 1 := by
  rw [suzukiVOneNormalized]
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    S D (suzukiYOne D β) z (fun _ => 1) hyz]
  rw [suzukiFiniteNodeAbel_atoms]
  have hvar : ∀ nodes : List ℝ,
      LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) (fun _ => 1) nodes = 0 := by
    intro nodes
    induction nodes with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simp [LinearSieve.finiteNodeVariationSum, ih]
  rw [hvar]
  simp [suzukiLocalRatio]

theorem suzukiLayer_one_eq_base_main
    {β s : ℝ} (hs : 0 < s) (hsβ : s ≤ β + 1) :
    suzukiLayer 1 β 1 s = (β + 1 - s) / s := by
  rw [suzukiLayer_one]
  simp only [baseLower, min_eq_left hsβ, dPowDensity]
  norm_num
  field_simp

theorem finiteSourceLayer_one_eq_suzukiLayer (β s : ℝ) :
    finiteSourceLayer 1 β 1 s = suzukiLayer 1 β 1 s := by
  simp [finiteSourceLayer]

theorem suzukiLocalRatio_eq_max_two
    (S : BoundingSieve) (w z : ℝ) :
    suzukiLocalRatio S w z = suzukiLocalRatio S (max w 2) z := by
  unfold suzukiLocalRatio
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hwp, hpz⟩
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    exact ⟨hp, max_le hwp hp2, hpz⟩
  · rintro ⟨hp, hwp, hpz⟩
    exact ⟨hp, (le_max_left w 2).trans hwp, hpz⟩

theorem suzukiVOneNormalized_le_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s))
    (hz2 : 2 ≤ z)
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOneNormalized S D β z ≤
      finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D) := by
  have hβp : 0 < β + 1 := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hy_formula : Real.log (suzukiYOne D β) = Real.log D / (β + 1) := by
    rw [suzukiYOne, Real.log_rpow hD0]
    ring
  have hz_formula : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hExp : 1 / (β + 1) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hsβ
  have hyz : suzukiYOne D β ≤ z := by
    rw [suzukiYOne, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le hExp
  let w : ℝ := max (suzukiYOne D β) 2
  have hw2 : 2 ≤ w := le_max_right _ _
  have hwz : w ≤ z := max_le hyz hz2
  have hy1 : 1 < suzukiYOne D β := by
    rw [suzukiYOne]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := hy1.trans_le (le_max_left _ _)
  have hlogy : 0 < Real.log (suzukiYOne D β) := Real.log_pos hy1
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz2)
  have hyw : suzukiYOne D β ≤ w := le_max_left _ _
  have hlogyw : Real.log (suzukiYOne D β) ≤ Real.log w :=
    Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hy1) (zero_lt_one.trans hw1) hyw
  have hinv : 1 / Real.log w ≤ 1 / Real.log (suzukiYOne D β) :=
    one_div_le_one_div_of_le hlogy hlogyw
  have hquot : Real.log z / Real.log w ≤
      Real.log z / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hlogz.le
  have hKquot : K / Real.log w ≤ K / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hK
  have hprodmono :
      (Real.log z / Real.log w) * (1 + K / Real.log w) ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) := by
    exact mul_le_mul hquot (by linarith [hKquot])
      (by positivity) (by positivity)
  rw [suzukiVOneNormalized_eq_localRatio_sub_one S D β z hyz]
  have hprod := hlocal w z hw2 hwz
  have hratioMax : suzukiLocalRatio S w z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    (sub_le_sub_right hprod 1).trans (sub_le_sub_right hprodmono 1)
  have hratio : suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    by simpa [w, suzukiLocalRatio_eq_max_two] using hratioMax
  calc
    suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) - 1 := hratio
    _ = (β + 1 - s) / s + K * (β + 1) ^ 2 / (s * Real.log D) := by
      rw [hy_formula, hz_formula]
      field_simp
      ring
    _ = finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 /
          (s * Real.log D) := by
      rw [finiteSourceLayer_one_eq_suzukiLayer,
        suzukiLayer_one_eq_base_main hs hsβ]

theorem suzukiVOne_le_V_mul_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s)) (hz2 : 2 ≤ z) (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOne S D β z ≤ suzukiVProduct S z *
      (finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D)) := by
  unfold suzukiVOne
  exact mul_le_mul_of_nonneg_left
    (suzukiVOneNormalized_le_fOne_add_localError
      hD hβ hs hsβ hz hz2 hK hlocal)
    (suzukiVProduct_pos S z).le

end SwitchingPrinciple

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDiscreteParityRecurrence

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def sourceDiscreteEuler (S : BoundingSieve) (z : ℕ) : ℝ :=
  ∏ p ∈ suzukiSupportedBelow S z, (1 - S.nu p)

def sourceParityIndices (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n % 2 = N % 2)

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseII

open scoped Classical BigOperators Interval

open MeasureTheory Set Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in

theorem odd_layer_weighted_eq_at_beta_add_one
    {β s : ℝ} {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    s * suzukiLayer 1 β n s =
      (β + 1) * suzukiLayer 1 β n (β + 1) := by
  obtain ⟨k, hk⟩ := hn
  have hkpos : 0 < k := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  subst k
  subst n
  let m : ℕ := 2 * j + 1
  have hnform : 2 * (j + 1) + 1 = m + 2 := by dsimp [m]; omega
  rw [hnform]
  have hbpos : 0 < β + 1 := hs.trans_le hsβ
  have hlower_s : recursionLower β s (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one]
    rw [max_eq_right hsβ]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  have hlower_b : recursionLower β (β + 1) (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one, max_self]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  calc
    s * suzukiLayer 1 β (m + 2) s =
        s ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) s := by norm_num
    _ = suzukiLayerNumerator 1 β (m + 2) s :=
      rpow_mul_suzukiLayer 1 β (m + 2) hs
    _ = suzukiLayerNumerator 1 β (m + 2) (β + 1) := by
      rw [suzukiLayerNumerator_succ_succ, suzukiLayerNumerator_succ_succ,
        hlower_s, hlower_b]
    _ = (β + 1) ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) (β + 1) :=
      (rpow_mul_suzukiLayer 1 β (m + 2) hbpos).symm
    _ = (β + 1) * suzukiLayer 1 β (m + 2) (β + 1) := by norm_num

set_option maxHeartbeats 800000 in

theorem finiteSourceLayer_caseII_identity
    {β s : ℝ} {N : ℕ} (hN : Odd N)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    ((β + 1) / s) * finiteSourceLayer 1 β N (β + 1) +
        finiteSourceLayer 1 β 1 s = finiteSourceLayer 1 β N s := by
  classical
  have hN1 : 1 ≤ N := by rcases hN with ⟨k, rfl⟩; omega
  have hpar : N % 2 = 1 := Nat.odd_iff.mp hN
  have hrepr (x : ℝ) : finiteSourceLayer 1 β N x =
      ∑ n ∈ sourceParityIndices N, suzukiLayer 1 β n x := by
    unfold finiteSourceLayer sourceParityIndices
    rw [hpar]
    simp only [Finset.sum_filter]
  have hone_mem : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hpar]
  rw [hrepr, hrepr, finiteSourceLayer_one_eq_suzukiLayer]
  have hsplit_s := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n s) hone_mem
  have hsplit_b := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n (β + 1)) hone_mem
  rw [← hsplit_s, ← hsplit_b]
  have hbase_b : suzukiLayer 1 β 1 (β + 1) = 0 := by
    apply suzukiLayer_eq_zero_of_le 1 β 1
    norm_num
  rw [hbase_b, add_zero]
  have hsum : s * (∑ x ∈ (sourceParityIndices N).erase 1, suzukiLayer 1 β x s) =
      (β + 1) * (∑ x ∈ (sourceParityIndices N).erase 1,
        suzukiLayer 1 β x (β + 1)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnmem
    have hnidx := Finset.mem_of_mem_erase hnmem
    have hnrange : 1 ≤ n ∧ n ≤ N := by
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hnidx).1
    have hnpar : n % 2 = 1 := (Finset.mem_filter.mp hnidx).2.trans hpar
    have hnodd : Odd n := Nat.odd_iff.mpr hnpar
    have hnneq : n ≠ 1 := (Finset.mem_erase.mp hnmem).1
    exact odd_layer_weighted_eq_at_beta_add_one hnodd (by omega) hs hsβ
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp [hsne]
  nlinarith

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiVnSemanticResolution

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def suzukiSourceOuterCarrier (n D z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p => p < z)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)

noncomputable def suzukiSourceV (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p
  | n + 2, D, z =>
      ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p

@[simp] theorem suzukiSourceV_one (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p := rfl

theorem suzukiSourceV_succ_of_pos
    (S : BoundingSieve) {n : ℕ} (hn : 0 < n) (D z : ℕ) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrier (n + 1) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rfl

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseSplitFinal

open scoped Classical BigOperators

open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

namespace SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in

inductive Claim14_5ExactBranch (β : ℝ) (N : ℕ) (s σ : ℝ) : Prop where
  | caseI (lower : β + (N % 2 : ℕ) ≤ s) (upper : s ≤ σ)
  | caseII (odd : Odd N) (lower : β - 1 < s) (upper : s ≤ β + 1)

set_option maxHeartbeats 800000 in

theorem Claim14_5ExactBranch.elim
    {β s σ : ℝ} {N : ℕ} {P : Prop}
    (h : Claim14_5ExactBranch β N s σ)
    (caseI : β + (N % 2 : ℕ) ≤ s → s ≤ σ → P)
    (caseII : Odd N → β - 1 < s → s ≤ β + 1 → P) : P := by
  cases h with
  | caseI hlo hhi => exact caseI hlo hhi
  | caseII hodd hlo hhi => exact caseII hodd hlo hhi

end SuzukiLemma144KappaOne

end MathlibNt.SieveTheory.SwitchingPrinciple

end

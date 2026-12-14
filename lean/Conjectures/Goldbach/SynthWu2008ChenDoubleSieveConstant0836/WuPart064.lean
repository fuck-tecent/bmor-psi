import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart061
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart062

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3R1Distribution

namespace Wu2008DoubleSieve

open Finset Real Filter Wu2004MeanValue

open scoped Classical Topology

def omega3ReducedResidue (N q : ℕ) : ℕ :=
  if N.Coprime q then N else 1

theorem omega3ReducedResidue_coprime (N q : ℕ) :
    (omega3ReducedResidue N q).Coprime q := by
  unfold omega3ReducedResidue
  split_ifs with h
  · exact h
  · exact Nat.coprime_one_left q

theorem omega3ReducedResidue_eq {N D q : ℕ} {Z : ℝ}
    (hq : q ∈ omega3SieveModuli N D Z) : omega3ReducedResidue N q = N := by
  exact ite_eq_left (omega3SieveModuli_properties hq).2.2.1.symm

theorem omega3SieveModuli_weight {N D q : ℕ} {Z : ℝ}
    (hq : q ∈ omega3SieveModuli N D Z) :
    wuModulusWeight q = (3 : ℝ) ^ q.primeFactors.card := by
  simp only [wuModulusWeight,
    MathlibNt.SieveTheory.SwitchingPrinciple.moebius_sq_eq_one_of_squarefree
      (omega3SieveModuli_properties hq).2.1, one_mul]

theorem omega3SieveModuli_subset_Icc (N : ℕ) (Q Z : ℝ) :
    omega3SieveModuli N (⌊Q⌋₊ + 1) Z ⊆ Icc 1 ⌊Q⌋₊ := by
  intro q hq
  have h := omega3SieveModuli_properties hq
  exact mem_Icc.mpr ⟨h.1, by omega⟩

theorem omega3_primeCentered_moduli_le (N : ℕ) (Q Z : ℝ)
    (S : Finset ℕ) (f r : ℕ → ℝ) :
    (∑ q ∈ omega3SieveModuli N (⌊Q⌋₊ + 1) Z,
      (3 : ℝ) ^ q.primeFactors.card * |primeCenteredAPSum S f r q N|) ≤
      ∑ q ∈ Icc 1 ⌊Q⌋₊, wuModulusWeight q *
        |primeCenteredAPSum S f r q (omega3ReducedResidue N q)| := by
  calc
    _ = ∑ q ∈ omega3SieveModuli N (⌊Q⌋₊ + 1) Z, wuModulusWeight q *
        |primeCenteredAPSum S f r q (omega3ReducedResidue N q)| := by
      apply sum_congr rfl
      intro q hq
      rw [omega3SieveModuli_weight hq, omega3ReducedResidue_eq hq]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (omega3SieveModuli_subset_Icc N Q Z)
      (fun q _ _ => mul_nonneg (wuModulusWeight_nonneg q) (abs_nonneg _))

theorem omega3_source_level_eventually (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ : ℝ) ≤
      sqrt N / log (N : ℝ) ^ B := by
  filter_upwards [eventually_log_rpow_le_rpow B hδ,
    eventually_ge_atTop (2 : ℕ)] with N hlog hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  apply (Nat.floor_le (rpow_nonneg hN0.le _)).trans
  apply (le_div_iff₀ (rpow_pos_of_pos hl B)).mpr
  calc
    _ ≤ (N : ℝ) ^ (1 / 2 - δ) * (N : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hlog (rpow_nonneg hN0.le _)
    _ = sqrt N := by
      rw [← rpow_add hN0, show (1 / 2 - δ) + δ = (1 / 2 : ℝ) by ring,
        ← sqrt_eq_rpow]

theorem omega3_balanced_interval_distribution (A η F : ℝ) {δ : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hF : 0 ≤ F) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (S : Finset ℕ) (f a b : ℕ → ℝ),
      (∀ e ∈ S, (N : ℝ) ^ η ≤ e ∧ (e : ℝ) ≤ (N : ℝ) ^ (1 - η)) →
      (∀ e ∈ S, |f e| ≤ F) →
      (∀ e ∈ S, 2 ≤ a e ∧ a e ≤ b e ∧ (e : ℝ) * b e ≤ N) →
      ∀ Z : ℝ,
      (∑ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z,
        (3 : ℝ) ^ q.primeFactors.card *
          |∑ e ∈ S.filter (fun e => e.Coprime q),
            f e * omega3ProfileError N q e (a e) (b e)|) ≤
        C * N / log (N : ℝ) ^ A := by
  obtain ⟨B, C, _, hC, T1, hT1⟩ :=
    balanced_common_profile_primeCentered_natural A η F hA hη hF
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp (omega3_source_level_eventually B hδ)
  refine ⟨2 * C, by positivity, max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN S f a b hS hf hab Z
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hepos : ∀ e ∈ S, 0 < e := by
    intro e he
    have hpow : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by positivity) _
    exact_mod_cast hpow.trans_le (hS e he).1
  have hbN : ∀ e ∈ S, b e ≤ N := by
    intro e he
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast hepos e he
    have hb0 : 0 ≤ b e := by linarith [(hab e he).1, (hab e he).2.1]
    exact (le_mul_of_one_le_left hb0 he1).trans (hab e he).2.2
  have hupper := hT1 N hN1 ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ S f b
    (omega3ReducedResidue N) (hT2 N hN2) hS hf
    (fun e he => ⟨(hab e he).1.trans (hab e he).2.1, (hab e he).2.2⟩)
    (fun q _ => omega3ReducedResidue_coprime N q)
  have hlower := hT1 N hN1 ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ S f a
    (omega3ReducedResidue N) (hT2 N hN2) hS hf
    (fun e he => ⟨(hab e he).1,
      (mul_le_mul_of_nonneg_left (hab e he).2.1 (Nat.cast_nonneg e)).trans (hab e he).2.2⟩)
    (fun q _ => omega3ReducedResidue_coprime N q)
  calc
    _ ≤ ∑ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z,
        (3 : ℝ) ^ q.primeFactors.card *
          (|primeCenteredAPSum S f b q N| + |primeCenteredAPSum S f a q N|) := by
      apply sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left
        (abs_sum_omega3ProfileError_le_primeCenteredAPSum_add S f a b N q
          hepos (fun e he => by linarith [(hab e he).1])
          (fun e he => (hab e he).2.1) hbN) (by positivity)
    _ = (∑ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z,
        (3 : ℝ) ^ q.primeFactors.card * |primeCenteredAPSum S f b q N|) +
        ∑ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z,
          (3 : ℝ) ^ q.primeFactors.card * |primeCenteredAPSum S f a q N| := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ C * N / log (N : ℝ) ^ A + C * N / log (N : ℝ) ^ A := by
      exact add_le_add
        ((omega3_primeCentered_moduli_le N _ Z S f b).trans hupper)
        ((omega3_primeCentered_moduli_le N _ Z S f a).trans hlower)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthProductProfileDistribution

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem ninth_product_profile_balanced_distribution (A : ℝ) {δ : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ Z : ℝ,
      (∑ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z,
        (3 : ℝ) ^ q.primeFactors.card *
          |∑ m ∈ (ninthProductSupport N).filter (fun m => m.Coprime q),
            omega3ProfileError N q m (ninthProfileLower (ninthProfileU N))
              (ninthProfileUpper N m)|) ≤
        C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨C, hC, T, _, hT⟩ :=
    omega3_balanced_interval_distribution A ninthProfileK2 1 hA
      (by norm_num [ninthProfileK2]) (by norm_num) hδ
  refine ⟨C, hC, max T 512, le_max_right _ _, ?_⟩
  intro N hN Z
  have hNT : T ≤ N := (le_max_left _ _).trans hN
  have hN512 : 512 ≤ N := (le_max_right _ _).trans hN
  have h := hT N hNT (ninthProductSupport N) (fun _ => 1)
    (fun _ => ninthProfileLower (ninthProfileU N)) (ninthProfileUpper N)
    (fun m hm => ⟨(ninthProductSupport_geometry hN512 m hm).1,
      (ninthProductSupport_geometry hN512 m hm).2.1⟩)
    (by intro m _; norm_num)
    (fun m hm => (ninthProductSupport_geometry hN512 m hm).2.2) Z
  simpa only [one_mul] using h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthUpperSieveDefinitions

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def P9 (N m : ℕ) : Finset ℕ :=
  omega3ProfilePrimes N (ninthProfileLower (ninthProfileU N)) (ninthProfileUpper N m)

noncomputable def X9 (N : ℕ) : ℝ :=
  ∑ m ∈ ninthProductSupport N, ((P9 N m).card : ℝ)

noncomputable def B9 (N b : ℕ) : ℝ :=
  ∑ m ∈ ninthProductSupport N,
    (((P9 N m).filter (fun c => N - m * c = b)).card : ℝ)

noncomputable def ninthSieveDivisibleCount (N q : ℕ) : ℝ :=
  ∑ m ∈ ninthProductSupport N,
    (((P9 N m).filter (fun c => q ∣ N - m * c)).card : ℝ)

noncomputable def ninthSieveAPResidual (N q : ℕ) : ℝ :=
  ∑ m ∈ (ninthProductSupport N).filter (fun m => m.Coprime q),
    omega3ProfileError N q m (ninthProfileLower (ninthProfileU N)) (ninthProfileUpper N m)

noncomputable def ninthSieveMissingMass (N q : ℕ) : ℝ :=
  ∑ m ∈ (ninthProductSupport N).filter (fun m => ¬m.Coprime q),
    ((P9 N m).card : ℝ)

noncomputable def ninthSieveR1 (N D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    (3 : ℝ) ^ q.primeFactors.card * |ninthSieveAPResidual N q|

noncomputable def ninthSieveR2 (N D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    ((3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) * ninthSieveMissingMass N q

noncomputable def ninthSiftedCount (N : ℕ) (Z : ℝ) : ℝ :=
  ∑ m ∈ ninthProductSupport N,
    (((P9 N m).filter (fun c => Sifted N (N - m * c) Z)).card : ℝ)

noncomputable def ninthBoundingSieve (N : ℕ) (he : Even N) (Z : ℝ) :
    BoundingSieve where
  support := range (N + 1)
  prodPrimes := ordinarySievePrimeProduct N Z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := B9 N
  weights_nonneg := fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  totalMass := X9 N
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two he Z hp hd)

theorem X9_nonneg (N : ℕ) : 0 ≤ X9 N :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem ninthSieveMissingMass_nonneg (N q : ℕ) : 0 ≤ ninthSieveMissingMass N q :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem ninthProductSupport_pos {N m : ℕ} (hm : m ∈ ninthProductSupport N) :
    0 < m := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  exact ninthPair_product_pos ht

theorem P9_size {N m c : ℕ} (hm : m ∈ ninthProductSupport N) (hc : c ∈ P9 N m) :
    m * c < N := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  exact (ninthProfileUpper_nat_iff (ninthPair_N_pos ht) (ninthPair_product_pos ht)).mp
    (mem_filter.mp hc).2.2.2

theorem P9_prime {N m c : ℕ} (hc : c ∈ P9 N m) : c.Prime :=
  (mem_filter.mp hc).2.1

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthUpperSieveSmallOutput

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def ninthOutput (N : ℕ) (x : NinthLabel) : ℕ := N - x.1.1 * x.1.2 * x.2

noncomputable def ninthSmallOutputLabels (N : ℕ) (Z : ℝ) : Finset NinthLabel :=
  (T9 N (ninthProfileW N) (ninthProfileU N)).filter (fun x => (ninthOutput N x : ℝ) < Z)

noncomputable def ninthSmallOutputBudget (Z : ℝ) : ℝ :=
  (1 / ninthProfileK2 ^ 2) * (⌊max Z 0⌋₊ + 1 : ℕ)

theorem ninthOutput_properties {N : ℕ} {x : NinthLabel}
    (hx : x ∈ T9 N (ninthProfileW N) (ninthProfileU N)) :
    (ninthOutput N x).Prime ∧ ninthOutput N x ≤ N ∧
      N - ninthOutput N x = x.1.1 * x.1.2 * x.2 := by
  obtain ⟨_, _, _, hs, hp⟩ := mem_T9.mp hx
  exact ⟨hp, Nat.sub_le _ _, Nat.sub_sub_self hs.le⟩

theorem ninthOutput_pair_injOn (N : ℕ) :
    Set.InjOn (fun x : NinthLabel =>
      (⟨ninthOutput N x, x.1⟩ : Sigma (fun _ : ℕ => ℕ × ℕ)))
      (T9 N (ninthProfileW N) (ninthProfileU N)) := by
  intro x hx y hy h
  have hr := congrArg Sigma.fst h
  have ht := congrArg (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) h
  have hprod : x.1.1 * x.1.2 * x.2 = y.1.1 * y.1.2 * y.2 := by
    rw [← (ninthOutput_properties hx).2.2, ← (ninthOutput_properties hy).2.2]
    exact congrArg (fun r => N - r) hr
  have hpos := ninthPair_product_pos (mem_T9.mp hx).1
  change 0 < x.1.1 * x.1.2 at hpos
  change x.1 = y.1 at ht
  rw [← ht] at hprod
  have hc : x.2 = y.2 := by nlinarith
  exact Sigma.ext ht (heq_of_eq hc)

theorem ninthOutput_pair_divisors {N : ℕ} {x : NinthLabel}
    (hx : x ∈ T9 N (ninthProfileW N) (ninthProfileU N))
    (hn : 0 < N - ninthOutput N x) :
    x.1 ∈ largePrimeDivisors (N - ninthOutput N x) (ninthProfileW N) ×ˢ
      largePrimeDivisors (N - ninthOutput N x) (ninthProfileW N) := by
  obtain ⟨ha, hb, _, hwa, _, hab, _⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp (mem_T9.mp hx).1).1
  have hd : x.1.1 * x.1.2 ∣ N - ninthOutput N x := by
    rw [(ninthOutput_properties hx).2.2]
    exact dvd_mul_right _ _
  exact mem_product.mpr
    ⟨mem_largePrimeDivisors.mpr
      ⟨ha, (dvd_mul_right _ _).trans hd, hn.ne', hwa⟩,
     mem_largePrimeDivisors.mpr
      ⟨hb, (dvd_mul_left _ _).trans hd, hn.ne',
        hwa.trans (by exact_mod_cast hab.le)⟩⟩

theorem ninthSmallOutputLabels_card_le {N : ℕ} (hN : 512 ≤ N) (he : Even N) (Z : ℝ) :
    ((ninthSmallOutputLabels N Z).card : ℝ) ≤ ninthSmallOutputBudget Z := by
  let S := (range (⌊max Z 0⌋₊ + 1)).filter (fun r => r.Prime ∧ r ≤ N)
  let F := fun r => largePrimeDivisors (N - r) (ninthProfileW N)
  have hinj : (ninthSmallOutputLabels N Z).card ≤
      (S.sigma (fun r => F r ×ˢ F r)).card := by
    apply card_le_card_of_injOn (fun x : NinthLabel =>
      (⟨ninthOutput N x, x.1⟩ : Sigma (fun _ : ℕ => ℕ × ℕ)))
    · intro x hx
      obtain ⟨hx, hZ⟩ := mem_filter.mp hx
      obtain ⟨hrp, hrN, _⟩ := ninthOutput_properties hx
      have hrsmall : ninthOutput N x ≤ ⌊max Z 0⌋₊ :=
        Nat.le_floor (hZ.le.trans (le_max_left _ _))
      exact mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hrsmall), hrp, hrN⟩,
          ninthOutput_pair_divisors hx (complement_pos_of_even (by omega) he hrN hrp)⟩
    · exact (ninthOutput_pair_injOn N).mono (filter_subset _ _)
  calc
    ((ninthSmallOutputLabels N Z).card : ℝ) ≤
        ((S.sigma (fun r => F r ×ˢ F r)).card : ℝ) := by exact_mod_cast hinj
    _ = ∑ r ∈ S, ((F r ×ˢ F r).card : ℝ) := by rw [card_sigma, Nat.cast_sum]
    _ ≤ ∑ _r ∈ S, (1 / ninthProfileK2 ^ 2 : ℝ) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨_, hrp, hrN⟩ := mem_filter.mp hr
      exact ninth_pair_budget (by omega)
        (complement_pos_of_even (by omega) he hrN hrp) (Nat.sub_le N r)
        (by norm_num [ninthProfileK2])
    _ = (1 / ninthProfileK2 ^ 2) * S.card := by
      simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ninthSmallOutputBudget Z := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc : S.card ≤ ⌊max Z 0⌋₊ + 1 := by
        simpa only [card_range] using (card_le_card (filter_subset _ _) : S.card ≤
          (range (⌊max Z 0⌋₊ + 1)).card)
      exact_mod_cast hc

theorem ninth_prime_sifted {N r : ℕ} {Z : ℝ} (hr : r.Prime) (hZ : Z ≤ (r : ℝ)) :
    Sifted N r Z := by
  intro q hq _ hqZ hd
  have hqr : q = r := ((Nat.dvd_prime hr).mp hd).resolve_left hq.ne_one
  subst q
  linarith

theorem ninthT9_large_outputs_le_sifted (N : ℕ) (Z : ℝ) :
    (((T9 N (ninthProfileW N) (ninthProfileU N)).filter
      (fun x => ¬(ninthOutput N x : ℝ) < Z)).card : ℝ) ≤ ninthSiftedCount N Z := by
  let G := (ninthProductSupport N).sigma
    (fun m => (P9 N m).filter (fun c => Sifted N (N - m * c) Z))
  have hinj : ((T9 N (ninthProfileW N) (ninthProfileU N)).filter
      (fun x => ¬(ninthOutput N x : ℝ) < Z)).card ≤ G.card := by
    apply card_le_card_of_injOn (fun x : NinthLabel =>
      (⟨ninthPairProduct x.1, x.2⟩ : Sigma (fun _ : ℕ => ℕ)))
    · intro x hx
      obtain ⟨hx, hZ⟩ := mem_filter.mp hx
      have ht := (mem_T9.mp hx).1
      have hcf := (mem_sigma.mp hx).2
      rw [ninthPair_fibre_eq_profile ht] at hcf
      exact mem_sigma.mpr ⟨mem_image.mpr ⟨x.1, ht, rfl⟩,
        mem_filter.mpr ⟨(mem_filter.mp hcf).1,
          ninth_prime_sifted (ninthOutput_properties hx).1 (le_of_not_gt hZ)⟩⟩
    · intro x hx y hy h
      have hprod := congrArg Sigma.fst h
      have ht := ninthPairProduct_injOn N (ninthProfileW N) (ninthProfileU N)
        (mem_T9.mp (mem_filter.mp hx).1).1 (mem_T9.mp (mem_filter.mp hy).1).1 hprod
      have hc := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h
      exact Sigma.ext ht (heq_of_eq hc)
  have hcard : (G.card : ℝ) = ninthSiftedCount N Z := by
    simp only [G, card_sigma, Nat.cast_sum, ninthSiftedCount]
  exact (by exact_mod_cast hinj : (_ : ℝ) ≤ (G.card : ℝ)).trans_eq hcard

theorem T9_card_le_sifted_add_small {N : ℕ} (hN : 512 ≤ N) (he : Even N) (Z : ℝ) :
    ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
      ninthSiftedCount N Z + ninthSmallOutputBudget Z := by
  have hsplit := card_filter_add_card_filter_not
    (s := T9 N (ninthProfileW N) (ninthProfileU N))
    (fun x => (ninthOutput N x : ℝ) < Z)
  have hsplitR :
      ((ninthSmallOutputLabels N Z).card : ℝ) +
        (((T9 N (ninthProfileW N) (ninthProfileU N)).filter
          (fun x => ¬(ninthOutput N x : ℝ) < Z)).card : ℝ) =
        (T9 N (ninthProfileW N) (ninthProfileU N)).card := by exact_mod_cast hsplit
  have hs := ninthSmallOutputLabels_card_le hN he Z
  have hl := ninthT9_large_outputs_le_sifted N Z
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthUpperSieveIdentity

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.LinearSieve

theorem P9_AP_eq_divisible {N m : ℕ} (hm : m ∈ ninthProductSupport N) (q : ℕ) :
    (P9 N m).filter (fun c => Nat.ModEq q (m * c) N) =
      (P9 N m).filter (fun c => q ∣ N - m * c) := by
  apply filter_congr
  intro c hc
  exact Nat.modEq_iff_dvd' (P9_size hm hc).le

theorem P9_AP_empty_of_not_coprime {N m q : ℕ}
    (hm : m ∈ ninthProductSupport N) (hq : q.Coprime N) (hmq : ¬m.Coprime q) :
    (P9 N m).filter (fun c => Nat.ModEq q (m * c) N) = ∅ := by
  rw [P9_AP_eq_divisible hm q]
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hc, hd⟩ := mem_filter.mp hc
  have hgN : Nat.gcd m q ∣ N := by
    have hsub := (Nat.gcd_dvd_right m q).trans hd
    have hmul := (Nat.gcd_dvd_left m q).trans (dvd_mul_right m c)
    simpa only [Nat.sub_add_cancel (P9_size hm hc).le] using dvd_add hsub hmul
  have hg1 := Nat.dvd_gcd (Nat.gcd_dvd_right m q) hgN
  rw [hq.gcd_eq_one] at hg1
  exact hmq (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1))

theorem ninthSieve_remainder_identity {N q : ℕ} (hq : q.Coprime N) :
    ninthSieveDivisibleCount N q - X9 N / (Nat.totient q : ℝ) =
      ninthSieveAPResidual N q - ninthSieveMissingMass N q / (Nat.totient q : ℝ) := by
  unfold ninthSieveDivisibleCount X9 ninthSieveAPResidual ninthSieveMissingMass
  simp only [sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [← P9_AP_eq_divisible hm q]
  by_cases hmq : m.Coprime q
  · simp only [ite_eq_left hmq, ite_eq_right (not_not.mpr hmq), zero_div, sub_zero]
    rfl
  · rw [P9_AP_empty_of_not_coprime hm hq hmq]
    simp [hmq]

theorem B9_test (N : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range (N + 1), B9 N b * f b) =
      ∑ m ∈ ninthProductSupport N, ∑ c ∈ P9 N m, f (N - m * c) := by
  unfold B9
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hb : N - m * c ∈ range (N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [sum_eq_single (N - m * c)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · exact fun hn => (hn hb).elim

theorem ninthBoundingSieve_multSum (N : ℕ) (he : Even N) (Z : ℝ) (q : ℕ) :
    (ninthBoundingSieve N he Z).multSum q = ninthSieveDivisibleCount N q := by
  have h := B9_test N (fun b => if q ∣ b then 1 else 0)
  simpa only [BoundingSieve.multSum, ninthBoundingSieve, ninthSieveDivisibleCount,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero] using h

theorem ninthBoundingSieve_siftedSum (N : ℕ) (he : Even N) (Z : ℝ) :
    (ninthBoundingSieve N he Z).siftedSum = ninthSiftedCount N Z := by
  have h := B9_test N (fun b => if (ordinarySievePrimeProduct N Z).Coprime b then 1 else 0)
  simp only [BoundingSieve.siftedSum, ninthBoundingSieve, ninthSiftedCount,
    sifted_iff_product_coprime, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  convert h using 1
  apply sum_congr rfl
  intro b _
  by_cases hb : (ordinarySievePrimeProduct N Z).Coprime b
  · simp only [ite_eq_left hb, mul_one]
    exact ite_eq_left hb
  · simp only [ite_eq_right hb, mul_zero]
    exact ite_eq_right hb

theorem ninthBoundingSieve_nu {N q : ℕ} (he : Even N) (Z : ℝ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (ninthBoundingSieve N he Z).nu q = 1 / (Nat.totient q : ℝ) :=
  goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hq)

theorem ninthBoundingSieve_rem {N q : ℕ} (he : Even N) (Z : ℝ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (ninthBoundingSieve N he Z).rem q =
      ninthSieveAPResidual N q - ninthSieveMissingMass N q / (Nat.totient q : ℝ) := by
  rw [BoundingSieve.rem, ninthBoundingSieve_multSum, ninthBoundingSieve_nu he Z hq]
  change ninthSieveDivisibleCount N q - (1 / (Nat.totient q : ℝ)) * X9 N = _
  rw [one_div_mul_eq_div]
  exact ninthSieve_remainder_identity ((ordinarySievePrimeProduct_coprime N Z).of_dvd_left hq)

theorem ninthBoundingSieve_mainSum (N D : ℕ) (he : Even N) (Z : ℝ) :
    (ninthBoundingSieve N he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) =
        ordinaryRosserMainSum true N 1 D Z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  simp only [ninthBoundingSieve, one_mul]
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, one_mul, div_eq_mul_inv]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthUpperSieveFinite

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open MathlibNt.SieveTheory.LinearSieve

open MathlibNt.SieveTheory.SwitchingPrinciple

theorem ninthBoundingSieve_upperErrSum_le (N D : ℕ) (he : Even N) (Z : ℝ) :
    upperErrSum (ninthBoundingSieve N he Z) D
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) ≤
        ninthSieveR1 N D Z + ninthSieveR2 N D Z := by
  unfold upperErrSum ninthSieveR1 ninthSieveR2
  change (∑ q ∈ omega3SieveModuli N D Z, _) ≤ _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  rw [ninthBoundingSieve_rem he Z hd]
  have hmissing : 0 ≤ ninthSieveMissingMass N q / (Nat.totient q : ℝ) :=
    div_nonneg (ninthSieveMissingMass_nonneg N q) (Nat.cast_nonneg _)
  have habs :
      |ninthSieveAPResidual N q - ninthSieveMissingMass N q / (Nat.totient q : ℝ)| ≤
        |ninthSieveAPResidual N q| + ninthSieveMissingMass N q / (Nat.totient q : ℝ) := by
    simpa only [abs_of_nonneg hmissing] using
      abs_sub (ninthSieveAPResidual N q) (ninthSieveMissingMass N q / (Nat.totient q : ℝ))
  have hw : |upperRosserWeight (ordinarySievePrimeProduct N Z) D q| ≤
      (3 : ℝ) ^ q.primeFactors.card :=
    (abs_upperRosserWeight_le_one _ _ _).trans (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (3 : ℝ) ^ q.primeFactors.card *
        (|ninthSieveAPResidual N q| + ninthSieveMissingMass N q / (Nat.totient q : ℝ)) :=
      mul_le_mul hw habs (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem ninth_sifted_upper_finite {N D : ℕ} (he : Even N) (Z : ℝ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    ninthSiftedCount N Z ≤ X9 N * ordinaryRosserMainSum true N 1 D Z +
      ninthSieveR1 N D Z + ninthSieveR2 N D Z := by
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct N Z).primeFactors, p < D := by
    rw [ordinarySievePrimeProduct_primeFactors]
    intro p hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hZ
  have hcert := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree N Z)
    (ordinarySievePrimeProduct_pos N Z).ne' hD hprime
  have hfinite := siftedSum_le_mainSum_add_upperErrSum_upperRosser
    (S := ninthBoundingSieve N he Z) D hcert
  rw [ninthBoundingSieve_siftedSum] at hfinite
  change ninthSiftedCount N Z ≤ X9 N *
    (ninthBoundingSieve N he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) +
        upperErrSum (ninthBoundingSieve N he Z) D
          (upperRosserWeight (ordinarySievePrimeProduct N Z) D) at hfinite
  rw [ninthBoundingSieve_mainSum] at hfinite
  have herr := ninthBoundingSieve_upperErrSum_le N D he Z
  linarith

theorem T9_upper_finite {N D : ℕ} (hN : 512 ≤ N) (he : Even N) (Z : ℝ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
      X9 N * ordinaryRosserMainSum true N 1 D Z +
        ninthSieveR1 N D Z + ninthSieveR2 N D Z + ninthSmallOutputBudget Z := by
  have hcount := T9_card_le_sifted_add_small hN he Z
  have hsieve := ninth_sifted_upper_finite he Z hD hZ
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthUpperSieveSource

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open MathlibNt.SieveTheory.SingularSeries

theorem ninthSieveR1_source_bound (A : ℝ) {δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Z : ℝ,
      ninthSieveR1 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z ≤
        C * N / log (N : ℝ) ^ A := by
  simpa only [ninthSieveR1, ninthSieveAPResidual] using
    ninth_product_profile_balanced_distribution A hA hδ

theorem T9_upper_source_density {δ ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
        (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
          (8 / (1 - 2 * δ))) * wuSingularSeries N / log (N : ℝ)) * X9 N +
        ninthSieveR1 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by
  obtain ⟨T, _, hT⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN he
  have hN512 : 512 ≤ N := (le_max_right _ _).trans hN
  have hgeom := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  have hfinite := T9_upper_finite hN512 he (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
    hgeom.2.2.2.2.1 hgeom.2.2.2.2.2.1
  have hdensity := mul_le_mul_of_nonneg_left
    (hT N ((le_max_left _ _).trans hN) he) (X9_nonneg N)
  calc
    _ ≤ X9 N * ((((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
          (8 / (1 - 2 * δ))) * wuSingularSeries N / log (N : ℝ))) +
        ninthSieveR1 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by linarith
    _ = _ := by ring

theorem T9_upper_source_with_R1 (A : ℝ) {δ ρ : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
        (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
          (8 / (1 - 2 * δ))) * wuSingularSeries N / log (N : ℝ)) * X9 N +
        C * N / log (N : ℝ) ^ A +
        ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by
  obtain ⟨Td, hTd, hd⟩ := T9_upper_source_density hδ hδhi hρ
  obtain ⟨C, hC, Tr, _, hr⟩ := ninthSieveR1_source_bound A hA hδ
  refine ⟨C, hC, max Td Tr, hTd.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hfinite := hd N ((le_max_left _ _).trans hN) he
  have hR1 := hr N ((le_max_right _ _).trans hN) (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthErrorPaymentFinite

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem ninthProductSupport_rough {N m : ℕ} (hm : m ∈ ninthProductSupport N)
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) :
    ninthProfileW N ≤ (p : ℝ) := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨ha, hb, _, hwa, _, hab, _⟩ :=
    mem_lowerPairs_source.mp (mem_filter.mp ht).1
  rcases hp.dvd_mul.mp hpm with hpa | hpb
  · have h : p = t.1 := ((Nat.dvd_prime ha).mp hpa).resolve_left hp.ne_one
    simpa only [h] using hwa
  · have h : p = t.2 := ((Nat.dvd_prime hb).mp hpb).resolve_left hp.ne_one
    rw [h]
    exact hwa.trans (by exact_mod_cast hab.le)

theorem ninthProductSupport_le_N {N m : ℕ} (hN : 512 ≤ N)
    (hm : m ∈ ninthProductSupport N) : m ≤ N := by
  have h := (ninthProductSupport_balanced hN hm).2
  have hp : (N : ℝ) ^ (1 - ninthProfileK2) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
      (show 1 - ninthProfileK2 ≤ 1 by norm_num [ninthProfileK2])
  exact_mod_cast h.trans hp

theorem P9_card_le_div {N m : ℕ} (hm : m ∈ ninthProductSupport N) :
    ((P9 N m).card : ℝ) ≤ (N : ℝ) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast ninthProductSupport_pos hm
  have hsub : P9 N m ⊆ Icc 1 ⌊(N : ℝ) / m⌋₊ := by
    intro c hc
    have hs : (m : ℝ) * c ≤ N := by exact_mod_cast (P9_size hm hc).le
    have hcN : (c : ℝ) ≤ (N : ℝ) / m :=
      (le_div_iff₀ hmR).mpr (by simpa only [mul_comm] using hs)
    exact mem_Icc.mpr ⟨(P9_prime hc).one_lt.le, Nat.le_floor hcN⟩
  calc
    ((P9 N m).card : ℝ) ≤ ((Icc 1 ⌊(N : ℝ) / m⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ ≤ (N : ℝ) / m := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hmR.le)

theorem ninthSieveMissingMass_le {N q : ℕ} (hN : 512 ≤ N)
    (hq : 0 < q) (hqN : q ≤ N) :
    ninthSieveMissingMass N q ≤
      (N : ℝ) * ((1 + log N) * log N / (ninthProfileW N * log 2)) := by
  have hw : 0 < ninthProfileW N := rpow_pos_of_pos (by positivity) _
  have hr := omega3_rough_non_coprime_reciprocal_le N q (ninthProductSupport N)
    hw hq hqN
    (fun m hm => ⟨ninthProductSupport_pos hm, ninthProductSupport_le_N hN hm⟩)
    (fun m hm p hp hd => ninthProductSupport_rough hm hp hd)
  calc
    ninthSieveMissingMass N q ≤
        ∑ m ∈ (ninthProductSupport N).filter (fun m => ¬m.Coprime q), (N : ℝ) / m := by
      apply sum_le_sum
      intro m hm
      exact P9_card_le_div (mem_filter.mp hm).1
    _ = (N : ℝ) *
        ∑ m ∈ (ninthProductSupport N).filter (fun m => ¬m.Coprime q), 1 / (m : ℝ) := by
      rw [mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)

theorem ninthSieveR2_finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ D : ℕ, ∀ Z : ℝ,
      Z ≤ N → (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) →
      ninthSieveR2 N D Z ≤
        C * N * ((1 + log N) * log N ^ 4 / (ninthProfileW N * log 2)) := by
  obtain ⟨C, hC, hmass⟩ := omega3_sieve_euler_mass
  refine ⟨C, hC, ?_⟩
  intro N hN D Z hZ hqN
  have hnonneg : 0 ≤ (N : ℝ) *
      ((1 + log N) * log N / (ninthProfileW N * log 2)) := by
    have := log_natCast_nonneg N
    have hw : 0 < ninthProfileW N := rpow_pos_of_pos (by positivity) _
    positivity
  calc
    ninthSieveR2 N D Z ≤ ∑ q ∈ omega3SieveModuli N D Z,
        ((3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
          ((N : ℝ) * ((1 + log N) * log N / (ninthProfileW N * log 2))) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (ninthSieveMissingMass_le hN (omega3SieveModuli_properties hq).1 (hqN q hq))
        (by positivity)
    _ = (∑ q ∈ omega3SieveModuli N D Z,
        (3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
          ((N : ℝ) * ((1 + log N) * log N / (ninthProfileW N * log 2))) :=
      (sum_mul ..).symm
    _ ≤ (C * log N ^ 3) *
        ((N : ℝ) * ((1 + log N) * log N / (ninthProfileW N * log 2))) := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => by positivity)).trans (hmass N (by omega) Z hZ)
    _ = _ := by ring

theorem ninthSieveR2_source_finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ δ : ℝ,
      0 < δ → δ < 1 / 2 →
      ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      C * N * ((1 + log N) * log N ^ 4 / (ninthProfileW N * log 2)) := by
  obtain ⟨C, hC, hbound⟩ := ninthSieveR2_finite_bound
  refine ⟨C, hC, ?_⟩
  intro N hN δ hδ hδhi
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  apply hbound N hN _ _ hg.2.2.2.1
  intro q hq
  have hqD := (omega3SieveModuli_properties hq).2.2.2
  have hDN := hg.2.2.2.2.2.2.1
  omega

theorem ninthSmallOutputBudget_le {Z : ℝ} (hZ : 0 ≤ Z) :
    ninthSmallOutputBudget Z ≤ (1 / ninthProfileK2 ^ 2) * (Z + 1) := by
  unfold ninthSmallOutputBudget
  rw [max_eq_left hZ, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Nat.floor_le hZ]

theorem ninthSmallOutputBudget_source_le {N : ℕ} (hN : 512 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      (2 / ninthProfileK2 ^ 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hZ : sqrt ((N : ℝ) ^ (1 / 2 - δ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg N)]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_le hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  calc
    _ ≤ (1 / ninthProfileK2 ^ 2) *
        (sqrt ((N : ℝ) ^ (1 / 2 - δ)) + 1) :=
      ninthSmallOutputBudget_le (sqrt_nonneg _)
    _ ≤ (1 / ninthProfileK2 ^ 2) * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthErrorPaymentAsymptotic

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem ninth_power_log_error_budget (m : ℕ) {C α ε : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      C * N * log N ^ m / (N : ℝ) ^ α ≤ ε * N / log N ^ 2 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget (m + 2) (show 0 < C / ε by positivity) hα)
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN
  have hN512 : 512 ≤ N := (le_max_right _ _).trans hN
  have hlog : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ C * N * log N ^ m / ((C / ε) * log N ^ (m + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hT N ((le_max_left _ _).trans hN))
    _ = ε * N / log N ^ 2 := by
      rw [pow_add]
      field_simp

theorem ninthSieveR2_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ : ℝ,
      0 < δ → δ < 1 / 2 →
      ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤ ε * N / log N ^ 2 := by
  obtain ⟨C, hC, hfinite⟩ := ninthSieveR2_source_finite_bound
  obtain ⟨T1, hT1, hpay⟩ := ninth_power_log_error_budget 5
    (show 0 < 2 * C / log 2 by positivity)
    (show 0 < ninthProfileK2 by norm_num [ninthProfileK2]) hε
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hlogT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN δ hδ hδhi
  have hN1 : T1 ≤ N := (le_max_left _ _).trans hN
  have hlog1 := hlogT N ((le_max_right _ _).trans hN)
  have hN512 := hT1.trans hN1
  have hw : 0 < ninthProfileW N := rpow_pos_of_pos (by positivity) _
  calc
    _ ≤ C * N * ((1 + log N) * log N ^ 4 / (ninthProfileW N * log 2)) :=
      hfinite N hN512 δ hδ hδhi
    _ ≤ C * N * ((2 * log N) * log N ^ 4 / (ninthProfileW N * log 2)) := by
      gcongr
      linarith
    _ = (2 * C / log 2) * N * log N ^ 5 / (N : ℝ) ^ ninthProfileK2 := by
      unfold ninthProfileW
      ring
    _ ≤ _ := hpay N hN1

theorem ninthSmallOutput_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ : ℝ, 0 < δ →
      ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
        ε * N / log N ^ 2 := by
  have hk : 0 < ninthProfileK2 := by norm_num [ninthProfileK2]
  obtain ⟨T, hT, hpay⟩ := ninth_power_log_error_budget 0
    (show 0 < 2 / ninthProfileK2 ^ 2 by positivity)
    (show (0 : ℝ) < 3 / 4 by norm_num) hε
  refine ⟨T, hT, ?_⟩
  intro N hN δ hδ
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (2 / ninthProfileK2 ^ 2) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      ninthSmallOutputBudget_source_le (hT.trans hN) hδ
    _ = (2 / ninthProfileK2 ^ 2) * N * log N ^ (0 : ℕ) /
        (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num,
        rpow_sub hNR, rpow_one, pow_zero]
      ring
    _ ≤ _ := hpay N hN

theorem ninthR2_smallOutput_error_paid {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
          ε * N / log N ^ 2 := by
  obtain ⟨T1, hT1, hR2⟩ := ninthSieveR2_error_paid (show 0 < ε / 2 by positivity)
  obtain ⟨T2, _, hsmall⟩ := ninthSmallOutput_error_paid (show 0 < ε / 2 by positivity)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN
  have h1 := hR2 N ((le_max_left _ _).trans hN) δ hδ hδhi
  have h2 := hsmall N ((le_max_right _ _).trans hN) δ hδ
  calc
    _ ≤ ε / 2 * N / log N ^ 2 + ε / 2 * N / log N ^ 2 := add_le_add h1 h2
    _ = _ := by ring

theorem ninth_log_cube_error_budget {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      C * N / log N ^ (3 : ℕ) ≤ ε * N / log N ^ (2 : ℕ) := by
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (C / ε)))
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN
  have hlog : 0 < log (N : ℝ) :=
    (div_pos hC hε).trans_le (hT N ((le_max_left _ _).trans hN))
  have hCle : C ≤ ε * log N := by
    have h := (div_le_iff₀ hε).mp (hT N ((le_max_left _ _).trans hN))
    nlinarith
  calc
    C * N / log N ^ (3 : ℕ) ≤ (ε * log N) * N / log N ^ (3 : ℕ) := by
      gcongr
    _ = ε * N / log N ^ (2 : ℕ) := by field_simp

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthErrorPayment

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open MathlibNt.SieveTheory.SingularSeries

theorem T9_upper_source_error_paid {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
        (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
          (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) * X9 N +
        ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨C, hC, T1, hT1, hupper⟩ :=
    T9_upper_source_with_R1 3 (by norm_num) hδ hδhi hρ
  obtain ⟨T2, _, hR1pay⟩ := ninth_log_cube_error_budget hC (show 0 < ε / 2 by positivity)
  obtain ⟨T3, _, hother⟩ :=
    ninthR2_smallOutput_error_paid hδ hδhi (show 0 < ε / 2 by positivity)
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 T3).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 T3).trans ((le_max_right T1 _).trans hN)
  have hu := hupper N hN1 he
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at hu
  have h1 := hR1pay N hN2
  have h2 := hother N hN3
  have herr :
      C * N / log N ^ (3 : ℕ) +
        (ninthSieveR2 N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
          ninthSmallOutputBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ)))) ≤
        ε * N / log N ^ (2 : ℕ) := by
    calc
      _ ≤ ε / 2 * N / log N ^ 2 + ε / 2 * N / log N ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthMainMassIntegral

namespace Wu2008DoubleSieve

open Set Real MeasureTheory

open scoped Classical Topology Interval

noncomputable def ninthMainClip (t : ℝ) : ℝ := min t ninthProfileSigma

noncomputable def ninthMainTop (t : ℝ) : ℝ := (1 - ninthMainClip t) / 2

noncomputable def ninthMainKernel (t v : ℝ) : ℝ := 1 / (1 - ninthMainClip t - v)

noncomputable def ninthMainInner (t : ℝ) : ℝ :=
  ∫ v in ninthProfileSigma..ninthMainTop t, ninthMainKernel t v / v

noncomputable def J9 : ℝ :=
  ∫ t in ninthProfileK2..ninthProfileSigma,
    log ((1 - ninthProfileSigma - t) / ninthProfileSigma) / (t * (1 - t))

theorem ninthMain_parameters :
    (1 / 10 : ℝ) < ninthProfileK2 ∧ ninthProfileK2 < ninthProfileSigma ∧
      (1 / 10 : ℝ) < ninthProfileSigma ∧ ninthProfileSigma < 3 / 10 := by
  norm_num [ninthProfileK2, ninthProfileSigma, ninthProfileK1]

theorem ninthMainClip_bounds {t : ℝ} (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    1 / 10 ≤ ninthMainClip t ∧ ninthMainClip t ≤ ninthProfileSigma := by
  exact ⟨le_min ht.1 ninthMain_parameters.2.2.1.le, min_le_right _ _⟩

theorem ninthMainClip_lipschitz (x y : ℝ) :
    |ninthMainClip x - ninthMainClip y| ≤ |x - y| := by
  unfold ninthMainClip
  by_cases hx : x ≤ ninthProfileSigma <;> by_cases hy : y ≤ ninthProfileSigma
  · simp only [min_eq_left hx, min_eq_left hy, le_refl]
  · rw [min_eq_left hx, min_eq_right (le_of_not_ge hy)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right (le_of_not_ge hx), min_eq_left hy]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp only [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy),
      sub_self, abs_zero, abs_nonneg]

theorem ninthMainTop_bounds {t : ℝ} (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    ninthProfileSigma ≤ ninthMainTop t ∧ ninthMainTop t ∈ Icc (1 / 10 : ℝ) (1 / 2) := by
  have h := ninthMainClip_bounds ht
  have hs := ninthMain_parameters
  unfold ninthMainTop
  exact ⟨by linarith, by constructor <;> linarith⟩

theorem ninthMainKernel_den_pos {t v : ℝ}
    (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hv : v ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    1 / 5 ≤ 1 - ninthMainClip t - v := by
  have h := ninthMainClip_bounds ht
  have hs := ninthMain_parameters
  linarith [hv.2]

theorem ninthMainKernel_bound {t v : ℝ}
    (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hv : v ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    0 ≤ ninthMainKernel t v ∧ |ninthMainKernel t v| ≤ 5 := by
  have hd := ninthMainKernel_den_pos ht hv
  have hp : 0 ≤ ninthMainKernel t v := one_div_nonneg.mpr (by linarith)
  refine ⟨hp, ?_⟩
  rw [abs_of_nonneg hp]
  exact (div_le_iff₀ (by linarith : 0 < 1 - ninthMainClip t - v)).mpr (by linarith)

theorem ninthMain_inverse_lipschitz {d e : ℝ} (hd : 1 / 5 ≤ d) (he : 1 / 5 ≤ e) :
    |1 / d - 1 / e| ≤ 25 * |d - e| := by
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  have hde : 1 / 25 ≤ d * e := by nlinarith
  rw [div_sub_div _ _ hd0.ne' he0.ne']
  simp only [one_mul, mul_one, abs_div, abs_of_pos (mul_pos hd0 he0), abs_sub_comm e d]
  apply (div_le_iff₀ (mul_pos hd0 he0)).mpr
  nlinarith [abs_nonneg (d - e),
    mul_le_mul_of_nonneg_left hde (abs_nonneg (d - e))]

theorem ninthMainKernel_lipschitz_second {t x y : ℝ}
    (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hx : x ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hy : y ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    |ninthMainKernel t x - ninthMainKernel t y| ≤ 25 * |x - y| := by
  have h := ninthMain_inverse_lipschitz (ninthMainKernel_den_pos ht hx)
    (ninthMainKernel_den_pos ht hy)
  rw [show (1 - ninthMainClip t - x) - (1 - ninthMainClip t - y) = y - x by ring,
    abs_sub_comm y x] at h
  exact h

theorem ninthMainKernel_lipschitz_first {x y v : ℝ}
    (hx : x ∈ Icc (1 / 10 : ℝ) (1 / 2)) (hy : y ∈ Icc (1 / 10 : ℝ) (1 / 2))
    (hv : v ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    |ninthMainKernel x v - ninthMainKernel y v| ≤ 25 * |x - y| := by
  have h := ninthMain_inverse_lipschitz (ninthMainKernel_den_pos hx hv)
    (ninthMainKernel_den_pos hy hv)
  rw [show (1 - ninthMainClip x - v) - (1 - ninthMainClip y - v) =
    ninthMainClip y - ninthMainClip x by ring,
    abs_sub_comm (ninthMainClip y) (ninthMainClip x)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ninthMainClip_lipschitz x y) (by norm_num))

theorem ninthMainKernel_continuous {t : ℝ} (ht : t ∈ Icc (1 / 10 : ℝ) (1 / 2)) :
    ContinuousOn (ninthMainKernel t) (Icc (1 / 10 : ℝ) (1 / 2)) :=
  primeOrdered_continuous_of_lipschitz (fun _ hx _ hy => ninthMainKernel_lipschitz_second ht hx hy)

theorem ninthMainInner_regular :
    (∀ t ∈ Icc (1 / 10 : ℝ) (1 / 2), |ninthMainInner t| ≤ 20) ∧
    (∀ x ∈ Icc (1 / 10 : ℝ) (1 / 2), ∀ y ∈ Icc (1 / 10 : ℝ) (1 / 2),
      |ninthMainInner x - ninthMainInner y| ≤ 125 * |x - y|) := by
  have hs : ninthProfileSigma ∈ Icc (1 / 10 : ℝ) (1 / 2) := by
    have h := ninthMain_parameters
    constructor <;> linarith
  constructor
  · intro t ht
    simpa only [ninthMainInner, show (4 : ℝ) * 5 = 20 by norm_num] using
      primeOrdered_integral_norm_le_four hs (ninthMainTop_bounds ht).2 (by norm_num)
        (fun v hv => (ninthMainKernel_bound ht hv).2)
  · intro x hx y hy
    have h1 := primeOrdered_integral_sub_bound
      (ninthMainKernel_continuous hx) (ninthMainKernel_continuous hy)
      hs (ninthMainTop_bounds hx).2 (by positivity : 0 ≤ 25 * |x - y|)
      (fun v hv => ninthMainKernel_lipschitz_first hx hy hv)
    have h2 := primeOrdered_integral_norm_le (ninthMainTop_bounds hy).2
      (ninthMainTop_bounds hx).2 (fun v hv => (ninthMainKernel_bound hy hv).2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (primeOrdered_integrable (ninthMainKernel_continuous hy) hs (ninthMainTop_bounds hy).2)
      (primeOrdered_integrable (ninthMainKernel_continuous hy)
        (ninthMainTop_bounds hy).2 (ninthMainTop_bounds hx).2)
    have htop : |ninthMainTop x - ninthMainTop y| ≤ |x - y| / 2 := by
      unfold ninthMainTop
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [show (1 - ninthMainClip x) - (1 - ninthMainClip y) =
        ninthMainClip y - ninthMainClip x by ring, abs_sub_comm]
      exact div_le_div_of_nonneg_right (ninthMainClip_lipschitz x y) (by norm_num)
    have htri := abs_sub_le
      (∫ v in ninthProfileSigma..ninthMainTop x, ninthMainKernel x v / v)
      (∫ v in ninthProfileSigma..ninthMainTop x, ninthMainKernel y v / v)
      (∫ v in ninthProfileSigma..ninthMainTop y, ninthMainKernel y v / v)
    have heq :
        (∫ v in ninthProfileSigma..ninthMainTop x, ninthMainKernel y v / v) -
        (∫ v in ninthProfileSigma..ninthMainTop y, ninthMainKernel y v / v) =
        ∫ v in ninthMainTop y..ninthMainTop x, ninthMainKernel y v / v := by linarith
    rw [heq] at htri
    change |ninthMainInner x - ninthMainInner y| ≤ _
    dsimp only [ninthMainInner]
    nlinarith

theorem ninthMainInner_continuous :
    ContinuousOn ninthMainInner (Icc (1 / 10 : ℝ) (1 / 2)) :=
  primeOrdered_continuous_of_lipschitz ninthMainInner_regular.2

theorem ninthMainInner_eq {t : ℝ} (ht : t ∈ Icc ninthProfileK2 ninthProfileSigma) :
    ninthMainInner t =
      log ((1 - ninthProfileSigma - t) / ninthProfileSigma) / (1 - t) := by
  have hp := ninthMain_parameters
  have htmem : t ∈ Icc (1 / 10 : ℝ) (1 / 2) := by constructor <;> linarith [ht.1, ht.2]
  have hs0 : 0 < ninthProfileSigma := by linarith
  have ht0 : 0 < 1 - t := by linarith [ht.2]
  have htop : ninthMainTop t = (1 - t) / 2 := by simp only [ninthMainTop, ninthMainClip, min_eq_left ht.2]
  have hlow : ninthProfileSigma ≤ (1 - t) / 2 := by linarith [ht.2]
  have hden : 0 < 1 - t - ninthProfileSigma := by linarith [ht.2]
  have hd : ∀ v ∈ uIcc ninthProfileSigma ((1 - t) / 2),
      HasDerivAt (fun v => (log v - log (1 - t - v)) / (1 - t))
        (1 / (1 - t - v) / v) v := by
    intro v hv
    rw [uIcc_of_le hlow] at hv
    have hv0 : 0 < v := hs0.trans_le hv.1
    have hvd : 0 < 1 - t - v := by linarith [hv.2]
    have h := ((hasDerivAt_log hv0.ne').sub
      (((hasDerivAt_const v (1 - t)).sub (hasDerivAt_id v)).log hvd.ne')).div_const (1 - t)
    dsimp only [Pi.sub_apply, id_eq] at h
    convert h using 1
    field_simp; ring
  have hi : IntervalIntegrable (fun v => 1 / (1 - t - v) / v) volume
      ninthProfileSigma ((1 - t) / 2) := by
    have h := primeOrdered_integrable (ninthMainKernel_continuous htmem)
      (show ninthProfileSigma ∈ Icc (1 / 10 : ℝ) (1 / 2) by constructor <;> linarith)
      (ninthMainTop_bounds htmem).2
    simpa only [ninthMainKernel, ninthMainClip, min_eq_left ht.2, htop] using h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  unfold ninthMainInner
  simp only [ninthMainKernel, ninthMainClip, min_eq_left ht.2, htop]
  rw [he, show 1 - t - (1 - t) / 2 = (1 - t) / 2 by ring, sub_self, zero_div, zero_sub]
  rw [log_div (by linarith : 1 - ninthProfileSigma - t ≠ 0) hs0.ne']
  rw [show 1 - t - ninthProfileSigma = 1 - ninthProfileSigma - t by ring]
  ring

theorem J9_integrable :
    IntervalIntegrable
      (fun t => log ((1 - ninthProfileSigma - t) / ninthProfileSigma) / (t * (1 - t)))
      volume ninthProfileK2 ninthProfileSigma := by
  have hp := ninthMain_parameters
  have h := primeOrdered_integrable ninthMainInner_continuous
    (show ninthProfileK2 ∈ Icc (1 / 10 : ℝ) (1 / 2) by constructor <;> linarith)
    (show ninthProfileSigma ∈ Icc (1 / 10 : ℝ) (1 / 2) by constructor <;> linarith)
  apply h.congr
  intro t ht
  have ht := uIoc_subset_uIcc ht
  rw [uIcc_of_le hp.2.1.le] at ht
  dsimp only
  rw [ninthMainInner_eq ht]
  rw [div_div, mul_comm (1 - t) t]

theorem J9_eq_iterated :
    J9 = ∫ t in ninthProfileK2..ninthProfileSigma, ninthMainInner t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ninthMain_parameters.2.1.le] at ht
  dsimp only
  rw [ninthMainInner_eq ht]
  rw [div_div, mul_comm (1 - t) t]

theorem J9_nonneg : 0 ≤ J9 := by
  apply intervalIntegral.integral_nonneg ninthMain_parameters.2.1.le
  intro t ht
  have hp := ninthMain_parameters
  have hs : 0 < ninthProfileSigma := by linarith
  have hratio : 1 ≤ (1 - ninthProfileSigma - t) / ninthProfileSigma := by
    apply (le_div_iff₀ hs).mpr
    linarith [ht.2]
  exact div_nonneg (log_nonneg hratio) (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2]))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthMainMassQuadrature

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def ninthMainCoordinate (N p : ℕ) : ℝ := log p / log N

noncomputable def ninthMainPairSum (N : ℕ) : ℝ :=
  ∑ t ∈ ninthPairs N (ninthProfileW N) (ninthProfileU N),
    ninthMainKernel (ninthMainCoordinate N t.1) (ninthMainCoordinate N t.2) /
      ((t.1 : ℝ) * t.2)

noncomputable def ninthMainNestedSum (N : ℕ) : ℝ :=
  primeOrderedClosedSum N ninthProfileK2 ninthProfileSigma (fun t =>
    primeOrderedClosedSum N ninthProfileSigma (ninthMainTop t) (ninthMainKernel t))

theorem ninthMain_coordinate_mem {N p : ℕ} {A B : ℝ} (hN : 1 < N)
    (hp : p ∈ primesIcc ((N : ℝ) ^ A) ((N : ℝ) ^ B)) :
    ninthMainCoordinate N p ∈ Set.Icc A B := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hpp, hlo, hhi⟩ := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) B)).mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hl := log_le_log (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) A) hlo
  have hu := log_le_log hp0 hhi
  rw [log_rpow (by linarith : (0 : ℝ) < N)] at hl hu
  exact ⟨(le_div_iff₀ (log_pos hNR)).mpr hl, (div_le_iff₀ (log_pos hNR)).mpr hu⟩

theorem ninthMain_pair_mem {N : ℕ} (hN : 1 < N) {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N (ninthProfileW N) (ninthProfileU N)) :
    t.1 ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma) ∧
      t.2 ∈ primesIcc ((N : ℝ) ^ ninthProfileSigma)
        ((N : ℝ) ^ ninthMainTop (ninthMainCoordinate N t.1)) := by
  obtain ⟨hpair, hau⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, _, hwa, hub, _, hsize⟩ := mem_lowerPairs_source.mp hpair
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ha0 : (0 : ℝ) < t.1 := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < t.2 := by exact_mod_cast hb.pos
  have hpa : t.1 ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma) :=
    (mem_primesIcc (rpow_nonneg hN0.le _)).mpr ⟨ha, hwa, hau.le⟩
  have hcoord := ninthMain_coordinate_mem hN hpa
  refine ⟨hpa, (mem_primesIcc (rpow_nonneg hN0.le _)).mpr ⟨hb, hub, ?_⟩⟩
  have hsq : (t.1 : ℝ) * t.2 ^ 2 < N := by
    exact_mod_cast (lower_pair_size_iff ha.pos).mpr hsize
  have hlog := log_lt_log (mul_pos ha0 (sq_pos_of_pos hb0)) hsq
  rw [log_mul ha0.ne' (sq_pos_of_pos hb0).ne', log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  apply (log_le_log_iff hb0 (rpow_pos_of_pos hN0 _)).mp
  rw [log_rpow hN0, ninthMainTop, ninthMainClip, min_eq_left hcoord.2]
  unfold ninthMainCoordinate
  have hL : log (N : ℝ) ≠ 0 := (log_pos hNR).ne'
  field_simp
  linarith

theorem ninthMainPairSum_le_nested {N : ℕ} (hN : 1 < N) :
    ninthMainPairSum N ≤ ninthMainNestedSum N := by
  let A := primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma)
  let B := fun a => primesIcc ((N : ℝ) ^ ninthProfileSigma)
    ((N : ℝ) ^ ninthMainTop (ninthMainCoordinate N a))
  let S := ninthPairs N (ninthProfileW N) (ninthProfileU N)
  let i := fun t : ℕ × ℕ => (⟨t.1, t.2⟩ : Sigma (fun _ : ℕ => ℕ))
  let f := fun x : Sigma (fun _ : ℕ => ℕ) =>
    ninthMainKernel (ninthMainCoordinate N x.1) (ninthMainCoordinate N x.2) /
      ((x.1 : ℝ) * x.2)
  have hinj : Set.InjOn i S := by
    intro x _ y _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h)
  have hsub : S.image i ⊆ A.sigma B := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact mem_sigma.mpr (ninthMain_pair_mem hN ht)
  have hpos : ∀ x ∈ A.sigma B, 0 ≤ f x := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_sigma.mp hx
    have hca := ninthMain_coordinate_mem hN ha
    have hp := ninthMain_parameters
    have hca' : ninthMainCoordinate N x.1 ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := by
      constructor <;> linarith [hca.1, hca.2]
    have hcb := ninthMain_coordinate_mem hN hb
    have htop := ninthMainTop_bounds hca'
    have hcb' : ninthMainCoordinate N x.2 ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := by
      constructor <;> linarith [hcb.1, hcb.2, htop.2.2]
    exact div_nonneg (ninthMainKernel_bound hca' hcb').1 (by positivity)
  calc
    ninthMainPairSum N = ∑ x ∈ S.image i, f x := by rw [sum_image hinj]; rfl
    _ ≤ ∑ x ∈ A.sigma B, f x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hpos x hx)
    _ = ninthMainNestedSum N := by
      rw [sum_sigma]
      unfold ninthMainNestedSum primeOrderedClosedSum
      apply sum_congr rfl
      intro a _
      rw [sum_div]
      apply sum_congr rfl
      intro b _
      dsimp only [f, ninthMainCoordinate]
      rw [div_div, mul_comm (b : ℝ) (a : ℝ)]

theorem ninthMainNestedSum_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ninthMainNestedSum N ≤ J9 + ε := by
  let η := ε / 6
  have hη : 0 < η := by dsimp [η]; positivity
  have hp := ninthMain_parameters
  have hA : 1 / 10 ≤ ninthProfileK2 := hp.1.le
  have hAB : ninthProfileK2 ≤ ninthProfileSigma := hp.2.1.le
  have hB : ninthProfileSigma ≤ 1 / 2 := by linarith
  have hs : ninthProfileSigma ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := ⟨hp.2.2.1.le, hB⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually
      (primeOrdered_weighted_uniform 5 25 η (by norm_num) (by norm_num) hη),
    tendsto_natCast_atTop_atTop.eventually
      (primeOrdered_weighted_uniform 20 125 η (by norm_num) (by norm_num) hη),
    tendsto_natCast_atTop_atTop.eventually (primeOrdered_reciprocal_uniform 1 (by norm_num))]
    with N hN hinner houter hrec
  have hmass : (∑ a ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma),
      1 / (a : ℝ)) ≤ 5 := by
    have h := (abs_lt.mp (hrec _ _ hA hAB hB)).2
    have hi := (primeOrdered_exponent_density_bounds hA hAB hB).2
    linarith
  have hreplace :
      ninthMainNestedSum N ≤
        primeOrderedClosedSum N ninthProfileK2 ninthProfileSigma ninthMainInner + 5 * η := by
    have hsum :
        ninthMainNestedSum N ≤
          ∑ a ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma),
            (ninthMainInner (ninthMainCoordinate N a) + η) / a := by
      unfold ninthMainNestedSum
      rw [primeOrderedClosedSum]
      apply sum_le_sum
      intro a ha
      have hc := ninthMain_coordinate_mem (by omega) ha
      have hc' : ninthMainCoordinate N a ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := by
        constructor <;> linarith [hc.1, hc.2]
      have ht := ninthMainTop_bounds hc'
      have hq := hinner (ninthMainKernel (ninthMainCoordinate N a))
        ninthProfileSigma (ninthMainTop (ninthMainCoordinate N a))
        (ninthMainKernel_continuous hc')
        (fun v hv => (ninthMainKernel_bound hc' hv).2)
        (fun x hx y hy => ninthMainKernel_lipschitz_second hc' hx hy)
        hs.1 ht.1 ht.2.2
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg a)
      have hh := (abs_lt.mp hq).2
      change _ - ninthMainInner (ninthMainCoordinate N a) < η at hh
      dsimp only [ninthMainCoordinate] at hh ⊢
      linarith
    have he :
        (∑ a ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma),
          (ninthMainInner (ninthMainCoordinate N a) + η) / a) =
          primeOrderedClosedSum N ninthProfileK2 ninthProfileSigma ninthMainInner +
            η * ∑ a ∈ primesIcc ((N : ℝ) ^ ninthProfileK2) ((N : ℝ) ^ ninthProfileSigma),
              1 / (a : ℝ) := by
      simp only [add_div, sum_add_distrib, mul_sum, mul_one_div, primeOrderedClosedSum,
        ninthMainCoordinate]
    rw [he] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hmass hη.le]
  have ho := houter ninthMainInner ninthProfileK2 ninthProfileSigma
    ninthMainInner_continuous ninthMainInner_regular.1 ninthMainInner_regular.2 hA hAB hB
  rw [← J9_eq_iterated] at ho
  have ho' := (abs_lt.mp ho).2
  dsimp only [η] at *
  linarith

theorem ninthMainPairSum_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ninthMainPairSum N ≤ J9 + ε := by
  filter_upwards [ninthMainNestedSum_eventually_le hε, eventually_ge_atTop (2 : ℕ)]
    with N h hN
  exact (ninthMainPairSum_le_nested (by omega)).trans h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthMainMassPNT

namespace Wu2008DoubleSieve

open Finset Set Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

theorem P9_card_le_primePi {N m : ℕ} (hm : m ∈ ninthProductSupport N) :
    ((P9 N m).card : ℝ) ≤ primePi ((N : ℝ) / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast ninthProductSupport_pos hm
  have hsub : P9 N m ⊆ (Finset.Icc 0 ⌊(N : ℝ) / m⌋₊).filter Nat.Prime := by
    intro c hc
    have hs : (m : ℝ) * c ≤ N := by exact_mod_cast (P9_size hm hc).le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor
      ((le_div_iff₀ hm0).mpr (by simpa only [mul_comm] using hs))⟩, P9_prime hc⟩
  calc
    _ ≤ (((Finset.Icc 0 ⌊(N : ℝ) / m⌋₊).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = _ := by
      rw [primePi_eq_sum_indicator]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem ninthMain_prefix_lower {N m : ℕ} (hN : 512 ≤ N)
    (hm : m ∈ ninthProductSupport N) :
    ninthProfileW N ≤ (N : ℝ) / m := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast ninthProductSupport_pos hm
  apply (le_div_iff₀ hm0).mpr
  have hprod : ninthProfileW N * (N : ℝ) ^ (1 - ninthProfileK2) = N := by
    unfold ninthProfileW
    rw [← rpow_add hN0, add_sub_cancel, rpow_one]
  calc
    ninthProfileW N * m ≤ ninthProfileW N * (N : ℝ) ^ (1 - ninthProfileK2) :=
      mul_le_mul_of_nonneg_left (ninthProductSupport_balanced hN hm).2 (by
        exact rpow_nonneg hN0.le _)
    _ = N := hprod

theorem P9_sharp_prefix_uniform {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ m ∈ ninthProductSupport N,
      ((P9 N m).card : ℝ) ≤ (1 + τ) * ((N : ℝ) / m / log ((N : ℝ) / m)) := by
  have hk : 0 < ninthProfileK2 := by norm_num [ninthProfileK2]
  have hwTop : Tendsto ninthProfileW atTop atTop :=
    (tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (512 : ℕ),
    hwTop.eventually (eventually_ge_atTop primeErrorStart),
    (tendsto_primeErrorEnvelope.comp hwTop).eventually (gt_mem_nhds hτ)]
    with N hN hstart henv
  intro m hm
  have hx := ninthMain_prefix_lower hN hm
  have hx2 := (ninth_fixed_cutoffs_ge hN).1.trans hx
  have hx0 : 0 < (N : ℝ) / m := by linarith
  have hlog : 0 < log ((N : ℝ) / m) := log_pos (by linarith)
  have hpnt := primePi_error_le hstart hx
  have he := (le_abs_self _).trans hpnt
  have herr := mul_le_mul_of_nonneg_right henv.le (div_nonneg hx0.le hlog.le)
  have hprefix := P9_card_le_primePi hm
  dsimp only [Function.comp_apply] at herr
  nlinarith

theorem X9_eq_pair_profiles (N : ℕ) :
    X9 N = ∑ t ∈ ninthPairs N (ninthProfileW N) (ninthProfileU N),
      ((P9 N (ninthPairProduct t)).card : ℝ) := by
  unfold X9 ninthProductSupport M9
  rw [sum_image (ninthPairProduct_injOn N (ninthProfileW N) (ninthProfileU N))]

theorem ninthMain_pair_prefix_normalization {N : ℕ} (hN : 512 ≤ N) {t : ℕ × ℕ}
    (ht : t ∈ ninthPairs N (ninthProfileW N) (ninthProfileU N)) :
    (N : ℝ) / ninthPairProduct t / log ((N : ℝ) / ninthPairProduct t) =
      ((N : ℝ) / log N) *
        (ninthMainKernel (ninthMainCoordinate N t.1) (ninthMainCoordinate N t.2) /
          ((t.1 : ℝ) * t.2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨ha, hb, _⟩ := mem_lowerPairs_source.mp (mem_filter.mp ht).1
  have ha0 : (0 : ℝ) < t.1 := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < t.2 := by exact_mod_cast hb.pos
  obtain ⟨hpa, hpb⟩ := ninthMain_pair_mem (by omega) ht
  have hca := ninthMain_coordinate_mem (by omega) hpa
  have hp := ninthMain_parameters
  have hca' : ninthMainCoordinate N t.1 ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := by
    constructor <;> linarith [hca.1, hca.2]
  have hcb := ninthMain_coordinate_mem (by omega) hpb
  have htop := ninthMainTop_bounds hca'
  have hcb' : ninthMainCoordinate N t.2 ∈ Set.Icc (1 / 10 : ℝ) (1 / 2) := by
    constructor <;> linarith [hcb.1, hcb.2, htop.2.2]
  have hd := ninthMainKernel_den_pos hca' hcb'
  rw [ninthMainClip, min_eq_left hca.2] at hd
  have hd0 : 0 < 1 - ninthMainCoordinate N t.1 - ninthMainCoordinate N t.2 := by linarith
  have he : log ((N : ℝ) / ninthPairProduct t) =
      log N * (1 - ninthMainCoordinate N t.1 - ninthMainCoordinate N t.2) := by
    simp only [ninthPairProduct, Nat.cast_mul]
    rw [log_div hN0.ne' (mul_pos ha0 hb0).ne', log_mul ha0.ne' hb0.ne']
    unfold ninthMainCoordinate
    field_simp
    ring
  rw [he, ninthMainKernel, ninthMainClip, min_eq_left hca.2]
  simp only [ninthPairProduct, Nat.cast_mul]
  field_simp

theorem X9_sharp_pair_bound {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop,
      X9 N ≤ (1 + τ) * ((N : ℝ) / log N) * ninthMainPairSum N := by
  filter_upwards [P9_sharp_prefix_uniform hτ, eventually_ge_atTop (512 : ℕ)]
    with N hpnt hN
  rw [X9_eq_pair_profiles]
  calc
    _ ≤ ∑ t ∈ ninthPairs N (ninthProfileW N) (ninthProfileU N),
        (1 + τ) * ((N : ℝ) / log N) *
          (ninthMainKernel (ninthMainCoordinate N t.1) (ninthMainCoordinate N t.2) /
            ((t.1 : ℝ) * t.2)) := by
      apply sum_le_sum
      intro t ht
      have h := hpnt (ninthPairProduct t) (mem_image.mpr ⟨t, ht, rfl⟩)
      rw [ninthMain_pair_prefix_normalization hN ht] at h
      simpa only [mul_assoc] using h
    _ = _ := by rw [← mul_sum]; rfl

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPrimePrefixAsymptotics

namespace Wu2008DoubleSieve

open Finset Set Filter Real LiLiuPrereqBuchstab

open scoped Classical Topology

theorem secondFunctional_primePrefix_card {z : ℝ} (hz : 0 ≤ z) :
    ((primesIcc 0 z).card : ℝ) = primePi z := by
  have hs : primesIcc 0 z = (Finset.Icc 0 ⌊z⌋₊).filter Nat.Prime := by
    ext p
    simp [mem_primesIcc hz, Nat.le_floor_iff hz, and_comm]
  rw [hs, primePi_eq_sum_indicator]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem secondFunctional_primePrefix_eventually (a : ℝ) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℝ, R ^ a ≤ z →
      |((primesIcc 0 z).card : ℝ) - z / log z| ≤ ε * (z / log z) := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop primeErrorStart),
    (tendsto_primeErrorEnvelope.comp (tendsto_rpow_atTop ha)).eventually
      (gt_mem_nhds hε)] with R hs he
  intro z hz
  have hz1 : 1 < z := by linarith [primeErrorStart_spec.1]
  rw [secondFunctional_primePrefix_card (by linarith)]
  exact (primePi_error_le hs hz).trans
    (mul_le_mul_of_nonneg_right he.le (div_nonneg (by linarith) (log_pos hz1).le))

theorem secondFunctional_primePrefix_threshold (a : ℝ) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 1 < R0 ∧ ∀ R : ℝ, R0 ≤ R → ∀ z : ℝ, R ^ a ≤ z →
      |((primesIcc 0 z).card : ℝ) - z / log z| ≤ ε * (z / log z) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (secondFunctional_primePrefix_eventually a ha ε hε)
  refine ⟨max T 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro R hR
  exact hT R ((le_max_left _ _).trans hR)

theorem secondFunctional_primePrefix_power_threshold (a : ℝ) (ha : 0 < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R0 : ℝ, 1 < R0 ∧ ∀ R : ℝ, R0 ≤ R → ∀ t : ℝ, a ≤ t →
      |((primesIcc 0 (R ^ t)).card : ℝ) - R ^ t / (t * log R)| ≤
        ε * (R ^ t / (t * log R)) := by
  obtain ⟨T,hT1,hT⟩ := secondFunctional_primePrefix_threshold a ha ε hε
  refine ⟨T,hT1,?_⟩
  intro R hR t ht
  have hR1 : 1 < R := hT1.trans_le hR
  have hp := hT R hR (R ^ t) (rpow_le_rpow_of_exponent_le hR1.le ht)
  simpa only [log_rpow (show 0 < R by linarith)] using hp

end Wu2008DoubleSieve

end

section

-- Source: SecondFunctionalUnitPrimeFibreFinite

open scoped BigOperators Classical

namespace SecondFunctionalUnitPrimeFibre

open Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset

noncomputable def fibre (q Z : ℝ) : Finset ℕ :=
  (primesIcc 0 Z).filter (fun p => q < (p : ℝ))

theorem mem_fibre {q Z : ℝ} (hZ : 0 ≤ Z) {p : ℕ} :
    p ∈ fibre q Z ↔ p.Prime ∧ q < (p : ℝ) ∧ (p : ℝ) ≤ Z := by
  simp only [fibre, mem_filter, mem_primesIcc hZ]
  constructor
  · rintro ⟨⟨hp, _, hz⟩, hq⟩; exact ⟨hp, hq, hz⟩
  · rintro ⟨hp, hq, hz⟩; exact ⟨⟨hp, Nat.cast_nonneg _, hz⟩, hq⟩

theorem fibre_empty {q Z : ℝ} (hZ : 0 ≤ Z) (h : Z ≤ q) : fibre q Z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hm := (mem_fibre hZ).mp hp
  exact (not_lt_of_ge (hm.2.2.trans h)) hm.2.1

theorem prefix_subset {A Z : ℝ} (hA : 0 ≤ A) (hAZ : A ≤ Z) :
    primesIcc 0 A ⊆ primesIcc 0 Z := by
  intro p hp
  have hm := (mem_primesIcc hA).mp hp
  exact (mem_primesIcc (hA.trans hAZ)).mpr ⟨hm.1, hm.2.1, hm.2.2.trans hAZ⟩

theorem fibre_eq_sdiff {q Z : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) :
    fibre q Z = primesIcc 0 Z \ primesIcc 0 (min Z q) := by
  ext p
  simp only [mem_fibre hZ, mem_sdiff, mem_primesIcc hZ,
    mem_primesIcc (le_min hZ hq), le_min_iff]
  constructor
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hp, Nat.cast_nonneg _, hu⟩, fun h => (not_le_of_gt hl) h.2.2.2⟩
  · rintro ⟨⟨hp, _, hu⟩, hn⟩
    refine ⟨hp, ?_, hu⟩
    by_contra hl
    exact hn ⟨hp, Nat.cast_nonneg _, hu, le_of_not_gt hl⟩

theorem fibre_card {q Z : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) :
    ((fibre q Z).card : ℝ) = primePi Z - primePi (min Z q) := by
  rw [fibre_eq_sdiff hq hZ, card_sdiff_of_subset (prefix_subset (le_min hZ hq) (min_le_left _ _)),
    Nat.cast_sub (card_le_card (prefix_subset (le_min hZ hq) (min_le_left _ _))),
    secondFunctional_primePrefix_card hZ, secondFunctional_primePrefix_card (le_min hZ hq)]

noncomputable def physical (B X q H : ℝ) : Finset ℕ :=
  (primesIcc 0 H).filter (fun p => q < (p : ℝ) ∧ B * (p : ℝ) ≤ X)

theorem physical_eq {B X q H : ℝ} (hB : 0 < B) (hX : 0 ≤ X) (hH : 0 ≤ H) :
    physical B X q H = fibre q (min (X / B) H) := by
  ext p
  simp only [physical, mem_filter, mem_primesIcc hH,
    mem_fibre (le_min (div_nonneg hX hB.le) hH), le_min_iff]
  constructor
  · rintro ⟨⟨hp, _, hh⟩, hq, hx⟩
    exact ⟨hp, hq, (le_div_iff₀ hB).mpr (by simpa [mul_comm] using hx), hh⟩
  · rintro ⟨hp, hq, hx, hh⟩
    exact ⟨⟨hp, Nat.cast_nonneg _, hh⟩, hq,
      by simpa [mul_comm] using (le_div_iff₀ hB).mp hx⟩

noncomputable def count (R v ell b : ℝ) : ℝ :=
  ((fibre (R ^ ell) (R ^ (min v b))).card : ℝ)

noncomputable def weight (R v ell b : ℝ) : ℝ := log R * R ^ (-v) * count R v ell b

theorem count_nonneg (R v ell b : ℝ) : 0 ≤ count R v ell b := Nat.cast_nonneg _

theorem count_empty {R v ell b : ℝ} (hR : 1 < R) (hv : v ≤ ell) :
    count R v ell b = 0 := by
  unfold count
  rw [fibre_empty (rpow_nonneg (by linarith : 0 ≤ R) _) (rpow_le_rpow_of_exponent_le hR.le ((min_le_left _ _).trans hv))]
  simp

theorem weight_empty {R v ell b : ℝ} (hR : 1 < R) (hv : v ≤ ell) :
    weight R v ell b = 0 := by rw [weight, count_empty hR hv, mul_zero]

theorem count_feasible {R v ell b : ℝ} (hR : 1 < R) (hv : ell ≤ v) (hb : ell ≤ b) :
    count R v ell b = primePi (R ^ (min v b)) - primePi (R ^ ell) := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR.le
  rw [count, fibre_card (rpow_nonneg hR0 _) (rpow_nonneg hR0 _),
    min_eq_right (rpow_le_rpow_of_exponent_le hR.le (le_min hv hb))]

theorem rpow_min {R v b : ℝ} (hR : 1 < R) :
    R ^ min v b = min (R ^ v) (R ^ b) := by
  rcases le_total v b with h | h
  · rw [min_eq_left h, min_eq_left (rpow_le_rpow_of_exponent_le hR.le h)]
  · rw [min_eq_right h, min_eq_right (rpow_le_rpow_of_exponent_le hR.le h)]

end SecondFunctionalUnitPrimeFibre

end

section

-- Source: SecondFunctionalUnitPrimeFibreScalar

open scoped BigOperators Classical

namespace SecondFunctionalUnitPrimeFibre

open Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset

theorem scaled_main {R : ℝ} (hR : 1 < R) (t v : ℝ) :
    (log R * R ^ (-v)) * (R ^ t / (t * log R)) = R ^ (t-v) / t := by
  have hR0 : 0 < R := by linarith
  rw [sub_eq_add_neg, rpow_add hR0]
  field_simp [ne_of_gt (log_pos hR)]

theorem scaled_prefix_threshold (a tau : ℝ) (ha : 0 < a) (ht : 0 < tau) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ t v : ℝ, a ≤ t →
      |log R * R ^ (-v) * primePi (R ^ t) - R ^ (t-v) / t| ≤
        tau * (R ^ (t-v) / t) := by
  obtain ⟨T,hT,h⟩ := secondFunctional_primePrefix_power_threshold a ha tau ht
  refine ⟨T,hT,?_⟩
  intro R hRT t v hat
  have hR := hT.trans_le hRT
  have hR0 : 0 ≤ R := by linarith
  have he := h R hRT t hat
  rw [secondFunctional_primePrefix_card (rpow_nonneg hR0 _)] at he
  have hs : 0 ≤ log R * R ^ (-v) := mul_nonneg (log_pos hR).le (rpow_nonneg hR0 _)
  have hh := mul_le_mul_of_nonneg_left he hs
  rw [← abs_of_nonneg hs, ← abs_mul] at hh
  rw [abs_of_nonneg hs] at hh
  have hh' : |log R * R ^ (-v) * primePi (R ^ t) -
      (log R * R ^ (-v)) * (R ^ t / (t * log R))| ≤
      tau * ((log R * R ^ (-v)) * (R ^ t / (t * log R))) := by
    simpa only [mul_sub, mul_assoc, mul_left_comm] using hh
  simpa only [scaled_main hR] using hh'

theorem weight_nonneg {R : ℝ} (hR : 1 < R) (v ell b : ℝ) :
    0 ≤ weight R v ell b := by
  exact mul_nonneg (mul_nonneg (log_pos hR).le (rpow_nonneg (by linarith) _))
    (count_nonneg _ _ _ _)

theorem weight_le_scaled_prefix {R v ell b : ℝ} (hR : 1 < R) :
    weight R v ell b ≤ log R * R ^ (-v) * primePi (R ^ min v b) := by
  have hs : fibre (R ^ ell) (R ^ min v b) ⊆ primesIcc 0 (R ^ min v b) := filter_subset _ _
  have hh : count R v ell b ≤ ((primesIcc 0 (R ^ min v b)).card : ℝ) := by
    unfold count
    exact_mod_cast card_le_card hs
  rw [secondFunctional_primePrefix_card (rpow_nonneg (by linarith : 0 ≤ R) _)] at hh
  exact mul_le_mul_of_nonneg_left hh
    (mul_nonneg (log_pos hR).le (rpow_nonneg (by linarith) _))

theorem decay_le_one {R x : ℝ} (hR : 1 < R) (hx : x ≤ 0) : R ^ x ≤ 1 := by
  simpa using rpow_le_rpow_of_exponent_le hR.le hx

theorem ratio_le {a t d : ℝ} (ha : 0 < a) (ht : a ≤ t) (hd : 0 ≤ d) :
    d / t ≤ d / a := div_le_div_of_nonneg_left hd ha ht

theorem scalar_threshold (a tau : ℝ) (ha : 0 < a) (ht : 0 < tau) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ v ell b : ℝ, a ≤ ell → ell ≤ b →
      (0 ≤ weight R v ell b ∧ weight R v ell b ≤ (1+tau)/a) ∧
      (ell ≤ v →
        |weight R v ell b - (R ^ (min v b-v)/(min v b) - R ^ (ell-v)/ell)| ≤
          (tau/a) * (R ^ (min v b-v) + R ^ (ell-v)) ∧
        (tau/a) * (R ^ (min v b-v) + R ^ (ell-v)) ≤ 2*tau/a) ∧
      (∀ eta : ℝ, 0 < eta → ell+eta ≤ v → v ≤ b →
        |weight R v ell b - 1/v| ≤ 2*tau/a + R ^ (-eta)/a) ∧
      (∀ eta : ℝ, 0 < eta → b+eta ≤ v →
        weight R v ell b ≤ (1+tau) * R ^ (-eta)/b) := by
  obtain ⟨T,hT,h⟩ := scaled_prefix_threshold a tau ha ht
  refine ⟨T,hT,?_⟩
  intro R hRT v ell b hel heb
  have hR := hT.trans_le hRT
  have hR0 : 0 ≤ R := by linarith
  have hpos (x : ℝ) : 0 ≤ R ^ x := rpow_nonneg hR0 x
  have hnn := weight_nonneg hR v ell b
  have feasible (hv : ell ≤ v) :
      |weight R v ell b - (R ^ (min v b-v)/(min v b) - R ^ (ell-v)/ell)| ≤
        (tau/a) * (R ^ (min v b-v) + R ^ (ell-v)) ∧
      (tau/a) * (R ^ (min v b-v) + R ^ (ell-v)) ≤ 2*tau/a := by
    have hu : a ≤ min v b := hel.trans (le_min hv heb)
    have he1 := h R hRT (min v b) v hu
    have he2 := h R hRT ell v hel
    have he := abs_sub_le (log R * R ^ (-v) * primePi (R ^ min v b) - R ^ (min v b-v)/min v b)
      0 (log R * R ^ (-v) * primePi (R ^ ell) - R ^ (ell-v)/ell)
    simp only [sub_zero, zero_sub, abs_neg] at he
    have hw : weight R v ell b - (R ^ (min v b-v)/min v b - R ^ (ell-v)/ell) =
        (log R * R ^ (-v) * primePi (R ^ min v b) - R ^ (min v b-v)/min v b) -
        (log R * R ^ (-v) * primePi (R ^ ell) - R ^ (ell-v)/ell) := by
      rw [weight, count_feasible hR hv heb]; ring
    have hd1 := mul_le_mul_of_nonneg_left (ratio_le ha hu (hpos (min v b-v))) ht.le
    have hd2 := mul_le_mul_of_nonneg_left (ratio_le ha hel (hpos (ell-v))) ht.le
    constructor
    · rw [hw]
      calc
        _ ≤ tau * (R ^ (min v b-v)/min v b) + tau * (R ^ (ell-v)/ell) := by linarith
        _ ≤ (tau/a) * (R ^ (min v b-v) + R ^ (ell-v)) := by
          calc
            _ ≤ tau * (R ^ (min v b-v)/a) + tau * (R ^ (ell-v)/a) := add_le_add hd1 hd2
            _ = _ := by ring
    · have hh1 := decay_le_one hR (sub_nonpos.mpr (min_le_left v b))
      have hh2 := decay_le_one hR (sub_nonpos.mpr hv)
      have hh := mul_le_mul_of_nonneg_left (add_le_add hh1 hh2) (div_nonneg ht.le ha.le)
      calc
        _ ≤ (tau/a) * (1+1) := hh
        _ = _ := by ring
  have global : weight R v ell b ≤ (1+tau)/a := by
    by_cases hv : ell ≤ v
    · have hu : a ≤ min v b := hel.trans (le_min hv heb)
      have he := (abs_le.mp (h R hRT (min v b) v hu)).2
      have hbnd := weight_le_scaled_prefix (v := v) (ell := ell) (b := b) hR
      have hr := ratio_le ha hu (hpos (min v b-v))
      have hd := div_le_div_of_nonneg_right
        (decay_le_one hR (sub_nonpos.mpr (min_le_left v b))) ha.le
      have hh := mul_le_mul_of_nonneg_left (hr.trans hd) (by linarith : 0 ≤ 1+tau)
      calc
        _ ≤ (1+tau) * (R ^ (min v b-v)/min v b) := by linarith
        _ ≤ (1+tau) * (1/a) := hh
        _ = _ := by ring
    · rw [weight_empty hR (le_of_not_ge hv)]
      positivity
  refine ⟨⟨hnn,global⟩, feasible, ?_, ?_⟩
  · intro eta heta hv hb
    have hvl : ell ≤ v := by linarith
    have hf := (feasible hvl).1.trans (feasible hvl).2
    rw [min_eq_left hb, sub_self, rpow_zero] at hf
    have hd : R ^ (ell-v)/ell ≤ R ^ (-eta)/a :=
      (ratio_le ha hel (hpos (ell-v))).trans
        (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hR.le (by linarith)) ha.le)
    have he := abs_sub_le (weight R v ell b) (1/v - R ^ (ell-v)/ell) (1/v)
    have heq : 1/v - R ^ (ell-v)/ell - 1/v = -(R ^ (ell-v)/ell) := by ring
    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (hpos _) (ha.le.trans hel))] at he
    linarith
  · intro eta heta hv
    have hb : b ≤ v := by linarith
    have he := (abs_le.mp (h R hRT b v (hel.trans heb))).2
    have hbnd := weight_le_scaled_prefix (v := v) (ell := ell) (b := b) hR
    rw [min_eq_right hb] at hbnd
    have hd : R ^ (b-v)/b ≤ R ^ (-eta)/b :=
      div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hR.le (by linarith))
        (ha.le.trans (hel.trans heb))
    calc
      _ ≤ (1+tau) * (R ^ (b-v)/b) := by linarith
      _ ≤ (1+tau) * (R ^ (-eta)/b) := mul_le_mul_of_nonneg_left hd (by linarith)
      _ = _ := by ring

end SecondFunctionalUnitPrimeFibre

end

section

-- Source: SecondFunctionalUnitPrimeFibreReweight

open scoped BigOperators Classical

namespace SecondFunctionalUnitPrimeFibre

open Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset

noncomputable def coordinate {m : ℕ} {R : ℝ} (f : Fin m → primeSlabPrimes R) (j : Fin m) : ℝ :=
  log (f j).val / log R

noncomputable def prefixProduct {m : ℕ} {R : ℝ} (f : Fin m → primeSlabPrimes R) : ℝ :=
  ∏ j, ((f j).val : ℝ)

theorem label_prime {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) : (f j).val.Prime := by
  exact ((mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) _)).mp (f j).property).1

theorem coordinate_power {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) : R ^ coordinate f j = (f j).val :=
  primeOrdered_coordinate_rpow hR (label_prime hR f j)

theorem prefixProduct_pos {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) : 0 < prefixProduct f := by
  apply prod_pos
  intro j _
  exact_mod_cast (label_prime hR f j).pos

theorem prefixProduct_power {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) : prefixProduct f = R ^ (∑ j, coordinate f j) := by
  rw [rpow_sum_of_pos (by linarith : 0 < R)]
  exact prod_congr rfl (fun j _ => (coordinate_power hR f j).symm)

theorem reciprocal_product {m : ℕ} {R : ℝ} (f : Fin m → primeSlabPrimes R) :
    primeSlabWeight R f = 1 / prefixProduct f := by
  simp only [primeSlabWeight, prefixProduct, prod_div_distrib, prod_const_one]

theorem physical_power_eq {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) (phi b : ℝ) :
    physical (prefixProduct f) (R ^ phi) (f j).val (R ^ b) =
      fibre (R ^ coordinate f j) (R ^ min (phi - ∑ i, coordinate f i) b) := by
  have hR0 : 0 < R := by linarith
  rw [physical_eq (prefixProduct_pos hR f) (rpow_nonneg hR0.le _) (rpow_nonneg hR0.le _),
    prefixProduct_power hR f, ← rpow_sub hR0, rpow_min hR, coordinate_power hR f j]

theorem physical_power_card {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) (phi b : ℝ) :
    ((physical (prefixProduct f) (R ^ phi) (f j).val (R ^ b)).card : ℝ) =
      count R (phi - ∑ i, coordinate f i) (coordinate f j) b := by
  rw [physical_power_eq hR f j phi b]; rfl

theorem reweight_term {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) (phi b : ℝ) :
    log R / R ^ phi * ((physical (prefixProduct f) (R ^ phi) (f j).val (R ^ b)).card : ℝ) =
      primeSlabWeight R f * weight R (phi - ∑ i, coordinate f i) (coordinate f j) b := by
  have hR0 : 0 < R := by linarith
  rw [physical_power_card hR f j phi b, reciprocal_product, prefixProduct_power hR f, weight]
  rw [neg_sub, rpow_sub hR0]
  field_simp [ne_of_gt (rpow_pos_of_pos hR0 (∑ i, coordinate f i))]

theorem reweight_sum {m : ℕ} {R : ℝ} (hR : 1 < R)
    (S : Finset (Fin m → primeSlabPrimes R)) (j : Fin m) (phi b : ℝ) :
    log R / R ^ phi *
      (∑ f ∈ S, ((physical (prefixProduct f) (R ^ phi) (f j).val (R ^ b)).card : ℝ)) =
      ∑ f ∈ S, primeSlabWeight R f *
        weight R (phi - ∑ i, coordinate f i) (coordinate f j) b := by
  rw [mul_sum]
  exact sum_congr rfl (fun f _ => reweight_term hR f j phi b)

end SecondFunctionalUnitPrimeFibre

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3R1Source

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem omega3LayerLower_two {i N j e : ℕ} {δ s t : ℝ}
    {W : Fin i → Finset ℕ}
    (he : e ∈ omega3LayerSupport (omega3CofactorLabels N δ s t W) j) :
    2 ≤ omega3LayerLower (omega3CofactorLabels N δ s t W) j e := by
  have hlabel := (omega3LayerLabel_mem he).1
  have hp := (mem_primeWindow.mp (mem_omega3CofactorLabels.mp hlabel).2.1).1
  unfold omega3LayerLower
  exact_mod_cast hp.two_le

theorem omega3_sieve_R1_log_saving (k : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SieveR1 N (⌊Q⌋₊ + 1) δ s t (sqrt Q) W ≤
          C * N / log (N : ℝ) ^ A := by
  have hη : 0 < wuLocalExponent k δ / 10 :=
    div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨C, hC, T1, hT14, hT1⟩ := omega3_balanced_interval_distribution A
    (wuLocalExponent k δ / 10) (omega3LayerConstant k δ)
    hA hη (omega3LayerConstant_pos k δ).le hδ
  obtain ⟨T2, _, hT2⟩ := omega3_cofactor_common_profile_layers k hδ hδhi
  obtain ⟨T3, _, hT3⟩ := omega3_source_R1_le_common_profiles k hδ hδhi
  refine ⟨((omega3LayerCount k δ : ℝ) + 1) * C, by positivity,
    max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 _).trans ((le_max_right T1 _).trans hN)
  let W := convolutionWuWindows N Δ V
  let L := omega3CofactorLabels N δ s t W
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  obtain ⟨_, hcoeff, hgeom, _, _⟩ := hT2 N hN2 i Δ V hb s t hs hst ht
  have hj : ∀ j : ℕ,
      (∑ q ∈ omega3SieveModuli N (⌊Q⌋₊ + 1) (sqrt Q),
        (3 : ℝ) ^ q.primeFactors.card *
          |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
            omega3LayerCoefficient W L j e *
              omega3ProfileError N q e (omega3LayerLower L j e)
                (omega3LayerUpper N δ s L j e)|) ≤ C * N / log (N : ℝ) ^ A := by
    intro j
    apply hT1 N hN1 (omega3LayerSupport L j) (omega3LayerCoefficient W L j)
      (omega3LayerLower L j) (omega3LayerUpper N δ s L j)
    · intro e he
      obtain ⟨_, _, _, hlo, hhi, _⟩ := hgeom j e he
      exact ⟨hlo, hhi⟩
    · intro e _
      rw [abs_of_nonneg (hcoeff j e).1]
      exact (hcoeff j e).2.1
    · intro e he
      obtain ⟨_, _, _, _, _, _, hab, _, _, hupper⟩ := hgeom j e he
      exact ⟨omega3LayerLower_two he, hab, hupper⟩
  have hlog : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by have := hT14.trans hN1; omega))
  calc
    _ ≤ ∑ j ∈ range (omega3LayerCount k δ),
        ∑ q ∈ omega3SieveModuli N (⌊Q⌋₊ + 1) (sqrt Q),
          (3 : ℝ) ^ q.primeFactors.card *
            |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
              omega3LayerCoefficient W L j e *
                omega3ProfileError N q e (omega3LayerLower L j e)
                  (omega3LayerUpper N δ s L j e)| :=
      hT3 N hN3 i Δ V hb s t hs hst ht _ _
    _ ≤ ∑ _j ∈ range (omega3LayerCount k δ), C * N / log (N : ℝ) ^ A :=
      sum_le_sum (fun j _ => hj j)
    _ = (omega3LayerCount k δ : ℝ) * (C * N / log (N : ℝ) ^ A) := by
      simp
    _ ≤ ((omega3LayerCount k δ : ℝ) + 1) * C * N / log (N : ℝ) ^ A := by
      calc
        _ ≤ ((omega3LayerCount k δ : ℝ) + 1) * (C * N / log (N : ℝ) ^ A) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

theorem omega3_sieve_R1_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SieveR1 N (⌊Q⌋₊ + 1) δ s t (sqrt Q) W ≤ ε * boxTheta N Q W := by
  obtain ⟨C, hC, T1, hT14, hR1⟩ := omega3_sieve_R1_log_saving k hδ hδhi
    (show (0 : ℝ) < (5 * k + 3 : ℕ) by positivity)
  obtain ⟨c, hc, T2, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (C / (ε * c))))
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 _).trans ((le_max_right T1 _).trans hN)
  have hlog : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by have := hT14.trans hN1; omega))
  have hB := hR1 N hN1 i Δ V hb s t hs hst ht
  dsimp only at hB ⊢
  rw [rpow_natCast] at hB
  have htheta := hTheta N hN2 i hb.1 Δ hb.2.1 hb.2.2.1 V
    hb.2.2.2.2.1 hb.2.2.2.2.2
  have hbudget : C / log N ≤ ε * c := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hc)).mp (hT3 N hN3)
    nlinarith
  calc
    _ ≤ C * N / log N ^ (5 * k + 3) := hB
    _ = (C / log N) * ((N : ℝ) / log N ^ (5 * k + 2)) := by
      rw [show 5 * k + 3 = (5 * k + 2) + 1 by omega, pow_succ]
      ring
    _ ≤ (ε * c) * ((N : ℝ) / log N ^ (5 * k + 2)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = ε * (c * (N : ℝ) / log N ^ (5 * k + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitFiniteKernelCore

open scoped BigOperators Classical Topology

namespace SecondFunctionalUnitFiniteKernel

open SecondFunctionalUnitPrimeFibre Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset Filter

noncomputable def F (v ell b : ℝ) : ℝ := if ell < v ∧ v < b then 1 / v else 0

theorem F_empty_lower {v ell b : ℝ} (h : v ≤ ell) : F v ell b = 0 := by
  simp [F, not_lt.mpr h]

theorem F_empty_cap {v ell b : ℝ} (h : b ≤ v) : F v ell b = 0 := by
  simp [F, not_lt.mpr h]

theorem F_empty_order {v ell b : ℝ} (h : b ≤ ell) : F v ell b = 0 := by
  apply ite_eq_right
  rintro ⟨h1,h2⟩
  linarith

theorem F_range {v ell b : ℝ} (hel : 1/10 ≤ ell) :
    0 ≤ F v ell b ∧ F v ell b ≤ 10 := by
  unfold F
  split_ifs with h
  · have hv : (1/10 : ℝ) ≤ v := hel.trans h.1.le
    constructor
    · positivity
    · have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/10) hv
      norm_num at hh
      simpa only [one_div] using hh
  · norm_num

theorem weight_empty_order {R v ell b : ℝ} (hR : 1 < R) (h : b ≤ ell) :
    weight R v ell b = 0 := by
  unfold weight count
  rw [fibre_empty (rpow_nonneg (by linarith : 0 ≤ R) _)
    (rpow_le_rpow_of_exponent_le hR.le ((min_le_right _ _).trans h))]
  simp

theorem pointwise_threshold (tau : ℝ) (ht : 0 < tau) (ht1 : tau ≤ 1) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ v ell b eta : ℝ,
      1/10 ≤ ell → 0 < eta →
      |weight R v ell b - F v ell b| ≤
        (20*tau + 20*R^(-eta)) +
          (if |v-ell| ≤ eta then 30 else 0) + (if |v-b| ≤ eta then 30 else 0) := by
  obtain ⟨T,hT,h⟩ := scalar_threshold (1/10) tau (by norm_num) ht
  refine ⟨T,hT,?_⟩
  intro R hRT v ell b eta hel heta
  have hR := hT.trans_le hRT
  have hd : 0 ≤ R ^ (-eta) := rpow_nonneg (by linarith) _
  have hE : 0 ≤ 20*tau + 20*R^(-eta) := by positivity
  have hi : 0 ≤ (if |v-ell| ≤ eta then (30 : ℝ) else 0) := by split_ifs <;> norm_num
  have hj : 0 ≤ (if |v-b| ≤ eta then (30 : ℝ) else 0) := by split_ifs <;> norm_num
  by_cases heb : b ≤ ell
  · rw [weight_empty_order hR heb, F_empty_order heb, sub_self, abs_zero]
    positivity
  have hh := h R hRT v ell b hel (le_of_not_ge heb)
  have hg : |weight R v ell b - F v ell b| ≤ 30 := by
    have hf := F_range (v := v) (b := b) hel
    have hw := hh.1
    norm_num at hw
    apply abs_le.mpr
    constructor <;> linarith
  by_cases hl : |v-ell| ≤ eta
  · rw [ite_eq_left hl]
    linarith
  by_cases hb : |v-b| ≤ eta
  · rw [ite_eq_left hb]
    linarith
  rw [ite_eq_right hl, ite_eq_right hb, add_zero, add_zero]
  by_cases hv : v ≤ ell
  · rw [weight_empty hR hv, F_empty_lower hv, sub_self, abs_zero]
    exact hE
  have hvl : ell < v := lt_of_not_ge hv
  have hgap : ell + eta ≤ v := by
    rw [abs_of_pos (sub_pos.mpr hvl)] at hl
    linarith
  by_cases hvb : v < b
  · rw [F, ite_eq_left ⟨hvl,hvb⟩]
    have hh' := hh.2.2.1 eta heta hgap hvb.le
    norm_num [div_eq_mul_inv] at hh' ⊢
    linarith
  · have hbgap : b + eta ≤ v := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hvb))] at hb
      linarith
    rw [F_empty_cap (le_of_not_gt hvb), sub_zero, abs_of_nonneg hh.1.1]
    have hbpos : (0 : ℝ) < b := by linarith
    have hr := ratio_le (by norm_num : (0 : ℝ) < 1/10)
      (hel.trans (le_of_not_ge heb)) hd
    have he := hh.2.2.2 eta heta hbgap
    have hm := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+tau)
    rw [mul_div_assoc] at he
    have he' := he.trans hm
    norm_num [div_eq_mul_inv] at he'
    nlinarith

end SecondFunctionalUnitFiniteKernel

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitFiniteKernelBound

open scoped BigOperators Classical Topology

namespace SecondFunctionalUnitFiniteKernel

open SecondFunctionalUnitPrimeFibre Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset Filter

theorem coordinate_bounds {m : ℕ} {R : ℝ} (hR : 1 < R)
    (f : Fin m → primeSlabPrimes R) (j : Fin m) :
    1/10 ≤ coordinate f j ∧ coordinate f j ≤ 1/2 := by
  have hm := (mem_primesIcc (rpow_nonneg (by linarith : 0 ≤ R) (1/2 : ℝ))).mp (f j).property
  have hp := coordinate_power hR f j
  constructor
  · apply (rpow_le_rpow_left_iff hR).mp
    rw [hp]
    exact hm.2.1
  · apply (rpow_le_rpow_left_iff hR).mp
    rw [hp]
    exact hm.2.2

theorem mass_eventually :
    ∀ᶠ R : ℝ in atTop, ∀ (n : ℕ) (S : Finset (Fin n → primeSlabPrimes R)),
      (∑ f ∈ S, primeSlabWeight R f) ≤ 5^n := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).eventually
      (eventually_ge_atTop primeOrderedMertensStart),
    primeOrderedDiscrepancy_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with R hR hs he
  intro n S
  have hm := primeSlab_interval_mass hR hs
    (by norm_num : (1/10 : ℝ) ≤ 1/10) (by norm_num : (1/10 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1/2)
  have hm5 : (∑ p ∈ primeSlabPrimes R, 1/(p : ℝ)) ≤ 5 := by
    unfold primeSlabPrimes
    linarith
  have hsubset : (∑ f ∈ S, primeSlabWeight R f) ≤
      ∑ f : Fin n → primeSlabPrimes R, primeSlabWeight R f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (by
      intro f _ _; unfold primeSlabWeight; positivity)
  have hprod : (∑ f : Fin n → primeSlabPrimes R, primeSlabWeight R f) =
      (∑ p ∈ primeSlabPrimes R, 1/(p : ℝ)) ^ n := by
    simpa only [primeSlabWeight, Fintype.card_fin] using primeSlab_product_mass (α := Fin n) R
  rw [hprod] at hsubset
  exact hsubset.trans (pow_le_pow_left₀ (sum_nonneg (fun p _ => by positivity)) hm5 n)

noncomputable def L1 {m : ℕ} (R : ℝ)
    (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ) : ℝ :=
  ∑ f ∈ S, primeSlabWeight R f *
    |weight R (phi - ∑ i, coordinate f i) (coordinate f (Fin.last m)) b -
      F (phi - ∑ i, coordinate f i) (coordinate f (Fin.last m)) b|

theorem faces_subdomain {m : ℕ} (R : ℝ)
    (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b eta : ℝ) :
    (∑ f ∈ S, if |phi - ∑ i, coordinate f i - coordinate f (Fin.last m)| ≤ eta
      then primeSlabWeight R f else 0) ≤ primeSlabUnitLowerMass m R phi eta ∧
    (∑ f ∈ S, if |phi - ∑ i, coordinate f i - b| ≤ eta
      then primeSlabWeight R f else 0) ≤ primeSlabUnitCapMass m R phi b eta := by
  constructor <;> apply sum_le_sum_of_subset_of_nonneg (subset_univ S) <;>
    intro f _ _ <;> split_ifs <;> (try unfold primeSlabWeight) <;> positivity

theorem L1_eventually_bound (tau eta : ℝ) (ht : 0 < tau) (ht1 : tau ≤ 1)
    (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop, ∀ (m : ℕ)
      (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ),
      L1 R S phi b ≤ 5^(m+1) * (20*tau + 20*R^(-eta)) +
        60*5^m*(20*eta + primeOrderedDiscrepancy R) := by
  obtain ⟨T,hT,h⟩ := pointwise_threshold tau ht ht1
  filter_upwards [eventually_ge_atTop T, mass_eventually, primeSlab_unit_eventually_uniform]
    with R hRT hmass hfaces
  intro m S phi b
  have hR := hT.trans_le hRT
  have hw (f : Fin (m+1) → primeSlabPrimes R) : 0 ≤ primeSlabWeight R f := by
    unfold primeSlabWeight; positivity
  have hE : 0 ≤ 20*tau + 20*R^(-eta) := by
    have : 0 ≤ R^(-eta) := rpow_nonneg (by linarith) _
    positivity
  have hp := sum_le_sum (s := S) (fun f _ => mul_le_mul_of_nonneg_left
    (h R hRT (phi - ∑ i, coordinate f i) (coordinate f (Fin.last m)) b eta
      (coordinate_bounds hR f (Fin.last m)).1 heta) (hw f))
  have hexpand : (∑ f ∈ S, primeSlabWeight R f *
      ((20*tau + 20*R^(-eta)) +
        (if |phi - ∑ i, coordinate f i - coordinate f (Fin.last m)| ≤ eta then 30 else 0) +
        (if |phi - ∑ i, coordinate f i - b| ≤ eta then 30 else 0))) =
      (20*tau + 20*R^(-eta)) * (∑ f ∈ S, primeSlabWeight R f) +
      30 * (∑ f ∈ S, if |phi - ∑ i, coordinate f i - coordinate f (Fin.last m)| ≤ eta
        then primeSlabWeight R f else 0) +
      30 * (∑ f ∈ S, if |phi - ∑ i, coordinate f i - b| ≤ eta
        then primeSlabWeight R f else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro f hf
    split_ifs <;> ring
  rw [hexpand] at hp
  have hm := mul_le_mul_of_nonneg_left (hmass (m+1) S) hE
  have hf := faces_subdomain R S phi b eta
  have hf' := hfaces m phi b eta heta.le
  have hl := hf.1.trans hf'.1
  have hc := hf.2.trans hf'.2
  unfold L1
  nlinarith

end SecondFunctionalUnitFiniteKernel

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitFiniteKernelUniform

open scoped BigOperators Classical Topology

namespace SecondFunctionalUnitFiniteKernel

open SecondFunctionalUnitPrimeFibre Wu2008DoubleSieve LiLiuPrereqBuchstab Real Finset Filter

theorem L1_uniform (m : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R →
      ∀ (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ),
        L1 R S phi b ≤ epsilon := by
  let A : ℝ := 5^(m+1)
  let B : ℝ := 5^m
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let tau : ℝ := min 1 (epsilon / (80*A))
  let eta : ℝ := epsilon / (4800*B)
  have ht : 0 < tau := lt_min (by norm_num) (div_pos he (by positivity))
  have ht1 : tau ≤ 1 := min_le_left _ _
  have heta : 0 < eta := div_pos he (by positivity)
  have htpay : tau * (80*A) ≤ epsilon :=
    (le_div_iff₀ (by positivity : 0 < 80*A)).mp (min_le_right _ _)
  have hepay : eta * (4800*B) = epsilon := by
    exact div_mul_cancel₀ epsilon (ne_of_gt (by positivity : 0 < 4800*B))
  have hsmall : A*(20*tau) + 60*B*(20*eta) < epsilon := by nlinarith
  have hlim : Tendsto (fun R : ℝ => A*(20*tau + 20*R^(-eta)) +
      60*B*(20*eta + primeOrderedDiscrepancy R)) atTop
      (nhds (A*(20*tau) + 60*B*(20*eta))) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.add ((tendsto_rpow_neg_atTop heta).const_mul 20)).const_mul A).add
        ((tendsto_const_nhds.add primeOrderedDiscrepancy_tendsto).const_mul (60*B))
  have hall : ∀ᶠ R : ℝ in atTop, 1 < R ∧
      ∀ (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ),
        L1 R S phi b ≤ epsilon := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), L1_eventually_bound tau eta ht ht1 heta,
      hlim.eventually (gt_mem_nhds hsmall)] with R hR hbound hsmallR
    exact ⟨hR, fun S phi b => (hbound m S phi b).trans hsmallR.le⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  refine ⟨max T 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro R hR
  exact (hT R ((le_max_left T 2).trans hR)).2

theorem physical_error_le_L1 {m : ℕ} {R : ℝ} (hR : 1 < R)
    (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ) :
    |log R / R^phi *
      (∑ f ∈ S, ((physical (prefixProduct f) (R^phi) (f (Fin.last m)).val (R^b)).card : ℝ)) -
      ∑ f ∈ S, primeSlabWeight R f * F (phi - ∑ i, coordinate f i)
        (coordinate f (Fin.last m)) b| ≤ L1 R S phi b := by
  rw [reweight_sum hR S (Fin.last m) phi b, ← sum_sub_distrib]
  calc
    _ ≤ ∑ f ∈ S, |primeSlabWeight R f * weight R (phi - ∑ i, coordinate f i)
        (coordinate f (Fin.last m)) b - primeSlabWeight R f *
        F (phi - ∑ i, coordinate f i) (coordinate f (Fin.last m)) b| := abs_sum_le_sum_abs _ _
    _ = L1 R S phi b := by
      apply sum_congr rfl
      intro f hf
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ primeSlabWeight R f by
        unfold primeSlabWeight; positivity)]

theorem physical_uniform (m : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R →
      ∀ (S : Finset (Fin (m+1) → primeSlabPrimes R)) (phi b : ℝ),
        L1 R S phi b ≤ epsilon ∧
        |log R / R^phi *
          (∑ f ∈ S, ((physical (prefixProduct f) (R^phi) (f (Fin.last m)).val (R^b)).card : ℝ)) -
          ∑ f ∈ S, primeSlabWeight R f * F (phi - ∑ i, coordinate f i)
            (coordinate f (Fin.last m)) b| ≤ epsilon := by
  obtain ⟨T,hT,h⟩ := L1_uniform m epsilon he
  exact ⟨T,hT,fun R hR S phi b => ⟨h R hR S phi b,
    (physical_error_le_L1 (hT.trans_le hR) S phi b).trans (h R hR S phi b)⟩⟩

end SecondFunctionalUnitFiniteKernel

end

section

-- Source: SecondFunctionalUnitKernelRegularity

open scoped BigOperators Classical

namespace SecondFunctionalUnitKernel

open Set MeasureTheory Wu2008DoubleSieve SecondFunctionalUnitFiniteKernel

noncomputable def U {m : ℕ} (phi b : ℝ) (t : Fin (m+1) → ℝ) : ℝ :=
  F (phi - ∑ i, t i) (t (Fin.last m)) b

theorem U_literal {m : ℕ} (phi b : ℝ) (t : Fin (m+1) → ℝ) :
    U phi b t = if t (Fin.last m) < phi - ∑ i, t i ∧ phi - ∑ i, t i < b
      then 1 / (phi - ∑ i, t i) else 0 := rfl

noncomputable def dot {n : ℕ} (c t : Fin n → ℝ) : ℝ := ∑ i, c i * t i

def row (s : Bool) (a gamma : ℝ) : Prop := if s then a < gamma else a ≤ gamma

def mask {n r : ℕ} (C : Fin r → Fin n → ℝ) (gamma : Fin r → ℝ)
    (strict : Fin r → Bool) (t : Fin n → ℝ) : Prop :=
  ∀ q, row (strict q) (dot (C q) t) (gamma q)

noncomputable def G {m r : ℕ} (phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) (t : Fin (m+1) → ℝ) : ℝ :=
  if mask C gamma strict t then U phi b t else 0

theorem U_measurable {m : ℕ} (phi b : ℝ) : Measurable (U (m := m) phi b) := by
  unfold U F
  have hs : MeasurableSet {t : Fin (m+1) → ℝ |
      t (Fin.last m) < phi - ∑ i, t i ∧ phi - ∑ i, t i < b} :=
    by
      have h1 : MeasurableSet {t : Fin (m+1) → ℝ | t (Fin.last m) < phi - ∑ i, t i} :=
        measurableSet_lt (by fun_prop) (by fun_prop)
      have h2 : MeasurableSet {t : Fin (m+1) → ℝ | phi - ∑ i, t i < b} :=
        measurableSet_lt (by fun_prop) measurable_const
      exact h1.inter h2
  exact Measurable.ite hs (by fun_prop) measurable_const

theorem mask_measurable {n r : ℕ} (C : Fin r → Fin n → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) :
    MeasurableSet {t | mask C gamma strict t} := by
  simp only [mask, ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  unfold row
  cases strict q <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact measurableSet_le (by unfold dot; fun_prop) measurable_const
  · exact measurableSet_lt (by unfold dot; fun_prop) measurable_const

theorem G_measurable {m r : ℕ} (phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) : Measurable (G phi b C gamma strict) :=
  (U_measurable phi b).ite (mask_measurable C gamma strict) measurable_const

theorem U_range {m : ℕ} (phi b : ℝ) {t : Fin (m+1) → ℝ}
    (ht : t ∈ continuousCube (m+1)) : 0 ≤ U phi b t ∧ U phi b t ≤ 10 :=
  F_range (ht (Fin.last m) (mem_univ _)).1

theorem G_range {m r : ℕ} (phi b : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (strict : Fin r → Bool) {t : Fin (m+1) → ℝ}
    (ht : t ∈ continuousCube (m+1)) :
    0 ≤ G phi b C gamma strict t ∧ G phi b C gamma strict t ≤ 10 := by
  unfold G
  split_ifs
  · exact U_range phi b ht
  · norm_num

theorem G_weighted_integrable {m r : ℕ} (phi b : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (strict : Fin r → Bool) :
    IntegrableOn (fun t => G phi b C gamma strict t * continuousDensity t)
      (continuousCube (m+1)) := by
  apply continuousDensity_mul_integrable (G_measurable phi b C gamma strict) (K := 10)
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (G_range phi b C gamma strict ht).1]
  exact (G_range phi b C gamma strict ht).2

end SecondFunctionalUnitKernel

end

section

-- Source: SecondFunctionalUnitKernelVariation

open scoped BigOperators Classical

namespace SecondFunctionalUnitKernel

open Set Wu2008DoubleSieve

theorem dot_variation {n : ℕ} (c x y : Fin n → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ d) :
    |dot c x - dot c y| ≤ (∑ i, |c i|) * d := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * x i - c i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |x i - y i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub, abs_mul]
    _ ≤ ∑ i, |c i| * d := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem sum_variation {n : ℕ} (x y : Fin n → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ d) : |(∑ i, x i) - ∑ i, y i| ≤ n*d := by
  simpa [dot] using dot_variation (fun _ => 1) x y hxy

theorem row_change_band (s : Bool) {a z gamma w : ℝ} (hv : |a-z| ≤ w)
    (hc : ¬ (row s a gamma ↔ row s z gamma)) : |a-gamma| ≤ w := by
  have hv' := abs_le.mp hv
  cases s <;> simp only [row, Bool.false_eq_true, ↓reduceIte] at hc
  · by_cases ha : a ≤ gamma
    · have hz : ¬ z ≤ gamma := fun hz => hc (iff_of_true ha hz)
      apply abs_le.mpr
      constructor <;> linarith
    · have hz : z ≤ gamma := by
        by_contra hz
        exact hc (iff_of_false ha hz)
      apply abs_le.mpr
      constructor <;> linarith
  · by_cases ha : a < gamma
    · have hz : ¬ z < gamma := fun hz => hc (iff_of_true ha hz)
      apply abs_le.mpr
      constructor <;> linarith
    · have hz : z < gamma := by
        by_contra hz
        exact hc (iff_of_false ha hz)
      apply abs_le.mpr
      constructor <;> linarith

theorem affine_change_band {n : ℕ} (s : Bool) (c x y : Fin n → ℝ) (gamma : ℝ)
    {d : ℝ} (hxy : ∀ i, |x i-y i| ≤ d)
    (hc : ¬ (row s (dot c x) gamma ↔ row s (dot c y) gamma)) :
    x ∈ continuousBand c gamma ((∑ i, |c i|)*d) :=
  row_change_band s (dot_variation c x y hxy) hc

theorem reciprocal_variation {v w : ℝ} (hv : 1/10 ≤ v) (hw : 1/10 ≤ w) :
    |1/v - 1/w| ≤ 100 * |v-w| := by
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hprod : (1/100 : ℝ) ≤ v*w := by nlinarith
  have he : 1/v - 1/w = (w-v)/(v*w) := by field_simp
  rw [he, abs_div, abs_of_pos (mul_pos hv0 hw0), abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hv0 hw0)).mpr
  nlinarith [mul_nonneg (abs_nonneg (v-w)) (sub_nonneg.mpr hprod)]

theorem lower_variation {m : ℕ} (phi : ℝ) (x y : Fin (m+1) → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i-y i| ≤ d) :
    |(phi - ∑ i, x i - x (Fin.last m)) -
      (phi - ∑ i, y i - y (Fin.last m))| ≤ (m+2 : ℝ)*d := by
  have hs := sum_variation x y hxy
  have hl := hxy (Fin.last m)
  calc
    _ = |((∑ i, y i) - ∑ i, x i) + (y (Fin.last m)-x (Fin.last m))| := by congr 1; ring
    _ ≤ |(∑ i, y i) - ∑ i, x i| + |y (Fin.last m)-x (Fin.last m)| := abs_add_le _ _
    _ = |(∑ i, x i) - ∑ i, y i| + |x (Fin.last m)-y (Fin.last m)| := by rw [abs_sub_comm (∑ i, y i), abs_sub_comm (y _)]
    _ ≤ _ := by push_cast at hs; linarith

theorem cap_variation {n : ℕ} (phi b : ℝ) (x y : Fin n → ℝ) {d : ℝ}
    (hxy : ∀ i, |x i-y i| ≤ d) :
    |(phi - ∑ i, x i - b) - (phi - ∑ i, y i - b)| ≤ (n : ℝ)*d := by
  convert sum_variation x y hxy using 1
  rw [show (phi - ∑ i, x i - b) - (phi - ∑ i, y i - b) = -((∑ i, x i) - ∑ i, y i) by ring, abs_neg]

end SecondFunctionalUnitKernel

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XBuchstabSource

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3XRoughMajorant_le_buchstab_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3XRoughMajorant N δ s t W ≤ omega3XBuchstabMain N δ s t W +
          ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  obtain ⟨C, T1, hC, hT14, hT1⟩ := omega3X_weighted_scale_mass_uniform k hδ hδhi
  obtain ⟨T2, _, hT2⟩ :=
    omega3XRoughMajorant_le_buchstab_error k hδ hδhi (div_pos hε hC)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  have he := mul_le_mul_of_nonneg_left h1 (div_pos hε hC).le
  have hcancel :
      ε / C * (C * ((N : ℝ) / log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) =
      ε * ((N : ℝ) / log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    field_simp
  rw [hcancel] at he
  exact h2.trans (add_le_add le_rfl he)

theorem omega3SieveX_le_buchstab_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3SieveX N δ s t W ≤ omega3XBuchstabMain N δ s t W +
          ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  obtain ⟨T1, hT14, hT1⟩ := omega3SieveX_le_rough_paid k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3XRoughMajorant_le_buchstab_paid k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  linarith

end Wu2008DoubleSieve

end

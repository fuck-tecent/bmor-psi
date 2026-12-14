import Mathlib
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Defs

namespace Conjectures.Goldbach.AlpogeAquilaHighRank

section Helpers

private lemma Dfun_eq_sum_powerset (N n : ℕ) (hn : n ≠ 0) (z : ℝ) :
    Dfun N n z = ∑ S ∈ n.primeFactors.powerset,
      ((-1 : ℝ) ^ S.card) * max 0 (z - Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ)) := by
  classical
  unfold Dfun
  have hfilt : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) =
      ∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log (d : ℝ) / Real.log (N : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnd
    have hnsq : ¬ Squarefree d := fun hs => hnd (Finset.mem_filter.mpr ⟨hd, hs⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ n :=
      AlpogeAquilaHingeAux.prod_primes_dvd_of_all_dvd S hpr
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (AlpogeAquilaHingeAux.squarefree_and_moebius_prod_primes S hpr).1⟩
  · intro A hA B hB hEq
    have hsubA : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hsubB : B ⊆ n.primeFactors := Finset.mem_powerset.mp hB
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubA hp)
    have hprB : ∀ p ∈ B, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsubB hp)
    ext p
    constructor
    · intro hp
      have hd : p ∣ ∏ q ∈ B, q := hEq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := AlpogeAquilaHingeAux.prime_dvd_finset_prod (hprA p hp) B hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprA p hp) (hprB q hq)).mp hpq) ▸ hq
    · intro hp
      have hd : p ∣ ∏ q ∈ A, q := hEq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := AlpogeAquilaHingeAux.prime_dvd_finset_prod (hprB p hp) A hd
      exact ((Nat.prime_dvd_prime_iff_eq (hprB p hp) (hprA q hq)).mp hpq) ▸ hq
  · intro d hd
    obtain ⟨hdv, hsq⟩ := Finset.mem_filter.mp hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hdv).1
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    rw [(AlpogeAquilaHingeAux.squarefree_and_moebius_prod_primes S hpr).2]

private lemma Dfun_continuous (N n : ℕ) : Continuous (Dfun N n) := by
  unfold Dfun
  induction n.divisors using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))).add ih

private lemma log_prod_div_log_eq_sum (N : ℕ) (S : Finset ℕ) (hpr : ∀ p ∈ S, Nat.Prime p) :
    Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ) =
      ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hne : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (hpr p hp).ne_zero
  rw [Nat.cast_prod, Real.log_prod hne, Finset.sum_div]

private lemma sum_log_div_mem_Icc (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) (hnN : n < N)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) ∧
      ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := by
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  rw [← log_prod_div_log_eq_sum N S hpr]
  have hprod_pos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp => (hpr p hp).one_le
  have hdvd : (∏ p ∈ S, p) ∣ n :=
    AlpogeAquilaHingeAux.prod_primes_dvd_of_all_dvd S hpr
      (fun p hp => Nat.dvd_of_mem_primeFactors (hS hp))
  have hprod_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) hdvd
  constructor
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprod_pos)) hlogN.le
  · rw [div_le_one hlogN]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < ∏ p ∈ S, p))
      (by exact_mod_cast (by omega : ∏ p ∈ S, p ≤ N))

private lemma integral_subinterval_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ z, 0 ≤ g z) :
    ∫ z in (1 / 100 : ℝ)..(99 / 100 : ℝ), g z ≤ ∫ z in (0 : ℝ)..(1 : ℝ), g z := by
  have h1 : (∫ z in (0 : ℝ)..(1 / 100 : ℝ), g z) +
      (∫ z in (1 / 100 : ℝ)..(99 / 100 : ℝ), g z) =
      ∫ z in (0 : ℝ)..(99 / 100 : ℝ), g z :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have h2 : (∫ z in (0 : ℝ)..(99 / 100 : ℝ), g z) +
      (∫ z in (99 / 100 : ℝ)..(1 : ℝ), g z) =
      ∫ z in (0 : ℝ)..(1 : ℝ), g z :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hnn1 : 0 ≤ ∫ z in (0 : ℝ)..(1 / 100 : ℝ), g z :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ => hg_nonneg z
  have hnn2 : 0 ≤ ∫ z in (99 / 100 : ℝ)..(1 : ℝ), g z :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ => hg_nonneg z
  linarith

private lemma abs_Dfun_le_two_pow (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n)
    {z : ℝ} (hz1 : z ≤ 1) :
    |Dfun N n z| ≤ (2 : ℝ) ^ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by omega
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Dfun_eq_sum_powerset N n hn0 z]
  calc
    |∑ S ∈ n.primeFactors.powerset,
        ((-1 : ℝ) ^ S.card) * max 0 (z - Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ))|
      ≤ ∑ S ∈ n.primeFactors.powerset,
          |((-1 : ℝ) ^ S.card) *
            max 0 (z - Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ n.primeFactors.powerset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
        have hprod_ge : 1 ≤ ∏ p ∈ S, p :=
          Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).one_le
        have hlog_nn : 0 ≤ Real.log ((∏ p ∈ S, p : ℕ) : ℝ) / Real.log (N : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hprod_ge)) hlogN.le
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (le_max_left _ _)]
        exact max_le (by linarith) (by linarith)
    _ = (2 : ℝ) ^ n.primeFactors.card := by
        simp [Finset.card_powerset]

end Helpers

theorem hingeInt_le_two_pow (N n : ℕ) (hN : 2 ≤ N) (hn : 1 ≤ n) :
    hingeInt N n ≤ (2 : ℝ) ^ n.primeFactors.card := by
  unfold hingeInt
  have hle : ∫ z in (1 / 100 : ℝ)..(99 / 100 : ℝ), |Dfun N n z| ≤
      ∫ _z in (1 / 100 : ℝ)..(99 / 100 : ℝ), (2 : ℝ) ^ n.primeFactors.card := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((Dfun_continuous N n).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun z hz => ?_
    exact abs_Dfun_le_two_pow N n hN hn (by linarith [hz.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card := by positivity
  linarith

theorem hingeInt_le_of_card_two (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hnN : n < N)
    (hcard : n.primeFactors.card = 2) :
    hingeInt N n ≤ ∏ p ∈ n.primeFactors, (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨p, q, hpq, hP⟩ := Finset.card_eq_two.mp hcard
  have hp_mem : p ∈ n.primeFactors := by rw [hP]; simp
  have hq_mem : q ∈ n.primeFactors := by rw [hP]; simp
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
  let a : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)
  let b : ℝ := Real.log (q : ℝ) / Real.log (N : ℝ)
  have ha_pos : 0 < a := div_pos (Real.log_pos (by exact_mod_cast hp_pr.one_lt)) hlogN
  have hb_pos : 0 < b := div_pos (Real.log_pos (by exact_mod_cast hq_pr.one_lt)) hlogN
  have hab_le : a + b ≤ 1 := by
    have h := (sum_log_div_mem_Icc N n hN (by omega) hnN n.primeFactors (Finset.Subset.refl _)).2
    rwa [hP, Finset.sum_pair hpq] at h
  let f : ℝ → ℝ := fun z => min (max 0 z) a
  have hf_eq : ∀ z : ℝ, max 0 z - max 0 (z - a) = f z := by
    intro z
    simp only [f, max_def, min_def]
    split_ifs <;> linarith
  have hDfun_eq : ∀ z : ℝ, Dfun N n z = f z - f (z - b) := by
    intro z
    rw [Dfun_eq_sum_powerset N n hn0 z, hP]
    have hp_not_q : p ∉ ({q} : Finset ℕ) := by simpa using hpq
    have hps_q : ({q} : Finset ℕ).powerset = {∅, {q}} := by
      ext s
      simp [Finset.subset_singleton_iff]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · simp only [hps_q, Finset.sum_pair (Finset.empty_ne_singleton q)]
        simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Nat.cast_one,
          Real.log_one, zero_div, sub_zero, Finset.card_singleton, pow_one,
          Finset.prod_singleton, Finset.card_insert_of_notMem (Finset.notMem_empty p),
          Finset.prod_insert (Finset.notMem_empty p), mul_one, zero_add]
        have hcard_pq : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
        have hprod_pq : (∏ r ∈ ({p, q} : Finset ℕ), r) = p * q := Finset.prod_pair hpq
        rw [hcard_pq, hprod_pq, Nat.cast_mul,
          Real.log_mul (Nat.cast_ne_zero.mpr hp_pr.ne_zero) (Nat.cast_ne_zero.mpr hq_pr.ne_zero), add_div]
        have h1 := hf_eq z
        have h2 := hf_eq (z - b)
        have hsub : z - (a + b) = z - b - a := by ring
        rw [hsub]
        change max 0 z + (-1) * max 0 (z - b) + ((-1) * max 0 (z - a) + (-1) ^ 2 * max 0 (z - b - a)) =
          f z - f (z - b)
        linarith
      · intro s _ t _ hst
        have hps : p ∉ s := fun h => hp_not_q (Finset.mem_powerset.mp ‹_› h)
        have hpt : p ∉ t := fun h => hp_not_q (Finset.mem_powerset.mp ‹_› h)
        have := congrArg (fun u => u.erase p) hst
        simpa [Finset.erase_insert hps, Finset.erase_insert hpt] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact hp_not_q (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self p t))
  have hDfun_nn : ∀ z : ℝ, 0 ≤ Dfun N n z := by
    intro z
    rw [hDfun_eq z]
    have hmono : f (z - b) ≤ f z :=
      min_le_min_right a (max_le_max_left 0 (by linarith))
    linarith
  have hstep1 : hingeInt N n ≤ ∫ z in (0 : ℝ)..(1 : ℝ), Dfun N n z := by
    unfold hingeInt
    have habs : (fun z => |Dfun N n z|) = Dfun N n := funext fun z => abs_of_nonneg (hDfun_nn z)
    rw [habs]
    exact integral_subinterval_le (Dfun_continuous N n) hDfun_nn
  have hf_cont : Continuous f := (continuous_const.max continuous_id).min continuous_const
  have hf_sub_cont : Continuous (fun z => f (z - b)) := hf_cont.comp (continuous_id.sub continuous_const)
  have hint_eval : ∫ z in (0 : ℝ)..(1 : ℝ), Dfun N n z = a * b := by
    simp_rw [hDfun_eq]
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) (hf_sub_cont.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_comp_sub_right f b]
    have hsplit1 : (∫ z in (0 : ℝ)..(1 - b), f z) + (∫ z in (1 - b)..(1 : ℝ), f z) =
        ∫ z in (0 : ℝ)..(1 : ℝ), f z :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have hsplit2 : (∫ z in (0 - b)..(0 : ℝ), f z) + (∫ z in (0 : ℝ)..(1 - b), f z) =
        ∫ z in (0 - b)..(1 - b), f z :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have hzero : ∫ z in (0 - b)..(0 : ℝ), f z = 0 := by
      have hcongr : ∫ z in (0 - b)..(0 : ℝ), f z = ∫ _z in (0 - b)..(0 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le (by linarith : 0 - b ≤ 0)] at hz
        have hmax : max (0 : ℝ) z = 0 := max_eq_left hz.2
        simp [f, hmax, ha_pos.le]
      rw [hcongr, intervalIntegral.integral_zero]
    have htop : ∫ z in (1 - b)..(1 : ℝ), f z = a * b := by
      have hcongr : ∫ z in (1 - b)..(1 : ℝ), f z = ∫ _z in (1 - b)..(1 : ℝ), a := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le (by linarith : 1 - b ≤ 1)] at hz
        have hza : a ≤ z := by linarith [hz.1]
        have hmax : max (0 : ℝ) z = z := max_eq_right (by linarith)
        simp [f, hmax, hza]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hprod_eq : ∏ r ∈ n.primeFactors, (Real.log (r : ℝ) / Real.log (N : ℝ)) = a * b := by
    rw [hP, Finset.prod_pair hpq]
  linarith

section VanishingMoments

private lemma sum_powerset_neg_one_pow {R : Type*} [CommRing R]
    (P : Finset ℕ) (hP : P.Nonempty) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card = 0 := by
  classical
  obtain ⟨p, hp⟩ := hP
  let Q := P.erase p
  have hpQ : p ∉ Q := Finset.notMem_erase p P
  have hPQ : P = insert p Q := (Finset.insert_erase hp).symm
  rw [hPQ, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have hsum : ∑ S ∈ Q.powerset, (-1 : R) ^ (insert p S).card =
          - ∑ S ∈ Q.powerset, (-1 : R) ^ S.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpS : p ∉ S := fun h => hpQ (Finset.mem_powerset.mp hS h)
        rw [Finset.card_insert_of_notMem hpS, pow_succ]
        ring
      rw [hsum, add_neg_cancel]
    · intro A hA B hB hAB
      have hpA : p ∉ A := fun h => hpQ (Finset.mem_powerset.mp hA h)
      have hpB : p ∉ B := fun h => hpQ (Finset.mem_powerset.mp hB h)
      have := congrArg (fun u => u.erase p) hAB
      simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hpQ (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self p T))

private lemma sum_powerset_filter_subset_neg_one_pow {R : Type*} [CommRing R]
    (P T : Finset ℕ) (hTP : T ⊆ P) (hlt : T.card < P.card) :
    ∑ S ∈ P.powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card = 0 := by
  classical
  have hne : (P \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hPT : P ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard_le : P.card ≤ T.card := Finset.card_le_card hPT
    omega
  have hbij : ∑ S ∈ P.powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card =
      ∑ U ∈ (P \ T).powerset, (-1 : R) ^ (T ∪ U).card := by
    symm
    refine Finset.sum_bij (fun U _ => T ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      have hUsub : U ⊆ P \ T := Finset.mem_powerset.mp hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
      exact Finset.union_subset hTP (hUsub.trans Finset.sdiff_subset)
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hd1 : Disjoint T U₁ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₁)
      have hd2 : Disjoint T U₂ :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂)
      have := congrArg (fun S => S \ T) hEq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    · intro S hS
      obtain ⟨hSP, hTS⟩ := Finset.mem_filter.mp hS
      refine ⟨S \ T, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hTS⟩
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSP) (Finset.Subset.refl T)
    · intro _ _
      rfl
  rw [hbij]
  have hfactor : ∑ U ∈ (P \ T).powerset, (-1 : R) ^ (T ∪ U).card =
      (-1 : R) ^ T.card * ∑ U ∈ (P \ T).powerset, (-1 : R) ^ U.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hdisj : Disjoint T U :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)
    rw [Finset.card_union_of_disjoint hdisj, pow_add]
  rw [hfactor, sum_powerset_neg_one_pow (P \ T) hne, mul_zero]

private lemma sum_powerset_moment_one {R : Type*} [CommRing R]
    (P : Finset ℕ) (w : ℕ → R) (hcard : 2 ≤ P.card) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card * (∑ p ∈ S, w p) = 0 := by
  classical
  have hrewrite : ∀ S ∈ P.powerset,
      (-1 : R) ^ S.card * (∑ p ∈ S, w p) =
        ∑ p ∈ P, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0 := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [Finset.mul_sum]
    have hfilt : (∑ p ∈ P, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0) =
        ∑ p ∈ P.filter (fun p => p ∈ S), (-1 : R) ^ S.card * w p := by
      simp [Finset.sum_filter]
    rw [hfilt]
    have hPf : P.filter (fun p => p ∈ S) = S := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
    rw [hPf]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hfilt : (∑ S ∈ P.powerset, if ({p} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * w p else 0) =
      (∑ S ∈ P.powerset.filter (fun S => ({p} : Finset ℕ) ⊆ S), (-1 : R) ^ S.card) * w p := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hfilt, sum_powerset_filter_subset_neg_one_pow P {p} (Finset.singleton_subset_iff.mpr hp)
    (by simp; omega), zero_mul]

private lemma sum_powerset_moment_two {R : Type*} [CommRing R]
    (P : Finset ℕ) (w : ℕ → R) (hcard : 3 ≤ P.card) :
    ∑ S ∈ P.powerset, (-1 : R) ^ S.card * (∑ p ∈ S, w p) ^ 2 = 0 := by
  classical
  have hrewrite : ∀ S ∈ P.powerset,
      (-1 : R) ^ S.card * (∑ p ∈ S, w p) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0 := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hinner : ∀ p ∈ P,
        (∑ q ∈ P, if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
          if p ∈ S then ∑ q ∈ S, (-1 : R) ^ S.card * (w p * w q) else 0 := by
      intro p _
      by_cases hpS : p ∈ S
      · simp only [hpS, ↓reduceIte]
        have hcond : ∀ q ∈ P,
            (if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
              if q ∈ S then (-1 : R) ^ S.card * (w p * w q) else 0 := by
          intro q _
          have hiff : ({p, q} : Finset ℕ) ⊆ S ↔ q ∈ S := by
            simp [Finset.insert_subset_iff, hpS]
          simp [hiff]
        rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter]
        have hPf : P.filter (fun q => q ∈ S) = S := by
          ext q; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
        rw [hPf]
      · simp only [hpS, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hnot : ¬ ({p, q} : Finset ℕ) ⊆ S := fun h => hpS (h (by simp))
        simp [hnot]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hPf : P.filter (fun p => p ∈ S) = S := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hSP h, h⟩⟩
    rw [hPf]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hfilt : (∑ S ∈ P.powerset,
        if ({p, q} : Finset ℕ) ⊆ S then (-1 : R) ^ S.card * (w p * w q) else 0) =
      (∑ S ∈ P.powerset.filter (fun S => ({p, q} : Finset ℕ) ⊆ S), (-1 : R) ^ S.card) *
        (w p * w q) := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hsub : ({p, q} : Finset ℕ) ⊆ P := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hcard_le : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  rw [hfilt, sum_powerset_filter_subset_neg_one_pow P {p, q} hsub (by omega), zero_mul]

end VanishingMoments

section FourierParseval

private lemma hinge_integral_zero (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ z in (0 : ℝ)..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (x : ℂ) + (x : ℂ) ^ 2 / 2 := by
  have hcont : Continuous (fun z : ℝ => ((max 0 (z - x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : ∫ z in (0 : ℝ)..x, ((max 0 (z - x) : ℝ) : ℂ) = 0 := by
    have hcongr : ∫ z in (0 : ℝ)..x, ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ _z in (0 : ℝ)..x, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx0] at hz
      have hmax : max (0 : ℝ) (z - x) = 0 := max_eq_left (by linarith [hz.2])
      simp [hmax]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ z in x..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (x : ℂ) + (x : ℂ) ^ 2 / 2 := by
    have hcongr : ∫ z in x..(1 : ℝ), ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ z in x..(1 : ℝ), ((z : ℂ) - (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx1] at hz
      have hmax : max (0 : ℝ) (z - x) = z - x := max_eq_right (by linarith [hz.1])
      simp [hmax]
    rw [hcongr]
    have hderiv : ∀ z ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ => ((t : ℂ) - (x : ℂ)) ^ 2 / 2) ((z : ℂ) - (x : ℂ)) z := by
      intro z _
      have hc : HasDerivAt (fun w : ℂ => (w - (x : ℂ)) ^ 2 / 2) ((z : ℂ) - (x : ℂ)) (z : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => w - (x : ℂ)) 1 (z : ℂ) :=
          (hasDerivAt_id (z : ℂ)).sub_const (x : ℂ)
        have h2 := (h1.pow 2).div_const (2 : ℂ)
        convert h2 using 1
        ring
      exact hc.comp_ofReal
    have hint : IntervalIntegrable (fun z : ℝ => (z : ℂ) - (x : ℂ)) MeasureTheory.volume x 1 :=
      (Complex.continuous_ofReal.sub continuous_const).intervalIntegrable x 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_one]
    ring
  rw [hleft, zero_add, hright]

private lemma hinge_integral_nonzero (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℤ) (hm : m ≠ 0) :
    let α : ℂ := -(2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I
    ∫ z in (0 : ℝ)..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / α - 1 / α ^ 2) - (1 / α) * (x : ℂ) + (1 / α ^ 2) * Complex.exp (α * (x : ℂ)) := by
  intro α
  have hα : α ≠ 0 := by
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) hmC) Complex.I_ne_zero
  have hcont : Continuous (fun z : ℝ => Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have hleft : ∫ z in (0 : ℝ)..x, Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) = 0 := by
    have hcongr : ∫ z in (0 : ℝ)..x, Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ _z in (0 : ℝ)..x, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx0] at hz
      have hmax : max (0 : ℝ) (z - x) = 0 := max_eq_left (by linarith [hz.2])
      simp [hmax]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
      (1 / α - 1 / α ^ 2) - (1 / α) * (x : ℂ) + (1 / α ^ 2) * Complex.exp (α * (x : ℂ)) := by
    have hcongr : ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((max 0 (z - x) : ℝ) : ℂ) =
        ∫ z in x..(1 : ℝ), Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ)) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hx1] at hz
      have hmax : max (0 : ℝ) (z - x) = z - x := max_eq_right (by linarith [hz.1])
      simp [hmax]
    rw [hcongr]
    let H : ℂ → ℂ := fun w => ((w - (x : ℂ)) / α - 1 / α ^ 2) * Complex.exp (α * w)
    have hderiv : ∀ z ∈ Set.uIcc x 1,
        HasDerivAt (fun t : ℝ => H (t : ℂ))
          (Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ))) z := by
      intro z _
      have hc : HasDerivAt H (Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ))) (z : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => (w - (x : ℂ)) / α - 1 / α ^ 2) (1 / α) (z : ℂ) :=
          (((hasDerivAt_id (z : ℂ)).sub_const (x : ℂ)).div_const α).sub_const (1 / α ^ 2)
        have h2 : HasDerivAt (fun w : ℂ => Complex.exp (α * w))
            (Complex.exp (α * (z : ℂ)) * α) (z : ℂ) := by
          have hmul : HasDerivAt (fun w : ℂ => α * w) α (z : ℂ) := by
            simpa using (hasDerivAt_id (z : ℂ)).const_mul α
          exact hmul.cexp
        convert h1.mul h2 using 1
        field_simp [hα]
        ring
      exact hc.comp_ofReal
    have hint : IntervalIntegrable
        (fun z : ℝ => Complex.exp (α * (z : ℂ)) * ((z : ℂ) - (x : ℂ)))
        MeasureTheory.volume x 1 :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.sub continuous_const)).intervalIntegrable x 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp α = 1 := by
      have heq : α = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [α, Int.cast_neg]
        ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    simp only [H, Complex.ofReal_one, mul_one, hexp1, sub_self, zero_div, zero_sub]
    ring
  rw [hleft, zero_add, hright]

private lemma norm_one_sub_exp_neg_two_pi_I_sq (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * (Real.sin (Real.pi * θ)) ^ 2 := by
  have heq : -(2 : ℂ) * (Real.pi : ℂ) * (θ : ℂ) * Complex.I =
      ((-(2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add,
    Real.cos_neg, Real.sin_neg, zero_sub, neg_neg]
  have hcos : Real.cos (2 * Real.pi * θ) = 1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.pi * θ)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    have harg : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rw [harg] at h2
    linarith
  have hsc2 := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  nlinarith

private lemma fourierCoeffOn_Dfun_zero (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hnN : n < N)
    (hcard : 3 ≤ n.primeFactors.card) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (Dfun N n z : ℂ)) 0 = 0 := by
  classical
  have hn0 : n ≠ 0 := by omega
  let w : ℕ → ℂ := fun p => ((Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, smul_eq_mul, one_mul]
  have hD : ∀ z : ℝ, (Dfun N n z : ℂ) =
      ∑ S ∈ n.primeFactors.powerset,
        (-1 : ℂ) ^ S.card *
          ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ) := by
    intro z
    have hDR : Dfun N n z = ∑ S ∈ n.primeFactors.powerset,
        ((-1 : ℝ) ^ S.card) *
          max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) := by
      rw [Dfun_eq_sum_powerset N n hn0 z]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
      rw [log_prod_div_log_eq_sum N S hpr]
    rw [hDR]
    push_cast
    rfl
  simp_rw [hD]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ S ∈ n.primeFactors.powerset,
        (∫ z in (0 : ℝ)..(1 : ℝ), (-1 : ℂ) ^ S.card *
          ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ S.card * ((1 / 2 : ℂ) - (∑ p ∈ S, w p) + (∑ p ∈ S, w p) ^ 2 / 2) := by
      intro S hS
      rw [intervalIntegral.integral_const_mul]
      have hIcc := sum_log_div_mem_Icc N n hN (by omega) hnN S (Finset.mem_powerset.mp hS)
      rw [hinge_integral_zero _ hIcc.1 hIcc.2]
      simp only [w, Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ S ∈ n.primeFactors.powerset,
          (-1 : ℂ) ^ S.card * ((1 / 2 : ℂ) - (∑ p ∈ S, w p) + (∑ p ∈ S, w p) ^ 2 / 2) =
        (1 / 2 : ℂ) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card) -
        (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p)) +
        (1 / 2 : ℂ) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    rw [hsplit]
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rw [sum_powerset_neg_one_pow n.primeFactors hne,
      sum_powerset_moment_one n.primeFactors w (by omega),
      sum_powerset_moment_two n.primeFactors w hcard]
    ring
  · intro S _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_id.sub continuous_const)))).intervalIntegrable 0 1

private lemma norm_sq_fourierCoeffOn_Dfun_nonzero (N n : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n)
    (hnN : n < N) (hcard : 3 ≤ n.primeFactors.card) (m : ℤ) (hm : m ≠ 0) :
    ‖fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (Dfun N n z : ℂ)) m‖ ^ 2 =
      sinProd N m.natAbs n / (16 * Real.pi ^ 4 * (m.natAbs : ℝ) ^ 4) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let α : ℂ := -(2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I
  let w : ℕ → ℂ := fun p => ((Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ)
  have hfc : fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun z => (Dfun N n z : ℂ)) m =
      (1 / α ^ 2) * ∏ p ∈ n.primeFactors, (1 - Complex.exp (α * w p)) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, smul_eq_mul]
    have hf_exp : ∀ z : ℝ,
        fourier (-m) (z : AddCircle (1 - 0 : ℝ)) = Complex.exp (α * (z : ℂ)) := by
      intro z
      rw [fourier_coe_apply]
      congr 1
      simp only [α, sub_zero, Complex.ofReal_one, div_one, Int.cast_neg]
      ring
    simp_rw [hf_exp]
    have hD : ∀ z : ℝ, Complex.exp (α * (z : ℂ)) * (Dfun N n z : ℂ) =
        ∑ S ∈ n.primeFactors.powerset,
          (-1 : ℂ) ^ S.card *
            (Complex.exp (α * (z : ℂ)) *
              ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ)) := by
      intro z
      have hDR : Dfun N n z = ∑ S ∈ n.primeFactors.powerset,
          ((-1 : ℝ) ^ S.card) *
            max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        rw [Dfun_eq_sum_powerset N n hn0 z]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
        rw [log_prod_div_log_eq_sum N S hpr]
      rw [hDR]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      ring
    simp_rw [hD]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ S ∈ n.primeFactors.powerset,
          (∫ z in (0 : ℝ)..(1 : ℝ), (-1 : ℂ) ^ S.card *
            (Complex.exp (α * (z : ℂ)) *
              ((max 0 (z - ∑ p ∈ S, Real.log (p : ℝ) / Real.log (N : ℝ)) : ℝ) : ℂ))) =
          (-1 : ℂ) ^ S.card *
            ((1 / α - 1 / α ^ 2) - (1 / α) * (∑ p ∈ S, w p) +
              (1 / α ^ 2) * Complex.exp (α * (∑ p ∈ S, w p))) := by
        intro S hS
        rw [intervalIntegral.integral_const_mul]
        have hIcc := sum_log_div_mem_Icc N n hN (by omega) hnN S (Finset.mem_powerset.mp hS)
        rw [hinge_integral_nonzero _ hIcc.1 hIcc.2 m hm]
        simp only [w, Complex.ofReal_sum]
        rfl
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card *
              ((1 / α - 1 / α ^ 2) - (1 / α) * (∑ p ∈ S, w p) +
                (1 / α ^ 2) * Complex.exp (α * (∑ p ∈ S, w p))) =
          (1 / α - 1 / α ^ 2) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card) -
          (1 / α) * (∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * (∑ p ∈ S, w p)) +
          (1 / α ^ 2) * (∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card * Complex.exp (α * (∑ p ∈ S, w p))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
      rw [hsplit]
      have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      rw [sum_powerset_neg_one_pow n.primeFactors hne,
        sum_powerset_moment_one n.primeFactors w (by omega),
        mul_zero, mul_zero, sub_zero, zero_add]
      congr 1
      have hprod_sum : ∑ S ∈ n.primeFactors.powerset,
            (-1 : ℂ) ^ S.card * Complex.exp (α * (∑ p ∈ S, w p)) =
          ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (-Complex.exp (α * w p)) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_neg]
      rw [hprod_sum, ← Finset.prod_one_add]
      refine Finset.prod_congr rfl fun p _ => ?_
      ring
    · intro S _
      exact (continuous_const.mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp
            (continuous_const.max (continuous_id.sub continuous_const))))).intervalIntegrable 0 1
  rw [hfc, norm_mul, mul_pow, norm_div, norm_one, norm_pow, div_pow, one_pow]
  have hnorm_α : ‖α‖ = 2 * Real.pi * (m.natAbs : ℝ) := by
    simp only [α, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_intCast, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos,
      Nat.cast_natAbs, Int.cast_abs]
  have hnorm_α4 : (‖α‖ ^ 2) ^ 2 = 16 * Real.pi ^ 4 * (m.natAbs : ℝ) ^ 4 := by
    rw [hnorm_α]
    ring
  rw [hnorm_α4, norm_prod, ← Finset.prod_pow]
  have hprod_eq : ∏ p ∈ n.primeFactors, ‖(1 : ℂ) - Complex.exp (α * w p)‖ ^ 2 =
      sinProd N m.natAbs n := by
    unfold sinProd
    refine Finset.prod_congr rfl fun p _ => ?_
    have harg : α * w p = -(2 : ℂ) * (Real.pi : ℂ) *
        (((m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [α, w]
      push_cast
      ring
    rw [harg, norm_one_sub_exp_neg_two_pi_I_sq]
    have hsin_sq : (Real.sin (Real.pi * ((m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)))) ^ 2 =
        (Real.sin (Real.pi * (m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 := by
      rcases Int.natAbs_eq m with hmpos | hmneg
      · have hcast : (m : ℝ) = (m.natAbs : ℝ) := by
          conv_lhs => rw [hmpos]
          simp
        rw [hcast]
        congr 2; ring
      · have hcast : (m : ℝ) = -(m.natAbs : ℝ) := by
          conv_lhs => rw [hmneg]
          simp
        rw [hcast]
        have hneg : Real.pi * (-(m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) =
            -(Real.pi * (m.natAbs : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) := by ring
        rw [hneg, Real.sin_neg, neg_sq]
    rw [hsin_sq]
  rw [hprod_eq]
  ring

private lemma sq_integral_abs_le_integral_sq {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ z in (0 : ℝ)..(1 : ℝ), |u z|) ^ 2 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2 := by
  let I1 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), |u z|
  let I2 : ℝ := ∫ z in (0 : ℝ)..(1 : ℝ), (u z) ^ 2
  have hnn : 0 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), (|u z| - I1) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun z _ => sq_nonneg _
  have hexpand : ∀ z : ℝ, (|u z| - I1) ^ 2 = (u z) ^ 2 - 2 * I1 * |u z| + I1 ^ 2 := by
    intro z
    have habs2 : |u z| ^ 2 = (u z) ^ 2 := sq_abs (u z)
    linarith [show (|u z| - I1) ^ 2 = |u z| ^ 2 - 2 * I1 * |u z| + I1 ^ 2 by ring]
  simp_rw [hexpand] at hnn
  have h1 : IntervalIntegrable (fun z => (u z) ^ 2) MeasureTheory.volume 0 1 :=
    (hu.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun z => 2 * I1 * |u z|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hu.abs).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ => I1 ^ 2) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  change 0 ≤ I2 - 2 * I1 * I1 + (1 - 0) * I1 ^ 2 at hnn
  linarith

private lemma sum_Ico_one_two_pow (J : ℕ) (u : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ J), u k =
      ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), u k := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    have h2 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)
    exact (Finset.sum_Ico_consecutive u h1 h2).symm

private lemma sum_range_inv_fourth_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 4 ≤ 2 / (M : ℝ) ^ 3 := by
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ K =>
    have haux : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 4 ≤
          1 / (M : ℝ) ^ 4 + 1 / (M : ℝ) ^ 3 - 1 / ((m + M : ℕ) : ℝ) ^ 3 := by
      intro m
      induction m with
      | zero =>
        simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hx : (1 : ℝ) ≤ ((m + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + M)
        have hstep : (1 : ℝ) / (((m + 1 + M : ℕ) : ℝ) ^ 4) ≤
            1 / ((m + M : ℕ) : ℝ) ^ 3 - 1 / ((m + 1 + M : ℕ) : ℝ) ^ 3 := by
          have hcast : ((m + 1 + M : ℕ) : ℝ) = ((m + M : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          set x : ℝ := ((m + M : ℕ) : ℝ)
          have hxpos : 0 < x := by linarith
          have hx1pos : 0 < x + 1 := by linarith
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff : (1 * (x + 1) ^ 3 - x ^ 3 * 1) * (x + 1) ^ 4 - 1 * (x ^ 3 * (x + 1) ^ 3) =
              (x + 1) ^ 3 * (2 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1) := by ring
          have hnonneg : 0 ≤ (x + 1) ^ 3 * (2 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1) := by positivity
          linarith
        linarith
    have h1 := haux K
    have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM4 : (1 : ℝ) / (M : ℝ) ^ 4 ≤ 1 / (M : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hM3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
      have hpow4 : (M : ℝ) ^ 4 = (M : ℝ) ^ 3 * (M : ℝ) := by ring
      nlinarith
    have htail_nn : (0 : ℝ) ≤ 1 / ((K + M : ℕ) : ℝ) ^ 3 := by positivity
    have htwo : (1 : ℝ) / (M : ℝ) ^ 3 + 1 / (M : ℝ) ^ 3 = 2 / (M : ℝ) ^ 3 := by ring
    linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h3 : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  nlinarith

private lemma sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    calc
      Real.sqrt (f a + ∑ i ∈ t, f i)
        ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ t, f i) :=
          sqrt_add_le_sqrt_add_sqrt ha (Finset.sum_nonneg ht)
      _ ≤ Real.sqrt (f a) + ∑ i ∈ t, Real.sqrt (f i) := by
          linarith [ih ht]

end FourierParseval

theorem hingeInt_le_dyadic_sum (N n J : ℕ) (hN : 2 ≤ N) (hn2 : 2 ≤ n) (hnN : n < N)
    (hcard : 3 ≤ n.primeFactors.card) :
    hingeInt N n ≤
      (∑ j ∈ Finset.range J, Real.sqrt (dyadicBlock N j n)) +
        (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  let fC : ℝ → ℂ := fun z => (Dfun N n z : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp (Dfun_continuous N n)
  have hL2 : MeasureTheory.MemLp fC 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine MeasureTheory.MemLp.of_bound hfC_cont.aestronglyMeasurable
      ((2 : ℝ) ^ n.primeFactors.card) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_Dfun_le_two_pow N n hN (by omega) hz.2
  have hparseval := hasSum_sq_fourierCoeffOn hab hL2
  have hL2_eq : ∫ z in (0 : ℝ)..(1 : ℝ), (Dfun N n z) ^ 2 =
      ∑' m : ℤ, ‖fourierCoeffOn hab fC m‖ ^ 2 := by
    have htsum := hparseval.tsum_eq
    simp only [sub_zero, inv_one, one_smul] at htsum
    rw [htsum]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let h : ℤ → ℝ := fun m => ‖fourierCoeffOn hab fC m‖ ^ 2
  have hh_summable : Summable h := hparseval.summable
  have hh0 : h 0 = 0 := by
    dsimp only [h, fC]
    rw [fourierCoeffOn_Dfun_zero N n hN hn2 hnN hcard]
    norm_num
  have hh_pos : Summable (fun k : ℕ => h (k : ℤ)) :=
    hh_summable.comp_injective Nat.cast_injective
  have hh_neg : Summable (fun k : ℕ => h (-(k + 1 : ℤ))) :=
    hh_summable.comp_injective (fun a b hab' => by omega)
  have htsum_int : ∑' m : ℤ, h m = ∑' k : ℕ, 2 * h (k : ℤ) := by
    rw [tsum_of_nat_of_neg_add_one hh_pos hh_neg]
    have hneg_eq : (fun k : ℕ => h (-(k + 1 : ℤ))) = (fun k : ℕ => h ((k + 1 : ℕ) : ℤ)) := by
      ext k
      simp only [h]
      have hm1 : (-(k + 1 : ℤ)) ≠ 0 := by omega
      have hm2 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [norm_sq_fourierCoeffOn_Dfun_nonzero N n hN hn2 hnN hcard _ hm1,
        norm_sq_fourierCoeffOn_Dfun_nonzero N n hN hn2 hnN hcard _ hm2]
      have habs : (-(k + 1 : ℤ)).natAbs = ((k + 1 : ℕ) : ℤ).natAbs := by omega
      rw [habs]
    rw [hneg_eq]
    have hshift : ∑' k : ℕ, h ((k + 1 : ℕ) : ℤ) = ∑' k : ℕ, h (k : ℤ) := by
      have h0 := hh_pos.tsum_eq_zero_add
      rw [Nat.cast_zero, hh0, zero_add] at h0
      exact h0.symm
    rw [hshift, tsum_mul_left]
    ring
  let g : ℕ → ℝ := fun k => 2 * h (k : ℤ)
  have hg_summable : Summable g := hh_pos.mul_left 2
  have hg0 : g 0 = 0 := by simp [g, hh0]
  have hg_nonzero : ∀ k : ℕ, k ≠ 0 →
      g k = sinProd N k n / (8 * Real.pi ^ 4 * (k : ℝ) ^ 4) := by
    intro k hk
    simp only [g, h]
    have hkZ : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
    rw [norm_sq_fourierCoeffOn_Dfun_nonzero N n hN hn2 hnN hcard (k : ℤ) hkZ,
      Int.natAbs_natCast]
    ring
  have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 4 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hpow4 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  let M : ℕ := 2 ^ J
  have hM_ge : 1 ≤ M := Nat.one_le_pow J 2 (by norm_num)
  have hsplit : ∑' k : ℕ, g k = (∑ k ∈ Finset.range M, g k) + ∑' k : ℕ, g (k + M) :=
    (hg_summable.sum_add_tsum_nat_add M).symm
  have hhead : ∑ k ∈ Finset.range M, g k ≤ ∑ j ∈ Finset.range J, dyadicBlock N j n := by
    have hrange_eq : ∑ k ∈ Finset.range M, g k = ∑ k ∈ Finset.Ico 1 M, g k := by
      have h01 : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h01, Finset.sum_insert (by simp), hg0, zero_add]
    rw [hrange_eq, sum_Ico_one_two_pow J g]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold dyadicBlock
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : 1 ≤ k := by
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      exact le_trans h2j (Finset.mem_Ico.mp hk).1
    rw [hg_nonzero k (by omega)]
    have hsp_nn : 0 ≤ sinProd N k n := sinProd_nonneg N k n
    have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
    have h8pi4 : (1 : ℝ) ≤ 8 * Real.pi ^ 4 := by linarith
    have hdenom : (k : ℝ) ^ 4 ≤ 8 * Real.pi ^ 4 * (k : ℝ) ^ 4 := by nlinarith
    exact div_le_div_of_nonneg_left hsp_nn hk4_pos hdenom
  have htail : ∑' k : ℕ, g (k + M) ≤ (4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3 := by
    have hg_shift : Summable (fun k : ℕ => g (k + M)) :=
      (summable_nat_add_iff M).mpr hg_summable
    refine le_of_tendsto hg_shift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun K => ?_)
    have hbound1 : ∑ k ∈ Finset.range K, g (k + M) ≤
        ((4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4)) *
          ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hg_nonzero (k + M) (by omega)]
      have hsp := sinProd_le_four_pow N (k + M) n
      have hdenom_pos : (0 : ℝ) < 8 * Real.pi ^ 4 * ((k + M : ℕ) : ℝ) ^ 4 := by positivity
      calc
        sinProd N (k + M) n / (8 * Real.pi ^ 4 * ((k + M : ℕ) : ℝ) ^ 4)
          ≤ (4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4 * ((k + M : ℕ) : ℝ) ^ 4) :=
            div_le_div_of_nonneg_right hsp hdenom_pos.le
        _ = (4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4) *
              (1 / ((k + M : ℕ) : ℝ) ^ 4) := by ring
    have hbound2 := sum_range_inv_fourth_le M K hM_ge
    have hcoeff_nn : 0 ≤ (4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4) := by positivity
    have hbound3 : ((4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4)) * (2 / (M : ℝ) ^ 3) ≤
        (4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3 := by
      have hrew : ((4 : ℝ) ^ n.primeFactors.card / (8 * Real.pi ^ 4)) * (2 / (M : ℝ) ^ 3) =
          ((4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3) / (4 * Real.pi ^ 4) := by ring
      rw [hrew]
      exact div_le_self (by positivity) hpi4
    exact le_trans hbound1 (le_trans (mul_le_mul_of_nonneg_left hbound2 hcoeff_nn) hbound3)
  have hI2_le : ∫ z in (0 : ℝ)..(1 : ℝ), (Dfun N n z) ^ 2 ≤
      (∑ j ∈ Finset.range J, dyadicBlock N j n) +
        (4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3 := by
    rw [hL2_eq]
    change ∑' m : ℤ, h m ≤ _
    rw [htsum_int]
    change ∑' k : ℕ, g k ≤ _
    rw [hsplit]
    linarith
  have hhinge_le_I1 : hingeInt N n ≤ ∫ z in (0 : ℝ)..(1 : ℝ), |Dfun N n z| := by
    unfold hingeInt
    exact integral_subinterval_le (Dfun_continuous N n).abs (fun z => abs_nonneg _)
  have hI1_le_sqrt : ∫ z in (0 : ℝ)..(1 : ℝ), |Dfun N n z| ≤
      Real.sqrt (∫ z in (0 : ℝ)..(1 : ℝ), (Dfun N n z) ^ 2) := by
    have hI1_nn : 0 ≤ ∫ z in (0 : ℝ)..(1 : ℝ), |Dfun N n z| :=
      intervalIntegral.integral_nonneg (by norm_num) fun z _ => abs_nonneg _
    rw [← Real.sqrt_sq hI1_nn]
    exact Real.sqrt_le_sqrt (sq_integral_abs_le_integral_sq (Dfun_continuous N n))
  have hsqrt_tail : Real.sqrt ((4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3) =
      (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) := by
    have hrhs_nn : 0 ≤ (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) := by
      positivity
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hrhs_nn]
    rw [mul_pow]
    have h1 : ((2 : ℝ) ^ n.primeFactors.card) ^ 2 = (4 : ℝ) ^ n.primeFactors.card := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h2 : ((2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) ^ 2 = ((M : ℝ) ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(3 : ℝ) / 2 * (J : ℝ) * ((2 : ℕ) : ℝ) = -((3 * J : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      congr 1
      simp only [M]
      push_cast
      rw [← pow_mul, mul_comm]
    rw [h1, h2, div_eq_mul_inv]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, dyadicBlock N j n :=
    Finset.sum_nonneg fun j _ => dyadicBlock_nonneg N j n
  calc
    hingeInt N n
      ≤ ∫ z in (0 : ℝ)..(1 : ℝ), |Dfun N n z| := hhinge_le_I1
    _ ≤ Real.sqrt (∫ z in (0 : ℝ)..(1 : ℝ), (Dfun N n z) ^ 2) := hI1_le_sqrt
    _ ≤ Real.sqrt ((∑ j ∈ Finset.range J, dyadicBlock N j n) +
          (4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3) :=
        Real.sqrt_le_sqrt hI2_le
    _ ≤ Real.sqrt (∑ j ∈ Finset.range J, dyadicBlock N j n) +
          Real.sqrt ((4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3) :=
        sqrt_add_le_sqrt_add_sqrt hsum_nn (by positivity)
    _ ≤ (∑ j ∈ Finset.range J, Real.sqrt (dyadicBlock N j n)) +
          Real.sqrt ((4 : ℝ) ^ n.primeFactors.card / (M : ℝ) ^ 3) := by
        linarith [sqrt_finset_sum_le (Finset.range J) (fun j => dyadicBlock N j n)
          (fun j _ => dyadicBlock_nonneg N j n)]
    _ = (∑ j ∈ Finset.range J, Real.sqrt (dyadicBlock N j n)) +
          (2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) := by
        rw [hsqrt_tail]

end Conjectures.Goldbach.AlpogeAquilaHighRank

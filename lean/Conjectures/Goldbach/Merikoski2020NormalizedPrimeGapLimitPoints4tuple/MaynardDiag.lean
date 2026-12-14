import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.WeightAsymp
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.GrhConv

open Finset BigOperators

namespace Merikoski4

/-!
High-precision (`1 ± 10⁻⁷`) diagonalization of `Q1` and `Q2` for `W_z = primorial zStar * Wbad`,
plus general-modulus `S1_sum_approx_gen` and `S2_lower_bound_gen` for `W' ∣ W_z`.
-/

lemma coprime_primorial_of_coprime_Wz {zStar Wbad d : ℕ} (h : Nat.Coprime d (Wz zStar Wbad)) :
    Nat.Coprime d (TZPS.primorial zStar) :=
  h.coprime_dvd_right (dvd_mul_right _ _)

lemma sum_inv_totient_sq_gt1_Wz_le {zStar Wbad R : ℕ} (hz : 10 ≤ zStar) :
    (∑ d ∈ (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (Wz zStar Wbad)),
      (1 : ℝ) / ((d.totient : ℝ) ^ 2)) ≤ 8 / (zStar : ℝ) := by
  have hsub : (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (Wz zStar Wbad)) ⊆
      (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (TZPS.primorial zStar)) := by
    intro d hd
    obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hI, hsq, coprime_primorial_of_coprime_Wz hcop⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have h1 := TZPS.sum_inv_totient2_sq_gt1_le (D := zStar) (R := R) hz
  refine (Finset.sum_le_sum fun d hd => ?_).trans h1
  obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hd
  have hge3 : ∀ p ∈ d.primeFactors, 3 ≤ p := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    have hp_le : p ≤ zStar := by omega
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd ((TZPS.prime_dvd_primorial_iff hpp).mpr hp_le))
  have ht2_pos : 0 < TZPS.totient2 d := by
    unfold TZPS.totient2
    exact Finset.prod_pos fun p hp => by have := hge3 p hp; omega
  have hle : (TZPS.totient2 d : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast TZPS.totient2_le_totient hsq
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)

lemma sum_inv_totient2_sq_gt1_Wz_le {zStar Wbad R : ℕ} (hz : 10 ≤ zStar) :
    (∑ d ∈ (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (Wz zStar Wbad)),
      (1 : ℝ) / ((TZPS.totient2 d : ℝ) ^ 2)) ≤ 8 / (zStar : ℝ) := by
  have hsub : (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (Wz zStar Wbad)) ⊆
      (Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d (TZPS.primorial zStar)) := by
    intro d hd
    obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hI, hsq, coprime_primorial_of_coprime_Wz hcop⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (TZPS.sum_inv_totient2_sq_gt1_le (D := zStar) (R := R) hz)

/-! ### Squarefree LCM helpers for `(g, s)` diagonalization -/

lemma squarefree_lcm_two_M {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle2 : 2 ≤ (Nat.lcm a b).factorization p := (hp.pow_dvd_iff_le_factorization hne).mp (by simpa [sq] using hpp)
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hle2
  rcases le_max_iff.mp hle2 with ha2 | hb2
  · exact (Nat.squarefree_iff_prime_squarefree.mp ha p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr ha2)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hb p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr hb2)

lemma squarefree_finset_lcm_M {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Squarefree (f x)) : Squarefree (s.lcm f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    exact squarefree_lcm_two_M (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma coprime_finset_lcm_M {α : Type*} {W : ℕ} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, Nat.Coprime (f x) W) : Nat.Coprime (s.lcm f) W :=
  (Nat.Coprime.prod_left hf).coprime_dvd_left (Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem f hx)

lemma finset_lcm_eq_prod_of_pairwise_coprime {α : Type*} (s : Finset α) (f : α → ℕ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (f x) (f y)) :
    s.lcm f = ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha,
      ih (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)]
    exact Nat.Coprime.lcm_eq_mul (Nat.Coprime.prod_right fun y hy =>
      hcop a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy)))

lemma finset_totient_prod_of_pairwise_coprime {α : Type*} (s : Finset α) (f : α → ℕ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (f x) (f y)) :
    (∏ x ∈ s, f x).totient = ∏ x ∈ s, (f x).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Nat.totient_mul (Nat.Coprime.prod_right fun y hy =>
        hcop a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy))),
      ih (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)]

/-! ### High-precision `Q1` diagonalization (`|Q1 - D_sqf| ≤ (16 K² / zStar) * D_sqf`) -/

private def SBox1 (K R W : ℕ) : Finset (Fin K × Fin K → ℕ) :=
  Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1})

private def tup1A {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (i : Fin K) : ℕ :=
  Nat.lcm (g i) (Finset.univ.lcm (fun j : Fin K => s (i, j)))

private def tup1B {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (j : Fin K) : ℕ :=
  Nat.lcm (g j) (Finset.univ.lcm (fun i : Fin K => s (i, j)))

private lemma tup1A_dvd_iff {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (d : Fin K → ℕ) :
    (∀ i : Fin K, tup1A g s i ∣ d i) ↔
      (∀ i : Fin K, g i ∣ d i) ∧ (∀ p : Fin K × Fin K, s p ∣ d p.1) := by
  constructor
  · intro h
    refine ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun p => ?_⟩
    exact ((Finset.dvd_lcm (Finset.mem_univ p.2)).trans (Nat.dvd_lcm_right _ _)).trans (h p.1)
  · rintro ⟨hg, hs⟩ i
    exact Nat.lcm_dvd (hg i) (Finset.lcm_dvd fun j _ => hs (i, j))

private lemma tup1B_dvd_iff {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (e : Fin K → ℕ) :
    (∀ j : Fin K, tup1B g s j ∣ e j) ↔
      (∀ j : Fin K, g j ∣ e j) ∧ (∀ p : Fin K × Fin K, s p ∣ e p.2) := by
  constructor
  · intro h
    refine ⟨fun j => (Nat.dvd_lcm_left _ _).trans (h j), fun p => ?_⟩
    exact ((Finset.dvd_lcm (Finset.mem_univ p.1)).trans (Nat.dvd_lcm_right _ _)).trans (h p.2)
  · rintro ⟨hg, hs⟩ j
    exact Nat.lcm_dvd (hg j) (Finset.lcm_dvd fun i _ => hs (i, j))

private lemma sum_totient_common_divisors_CoordSqf {R W a b : ℕ}
    (ha : a ∈ TZPS.CoordSqf R W) (hb : b ∈ TZPS.CoordSqf R W) :
    (∑ g ∈ (TZPS.CoordSqf R W).filter (fun g => g ∣ a ∧ g ∣ b), (g.totient : ℝ)) =
      ((Nat.gcd a b : ℕ) : ℝ) := by
  have ha' := TZPS.mem_CoordSqf_iff.mp ha
  have hg_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
  have hfeq : (TZPS.CoordSqf R W).filter (fun g => g ∣ a ∧ g ∣ b) = (Nat.gcd a b).divisors := by
    ext g
    simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans ha'.2.1,
        TZPS.squarefree_of_dvd ha'.2.2.1 h1, ha'.2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
  rw [hfeq]; exact_mod_cast Nat.sum_totient (Nat.gcd a b)

private lemma abs_moebius_eq_one_of_sqf {n : ℕ} (h : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
  have hsq := TZPS.moebius_sq_of_squarefree h
  nlinarith only [sq_abs (ArithmeticFunction.moebius n : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius n : ℝ)]

/-- High-precision diagonalization of `Q1 K R (Wz zStar Wbad) (lambdaOfY y)` for `y` supported on `TupleBox`. -/
lemma Q1_tight_bounds {K R zStar Wbad : ℕ}
    (hR : 1 ≤ R) (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    (1 - 1 / (10 ^ 7 : ℝ)) * TZPS.D_sqf K R (Wz zStar Wbad) y ≤
      TZPS.Q1 K R (Wz zStar Wbad) (TZPS.lambdaOfY K R (Wz zStar Wbad) y) ∧
    TZPS.Q1 K R (Wz zStar Wbad) (TZPS.lambdaOfY K R (Wz zStar Wbad) y) ≤
      (1 + 1 / (10 ^ 7 : ℝ)) * TZPS.D_sqf K R (Wz zStar Wbad) y := by
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  have hz10 : 10 ≤ zStar := by omega
  have h1_mem : (1 : ℕ) ∈ TZPS.CoordSqf R W := TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
  have hy_sqf_supp : ∀ r, r ∉ TZPS.SqfTupleBox K R W → y r = 0 := fun r hr =>
    hy_supp r (fun htb => hr (Finset.mem_filter.mp htb).1)
  -- Step 1: Restrict `Q1` from `SqfTupleBox` to `TupleBox` (since `lam = 0` outside `TupleBox`)
  have hQ1_tb : TZPS.Q1 K R W lam =
      ∑ d ∈ TZPS.TupleBox K R W, ∑ e ∈ TZPS.TupleBox K R W,
        if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))
        else 0 := by
    unfold TZPS.Q1
    have hsub : TZPS.TupleBox K R W ⊆ TZPS.SqfTupleBox K R W := Finset.filter_subset _ _
    have houter : (∑ d ∈ TZPS.SqfTupleBox K R W, ∑ e ∈ TZPS.SqfTupleBox K R W,
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0) =
        ∑ d ∈ TZPS.TupleBox K R W, ∑ e ∈ TZPS.TupleBox K R W,
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0 := by
      refine (Finset.sum_subset hsub fun d _ hnd => Finset.sum_eq_zero fun e _ => ?_).symm.trans
        (Finset.sum_congr rfl fun d _ => (Finset.sum_subset hsub fun e _ hne => ?_).symm)
      · have h0 : lam d = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd; simp [h0]
      · have h0 : lam e = 0 := TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hne; simp [h0]
    rw [houter]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    have hdp := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hd).2.1
    have hep := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp he).2.1
    have hiff : (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v)) ↔
        (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) := by
      constructor
      · intro h u v hne; exact ((h u v hne).coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_left _ _)
      · intro h u v hne
        exact ((hdp u v hne).mul_right (h u v hne)).mul_left ((h v u hne.symm).symm.mul_right (hep u v hne))
    simp only [hiff]
  -- Step 2: Expand `1_{d u ⊥ e v} / ∏ lcm(d i, e i)` over `(g, s) ∈ SqfTupleBox × SBox1` and invert `lam -> y`
  have hQ1_gs : TZPS.Q1 K R W lam =
      ∑ g ∈ TZPS.TupleBox K R W, ∑ s ∈ SBox1 K R W,
        if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0 := by
    rw [hQ1_tb]
    have hpt : ∀ d ∈ TZPS.TupleBox K R W, ∀ e ∈ TZPS.TupleBox K R W,
        (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0) =
        (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
          ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
            if (∀ i : Fin K, tup1A g s i ∣ d i) ∧ (∀ j : Fin K, tup1B g s j ∣ e j) then
              (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
            else 0 := fun d hd e he => by
      have hd_sq := (Finset.mem_filter.mp hd).1
      have he_sq := (Finset.mem_filter.mp he).1
      have hd' := TZPS.mem_SqfTupleBox_iff.mp hd_sq
      have he' := TZPS.mem_SqfTupleBox_iff.mp he_sq
      have hfactor : (∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
            if (∀ i : Fin K, tup1A g s i ∣ d i) ∧ (∀ j : Fin K, tup1B g s j ∣ e j) then
              (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
            else 0) =
          (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) *
            (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) := by
        have h1 : ∀ g ∈ TZPS.SqfTupleBox K R W, ∀ s ∈ SBox1 K R W,
            (if (∀ i, tup1A g s i ∣ d i) ∧ (∀ j, tup1B g s j ∣ e j) then
              (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
            else 0) =
            (∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) *
              (∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) := fun g _ s _ => by
          have hcond : ((∀ i, tup1A g s i ∣ d i) ∧ (∀ j, tup1B g s j ∣ e j)) ↔
              (∀ i, g i ∣ d i ∧ g i ∣ e i) ∧ (∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2) := by
            rw [tup1A_dvd_iff, tup1B_dvd_iff]
            exact ⟨fun ⟨⟨a, b⟩, ⟨c, f⟩⟩ => ⟨fun i => ⟨a i, c i⟩, fun p => ⟨b p, f p⟩⟩,
              fun ⟨a, b⟩ => ⟨⟨fun i => (a i).1, fun p => (b p).1⟩, ⟨fun j => (a j).2, fun p => (b p).2⟩⟩⟩
          split_ifs with hc
          · obtain ⟨ha, hb⟩ := hcond.mp hc
            congr 1
            · exact Finset.prod_congr rfl fun i _ => by simp [ha i]
            · exact Finset.prod_congr rfl fun p _ => by simp [hb p]
          · by_cases hga : ∀ i, g i ∣ d i ∧ g i ∣ e i
            · have hns : ¬ ∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2 := fun h => hc (hcond.mpr ⟨hga, h⟩)
              obtain ⟨p0, hp0⟩ := not_forall.mp hns
              rw [Finset.prod_eq_zero (Finset.mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
            · obtain ⟨i0, hi0⟩ := not_forall.mp hga
              rw [Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
        rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s hs => h1 g hg s hs]
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
        congr 1
        · rw [TZPS.SqfTupleBox, ← Finset.prod_univ_sum (t := fun _ : Fin K => TZPS.CoordSqf R W)
            (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (x.totient : ℝ) else 0)]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          exact sum_totient_common_divisors_CoordSqf (Fintype.mem_piFinset.mp hd_sq i) (Fintype.mem_piFinset.mp he_sq i)
        · rw [SBox1, ← Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1})
            (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
          refine Finset.prod_congr rfl fun p _ => ?_
          by_cases hne : p.1 ≠ p.2
          · rw [if_pos hne, if_pos hne, ← Finset.sum_filter]
            exact TZPS.sum_moebius_common_divisors_CoordSqf (Fintype.mem_piFinset.mp hd_sq p.1) (Fintype.mem_piFinset.mp he_sq p.2)
          · simp [hne]
      rw [hfactor]
      have hgcd_lcm : ∀ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ) / ((d i : ℝ) * (e i : ℝ)) =
          1 / ((Nat.lcm (d i) (e i) : ℕ) : ℝ) := fun i => by
        have hgl : ((Nat.gcd (d i) (e i) : ℕ) : ℝ) * ((Nat.lcm (d i) (e i) : ℕ) : ℝ) = (d i : ℝ) * (e i : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
        have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (show d i ≠ 0 by have := (hd' i).1; omega)
        have hei : (e i : ℝ) ≠ 0 := by exact_mod_cast (show e i ≠ 0 by have := (he' i).1; omega)
        have hli : ((Nat.lcm (d i) (e i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega)
        field_simp [hdi, hei, hli]; linarith
      by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
      · have hprod1 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 1 :=
          Finset.prod_eq_one fun p _ => by by_cases hne : p.1 ≠ p.2 <;> simp [hne, hcop]
        rw [if_pos hcop, hprod1, mul_one]
        have hre : (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
              (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) =
            lam d * lam e * ∏ i : Fin K, (((Nat.gcd (d i) (e i) : ℕ) : ℝ) / ((d i : ℝ) * (e i : ℝ))) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
        rw [hre, Finset.prod_congr rfl fun i _ => hgcd_lcm i, Finset.prod_div_distrib, Finset.prod_const_one]; ring
      · have hnot : ¬ ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) := hcop
        push Not at hcop
        obtain ⟨u0, v0, hne, hnc⟩ := hcop
        have hprod0 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (u0, v0)) (by simp [hne, hnc])
        rw [if_neg hnot, hprod0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hpt d hd e he]
    -- Swap `(d, e)` and `(g, s)` sums
    have hswap : (∑ d ∈ TZPS.TupleBox K R W, ∑ e ∈ TZPS.TupleBox K R W,
          (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
            ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
              if (∀ i : Fin K, tup1A g s i ∣ d i) ∧ (∀ j : Fin K, tup1B g s j ∣ e j) then
                (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
              else 0) =
        ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (∑ d ∈ (TZPS.SqfTupleBox K R W).filter (fun d => ∀ i, tup1A g s i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) *
            (∑ e ∈ (TZPS.SqfTupleBox K R W).filter (fun e => ∀ j, tup1B g s j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) := by
      have hdist : ∀ d ∈ TZPS.TupleBox K R W, ∀ e ∈ TZPS.TupleBox K R W,
          (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
            (∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
              if (∀ i : Fin K, tup1A g s i ∣ d i) ∧ (∀ j : Fin K, tup1B g s j ∣ e j) then
                (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
              else 0) =
          ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W,
            (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
              (if ∀ i, tup1A g s i ∣ d i then lam d / (∏ i : Fin K, (d i : ℝ)) else 0) *
              (if ∀ j, tup1B g s j ∣ e j then lam e / (∏ j : Fin K, (e j : ℝ)) else 0) := fun d _ e _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : ∀ i, tup1A g s i ∣ d i <;> by_cases h2 : ∀ j, tup1B g s j ∣ e j
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
        · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
        · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
      rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hdist d hd e he]
      calc _ = ∑ d ∈ TZPS.TupleBox K R W, ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W, ∑ e ∈ TZPS.TupleBox K R W, _ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = ∑ g ∈ TZPS.SqfTupleBox K R W, ∑ s ∈ SBox1 K R W, ∑ d ∈ TZPS.TupleBox K R W, ∑ e ∈ TZPS.TupleBox K R W, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
            rw [← Finset.mul_sum, ← Finset.sum_filter]
            have hd_eq : (∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => ∀ i, tup1A g s i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) =
                ∑ d ∈ (TZPS.SqfTupleBox K R W).filter (fun d => ∀ i, tup1A g s i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ)) := by
              refine Finset.sum_subset (fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩) fun d hd hnd => ?_
              have hnt : d ∉ TZPS.TupleBox K R W := fun ht => hnd (Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hd).2⟩)
              dsimp only [lam]; rw [TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnt, zero_div]
            have he_eq : (∑ e ∈ (TZPS.TupleBox K R W).filter (fun e => ∀ j, tup1B g s j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) =
                ∑ e ∈ (TZPS.SqfTupleBox K R W).filter (fun e => ∀ j, tup1B g s j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ)) := by
              refine Finset.sum_subset (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) fun e he hne => ?_
              have hnt : e ∉ TZPS.TupleBox K R W := fun ht => hne (Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp he).2⟩)
              dsimp only [lam]; rw [TZPS.lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnt, zero_div]
            rw [hd_eq, he_eq]
    rw [hswap]
    have hinv : ∀ g ∈ TZPS.SqfTupleBox K R W, ∀ s ∈ SBox1 K R W,
        (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
          (∑ d ∈ (TZPS.SqfTupleBox K R W).filter (fun d => ∀ i, tup1A g s i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) *
          (∑ e ∈ (TZPS.SqfTupleBox K R W).filter (fun e => ∀ j, tup1B g s j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) =
        if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0 := fun g hg s hs => by
      have hg' := TZPS.mem_SqfTupleBox_iff.mp hg
      have hs' : ∀ p : Fin K × Fin K, s p ∈ TZPS.CoordSqf R W := fun p => by
        have hp := Fintype.mem_piFinset.mp hs p
        split_ifs at hp; exact hp; exact (Finset.mem_singleton.mp hp) ▸ h1_mem
      have ha_sq : ∀ i, Squarefree (tup1A g s i) := fun i =>
        squarefree_lcm_two_M (hg' i).2.2.1 (squarefree_finset_lcm_M _ _ fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs' (i, j))).2.2.1)
      have ha_cop : ∀ i, Nat.Coprime (tup1A g s i) W := fun i =>
        ((hg' i).2.2.2.mul_left (coprime_finset_lcm_M _ _ fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs' (i, j))).2.2.2)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hb_sq : ∀ j, Squarefree (tup1B g s j) := fun j =>
        squarefree_lcm_two_M (hg' j).2.2.1 (squarefree_finset_lcm_M _ _ fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs' (i, j))).2.2.1)
      have hb_cop : ∀ j, Nat.Coprime (tup1B g s j) W := fun j =>
        ((hg' j).2.2.2.mul_left (coprime_finset_lcm_M _ _ fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs' (i, j))).2.2.2)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      rw [TZPS.sum_lambdaOfY_div_eq y hy_sqf_supp (tup1A g s) (fun i => Nat.pos_of_ne_zero (ha_sq i).ne_zero) ha_sq ha_cop,
          TZPS.sum_lambdaOfY_div_eq y hy_sqf_supp (tup1B g s) (fun j => Nat.pos_of_ne_zero (hb_sq j).ne_zero) hb_sq hb_cop]
      split_ifs with htb
      · rfl
      · by_cases ha : tup1A g s ∈ TZPS.TupleBox K R W
        · have hb : tup1B g s ∉ TZPS.TupleBox K R W := fun h => htb ⟨ha, h⟩
          rw [hy_supp _ hb]; simp
        · rw [hy_supp _ ha]; simp
    rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s hs => hinv g hg s hs]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hng => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with htb
    · exfalso; apply hng
      have hprod_dvd : (∏ i : Fin K, g i) ∣ ∏ i : Fin K, tup1A g s i :=
        Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_left _ _
      have ha_pos : 0 < ∏ i : Fin K, tup1A g s i :=
        Finset.prod_pos fun i _ => (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp htb.1).1 i).1
      exact Finset.mem_filter.mpr ⟨hg, TZPS.squarefree_of_dvd (Finset.mem_filter.mp htb.1).2.1 hprod_dvd,
        (Nat.le_of_dvd ha_pos hprod_dvd).trans (Finset.mem_filter.mp htb.1).2.2⟩
    · rfl
  -- Step 3: Split `s = oneS` (gives exact `D_sqf`) vs `s ≠ oneS` (pairwise-coprime factorization -> ≤ 10⁻⁷ * D_sqf)
  set oneS : Fin K × Fin K → ℕ := fun _ => 1
  have honeS : oneS ∈ SBox1 K R W := by
    rw [SBox1, Fintype.mem_piFinset]; intro p; dsimp only [oneS]; split_ifs; exact h1_mem; exact Finset.mem_singleton_self 1
  have hdiag : (∑ g ∈ TZPS.TupleBox K R W,
        if tup1A g oneS ∈ TZPS.TupleBox K R W ∧ tup1B g oneS ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (oneS p) : ℝ)) *
            (y (tup1A g oneS) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g oneS i) : ℝ) * ((tup1A g oneS i).totient : ℝ))) *
            (y (tup1B g oneS) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g oneS j) : ℝ) * ((tup1B g oneS j).totient : ℝ)))
        else 0) = TZPS.D_sqf K R W y := by
    have h1 : ∀ g ∈ TZPS.TupleBox K R W, tup1A g oneS = g ∧ tup1B g oneS = g := fun g _ => by
      have hl1 : (Finset.univ : Finset (Fin K)).lcm (fun _ => (1 : ℕ)) = 1 :=
        Nat.dvd_one.mp (Finset.lcm_dvd fun _ _ => dvd_refl 1)
      constructor <;> (funext i; simp [tup1A, tup1B, oneS, hl1])
    have h2 : (∑ g ∈ TZPS.TupleBox K R W,
          if tup1A g oneS ∈ TZPS.TupleBox K R W ∧ tup1B g oneS ∈ TZPS.TupleBox K R W then
            (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (oneS p) : ℝ)) *
              (y (tup1A g oneS) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g oneS i) : ℝ) * ((tup1A g oneS i).totient : ℝ))) *
              (y (tup1B g oneS) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g oneS j) : ℝ) * ((tup1B g oneS j).totient : ℝ)))
          else 0) = ∑ g ∈ TZPS.TupleBox K R W, (y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(h1 g hg).1, (h1 g hg).2]
      simp only [hg, and_self, ↓reduceIte, oneS, ArithmeticFunction.moebius_apply_one, Int.cast_one, Finset.prod_const_one, mul_one]
      have hg' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg).1
      have hmu_sq : (∏ i : Fin K, (ArithmeticFunction.moebius (g i) : ℝ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => TZPS.moebius_sq_of_squarefree (hg' i).2.2.1
      have hphi_ne : (∏ i : Fin K, ((g i).totient : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (hg' i).1).ne'
      have hmu_ne : (∏ i : Fin K, (ArithmeticFunction.moebius (g i) : ℝ)) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hmu_sq; norm_num at hmu_sq
      rw [Finset.prod_mul_distrib]
      field_simp [hphi_ne, hmu_ne]
      rw [hmu_sq, mul_one]
    rw [h2]; unfold TZPS.D_sqf
    refine Finset.sum_subset (fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩) fun g hg hng => ?_
    have hnt : g ∉ TZPS.TupleBox K R W := hng
    rw [hy_supp g hnt]; simp
  have hoff_le : |∑ g ∈ TZPS.TupleBox K R W, ∑ s ∈ (SBox1 K R W).erase oneS,
        if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0| ≤ (1 / (10 ^ 7 : ℝ)) * TZPS.D_sqf K R W y := by
    have hterm : ∀ g ∈ TZPS.TupleBox K R W, ∀ s ∈ (SBox1 K R W).erase oneS,
        |if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0| ≤ ((y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) * ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2 := by
      intro g hg s hs
      split_ifs with htb
      · have hsS := (Finset.mem_erase.mp hs).2
        have hg' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg).1
        have ha' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp htb.1).1
        have hb' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp htb.2).1
        have ha_pair := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp htb.1).2.1
        have hb_pair := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp htb.2).2.1
        have hs_sq : ∀ p : Fin K × Fin K, Squarefree (s p) := fun p => by
          have hp := Fintype.mem_piFinset.mp hsS p
          split_ifs at hp; exact (TZPS.mem_CoordSqf_iff.mp hp).2.2.1; exact (Finset.mem_singleton.mp hp) ▸ squarefree_one
        have hs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → s p = 1 := fun p heq => by
          have hp := Fintype.mem_piFinset.mp hsS p; simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, Finset.mem_singleton] at hp; exact hp
        have hs_dvdA : ∀ p : Fin K × Fin K, s p ∣ tup1A g s p.1 := fun p =>
          (Finset.dvd_lcm (Finset.mem_univ p.2)).trans (Nat.dvd_lcm_right _ _)
        have hs_dvdB : ∀ p : Fin K × Fin K, s p ∣ tup1B g s p.2 := fun p =>
          (Finset.dvd_lcm (Finset.mem_univ p.1)).trans (Nat.dvd_lcm_right _ _)
        have hs_cop_g : ∀ p : Fin K × Fin K, ∀ i : Fin K, Nat.Coprime (s p) (g i) := fun p i => by
          by_cases heq : p.1 = p.2
          · rw [hs_diag p heq]; exact Nat.coprime_one_left _
          · by_cases hi : i = p.1
            · subst hi
              exact ((hb_pair p.2 p.1 (Ne.symm heq)).coprime_dvd_left (hs_dvdB p)).coprime_dvd_right (Nat.dvd_lcm_left _ _)
            · exact ((ha_pair p.1 i (Ne.symm hi)).coprime_dvd_left (hs_dvdA p)).coprime_dvd_right (Nat.dvd_lcm_left _ _)
        have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (s p) (s q) := fun p q hne => by
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h => hne (Prod.ext h1 h)
            exact ((hb_pair p.2 q.2 h2).coprime_dvd_left (hs_dvdB p)).coprime_dvd_right (hs_dvdB q)
          · exact ((ha_pair p.1 q.1 h1).coprime_dvd_left (hs_dvdA p)).coprime_dvd_right (hs_dvdA q)
        have hphiA : (∏ i : Fin K, ((tup1A g s i).totient : ℝ)) =
            (∏ i : Fin K, ((g i).totient : ℝ)) * ∏ p : Fin K × Fin K, ((s p).totient : ℝ) := by
          have hcoord : ∀ i : Fin K, (tup1A g s i).totient = (g i).totient * ∏ j : Fin K, (s (i, j)).totient := fun i => by
            unfold tup1A
            rw [finset_lcm_eq_prod_of_pairwise_coprime Finset.univ (fun j => s (i, j))
              (fun j1 _ j2 _ hne => hs_pair (i, j1) (i, j2) (fun h => hne (congrArg Prod.snd h))),
              Nat.Coprime.lcm_eq_mul (Nat.Coprime.prod_right fun j _ => (hs_cop_g (i, j) i).symm),
              Nat.totient_mul (Nat.Coprime.prod_right fun j _ => (hs_cop_g (i, j) i).symm),
              finset_totient_prod_of_pairwise_coprime Finset.univ (fun j => s (i, j))
                (fun j1 _ j2 _ hne => hs_pair (i, j1) (i, j2) (fun h => hne (congrArg Prod.snd h)))]
          simp_rw [hcoord, Nat.cast_mul, Nat.cast_prod, Finset.prod_mul_distrib]
          congr 1; exact (Fintype.prod_prod_type (fun p : Fin K × Fin K => ((s p).totient : ℝ))).symm
        have hphiB : (∏ j : Fin K, ((tup1B g s j).totient : ℝ)) =
            (∏ j : Fin K, ((g j).totient : ℝ)) * ∏ p : Fin K × Fin K, ((s p).totient : ℝ) := by
          have hcoord : ∀ j : Fin K, (tup1B g s j).totient = (g j).totient * ∏ i : Fin K, (s (i, j)).totient := fun j => by
            unfold tup1B
            rw [finset_lcm_eq_prod_of_pairwise_coprime Finset.univ (fun i => s (i, j))
              (fun i1 _ i2 _ hne => hs_pair (i1, j) (i2, j) (fun h => hne (congrArg Prod.fst h))),
              Nat.Coprime.lcm_eq_mul (Nat.Coprime.prod_right fun i _ => (hs_cop_g (i, j) j).symm),
              Nat.totient_mul (Nat.Coprime.prod_right fun i _ => (hs_cop_g (i, j) j).symm),
              finset_totient_prod_of_pairwise_coprime Finset.univ (fun i => s (i, j))
                (fun i1 _ i2 _ hne => hs_pair (i1, j) (i2, j) (fun h => hne (congrArg Prod.fst h)))]
          simp_rw [hcoord, Nat.cast_mul, Nat.cast_prod, Finset.prod_mul_distrib]
          congr 1; exact (Fintype.prod_prod_type_right (fun p : Fin K × Fin K => ((s p).totient : ℝ))).symm
        have hyA : y (tup1A g s) ≤ y g := by
          have heq : tup1A g s = fun i => g i * (tup1A g s i / g i) := by
            funext i; exact (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)).symm
          rw [heq]; exact hy_dec g _ fun i => Nat.div_pos (Nat.le_of_dvd (ha' i).1 (Nat.dvd_lcm_left _ _)) (hg' i).1
        have hyB : y (tup1B g s) ≤ y g := by
          have heq : tup1B g s = fun j => g j * (tup1B g s j / g j) := by
            funext j; exact (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)).symm
          rw [heq]; exact hy_dec g _ fun j => Nat.div_pos (Nat.le_of_dvd (hb' j).1 (Nat.dvd_lcm_left _ _)) (hg' j).1
        have habs_mu_s : |∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)| = 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one fun p _ => abs_moebius_eq_one_of_sqf (hs_sq p)
        have habs_mu_A : |∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ)| = 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => abs_moebius_eq_one_of_sqf (ha' i).2.2.1
        have habs_mu_B : |∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ)| = 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one fun j _ => abs_moebius_eq_one_of_sqf (hb' j).2.2.1
        have hphi_g_pos : 0 < ∏ i : Fin K, ((g i).totient : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (hg' i).1
        have hphi_s_pos : 0 < ∏ p : Fin K × Fin K, ((s p).totient : ℝ) := Finset.prod_pos fun p _ => by
          exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hs_sq p).ne_zero)
        simp_rw [Finset.prod_mul_distrib]
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_mul,
          habs_mu_s, habs_mu_A, habs_mu_B, one_mul, one_mul, mul_one,
          abs_of_nonneg (hy_nn _), abs_of_nonneg (hy_nn _),
          abs_of_pos hphi_g_pos, hphiA, hphiB,
          abs_of_pos (mul_pos hphi_g_pos hphi_s_pos)]
        have hre : (∏ i : Fin K, ((g i).totient : ℝ)) *
              (y (tup1A g s) / ((∏ i : Fin K, ((g i).totient : ℝ)) * ∏ p : Fin K × Fin K, ((s p).totient : ℝ))) *
              (y (tup1B g s) / ((∏ j : Fin K, ((g j).totient : ℝ)) * ∏ p : Fin K × Fin K, ((s p).totient : ℝ))) =
            (y (tup1A g s) * y (tup1B g s) / (∏ i : Fin K, ((g i).totient : ℝ))) *
              ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2 := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
          field_simp [hphi_g_pos.ne', hphi_s_pos.ne']
        rw [hre]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hphi_g_pos.le) (Finset.prod_nonneg fun _ _ => by positivity)
        rw [sq]; exact mul_le_mul hyA hyB (hy_nn _) (hy_nn _)
      · rw [abs_zero]; positivity
    have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => hterm g hg s hs))
    simp_rw [← Finset.mul_sum] at hsum1
    rw [← Finset.sum_mul] at hsum1
    have hDg : (∑ g ∈ TZPS.TupleBox K R W, (y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) = TZPS.D_sqf K R W y := by
      unfold TZPS.D_sqf
      refine Finset.sum_subset (fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩) fun g _ hng => ?_
      rw [hy_supp g hng]; simp
    rw [hDg] at hsum1
    have hS_tail : (∑ s ∈ (SBox1 K R W).erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2) ≤ 1 / (10 ^ 7 : ℝ) := by
      have hrew : (∑ s ∈ (SBox1 K R W).erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2) =
          (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) - 1 := by
        have hadd := Finset.add_sum_erase (SBox1 K R W) (fun s => ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2) honeS
        have h1 : (∏ p : Fin K × Fin K, (1 : ℝ) / ((oneS p).totient : ℝ) ^ 2) = 1 := by simp [oneS]
        rw [h1] at hadd
        have hpi : (∑ s ∈ SBox1 K R W, ∏ p : Fin K × Fin K, (1 : ℝ) / ((s p).totient : ℝ) ^ 2) =
            ∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2 := by
          unfold SBox1
          exact (Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1})
            (f := fun (_ : Fin K × Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)).symm
        linarith
      rw [hrew]
      have hcoord : (∑ x ∈ TZPS.CoordSqf R W, (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤ Real.exp (8 / (zStar : ℝ)) := by
        have hsplit_c : TZPS.CoordSqf R W = insert 1 ((Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
          ext x; simp only [TZPS.mem_CoordSqf_iff, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨h1, h2, hsq, hcop⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
            · left; rfl
            · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
            · exact ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
            · exact ⟨by omega, h2, hsq, hcop⟩
        rw [hsplit_c, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
        simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one]
        have ht := sum_inv_totient_sq_gt1_Wz_le (zStar := zStar) (Wbad := Wbad) (R := R) hz10
        linarith [Real.add_one_le_exp (8 / (zStar : ℝ))]
      have hprod_le : (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
          Real.exp (((K * K : ℕ) : ℝ) * (8 / (zStar : ℝ))) := by
        have h1 : (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 then TZPS.CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
            ∏ _p : Fin K × Fin K, Real.exp (8 / (zStar : ℝ)) := by
          refine TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => ?_
          split_ifs
          · exact hcoord
          · simp; exact div_nonneg (by norm_num) (Nat.cast_nonneg zStar)
        refine h1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Real.exp_nat_mul]
      have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
      have harg : ((K * K : ℕ) : ℝ) * (8 / (zStar : ℝ)) ≤ 1 / (2 * (10 ^ 7 : ℝ)) := by
        have hzR : (10 ^ 10 : ℝ) * (((K * K : ℕ) : ℝ) + 1) ≤ (zStar : ℝ) := by exact_mod_cast hz
        rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) (K * K)]
      have hexp : Real.exp (1 / (2 * (10 ^ 7 : ℝ))) - 1 ≤ 1 / (10 ^ 7 : ℝ) := by
        have h1 := Real.add_one_le_exp (-(1 / (2 * (10 ^ 7 : ℝ))))
        have heinv : 1 - 1 / (2 * (10 ^ 7 : ℝ)) ≤ (Real.exp (1 / (2 * (10 ^ 7 : ℝ))))⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / (2 * (10 ^ 7 : ℝ)))).le
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / (2 * (10 ^ 7 : ℝ)))).ne'] at hm; linarith
      exact (sub_le_sub_right (hprod_le.trans (Real.exp_le_exp.mpr harg)) 1).trans hexp
    have hD_nn : 0 ≤ TZPS.D_sqf K R W y := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hS_tail hD_nn).trans_eq (mul_comm _ _))
  rw [hQ1_gs]
  have hsplit : (∑ g ∈ TZPS.TupleBox K R W, ∑ s ∈ SBox1 K R W,
        if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0) =
      TZPS.D_sqf K R W y +
      ∑ g ∈ TZPS.TupleBox K R W, ∑ s ∈ (SBox1 K R W).erase oneS,
        if tup1A g s ∈ TZPS.TupleBox K R W ∧ tup1B g s ∈ TZPS.TupleBox K R W then
          (∏ i : Fin K, ((g i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (y (tup1A g s) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup1A g s i) : ℝ) * ((tup1A g s i).totient : ℝ))) *
            (y (tup1B g s) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup1B g s j) : ℝ) * ((tup1B g s j).totient : ℝ)))
        else 0 := by
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => (Finset.add_sum_erase (SBox1 K R W) _ honeS).symm
  rw [hsplit]
  rw [abs_le] at hoff_le
  constructor <;> linarith

/-- General-modulus `S1` expansion and error bound over `n ∈ Icc X (2*X)` with `n % W' = v0 % W'`,
for `W' ∣ W_z` and shifts `h` satisfying the Rankin pairwise-coprime condition outside `W'`. -/
lemma S1_sum_approx_gen {K R W' W_z X v0 : ℕ} {h : Fin K → ℕ}
    (hW'_pos : 1 ≤ W') (hX : 1 ≤ X)
    (hpair : ∀ n a b (u v : Fin K), u ≠ v → a ∣ n + h u → b ∣ n + h v → Nat.Coprime a W' → Nat.Coprime a b)
    (hW'_dvd : W' ∣ W_z)
    (lam : (Fin K → ℕ) → ℝ) (Supp : Finset (Fin K → ℕ))
    (hSupp_sub : Supp ⊆ TZPS.SqfTupleBox K R W_z)
    (hSupp_zero : ∀ d ∈ TZPS.SqfTupleBox K R W_z, d ∉ Supp → lam d = 0)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ d ∈ Supp, |lam d| ≤ B) :
    |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        (∑ d ∈ TZPS.SqfTupleBox K R W_z, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2) -
      ((X : ℝ) / (W' : ℝ)) * TZPS.Q1 K R W_z lam| ≤
      3 * (Supp.card : ℝ) ^ 2 * B ^ 2 := by
  have hsq_exp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        (∑ d ∈ TZPS.SqfTupleBox K R W_z, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2) =
      ∑ d ∈ TZPS.SqfTupleBox K R W_z, ∑ e ∈ TZPS.SqfTupleBox K R W_z,
        lam d * lam e *
          (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) := by
    have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W'),
        (∑ d ∈ TZPS.SqfTupleBox K R W_z, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2 =
        ∑ d ∈ TZPS.SqfTupleBox K R W_z, ∑ e ∈ TZPS.SqfTupleBox K R W_z,
          if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e else 0 := fun n _ => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : ((∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i :=
        ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
         fun h => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩
      by_cases hd : ∀ i, d i ∣ n + h i
      · by_cases he : ∀ i, e i ∣ n + h i
        · simp [hd, he, hiff.mp ⟨hd, he⟩]
        · simp [hd, he, show ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i from fun h => he (hiff.mpr h).2]
      · simp [hd, show ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i from fun h => hd (hiff.mpr h).1]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact_mod_cast congrArg Finset.card (show ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter
        (fun n => ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) =
      (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) by
        ext n; simp only [Finset.mem_filter]; tauto)
  rw [hsq_exp]; unfold TZPS.Q1
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  have hred2 : (∑ d ∈ Supp, ∑ e ∈ TZPS.SqfTupleBox K R W_z,
        (lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
          (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0))) =
      ∑ d ∈ Supp, ∑ e ∈ Supp,
        (lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
          (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)) := by
    refine Finset.sum_congr rfl fun d _ => ?_; symm
    refine Finset.sum_subset hSupp_sub fun e he hne => by simp [hSupp_zero e he hne]
  have hred_full : (∑ d ∈ TZPS.SqfTupleBox K R W_z, ∑ e ∈ TZPS.SqfTupleBox K R W_z,
        (lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
          (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0))) =
      ∑ d ∈ Supp, ∑ e ∈ Supp,
        (lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
            ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
          (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)) := by
    refine (Finset.sum_subset hSupp_sub fun d hd hnd => Finset.sum_eq_zero fun e _ => by
      simp [hSupp_zero d hd hnd]).symm.trans hred2
  rw [hred_full]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ Supp, ∀ e ∈ Supp,
      |lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
        (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)| ≤
      3 * B ^ 2 := by
    intro d hd e he
    have hd' := TZPS.mem_SqfTupleBox_iff.mp (hSupp_sub hd)
    have he' := TZPS.mem_SqfTupleBox_iff.mp (hSupp_sub he)
    have hlam_bd : |lam d * lam e| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB d hd) (hB e he) (abs_nonneg _) hB_nn
    split_ifs with hcop
    · have hL_pos : ∀ i : Fin K, 1 ≤ Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by have := (hd' i).1; omega) (by have := (he' i).1; omega))
      have hL_copW' : ∀ i : Fin K, Nat.Coprime (Nat.lcm (d i) (e i)) W' := fun i =>
        (((hd' i).2.2.2.coprime_dvd_right hW'_dvd).mul_left ((he' i).2.2.2.coprime_dvd_right hW'_dvd)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) := fun u v hne =>
        (hcop u v hne).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a, ha_lt, ha⟩ := TZPS.crt_shifted_system hW'_pos v0 h (fun i => Nat.lcm (d i) (e i)) hL_pos hL_copW' hL_pair
      set Q := W' * ∏ i : Fin K, Nat.lcm (d i) (e i)
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW'_pos (Finset.prod_pos fun i _ => hL_pos i)
      have hfeq : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) =
          (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by ext n; simp only [Finset.mem_filter, ha n]
      rw [hfeq]
      have hcnt := TZPS.card_Icc_mod_approx hQ_pos ha_lt hX
      have hQ_cast : (Q : ℝ) = (W' : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ) := by dsimp only [Q]; push_cast; rfl
      have hre : lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card : ℝ) -
          (X : ℝ) / (W' : ℝ) * (lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))) =
          (lam d * lam e) * ((((Finset.Icc X (2 * X)).filter (fun n => n % Q = a)).card : ℝ) - (X : ℝ) / (Q : ℝ)) := by
        rw [hQ_cast]; ring
      rw [hre, abs_mul]
      exact (mul_le_mul hlam_bd hcnt (abs_nonneg _) (sq_nonneg B)).trans_eq (by ring)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, hnd⟩; apply hcop; intro u v hne
        have hdu := (Nat.dvd_lcm_left _ _).trans (hnd u)
        have heu := (Nat.dvd_lcm_right _ _).trans (hnd u)
        have hdv := (Nat.dvd_lcm_left _ _).trans (hnd v)
        have hev := (Nat.dvd_lcm_right _ _).trans (hnd v)
        have hduW := (hd' u).2.2.2.coprime_dvd_right hW'_dvd
        have heuW := (he' u).2.2.2.coprime_dvd_right hW'_dvd
        exact ((hpair n _ _ u v hne hdu hdv hduW).mul_right (hpair n _ _ u v hne hdu hev hduW)).mul_left
          ((hpair n _ _ u v hne heu hdv heuW).mul_right (hpair n _ _ u v hne heu hev heuW))
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]; positivity
  calc _ ≤ ∑ d ∈ Supp, ∑ e ∈ Supp,
            |lam d * lam e * (((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧
                ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i)).card : ℝ) -
              (X : ℝ) / (W' : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u * e u) (d v * e v) then
                lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) else 0)| :=
        Finset.sum_le_sum fun d _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Supp, ∑ _e ∈ Supp, (3 * B ^ 2) := Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
    _ = 3 * (Supp.card : ℝ) ^ 2 * B ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Merikoski4

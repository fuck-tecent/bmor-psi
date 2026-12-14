import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairDiag

open Finset BigOperators

namespace Merikoski4

/-!
Complete `(g, s)` diagonalization of `Q2Gen R W Z q (lambdaOfY y)`:
- `Q2Gen_exp`: exact `(g, s)` expansion for any `Z : Finset (Fin K)` and `q ≥ 1`
- `Q2Gen_one_tight_bounds`: `(1 ± 10⁻⁷) * D2Gen` at `q = 1`
- `Q2Gen_cop_diff_le`: uniform `O(K² · ω_big(q) / zStar) * D2Gen` perturbation for all `q ≥ 1`
- `S2_lower_bound_gen`: general-modulus `W' ∣ W_z` lower bound for `S2^(m)`.
-/

private lemma totient2_mul_coprime_M {a b : ℕ} (hcop : Nat.Coprime a b) :
    TZPS.totient2 (a * b) = TZPS.totient2 a * TZPS.totient2 b := by
  unfold TZPS.totient2
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

private lemma finset_totient2_prod_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    TZPS.totient2 (∏ a ∈ s, f a) = ∏ a ∈ s, TZPS.totient2 (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [TZPS.totient2_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      totient2_mul_coprime_M (Nat.Coprime.prod_right fun y hy =>
        hcop a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy))),
      ih (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)]

private lemma finset_moebius_prod_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    (ArithmeticFunction.moebius (∏ a ∈ s, f a) : ℝ) = ∏ a ∈ s, (ArithmeticFunction.moebius (f a) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hmul : ArithmeticFunction.moebius (f a * ∏ x ∈ s, f x) =
        ArithmeticFunction.moebius (f a) * ArithmeticFunction.moebius (∏ x ∈ s, f x) :=
      TZPS.moebius_mul_coprime (Nat.Coprime.prod_right fun y hy =>
        hcop a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) (fun h => ha (h ▸ hy)))
    rw [hmul, Int.cast_mul, ih (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)]

private lemma totient2_pos_of_coprime_Wz {zStar Wbad x : ℕ} (hWb : 1 ≤ Wbad) (hz : 4 ≤ zStar)
    (hcop : Nat.Coprime x (Wz zStar Wbad)) : 0 < TZPS.totient2 x := by
  unfold TZPS.totient2
  exact Finset.prod_pos fun p hp => by have := prime_gt_zStar_of_coprime_Wz hWb hcop hp; omega

private lemma totient_gcd_mul_totient_lcm_sqf {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.gcd a b).totient * (Nat.lcm a b).totient = a.totient * b.totient := by
  set g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hca : Nat.Coprime g (a / g) := TZPS.coprime_div_of_squarefree ha hga
  have hcb : Nat.Coprime g (b / g) := TZPS.coprime_div_of_squarefree hb hgb
  have hab : Nat.Coprime (a / g) (b / g) := by
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hlcm : Nat.lcm a b = g * ((a / g) * (b / g)) := by
    have h1 := Nat.gcd_mul_lcm a b
    have h2 : g * (g * ((a / g) * (b / g))) = a * b := by
      calc g * (g * ((a / g) * (b / g))) = (g * (a / g)) * (g * (b / g)) := by ring
        _ = a * b := by rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
    exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha.ne_zero)) (h1.trans h2.symm)
  rw [hlcm, Nat.totient_mul (hca.mul_right hcb), Nat.totient_mul hab]
  have hta : a.totient = g.totient * (a / g).totient := by
    conv_lhs => rw [← Nat.mul_div_cancel' hga]
    exact Nat.totient_mul hca
  have htb : b.totient = g.totient * (b / g).totient := by
    conv_lhs => rw [← Nat.mul_div_cancel' hgb]
    exact Nat.totient_mul hcb
  rw [hta, htb]; ring

private lemma sum_biUnion_le_M {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (f := f) fun b _ => hf b]
    linarith

private lemma abs_moebius_sqf_Q {n : ℕ} (hsq : Squarefree n) :
    |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
  rcases sq_eq_one_iff.mp (TZPS.moebius_sq_of_squarefree hsq) with h | h <;> simp [h]

private def GBoxGen (K R W : ℕ) (Z : Finset (Fin K)) (q : ℕ) : Finset (Fin K → ℕ) :=
  Fintype.piFinset (fun i : Fin K => if i ∉ Z then (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q) else {1})

private def SBoxGen (K R W : ℕ) (Z : Finset (Fin K)) (q : ℕ) : Finset (Fin K × Fin K → ℕ) :=
  Fintype.piFinset (fun p : Fin K × Fin K =>
    if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q) else {1})

private def tup2A {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (i : Fin K) : ℕ :=
  Nat.lcm (g i) (Finset.univ.lcm (fun j : Fin K => s (i, j)))

private def tup2B {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (j : Fin K) : ℕ :=
  Nat.lcm (g j) (Finset.univ.lcm (fun i : Fin K => s (i, j)))

private lemma tup2A_dvd_iff {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (d : Fin K → ℕ) :
    (∀ i : Fin K, tup2A g s i ∣ d i) ↔
      (∀ i : Fin K, g i ∣ d i) ∧ (∀ p : Fin K × Fin K, s p ∣ d p.1) := by
  constructor
  · intro h
    refine ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun p => ?_⟩
    exact ((Finset.dvd_lcm (Finset.mem_univ p.2)).trans (Nat.dvd_lcm_right _ _)).trans (h p.1)
  · rintro ⟨hg, hs⟩ i
    exact Nat.lcm_dvd (hg i) (Finset.lcm_dvd fun j _ => hs (i, j))

private lemma tup2B_dvd_iff {K : ℕ} (g : Fin K → ℕ) (s : Fin K × Fin K → ℕ) (e : Fin K → ℕ) :
    (∀ j : Fin K, tup2B g s j ∣ e j) ↔
      (∀ j : Fin K, g j ∣ e j) ∧ (∀ p : Fin K × Fin K, s p ∣ e p.2) := by
  constructor
  · intro h
    refine ⟨fun j => (Nat.dvd_lcm_left _ _).trans (h j), fun p => ?_⟩
    exact ((Finset.dvd_lcm (Finset.mem_univ p.1)).trans (Nat.dvd_lcm_right _ _)).trans (h p.2)
  · rintro ⟨hg, hs⟩ j
    exact Nat.lcm_dvd (hg j) (Finset.lcm_dvd fun i _ => hs (i, j))

private lemma tup2_factor_of_TupleBox {K R W : ℕ} {Z : Finset (Fin K)} {q : ℕ}
    {g : Fin K → ℕ} {s : Fin K × Fin K → ℕ}
    (hs : s ∈ SBoxGen K R W Z q)
    (ha_tb : tup2A g s ∈ TZPS.TupleBox K R W)
    (hb_tb : tup2B g s ∈ TZPS.TupleBox K R W) :
    (∀ i : Fin K, tup2A g s i = g i * ∏ j : Fin K, s (i, j)) ∧
    (∀ j : Fin K, tup2B g s j = g j * ∏ i : Fin K, s (i, j)) ∧
    (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ)) *
      (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ)) = 1 ∧
    (∏ i : Fin K, (TZPS.totient2 (tup2A g s i) : ℝ)) =
      (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) ∧
    (∏ j : Fin K, (TZPS.totient2 (tup2B g s j) : ℝ)) =
      (∏ j : Fin K, (TZPS.totient2 (g j) : ℝ)) * (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) := by
  have ha_sq := (Finset.mem_filter.mp ha_tb).1
  have ha' := TZPS.mem_SqfTupleBox_iff.mp ha_sq
  have hap := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp ha_tb).2.1
  have hbp := TZPS.pairwise_coprime_of_squarefree_prod (Finset.mem_filter.mp hb_tb).2.1
  have hs_diag : ∀ i : Fin K, s (i, i) = 1 := fun i => by
    have hp := Fintype.mem_piFinset.mp hs (i, i); simp at hp; exact hp
  have hs_row : ∀ i j1 j2 : Fin K, j1 ≠ j2 → Nat.Coprime (s (i, j1)) (s (i, j2)) := fun i j1 j2 hne =>
    (hbp j1 j2 hne).coprime_dvd_left ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
      |>.coprime_dvd_right ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
  have hs_col : ∀ j i1 i2 : Fin K, i1 ≠ i2 → Nat.Coprime (s (i1, j)) (s (i2, j)) := fun j i1 i2 hne =>
    (hap i1 i2 hne).coprime_dvd_left ((Finset.dvd_lcm (Finset.mem_univ j)).trans (Nat.dvd_lcm_right _ _))
      |>.coprime_dvd_right ((Finset.dvd_lcm (Finset.mem_univ j)).trans (Nat.dvd_lcm_right _ _))
  have hg_row : ∀ i : Fin K, Nat.Coprime (g i) (∏ j : Fin K, s (i, j)) := fun i =>
    Nat.Coprime.prod_right fun j _ => by
      by_cases hij : i = j
      · subst hij; rw [hs_diag i]; exact Nat.coprime_one_right _
      · exact (hbp i j hij).coprime_dvd_left (Nat.dvd_lcm_left _ _)
          |>.coprime_dvd_right ((Finset.dvd_lcm (Finset.mem_univ i)).trans (Nat.dvd_lcm_right _ _))
  have hg_col : ∀ j : Fin K, Nat.Coprime (g j) (∏ i : Fin K, s (i, j)) := fun j =>
    Nat.Coprime.prod_right fun i _ => by
      by_cases hij : j = i
      · subst hij; rw [hs_diag j]; exact Nat.coprime_one_right _
      · exact (hap j i hij).coprime_dvd_left (Nat.dvd_lcm_left _ _)
          |>.coprime_dvd_right ((Finset.dvd_lcm (Finset.mem_univ j)).trans (Nat.dvd_lcm_right _ _))
  have hA_eq : ∀ i : Fin K, tup2A g s i = g i * ∏ j : Fin K, s (i, j) := fun i => by
    unfold tup2A
    rw [finset_lcm_eq_prod_of_pairwise_coprime _ _ (fun j1 _ j2 _ hne => hs_row i j1 j2 hne)]
    exact (hg_row i).lcm_eq_mul
  have hB_eq : ∀ j : Fin K, tup2B g s j = g j * ∏ i : Fin K, s (i, j) := fun j => by
    unfold tup2B
    rw [finset_lcm_eq_prod_of_pairwise_coprime _ _ (fun i1 _ i2 _ hne => hs_col j i1 i2 hne)]
    exact (hg_col j).lcm_eq_mul
  have hg_sq : ∀ i : Fin K, Squarefree (g i) := fun i =>
    TZPS.squarefree_of_dvd (ha' i).2.2.1 (Nat.dvd_lcm_left _ _)
  have hs_sq : ∀ p : Fin K × Fin K, Squarefree (s p) := fun p =>
    TZPS.squarefree_of_dvd (ha' p.1).2.2.1 ((Finset.dvd_lcm (Finset.mem_univ p.2)).trans (Nat.dvd_lcm_right _ _))
  have hmuA : (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ)) =
      (∏ i : Fin K, (ArithmeticFunction.moebius (g i) : ℝ)) *
        ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ) := by
    have h1 : ∀ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ) =
        (ArithmeticFunction.moebius (g i) : ℝ) * ∏ j : Fin K, (ArithmeticFunction.moebius (s (i, j)) : ℝ) := fun i => by
      rw [hA_eq i, TZPS.moebius_mul_coprime (hg_row i), Int.cast_mul,
        finset_moebius_prod_of_pairwise_coprime _ _ (fun j1 _ j2 _ hne => hs_row i j1 j2 hne)]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
    congr 1; rw [Fintype.prod_prod_type]
  have hmuB : (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ)) =
      (∏ j : Fin K, (ArithmeticFunction.moebius (g j) : ℝ)) *
        ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ) := by
    have h1 : ∀ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ) =
        (ArithmeticFunction.moebius (g j) : ℝ) * ∏ i : Fin K, (ArithmeticFunction.moebius (s (i, j)) : ℝ) := fun j => by
      rw [hB_eq j, TZPS.moebius_mul_coprime (hg_col j), Int.cast_mul,
        finset_moebius_prod_of_pairwise_coprime _ _ (fun i1 _ i2 _ hne => hs_col j i1 i2 hne)]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib]
    congr 1; rw [Fintype.prod_prod_type_right]
  have hmu_prod : (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ)) *
      (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ)) = 1 := by
    rw [hmuA, hmuB]
    have hgsq1 : (∏ i : Fin K, (ArithmeticFunction.moebius (g i) : ℝ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => TZPS.moebius_sq_of_squarefree (hg_sq i)
    have hssq1 : (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun p _ => TZPS.moebius_sq_of_squarefree (hs_sq p)
    nlinarith only [hgsq1, hssq1]
  have ht2A : (∏ i : Fin K, (TZPS.totient2 (tup2A g s i) : ℝ)) =
      (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) := by
    have h1 : ∀ i : Fin K, (TZPS.totient2 (tup2A g s i) : ℝ) =
        (TZPS.totient2 (g i) : ℝ) * ∏ j : Fin K, (TZPS.totient2 (s (i, j)) : ℝ) := fun i => by
      rw [hA_eq i, totient2_mul_coprime_M (hg_row i),
        finset_totient2_prod_of_pairwise_coprime _ _ (fun j1 _ j2 _ hne => hs_row i j1 j2 hne), Nat.cast_mul, Nat.cast_prod]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib]
    congr 1; rw [Fintype.prod_prod_type]
  have ht2B : (∏ j : Fin K, (TZPS.totient2 (tup2B g s j) : ℝ)) =
      (∏ j : Fin K, (TZPS.totient2 (g j) : ℝ)) * (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) := by
    have h1 : ∀ j : Fin K, (TZPS.totient2 (tup2B g s j) : ℝ) =
        (TZPS.totient2 (g j) : ℝ) * ∏ i : Fin K, (TZPS.totient2 (s (i, j)) : ℝ) := fun j => by
      rw [hB_eq j, totient2_mul_coprime_M (hg_col j),
        finset_totient2_prod_of_pairwise_coprime _ _ (fun i1 _ i2 _ hne => hs_col j i1 i2 hne), Nat.cast_mul, Nat.cast_prod]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib]
    congr 1; rw [Fintype.prod_prod_type_right]
  exact ⟨hA_eq, hB_eq, hmu_prod, ht2A, ht2B⟩

/-- Exact `(g, s)` expansion of `Q2Gen R (Wz zStar Wbad) Z q (lambdaOfY y)` for any `Z` and `q ≥ 1`. -/
lemma Q2Gen_exp {K R zStar Wbad q : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hz : 4 ≤ zStar)
    (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ) :
    Q2Gen R (Wz zStar Wbad) Z q (TZPS.lambdaOfY K R (Wz zStar Wbad) y) =
      ∑ g ∈ (TZPS.TupleBox K R (Wz zStar Wbad)).filter (fun g => (∀ k ∈ Z, g k = 1) ∧ ∀ ℓ, Nat.Coprime (g ℓ) q),
        ∑ s ∈ SBoxGen K R (Wz zStar Wbad) Z q,
          if tup2A g s ∈ TZPS.TupleBox K R (Wz zStar Wbad) ∧ tup2B g s ∈ TZPS.TupleBox K R (Wz zStar Wbad) then
            ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) /
              ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2)) *
              (zGen R (Wz zStar Wbad) Z q y (tup2A g s) * zGen R (Wz zStar Wbad) Z q y (tup2B g s))
          else 0 := by
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Dset := (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ ∀ ℓ, Nat.Coprime (d ℓ) q)
  have h1_mem : (1 : ℕ) ∈ (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q) :=
    Finset.mem_filter.mpr ⟨TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩, Nat.coprime_one_left q⟩
  -- Step 1: Pointwise `(g, s)` expansion for fixed `(d, e) ∈ Dset × Dset`
  have hpt : ∀ d ∈ Dset, ∀ e ∈ Dset,
      (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
      (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
        ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
          if (∀ i : Fin K, tup2A g s i ∣ d i) ∧ (∀ j : Fin K, tup2B g s j ∣ e j) then
            (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
          else 0 := fun d hd e he => by
    obtain ⟨hd_tb, hdZ, hd_cop⟩ := Finset.mem_filter.mp hd
    obtain ⟨he_tb, heZ, he_cop⟩ := Finset.mem_filter.mp he
    have hd_sq := (Finset.mem_filter.mp hd_tb).1
    have he_sq := (Finset.mem_filter.mp he_tb).1
    have hd' := TZPS.mem_SqfTupleBox_iff.mp hd_sq
    have he' := TZPS.mem_SqfTupleBox_iff.mp he_sq
    have hfactor : (∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
          if (∀ i : Fin K, tup2A g s i ∣ d i) ∧ (∀ j : Fin K, tup2B g s j ∣ e j) then
            (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
          else 0) =
        (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) *
          (∏ p : Fin K × Fin K, if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
            (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) := by
      have h1 : ∀ g ∈ GBoxGen K R W Z q, ∀ s ∈ SBoxGen K R W Z q,
          (if (∀ i, tup2A g s i ∣ d i) ∧ (∀ j, tup2B g s j ∣ e j) then
            (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
          else 0) =
          (∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then (TZPS.totient2 (g i) : ℝ) else 0) *
            (∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) := fun g _ s _ => by
        have hcond : ((∀ i, tup2A g s i ∣ d i) ∧ (∀ j, tup2B g s j ∣ e j)) ↔
            (∀ i, g i ∣ d i ∧ g i ∣ e i) ∧ (∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2) := by
          rw [tup2A_dvd_iff, tup2B_dvd_iff]
          exact ⟨fun ⟨⟨a, b⟩, ⟨c, f⟩⟩ => ⟨fun i => ⟨a i, c i⟩, fun p => ⟨b p, f p⟩⟩,
            fun ⟨a, b⟩ => ⟨⟨fun i => (a i).1, fun p => (b p).1⟩, ⟨fun j => (a j).2, fun p => (b p).2⟩⟩⟩
        by_cases hc : (∀ i, tup2A g s i ∣ d i) ∧ (∀ j, tup2B g s j ∣ e j)
        · rw [if_pos hc]; obtain ⟨ha, hb⟩ := hcond.mp hc
          congr 1
          · exact Finset.prod_congr rfl fun i _ => by simp [ha i]
          · exact Finset.prod_congr rfl fun p _ => by simp [hb p]
        · rw [if_neg hc]
          by_cases hga : ∀ i, g i ∣ d i ∧ g i ∣ e i
          · have hns : ¬ ∀ p, s p ∣ d p.1 ∧ s p ∣ e p.2 := fun h => hc (hcond.mpr ⟨hga, h⟩)
            obtain ⟨p0, hp0⟩ := not_forall.mp hns
            rw [Finset.prod_eq_zero (Finset.mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
          · obtain ⟨i0, hi0⟩ := not_forall.mp hga
            rw [Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s hs => h1 g hg s hs]
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      congr 1
      · rw [GBoxGen, ← Finset.prod_univ_sum
          (t := fun i : Fin K => if i ∉ Z then (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q) else {1})
          (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (TZPS.totient2 x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hZ : i ∈ Z
        · simp [hZ, hdZ i hZ, heZ i hZ, TZPS.totient2_one]
        · simp only [hZ, not_false_eq_true, ↓reduceIte, ← Finset.sum_filter]
          have hfeq : ((TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q)).filter (fun x => x ∣ d i ∧ x ∣ e i) =
              (Nat.gcd (d i) (e i)).divisors := by
            ext x; simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
            · rintro ⟨⟨h1, h2⟩, _⟩
              exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' i).1, (Nat.le_of_dvd (hd' i).1 h1).trans (hd' i).2.1,
                TZPS.squarefree_of_dvd (hd' i).2.2.1 h1, (hd' i).2.2.2.coprime_dvd_left h1⟩,
                (hd_cop i).coprime_dvd_left h1⟩, h1, h2⟩
          rw [hfeq]
          have hgsq : Squarefree (Nat.gcd (d i) (e i)) := TZPS.squarefree_of_dvd (hd' i).2.2.1 (Nat.gcd_dvd_left _ _)
          have hodd_g : ∀ p ∈ (Nat.gcd (d i) (e i)).primeFactors, 3 ≤ p := fun p hp => by
            have hcop_g : Nat.Coprime (Nat.gcd (d i) (e i)) (Wz zStar Wbad) := (hd' i).2.2.2.coprime_dvd_left (Nat.gcd_dvd_left _ _)
            have hpgt : zStar < p := prime_gt_zStar_of_coprime_Wz hWb hcop_g hp
            omega
          exact_mod_cast TZPS.sum_divisors_totient2 hgsq hodd_g
      · rw [SBoxGen, ← Finset.prod_univ_sum
          (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
            (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q) else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hp : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
        · rw [if_pos hp, if_pos hp, ← Finset.sum_filter]
          have hfeq : ((TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x q)).filter (fun x => x ∣ d p.1 ∧ x ∣ e p.2) =
              (TZPS.CoordSqf R W).filter (fun x => x ∣ d p.1 ∧ x ∣ e p.2) := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, (hd_cop p.1).coprime_dvd_left h2.1⟩, h2⟩⟩
          rw [hfeq]
          exact TZPS.sum_moebius_common_divisors_CoordSqf (Fintype.mem_piFinset.mp hd_sq p.1) (Fintype.mem_piFinset.mp he_sq p.2)
        · simp [hp]
    rw [hfactor]
    have hphi_gl : ∀ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ) / (((d i).totient : ℝ) * ((e i).totient : ℝ)) =
        1 / ((Nat.lcm (d i) (e i)).totient : ℝ) := fun i => by
      have htot_eq : ((Nat.gcd (d i) (e i)).totient : ℝ) * ((Nat.lcm (d i) (e i)).totient : ℝ) =
          ((d i).totient : ℝ) * ((e i).totient : ℝ) := by
        exact_mod_cast totient_gcd_mul_totient_lcm_sqf (hd' i).2.2.1 (he' i).2.2.1
      have h1 : ((d i).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (hd' i).1).ne'
      have h2 : ((e i).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (he' i).1).ne'
      have h3 : ((Nat.lcm (d i) (e i)).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero))).ne'
      field_simp [h1, h2, h3]; linarith
    by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
    · have hprod1 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
          (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 1 :=
        Finset.prod_eq_one fun p _ => by by_cases hp : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z <;> simp [hp, hcop]
      rw [if_pos hcop, hprod1, mul_one]
      have hre : (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
            (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) =
          lam d * lam e * ∏ i : Fin K, (((Nat.gcd (d i) (e i)).totient : ℝ) / (((d i).totient : ℝ) * ((e i).totient : ℝ))) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
      rw [hre, Finset.prod_congr rfl fun i _ => hphi_gl i, Finset.prod_div_distrib, Finset.prod_const_one]; ring
    · have hnot : ¬ ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) := hcop
      push Not at hcop
      obtain ⟨u0, v0, hne, hnc⟩ := hcop
      have hu0 : u0 ∉ Z := fun h => hnc (by rw [hdZ u0 h]; exact Nat.coprime_one_left _)
      have hv0 : v0 ∉ Z := fun h => hnc (by rw [heZ v0 h]; exact Nat.coprime_one_right _)
      have hprod0 : (∏ p : Fin K × Fin K, if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
          (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (u0, v0)) (by simp [hne, hu0, hv0, hnc])
      simp only [hnot, ↓reduceIte, hprod0, mul_zero]
  unfold Q2Gen
  change ∑ d ∈ Dset, ∑ e ∈ Dset, _ = _
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hpt d hd e he]
  -- Step 2: Swap `(d, e)` and `(g, s)` sums
  have hswap : (∑ d ∈ Dset, ∑ e ∈ Dset,
        (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
          ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
            if (∀ i : Fin K, tup2A g s i ∣ d i) ∧ (∀ j : Fin K, tup2B g s j ∣ e j) then
              (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
            else 0) =
      ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
        (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
          (∑ d ∈ Dset.filter (fun d => ∀ i, tup2A g s i ∣ d i), lam d / (∏ i : Fin K, ((d i).totient : ℝ))) *
          (∑ e ∈ Dset.filter (fun e => ∀ j, tup2B g s j ∣ e j), lam e / (∏ j : Fin K, ((e j).totient : ℝ))) := by
    have hdist : ∀ d ∈ Dset, ∀ e ∈ Dset,
        (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
          (∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
            if (∀ i : Fin K, tup2A g s i ∣ d i) ∧ (∀ j : Fin K, tup2B g s j ∣ e j) then
              (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ))
            else 0) =
        ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q,
          (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
            (if ∀ i, tup2A g s i ∣ d i then lam d / (∏ i : Fin K, ((d i).totient : ℝ)) else 0) *
            (if ∀ j, tup2B g s j ∣ e j then lam e / (∏ j : Fin K, ((e j).totient : ℝ)) else 0) := fun d _ e _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : ∀ i, tup2A g s i ∣ d i <;> by_cases h2 : ∀ j, tup2B g s j ∣ e j
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
      · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
      · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hdist d hd e he]
    calc _ = ∑ d ∈ Dset, ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q, ∑ e ∈ Dset, _ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = ∑ g ∈ GBoxGen K R W Z q, ∑ s ∈ SBoxGen K R W Z q, ∑ d ∈ Dset, ∑ e ∈ Dset, _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
          rw [← Finset.mul_sum, ← Finset.sum_filter]
  rw [hswap]
  -- Step 3: Recognize `zGen` and apply pairwise-coprime cancellation of `μ` and `φ₂`
  have hterm : ∀ g ∈ GBoxGen K R W Z q, ∀ s ∈ SBoxGen K R W Z q,
      (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) *
        (∑ d ∈ Dset.filter (fun d => ∀ i, tup2A g s i ∣ d i), lam d / (∏ i : Fin K, ((d i).totient : ℝ))) *
        (∑ e ∈ Dset.filter (fun e => ∀ j, tup2B g s j ∣ e j), lam e / (∏ j : Fin K, ((e j).totient : ℝ))) =
      if tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W then
        ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) /
          ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2)) *
          (zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s))
      else 0 := fun g hg s hs => by
    have hg_coord : ∀ i : Fin K, g i ∈ TZPS.CoordSqf R W := fun i => by
      have hi := Fintype.mem_piFinset.mp hg i
      by_cases hZ : i ∈ Z
      · simp [hZ] at hi; rw [hi]; exact (Finset.mem_filter.mp h1_mem).1
      · simp only [hZ, not_false_eq_true, ↓reduceIte] at hi; exact (Finset.mem_filter.mp hi).1
    have hs_coord : ∀ p : Fin K × Fin K, s p ∈ TZPS.CoordSqf R W := fun p => by
      have hp := Fintype.mem_piFinset.mp hs p
      by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
      · rw [if_pos hcond] at hp; exact (Finset.mem_filter.mp hp).1
      · simp [hcond] at hp; rw [hp]; exact (Finset.mem_filter.mp h1_mem).1
    have hd_feq : Dset.filter (fun d => ∀ i, tup2A g s i ∣ d i) =
        (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ, tup2A g s ℓ ∣ d ℓ) := by
      ext d; simp only [Dset, Finset.mem_filter]; tauto
    have he_feq : Dset.filter (fun e => ∀ j, tup2B g s j ∣ e j) =
        (TZPS.TupleBox K R W).filter (fun e => (∀ k ∈ Z, e k = 1) ∧ (∀ ℓ, Nat.Coprime (e ℓ) q) ∧ ∀ ℓ, tup2B g s ℓ ∣ e ℓ) := by
      ext e; simp only [Dset, Finset.mem_filter]; tauto
    by_cases htb : tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W
    · rw [if_pos htb]
      obtain ⟨_, _, hmu_prod, ht2A, ht2B⟩ := tup2_factor_of_TupleBox hs htb.1 htb.2
      have hgt2_ne : (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ => by exact_mod_cast totient2_pos_of_coprime_Wz hWb hz (TZPS.mem_CoordSqf_iff.mp (hg_coord i)).2.2.2).ne'
      have hst2_ne : (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun p _ => by exact_mod_cast totient2_pos_of_coprime_Wz hWb hz (TZPS.mem_CoordSqf_iff.mp (hs_coord p)).2.2.2).ne'
      unfold zGen; rw [hd_feq, he_feq]
      simp_rw [Finset.prod_mul_distrib]
      rw [ht2A, ht2B, Finset.prod_pow]
      set SA := ∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => (∀ k ∈ Z, d k = 1) ∧ (∀ ℓ, Nat.Coprime (d ℓ) q) ∧ ∀ ℓ, tup2A g s ℓ ∣ d ℓ),
        lam d / (∏ ℓ : Fin K, ((d ℓ).totient : ℝ))
      set SB := ∑ e ∈ (TZPS.TupleBox K R W).filter (fun e => (∀ k ∈ Z, e k = 1) ∧ (∀ ℓ, Nat.Coprime (e ℓ) q) ∧ ∀ ℓ, tup2B g s ℓ ∣ e ℓ),
        lam e / (∏ ℓ : Fin K, ((e ℓ).totient : ℝ))
      have hre : (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ)) *
            ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) * SA *
            ((∏ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ)) *
              ((∏ j : Fin K, (TZPS.totient2 (g j) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) * SB) =
          ((∏ i : Fin K, (ArithmeticFunction.moebius (tup2A g s i) : ℝ)) *
            (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B g s j) : ℝ))) *
            ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ^ 2 * (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ)) ^ 2 * SA * SB) := by ring
      rw [hre, hmu_prod, one_mul]
      field_simp [hgt2_ne, hst2_ne]
    · simp only [htb, ↓reduceIte]
      have hzero_of_not : ∀ (u : Fin K → ℕ),
          (∀ i, Squarefree (u i) ∧ Nat.Coprime (u i) W) →
          u ∉ TZPS.TupleBox K R W →
          Dset.filter (fun d => ∀ i, u i ∣ d i) = ∅ := fun u hu hnu => by
        rw [Finset.filter_eq_empty_iff]; intro d hd hdiv; apply hnu
        have hd_tb := (Finset.mem_filter.mp hd).1
        have hd' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd_tb).1
        have hu_sq : u ∈ TZPS.SqfTupleBox K R W := TZPS.mem_SqfTupleBox_iff.mpr fun i =>
          ⟨Nat.pos_of_ne_zero (hu i).1.ne_zero, (Nat.le_of_dvd (hd' i).1 (hdiv i)).trans (hd' i).2.1, (hu i).1, (hu i).2⟩
        have hpd : (∏ i : Fin K, u i) ∣ ∏ i : Fin K, d i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdiv i
        have hd_pos : 0 < ∏ i : Fin K, d i := Finset.prod_pos fun i _ => (hd' i).1
        exact Finset.mem_filter.mpr ⟨hu_sq, TZPS.squarefree_of_dvd (Finset.mem_filter.mp hd_tb).2.1 hpd,
          (Nat.le_of_dvd hd_pos hpd).trans (Finset.mem_filter.mp hd_tb).2.2⟩
      by_cases ha : tup2A g s ∈ TZPS.TupleBox K R W
      · have hb : tup2B g s ∉ TZPS.TupleBox K R W := fun h => htb ⟨ha, h⟩
        have hbu : ∀ j, Squarefree (tup2B g s j) ∧ Nat.Coprime (tup2B g s j) W := fun j =>
          ⟨squarefree_lcm_two_M (TZPS.mem_CoordSqf_iff.mp (hg_coord j)).2.2.1
            (squarefree_finset_lcm_M _ _ fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).2.2.1),
           ((TZPS.mem_CoordSqf_iff.mp (hg_coord j)).2.2.2.mul_left
            (coprime_finset_lcm_M _ _ fun i _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).2.2.2)).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩
        rw [hzero_of_not (tup2B g s) hbu hb, Finset.sum_empty, mul_zero]
      · have hau : ∀ i, Squarefree (tup2A g s i) ∧ Nat.Coprime (tup2A g s i) W := fun i =>
          ⟨squarefree_lcm_two_M (TZPS.mem_CoordSqf_iff.mp (hg_coord i)).2.2.1
            (squarefree_finset_lcm_M _ _ fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).2.2.1),
           ((TZPS.mem_CoordSqf_iff.mp (hg_coord i)).2.2.2.mul_left
            (coprime_finset_lcm_M _ _ fun j _ => (TZPS.mem_CoordSqf_iff.mp (hs_coord (i, j))).2.2.2)).coprime_dvd_left
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩
        rw [hzero_of_not (tup2A g s) hau ha, Finset.sum_empty, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun s hs => hterm g hg s hs]
  -- Step 4: Restrict outer `g` sum from `GBoxGen` to `Dset` (`Dset ⊆ GBoxGen`)
  have hsub : Dset ⊆ GBoxGen K R W Z q := by
    intro g hg; obtain ⟨hg_tb, hgZ, hg_cop⟩ := Finset.mem_filter.mp hg
    rw [GBoxGen, Fintype.mem_piFinset]; intro i; by_cases hZ : i ∈ Z
    · simp [hZ, hgZ i hZ]
    · simp only [hZ, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg_tb).1 i, hg_cop i⟩
  symm
  refine Finset.sum_subset hsub fun g hg hnd => Finset.sum_eq_zero fun s _ => ?_
  by_cases htb : tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W
  · exfalso; apply hnd
    have hgZ : ∀ k ∈ Z, g k = 1 := fun k hk => by have h1 := Fintype.mem_piFinset.mp hg k; simp [hk] at h1; exact h1
    have hg_cop : ∀ ℓ, Nat.Coprime (g ℓ) q := fun ℓ => by
      have h1 := Fintype.mem_piFinset.mp hg ℓ
      by_cases hZ : ℓ ∈ Z
      · simp [hZ] at h1; rw [h1]; exact Nat.coprime_one_left q
      · simp only [hZ, not_false_eq_true, ↓reduceIte, Finset.mem_filter] at h1; exact h1.2
    have hg_sq : g ∈ TZPS.SqfTupleBox K R W := Fintype.mem_piFinset.mpr fun ℓ => by
      have h1 := Fintype.mem_piFinset.mp hg ℓ
      by_cases hZ : ℓ ∈ Z
      · simp [hZ] at h1; rw [h1]; exact (Finset.mem_filter.mp h1_mem).1
      · simp only [hZ, not_false_eq_true, ↓reduceIte, Finset.mem_filter] at h1; exact h1.1
    have hpd : (∏ i : Fin K, g i) ∣ ∏ i : Fin K, tup2A g s i :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_lcm_left _ _
    have ha_pos : 0 < ∏ i : Fin K, tup2A g s i :=
      Finset.prod_pos fun i _ => (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp htb.1).1 i).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg_sq,
      TZPS.squarefree_of_dvd (Finset.mem_filter.mp htb.1).2.1 hpd,
      (Nat.le_of_dvd ha_pos hpd).trans (Finset.mem_filter.mp htb.1).2.2⟩, hgZ, hg_cop⟩
  · simp [htb]

private lemma exp_sub_one_le_two_mul_Q {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 := Real.add_one_le_exp (-u)
  have hpos : 0 < 1 - u := by linarith
  have heinv : 1 - u ≤ (Real.exp u)⁻¹ := by rw [← Real.exp_neg]; linarith
  have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos u).le
  rw [mul_inv_cancel₀ (Real.exp_pos u).ne'] at hm
  have he_ub : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr (by linarith)
  have h2 : 1 / (1 - u) - 1 ≤ 2 * u := by rw [sub_le_iff_le_add, div_le_iff₀ hpos]; nlinarith
  linarith

private lemma prod_totient_div_totient2_bounds {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R) (hz : 4 ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    {g : Fin K → ℕ} (hg : g ∈ TZPS.TupleBox K R (Wz zStar Wbad)) :
    1 ≤ (∏ i : Fin K, ((g i).totient : ℝ)) / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ∧
    (∏ i : Fin K, ((g i).totient : ℝ)) / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≤ 1 + 1 / (10 ^ 8 : ℝ) := by
  have hg' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg).1
  have hsqG : Squarefree (∏ i : Fin K, g i) := (Finset.mem_filter.mp hg).2.1
  have hG_le : (∏ i : Fin K, g i) ≤ R := (Finset.mem_filter.mp hg).2.2
  have hgp := TZPS.pairwise_coprime_of_squarefree_prod hsqG
  have hG_cop : Nat.Coprime (∏ i : Fin K, g i) (Wz zStar Wbad) :=
    Nat.Coprime.prod_left fun i _ => (hg' i).2.2.2
  have hG_tot : (∏ i : Fin K, ((g i).totient : ℝ)) = ((∏ i : Fin K, g i).totient : ℝ) := by
    rw [finset_totient_prod_of_pairwise_coprime _ _ (fun a _ b _ hne => hgp a b hne), Nat.cast_prod]
  have hG_tot2 : (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) = (TZPS.totient2 (∏ i : Fin K, g i) : ℝ) := by
    rw [finset_totient2_prod_of_pairwise_coprime _ _ (fun a _ b _ hne => hgp a b hne), Nat.cast_prod]
  rw [hG_tot, hG_tot2]
  have ht2_pos : (0 : ℝ) < (TZPS.totient2 (∏ i : Fin K, g i) : ℝ) := by
    exact_mod_cast totient2_pos_of_coprime_Wz hWb hz hG_cop
  constructor
  · rw [one_le_div ht2_pos]; exact_mod_cast TZPS.totient2_le_totient hsqG
  · have h1 := totient_div_totient2_le_of_zStar hsqG hz (fun p hp => prime_gt_zStar_of_coprime_Wz hWb hG_cop hp)
    have hG_pos : (0 : ℝ) < ((∏ i : Fin K, g i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ => (hg' i).1
    have hlog_le : Real.log ((∏ i : Fin K, g i : ℕ) : ℝ) ≤ Real.log (R : ℝ) :=
      Real.log_le_log hG_pos (by exact_mod_cast hG_le)
    have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
    have harg_le : 4 * Real.log ((∏ i : Fin K, g i : ℕ) : ℝ) / (zStar : ℝ) ≤ 4 / (10 ^ 9 : ℝ) := by
      have h2 : 4 * Real.log ((∏ i : Fin K, g i : ℕ) : ℝ) / (zStar : ℝ) ≤ 4 * Real.log (R : ℝ) / (zStar : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hz_pos.le
      have h3 : 4 * Real.log (R : ℝ) / (zStar : ℝ) ≤ 4 / (10 ^ 9 : ℝ) := by
        rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
      exact h2.trans h3
    have harg_nn : 0 ≤ 4 * Real.log ((∏ i : Fin K, g i : ℕ) : ℝ) / (zStar : ℝ) := by
      have hG1 : (1 : ℝ) ≤ ((∏ i : Fin K, g i : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hg' i).1)
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hG1)) hz_pos.le
    have hexp := exp_sub_one_le_two_mul_Q harg_nn (harg_le.trans (by norm_num))
    linarith [h1, hexp, harg_le]

private lemma sum_inv_totient2_sq_SBoxGen_bounds {K R zStar Wbad : ℕ}
    (hR : 1 ≤ R) (hz : 10 ^ 10 * (K * K + 1) ≤ zStar) (Z : Finset (Fin K)) :
    (∑ s ∈ (SBoxGen K R (Wz zStar Wbad) Z 1).erase (fun _ => 1),
        ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ 2 / (10 ^ 9 : ℝ) ∧
    (∑ s ∈ SBoxGen K R (Wz zStar Wbad) Z 1,
        ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ 2 := by
  set W := Wz zStar Wbad
  have hz10 : 10 ≤ zStar := by omega
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  have h1_mem : (1 : ℕ) ∈ (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) :=
    Finset.mem_filter.mpr ⟨TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩, Nat.coprime_one_left 1⟩
  have honeS : (fun _ : Fin K × Fin K => (1 : ℕ)) ∈ SBoxGen K R W Z 1 := by
    rw [SBoxGen, Fintype.mem_piFinset]; intro p; split_ifs; exact h1_mem; exact Finset.mem_singleton_self 1
  have hpi : (∑ s ∈ SBoxGen K R W Z 1, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) =
      ∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
        (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) else {1}), (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2 := by
    unfold SBoxGen
    exact (Finset.prod_univ_sum (t := fun p : Fin K × Fin K =>
        if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) else {1})
      (f := fun (_ : Fin K × Fin K) (x : ℕ) => (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2)).symm
  have hcoord : (∑ x ∈ (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1), (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2) ≤
      Real.exp (8 / (zStar : ℝ)) := by
    have hfeq : (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) =
        insert 1 ((Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
      ext x; simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2, hsq, hcop⟩, _⟩; rcases eq_or_lt_of_le h1 with rfl | hgt
        · left; rfl
        · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
        · exact ⟨⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩, Nat.coprime_one_right 1⟩
        · exact ⟨⟨by omega, h2, hsq, hcop⟩, Nat.coprime_one_right x⟩
    rw [hfeq, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
    simp only [TZPS.totient2_one, Nat.cast_one, one_pow, div_one]
    linarith [sum_inv_totient2_sq_gt1_Wz_le (zStar := zStar) (Wbad := Wbad) (R := R) hz10, Real.add_one_le_exp (8 / (zStar : ℝ))]
  have hprod_le : (∑ s ∈ SBoxGen K R W Z 1, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤
      Real.exp (((K * K : ℕ) : ℝ) * (8 / (zStar : ℝ))) := by
    rw [hpi]
    have h1 : (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z then
          (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) else {1}), (1 : ℝ) / (TZPS.totient2 x : ℝ) ^ 2) ≤
        ∏ _p : Fin K × Fin K, Real.exp (8 / (zStar : ℝ)) :=
      TZPS.prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p _ => by
        by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
        · rw [if_pos hcond]; exact hcoord
        · simp [hcond, TZPS.totient2_one]; exact div_nonneg (by norm_num) (Nat.cast_nonneg zStar)
    refine h1.trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Real.exp_nat_mul]
  have hzR : (10 ^ 10 : ℝ) * (((K * K : ℕ) : ℝ) + 1) ≤ (zStar : ℝ) := by exact_mod_cast hz
  have harg : ((K * K : ℕ) : ℝ) * (8 / (zStar : ℝ)) ≤ 1 / (10 ^ 9 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff₀ hz_pos (by norm_num)]; nlinarith only [hzR, Nat.cast_nonneg (α := ℝ) (K * K)]
  have hexp := exp_sub_one_le_two_mul_Q (by positivity : 0 ≤ ((K * K : ℕ) : ℝ) * (8 / (zStar : ℝ))) (harg.trans (by norm_num))
  have hadd := Finset.add_sum_erase (SBoxGen K R W Z 1) (fun s => ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) honeS
  have h1s : (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (1 : ℕ) : ℝ) ^ 2) = 1 := by simp [TZPS.totient2_one]
  rw [h1s] at hadd
  constructor <;> linarith

/-- High-precision diagonalization of `Q2Gen R (Wz zStar Wbad) Z 1 (lambdaOfY y)` vs `D2Gen`. -/
lemma Q2Gen_one_tight_bounds {K R zStar Wbad : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R)
    (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    (1 - 1 / (10 ^ 7 : ℝ)) * D2Gen R (Wz zStar Wbad) Z y ≤
      Q2Gen R (Wz zStar Wbad) Z 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) ∧
    Q2Gen R (Wz zStar Wbad) Z 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) ≤
      (1 + 1 / (10 ^ 7 : ℝ)) * D2Gen R (Wz zStar Wbad) Z y := by
  set W := Wz zStar Wbad
  have hz4 : 4 ≤ zStar := by omega
  have h1_mem : (1 : ℕ) ∈ (TZPS.CoordSqf R W).filter (fun x => Nat.Coprime x 1) :=
    Finset.mem_filter.mpr ⟨TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩, Nat.coprime_one_left 1⟩
  set G1 := (TZPS.TupleBox K R W).filter (fun g => ∀ k ∈ Z, g k = 1)
  set oneS : Fin K × Fin K → ℕ := fun _ => 1
  have honeS : oneS ∈ SBoxGen K R W Z 1 := by
    rw [SBoxGen, Fintype.mem_piFinset]; intro p; dsimp only [oneS]; split_ifs; exact h1_mem; exact Finset.mem_singleton_self 1
  have hG1_eq : (TZPS.TupleBox K R W).filter (fun g => (∀ k ∈ Z, g k = 1) ∧ ∀ ℓ, Nat.Coprime (g ℓ) 1) = G1 := by
    ext g; simp [G1]
  rw [Q2Gen_exp hWb hR hz4 Z y, hG1_eq]
  -- Split `s = oneS` (diagonal) vs `s ≠ oneS` (off-diagonal)
  let F : (Fin K → ℕ) → (Fin K × Fin K → ℕ) → ℝ := fun g s =>
    if tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W then
      ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) /
        ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2)) *
        (zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s))
    else 0
  have hsplit : (∑ g ∈ G1, ∑ s ∈ SBoxGen K R W Z 1, F g s) =
      (∑ g ∈ G1, F g oneS) + ∑ g ∈ G1, ∑ s ∈ (SBoxGen K R W Z 1).erase oneS, F g s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => (Finset.add_sum_erase (SBoxGen K R W Z 1) (F g) honeS).symm
  change (1 - 1 / (10 ^ 7 : ℝ)) * D2Gen R W Z y ≤ (∑ g ∈ G1, ∑ s ∈ SBoxGen K R W Z 1, F g s) ∧
    (∑ g ∈ G1, ∑ s ∈ SBoxGen K R W Z 1, F g s) ≤ (1 + 1 / (10 ^ 7 : ℝ)) * D2Gen R W Z y
  rw [hsplit]
  -- Diagonal `s = oneS`: `(1 ± 4/10^8) * D2Gen`
  have hdiag_bounds : (1 - 4 / (10 ^ 8 : ℝ)) * D2Gen R W Z y ≤ (∑ g ∈ G1, F g oneS) ∧
      (∑ g ∈ G1, F g oneS) ≤ (1 + 4 / (10 ^ 8 : ℝ)) * D2Gen R W Z y := by
    have hpt : ∀ g ∈ G1,
        (1 - 4 / (10 ^ 8 : ℝ)) * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) ≤ F g oneS ∧
        F g oneS ≤ (1 + 4 / (10 ^ 8 : ℝ)) * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) := fun g hg => by
      obtain ⟨hg_tb, hgZ⟩ := Finset.mem_filter.mp hg
      have hl1 : (Finset.univ : Finset (Fin K)).lcm (fun _ => (1 : ℕ)) = 1 :=
        Nat.dvd_one.mp (Finset.lcm_dvd fun _ _ => dvd_refl 1)
      have hA1 : tup2A g oneS = g := by funext i; simp [tup2A, oneS, hl1]
      have hB1 : tup2B g oneS = g := by funext j; simp [tup2B, oneS, hl1]
      have hF_eq : F g oneS = (zGen R W Z 1 y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) := by
        dsimp only [F]; rw [hA1, hB1, if_pos ⟨hg_tb, hg_tb⟩]
        simp [oneS, TZPS.totient2_one, sq]; ring
      rw [hF_eq]
      obtain ⟨hz_lo, hz_hi⟩ := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec hg_tb hgZ
      obtain ⟨hr_lo, hr_hi⟩ := prod_totient_div_totient2_bounds hWb hR hz4 hzR hg_tb
      have hY_nn : 0 ≤ YGen R W Z y g := YGen_nonneg Z y hy_nn g
      have hphi_pos : 0 < ∏ i : Fin K, ((g i).totient : ℝ) :=
        Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).1
      have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) :=
        Finset.prod_pos fun i _ => by
          exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).2.2.2
      have hrew : (zGen R W Z 1 y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) =
          ((zGen R W Z 1 y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) *
            ((∏ i : Fin K, ((g i).totient : ℝ)) / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) := by
        field_simp [hphi_pos.ne', ht2_pos.ne']
      rw [hrew]
      have hzsq_lo : (1 - 1 / (10 ^ 8 : ℝ)) ^ 2 * (YGen R W Z y g) ^ 2 ≤ (zGen R W Z 1 y g) ^ 2 := by
        have h1 := mul_le_mul hz_lo hz_lo (by positivity) (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / (10 ^ 8 : ℝ)) hY_nn])
        linarith only [h1, show ((1 - 1 / (10 ^ 8 : ℝ)) * YGen R W Z y g) * ((1 - 1 / (10 ^ 8 : ℝ)) * YGen R W Z y g) =
          (1 - 1 / (10 ^ 8 : ℝ)) ^ 2 * (YGen R W Z y g) ^ 2 by ring, show (zGen R W Z 1 y g) ^ 2 = zGen R W Z 1 y g * zGen R W Z 1 y g by ring]
      have hzsq_hi : (zGen R W Z 1 y g) ^ 2 ≤ (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (YGen R W Z y g) ^ 2 := by
        have h1 := mul_le_mul hz_hi hz_hi (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / (10 ^ 8 : ℝ)) hY_nn]) (by positivity)
        linarith only [h1, show ((1 + 1 / (10 ^ 8 : ℝ)) * YGen R W Z y g) * ((1 + 1 / (10 ^ 8 : ℝ)) * YGen R W Z y g) =
          (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (YGen R W Z y g) ^ 2 by ring, show (zGen R W Z 1 y g) ^ 2 = zGen R W Z 1 y g * zGen R W Z 1 y g by ring]
      have hterm_nn : 0 ≤ (YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := div_nonneg (sq_nonneg _) hphi_pos.le
      constructor
      · have h1 : (1 - 1 / (10 ^ 8 : ℝ)) ^ 2 * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) ≤
            (zGen R W Z 1 y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hzsq_lo hphi_pos.le
        have h2 := mul_le_mul h1 hr_lo zero_le_one (div_nonneg (sq_nonneg _) hphi_pos.le)
        have hc : (1 - 4 / (10 ^ 8 : ℝ)) ≤ (1 - 1 / (10 ^ 8 : ℝ)) ^ 2 := by norm_num
        nlinarith only [h2, hc, hterm_nn]
      · have h1 : (zGen R W Z 1 y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) ≤
            (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hzsq_hi hphi_pos.le
        have h2 := mul_le_mul h1 hr_hi (by positivity) (by positivity)
        have hc : (1 + 1 / (10 ^ 8 : ℝ)) ^ 2 * (1 + 1 / (10 ^ 8 : ℝ)) ≤ 1 + 4 / (10 ^ 8 : ℝ) := by norm_num
        nlinarith only [h2, hc, hterm_nn]
    unfold D2Gen; rw [Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun g hg => (hpt g hg).1, Finset.sum_le_sum fun g hg => (hpt g hg).2⟩
  -- Off-diagonal `s ≠ oneS`: `≤ 2 / 10^8 * D2Gen`
  have hoff_le : |∑ g ∈ G1, ∑ s ∈ (SBoxGen K R W Z 1).erase oneS, F g s| ≤ (2 / (10 ^ 8 : ℝ)) * D2Gen R W Z y := by
    have hpt : ∀ g ∈ G1, ∀ s ∈ (SBoxGen K R W Z 1).erase oneS,
        |F g s| ≤ 8 * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) *
          (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := fun g hg s hs => by
      obtain ⟨hg_tb, hgZ⟩ := Finset.mem_filter.mp hg
      have hs_mem := (Finset.mem_erase.mp hs).2
      dsimp only [F]
      by_cases htb : tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W
      · rw [if_pos htb]
        obtain ⟨hA_eq, hB_eq, _, _, _⟩ := tup2_factor_of_TupleBox hs_mem htb.1 htb.2
        have hsZ : ∀ k ∈ Z, ∀ j : Fin K, s (k, j) = 1 ∧ s (j, k) = 1 := fun k hk j => by
          have h1 := Fintype.mem_piFinset.mp hs_mem (k, j)
          have h2 := Fintype.mem_piFinset.mp hs_mem (j, k)
          simp [hk] at h1 h2; exact ⟨h1, h2⟩
        have hAZ : ∀ k ∈ Z, tup2A g s k = 1 := fun k hk => by
          rw [hA_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun j _ => (hsZ k hk j).1
        have hBZ : ∀ k ∈ Z, tup2B g s k = 1 := fun k hk => by
          rw [hB_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun i _ => (hsZ k hk i).2
        have hYA : YGen R W Z y (tup2A g s) ≤ YGen R W Z y g := by
          have hre : tup2A g s = fun i => g i * ∏ j : Fin K, s (i, j) := funext hA_eq
          rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun i => Nat.succ_le_of_lt (Finset.prod_pos fun j _ => ?_)) (fun k hk => Finset.prod_eq_one fun j _ => (hsZ k hk j).1)
          have hp := Fintype.mem_piFinset.mp hs_mem (i, j)
          by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
          · simp [hcond] at hp; omega
        have hYB : YGen R W Z y (tup2B g s) ≤ YGen R W Z y g := by
          have hre : tup2B g s = fun j => g j * ∏ i : Fin K, s (i, j) := funext hB_eq
          rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun j => Nat.succ_le_of_lt (Finset.prod_pos fun i _ => ?_)) (fun k hk => Finset.prod_eq_one fun i _ => (hsZ k hk i).2)
          have hp := Fintype.mem_piFinset.mp hs_mem (i, j)
          by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
          · simp [hcond] at hp; omega
        have hzA := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.1 hAZ
        have hzB := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.2 hBZ
        have hYA_nn : 0 ≤ YGen R W Z y (tup2A g s) := YGen_nonneg Z y hy_nn (tup2A g s)
        have hYB_nn : 0 ≤ YGen R W Z y (tup2B g s) := YGen_nonneg Z y hy_nn (tup2B g s)
        have hzA_abs : |zGen R W Z 1 y (tup2A g s)| ≤ 2 * YGen R W Z y g := by
          rw [abs_le]; constructor <;> linarith
        have hzB_abs : |zGen R W Z 1 y (tup2B g s)| ≤ 2 * YGen R W Z y g := by
          rw [abs_le]; constructor <;> linarith
        have hmu1 : |∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)| = 1 := by
          rw [Finset.abs_prod]; refine Finset.prod_eq_one fun p _ => abs_moebius_sqf_Q ?_
          have hp := Fintype.mem_piFinset.mp hs_mem p
          by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).2.2.1
          · simp [hcond] at hp; rw [hp]; exact squarefree_one
        have hr_hi := (prod_totient_div_totient2_bounds hWb hR hz4 hzR hg_tb).2
        have hphi_pos : 0 < ∏ i : Fin K, ((g i).totient : ℝ) :=
          Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).1
        have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) :=
          Finset.prod_pos fun i _ => by
            exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).2.2.2
        have hinv_le : 1 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≤ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := by
          rw [div_le_div_iff₀ ht2_pos hphi_pos, one_mul]
          have h1 := (div_le_iff₀ ht2_pos).mp hr_hi; linarith
        rw [abs_mul, abs_div, hmu1, abs_of_nonneg (mul_nonneg ht2_pos.le (Finset.prod_nonneg fun _ _ => sq_nonneg _)), abs_mul]
        have hmul_z : |zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)| ≤ 4 * (YGen R W Z y g) ^ 2 := by
          have h1 := mul_le_mul hzA_abs hzB_abs (abs_nonneg _) (mul_nonneg (by norm_num) (YGen_nonneg Z y hy_nn g))
          linarith only [h1, show (2 * YGen R W Z y g) * (2 * YGen R W Z y g) = 4 * (YGen R W Z y g) ^ 2 by ring]
        have hprod_s : (1 : ℝ) / (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) =
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2 := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        have hre : (1 : ℝ) / ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) *
              (|zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)|) =
            (1 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) * (|zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)|) *
              (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := by
          rw [← hprod_s]; ring
        rw [hre]
        have hcore := mul_le_mul hinv_le hmul_z (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right (hcore.trans_eq (by ring)) (Finset.prod_nonneg fun _ _ => by positivity)
      · simp only [htb, ↓reduceIte, abs_zero]; positivity
    have hsum1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => hpt g hg s hs))
    simp_rw [← Finset.mul_sum] at hsum1; rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum1
    change _ ≤ 8 * D2Gen R W Z y * (∑ s ∈ (SBoxGen K R W Z 1).erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) at hsum1
    have hD_nn : 0 ≤ D2Gen R W Z y := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have hS := (sum_inv_totient2_sq_SBoxGen_bounds (Wbad := Wbad) hR hz Z).1
    have h2 := hsum1.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    linarith only [h2, hD_nn, show 8 * D2Gen R W Z y * (2 / (10 ^ 9 : ℝ)) = (16 / (10 ^ 9 : ℝ)) * D2Gen R W Z y by ring]
  rw [abs_le] at hoff_le
  have hD_nn : 0 ≤ D2Gen R W Z y := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  constructor <;> nlinarith only [hdiag_bounds.1, hdiag_bounds.2, hoff_le.1, hoff_le.2, hD_nn]

private lemma totient2_prime_eq {p : ℕ} (hp : p.Prime) : TZPS.totient2 p = p - 2 := by
  unfold TZPS.totient2; rw [hp.primeFactors, Finset.prod_singleton]

set_option maxHeartbeats 1600000 in
/-- Uniform perturbation bound `|Q2Gen q - Q2Gen 1| ≤ (1024 (K²+1) ω_big(q) / zStar) * D2Gen`. -/
lemma Q2Gen_cop_diff_le {K R zStar Wbad q : ℕ}
    (hWb : 1 ≤ Wbad) (hR : 1 ≤ R)
    (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
    (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
    (hq : 1 ≤ q)
    (hPq : 100 * (K + 1) * (q.primeFactors.filter (fun p => zStar < p)).card ≤ zStar)
    (Z : Finset (Fin K)) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    |Q2Gen R (Wz zStar Wbad) Z q (TZPS.lambdaOfY K R (Wz zStar Wbad) y) -
      Q2Gen R (Wz zStar Wbad) Z 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y)| ≤
      (1024 * ((K * K + 1 : ℕ) : ℝ) * ((q.primeFactors.filter (fun p => zStar < p)).card : ℝ) / (zStar : ℝ)) *
        D2Gen R (Wz zStar Wbad) Z y := by
  set W := Wz zStar Wbad
  set Pq := q.primeFactors.filter (fun p => zStar < p)
  have hz4 : 4 ≤ zStar := by omega
  have hz_pos : (0 : ℝ) < (zStar : ℝ) := by exact_mod_cast (show 0 < zStar by omega)
  have hD_nn : 0 ≤ D2Gen R W Z y :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  set G1 := (TZPS.TupleBox K R W).filter (fun g => ∀ k ∈ Z, g k = 1)
  set Gq := (TZPS.TupleBox K R W).filter (fun g => (∀ k ∈ Z, g k = 1) ∧ ∀ ℓ, Nat.Coprime (g ℓ) q)
  set S1 := SBoxGen K R W Z 1
  set Sq := SBoxGen K R W Z q
  have hGq_sub : Gq ⊆ G1 := fun g hg => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2.1⟩
  have hSq_sub : Sq ⊆ S1 := by
    intro s hs; dsimp only [Sq, S1, SBoxGen] at hs ⊢; rw [Fintype.mem_piFinset] at hs ⊢; intro p
    have hp := hs p; by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
    · rw [if_pos hcond] at hp ⊢
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, Nat.coprime_one_right _⟩
    · simp [hcond] at hp ⊢; exact hp
  have hG1_eq : (TZPS.TupleBox K R W).filter (fun g => (∀ k ∈ Z, g k = 1) ∧ ∀ ℓ, Nat.Coprime (g ℓ) 1) = G1 := by
    ext g; simp [G1]
  rw [Q2Gen_exp hWb hR hz4 Z y, Q2Gen_exp hWb hR hz4 Z y, hG1_eq]
  let Fq : (Fin K → ℕ) → (Fin K × Fin K → ℕ) → ℝ := fun g s =>
    if tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W then
      ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) /
        ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2)) *
        (zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s))
    else 0
  let F1 : (Fin K → ℕ) → (Fin K × Fin K → ℕ) → ℝ := fun g s =>
    if tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W then
      ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)) /
        ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2)) *
        (zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s))
    else 0
  change |(∑ g ∈ Gq, ∑ s ∈ Sq, Fq g s) - ∑ g ∈ G1, ∑ s ∈ S1, F1 g s| ≤ _
  -- Split `Q2Gen q - Q2Gen 1 = I_common - I_lost_s - I_lost_g`
  have hdecomp : (∑ g ∈ Gq, ∑ s ∈ Sq, Fq g s) - (∑ g ∈ G1, ∑ s ∈ S1, F1 g s) =
      (∑ g ∈ Gq, ∑ s ∈ Sq, (Fq g s - F1 g s)) -
      (∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s) -
      (∑ g ∈ G1 \ Gq, ∑ s ∈ S1, F1 g s) := by
    have hg_split : (∑ g ∈ G1, ∑ s ∈ S1, F1 g s) =
        (∑ g ∈ Gq, ∑ s ∈ S1, F1 g s) + ∑ g ∈ G1 \ Gq, ∑ s ∈ S1, F1 g s := by
      rw [← Finset.sum_sdiff hGq_sub]; ring
    have hs_split : (∑ g ∈ Gq, ∑ s ∈ S1, F1 g s) =
        (∑ g ∈ Gq, ∑ s ∈ Sq, F1 g s) + ∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [← Finset.sum_sdiff hSq_sub]; ring
    have hsub_in : (∑ g ∈ Gq, ∑ s ∈ Sq, Fq g s) - (∑ g ∈ Gq, ∑ s ∈ Sq, F1 g s) =
        ∑ g ∈ Gq, ∑ s ∈ Sq, (Fq g s - F1 g s) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by rw [Finset.sum_sub_distrib]
    linarith
  rw [hdecomp]
  -- Shared pointwise bound on `F1 g s` for `g ∈ G1, s ∈ S1`
  have hF1_pt : ∀ g ∈ G1, ∀ s ∈ S1,
      |F1 g s| ≤ (4 * (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) *
        (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := fun g hg s hs => by
    obtain ⟨hg_tb, hgZ⟩ := Finset.mem_filter.mp hg
    dsimp only [F1]
    by_cases htb : tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W
    · rw [if_pos htb]
      obtain ⟨hA_eq, hB_eq, _, _, _⟩ := tup2_factor_of_TupleBox hs htb.1 htb.2
      have hsZ : ∀ k ∈ Z, ∀ j : Fin K, s (k, j) = 1 ∧ s (j, k) = 1 := fun k hk j => by
        have h1 := Fintype.mem_piFinset.mp hs (k, j); have h2 := Fintype.mem_piFinset.mp hs (j, k)
        simp [hk] at h1 h2; exact ⟨h1, h2⟩
      have hAZ : ∀ k ∈ Z, tup2A g s k = 1 := fun k hk => by
        rw [hA_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun j _ => (hsZ k hk j).1
      have hBZ : ∀ k ∈ Z, tup2B g s k = 1 := fun k hk => by
        rw [hB_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun i _ => (hsZ k hk i).2
      have hYA : YGen R W Z y (tup2A g s) ≤ YGen R W Z y g := by
        have hre : tup2A g s = fun i => g i * ∏ j : Fin K, s (i, j) := funext hA_eq
        rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun i => Nat.succ_le_of_lt (Finset.prod_pos fun j _ => ?_))
          (fun k hk => Finset.prod_eq_one fun j _ => (hsZ k hk j).1)
        have hp := Fintype.mem_piFinset.mp hs (i, j)
        by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
        · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
        · simp [hcond] at hp; omega
      have hYB : YGen R W Z y (tup2B g s) ≤ YGen R W Z y g := by
        have hre : tup2B g s = fun j => g j * ∏ i : Fin K, s (i, j) := funext hB_eq
        rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun j => Nat.succ_le_of_lt (Finset.prod_pos fun i _ => ?_))
          (fun k hk => Finset.prod_eq_one fun i _ => (hsZ k hk i).2)
        have hp := Fintype.mem_piFinset.mp hs (i, j)
        by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
        · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
        · simp [hcond] at hp; omega
      have hzA := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.1 hAZ
      have hzB := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.2 hBZ
      have hYA_nn : 0 ≤ YGen R W Z y (tup2A g s) := YGen_nonneg Z y hy_nn (tup2A g s)
      have hYB_nn : 0 ≤ YGen R W Z y (tup2B g s) := YGen_nonneg Z y hy_nn (tup2B g s)
      have hzA_abs : |zGen R W Z 1 y (tup2A g s)| ≤ 2 * YGen R W Z y g := by rw [abs_le]; constructor <;> linarith
      have hzB_abs : |zGen R W Z 1 y (tup2B g s)| ≤ 2 * YGen R W Z y g := by rw [abs_le]; constructor <;> linarith
      have hmu1 : |∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)| = 1 := by
        rw [Finset.abs_prod]; refine Finset.prod_eq_one fun p _ => abs_moebius_sqf_Q ?_
        have hp := Fintype.mem_piFinset.mp hs p
        by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
        · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).2.2.1
        · simp [hcond] at hp; rw [hp]; exact squarefree_one
      have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) :=
        Finset.prod_pos fun i _ => by
          exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).2.2.2
      rw [abs_mul, abs_div, hmu1, abs_of_nonneg (mul_nonneg ht2_pos.le (Finset.prod_nonneg fun _ _ => sq_nonneg _)), abs_mul]
      have hmul_z : |zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)| ≤ 4 * (YGen R W Z y g) ^ 2 := by
        have h1 := mul_le_mul hzA_abs hzB_abs (abs_nonneg _) (mul_nonneg (by norm_num) (YGen_nonneg Z y hy_nn g))
        linarith only [h1, show (2 * YGen R W Z y g) * (2 * YGen R W Z y g) = 4 * (YGen R W Z y g) ^ 2 by ring]
      have hprod_s : (1 : ℝ) / (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) =
          ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hre : (1 : ℝ) / ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) *
            (|zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)|) =
          ((|zGen R W Z 1 y (tup2A g s)| * |zGen R W Z 1 y (tup2B g s)|) / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) *
            (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := by
        rw [← hprod_s]; ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul_z ht2_pos.le) (Finset.prod_nonneg fun _ _ => by positivity)
    · rw [if_neg htb, abs_zero]; positivity
  have hS1_le2 : (∑ s ∈ S1, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ 2 :=
    (sum_inv_totient2_sq_SBoxGen_bounds (Wbad := Wbad) hR hz Z).2
  -- Bound 1: `|I_common| ≤ (640 * (K + 1) * #Pq / zStar) * D2Gen`
  have hI_common : |∑ g ∈ Gq, ∑ s ∈ Sq, (Fq g s - F1 g s)| ≤
      (640 * ((K + 1 : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y := by
    set δz := 32 * ((K + 1 : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)
    have hδz_le : δz ≤ 1 / 2 := by
      have hPqR : (100 : ℝ) * (((K + 1 : ℕ) : ℝ) * (Pq.card : ℝ)) ≤ (zStar : ℝ) := by
        have : 100 * ((K + 1) * Pq.card) ≤ zStar := by linarith [hPq, show 100 * (K + 1) * Pq.card = 100 * ((K + 1) * Pq.card) by ring]
        exact_mod_cast this
      dsimp only [δz]; rw [div_le_div_iff₀ hz_pos (by norm_num)]
      nlinarith only [hPqR, Nat.cast_nonneg (α := ℝ) (K + 1), Nat.cast_nonneg (α := ℝ) Pq.card]
    have hpt : ∀ g ∈ Gq, ∀ s ∈ Sq,
        |Fq g s - F1 g s| ≤ (10 * δz * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ)))) *
          (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := fun g hg s hs => by
      obtain ⟨hg_tb, hgZ, hg_cop⟩ := Finset.mem_filter.mp hg
      dsimp only [Fq, F1]
      by_cases htb : tup2A g s ∈ TZPS.TupleBox K R W ∧ tup2B g s ∈ TZPS.TupleBox K R W
      · rw [if_pos htb, if_pos htb]
        obtain ⟨hA_eq, hB_eq, _, _, _⟩ := tup2_factor_of_TupleBox hs htb.1 htb.2
        have hsZ : ∀ k ∈ Z, ∀ j : Fin K, s (k, j) = 1 ∧ s (j, k) = 1 := fun k hk j => by
          have h1 := Fintype.mem_piFinset.mp hs (k, j); have h2 := Fintype.mem_piFinset.mp hs (j, k)
          simp [hk] at h1 h2; exact ⟨h1, h2⟩
        have hs_cop : ∀ p : Fin K × Fin K, Nat.Coprime (s p) q := fun p => by
          have hp := Fintype.mem_piFinset.mp hs p
          by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
          · rw [if_pos hcond] at hp; exact (Finset.mem_filter.mp hp).2
          · simp [hcond] at hp; rw [hp]; exact Nat.coprime_one_left q
        have hAZ : ∀ k ∈ Z, tup2A g s k = 1 := fun k hk => by
          rw [hA_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun j _ => (hsZ k hk j).1
        have hBZ : ∀ k ∈ Z, tup2B g s k = 1 := fun k hk => by
          rw [hB_eq k, hgZ k hk, one_mul]; exact Finset.prod_eq_one fun i _ => (hsZ k hk i).2
        have hAcop : ∀ ℓ : Fin K, Nat.Coprime (tup2A g s ℓ) q := fun ℓ => by
          rw [hA_eq ℓ]; exact (hg_cop ℓ).mul_left (Nat.Coprime.prod_left fun j _ => hs_cop (ℓ, j))
        have hBcop : ∀ ℓ : Fin K, Nat.Coprime (tup2B g s ℓ) q := fun ℓ => by
          rw [hB_eq ℓ]; exact (hg_cop ℓ).mul_left (Nat.Coprime.prod_left fun i _ => hs_cop (i, ℓ))
        have hYA : YGen R W Z y (tup2A g s) ≤ YGen R W Z y g := by
          have hre : tup2A g s = fun i => g i * ∏ j : Fin K, s (i, j) := funext hA_eq
          rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun i => Nat.succ_le_of_lt (Finset.prod_pos fun j _ => ?_))
            (fun k hk => Finset.prod_eq_one fun j _ => (hsZ k hk j).1)
          have hp := Fintype.mem_piFinset.mp hs (i, j)
          by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
          · simp [hcond] at hp; omega
        have hYB : YGen R W Z y (tup2B g s) ≤ YGen R W Z y g := by
          have hre : tup2B g s = fun j => g j * ∏ i : Fin K, s (i, j) := funext hB_eq
          rw [hre]; refine YGen_mul_le Z y hy_dec g _ (fun j => Nat.succ_le_of_lt (Finset.prod_pos fun i _ => ?_))
            (fun k hk => Finset.prod_eq_one fun i _ => (hsZ k hk i).2)
          have hp := Fintype.mem_piFinset.mp hs (i, j)
          by_cases hcond : i ≠ j ∧ i ∉ Z ∧ j ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).1
          · simp [hcond] at hp; omega
        have hzA1 := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.1 hAZ
        have hzB1 := zGen_one_bounds hWb hR hz Z y hy_supp hy_nn hy_dec htb.2 hBZ
        have hdA := zGen_diff_le hWb hR hz hq hPq Z y hy_supp hy_nn hy_dec htb.1 hAZ hAcop
        have hdB := zGen_diff_le hWb hR hz hq hPq Z y hy_supp hy_nn hy_dec htb.2 hBZ hBcop
        have hYg_nn : 0 ≤ YGen R W Z y g := YGen_nonneg Z y hy_nn g
        have hYA_nn : 0 ≤ YGen R W Z y (tup2A g s) := YGen_nonneg Z y hy_nn (tup2A g s)
        have hYB_nn : 0 ≤ YGen R W Z y (tup2B g s) := YGen_nonneg Z y hy_nn (tup2B g s)
        have hzA1_abs : |zGen R W Z 1 y (tup2A g s)| ≤ 2 * YGen R W Z y g := by rw [abs_le]; constructor <;> linarith
        have hzB1_abs : |zGen R W Z 1 y (tup2B g s)| ≤ 2 * YGen R W Z y g := by rw [abs_le]; constructor <;> linarith
        have hdA_le : |zGen R W Z q y (tup2A g s) - zGen R W Z 1 y (tup2A g s)| ≤ δz * YGen R W Z y g :=
          hdA.trans (mul_le_mul_of_nonneg_left hYA (by positivity))
        have hdB_le : |zGen R W Z q y (tup2B g s) - zGen R W Z 1 y (tup2B g s)| ≤ δz * YGen R W Z y g :=
          hdB.trans (mul_le_mul_of_nonneg_left hYB (by positivity))
        have hzBq_abs : |zGen R W Z q y (tup2B g s)| ≤ 3 * YGen R W Z y g := by
          have htri := abs_add_le (zGen R W Z q y (tup2B g s) - zGen R W Z 1 y (tup2B g s)) (zGen R W Z 1 y (tup2B g s))
          rw [sub_add_cancel] at htri
          have hδY : δz * YGen R W Z y g ≤ YGen R W Z y g := by nlinarith only [hδz_le, hYg_nn]
          linarith
        have hprod_diff : |zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s) -
            zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s)| ≤ 5 * δz * (YGen R W Z y g) ^ 2 := by
          have hre : zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s) -
              zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s) =
              (zGen R W Z q y (tup2A g s) - zGen R W Z 1 y (tup2A g s)) * zGen R W Z q y (tup2B g s) +
              zGen R W Z 1 y (tup2A g s) * (zGen R W Z q y (tup2B g s) - zGen R W Z 1 y (tup2B g s)) := by ring
          rw [hre]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 := mul_le_mul hdA_le hzBq_abs (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul hzA1_abs hdB_le (abs_nonneg _) (by positivity)
          linarith only [h1, h2,
            show (δz * YGen R W Z y g) * (3 * YGen R W Z y g) + (2 * YGen R W Z y g) * (δz * YGen R W Z y g) =
              5 * δz * (YGen R W Z y g) ^ 2 by ring]
        have hmu1 : |∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (s p) : ℝ)| = 1 := by
          rw [Finset.abs_prod]; refine Finset.prod_eq_one fun p _ => abs_moebius_sqf_Q ?_
          have hp := Fintype.mem_piFinset.mp hs p
          by_cases hcond : p.1 ≠ p.2 ∧ p.1 ∉ Z ∧ p.2 ∉ Z
          · rw [if_pos hcond] at hp; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp).1).2.2.1
          · simp [hcond] at hp; rw [hp]; exact squarefree_one
        have hr_hi := (prod_totient_div_totient2_bounds hWb hR hz4 hzR hg_tb).2
        have hphi_pos : 0 < ∏ i : Fin K, ((g i).totient : ℝ) :=
          Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).1
        have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) :=
          Finset.prod_pos fun i _ => by
            exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).2.2.2
        have hinv_le : 1 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≤ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := by
          rw [div_le_div_iff₀ ht2_pos hphi_pos, one_mul]
          have h1 := (div_le_iff₀ ht2_pos).mp hr_hi; linarith
        rw [← mul_sub, abs_mul, abs_div, hmu1,
            abs_of_nonneg (mul_nonneg ht2_pos.le (Finset.prod_nonneg fun _ _ => sq_nonneg _))]
        have hprod_s : (1 : ℝ) / (∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) =
            ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2 := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
        have hre : (1 : ℝ) / ((∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) * ∏ p : Fin K × Fin K, (TZPS.totient2 (s p) : ℝ) ^ 2) *
              |zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s) - zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s)| =
            (1 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) *
              |zGen R W Z q y (tup2A g s) * zGen R W Z q y (tup2B g s) - zGen R W Z 1 y (tup2A g s) * zGen R W Z 1 y (tup2B g s)| *
              (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := by
          rw [← hprod_s]; ring
        rw [hre]
        have hcore := mul_le_mul hinv_le hprod_diff (abs_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right (hcore.trans_eq (by ring)) (Finset.prod_nonneg fun _ _ => by positivity)
      · rw [if_neg htb, if_neg htb, sub_self, abs_zero]; positivity
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => hpt g hg s hs))
    simp_rw [← Finset.mul_sum] at h1; rw [← Finset.sum_mul, ← Finset.mul_sum] at h1
    have hGq_sum : (∑ g ∈ Gq, (YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) ≤ D2Gen R W Z y :=
      Finset.sum_le_sum_of_subset_of_nonneg hGq_sub fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have hSq_sum : (∑ s ∈ Sq, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSq_sub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity).trans hS1_le2
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hGq_sum (by positivity : 0 ≤ 10 * δz)) hSq_sum
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    exact h1.trans (h2.trans_eq (by dsimp only [δz]; ring))
  -- Bound 2: `|I_lost_s| ≤ (32 * K^2 * #Pq / zStar) * D2Gen`
  have hI_lost_s : |∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s| ≤
      (32 * ((K * K : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y := by
    have h1 : |∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s| ≤
        (8 * D2Gen R W Z y) * (∑ s ∈ S1 \ Sq, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := by
      have hpt : ∀ g ∈ Gq, ∀ s ∈ S1 \ Sq,
          |F1 g s| ≤ 8 * ((YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) *
            (∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) := fun g hg s hs => by
        have hg1 := hGq_sub hg; have hs1 := (Finset.mem_sdiff.mp hs).1
        have hg_tb := (Finset.mem_filter.mp hg1).1
        have hr_hi := (prod_totient_div_totient2_bounds hWb hR hz4 hzR hg_tb).2
        have hphi_pos : 0 < ∏ i : Fin K, ((g i).totient : ℝ) :=
          Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).1
        have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (g i) : ℝ) :=
          Finset.prod_pos fun i _ => by
            exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1 i).2.2.2
        have hinv : 1 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≤ 2 / (∏ i : Fin K, ((g i).totient : ℝ)) := by
          rw [div_le_div_iff₀ ht2_pos hphi_pos, one_mul]; linarith [(div_le_iff₀ ht2_pos).mp hr_hi]
        refine (hF1_pt g hg1 s hs1).trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity))
        have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * (YGen R W Z y g) ^ 2)
        linarith only [hm,
          show 4 * (YGen R W Z y g) ^ 2 * (1 / ∏ i, (TZPS.totient2 (g i) : ℝ)) = 4 * (YGen R W Z y g) ^ 2 / ∏ i, (TZPS.totient2 (g i) : ℝ) by ring,
          show 4 * (YGen R W Z y g) ^ 2 * (2 / ∏ i, ((g i).totient : ℝ)) = 8 * ((YGen R W Z y g) ^ 2 / ∏ i, ((g i).totient : ℝ)) by ring]
      have ha := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => hpt g hg s hs))
      simp_rw [← Finset.mul_sum] at ha; rw [← Finset.sum_mul, ← Finset.mul_sum] at ha
      have hGq_sum : (∑ g ∈ Gq, (YGen R W Z y g) ^ 2 / (∏ i : Fin K, ((g i).totient : ℝ))) ≤ D2Gen R W Z y :=
        Finset.sum_le_sum_of_subset_of_nonneg hGq_sub fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGq_sum (by norm_num))
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity))
    -- Union bound over `(p0, p) ∈ univ × Pq` with `p ∣ s p0`
    have hS_lost : (∑ s ∈ S1 \ Sq, ∏ p : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s p) : ℝ) ^ 2) ≤
        4 * ((K * K : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ) := by
      have hcov_ex : ∀ s ∈ S1 \ Sq, ∃ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq, xp.2 ∣ s xp.1 := by
        intro s hs; obtain ⟨hs1, hnsq⟩ := Finset.mem_sdiff.mp hs
        have hex : ∃ p0 : Fin K × Fin K, ¬ Nat.Coprime (s p0) q := by
          by_contra hall; push Not at hall; apply hnsq
          dsimp only [Sq, SBoxGen]; rw [Fintype.mem_piFinset]; intro p0
          have hp := Fintype.mem_piFinset.mp hs1 p0
          by_cases hcond : p0.1 ≠ p0.2 ∧ p0.1 ∉ Z ∧ p0.2 ∉ Z
          · rw [if_pos hcond] at hp ⊢
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hall p0⟩
          · simp [hcond] at hp ⊢; exact hp
        obtain ⟨p0, hnc⟩ := hex
        have hgne : Nat.gcd (s p0) q ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
        set p := (Nat.gcd (s p0) q).minFac
        have hpp : p.Prime := Nat.minFac_prime hgne
        have hp_s : p ∣ s p0 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
        have hp_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
        have hp_gt : zStar < p := by
          have hp0 := Fintype.mem_piFinset.mp hs1 p0
          by_cases hcond : p0.1 ≠ p0.2 ∧ p0.1 ∉ Z ∧ p0.2 ∉ Z
          · rw [if_pos hcond] at hp0
            have hc := (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp0).1)
            exact prime_gt_zStar_of_coprime_Wz hWb hc.2.2.2 (Nat.mem_primeFactors.mpr ⟨hpp, hp_s, hc.2.2.1.ne_zero⟩)
          · simp [hcond] at hp0; rw [hp0] at hp_s; exact absurd hp_s hpp.not_dvd_one
        have hpPq : p ∈ Pq := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hp_q, by omega⟩, hp_gt⟩
        exact ⟨(p0, p), Finset.mem_product.mpr ⟨Finset.mem_univ p0, hpPq⟩, hp_s⟩
      have hbi : (∑ s ∈ S1 \ Sq, ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) ≤
          ∑ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq,
            ∑ s ∈ S1.filter (fun s => xp.2 ∣ s xp.1), ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2 := by
        have hrew : (∑ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq,
              ∑ s ∈ S1.filter (fun s => xp.2 ∣ s xp.1), ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) =
            ∑ s ∈ S1, ∑ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq,
              if xp.2 ∣ s xp.1 then ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2 else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [hrew]
        refine (Finset.sum_le_sum fun s hs => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs; exact (Finset.prod_nonneg fun _ _ => by positivity); exact le_rfl)
        obtain ⟨xp, hxp_mem, hxp_dvd⟩ := hcov_ex s hs
        have hle := Finset.single_le_sum (f := fun xp : (Fin K × Fin K) × ℕ =>
          if xp.2 ∣ s xp.1 then ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2 else 0)
          (fun _ _ => by split_ifs; exact (Finset.prod_nonneg fun _ _ => by positivity); exact le_rfl) hxp_mem
        simpa [hxp_dvd] using hle
      have hslice : ∀ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq,
          (∑ s ∈ S1.filter (fun s => xp.2 ∣ s xp.1), ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) ≤
            4 / (zStar : ℝ) := by
        rintro ⟨p0, p⟩ hxp
        have hpPq := (Finset.mem_product.mp hxp).2
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpPq).1
        have hp_gt : zStar < p := (Finset.mem_filter.mp hpPq).2
        have hp2_ge : (zStar : ℝ) / 2 ≤ ((p : ℝ) - 2) ^ 2 := by
          have hpR : (zStar : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
          have hz4R : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz4
          have h1 : (zStar : ℝ) / 2 ≤ (p : ℝ) - 2 := by linarith
          have h2 : (1 : ℝ) ≤ (p : ℝ) - 2 := by linarith
          nlinarith
        let divMap : (Fin K × Fin K → ℕ) → (Fin K × Fin K → ℕ) := fun s => Function.update s p0 (s p0 / p)
        have hsub_img : (S1.filter (fun s => p ∣ s p0)).image divMap ⊆ S1 := by
          intro t ht; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨hs1, hps⟩ := Finset.mem_filter.mp hs
          dsimp only [S1, SBoxGen]; rw [Fintype.mem_piFinset]; intro idx
          by_cases hidx : idx = p0
          · subst hidx; dsimp only [divMap]; rw [Function.update_self]
            have hp0 := Fintype.mem_piFinset.mp hs1 idx
            by_cases hcond : idx.1 ≠ idx.2 ∧ idx.1 ∉ Z ∧ idx.2 ∉ Z
            · rw [if_pos hcond] at hp0 ⊢
              have hc := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp0).1
              have hdvd : s idx / p ∣ s idx := ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hps]⟩
              exact Finset.mem_filter.mpr ⟨TZPS.mem_CoordSqf_iff.mpr
                ⟨Nat.div_pos (Nat.le_of_dvd hc.1 hps) hpp.pos, (Nat.div_le_self _ _).trans hc.2.1,
                 TZPS.squarefree_of_dvd hc.2.2.1 hdvd, hc.2.2.2.coprime_dvd_left hdvd⟩, Nat.coprime_one_right _⟩
            · simp [hcond] at hp0; rw [hp0] at hps; exact absurd hps hpp.not_dvd_one
          · dsimp only [divMap]; rw [Function.update_of_ne hidx]; exact Fintype.mem_piFinset.mp hs1 idx
        have hinj : Set.InjOn divMap (S1.filter (fun s => p ∣ s p0) : Set (Fin K × Fin K → ℕ)) := by
          intro s1 hs1 s2 hs2 heq
          have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2
          funext idx; by_cases hidx : idx = p0
          · subst hidx; have h := congrFun heq idx; dsimp only [divMap] at h; rw [Function.update_self, Function.update_self] at h
            rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, h]
          · have h := congrFun heq idx; dsimp only [divMap] at h; rwa [Function.update_of_ne hidx, Function.update_of_ne hidx] at h
        have hpt_div : ∀ s ∈ S1.filter (fun s => p ∣ s p0),
            (∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) ≤
              (2 / (zStar : ℝ)) * ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (divMap s idx) : ℝ) ^ 2 := fun s hs => by
          obtain ⟨hs1, hps⟩ := Finset.mem_filter.mp hs
          have hsq0 : Squarefree (s p0) := by
            have hp0 := Fintype.mem_piFinset.mp hs1 p0
            by_cases hcond : p0.1 ≠ p0.2 ∧ p0.1 ∉ Z ∧ p0.2 ∉ Z
            · rw [if_pos hcond] at hp0; exact (TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hp0).1).2.2.1
            · simp [hcond] at hp0; rw [hp0] at hps; exact absurd hps hpp.not_dvd_one
          have hcop0 : Nat.Coprime p (s p0 / p) := TZPS.coprime_div_of_squarefree hsq0 hps
          have ht2_eq : (TZPS.totient2 (s p0) : ℝ) = ((p : ℝ) - 2) * (TZPS.totient2 (s p0 / p) : ℝ) := by
            have h1 : TZPS.totient2 (s p0) = TZPS.totient2 p * TZPS.totient2 (s p0 / p) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hps]
              exact totient2_mul_coprime_M hcop0
            rw [h1, totient2_prime_eq hpp, Nat.cast_mul, Nat.cast_sub hpp.two_le, Nat.cast_two]
          have hsplit1 := (Finset.mul_prod_erase Finset.univ (fun idx => (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) (Finset.mem_univ p0)).symm
          have hsplit2 := (Finset.mul_prod_erase Finset.univ (fun idx => (1 : ℝ) / (TZPS.totient2 (divMap s idx) : ℝ) ^ 2) (Finset.mem_univ p0)).symm
          have hrest : (∏ idx ∈ Finset.univ.erase p0, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2) =
              ∏ idx ∈ Finset.univ.erase p0, (1 : ℝ) / (TZPS.totient2 (divMap s idx) : ℝ) ^ 2 :=
            Finset.prod_congr rfl fun idx hidx => by dsimp only [divMap]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hidx)]
          rw [hsplit1, hsplit2, ← hrest]; dsimp only [divMap]; rw [Function.update_self, ht2_eq, mul_pow]
          have hinv : (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 2 / (zStar : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hz_pos]; linarith
          have hfac : (1 : ℝ) / (((p : ℝ) - 2) ^ 2 * (TZPS.totient2 (s p0 / p) : ℝ) ^ 2) =
              ((1 : ℝ) / ((p : ℝ) - 2) ^ 2) * ((1 : ℝ) / (TZPS.totient2 (s p0 / p) : ℝ) ^ 2) :=
            (one_div_mul_one_div _ _).symm
          rw [hfac, mul_assoc]
          exact mul_le_mul_of_nonneg_right hinv (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        have hsum_le := (Finset.sum_le_sum hpt_div).trans_eq (Finset.mul_sum _ _ _).symm
        have hsum_img := Finset.sum_le_sum_of_subset_of_nonneg hsub_img
          (f := fun t => ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (t idx) : ℝ) ^ 2)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        rw [Finset.sum_image hinj] at hsum_img
        exact hsum_le.trans ((mul_le_mul_of_nonneg_left (hsum_img.trans hS1_le2) (by positivity)).trans_eq (by ring))
      calc (∑ s ∈ S1 \ Sq, ∏ idx : Fin K × Fin K, (1 : ℝ) / (TZPS.totient2 (s idx) : ℝ) ^ 2)
          ≤ ∑ xp ∈ (Finset.univ : Finset (Fin K × Fin K)) ×ˢ Pq, (4 / (zStar : ℝ)) := hbi.trans (Finset.sum_le_sum hslice)
        _ = 4 * ((K * K : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hS_lost (by positivity)).trans_eq (by ring))
  -- Bound 3: `|I_lost_g| ≤ (32 * K * #Pq / zStar) * D2Gen`
  have hI_lost_g : |∑ g ∈ G1 \ Gq, ∑ s ∈ S1, F1 g s| ≤
      (32 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y := by
    have h1 : |∑ g ∈ G1 \ Gq, ∑ s ∈ S1, F1 g s| ≤
        8 * ∑ g ∈ G1 \ Gq, (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) := by
      have ha := (Finset.abs_sum_le_sum_abs (fun g => ∑ s ∈ S1, F1 g s) (G1 \ Gq)).trans (Finset.sum_le_sum fun g hg =>
        (Finset.abs_sum_le_sum_abs (F1 g) S1).trans (Finset.sum_le_sum fun s hs => hF1_pt g (Finset.mem_sdiff.mp hg).1 s hs))
      simp_rw [← Finset.mul_sum] at ha
      rw [Finset.mul_sum]
      refine ha.trans (Finset.sum_le_sum fun g _ => ?_)
      have h2 := mul_le_mul_of_nonneg_left hS1_le2
        (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (YGen R W Z y g)))
          (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin K))) fun i _ => Nat.cast_nonneg (TZPS.totient2 (g i))))
      linarith only [h2,
        show (4 * (YGen R W Z y g) ^ 2 / ∏ i, (TZPS.totient2 (g i) : ℝ)) * 2 =
          8 * ((YGen R W Z y g) ^ 2 / ∏ i, (TZPS.totient2 (g i) : ℝ)) by ring]
    -- Union bound over `(ℓ0, p) ∈ (univ \ Z) × Pq` with `p ∣ g ℓ0`
    have hcov_ex : ∀ g ∈ G1 \ Gq, ∃ xp ∈ (Finset.univ \ Z) ×ˢ Pq, xp.2 ∣ g xp.1 := by
      intro g hg; obtain ⟨hg1, hngq⟩ := Finset.mem_sdiff.mp hg
      obtain ⟨hg_tb, hgZ⟩ := Finset.mem_filter.mp hg1
      have hg' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1
      have hex : ∃ ℓ0 : Fin K, ¬ Nat.Coprime (g ℓ0) q := by
        by_contra hall; push Not at hall; exact hngq (Finset.mem_filter.mpr ⟨hg_tb, hgZ, hall⟩)
      obtain ⟨ℓ0, hnc⟩ := hex
      have hgne : Nat.gcd (g ℓ0) q ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
      set p := (Nat.gcd (g ℓ0) q).minFac
      have hpp : p.Prime := Nat.minFac_prime hgne
      have hp_g : p ∣ g ℓ0 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hp_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hℓ0Z : ℓ0 ∉ Z := fun h => hpp.not_dvd_one (hgZ ℓ0 h ▸ hp_g)
      have hp_gt : zStar < p := prime_gt_zStar_of_coprime_Wz hWb (hg' ℓ0).2.2.2
        (Nat.mem_primeFactors.mpr ⟨hpp, hp_g, (hg' ℓ0).2.2.1.ne_zero⟩)
      have hpPq : p ∈ Pq := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hp_q, by omega⟩, hp_gt⟩
      exact ⟨(ℓ0, p), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ0, hℓ0Z⟩, hpPq⟩, hp_g⟩
    have hbi : (∑ g ∈ G1 \ Gq, (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) ≤
        ∑ xp ∈ (Finset.univ \ Z) ×ˢ Pq,
          ∑ g ∈ G1.filter (fun g => xp.2 ∣ g xp.1), (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) := by
      have hrew : (∑ xp ∈ (Finset.univ \ Z) ×ˢ Pq,
            ∑ g ∈ G1.filter (fun g => xp.2 ∣ g xp.1), (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) =
          ∑ g ∈ G1, ∑ xp ∈ (Finset.univ \ Z) ×ˢ Pq,
            if xp.2 ∣ g xp.1 then (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) else 0 := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      rw [hrew]
      refine (Finset.sum_le_sum fun g hg => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs; exact div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _); exact le_rfl)
      obtain ⟨xp, hxp_mem, hxp_dvd⟩ := hcov_ex g hg
      have hle := Finset.single_le_sum (f := fun xp : Fin K × ℕ =>
        if xp.2 ∣ g xp.1 then (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) else 0)
        (fun _ _ => by split_ifs; exact div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _); exact le_rfl) hxp_mem
      simpa [hxp_dvd] using hle
    have hslice : ∀ xp ∈ (Finset.univ \ Z) ×ˢ Pq,
        (∑ g ∈ G1.filter (fun g => xp.2 ∣ g xp.1), (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ))) ≤
          (4 / (zStar : ℝ)) * D2Gen R W Z y := by
      rintro ⟨ℓ0, p⟩ hxp
      have hℓ0Z : ℓ0 ∉ Z := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxp).1).2
      have hpPq := (Finset.mem_product.mp hxp).2
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpPq).1
      have hp_gt : zStar < p := (Finset.mem_filter.mp hpPq).2
      let divG : (Fin K → ℕ) → (Fin K → ℕ) := fun g => Function.update g ℓ0 (g ℓ0 / p)
      have hsub_img : (G1.filter (fun g => p ∣ g ℓ0)).image divG ⊆ G1 := by
        intro g' hg'_img; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'_img
        obtain ⟨hg1, hpg⟩ := Finset.mem_filter.mp hg
        obtain ⟨hg_tb, hgZ⟩ := Finset.mem_filter.mp hg1
        have hg_box := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1
        have hdvd_i : ∀ i : Fin K, divG g i ∣ g i := fun i => by
          by_cases hi : i = ℓ0
          · subst hi; dsimp only [divG]; rw [Function.update_self]; exact ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpg]⟩
          · dsimp only [divG]; rw [Function.update_of_ne hi]
        have hsq_g' : divG g ∈ TZPS.SqfTupleBox K R W := TZPS.mem_SqfTupleBox_iff.mpr fun i => by
          have hd := hdvd_i i
          have hpos : 1 ≤ divG g i := by
            by_cases hi : i = ℓ0
            · subst hi; dsimp only [divG]; rw [Function.update_self]; exact Nat.div_pos (Nat.le_of_dvd (hg_box i).1 hpg) hpp.pos
            · dsimp only [divG]; rw [Function.update_of_ne hi]; exact (hg_box i).1
          exact ⟨hpos, (Nat.le_of_dvd (hg_box i).1 hd).trans (hg_box i).2.1, TZPS.squarefree_of_dvd (hg_box i).2.2.1 hd, (hg_box i).2.2.2.coprime_dvd_left hd⟩
        have hpd : (∏ i : Fin K, divG g i) ∣ ∏ i : Fin K, g i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd_i i
        have hg_pos : 0 < ∏ i : Fin K, g i := Finset.prod_pos fun i _ => (hg_box i).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsq_g',
          TZPS.squarefree_of_dvd (Finset.mem_filter.mp hg_tb).2.1 hpd,
          (Nat.le_of_dvd hg_pos hpd).trans (Finset.mem_filter.mp hg_tb).2.2⟩, fun k hk => ?_⟩
        have hkne : k ≠ ℓ0 := fun h => hℓ0Z (h ▸ hk)
        dsimp only [divG]; rw [Function.update_of_ne hkne]; exact hgZ k hk
      have hinj : Set.InjOn divG (G1.filter (fun g => p ∣ g ℓ0) : Set (Fin K → ℕ)) := by
        intro g1 hg1 g2 hg2 heq
        have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg1)).2
        have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg2)).2
        funext i; by_cases hi : i = ℓ0
        · subst hi; have h := congrFun heq i; dsimp only [divG] at h; rw [Function.update_self, Function.update_self] at h
          rw [← Nat.mul_div_cancel' hp1, ← Nat.mul_div_cancel' hp2, h]
        · have h := congrFun heq i; dsimp only [divG] at h; rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h
      have hpt_g : ∀ g ∈ G1.filter (fun g => p ∣ g ℓ0),
          (YGen R W Z y g) ^ 2 / (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) ≤
            (4 / (zStar : ℝ)) * ((YGen R W Z y (divG g)) ^ 2 / (∏ i : Fin K, ((divG g i).totient : ℝ))) := fun g hg => by
        obtain ⟨hg1, hpg⟩ := Finset.mem_filter.mp hg
        have hg_tb := (Finset.mem_filter.mp hg1).1
        have hg' := TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg_tb).1
        have hg'_tb : divG g ∈ TZPS.TupleBox K R W := (Finset.mem_filter.mp (hsub_img (Finset.mem_image_of_mem divG hg))).1
        have hY_le : YGen R W Z y g ≤ YGen R W Z y (divG g) := by
          have hre : g = fun i => divG g i * (if i = ℓ0 then p else 1) := by
            funext i; by_cases hi : i = ℓ0
            · subst hi; dsimp only [divG]; rw [Function.update_self, if_pos rfl, mul_comm, Nat.mul_div_cancel' hpg]
            · dsimp only [divG]; rw [Function.update_of_ne hi, if_neg hi, mul_one]
          conv_lhs => rw [hre]
          exact YGen_mul_le Z y hy_dec (divG g) _ (fun i => by split_ifs; exact hpp.one_le; exact le_rfl)
            (fun k hk => by have hkne : k ≠ ℓ0 := fun h => hℓ0Z (h ▸ hk); exact if_neg hkne)
        have hcop0 : Nat.Coprime p (g ℓ0 / p) := TZPS.coprime_div_of_squarefree (hg' ℓ0).2.2.1 hpg
        have ht2_eq : (∏ i : Fin K, (TZPS.totient2 (g i) : ℝ)) =
            ((p : ℝ) - 2) * ∏ i : Fin K, (TZPS.totient2 (divG g i) : ℝ) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (TZPS.totient2 (g i) : ℝ)) (Finset.mem_univ ℓ0),
              ← Finset.mul_prod_erase Finset.univ (fun i => (TZPS.totient2 (divG g i) : ℝ)) (Finset.mem_univ ℓ0)]
          have hrest : (∏ i ∈ Finset.univ.erase ℓ0, (TZPS.totient2 (g i) : ℝ)) =
              ∏ i ∈ Finset.univ.erase ℓ0, (TZPS.totient2 (divG g i) : ℝ) :=
            Finset.prod_congr rfl fun i hi => by dsimp only [divG]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest]; dsimp only [divG]; rw [Function.update_self]
          have h1 : TZPS.totient2 (g ℓ0) = TZPS.totient2 p * TZPS.totient2 (g ℓ0 / p) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hpg]
            exact totient2_mul_coprime_M hcop0
          rw [h1, totient2_prime_eq hpp, Nat.cast_mul, Nat.cast_sub hpp.two_le, Nat.cast_two]; ring
        have hr_hi := (prod_totient_div_totient2_bounds hWb hR hz4 hzR hg'_tb).2
        have hphi_pos : 0 < ∏ i : Fin K, ((divG g i).totient : ℝ) :=
          Finset.prod_pos fun i _ => by exact_mod_cast Nat.totient_pos.mpr (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg'_tb).1 i).1
        have ht2_pos : 0 < ∏ i : Fin K, (TZPS.totient2 (divG g i) : ℝ) :=
          Finset.prod_pos fun i _ => by
            exact_mod_cast totient2_pos_of_coprime_Wz hWb hz4 (TZPS.mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hg'_tb).1 i).2.2.2
        have hinv_t2 : 1 / (∏ i : Fin K, (TZPS.totient2 (divG g i) : ℝ)) ≤ 2 / (∏ i : Fin K, ((divG g i).totient : ℝ)) := by
          rw [div_le_div_iff₀ ht2_pos hphi_pos, one_mul]; linarith [(div_le_iff₀ ht2_pos).mp hr_hi]
        have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by
          have hpR : (zStar : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
          have hz4R : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz4
          linarith
        have hp2_inv : (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 / (zStar : ℝ) := by
          have hpR : (zStar : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
          have hz4R : (4 : ℝ) ≤ (zStar : ℝ) := by exact_mod_cast hz4
          rw [div_le_div_iff₀ hp2_pos hz_pos]; linarith
        have hYsq := pow_le_pow_left₀ (YGen_nonneg Z y hy_nn g) hY_le 2
        rw [ht2_eq]
        have hre : (YGen R W Z y g) ^ 2 / (((p : ℝ) - 2) * ∏ i : Fin K, (TZPS.totient2 (divG g i) : ℝ)) =
            ((1 / ((p : ℝ) - 2)) * (1 / ∏ i : Fin K, (TZPS.totient2 (divG g i) : ℝ))) * (YGen R W Z y g) ^ 2 := by
          field_simp [hp2_pos.ne', ht2_pos.ne']
        rw [hre]
        have hm1 := mul_le_mul hp2_inv hinv_t2 (by positivity) (by positivity)
        have hm2 := mul_le_mul hm1 hYsq (sq_nonneg _) (by positivity)
        exact hm2.trans_eq (by ring)
      have hsum_le := (Finset.sum_le_sum hpt_g).trans_eq (Finset.mul_sum _ _ _).symm
      have hsum_img := Finset.sum_le_sum_of_subset_of_nonneg hsub_img
        (f := fun g' => (YGen R W Z y g') ^ 2 / (∏ i : Fin K, ((g' i).totient : ℝ)))
        fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      rw [Finset.sum_image hinj] at hsum_img
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hsum_img (by positivity))
    have htot := h1.trans (mul_le_mul_of_nonneg_left (hbi.trans (Finset.sum_le_sum hslice)) (by norm_num))
    have hcard_le : ((Finset.univ \ Z).card : ℝ) ≤ (K : ℝ) := by
      have : (Finset.univ \ Z).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.sdiff_subset)
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    have hconst : (∑ _xp ∈ (Finset.univ \ Z) ×ˢ Pq, (4 / (zStar : ℝ)) * D2Gen R W Z y) ≤
        (4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y := by
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg (α := ℝ) Pq.card))
        (mul_nonneg (by positivity : 0 ≤ 4 / (zStar : ℝ)) hD_nn)
      linarith only [hm,
        show (K : ℝ) * (Pq.card : ℝ) * ((4 / (zStar : ℝ)) * D2Gen R W Z y) =
          (4 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y by ring]
    exact htot.trans ((mul_le_mul_of_nonneg_left hconst (by norm_num)).trans_eq (by ring))
  -- Combine all 3 bounds: `640 (K+1) + 32 K² + 32 K ≤ 1024 (K² + 1)`
  have htri1 := abs_sub ((∑ g ∈ Gq, ∑ s ∈ Sq, (Fq g s - F1 g s)) - ∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s) (∑ g ∈ G1 \ Gq, ∑ s ∈ S1, F1 g s)
  have htri2 := abs_sub (∑ g ∈ Gq, ∑ s ∈ Sq, (Fq g s - F1 g s)) (∑ g ∈ Gq, ∑ s ∈ S1 \ Sq, F1 g s)
  have hcoef : 640 * ((K + 1 : ℕ) : ℝ) + 32 * ((K * K : ℕ) : ℝ) + 32 * (K : ℝ) ≤ 1024 * ((K * K + 1 : ℕ) : ℝ) := by
    have hnat : 640 * (K + 1) + 32 * (K * K) + 32 * K ≤ 1024 * (K * K + 1) := by
      have hK_le : K ≤ K * K + 1 := by have := Nat.le_mul_self K; omega
      nlinarith
    exact_mod_cast hnat
  have hfac_nn : 0 ≤ ((Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y := by positivity
  have hcomb := mul_le_mul_of_nonneg_right hcoef hfac_nn
  linarith only [htri1, htri2, hI_common, hI_lost_s, hI_lost_g, hcomb,
    show (640 * ((K + 1 : ℕ) : ℝ) + 32 * ((K * K : ℕ) : ℝ) + 32 * (K : ℝ)) * (((Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y) =
      (640 * ((K + 1 : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y +
      (32 * ((K * K : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y +
      (32 * (K : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y by ring,
    show (1024 * ((K * K + 1 : ℕ) : ℝ)) * (((Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y) =
      (1024 * ((K * K + 1 : ℕ) : ℝ) * (Pq.card : ℝ) / (zStar : ℝ)) * D2Gen R W Z y by ring]

end Merikoski4

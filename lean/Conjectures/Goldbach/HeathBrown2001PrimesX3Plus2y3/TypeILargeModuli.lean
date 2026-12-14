import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIEquidistribution

/-!
# Module 4C: Large-Moduli Type I Distribution Bounds via Minkowski Shortest-Vector Grouping

Extends Type I upper bounds for coprime pairs (a, b) in [1, N]^2 with d | a^3 + 2*b^3
beyond d <= N all the way to D <= N^(2 - delta) using the 2D Minkowski shortest-vector
decomposition from Module 4A:

1. Squarefree divisor sum bound:
     sum_{d | M, squarefree} rhoCubic d <= 4^(omega(M)) <= C(eta) * M^eta for any eta > 0.
2. 2D l_infinity shell sum:
     sum_{0 < max(|u|, |v|) <= S} 1 / max(|u|, |v|) <= 12 * S.
3. Averaged Minkowski shortest-vector reciprocal sum:
     sum_{1 <= d <= D, squarefree} sum_{r in cubicCongRoots d} 1 / lambda_1(d, r)
       <= C(eps) * D^(1/2 + eps).
4. Averaged large-moduli upper bound for coprimeCubicDivSet N d over D_1 <= d <= D_2:
     sum_{D_1 <= d <= D_2, sqf} #(coprimeCubicDivSet N d)
       <= 4 * N^2 * sum (rhoCubic d / d) + C(eps) * N * D_2^(1/2 + eps) + D_2 * (log D_2 + 1)^2.
5. Power-saving corollary at D <= N^(2 - delta): the Minkowski error is O(N^(2 - delta^2 / 4)).
-/

namespace HeathBrown2001

open Finset

/-! ## Section 1: Squarefree Divisor Sum Bound 4^(omega(M)) <= C(eta) * M^eta -/

/-- The map S |-> prod_{p in S} p sends subsets of M.primeFactors to squarefree divisors of M. -/
lemma prod_subset_primeFactors_mem_divisors {M : ℕ} (hM : M ≠ 0) {S : Finset ℕ}
    (hS : S ⊆ M.primeFactors) :
    (∏ p ∈ S, p) ∈ M.divisors.filter Squarefree := by
  rw [Finset.mem_filter, Nat.mem_divisors]
  have hsqf : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
      have hs_sub : s ⊆ M.primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right (fun q hqs => ?_)
        have hq : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hqs)
        have hne : p ≠ q := fun h => hps (h ▸ hqs)
        exact (Nat.coprime_primes hp hq).mpr hne
      rw [Finset.prod_insert hps]
      exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs_sub⟩
  have hdvd : (∏ p ∈ S, p) ∣ M := by
    clear hsqf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
      have hpd : p ∣ M := Nat.dvd_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
      have hs_sub : s ⊆ M.primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hsd : (∏ q ∈ s, q) ∣ M := ih hs_sub
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right (fun q hqs => ?_)
        have hq : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hqs)
        have hne : p ≠ q := fun h => hps (h ▸ hqs)
        exact (Nat.coprime_primes hp hq).mpr hne
      rw [Finset.prod_insert hps]
      exact hcop.mul_dvd_of_dvd_of_dvd hpd hsd
  exact ⟨⟨hdvd, hM⟩, hsqf⟩

/-- Every squarefree divisor d of M > 0 equals prod_{p in d.primeFactors} p with
    d.primeFactors subset M.primeFactors. -/
lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, p) = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨m, rfl⟩ := hpd
      have hm0 : m ≠ 0 := fun h => hd0 (by simp [h])
      have hpndvd : ¬ p ∣ m := by
        intro hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hd p (mul_dvd_mul_left p hpm)))
      have hm_sqf : Squarefree m := hd.of_mul_right
      have hm_lt : m < p * m := by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm0]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        ext q; simp
      have hp_not_mem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hpndvd]
      rw [hpf, Finset.prod_insert hp_not_mem, ih m hm_lt hm_sqf hm0]

/-- Sum of rhoCubic d over all squarefree divisors d of M > 0 is at most 4^(omega(M)). -/
theorem sum_rhoCubic_squarefree_divisors_le (M : ℕ) (hM : 0 < M) :
    (∑ d ∈ M.divisors.filter Squarefree, rhoCubic d) ≤ 4 ^ M.primeFactors.card := by
  have hM0 : M ≠ 0 := hM.ne'
  have hstep1 : (∑ d ∈ M.divisors.filter Squarefree, rhoCubic d) ≤
      ∑ d ∈ M.divisors.filter Squarefree, 3 ^ d.primeFactors.card :=
    Finset.sum_le_sum (fun d hd => rhoCubic_le_three_pow_of_squarefree (Finset.mem_filter.mp hd).2)
  have hbij : (∑ d ∈ M.divisors.filter Squarefree, 3 ^ d.primeFactors.card) =
      ∑ S ∈ M.primeFactors.powerset, 3 ^ S.card := by
    refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hM0
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsq1 := (Finset.mem_filter.mp hd₁).2
      have hsq2 := (Finset.mem_filter.mp hd₂).2
      rw [← prod_primeFactors_eq_of_squarefree hsq1, ← prod_primeFactors_eq_of_squarefree hsq2, heq]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨∏ p ∈ S, p, prod_subset_primeFactors_mem_divisors hM0 hS, ?_⟩
      -- (prod_{p in S} p).primeFactors = S since all elements of S are prime.
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p s hps ih =>
        have hp : p.Prime := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p s))
        have hs_sub : s ⊆ M.primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hS
        have hprod_ne : (∏ q ∈ s, q) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro q hqs
          exact (Nat.prime_of_mem_primeFactors (hs_sub hqs)).ne_zero
        rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors,
            ih hs_sub]
        ext q; simp
    · intro _ _; rfl
  have hbinom_all : ∀ P : Finset ℕ, (∑ S ∈ P.powerset, 3 ^ S.card) = 4 ^ P.card := by
    intro P
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · have hshift : ∑ x ∈ s.powerset, 3 ^ (insert p x).card =
            3 * ∑ x ∈ s.powerset, 3 ^ x.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          have hpx : p ∉ x := fun h => hps (Finset.mem_powerset.mp hx h)
          have hci : (insert p x).card = x.card + 1 := by simp [hpx]
          rw [hci, pow_succ']
        have hcs : (insert p s).card = s.card + 1 := by simp [hps]
        rw [hshift, ih, hcs, pow_succ']
        ring
      · intro x hx y hy hxy
        have hpx : p ∉ x := fun h => hps (Finset.mem_powerset.mp hx h)
        have hpy : p ∉ y := fun h => hps (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase p) hxy
        simpa [Finset.erase_insert hpx, Finset.erase_insert hpy] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨x, _, rfl⟩
        exact hps (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self p x))
  have hbinom := hbinom_all M.primeFactors
  omega

/-- Elementary divisor-power bound: for every eta > 0, there exists C > 0 such that
    4^(omega(M)) <= C * M^eta for all M >= 1. -/
theorem four_pow_primeFactors_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → (4 ^ M.primeFactors.card : ℝ) ≤ C * (M : ℝ) ^ η := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((4 : ℝ) ^ (1 / η))
  refine ⟨(4 : ℝ) ^ B, by positivity, fun M hM => ?_⟩
  have hM0 : M ≠ 0 := by omega
  let S_small := M.primeFactors.filter (fun p => p < B)
  let S_large := M.primeFactors.filter (fun p => B ≤ p)
  have hdisj : Disjoint S_small S_large := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_small, S_large, Finset.mem_filter] at h1 h2
    omega
  have hunion : S_small ∪ S_large = M.primeFactors := by
    ext p
    simp only [S_small, S_large, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : p < B
      · left; exact ⟨h, hlt⟩
      · right; exact ⟨h, by omega⟩
  have hcard_eq : M.primeFactors.card = S_small.card + S_large.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall_le : S_small.card ≤ B := by
    have hsub : S_small ⊆ Finset.range B := by
      intro p hp
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hp).2
    calc S_small.card ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := by simp
  have hsmall_pow : (4 : ℝ) ^ S_small.card ≤ (4 : ℝ) ^ B :=
    pow_le_pow_right₀ (by norm_num) hsmall_le
  have hB_pow : (4 : ℝ) ≤ (B : ℝ) ^ η := by
    have h1 : (4 : ℝ) = ((4 : ℝ) ^ (1 / η)) ^ η := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      field_simp [hη.ne']
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hB.le hη.le
  have hlarge_pow : (4 : ℝ) ^ S_large.card ≤ (M : ℝ) ^ η := by
    have hterm : ∀ p ∈ S_large, (4 : ℝ) ≤ (p : ℝ) ^ η := by
      intro p hp
      have hpB : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact le_trans hB_pow (Real.rpow_le_rpow (Nat.cast_nonneg B) hpB hη.le)
    have hprod_le : (4 : ℝ) ^ S_large.card ≤ ∏ p ∈ S_large, (p : ℝ) ^ η := by
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, (4 : ℝ) ≤ (p : ℝ) ^ η) →
          (4 : ℝ) ^ T.card ≤ ∏ p ∈ T, (p : ℝ) ^ η := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p t hpt ih =>
          have hci : (insert p t).card = t.card + 1 := by simp [hpt]
          rw [hci, pow_succ', Finset.prod_insert hpt]
          exact mul_le_mul (hT p (Finset.mem_insert_self p t))
            (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))) (by positivity) (by positivity)
      exact haux S_large hterm
    have hprod_eq : (∏ p ∈ S_large, (p : ℝ) ^ η) = ((∏ p ∈ S_large, p : ℕ) : ℝ) ^ η := by
      induction S_large using Finset.induction_on with
      | empty => simp
      | @insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]
    have hprod_dvd : (∏ p ∈ S_large, p) ∣ M :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp
        (prod_subset_primeFactors_mem_divisors hM0 (Finset.filter_subset _ _))).1).1
    have hprod_le_M : ((∏ p ∈ S_large, p : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hprod_rpow_le : ((∏ p ∈ S_large, p : ℕ) : ℝ) ^ η ≤ (M : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_le_M hη.le
    linarith [hprod_le, hprod_eq, hprod_rpow_le]
  rw [hcard_eq, pow_add]
  exact mul_le_mul hsmall_pow hlarge_pow (by positivity) (by positivity)

/-! ## Section 2: 2D l_infinity Shell Sum Bound -/

/-- The l_infinity sphere of radius L in Z^2: {(u, v) : max(|u|, |v|) = L}. -/
def shellSet (L : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(L : ℤ)) (L : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ))).filter
    (fun p => max p.1.natAbs p.2.natAbs = L)

/-- The punctured l_infinity box [-S, S]^2 \ {(0, 0)}. -/
def boxPunctured (S : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(S : ℤ)) (S : ℤ)) ×ˢ (Finset.Icc (-(S : ℤ)) (S : ℤ))).filter
    (fun p => p ≠ (0, 0))

lemma shellSet_card_le (L : ℕ) (hL : 1 ≤ L) : (shellSet L).card ≤ 12 * L := by
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let E : Finset ℤ := {-(L : ℤ), (L : ℤ)}
  have hsub : shellSet L ⊆ (E ×ˢ I) ∪ (I ×ˢ E) := by
    intro p hp
    simp only [shellSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    rcases le_total p.2.natAbs p.1.natAbs with h | h
    · left
      have h1 : p.1.natAbs = L := by rw [← hp.2, max_eq_left h]
      refine ⟨?_, Finset.mem_Icc.mpr hp.1.2⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      omega
    · right
      have h2 : p.2.natAbs = L := by rw [← hp.2, max_eq_right h]
      refine ⟨Finset.mem_Icc.mpr hp.1.1, ?_⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]
      omega
  have hI_card : I.card = 2 * L + 1 := by
    dsimp [I]; rw [Int.card_Icc]; omega
  have hE_card : E.card ≤ 2 := Finset.card_le_two
  calc (shellSet L).card
      ≤ ((E ×ˢ I) ∪ (I ×ˢ E)).card := Finset.card_le_card hsub
    _ ≤ (E ×ˢ I).card + (I ×ˢ E).card := Finset.card_union_le _ _
    _ = E.card * I.card + I.card * E.card := by simp [Finset.card_product]
    _ ≤ 2 * (2 * L + 1) + (2 * L + 1) * 2 := by
        rw [hI_card]
        nlinarith
    _ ≤ 12 * L := by omega

/-- Shell sum bound: sum_{0 < max(|u|, |v|) <= S} 1 / max(|u|, |v|) <= 12 * S. -/
theorem sum_inv_max_norm_boxPunctured_le (S : ℕ) :
    (∑ p ∈ boxPunctured S, (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)) ≤ 12 * (S : ℝ) := by
  have hpart : boxPunctured S = (Finset.Icc 1 S).biUnion shellSet := by
    ext p
    simp only [boxPunctured, shellSet, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hne⟩
      refine ⟨max p.1.natAbs p.2.natAbs, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, rfl⟩⟩
      · by_contra h0
        apply hne
        exact Prod.ext (by omega) (by omega)
      · exact max_le (by omega) (by omega)
      · constructor <;> omega
      · constructor <;> omega
    · rintro ⟨L, ⟨hL1, hLS⟩, ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hmax⟩⟩
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      intro heq
      rw [heq] at hmax
      simp at hmax
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 S : Set ℕ) shellSet := by
    intro L₁ _ L₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [shellSet, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  calc ∑ L ∈ Finset.Icc 1 S, ∑ p ∈ shellSet L, (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
      = ∑ L ∈ Finset.Icc 1 S, ((shellSet L).card : ℝ) / (L : ℝ) := by
        refine Finset.sum_congr rfl (fun L _ => ?_)
        have hconst : ∑ p ∈ shellSet L, (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ) =
            ∑ _p ∈ shellSet L, (1 : ℝ) / (L : ℝ) :=
          Finset.sum_congr rfl (fun p hp => by
            have hmax : max p.1.natAbs p.2.natAbs = L := (Finset.mem_filter.mp hp).2
            rw [← Nat.cast_max, hmax])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ _L ∈ Finset.Icc 1 S, (12 : ℝ) := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        rw [div_le_iff₀ hL_pos]
        exact_mod_cast shellSet_card_le L hL1
    _ = 12 * (S : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-! ## Section 3: Averaged Minkowski Shortest-Vector Reciprocal Sum -/

/-- Sum of 1 / lambda_1(d, r) over all congruence roots r in cubicCongRoots d. -/
noncomputable def invShortestVecSum (d : ℕ) : ℝ :=
  if h : d = 0 then 0
  else
    haveI : NeZero d := ⟨h⟩
    ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)

lemma invShortestVecSum_nonneg (d : ℕ) : 0 ≤ invShortestVecSum d := by
  unfold invShortestVecSum
  split_ifs with h
  · exact le_rfl
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- Averaged Minkowski reciprocal sum over squarefree moduli d <= D:
    for every eps > 0, there exists C > 0 such that
      sum_{1 <= d <= D, squarefree} invShortestVecSum d <= C * D^(1/2 + eps). -/
theorem sum_invShortestVecSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, invShortestVecSum d) ≤
        C * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  let η : ℝ := 2 * ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := four_pow_primeFactors_card_le_rpow hη
  refine ⟨12 * C₀ * (3 : ℝ) ^ η, by positivity, fun D hD => ?_⟩
  let S : ℕ := Nat.sqrt D
  -- For each squarefree d in [1, D] and r in cubicCongRoots d, choose a shortest vector in boxPunctured S.
  have hinner_le : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      invShortestVecSum d ≤
        ∑ p ∈ boxPunctured S,
          if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
            (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
          else 0 := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd_mem.1).2
    have hd0 : d ≠ 0 := by omega
    have : NeZero d := ⟨hd0⟩
    have hinv_eq : invShortestVecSum d =
        ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
      unfold invShortestVecSum
      simp [hd0]
    rw [hinv_eq]
    -- Each r picks a shortest vector p(r) in boxPunctured S with d | p(r).1^3 + 2*p(r).2^3.
    have hex_p : ∀ r ∈ cubicCongRoots d,
        ∃ p ∈ boxPunctured S,
          max p.1.natAbs p.2.natAbs = shortestVecNorm d (r.val : ℤ) ∧
          (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 := by
      intro r hr
      obtain ⟨u, v, huv_norm, huv_dvd⟩ := exists_shortestVec (by omega : 0 < d) (r.val : ℤ)
      have hL_pos : 0 < shortestVecNorm d (r.val : ℤ) := shortestVecNorm_pos d (r.val : ℤ)
      have hL_le_S : shortestVecNorm d (r.val : ℤ) ≤ S :=
        le_trans (shortestVecNorm_le_sqrt (by omega : 0 < d) (r.val : ℤ)) (Nat.sqrt_le_sqrt hdD)
      have hr_zero : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr).2
      have hr_dvd : (d : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
        push_cast; rw [ZMod.natCast_zmod_val]; exact hr_zero
      refine ⟨(u, v), ?_, huv_norm, dvd_cubic_of_cong hr_dvd huv_dvd⟩
      simp only [boxPunctured, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hu_le : u.natAbs ≤ S := le_trans (huv_norm ▸ le_max_left _ _) hL_le_S
      have hv_le : v.natAbs ≤ S := le_trans (huv_norm ▸ le_max_right _ _) hL_le_S
      have huZ : -(S : ℤ) ≤ u ∧ u ≤ (S : ℤ) := by
        have h1 : |u| ≤ (S : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hu_le
        exact abs_le.mp h1
      have hvZ : -(S : ℤ) ≤ v ∧ v ≤ (S : ℤ) := by
        have h1 : |v| ≤ (S : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hv_le
        exact abs_le.mp h1
      refine ⟨⟨huZ, hvZ⟩, ?_⟩
      intro heq
      have h0 : u = 0 ∧ v = 0 := ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have hzero : shortestVecNorm d (r.val : ℤ) = 0 := by
        simpa [h0.1, h0.2] using huv_norm.symm
      omega
    -- Bound each term 1 / lambda_1(d, r) by sum_{p in boxPunctured S, d | p.1^3 + 2*p.2^3} 1 / ||p||.
    have hterm_le : ∀ r ∈ cubicCongRoots d,
        (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) ≤
          ∑ p ∈ boxPunctured S,
            if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
              (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
            else 0 := by
      intro r hr
      obtain ⟨p₀, hp₀_mem, hp₀_norm, hp₀_dvd⟩ := hex_p r hr
      have hsingle := Finset.single_le_sum
        (f := fun p : ℤ × ℤ =>
          if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
            (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
          else 0)
        (fun _ _ => by split_ifs <;> positivity) hp₀_mem
      simp only [hp₀_dvd, ↓reduceIte] at hsingle
      rw [← Nat.cast_max, hp₀_norm] at hsingle
      exact hsingle
    calc ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)
        ≤ ∑ _r ∈ cubicCongRoots d,
            ∑ p ∈ boxPunctured S,
              if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
                (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
              else 0 := Finset.sum_le_sum hterm_le
      _ = ((cubicCongRoots d).card : ℝ) *
            ∑ p ∈ boxPunctured S,
              if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
                (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
              else 0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ boxPunctured S,
            if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
              (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
            else 0 := by
          rw [← rhoCubic_eq_card, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          split_ifs <;> ring
  -- Sum over squarefree d in [1, D] and swap the double sum!
  calc ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, invShortestVecSum d
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
          ∑ p ∈ boxPunctured S,
            if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
              (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
            else 0 := Finset.sum_le_sum hinner_le
    _ = ∑ p ∈ boxPunctured S,
          ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
            if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
              (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
            else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ boxPunctured S,
          (C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε) * ((1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp_mem := Finset.mem_filter.mp hp
        have hp_ne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hp_mem.2 (Prod.ext hall.1 hall.2)
        let M : ℕ := (p.1 ^ 3 + 2 * p.2 ^ 3).natAbs
        have hM_pos : 0 < M := Int.natAbs_pos.mpr (cubic_form_ne_zero hp_ne)
        -- Every d in the inner sum is a squarefree divisor of M.
        have hsub_div : ((Finset.Icc 1 D).filter Squarefree).filter
            (fun d : ℕ => (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3) ⊆ M.divisors.filter Squarefree := by
          intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          refine ⟨⟨?_, hM_pos.ne'⟩, hd.1.2⟩
          exact Int.ofNat_dvd_left.mp hd.2
        have hinner_M :
            (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              if (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then
                (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)
              else 0) ≤
            (4 ^ M.primeFactors.card : ℝ) * ((1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)) := by
          rw [← Finset.sum_filter]
          have hpull : (∑ d ∈ ((Finset.Icc 1 D).filter Squarefree).filter
              (fun d : ℕ => (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3),
                (rhoCubic d : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)) =
              (∑ d ∈ ((Finset.Icc 1 D).filter Squarefree).filter
                (fun d : ℕ => (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3), (rhoCubic d : ℝ)) *
                ((1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d _ => by ring)
          rw [hpull]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsum_sub : (∑ d ∈ ((Finset.Icc 1 D).filter Squarefree).filter
              (fun d : ℕ => (d : ℤ) ∣ p.1 ^ 3 + 2 * p.2 ^ 3), (rhoCubic d : ℝ)) ≤
              ∑ d ∈ M.divisors.filter Squarefree, (rhoCubic d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_div (fun _ _ _ => Nat.cast_nonneg _)
          have h4 : (∑ d ∈ M.divisors.filter Squarefree, (rhoCubic d : ℝ)) ≤
              (4 ^ M.primeFactors.card : ℝ) := by
            exact_mod_cast sum_rhoCubic_squarefree_divisors_le M hM_pos
          exact le_trans hsum_sub h4
        -- Bound M <= 3 * S^3 <= 3 * D^(3/2), hence M^eta <= 3^eta * D^eps.
        have hM_le : (M : ℝ) ≤ 3 * (D : ℝ) ^ ((3 : ℝ) / 2) := by
          have hbox := Finset.mem_product.mp hp_mem.1
          have hu_le : |p.1| ≤ (S : ℤ) := by
            have := Finset.mem_Icc.mp hbox.1; rw [abs_le]; exact this
          have hv_le : |p.2| ≤ (S : ℤ) := by
            have := Finset.mem_Icc.mp hbox.2; rw [abs_le]; exact this
          have hMZ : (M : ℤ) ≤ 3 * (S : ℤ) ^ 3 := by
            have h1 : (M : ℤ) = |p.1 ^ 3 + 2 * p.2 ^ 3| := Int.natCast_natAbs _
            rw [h1]
            have htri : |p.1 ^ 3 + 2 * p.2 ^ 3| ≤ |p.1 ^ 3| + |2 * p.2 ^ 3| := abs_add_le _ _
            rw [abs_pow, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
            have hu3 : |p.1| ^ 3 ≤ (S : ℤ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_le 3
            have hv3 : |p.2| ^ 3 ≤ (S : ℤ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv_le 3
            linarith
          have hMR : (M : ℝ) ≤ 3 * (S : ℝ) ^ 3 := by exact_mod_cast hMZ
          have hS_le : (S : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 2) := by
            have hSsq : (S : ℝ) ^ 2 ≤ (D : ℝ) := by
              have : S * S ≤ D := Nat.sqrt_le D
              have hR : (S : ℝ) * (S : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
              linarith [sq (S : ℝ)]
            calc (S : ℝ) = ((S : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg S)]
                  norm_num
              _ ≤ (D : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hSsq (by norm_num)
          have hS3 : (S : ℝ) ^ 3 ≤ (D : ℝ) ^ ((3 : ℝ) / 2) := by
            calc (S : ℝ) ^ 3 ≤ ((D : ℝ) ^ ((1 : ℝ) / 2)) ^ 3 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le 3
              _ = (D : ℝ) ^ ((3 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D)]
                  norm_num
          linarith
        have h4_le : (4 ^ M.primeFactors.card : ℝ) ≤ C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε := by
          have h1 := hC₀ M hM_pos
          have h2 : (M : ℝ) ^ η ≤ (3 * (D : ℝ) ^ ((3 : ℝ) / 2)) ^ η :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le hη.le
          have h3 : (3 * (D : ℝ) ^ ((3 : ℝ) / 2)) ^ η = (3 : ℝ) ^ η * (D : ℝ) ^ ε := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg D) _),
                ← Real.rpow_mul (Nat.cast_nonneg D)]
            congr 2
            dsimp [η]; ring
          have hmul := mul_le_mul_of_nonneg_left (h3 ▸ h2) hC₀_pos.le
          linarith [show C₀ * ((3 : ℝ) ^ η * (D : ℝ) ^ ε) = C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε by ring]
        exact le_trans hinner_M (mul_le_mul_of_nonneg_right h4_le (by positivity))
    _ = (C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε) *
          ∑ p ∈ boxPunctured S, (1 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε) * (12 * (S : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_max_norm_boxPunctured_le S) (by positivity)
    _ ≤ (C₀ * (3 : ℝ) ^ η * (D : ℝ) ^ ε) * (12 * (D : ℝ) ^ ((1 : ℝ) / 2)) := by
        have hS_le : (S : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 2) := by
          have hSsq : (S : ℝ) ^ 2 ≤ (D : ℝ) := by
            have : S * S ≤ D := Nat.sqrt_le D
            have hR : (S : ℝ) * (S : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
            linarith [sq (S : ℝ)]
          calc (S : ℝ) = ((S : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg S)]
                norm_num
            _ ≤ (D : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hSsq (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (12 * C₀ * (3 : ℝ) ^ η) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
        rw [Real.rpow_add hD_pos]
        ring

/-! ## Section 4: Averaged Large-Moduli Type I Upper Bound and Power Saving -/

/-- Averaged large-moduli upper bound for coprimeCubicDivSet N d over squarefree d in [D₁, D₂]:
    for every eps > 0, there exists C > 0 such that
      sum_{D₁ <= d <= D₂, sqf} #(coprimeCubicDivSet N d)
        <= 4 * N^2 * sum_{D₁ <= d <= D₂, sqf} (rhoCubic d / d)
           + C * N * D₂^(1/2 + eps) + D₂ * (log D₂ + 1)^2. -/
theorem sum_coprimeCubicDivSet_card_le_large_moduli {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D₁ D₂ : ℕ), 1 ≤ D₁ → D₁ ≤ D₂ →
      (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, ((coprimeCubicDivSet N d).card : ℝ)) ≤
        4 * (N : ℝ) ^ 2 *
          (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, (rhoCubic d : ℝ) / (d : ℝ)) +
        C * (N : ℝ) * (D₂ : ℝ) ^ ((1 : ℝ) / 2 + ε) +
        (D₂ : ℝ) * (Real.log (D₂ : ℝ) + 1) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_invShortestVecSum_le hε
  refine ⟨5 * C₀, by positivity, fun N D₁ D₂ hD₁ hD₁₂ => ?_⟩
  have hD₂ : 1 ≤ D₂ := le_trans hD₁ hD₁₂
  -- Per-modulus bound using Module 4A's latticeBoxSet_card_le_minkowski.
  have hper : ∀ d ∈ (Finset.Icc D₁ D₂).filter Squarefree,
      ((coprimeCubicDivSet N d).card : ℝ) ≤
        4 * (N : ℝ) ^ 2 * ((rhoCubic d : ℝ) / (d : ℝ)) +
        5 * (N : ℝ) * invShortestVecSum d +
        (rhoCubic d : ℝ) := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd_mem.1).1; omega
    have hd0 : d ≠ 0 := hd_pos.ne'
    have : NeZero d := ⟨hd0⟩
    rw [coprimeCubicDivSet_card_eq_sum N d, Nat.cast_sum]
    have hinv_eq : invShortestVecSum d =
        ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
      unfold invShortestVecSum; simp [hd0]
    have hsum_le : (∑ r ∈ cubicCongRoots d, ((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ)) ≤
        ∑ r ∈ cubicCongRoots d,
          (4 * (N : ℝ) ^ 2 / (d : ℝ) +
            5 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hsub : ((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) ≤
          ((latticeBoxSet N d (r.val : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact le_trans hsub (latticeBoxSet_card_le_minkowski N d hd_pos (r.val : ℤ))
    have hrhs_eq :
        (∑ r ∈ cubicCongRoots d,
          (4 * (N : ℝ) ^ 2 / (d : ℝ) +
            5 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1)) =
        4 * (N : ℝ) ^ 2 * ((rhoCubic d : ℝ) / (d : ℝ)) +
        5 * (N : ℝ) * invShortestVecSum d +
        (rhoCubic d : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, ← rhoCubic_eq_card, hinv_eq, Finset.mul_sum]
      have hmid : (∑ r ∈ cubicCongRoots d, 5 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)) =
          ∑ r ∈ cubicCongRoots d, 5 * (N : ℝ) * ((1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hmid]; ring
    linarith
  have hsum_all := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hsub_D₂ : (Finset.Icc D₁ D₂).filter Squarefree ⊆ (Finset.Icc 1 D₂).filter Squarefree := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by omega, hd.1.2⟩, hd.2⟩
  have hmink_sum : (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, invShortestVecSum d) ≤
      C₀ * (D₂ : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_D₂
      (fun d _ _ => invShortestVecSum_nonneg d)
    exact le_trans h1 (hC₀ D₂ hD₂)
  have hrho_sum : (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, (rhoCubic d : ℝ)) ≤
      (D₂ : ℝ) * (Real.log (D₂ : ℝ) + 1) ^ 2 := by
    have h1 : (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, (rhoCubic d : ℝ)) ≤
        ∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, (tau3 d : ℝ) :=
      Finset.sum_le_sum (fun d hd => by
        exact_mod_cast rhoCubic_le_tau3_of_squarefree (Finset.mem_filter.mp hd).2)
    have h2 : (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, (tau3 d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 D₂, (tau3 d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Subset.trans hsub_D₂ (Finset.filter_subset _ _))
        (fun _ _ _ => Nat.cast_nonneg _)
    exact le_trans (le_trans h1 h2) (sum_tau3_Icc_le D₂ hD₂)
  have hmid_le : 5 * (N : ℝ) * (∑ d ∈ (Finset.Icc D₁ D₂).filter Squarefree, invShortestVecSum d) ≤
      5 * C₀ * (N : ℝ) * (D₂ : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    have := mul_le_mul_of_nonneg_left hmink_sum (by positivity : (0 : ℝ) ≤ 5 * (N : ℝ))
    linarith [show 5 * (N : ℝ) * (C₀ * (D₂ : ℝ) ^ ((1 : ℝ) / 2 + ε)) =
        5 * C₀ * (N : ℝ) * (D₂ : ℝ) ^ ((1 : ℝ) / 2 + ε) by ring]
  linarith

/-- Power-saving exponent check: for 0 < delta < 1 and D <= N^(2 - delta), the Minkowski
    error scale N * D^(1/2 + delta / 4) is bounded by N^(2 - delta^2 / 4). -/
theorem large_moduli_error_power_saving {δ : ℝ} (hδ0 : 0 < δ)
    {N D : ℕ} (hN : 1 ≤ N) (hD : (D : ℝ) ≤ (N : ℝ) ^ (2 - δ)) :
    (N : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + δ / 4) ≤ (N : ℝ) ^ (2 - δ ^ 2 / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow_le : (D : ℝ) ^ ((1 : ℝ) / 2 + δ / 4) ≤ ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + δ / 4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg D) hD (by positivity)
  have hmul_pow : (N : ℝ) * ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + δ / 4) =
      (N : ℝ) ^ (2 - δ ^ 2 / 4) := by
    calc (N : ℝ) * ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + δ / 4)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((2 - δ) * ((1 : ℝ) / 2 + δ / 4)) := by
          rw [Real.rpow_one, ← Real.rpow_mul hN_pos.le]
      _ = (N : ℝ) ^ ((1 : ℝ) + (2 - δ) * ((1 : ℝ) / 2 + δ / 4)) := by
          rw [← Real.rpow_add hN_pos]
      _ = (N : ℝ) ^ (2 - δ ^ 2 / 4) := by congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left hpow_le hN_pos.le
  linarith

end HeathBrown2001

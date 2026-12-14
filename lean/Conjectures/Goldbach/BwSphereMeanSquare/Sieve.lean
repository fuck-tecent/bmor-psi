import Conjectures.Goldbach.BwSphereMeanSquare.Base
namespace Sphere
open Filter

open Finset OAI.Problem337
noncomputable section

/-- Either both primes survive the sieve, or one belongs to the sieving primes. -/
private theorem card_pairs_le_sifted (m A B P : ℕ) (hP : P ≠ 0) :
    ((Ico A B).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime)).card ≤
      ((Ico A B).filter (fun p => P.Coprime (p * (m - p)))).card +
        2 * P.primeFactors.card := by
  classical
  let S := (Ico A B).filter (fun p => P.Coprime (p * (m - p)))
  let T := P.primeFactors
  let U := T.image (fun p => m - p)
  have hsub : (Ico A B).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime) ⊆
      S ∪ (T ∪ U) := by
    intro p hp
    obtain ⟨hpI, hpm, hprime, hother⟩ := mem_filter.mp hp
    by_cases hpd : p ∣ P
    · exact mem_union_right _ (mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hprime, hpd, hP⟩))
    by_cases hqd : m - p ∣ P
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨m - p, Nat.mem_primeFactors.mpr ⟨hother, hqd, hP⟩, Nat.sub_sub_self hpm.le⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hpI,
      (hprime.coprime_iff_not_dvd.mpr hpd).symm.mul_right
        (hother.coprime_iff_not_dvd.mpr hqd).symm⟩)
  have hcard : U.card ≤ T.card := card_image_le
  have hsum := card_union_le T U
  change _ ≤ S.card + 2 * T.card
  exact (card_le_card hsub).trans ((card_union_le S (T ∪ U)).trans (by omega))

/-- The sieve bound applies to the original interval after clipping at the target. -/
private theorem interval_bound (m A H y : ℕ) (hm : 2 ∣ m) (hy : 2 ≤ y) :
    (((Ico A (A + H)).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime)).card : ℝ) ≤
      (H : ℝ) / GoldbachSelberg.denominator m (primorial y) (y ^ 8) +
        ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) + 2 * (y : ℝ)) := by
  classical
  let P := primorial y
  let z := y ^ 8
  let D := GoldbachSelberg.denominator m P z
  have hz : 1 ≤ z := Nat.one_le_pow 8 y (by omega)
  have hP := squarefree_primorial y
  have hD : 0 < D := GoldbachSelberg.denominator_pos m P hm hP hz
  by_cases hA : A ≤ m
  swap
  · have hempty : (Ico A (A + H)).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := mem_filter.mp hp
      have hi := mem_Ico.mp h.1
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg H) hD.le) (by positivity)
  let B := min (A + H) m
  let L := B - A
  have hAB : A ≤ B := le_min (by omega) hA
  have hB : B = A + L := by dsimp [L]; omega
  have hLH : L ≤ H := by
    have := min_le_left (A + H) m
    change B ≤ A + H at this
    dsimp [L]
    omega
  have hclip : (Ico A (A + H)).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime) =
      (Ico A B).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime) := by
    ext p
    simp only [mem_filter, mem_Ico, B, lt_min_iff]
    tauto
  let s := PrimePairSieve.imageSieve (Ico A B) (fun p => p * (m - p)) P hP
    (goldbachSieveDensity m) (goldbachSieveDensity_isMultiplicative m)
    (fun p hp _ => goldbachSieveDensity_prime_pos m p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one m p hp (fun _ => hm))
  have hrem (d : ℕ) [NeZero d] : |s.rem d| ≤ goldbachSieveRootCount m d := by
    have hfilter : (Ico A B).filter (fun p => d ∣ p * (m - p)) =
        (Ico A (A + L)).filter (fun p : ℕ =>
          (p : ZMod d) * ((m : ZMod d) - (p : ZMod d)) = 0) := by
      rw [← hB]
      apply filter_congr
      intro p hp
      exact goldbach_polynomial_dvd_iff_zmod m d p
        ((mem_Ico.mp hp).2.le.trans (min_le_right _ _))
    dsimp only [s]
    rw [PrimePairSieve.imageSieve_rem, Nat.card_Ico, hfilter]
    have hd := zmod_predicate_Ico_discrepancy d
      (fun x : ZMod d => x * ((m : ZMod d) - x) = 0) A L
    rw [← goldbachSieveRootCount_eq_filter_card m d] at hd
    simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_comm (L : ℝ)] using hd
  have hlcm : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (a.lcm b)| ≤ (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
    intro a ha b hb
    have haP : a ∣ P := Nat.dvd_of_mem_divisors ha
    have hbP : b ∣ P := Nat.dvd_of_mem_divisors hb
    let : NeZero a := ⟨(hP.squarefree_of_dvd haP).ne_zero⟩
    let : NeZero b := ⟨(hP.squarefree_of_dvd hbP).ne_zero⟩
    let : NeZero (a.lcm b) := ⟨(hP.squarefree_of_dvd (Nat.lcm_dvd haP hbP)).ne_zero⟩
    calc
      _ ≤ (goldbachSieveRootCount m (a.lcm b) : ℝ) := hrem _
      _ ≤ (goldbachSieveRootCount m a : ℝ) * goldbachSieveRootCount m b := by
        exact_mod_cast goldbachSieveRootCount_lcm_le m a b
      _ ≤ _ := by
        exact_mod_cast Nat.mul_le_mul
          (goldbachSieveRootCount_le_two_pow m a (hP.squarefree_of_dvd haP))
          (goldbachSieveRootCount_le_two_pow m b (hP.squarefree_of_dvd hbP))
  have hnorm : SelbergOptimal.normalizer s z = D := by
    unfold SelbergOptimal.normalizer D GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hmass : s.totalMass = (L : ℝ) := by
    change ((Ico A B).card : ℝ) = _
    rw [Nat.card_Ico]
  have hsift : s.siftedSum = (((Ico A B).filter (fun p => P.Coprime (p * (m - p)))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hs := SelbergOptimal.siftedSum_le_log_error s hz hlcm
  rw [hnorm, hmass, hsift] at hs
  have hcount := card_pairs_le_sifted m A B P hP.ne_zero
  have hcountR : (((Ico A B).filter (fun p => p < m ∧ p.Prime ∧ (m - p).Prime)).card : ℝ) ≤
      (((Ico A B).filter (fun p => P.Coprime (p * (m - p)))).card : ℝ) +
        2 * (P.primeFactors.card : ℝ) := by exact_mod_cast hcount
  have hcard : (P.primeFactors.card : ℝ) ≤ (y : ℝ) := by
    rw [show P = primorial y from rfl, primeFactors_primorial]
    exact_mod_cast (card_le_card (s := y.primesLE) (t := Icc 1 y)
      (fun p hp => mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩)).trans_eq (by simp)
  have hmain : (L : ℝ) / D ≤ (H : ℝ) / D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hLH) hD.le
  rw [hclip]
  change _ ≤ (H : ℝ) / D + ((z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 + 2 * (y : ℝ))
  linarith only [hs, hcountR, hcard, hmain]


theorem pair_sieve :
    ∃ L0 : ℕ, 4 ≤ L0 ∧ ∀ a L d : ℕ, L0 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ico a (a + L)).filter (fun p => p < d ∧ p.Prime ∧ (d - p).Prime)).card : ℝ) ≤
        4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right _ _, ?_⟩
  intro a L d hL hdpos hd2
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLlogpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  obtain ⟨y, hy2, hlogL, herr⟩ := hX L ((le_max_left _ _).trans hL)
  let P := primorial y
  have hz1 : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsieve := interval_bound d a L y hd2 hy2
  let D := GoldbachSelberg.denominator d P (y ^ 8)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d P hd2 (squarefree_primorial y) hz1
  have hsing := CentralSelberg.singular_one_le d
  have hDen : (Real.log (L : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular d * D := by
    have hsq := pow_le_pow_left₀ hLlogpos.le hlogL 2
    have hEu := CentralSelberg.euler_mass d y hd2 hdpos
    have hcut := CentralSelberg.retained d y hd2 hy2
    change _ ≤ 2 * CentralSelberg.singular d * CentralSelberg.mass d y at hEu
    change CentralSelberg.mass d y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular d) (by linarith)]
  have hmain : (L : ℝ) / D ≤ 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hD (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have herr_div : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ) ≤
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hLlogpos)]
    have hL0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have h18 : 18 * (L : ℝ) ≤ 18 * (L : ℝ) * CentralSelberg.singular d := by nlinarith
    exact herr.trans h18

  have hsum4114 : 4096 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 +
      18 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 =
      4114 * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2 := by ring
  exact hsieve.trans ((add_le_add hmain herr_div).trans_eq hsum4114)

end
end Sphere

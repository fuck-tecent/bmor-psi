import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordArithmetic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordPrimeWindows

namespace Conjectures.Goldbach.Ford

open Finset

private noncomputable def primeBox (y d : ℕ) := dyadicPrimes ((y : ℝ) / d)

private theorem primeBox_bounds {y d p : ℕ} (hd : 0 < d) (hp : p ∈ primeBox y d) :
    p.Prime ∧ y < d * p ∧ d * p ≤ 2 * y := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h, hl, hu⟩ := (mem_dyadicPrimes (by positivity)).mp hp
  have hu' : (p : ℝ) ≤ 2 * y / d := by simpa only [mul_div_assoc] using hu
  refine ⟨h, ?_, ?_⟩
  · exact_mod_cast (show (y : ℝ) < d * p by simpa [mul_comm] using (div_lt_iff₀ hd').mp hl)
  · exact_mod_cast (show (d : ℝ) * p ≤ 2 * y by simpa [mul_comm] using (le_div_iff₀ hd').mp hu')

private theorem primeBox_large {T y d p : ℕ} (hTy : T * T ≤ y) (hdT : d ≤ T)
    (hd : 0 < d) (hp : p ∈ primeBox y d) : T < p := by
  by_contra! h
  exact (primeBox_bounds hd hp).2.1.not_ge ((Nat.mul_le_mul hdT h).trans hTy)

private theorem complementary_divisor {a d : ℕ} (hd : d ∈ a.divisors) : a / d ∈ a.divisors :=
  Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm⟩,
    Nat.ne_zero_of_mem_divisors hd⟩

/-- For each small cofactor, count products using a disjoint selection of its divisor windows. -/
private theorem count_prime_boxes {y T : ℕ} (hy : 0 < y) (hTy : T * T ≤ y)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ T) (D : ℕ → Finset ℕ)
    (hdA : ∀ a ∈ A, D a ⊆ a.divisors)
    (hdis : ∀ a ∈ A, ((D a : Finset ℕ) : Set ℕ).PairwiseDisjoint divisorWindow) :
    ∑ a ∈ A, ∑ d ∈ D a, (primeBox y d).card * (primeBox y (a / d)).card ≤
      2 * (divisorInterval (4 * y ^ 2) y).card := by
  classical
  let P (a : ℕ) := (D a).biUnion (primeBox y)
  let Q (a p : ℕ) := ((D a).filter (fun d => p ∈ primeBox y d)).biUnion
    (fun d => primeBox y (a / d))
  have hP (a : ℕ) (ha : a ∈ A) (p : ℕ) (hp : p ∈ P a) :
      p.Prime ∧ T < p ∧ Real.log ((y : ℝ) / p) ∈ divisorWindows a := by
    obtain ⟨d, hd, hp⟩ := mem_biUnion.mp hp
    have hm := hdA a ha hd
    have hpos := Nat.pos_of_mem_divisors hm
    obtain ⟨hpr, hlo, hhi⟩ := primeBox_bounds hpos hp
    exact ⟨hpr, primeBox_large hTy ((Nat.divisor_le hm).trans (hA a ha).2) hpos hp,
      (log_quotient_mem_windows hy hpr.pos).mpr ⟨d, hm, hlo, hhi⟩⟩
  have hQ (a : ℕ) (ha : a ∈ A) (p q : ℕ) (hq : q ∈ Q a p) :
      q.Prime ∧ T < q ∧ a*p*q ≤ 4*y^2 := by
    obtain ⟨d, hd', hq⟩ := mem_biUnion.mp hq
    obtain ⟨hd, hp⟩ := mem_filter.mp hd'
    have hm := hdA a ha hd
    have he := complementary_divisor hm
    have hpos := Nat.pos_of_mem_divisors he
    obtain ⟨hpr, _, hhi⟩ := primeBox_bounds hpos hq
    refine ⟨hpr, primeBox_large hTy ((Nat.divisor_le he).trans (hA a ha).2) hpos hq, ?_⟩
    have hh := Nat.mul_le_mul (primeBox_bounds (Nat.pos_of_mem_divisors hm) hp).2.2 hhi
    calc
      a*p*q = (d*p)*((a/d)*q) := by
        rw [show (d*p)*((a/d)*q) = (a/d*d)*p*q by ring,
          Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm)]
      _ ≤ _ := hh
      _ = _ := by ring
  apply le_trans _ (diagonal_prime_witness_count hy A P Q hA hP (fun a ha p _ q => hQ a ha p q))
  apply sum_le_sum
  intro a ha
  have hpdis : ((D a : Finset ℕ) : Set ℕ).PairwiseDisjoint (primeBox y) := by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hpp, h₁, h₂⟩ := primeBox_bounds (Nat.pos_of_mem_divisors (hdA a ha hd)) hp
    obtain ⟨_, h₃, h₄⟩ := primeBox_bounds (Nat.pos_of_mem_divisors (hdA a ha he)) hp'
    exact Set.disjoint_left.mp (hdis a ha hd he hne)
      ((log_quotient_mem_window hy hpp.pos (Nat.pos_of_mem_divisors (hdA a ha hd))).mpr ⟨h₁,h₂⟩)
      ((log_quotient_mem_window hy hpp.pos (Nat.pos_of_mem_divisors (hdA a ha he))).mpr ⟨h₃,h₄⟩)
  dsimp only [P]
  rw [sum_biUnion hpdis]
  apply sum_le_sum
  intro d hd
  calc
    _ = ∑ _ ∈ primeBox y d, (primeBox y (a/d)).card := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      apply card_le_card
      intro q hq
      exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hd, hp⟩, hq⟩

private theorem primeBox_mass {y T d : ℕ} {R : ℝ}
    (hR : ∀ x : ℝ, R ≤ x → x / 2 ≤ (dyadicPrimes x).card * Real.log (2 * x))
    (hRT : R ≤ T) (hy : 0 < y) (hTy : T * T ≤ y) (hdT : d ≤ T) (hd : 0 < d) :
    (y : ℝ) ≤ 2 * d * (primeBox y d).card * Real.log (2 * y) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hTd : (T:ℝ) * d ≤ y := by
    exact_mod_cast (Nat.mul_le_mul_left T hdT).trans hTy
  have h := hR ((y:ℝ)/d) (hRT.trans ((le_div_iff₀ hd').mpr hTd))
  have hxy : (y : ℝ) / d ≤ y := div_le_self (by positivity) hd1
  have hyl : (0 : ℝ) < y := by exact_mod_cast hy
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2 * (y/d))
    (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 2))
  have h' : (y : ℝ) / d ≤ 2 * ((primeBox y d).card * Real.log (2*y)) := by
    change (y:ℝ)/d/2 ≤ (primeBox y d).card * _ at h
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (primeBox y d).card)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using (div_le_iff₀ hd').mp h'

/-- Diagonal form of the first lower-bound reduction, with the prime counts discharged. -/
theorem diagonal_window_mass_lower :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ (y T : ℕ), R ≤ T → T * T ≤ y →
      (y : ℝ)^2 * (∑ a ∈ Icc 1 T, windowLength a / a) ≤
        24 * Real.log 2 * (divisorInterval (4*y^2) y).card * Real.log (2*y)^2 := by
  classical
  obtain ⟨R, hR, hprime⟩ := eventually_dyadic_primes_lower
  refine ⟨R, hR, ?_⟩
  intro y T hRT hTy
  have hT2 : 2 ≤ T := by exact_mod_cast hR.trans hRT
  have hy : 0 < y := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hTy
  let A := Icc 1 T
  let D (a : ℕ) := (exists_disjoint_divisor_windows a).choose
  have hD (a : ℕ) := (exists_disjoint_divisor_windows a).choose_spec
  let N (a d : ℕ) := (primeBox y d).card * (primeBox y (a/d)).card
  let l := Real.log (2 * y)
  have hl : 0 ≤ l := Real.log_nonneg (by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith)
  have hpair (a : ℕ) (ha : a ∈ A) (d : ℕ) (hd : d ∈ D a) :
      (y : ℝ)^2 / a ≤ (N a d : ℝ) * (4*l^2) := by
    have hm := (hD a).1 hd
    have he := complementary_divisor hm
    have haT : a ≤ T := (mem_Icc.mp ha).2
    have ha' : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
    have h₁ := primeBox_mass hprime hRT hy hTy ((Nat.divisor_le hm).trans haT) (Nat.pos_of_mem_divisors hm)
    have h₂ := primeBox_mass hprime hRT hy hTy ((Nat.divisor_le he).trans haT) (Nat.pos_of_mem_divisors he)
    have hmul := mul_le_mul h₁ h₂ (Nat.cast_nonneg (α := ℝ) y) ((Nat.cast_nonneg y).trans h₁)
    have heq : ((a/d : ℕ) : ℝ) * d = a := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm)
    apply (div_le_iff₀ ha').mpr
    dsimp only [N, l]
    rw [Nat.cast_mul, ← heq]
    nlinarith only [hmul]
  have hsingle (a : ℕ) (ha : a ∈ A) :
      (y : ℝ)^2 * (windowLength a / a) ≤
        (∑ d ∈ D a, (N a d : ℝ)) * (12 * Real.log 2 * l^2) := by
    have hcount := sum_le_sum (fun d hd => hpair a ha d hd)
    rw [← sum_mul] at hcount
    simp only [sum_const, nsmul_eq_mul] at hcount
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    calc
      _ = windowLength a * ((y : ℝ)^2 / a) := by ring
      _ ≤ ((D a).card * (3 * Real.log 2)) * ((y : ℝ)^2 / a) :=
        mul_le_mul_of_nonneg_right (hD a).2.2 (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ 3*Real.log 2)]
  have hboxes := count_prime_boxes hy hTy A (fun a ha => mem_Icc.mp ha) D
    (fun a _ => (hD a).1) (fun a _ => (hD a).2.1)
  have hh : (∑ a ∈ A, ∑ d ∈ D a, (N a d : ℝ)) ≤ 2 * (divisorInterval (4*y^2) y).card := by
    exact_mod_cast hboxes
  have hscale : 0 ≤ 12 * Real.log 2 * l^2 := by positivity
  calc
    _ ≤ (∑ a ∈ A, ∑ d ∈ D a, (N a d : ℝ)) * (12 * Real.log 2 * l^2) := by
      rw [mul_sum, sum_mul]
      exact sum_le_sum (fun a ha => hsingle a ha)
    _ ≤ _ := by
      dsimp only [l] at *
      linarith only [mul_le_mul_of_nonneg_right hh hscale]

/-- Disjoint families of cofactors contribute additively to the lower bound. -/
theorem diagonal_close_pair_families {ι : Type*} [DecidableEq ι] :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ (y T : ℕ), R ≤ T → T * T ≤ y →
      ∀ (I : Finset ι) (A : ι → Finset ℕ), (I : Set ι).PairwiseDisjoint A →
        (∀ i ∈ I, A i ⊆ Icc 1 T) →
        (y : ℝ)^2 * (∑ i ∈ I, (∑ a ∈ A i, (a.divisors.card : ℝ) / a)^2 /
          (6 * ∑ a ∈ A i, (closePairs a : ℝ) / a)) ≤
        24 * Real.log 2 * (divisorInterval (4*y^2) y).card * Real.log (2*y)^2 := by
  obtain ⟨R, hR, H⟩ := diagonal_window_mass_lower
  refine ⟨R, hR, ?_⟩
  intro y T hRT hTy I A hdis hsub
  apply le_trans _ (H y T hRT hTy)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ I, ∑ a ∈ A i, windowLength a / a := by
      apply sum_le_sum
      intro i hi
      exact weighted_close_divisor_bound _ (fun a ha => (mem_Icc.mp (hsub i hi ha)).1)
    _ = ∑ a ∈ I.biUnion A, windowLength a / a := (sum_biUnion hdis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr hsub)
      (fun a _ _ => div_nonneg MeasureTheory.measureReal_nonneg (Nat.cast_nonneg _))

end Conjectures.Goldbach.Ford

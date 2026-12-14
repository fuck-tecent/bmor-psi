import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSieveBounds
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhBase

section PairNuSection
/-!
The pair sieve with a variable determinant loss. The statement and sieve route
are adapted from FI97 TypeIIGrhSieveBounds.siftedBall_pair_upper (1199 ff.).
We use its public subproduct lemmas, TypeIIGrhDivisors for the decomposition
and exceptional points, and TypeIIGrhEllipse.pair_congruence_asymp **before**
estimating the totient. The fixed-exponent pair bound itself is not used.
-/

open scoped BigOperators Classical
open Finset ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997.Density

noncomputable section

/-- The only divisor estimate whose argument can grow with the determinant. -/
lemma pair_totient_inv_nu {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Δ q : ℕ) (Q : ℝ), 1 ≤ Δ → Δ ≤ q → (q : ℝ) ≤ Q →
      1 / (q.totient : ℝ) ≤ C * Q ^ ν / (Δ : ℝ) := by
  obtain ⟨C, hC, hτ⟩ := card_divisors_le_rpow hν
  refine ⟨C, by simpa using hτ 1 le_rfl, ?_⟩
  intro Δ q Q hΔ hΔq hQ
  have hq := hΔ.trans hΔq
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega : 0 < q)
  have hd : 0 < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hdq : (Δ : ℝ) ≤ q := by exact_mod_cast hΔq
  calc
    _ ≤ ((Nat.divisors q).card : ℝ) / q := by
      rw [div_le_div_iff₀ ht (hd.trans_le hdq), one_mul, mul_comm _ (q.totient : ℝ)]
      exact_mod_cast nat_le_totient_mul_divisors hq
    _ ≤ C * (q : ℝ) ^ ν / q := div_le_div_of_nonneg_right (hτ q hq) (by positivity)
    _ ≤ _ := div_le_div₀ (mul_nonneg hC.le (Real.rpow_nonneg (hd.le.trans (hdq.trans hQ)) ν))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hQ hν.le) hC.le) hd hdq

-- The upstream local root bound is private. Count the factors of τ(d) directly.
private lemma pair_level_roots {d : ℕ} (hd : IsGoodModulus d) :
    rhoSqNegOne d ≤ (Nat.divisors d).card := by
  have hd0 : d ≠ 0 := Nat.one_le_iff_ne_zero.mp hd.1
  rw [rhoSqNegOne_eq_two_pow hd, Nat.card_divisors hd0]
  calc
    _ = ∏ _p ∈ d.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
    _ ≤ _ := Finset.prod_le_prod fun p hp =>
      Nat.succ_le_succ (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hd0).mp
        (Nat.dvd_of_mem_primeFactors hp))

private lemma pair_ellipse_scale {a k y t δ B l L : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hB : 1 ≤ B) (hinv : 1 / t ≤ B / δ) (hl : 0 ≤ l) (hlL : l ≤ L) :
    a / (k * t) + k * y ^ (3 / 2 : ℝ) * l ^ 2 / t + k * y * l ^ 4 ≤
      B * (a / (k * δ) + k * y ^ (3 / 2 : ℝ) * L ^ 2 / δ + k * y * L ^ 4) := by
  have scale (x : ℝ) (hx : 0 ≤ x) : x / t ≤ B * (x / δ) := by
    calc x / t = x * (1 / t) := by ring
      _ ≤ x * (B / δ) := mul_le_mul_of_nonneg_left hinv hx
      _ = _ := by ring
  rw [mul_add B, mul_add B]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · convert scale (a / k) (by positivity) using 1 <;> ring
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl hlL 2) (by positivity)) ht).trans (scale _ (by positivity))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlL 4) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hB)

-- Separate the linear sieve from the pointwise arithmetic input. The error
-- hypothesis concerns ordinary norm divisibility, not Gaussian divisibility.
set_option maxHeartbeats 600000 in
private lemma pair_sieve_transfer :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (C : ℝ), C₀ ≤ C → ∀ (M z Δ : ℕ) (R X E : ℝ)
      (f : GaussianInt → ℝ), 2 ≤ (z : ℝ) → (z : ℝ) ≤ R → 0 ≤ X → 0 ≤ E →
      (∀ w, 0 ≤ f w) →
      (∀ d ∈ subProds 1 (sieveListII z), (gnorm d : ℝ) < R →
        |(∑ w ∈ (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w), f w) -
          X * multOfLocal (omega2Local Δ) d| ≤ E) →
      let s := Real.log R / Real.log (z : ℝ)
      ∑ w ∈ siftedBall M z, f w ≤ X * pairV2 z Δ *
        (1 + sievePhi s + C * Real.log R ^ (-(1 / 10 : ℝ)) * sieveHPlus s) + R * E := by
  obtain ⟨LM, hLM, hm⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hs⟩ := linear_sieve_main_bounds LM hLM
  refine ⟨Cs, hCs, ?_⟩
  intro C hC M z Δ R X E f hz hzR hX hE hf herr s
  have hR : 1 < R := by linarith
  let L := sieveListII z
  let ω := multOfLocal (omega2Local Δ)
  have spec : ∀ p ∈ L, p ∈ sievePrimesII z := fun _ hp => (sortPrimaryPrimes_mem _).mp hp
  have hpL : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec (spec p hp)).1
  have hnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.mpr (Finset.nodup_toList _)
  have hdis : ∀ p ∈ L, p ∉ gPrimeFactors 1 := by simp [gPrimeFactors_one]
  have local_bd : ∀ p ∈ sievePrimesII z, 0 ≤ ω p ∧
      ω p ≤ if Nat.Prime (gnorm p) then 2 / ((gnorm p : ℝ) - 1) else 1 / (gnorm p : ℝ) := by
    intro p hp
    have h := mem_sievePrimesII_spec hp
    have h5 : (5 : ℝ) ≤ gnorm p := by exact_mod_cast h.2.2.1
    dsimp only [ω]
    rw [multOfLocal_prime _ h.1]
    unfold omega2Local
    split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨div_nonneg (by norm_num) (by linarith), le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have hω : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := by
    intro p hp
    obtain ⟨hn, hu⟩ := local_bd p (spec p hp)
    have h5 : (5 : ℝ) ≤ gnorm p := by exact_mod_cast (mem_sievePrimesII_spec (spec p hp)).2.2.1
    refine ⟨hn, hu.trans_lt ?_⟩
    split <;> rw [div_lt_one (by linarith)] <;> linarith
  have hlin := (hs ω L (fun p hp => le_trans (by decide : 2 ≤ 5)
      (mem_sievePrimesII_spec (spec p hp)).2.2.1) hω (sortPrimaryPrimes_pairwise _)
      (hm z ω local_bd) R z hz hzR
      (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec (spec p hp)).2.1.le)).1
  have hG : sieveGPlus ω R L ≤ pairV2 z Δ *
      (1 + sievePhi s + C * Real.log R ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
    have hV := (sieveV_pos ω L fun p hp => (hω p hp).2).le
    have hs1 : 1 ≤ s := (one_le_div (Real.log_pos (by linarith))).mpr
      (Real.log_le_log (by linarith) hzR)
    rw [← (sieveV_omega_eq z Δ).2.2]
    calc
      _ ≤ sieveV ω L * (1 + sievePhi s + Cs * Real.log R ^ (-(1 / 10 : ℝ)) * sieveHPlus s) := by
        unfold sieveAPlus at hlin
        dsimp only [s]
        linarith only [hlin]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
          (Real.rpow_nonneg (Real.log_nonneg hR.le) _)) (sieveHPlus_pos hs1).le)) hV
  let a := fun d : GaussianInt => ∑ w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z w), f w
  let r := fun d => a d - X * ω d
  have hsplit : a = fun d => X * ω d + r d := by funext d; dsimp only [r]; ring
  have ht := (sieveUpperLower_sift_bounds (oddEvenBall M) f (fun w _ => hf w)
    (elemII z) R 1 isPrimary_one L hpL hnd hdis).1
  rw [← siftedBall_eq_filter_elemII M z] at ht
  change ∑ w ∈ siftedBall M z, f w ≤ sieveUpperSum a R 1 L at ht
  rw [hsplit, (sieveUpperLower_linear X ω r R 1 L).1,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul (omega2Local Δ)) R 1 isPrimary_one L hpL hnd hdis).1,
    show ω 1 = 1 from multOfLocal_one _, one_mul] at ht
  refine ht.trans (add_le_add ?_ ?_)
  · rw [mul_assoc X (pairV2 z Δ)]
    exact mul_le_mul_of_nonneg_left hG hX
  · have hr := (abs_sieveUpperLower_le r R hR 1 isPrimary_one L hpL hnd hdis).1
    rw [gnorm_one, Nat.cast_one, one_mul] at hr
    refine (le_abs_self _).trans (hr.trans ?_)
    calc
      _ ≤ ∑ _d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < R), E := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hdL, hlt⟩ := Finset.mem_filter.mp hd
        dsimp only [r, a]
        simp only [subProds_dvd_elemII_iff hdL]
        exact herr d hdL hlt
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_subProds_lt_le z R hR.le) hE

set_option maxHeartbeats 1200000 in
/-- Pair upper bound with a freely chosen small loss on the congruence modulus. -/
theorem siftedBall_pair_upper_nu :
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 4000 →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M z_sieve N0 N1 K : ℕ) (R : ℝ) (z1 z2 : GaussianInt),
      16 ≤ M → 5 ≤ z_sieve → (z_sieve : ℝ) ≤ R → R ≤ (N0 : ℝ) → 1 ≤ K →
      z1 ∈ oddEvenPrimes N0 N1 → z2 ∈ oddEvenPrimes N0 N1 →
      z1.re * z2.im - z1.im * z2.re ≠ 0 →
      let s := Real.log R / Real.log (z_sieve : ℝ)
      let Δ := (z1.re * z2.im - z1.im * z2.re).natAbs
      let Y := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
      let Lq := Real.log (4 * (Δ : ℝ) * R * (Y : ℝ))
      ∑ w ∈ siftedBall M z_sieve, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        Real.pi * (M : ℝ) * pairSingSeries Δ * pairV2 z_sieve Δ *
          (1 + sievePhi s + C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        C * R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ ν *
          ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
            (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
            (K : ℝ) * (Y : ℝ) * Lq ^ 4) := by
  intro ν hν _hνmax
  obtain ⟨Cs, hCs, hsieve⟩ := pair_sieve_transfer
  obtain ⟨Cp, hCp, hpairs⟩ := pair_congruence_asymp
  obtain ⟨Cq, hCq, hφ⟩ := pair_totient_inv_nu hν
  obtain ⟨Cd, hCd, hτ⟩ := card_divisors_le_rpow (ε := 1 / 4000) (by norm_num)
  let C := max Cs ((8 + Cp) * Cd ^ 2 * Cq)
  refine ⟨C, hCs.trans (le_max_left _ _), ?_⟩
  intro M z N0 N1 K R z1 z2 hM hz hzR hRN hK hz1 hz2 hne s Δ Y Lq
  have hz' : (2 : ℝ) ≤ z := by exact_mod_cast (by omega : 2 ≤ z)
  have hR : 1 < R := by linarith
  have h1 := mem_oddEvenPrimes.mp hz1
  have h2 := mem_oddEvenPrimes.mp hz2
  have hΔ : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have him (u : GaussianInt) (hu : (2 : GaussianInt) ∣ u - 1) : (2 : ℤ) ∣ u.im := by
    obtain ⟨v, hv⟩ := hu
    refine ⟨v.im, ?_⟩
    have := congrArg Zsqrtd.im hv
    simp at this
    omega
  have heven : Δ % 2 = 0 := by
    have hd : (2 : ℤ) ∣ z1.re * z2.im - z1.im * z2.re :=
      dvd_sub (dvd_mul_of_dvd_right (him z2 h2.2.2.2.2) _) (dvd_mul_of_dvd_left (him z1 h1.2.2.2.2) _)
    exact Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd.mp hd)
  let X := Real.pi * (M : ℝ) * pairSingSeries Δ
  have hX : 0 ≤ X := by
    dsimp only [X]
    rw [← nat_div_totient_two_mul hΔ heven]
    positivity
  let f := fun w : GaussianInt => vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs
  have hf : ∀ w, 0 ≤ f w := fun _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  let Q : ℝ := 2 * (Δ : ℝ) * R
  let A : ℝ := Cd * R ^ (1 / 4000 : ℝ)
  let B : ℝ := Cq * Q ^ ν
  have hQ : 1 ≤ Q := by dsimp only [Q]; nlinarith only [hΔ', hR]
  have hA : 1 ≤ A := by
    have hd : 1 ≤ Cd := by simpa using hτ 1 le_rfl
    exact hd.trans (le_mul_of_one_le_right hCd.le (Real.one_le_rpow hR.le (by norm_num)))
  have hB : 1 ≤ B := hCq.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hQ hν.le))
  have hY : (2 : ℝ) ≤ Y := by exact_mod_cast (le_max_left 2 _ : 2 ≤ Y)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : Real.log (Y : ℝ) ≤ Lq := by
    apply Real.log_le_log (by linarith)
    exact le_mul_of_one_le_left (by positivity) (by dsimp only [Q] at hQ; linarith)
  have hL : 1 ≤ Lq := by
    have h4 : (4 : ℝ) ≤ 4 * Δ * R * Y := by
      dsimp only [Q] at hQ
      nlinarith only [hQ, hY, mul_le_mul hQ hY (by norm_num) (by positivity)]
    refine le_trans ?_ (Real.log_le_log (by norm_num) h4)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  let E := (M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
    (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) + (K : ℝ) * (Y : ℝ) * Lq ^ 4
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hbad (p : ℕ) (hp : p.Prime) :
      ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im), f w ≤ 4 * E := by
    refine (pair_bad_prime_sum_le M p z1 z2 hM hp hne).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc
      _ ≤ Lq ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)) hlog 2
      _ ≤ Lq ^ 4 := pow_le_pow_right₀ hL (by decide)
      _ ≤ (K : ℝ) * Y * Lq ^ 4 := le_mul_of_one_le_left (by positivity) (by nlinarith only [hK', hY])
      _ ≤ E := le_add_of_nonneg_left (by positivity)
  let T := (8 + Cp) * A ^ 2 * B * E
  refine (hsieve C (le_max_left _ _) M z Δ R X T f hz' hzR hX (by dsimp only [T]; positivity) hf ?_).trans
    (add_le_add le_rfl ?_)
  · intro d hd hlt
    let n := gnorm d
    have hn : 1 ≤ n := (gnorm_pos_iff d).mpr (isPrimary_ne_zero (subProds_sieveListII_spec hd).1)
    rcases subProds_split_or_inert hd Δ with ⟨p, hp, hp3, hpn, _, hzero⟩ | ⟨hg, _, hw⟩
    · rw [hzero, mul_zero, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun w _ => hf w)]
      have hsub : (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w) ⊆
          (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im) := by
        intro w hw
        obtain ⟨hb, hdw⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hb, inert_prime_dvd_re_im hp hp3 (hpn.trans hdw)⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hf w)).trans ((hbad p hp).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hE
      calc (4 : ℝ) ≤ 8 + Cp := by linarith
        _ ≤ (8 + Cp) * A ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
    · let q := 2 * Δ * n
      let roots := (Finset.range n).filter (fun t => (t ^ 2 + 1) % n = 0)
      let lineSum := fun t : ℕ => ∑ w ∈ (oddEvenBall M).filter
        (fun w => (w.im - (t : ℤ) * w.re) % (n : ℤ) = 0), f w
      have hρ : (rhoSqNegOne n : ℝ) ≤ A := by
        have hρτ : (rhoSqNegOne n : ℝ) ≤ ((Nat.divisors n).card : ℝ) := by exact_mod_cast pair_level_roots hg
        exact hρτ.trans ((hτ n hn).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hlt.le (by norm_num)) hCd.le))
      have hpr : (n.primeFactors.card : ℝ) ≤ A := by
        refine le_trans ?_ hρ
        rw [rhoSqNegOne_eq_two_pow hg]
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have hq : Δ ≤ q := by dsimp only [q]; nlinarith only [hn, hΔ]
      have hqQ : (q : ℝ) ≤ Q := by
        dsimp only [q, Q]; push_cast
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hΔ.trans hq
      have hl : 0 ≤ Real.log (2 * (q : ℝ) * Y) := Real.log_nonneg (by nlinarith only [hq1, hY])
      have hlL : Real.log (2 * (q : ℝ) * Y) ≤ Lq := by
        apply Real.log_le_log (by positivity)
        exact mul_le_mul_of_nonneg_right (by dsimp only [Q] at hqQ; linarith only [hqQ]) (by positivity)
      have hcop (u : GaussianInt) (hu : u ∈ oddEvenPrimes N0 N1) : Nat.Coprime n (gnorm u) := by
        have hu' := mem_oddEvenPrimes.mp hu
        have hn0 : n < N0 := by exact_mod_cast hlt.trans_le hRN
        exact ((hu'.2.2.2.1.coprime_iff_not_dvd).mpr fun h =>
          (not_le_of_gt (hn0.trans hu'.2.1)) (Nat.le_of_dvd hn h)).symm
      have hmain : X * multOfLocal (omega2Local Δ) d =
          ∑ _t ∈ roots, Real.pi * (M : ℝ) * Δ / (q.totient : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change X * _ = (rhoSqNegOne n : ℝ) * _
        dsimp only [X, q, n]
        rw [← hw, ← totient_two_mul_mul_good hΔ hg, ← nat_div_totient_two_mul hΔ heven]
        have ht : ((2 * Δ).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 2 * Δ)).ne'
        field_simp [ht]
      have hlines : |(∑ t ∈ roots, lineSum t) - X * multOfLocal (omega2Local Δ) d| ≤
          A ^ 2 * (Cp * (B * E)) := by
        rw [hmain, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _t ∈ roots, Cp * (B * E) := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨htn, ht2⟩ := Finset.mem_filter.mp ht
            have he := hpairs M n t K z1 z2 hM hg (Finset.mem_range.mp htn) ht2 hK
              h1.2.2.2.1 h1.2.2.2.2 (oddEvenPrimes_gnorm_ge_five hz1).1
              h2.2.2.2.1 h2.2.2.2.2 (oddEvenPrimes_gnorm_ge_five hz2).1 (hcop z1 hz1) (hcop z2 hz2) hne
            exact he.trans (mul_le_mul_of_nonneg_left (pair_ellipse_scale (by positivity) (by positivity)
              (by positivity) (by positivity) hB (hφ Δ q Q hΔ hq hqQ) hl hlL) hCp.le)
          _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hρ.trans (by nlinarith only [hA] : A ≤ A ^ 2)) (by positivity)
      refine (abs_sub_le _ (∑ t ∈ roots, lineSum t) _).trans ?_
      have hdecomp := oddEvenBall_dvd_gnorm_decomp M n hg f hf
      have hbad_sum : (∑ p ∈ n.primeFactors, ∑ w ∈ (oddEvenBall M).filter
          (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im), f w) ≤ A * (4 * E) := by
        calc
          _ ≤ ∑ _p ∈ n.primeFactors, 4 * E :=
            Finset.sum_le_sum fun p hp => hbad p (Nat.prime_of_mem_primeFactors hp)
          _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hpr (by positivity)
      calc
        _ ≤ (2 * A) * (A * (4 * E)) + A ^ 2 * (Cp * (B * E)) := by
          refine add_le_add (hdecomp.trans ?_) hlines
          exact mul_le_mul (by linarith only [hρ, hA] : (rhoSqNegOne n : ℝ) + 1 ≤ 2 * A)
            hbad_sum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => hf w) (by positivity)
        _ = (8 * A ^ 2 * E) * 1 + A ^ 2 * (Cp * (B * E)) := by ring
        _ ≤ (8 * A ^ 2 * E) * B + A ^ 2 * (Cp * (B * E)) :=
          by exact add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) le_rfl
        _ = T := by dsimp only [T]; ring
  · have hAsq : A ^ 2 ≤ Cd ^ 2 * R ^ (1 / 1000 : ℝ) := by
      dsimp only [A]
      rw [mul_pow, ← Real.rpow_natCast (R ^ (1 / 4000 : ℝ)), ← Real.rpow_mul (by linarith)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR.le (by norm_num)) (by positivity)
    have hexp : R * R ^ (1 / 1000 : ℝ) = R ^ (1001 / 1000 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc
      R * T ≤ R * ((8 + Cp) * (Cd ^ 2 * R ^ (1 / 1000 : ℝ)) * B * E) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAsq (by positivity)) (by positivity)) hE) (by linarith)
      _ = ((8 + Cp) * Cd ^ 2 * Cq) * (R * R ^ (1 / 1000 : ℝ)) * Q ^ ν * E := by dsimp only [B]; ring
      _ ≤ C * R ^ (1001 / 1000 : ℝ) * Q ^ ν * E := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (by positivity)) (by positivity)) hE

end

end FouvryIwaniec1997.Density
end PairNuSection

section WindowSection
/-! Quantitative dispersion interface. R = X^r is the inner level. We choose r
sufficiently small after fixing the outer exponent, not a fixed numerical power. -/
open scoped Classical
open GaussianChen ArithmeticFunction Finset

namespace FouvryIwaniec1997.Density
noncomputable section

structure Window (X N U M : ℕ) (R : ℝ) : Prop where
  hR : 2 ≤ R
  hL : 1 ≤ Real.log (X : ℝ)
  hlog : Real.log (X : ℝ) ^ 20 ≤ R
  hpow : R ^ 128 ≤ Real.sqrt (X : ℝ)
  hN : R ^ 24 ≤ (N : ℝ)
  hM : Real.sqrt (X : ℝ) * R ^ 24 ≤ (M : ℝ)
  hlo : (X : ℝ) ≤ 4 * (M : ℝ) * (N : ℝ)
  hhi : (M : ℝ) * (N : ℝ) ≤ (X : ℝ)
  hNU : N < U
  hU : U ≤ 2 * N

def shellWeight (N U : ℕ) (w : GaussianInt) : ℝ :=
  ∑ z ∈ oddEvenPrimes N U, vonMangoldt (w * z).re.natAbs

def shellCount (N U : ℕ) : ℝ := ((oddEvenPrimes N U).card : ℝ)

def determinantAbs (z w : GaussianInt) : ℕ :=
  (z.re * w.im - z.im * w.re).natAbs

def pairMain (y : ℕ) (z w : GaussianInt) : ℝ :=
  pairSingSeries (determinantAbs z w) * pairV2 y (determinantAbs z w)

def pairMoment (M y : ℕ) (z w : GaussianInt) : ℝ :=
  ∑ u ∈ siftedBall M y, vonMangoldt (u * z).re.natAbs * vonMangoldt (u * w).re.natAbs

def pairCut (N : ℕ) (R : ℝ) : ℕ := ⌊(N : ℝ) / R ^ 4⌋₊

def pairScale (R : ℝ) : ℕ := ⌈R ^ 12⌉₊

end
end FouvryIwaniec1997.Density
end WindowSection

section WindowRealSection
/-! Realization of the dispersion window at either endpoint of a dyadic shell. -/

open scoped Topology
open Filter

namespace FouvryIwaniec1997.Density

-- As in Anon12Density.Unweight.logPower_div_rpow_zero, specialize Mathlib's
-- log-versus-power estimate along the natural numbers.
private lemma window_log_bound {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ X : ℕ in atTop, Real.log X ^ 20 ≤ (X : ℝ) ^ ν := by
  have ht : Tendsto (fun X : ℕ => Real.log X ^ 20 / (X : ℝ) ^ ν) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((20 : ℕ) : ℝ) hν).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (ge_mem_nhds zero_lt_one)]
    with X hX h
  simpa only [one_mul] using (div_le_iff₀ (show 0 < (X : ℝ) ^ ν by positivity)).mp h

private lemma window_power_bound {x ν : ℝ} (hx : 1 ≤ x) (hν : ν ≤ 1 / 4000) :
    (x ^ ν) ^ 128 ≤ Real.sqrt x := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx) ν 128, Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith only [hν]

-- The factor four pays for both the choice of endpoint and rounding down.
private lemma window_quotient {X N D : ℕ} (hN : 0 < N) (hND : N ≤ D)
    (hD : D ≤ 2 * N) (hX : 2 * N ≤ X) :
    X ≤ 4 * (X / D) * N ∧ X / D * N ≤ X := by
  have hd := hN.trans_le hND
  have hq : 1 ≤ X / D := Nat.div_pos (hD.trans hX) hd
  constructor
  · calc
      X ≤ D * (X / D + 1) := (Nat.lt_mul_div_succ X hd).le
      _ ≤ (2 * N) * (2 * (X / D)) := Nat.mul_le_mul hD (by omega)
      _ = 4 * (X / D) * N := by ring
  · exact (Nat.mul_le_mul_left _ hND).trans (Nat.div_mul_le_self X D)

private lemma window_lower_M {x n m R : ℝ} (hx : 0 ≤ x) (hn : 0 < n)
    (hR : 2 ≤ R) (hupper : n * R ^ 32 ≤ Real.sqrt x) (hlo : x ≤ 4 * m * n) :
    Real.sqrt x * R ^ 24 ≤ m := by
  have h8 : 4 ≤ R ^ 8 :=
    (show (4 : ℝ) ≤ 2 ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR 8)
  have hgap : 4 * R ^ 24 ≤ R ^ 32 := by
    calc
      _ ≤ R ^ 8 * R ^ 24 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = R ^ 32 := (pow_add R 8 24).symm
  refine le_of_mul_le_mul_right ?_ (show 0 < 4 * n by positivity)
  calc
    Real.sqrt x * R ^ 24 * (4 * n) = Real.sqrt x * (n * (4 * R ^ 24)) := by ring
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hgap hn.le).trans hupper) (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt hx
    _ ≤ 4 * m * n := hlo
    _ = m * (4 * n) := by ring

/-- Uniformly for all admissible shells, both integer quotients give a window. -/
theorem eventually_window_real {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1 / 4000) :
    ∀ᶠ X : ℕ in atTop, ∀ N U M : ℕ, N < U → U ≤ 2 * N →
      (X : ℝ) ^ (32 * ν) ≤ (N : ℝ) →
      (N : ℝ) * (X : ℝ) ^ (32 * ν) ≤ Real.sqrt X →
      (M = X / N ∨ M = X / U) → Window X N U M ((X : ℝ) ^ ν) := by
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hcast
  have hR := (tendsto_rpow_atTop hν).comp hcast
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop 1), hR.eventually (eventually_ge_atTop 2),
    window_log_bound hν] with X hx hl hr hlog
  intro N U M hNU hU hlow hupper hM
  let R := (X : ℝ) ^ ν
  change 2 ≤ R at hr
  have hr1 : 1 ≤ R := le_trans (by norm_num) hr
  have h32 : (X : ℝ) ^ (32 * ν) = R ^ 32 := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (X : ℝ)) ν 32]
    norm_num [mul_comm ν]
  rw [h32] at hlow hupper
  have hN : 0 < N := by omega
  have h2 : 2 ≤ R ^ 32 := by
    calc
      (2 : ℝ) ≤ R ^ 1 := by simpa using hr
      _ ≤ R ^ 32 := pow_le_pow_right₀ hr1 (by decide)
  have hX : 2 * N ≤ X := by
    have h : (2 : ℝ) * N ≤ X := by
      rw [mul_comm]
      exact ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)).trans hupper).trans
        (Real.sqrt_le_self_iff.mpr (Or.inr hx))
    exact_mod_cast h
  have hprod : X ≤ 4 * M * N ∧ M * N ≤ X := by
    rcases hM with rfl | rfl
    · exact window_quotient hN le_rfl (by omega) hX
    · exact window_quotient hN hNU.le hU hX
  have hlo : (X : ℝ) ≤ 4 * (M : ℝ) * N := by exact_mod_cast hprod.1
  exact ⟨hr, hl, hlog, window_power_bound hx hν',
    (pow_le_pow_right₀ hr1 (show 24 ≤ 32 by decide)).trans hlow,
    window_lower_M (Nat.cast_nonneg X) (by exact_mod_cast hN) hr hupper hlo,
    hlo, by exact_mod_cast hprod.2, hNU, hU⟩

end FouvryIwaniec1997.Density
end WindowRealSection

section MomentSpecsSection
/-! A common quantifier order for the shell estimates. The only threshold
is on the ambient size X. The conclusion is uniform in all shells and in both
choices of the quotient radius. -/

open Filter Topology GaussianChen Real
namespace FouvryIwaniec1997.Density
noncomputable section

def innerLevel (X : ℕ) (ν : ℝ) (S : ℕ) : ℕ := ⌊(X : ℝ) ^ (ν / S)⌋₊

def momentTolerance (S : ℕ) : ℝ := 25 / (S.factorial : ℝ)

def ZeroBound (_N _U M y : ℕ) (e : ℝ) : Prop :=
  ((siftedBall M y).card : ℝ) ≤ π * M / 4 * sieveV0 y * (1 + e)

def OneBound (N U M y : ℕ) (e : ℝ) : Prop :=
  π * M / 2 * sieveV1 y * shellCount N U * (1 - e) ≤
    ∑ w ∈ siftedBall M y, shellWeight N U w

def TwoBound (N U M y : ℕ) (e : ℝ) : Prop :=
  (∑ w ∈ siftedBall M y, shellWeight N U w ^ 2) ≤
    π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y * (1 + e)

def UniformMoment (P : ℕ → ℕ → ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ (ν : ℝ), 0 < ν → ν ≤ 1 / 4000 → ∀ (S H : ℕ), 5 ≤ S → 1 ≤ H →
    ∀ᶠ X : ℕ in atTop, ∀ (N U M : ℕ), U = N + N / H →
      Window X N U M ((X : ℝ) ^ ν) → P N U M (innerLevel X ν S) (momentTolerance S)

end
end FouvryIwaniec1997.Density
end MomentSpecsSection

section MomentAssemblySection
/-! Assemble shell moments before specializing the analytic parameters.
For comparison, FI97 TypeIIGrhDispersion splits the determinant at a fixed
power. Here the separation is exact for every cutoff, including zero. -/

open scoped Classical
open GaussianChen ArithmeticFunction Finset Real

namespace FouvryIwaniec1997.Density

lemma pairMain_nonneg (y : ℕ) (z w : GaussianInt) : 0 ≤ pairMain y z w := by
  unfold pairMain pairV2 pairSingSeries
  apply mul_nonneg
  · refine prod_nonneg fun q hq => ?_
    obtain ⟨hm, ho⟩ := mem_filter.mp hq
    have hq3 : (3 : ℝ) ≤ q := by
      exact_mod_cast (by have := (Nat.prime_of_mem_primeFactors hm).two_le; omega : 3 ≤ q)
    exact div_nonneg (by linarith) (by linarith)
  · refine prod_nonneg fun q hq => ?_
    obtain ⟨_, hp, hr⟩ := mem_filter.mp hq
    have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ q)
    split_ifs <;> apply sub_nonneg.mpr <;> rw [div_le_iff₀ (by linarith)] <;> linarith

lemma shell_first_lower {M y N U : ℕ} {a : ℝ}
    (h : ∀ z ∈ oddEvenPrimes N U,
      a ≤ ∑ w ∈ siftedBall M y, vonMangoldt (w * z).re.natAbs) :
    a * shellCount N U ≤ ∑ w ∈ siftedBall M y, shellWeight N U w := by
  unfold shellWeight shellCount
  rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma shell_second_eq (M y N U : ℕ) :
    (∑ u ∈ siftedBall M y, shellWeight N U u ^ 2) =
      ∑ z ∈ oddEvenPrimes N U, ∑ w ∈ oddEvenPrimes N U, pairMoment M y z w := by
  unfold shellWeight pairMoment
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => mul_comm _ _

/-- Finite comparison with separate small-pair and per-pair losses. -/
lemma shell_second_le {M y N U D : ℕ} {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e)
    (hpair : ∀ z ∈ oddEvenPrimes N U, ∀ w ∈ oddEvenPrimes N U,
      D < determinantAbs z w → pairMoment M y z w ≤ c * pairMain y z w + e) :
    (∑ u ∈ siftedBall M y, shellWeight N U u ^ 2) ≤
      (∑ z ∈ oddEvenPrimes N U, ∑ w ∈ (oddEvenPrimes N U).filter
        (fun w => determinantAbs z w ≤ D), pairMoment M y z w) +
      c * (∑ z ∈ oddEvenPrimes N U, ∑ w ∈ (oddEvenPrimes N U).filter
        (fun w => determinantAbs z w ≠ 0), pairMain y z w) +
      shellCount N U ^ 2 * e := by
  let Z := oddEvenPrimes N U
  have ec : shellCount N U ^ 2 * e = ∑ _z ∈ Z, ∑ _w ∈ Z, e := by
    simp only [Z, sum_const, nsmul_eq_mul, shellCount, sq, mul_assoc]
  rw [shell_second_eq, ec]
  unfold Z
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_le_sum fun z hz => sum_le_sum fun w hw => ?_
  by_cases hd : determinantAbs z w ≤ D
  · rw [if_pos hd]
    have ht : 0 ≤ (if determinantAbs z w ≠ 0 then pairMain y z w else 0) :=
      ite_nonneg (pairMain_nonneg _ _ _) le_rfl
    linarith only [he, mul_nonneg hc ht]
  · have hn : determinantAbs z w ≠ 0 := by omega
    rw [if_neg hd, if_pos hn, zero_add]
    exact hpair z hz w hw (by omega)

/-- The sieve inflation and the mean singular series each cost δ, the two
additive remainders another δ each. All quantities are normalized by M n². -/
theorem shell_second_budget {M y N U D : ℕ} {δ : ℝ}
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hsmall : (∑ z ∈ oddEvenPrimes N U, ∑ w ∈ (oddEvenPrimes N U).filter
      (fun w => determinantAbs z w ≤ D), pairMoment M y z w) ≤
      δ * (π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y))
    (havg : (∑ z ∈ oddEvenPrimes N U, ∑ w ∈ (oddEvenPrimes N U).filter
      (fun w => determinantAbs z w ≠ 0), pairMain y z w) ≤
      (1 + δ) * shellCount N U ^ 2 * (sieveV1 y ^ 2 / sieveV0 y))
    (hpair : ∀ z ∈ oddEvenPrimes N U, ∀ w ∈ oddEvenPrimes N U,
      D < determinantAbs z w → pairMoment M y z w ≤
        (π * M * (1 + δ)) * pairMain y z w + δ * (π * M * sieveV1 y ^ 2 / sieveV0 y)) :
    (∑ u ∈ siftedBall M y, shellWeight N U u ^ 2) ≤
      π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y * (1 + 5 * δ) := by
  have hv := sieveV0_pos y
  have h := shell_second_le (by positivity) (by positivity) hpair
  have ha := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ π * M * (1 + δ))
  apply le_trans (h.trans (add_le_add_left (add_le_add hsmall ha) _))
  have ht : 0 ≤ π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y := by positivity
  have hx := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hd1)) ht
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

end FouvryIwaniec1997.Density
end MomentAssemblySection

section SinglePowerSection
/-! Power savings for the single-prime sieve. The remainder in `singleRest` is
that of FI97 TypeIIGrhSieveBounds.siftedBall_single_z_lower, lines 899–900,
without the uniform constant. Shell membership is from TypeIIGrhPairAvgMain. -/

open GaussianChen

namespace FouvryIwaniec1997.Density

variable {X N U M : ℕ} {R : ℝ}

private lemma singleRpow {a : ℝ} (hR : 1 ≤ R) (ha : a ≤ 2) : R ^ a ≤ R ^ 2 := by
  rw [← Real.rpow_natCast R 2]
  exact Real.rpow_le_rpow_of_exponent_le hR (by simpa using ha)

-- Six powers of R pay for the sieve, both logarithms and the final saving.
private lemma singleSizes (h : Window X N U M R) :
    1 ≤ (M : ℝ) ∧ (M : ℝ) ^ (3 / 4 : ℝ) * R ^ 6 ≤ (M : ℝ) ∧
      Real.sqrt (M : ℝ) * R ^ 6 ≤ (M : ℝ) := by
  have hR : 1 ≤ R := le_trans (by norm_num) h.hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hX : 1 ≤ Real.sqrt (X : ℝ) := (one_le_pow₀ hR).trans h.hpow
  have h24 : R ^ 24 ≤ (M : ℝ) :=
    (le_mul_of_one_le_left (by positivity) hX).trans h.hM
  have hM : 1 ≤ (M : ℝ) := (one_le_pow₀ hR).trans h24
  have h6 : R ^ 6 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      R ^ 6 = (R ^ 24) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast_mul hR0.le 24, ← Real.rpow_natCast R 6]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h24 (by norm_num)
  have h34 : (M : ℝ) ^ (3 / 4 : ℝ) * R ^ 6 ≤ (M : ℝ) := by
    calc
      _ ≤ (M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = (M : ℝ) := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hM)]
        norm_num
  refine ⟨hM, h34, le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h34⟩
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

theorem singleSqrt (h : Window X N U M R) :
    R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) ≤ (M : ℝ) / R ^ 2 := by
  have hR : 1 ≤ R := le_trans (by norm_num) h.hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  apply (le_div_iff₀ (by positivity : 0 < R ^ 2)).mpr
  calc
    _ ≤ R ^ 2 * Real.sqrt (M : ℝ) * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (singleRpow hR (by norm_num)) (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt (M : ℝ) * R ^ 4 := by ring
    _ ≤ Real.sqrt (M : ℝ) * R ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by norm_num)) (Real.sqrt_nonneg _)
    _ ≤ _ := (singleSizes h).2.2

private lemma singleLog (h : Window X N U M R) {Y : ℝ} (hY1 : 1 ≤ Y)
    (hY : Y ≤ 2 * (X : ℝ)) : Real.log Y ≤ 2 * R := by
  have hX : 0 < (X : ℝ) := by linarith only [hY1, hY]
  have hL : Real.log (X : ℝ) ≤ R := (le_self_pow₀ h.hL (by norm_num : 20 ≠ 0)).trans h.hlog
  calc
    Real.log Y ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (zero_lt_one.trans_le hY1) hY
    _ = Real.log 2 + Real.log (X : ℝ) := Real.log_mul (by norm_num) hX.ne'
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), hL, h.hR]

private lemma singleRoot (h : Window X N U M R) {Y : ℝ} (hY : Y ≤ 2 * (X : ℝ)) :
    Real.sqrt Y * R ^ 6 ≤ 2 * (M : ℝ) := by
  have hR : 1 ≤ R := le_trans (by norm_num) h.hR
  have hs : Real.sqrt Y ≤ 2 * Real.sqrt (X : ℝ) := by
    refine (Real.sqrt_le_sqrt hY).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num)))
      (Real.sqrt_nonneg _)
  calc
    _ ≤ 2 * Real.sqrt (X : ℝ) * R ^ 6 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 2 * (Real.sqrt (X : ℝ) * R ^ 6) := mul_assoc _ _ _
    _ ≤ 2 * (Real.sqrt (X : ℝ) * R ^ 24) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (by norm_num)) (Real.sqrt_nonneg _)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left h.hM (by norm_num)

private lemma singleCombine {m A B D L : ℝ} (hR : 1 ≤ R) (hm : 0 ≤ m)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hl : 0 ≤ L) (hL : L ≤ 2 * R)
    (hA : A * R ^ 6 ≤ m) (hB : B * R ^ 6 ≤ 2 * m) (hD : D * R ^ 6 ≤ 2 * m) :
    R ^ (11 / 10 : ℝ) * (A * L ^ 2 + B * L + D * L) ≤ 1000 * m / R ^ 2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hL' : L ≤ 2 * R ^ 2 := hL.trans <|
    mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by norm_num)) (by norm_num)
  have hsum : A * L ^ 2 + B * L + D * L ≤
      A * (2 * R) ^ 2 + B * (2 * R ^ 2) + D * (2 * R ^ 2) :=
    by exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hL 2) ha)
      (mul_le_mul_of_nonneg_left hL' hb)) (mul_le_mul_of_nonneg_left hL' hd)
  apply (le_div_iff₀ (by positivity : 0 < R ^ 2)).mpr
  calc
    _ ≤ R ^ 2 * (A * (2 * R) ^ 2 + B * (2 * R ^ 2) + D * (2 * R ^ 2)) * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (singleRpow hR (by norm_num)) hsum
        (by positivity) (by positivity)) (by positivity)
    _ = 4 * (A * R ^ 6) + 2 * (B * R ^ 6) + 2 * (D * R ^ 6) := by ring
    _ ≤ 1000 * m := by linarith only [hA, hB, hD, hm]

theorem singleRest (h : Window X N U M R) {z : GaussianInt} (hz : z ∈ oddEvenPrimes N U) :
    let Xmn : ℝ := ((M * gnorm z : ℕ) : ℝ)
    R ^ (11 / 10 : ℝ) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log Xmn) ^ 2 +
      Real.sqrt Xmn * Real.log Xmn + (Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1) * Real.log Xmn) ≤
        1000 * (M : ℝ) / R ^ 2 := by
  intro Xmn
  obtain ⟨hM, hA, hs⟩ := singleSizes h
  have hz1 : 1 ≤ (gnorm z : ℝ) := by
    exact_mod_cast (show 1 ≤ gnorm z from (mem_oddEvenPrimes.mp hz).2.2.2.1.pos)
  have hz2 : (gnorm z : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (mem_oddEvenPrimes.mp hz).2.2.1.trans h.hU
  have hmn : Xmn = (M : ℝ) * (gnorm z : ℝ) := Nat.cast_mul _ _
  have hY1 : 1 ≤ Xmn := by
    rw [hmn]
    exact hM.trans (le_mul_of_one_le_right (by positivity) hz1)
  have hY : Xmn ≤ 2 * (X : ℝ) := by
    rw [hmn]
    calc
      _ ≤ (M : ℝ) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hz2 (by positivity)
      _ = 2 * ((M : ℝ) * (N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.hhi (by norm_num)
  refine singleCombine (le_trans (by norm_num) h.hR) (by positivity) (by positivity)
    (Real.sqrt_nonneg _) (by positivity) (Real.log_nonneg hY1) (singleLog h hY1 hY)
    hA (singleRoot h hY) ?_
  have hq : Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 1 ≤ 2 * Real.sqrt (M : ℝ) := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (div_le_self (by positivity) hz1))
      (Real.one_le_sqrt.mpr hM)
  calc
    _ ≤ 2 * Real.sqrt (M : ℝ) * R ^ 6 := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = 2 * (Real.sqrt (M : ℝ) * R ^ 6) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

end FouvryIwaniec1997.Density
end SinglePowerSection

section PairPowerSection
/-! Power saving for the additive error in PairNu.siftedBall_pair_upper_nu.
The determinant and coordinate estimates follow FI97 TypeIIGrhDispersion
(lines 710–757); here both the inner level and the modulus loss vary. -/

open GaussianChen

namespace FouvryIwaniec1997.Density
noncomputable section

/-- The error in the pair sieve, without its constant, at K = pairScale R. -/
def pairRest (M : ℕ) (R ν : ℝ) (z1 z2 : GaussianInt) : ℝ :=
  let Δ := determinantAbs z1 z2
  let K := pairScale R
  let Y := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
  let Lq := Real.log (4 * (Δ : ℝ) * R * (Y : ℝ))
  R ^ (1001 / 1000 : ℝ) * (2 * (Δ : ℝ) * R) ^ ν *
    ((M : ℝ) * Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) / ((K : ℝ) * (Δ : ℝ)) +
      (K : ℝ) * (Y : ℝ) ^ (3 / 2 : ℝ) * Lq ^ 2 / (Δ : ℝ) +
      (K : ℝ) * (Y : ℝ) * Lq ^ 4)

variable {X N U M : ℕ} {R ν : ℝ} {z1 z2 : GaussianInt}

private lemma rest_det_le (z w : GaussianInt) :
    (determinantAbs z w : ℝ) ≤ Real.sqrt ((gnorm z : ℝ) * (gnorm w : ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  have h : (determinantAbs z w : ℤ) ^ 2 ≤ (gnorm z : ℤ) * (gnorm w : ℤ) := by
    rw [determinantAbs, Int.natAbs_sq, gnorm_eq_int, gnorm_eq_int]
    nlinarith only [sq_nonneg (z.re * w.re + z.im * w.im)]
  exact_mod_cast h

private lemma rest_coord (W : Window X N U M R) {a : ℕ} (ha : (a : ℝ) ≤ 2 * N) :
    (Nat.sqrt (M * a) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (M : ℝ) * a := by exact_mod_cast Nat.sqrt_le' (M * a)
    _ ≤ (M : ℝ) * (2 * N) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := by linarith only [W.hhi, Nat.cast_nonneg (α := ℝ) X]

private lemma rest_sqrt_four (W : Window X N U M R) : 4 ≤ Real.sqrt (X : ℝ) := by
  have hR : 1 ≤ R := by linarith only [W.hR]
  calc
    (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) W.hR 2
    _ ≤ R ^ 128 := pow_le_pow_right₀ hR (by decide)
    _ ≤ _ := W.hpow

-- The modulus is even bounded by X, since M dominates 4R.
private lemma rest_modulus (W : Window X N U M R) {d : ℝ} (hd : d ≤ 2 * N) :
    2 * d * R ≤ (X : ℝ) := by
  have hR : 1 ≤ R := by linarith only [W.hR]
  have hm : 4 * R ≤ (M : ℝ) :=
    (mul_le_mul (rest_sqrt_four W) (le_self_pow₀ hR (by decide : 24 ≠ 0))
      (by linarith only [hR]) (Real.sqrt_nonneg _)).trans W.hM
  calc
    _ ≤ 2 * (2 * (N : ℝ)) * R := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (by linarith only [hR])
    _ = 4 * R * N := by ring
    _ ≤ (M : ℝ) * N := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := W.hhi

private lemma rest_prefactor {x d : ℝ} (hR : 1 ≤ R) (hd : 0 ≤ d)
    (hq : 2 * d * R ≤ x) (hν : 0 < ν) (heq : R = x ^ ν) :
    R ^ (1001 / 1000 : ℝ) * (2 * d * R) ^ ν ≤ R ^ 4 := by
  have hr : 0 < R := by linarith
  have h₁ : R ^ (1001 / 1000 : ℝ) ≤ R ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have h₂ : (2 * d * R) ^ ν ≤ R :=
    (Real.rpow_le_rpow (by positivity) hq hν.le).trans_eq heq.symm
  calc
    _ ≤ R ^ 2 * R ^ 2 := mul_le_mul h₁ (h₂.trans (le_self_pow₀ hR (by decide)))
      (by positivity) (by positivity)
    _ = _ := by ring

private lemma rest_log {x d y : ℝ} (hx : 4 ≤ Real.sqrt x) (hd : 1 ≤ d)
    (hR : 1 ≤ R) (hy : 2 ≤ y) (hy' : y ≤ 2 * Real.sqrt x) (hq : 2 * d * R ≤ x) :
    0 ≤ Real.log (4 * d * R * y) ∧ Real.log (4 * d * R * y) ≤ 4 * Real.log x := by
  have hx₁ : 1 ≤ x := Real.one_le_sqrt.mp (by linarith only [hx])
  have hs : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁)
  have harg : 1 ≤ 4 * d * R * y :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd) hR) (by linarith only [hy])
  refine ⟨Real.log_nonneg harg, ?_⟩
  have hupper : 4 * d * R * y ≤ x ^ 3 := by
    calc
      _ ≤ 2 * x * (2 * x) := mul_le_mul (by linarith only [hq])
        (by linarith only [hs, hy']) (by linarith only [hy]) (by linarith only [hx₁])
      _ = 4 * x ^ 2 := by ring
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (hx.trans hs) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith only [harg]) hupper
    _ ≤ _ := by rw [Real.log_pow]; push_cast; linarith only [Real.log_nonneg hx₁]

private lemma rest_log_powers {l L : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4 * L)
    (hL : 1 ≤ L) (hlog : L ^ 20 ≤ R) : l ^ 2 ≤ 16 * R ∧ l ^ 4 ≤ 256 * R := by
  constructor
  · calc
      _ ≤ (4 * L) ^ 2 := pow_le_pow_left₀ hl hu 2
      _ = 16 * L ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL (by decide : 2 ≤ 20)).trans hlog)
        (by norm_num)
  · calc
      _ ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hl hu 4
      _ = 256 * L ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL (by decide : 4 ≤ 20)).trans hlog)
        (by norm_num)

-- Squaring avoids fractional exponents in the saving for the middle term.
private lemma rest_three_halves {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ 2 * Real.sqrt x) (hR : 1 ≤ R) (hpow : R ^ 128 ≤ Real.sqrt x) :
    y ^ (3 / 2 : ℝ) * R ^ 23 ≤ 4 * x := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : (y ^ (3 / 2 : ℝ)) ^ 2 = y ^ 3 := by
    rw [← Real.rpow_mul_natCast hy (3 / 2) 2,
      show (3 / 2 : ℝ) * (↑(2 : ℕ) : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [mul_pow, hsq, ← pow_mul]
  calc
    _ ≤ (2 * Real.sqrt x) ^ 3 * Real.sqrt x :=
      mul_le_mul (pow_le_pow_left₀ hy hy' 3)
        ((pow_le_pow_right₀ hR (by decide : 23 * 2 ≤ 128)).trans hpow)
        (by positivity) (by positivity)
    _ = 8 * ((Real.sqrt x) ^ 2) ^ 2 := by ring
    _ ≤ _ := by rw [Real.sq_sqrt hx]; nlinarith only [sq_nonneg x]

-- We budget R^4 for the prefactor and another R^2 for the conclusion.
private lemma rest_first {m n a k d : ℝ} (hm : 0 ≤ m) (hR : 1 ≤ R) (hd : 0 < d)
    (ha : a ≤ 2 * n) (hn : n ≤ d * R ^ 4) (hk : R ^ 12 ≤ k) :
    m * a / (k * d) * R ^ 6 ≤ 2 * m := by
  have hr : 0 < R := by linarith
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ m * (2 * (d * R ^ 4)) * R ^ 6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [ha, hn]) hm) (by positivity)
    _ = 2 * m * (R ^ 10 * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hR (by decide : 10 ≤ 12)).trans hk) hd.le) (by positivity)

private lemma rest_second {m n x b k d l : ℝ} (hm : 0 ≤ m) (hr : 0 < R)
    (hd : 0 < d) (hn : n ≤ d * R ^ 4) (hlo : x ≤ 4 * m * n)
    (hk : k ≤ 2 * R ^ 12) (hb : 0 ≤ b) (hb' : b * R ^ 23 ≤ 4 * x)
    (hl : l ^ 2 ≤ 16 * R) : k * b * l ^ 2 / d * R ^ 6 ≤ 512 * m := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  refine le_of_mul_le_mul_right ?_ (show 0 < R ^ 4 by positivity)
  calc
    _ ≤ 2 * R ^ 12 * b * (16 * R) * R ^ 6 * R ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hk hb) hl (sq_nonneg _) (by positivity))
        (by positivity)) (by positivity)
    _ = 32 * (b * R ^ 23) := by ring
    _ ≤ 32 * (4 * (4 * m * (d * R ^ 4))) := by
      have hx := hlo.trans (mul_le_mul_of_nonneg_left hn (show 0 ≤ 4 * m by positivity))
      linarith only [hb', hx]
    _ = _ := by ring

private lemma rest_third {m x k y l : ℝ} (hR : 1 ≤ R) (hk : k ≤ 2 * R ^ 12)
    (hy : 0 ≤ y) (hy' : y ≤ 2 * Real.sqrt x) (hl : l ^ 4 ≤ 256 * R)
    (hm : Real.sqrt x * R ^ 24 ≤ m) : k * y * l ^ 4 * R ^ 6 ≤ 1024 * m := by
  have hr : 0 < R := by linarith
  calc
    _ ≤ 2 * R ^ 12 * (2 * Real.sqrt x) * (256 * R) * R ^ 6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hk hy' hy (by positivity)) hl
        (by positivity) (by positivity)) (by positivity)
    _ = 1024 * (Real.sqrt x * R ^ 19) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (by decide : 19 ≤ 24)) (Real.sqrt_nonneg x)).trans hm) (by norm_num)

private lemma rest_combine {p a b c m : ℝ} (hr : 0 < R) (hm : 0 ≤ m)
    (hp : p ≤ R ^ 4) (hs : 0 ≤ a + b + c) (ha : a * R ^ 6 ≤ 2 * m)
    (hb : b * R ^ 6 ≤ 512 * m) (hc : c * R ^ 6 ≤ 1024 * m) :
    p * (a + b + c) ≤ 1000000 * m / R ^ 2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ R ^ 4 * (a + b + c) * R ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp hs) (sq_nonneg _)
    _ = a * R ^ 6 + b * R ^ 6 + c * R ^ 6 := by ring
    _ ≤ _ := by linarith only [ha, hb, hc, hm]

set_option maxHeartbeats 500000 in
/-- On pairs above the determinant cut, all three sieve errors save R². -/
theorem pairRest_le (W : Window X N U M R) (hν : 0 < ν) (heq : R = (X : ℝ) ^ ν)
    (h1 : z1 ∈ oddEvenPrimes N U) (h2 : z2 ∈ oddEvenPrimes N U)
    (hcut : pairCut N R < determinantAbs z1 z2) :
    pairRest M R ν z1 z2 ≤ 1000000 * (M : ℝ) / R ^ 2 := by
  let Δ := determinantAbs z1 z2
  let Y := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
  have hR : 1 ≤ R := by linarith only [W.hR]
  have hr : 0 < R := by linarith only [hR]
  have hdNat : 1 ≤ Δ := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hcut)
  have hd : (1 : ℝ) ≤ Δ := by exact_mod_cast hdNat
  have hd' : 0 < (Δ : ℝ) := by linarith only [hd]
  have hn : (N : ℝ) ≤ Δ * R ^ 4 := by
    unfold pairCut at hcut
    have hlt : (N : ℝ) / R ^ 4 < Δ := Nat.lt_of_floor_lt hcut
    exact (div_le_iff₀ (by positivity)).mp hlt.le
  have norm_le {z : GaussianInt} (hz : z ∈ oddEvenPrimes N U) : (gnorm z : ℝ) ≤ 2 * N := by
    exact_mod_cast (mem_oddEvenPrimes.mp hz).2.2.1.trans W.hU
  have ha : Real.sqrt ((gnorm z1 : ℝ) * (gnorm z2 : ℝ)) ≤ 2 * N := by
    rw [Real.sqrt_le_left (by positivity), sq]
    exact mul_le_mul (norm_le h1) (norm_le h2) (by positivity) (by positivity)
  have hq : 2 * (Δ : ℝ) * R ≤ X := rest_modulus W ((rest_det_le z1 z2).trans ha)
  have hs := rest_sqrt_four W
  have hy : (2 : ℝ) ≤ Y := by exact_mod_cast (le_max_left 2 _ : 2 ≤ Y)
  have hy' : (Y : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    dsimp only [Y]; push_cast
    exact max_le (by linarith only [hs]) (max_le (rest_coord W (norm_le h1)) (rest_coord W (norm_le h2)))
  have hk : R ^ 12 ≤ (pairScale R : ℝ) := Nat.le_ceil _
  have hk' : (pairScale R : ℝ) ≤ 2 * R ^ 12 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ R ^ 12)
    unfold pairScale
    linarith only [h, one_le_pow₀ hR (n := 12)]
  obtain ⟨hl, hu⟩ := rest_log hs hd hR hy hy' hq
  obtain ⟨hl₂, hl₄⟩ := rest_log_powers hl hu W.hL W.hlog
  have hb := rest_three_halves (by positivity) (by positivity) hy' hR W.hpow
  unfold pairRest
  refine rest_combine hr (by positivity) (rest_prefactor hR hd'.le hq hν heq) ?_
    (rest_first (by positivity) hR hd' ha hn hk)
    (rest_second (by positivity) hr hd' hn W.hlo hk' (by positivity) hb hl₂)
    (rest_third hR hk' (by positivity) hy' hl₄ W.hM)
  positivity

end
end FouvryIwaniec1997.Density
end PairPowerSection

section SmallDetSection
/-! Small determinants, including the diagonal. Adapt the strip argument of
FI97 TypeIIGrhDispersion (disp_part1a_core), using the elementary disk estimate
GaussianChen.gBall_card_approx instead of a sieve upper bound. -/


open scoped Classical
open GaussianChen ArithmeticFunction Finset

namespace FouvryIwaniec1997.Density

variable {X N U M y : ℕ} {R : ℝ}

private lemma smallDet_ball_card (h : Window X N U M R) (y : ℕ) :
    ((siftedBall M y).card : ℝ) ≤ 50 * (M : ℝ) := by
  have hR : 1 ≤ R := by linarith only [h.hR]
  have hx : 1 ≤ Real.sqrt (X : ℝ) := (show 1 ≤ R ^ 128 from one_le_pow₀ hR).trans h.hpow
  have hm : 1 ≤ (M : ℝ) := (one_le_mul_of_one_le_of_one_le hx
    (show 1 ≤ R ^ 24 from one_le_pow₀ hR)).trans h.hM
  have sub : siftedBall M y ⊆ gBall M := fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1
  calc
    _ ≤ ((gBall M).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ _ := by
      have hs := Real.sqrt_le_self_iff.mpr (Or.inr hm)
      have hp := mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) M)
      linarith only [hm, hs, hp, (abs_le.mp (gBall_card_approx M)).2]

-- Coordinate estimate as in FI97 TypeIIGrhDispersion.vonMangoldt_natAbs_re_le.
private lemma smallDet_weight (h : Window X N U M R) {u z : GaussianInt}
    (hu : gnorm u ≤ M) (hz : z ∈ oddEvenPrimes N U) :
    vonMangoldt (u * z).re.natAbs ≤ 2 * Real.log (X : ℝ) := by
  have hsq : (u * z).re.natAbs ^ 2 + (u * z).im.natAbs ^ 2 = gnorm (u * z) := by
    have he : ((u * z).re.natAbs : ℤ) ^ 2 + ((u * z).im.natAbs : ℤ) ^ 2 =
        (gnorm (u * z) : ℤ) := by rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
    exact_mod_cast he
  have hmn : M * N ≤ X := by exact_mod_cast h.hhi
  have hgn : gnorm (u * z) ≤ 2 * X := by
    rw [gnorm_mul]
    refine (Nat.mul_le_mul hu ((mem_oddEvenPrimes.mp hz).2.2.1.trans h.hU)).trans ?_
    rw [show M * (2 * N) = 2 * (M * N) by ring]
    exact Nat.mul_le_mul_left 2 hmn
  have hre : (u * z).re.natAbs ≤ 2 * X := by
    have hs : (u * z).re.natAbs ^ 2 ≤ 2 * X := by omega
    exact (Nat.le_self_pow two_ne_zero (u * z).re.natAbs).trans hs
  by_cases h0 : (u * z).re.natAbs = 0
  · rw [h0, ArithmeticFunction.map_zero]
    linarith only [h.hL]
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ Real.log ((u * z).re.natAbs : ℝ) := vonMangoldt_le_log
    _ ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log
      (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hre)
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) hx.ne']
      linarith only [h.hL, Real.log_two_lt_d9]

private lemma smallDet_moment (h : Window X N U M R) {z w : GaussianInt}
    (hz : z ∈ oddEvenPrimes N U) (hw : w ∈ oddEvenPrimes N U) :
    pairMoment M y z w ≤ 50 * (M : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 := by
  unfold pairMoment
  calc
    _ ≤ ∑ _u ∈ siftedBall M y, (2 * Real.log (X : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro u hu
      have huM : gnorm u ≤ M := mem_gBall.mp (mem_filter.mp (mem_filter.mp hu).1).1
      rw [sq]
      exact mul_le_mul (smallDet_weight h huM hz) (smallDet_weight h huM hw)
        vonMangoldt_nonneg (by linarith only [h.hL])
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (smallDet_ball_card h y) (sq_nonneg _)

private lemma smallDet_strip (h : Window X N U M R)
    (hn : (N : ℝ) ≤ shellCount N U * Real.log (X : ℝ) ^ 2)
    {z : GaussianInt} (hz : z ∈ oddEvenPrimes N U) :
    (((oddEvenPrimes N U).filter (fun w => determinantAbs z w ≤ pairCut N R)).card : ℝ) ≤
      15 * (shellCount N U * Real.log (X : ℝ) ^ 2 / R ^ 4) := by
  have hR : 1 ≤ R := by linarith only [h.hR]
  have hr : 0 < R := by linarith only [hR]
  have hN : 1 ≤ N := by have := h.hNU; have := h.hU; omega
  have hratio : 1 ≤ (N : ℝ) / R ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ hR (by decide : 4 ≤ 24)).trans h.hN
  have hf : (pairCut N R : ℝ) ≤ (N : ℝ) / R ^ 4 := Nat.floor_le (by positivity)
  have sub : (oddEvenPrimes N U).filter (fun w => determinantAbs z w ≤ pairCut N R) ⊆
      (gBall U).filter (fun w => determinantAbs z w ≤ pairCut N R) := by
    intro w hw
    obtain ⟨hw', hd⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_gBall.mpr (mem_oddEvenPrimes.mp hw').2.2.1, hd⟩
  have hi := mem_oddEvenPrimes.mp hz
  calc
    _ ≤ (5 : ℝ) * (2 * (pairCut N R : ℝ) + 1) := by
      exact_mod_cast (card_le_card sub).trans
        (card_gBall_det_abs_le z hi.2.2.2.1 N U (pairCut N R) hN hi.2.1 h.hU)
    _ ≤ 15 * ((N : ℝ) / R ^ 4) := by linarith only [hf, hratio]
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (by positivity))
      (by norm_num)

private lemma smallDet_scale {m n L : ℝ} (hm : 0 ≤ m)
    (hR : 2 ≤ R) (hL : 1 ≤ L) (hlog : L ^ 20 ≤ R) :
    n * (15 * (n * L ^ 2 / R ^ 4) * (50 * m * (2 * L) ^ 2)) ≤
      10000 * m * n ^ 2 / R ^ 2 := by
  have hr : 0 < R := by linarith
  have hl : L ^ 4 ≤ R ^ 2 := calc
    _ ≤ L ^ 20 := pow_le_pow_right₀ hL (by decide)
    _ ≤ R := hlog
    _ ≤ R ^ 2 := by nlinarith only [hR]
  calc
    _ = (3000 * m * n ^ 2) * L ^ 4 / R ^ 4 := by ring
    _ ≤ (10000 * m * n ^ 2) * R ^ 2 / R ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hm) (sq_nonneg n)) hl
        (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

/-- Contribution of the strip through each shell prime, without any restriction
on the sifting level: the full disk already suffices for this error term. -/
theorem smallDet_pairMoment_le (h : Window X N U M R) (y : ℕ)
    (hn : (N : ℝ) ≤ shellCount N U * Real.log (X : ℝ) ^ 2) :
    ∑ z ∈ oddEvenPrimes N U,
      ∑ w ∈ (oddEvenPrimes N U).filter (fun w => determinantAbs z w ≤ pairCut N R),
        pairMoment M y z w ≤ 10000 * (M : ℝ) * (shellCount N U) ^ 2 / R ^ 2 := by
  have hrow : ∀ z ∈ oddEvenPrimes N U,
      ∑ w ∈ (oddEvenPrimes N U).filter (fun w => determinantAbs z w ≤ pairCut N R),
        pairMoment M y z w ≤ 15 * (shellCount N U * Real.log (X : ℝ) ^ 2 / R ^ 4) *
          (50 * (M : ℝ) * (2 * Real.log (X : ℝ)) ^ 2) := by
    intro z hz
    calc
      _ ≤ ∑ _w ∈ (oddEvenPrimes N U).filter (fun w => determinantAbs z w ≤ pairCut N R),
          50 * (M : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 := by
        apply sum_le_sum
        intro w hw
        exact smallDet_moment h hz (mem_filter.mp hw).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (smallDet_strip h hn hz) (by positivity)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact smallDet_scale (n := shellCount N U) (Nat.cast_nonneg M) h.hR h.hL h.hlog

end FouvryIwaniec1997.Density
end SmallDetSection

section SlackSection
/-! Convert uniform inverse-square level errors to relative moment errors.
The cutoff y may vary independently of the shell, provided 5 ≤ y ≤ R. -/

open Filter Topology Real
namespace FouvryIwaniec1997.Density

theorem eventually_moment_slack (C δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ y : ℕ, 5 ≤ y → (y : ℝ) ≤ R →
      C / R ^ 2 ≤ δ * (π / 4 * sieveV0 y) ∧
      C / R ^ 2 ≤ δ * (π / 2 * sieveV1 y) ∧
      C / R ^ 2 ≤ δ * (π * sieveV1 y ^ 2 / sieveV0 y) := by
  obtain ⟨c,hc,hv⟩ := sieveV_bounds
  have ht : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (4 * C / (δ * c ^ 2)), ht.eventually (gt_mem_nhds zero_lt_one)] with R hr hC hlog
  intro y hy hyr
  obtain ⟨h0,h1,hu,hv1⟩ := hv y hy
  have hR : 0 < R := by linarith
  have hl : 0 < log R := log_pos (by linarith)
  have hly : 0 < log (y : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < y))
  have hq : c / log R ≤ c / log (y : ℝ) := by
    exact div_le_div_of_nonneg_left hc.le hly (log_le_log (by positivity) hyr)
  have hs : C / R ^ 2 ≤ δ * ((c / log R)^2 / 4) := by
    have hC' := (div_le_iff₀ (by positivity : 0 < δ * c ^ 2)).mp hC
    have hlog' := (div_lt_iff₀ hR).mp hlog
    calc
      _ ≤ (δ * c ^ 2 * R / 4) / R ^ 2 := by gcongr; linarith
      _ = δ * ((c ^ 2 / R) / 4) := by field_simp
      _ ≤ _ := by rw [div_pow]; gcongr; linarith
  have hq0 := hq.trans h0
  have hq1 := hq.trans h1
  have hqpos : 0 < c / log R := by positivity
  have hsq : (c / log R)^2 ≤ c / log R := by
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr (hq0.trans hu))]
  have hu0 := sieveV0_pos y
  have hsq1 : (c / log R)^2 ≤ sieveV1 y ^ 2 := by gcongr
  refine ⟨hs.trans (mul_le_mul_of_nonneg_left ?_ hd.le),
    hs.trans (mul_le_mul_of_nonneg_left ?_ hd.le), hs.trans (mul_le_mul_of_nonneg_left ?_ hd.le)⟩
  · nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hu0.le]
  · have hu1 := sieveV1_pos y
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hu1.le]
  · rw [le_div_iff₀ hu0]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (c / log R)),
      mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sq_nonneg (sieveV1 y))]

end FouvryIwaniec1997.Density
end SlackSection

section SieveRateSection
/-! The floor in the sifting cutoff can only increase the sieve parameter.
The factorial bounds and error envelopes are from GaussianChenRepresentation.GaussianLinearSieve. -/


open Filter GaussianChen
open scoped Topology

namespace FouvryIwaniec1997.Density

private lemma sieveRate_cutoff {x ν : ℝ} {S : ℕ} (hx : 1 ≤ x) (hν : 0 < ν)
    (hS : 1 ≤ (S : ℝ)) (hz : 5 ≤ x ^ (ν / S)) :
    let y := ⌊x ^ (ν / S)⌋₊
    5 ≤ y ∧ (y : ℝ) ≤ x ^ ν ∧
      ν / (2 * (S : ℝ)) * Real.log x ≤ Real.log (y : ℝ) ∧
      (S : ℝ) ≤ Real.log (x ^ ν) / Real.log (y : ℝ) := by
  let y := ⌊x ^ (ν / S)⌋₊
  have hx0 : 0 < x := by linarith
  have hS0 : 0 < (S : ℝ) := by linarith
  have hy : 5 ≤ y := Nat.le_floor (by simpa using hz)
  have hy5 : (5 : ℝ) ≤ y := by exact_mod_cast hy
  have hyz : (y : ℝ) ≤ x ^ (ν / S) := Nat.floor_le (by positivity)
  refine ⟨hy, hyz.trans (Real.rpow_le_rpow_of_exponent_le hx (div_le_self hν.le hS)), ?_, ?_⟩
  · have hz2 : x ^ (ν / S) ≤ (y : ℝ) ^ 2 := by
      have hlt : x ^ (ν / S) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith only [hlt, hy5, sq_nonneg ((y : ℝ) - 1)]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hz2
    rw [Real.log_rpow hx0, Real.log_pow] at hl
    push_cast at hl
    rw [mul_comm (2 : ℝ), ← div_div, div_mul_eq_mul_div]
    linarith only [hl]
  · apply (le_div_iff₀ (Real.log_pos (show 1 < (y : ℝ) by linarith))).2
    have hl := Real.log_le_log (show 0 < (y : ℝ) by linarith) hyz
    rw [Real.log_rpow hx0] at hl ⊢
    calc
      (S : ℝ) * Real.log (y : ℝ) ≤ (S : ℝ) * (ν / S * Real.log x) :=
        mul_le_mul_of_nonneg_left hl hS0.le
      _ = ν * Real.log x := by rw [← mul_assoc, mul_div_cancel₀ _ hS0.ne']

private lemma sieveRate_factorial {S : ℕ} {s E : ℝ} (hS : 4 ≤ (S : ℝ))
    (hs : (S : ℝ) ≤ s) (hE : 0 ≤ E) (he : E ≤ 1 / (S.factorial : ℝ)) :
    sievePhi s + E * sieveHPlus s ≤ 5 / (S.factorial : ℝ) ∧
    sievePsi s + E * sieveHMinus s ≤ 5 / (S.factorial : ℝ) := by
  have hs1 : 1 ≤ s := by linarith
  have hfac : (S.factorial : ℝ) ≤ (⌊s⌋₊.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_floor hs)
  have h4 : 4 / (⌊s⌋₊.factorial : ℝ) ≤ 4 / (S.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hfac
  have hexp : Real.exp (-s) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -s ≤ 0 by linarith)
  have herr := (mul_le_of_le_one_right hE hexp).trans he
  have hsum : 4 / (S.factorial : ℝ) + 1 / (S.factorial : ℝ) = 5 / (S.factorial : ℝ) := by ring
  unfold sieveHPlus sieveHMinus
  rw [ite_eq_right (show ¬s ≤ 3 by linarith), ← hsum]
  exact ⟨add_le_add ((le_abs_self _).trans ((abs_sievePhi_le hs1).trans h4)) herr,
    by exact add_le_add ((le_abs_self _).trans ((abs_sievePsi_le hs1).trans h4)) herr⟩

/-- At fixed sieve depth, the logarithmic error eventually costs at most one more
inverse factorial, simultaneously for the upper and lower sieve. -/
theorem sieveRate {ν : ℝ} {S : ℕ} (hν : 0 < ν) (hS : 4 ≤ S) :
    ∀ C : ℝ, 0 < C → ∀ᶠ X : ℕ in atTop,
      let R := (X : ℝ) ^ ν
      let y := ⌊(X : ℝ) ^ (ν / S)⌋₊
      let s := Real.log R / Real.log (y : ℝ)
      5 ≤ y ∧ (y : ℝ) ≤ R ∧ ν / (2 * (S : ℝ)) * Real.log X ≤ Real.log (y : ℝ) ∧
      sievePhi s + C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ≤ 5 / (S.factorial : ℝ) ∧
      sievePsi s + C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤ 5 / (S.factorial : ℝ) := by
  intro C hC
  have hS4 : (4 : ℝ) ≤ S := by exact_mod_cast hS
  have hX : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun X : ℕ => (X : ℝ) ^ (ν / S)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos hν (by linarith : 0 < (S : ℝ)))).comp hX
  have hR : Tendsto (fun X : ℕ => Real.log ((X : ℝ) ^ ν)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop hν).comp hX)
  have he : Tendsto (fun X : ℕ => C * (Real.log ((X : ℝ) ^ ν)) ^ (-(1 / 10 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hR).const_mul C
  filter_upwards [hX.eventually (eventually_ge_atTop 1), hz.eventually (eventually_ge_atTop 5),
    hR.eventually (eventually_ge_atTop 0),
    he.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (S.factorial : ℝ)))]
    with X hx hz5 hlog hsmall
  obtain ⟨hy, hyR, hly, hs⟩ := sieveRate_cutoff hx hν (by linarith : 1 ≤ (S : ℝ)) hz5
  exact ⟨hy, hyR, hly, sieveRate_factorial hS4 hs
    (mul_nonneg hC.le (Real.rpow_nonneg hlog _)) hsmall⟩

end FouvryIwaniec1997.Density
end SieveRateSection

section ShellSizeSection
/-! Fixed relative shells. The two prime-counting bounds come from FI's
TypeIIGrhPairAvgMain (lower) and TypeIIGrhDispersionBase (upper). -/

open Filter

namespace FouvryIwaniec1997.Density

private lemma shellSize_width {H N U : ℕ} (hH : 1 ≤ H) (hN : H ≤ N)
    (hU : U = N + N / H) :
    N < U ∧ (U : ℝ) ≤ 2 * (N : ℝ) ∧
    (H : ℝ) * ((U - N : ℕ) : ℝ) ≤ N ∧
    (N : ℝ) ≤ 2 * (H : ℝ) * ((U - N : ℕ) : ℝ) := by
  subst U
  have hq : 1 ≤ N / H := Nat.div_pos hN hH
  have hm : H ≤ H * (N / H) := by simpa using Nat.mul_le_mul_left H hq
  have hdecomp := Nat.div_add_mod N H
  have hrem := Nat.mod_lt N hH
  have hsmall := Nat.div_le_self N H
  rw [Nat.add_sub_cancel_left]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact_mod_cast (show N + N / H ≤ 2 * N by omega)
  · exact_mod_cast (show H * (N / H) ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self N H)
  · exact_mod_cast (show N ≤ 2 * H * (N / H) by linarith only [hm, hdecomp, hrem])

private lemma shellSize_sw {C c L U : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hC : C / c ≤ L) (hU : 0 ≤ U) :
    C * U / L ^ (16 : ℝ) ≤ c * U := by
  have hpow : L ≤ L ^ (16 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1 : ℝ) ≤ 16)
  have h := (div_le_iff₀ hc).1 (hC.trans hpow)
  apply (div_le_iff₀ (show 0 < L ^ (16 : ℝ) by linarith)).2
  linarith only [mul_le_mul_of_nonneg_right h hU]

private lemma shellSize_inert {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 4 * Real.sqrt x * Real.log x ≤ c * x := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < c / 4 by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  change ‖Real.log x‖ ≤ c / 4 * ‖x ^ (1 / 2 : ℝ)‖ at hx
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hx1),
    Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
  calc
    _ ≤ 4 * Real.sqrt x * (c / 4 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = c * (Real.sqrt x) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx0]

-- The two errors in the lower bound and the change of logarithm each cost δw.
private lemma shellSize_finish {N H w n L T δ ε : ℝ}
    (hH : 0 < H) (hw : 0 ≤ w) (hn : 0 ≤ n) (hε : 0 < ε)
    (hw₁ : H * w ≤ N) (hw₂ : N ≤ 2 * H * w)
    (hL : 2 * H ≤ L) (hT : T ≤ L + 1)
    (hδ : 3 * δ ≤ 1) (hδε : 3 * δ ≤ ε) (hδL : 3 ≤ δ * L)
    (hlo : 2 * w - δ * w - δ * w ≤ n * T) (hhi : n * L ≤ 2 * w + δ * w) :
    N ≤ n * L ^ 2 ∧ 2 * w / L ≤ (1 + ε) * n ∧ n ≤ 4 * N / (H * L) := by
  have hLp : 0 < L := by linarith
  have he := mul_le_mul_of_nonneg_right hδ hw
  have hu : n * L ≤ 3 * w := by linarith only [he, hw, hhi]
  have hnw : n ≤ δ * w := by
    refine le_of_mul_le_mul_right ?_ hLp
    linarith only [hu, mul_le_mul_of_nonneg_right hδL hw]
  have hl : 2 * w ≤ n * L + 3 * δ * w := by
    linarith only [hlo, hnw, mul_le_mul_of_nonneg_left hT hn]
  have hwL : w ≤ n * L := by linarith only [hl, he]
  refine ⟨?_, (div_le_iff₀ hLp).2 ?_, (le_div_iff₀ (by positivity : 0 < H * L)).2 ?_⟩
  · linarith only [hw₂, mul_le_mul_of_nonneg_right hL hw,
      mul_le_mul_of_nonneg_right hwL hLp.le]
  · linarith only [hl, mul_le_mul_of_nonneg_right hδε hw,
      mul_le_mul_of_nonneg_left hwL hε.le]
  · linarith only [hw₁, mul_le_mul_of_nonneg_left hu hH.le, mul_nonneg hH.le hw]

/-- Size of the odd-even prime shell with its exact, integer-truncated width. -/
theorem eventually_shellCount_bounds (H : ℕ) (hH : 1 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := N + N / H
      let n := shellCount N U
      (N : ℝ) ≤ n * Real.log N ^ 2 ∧
      2 * ((U - N : ℕ) : ℝ) / Real.log N ≤ (1 + ε) * n ∧
      n ≤ 4 * (N : ℝ) / ((H : ℝ) * Real.log N) := by
  obtain ⟨C, _, hlower⟩ := oddEvenPrimes_card_lower
  obtain ⟨D, _, hupper⟩ := oddEvenPrimes_card_upper
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHp : (0 : ℝ) < H := by linarith
  let δ : ℝ := min 1 ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : 3 * δ ≤ 1 := by unfold δ; linarith [min_le_left (1 : ℝ) ε]
  have hδε : 3 * δ ≤ ε := by unfold δ; linarith [min_le_right (1 : ℝ) ε]
  let c := δ / (4 * (H : ℝ))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.1 (shellSize_inert hc)
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  filter_upwards [eventually_ge_atTop (64 : ℕ), eventually_ge_atTop H,
    hcast.eventually (eventually_ge_atTop A), hlog.eventually (eventually_ge_atTop (2 * (H : ℝ))),
    hlog.eventually (eventually_ge_atTop (3 / δ)), hlog.eventually (eventually_ge_atTop (C / c)),
    hlog.eventually (eventually_ge_atTop (D / c))] with N h64 hNH hNA hL hδL hC hD
  let U := N + N / H
  let w := ((U - N : ℕ) : ℝ)
  obtain ⟨hNU, hU, hw₁, hw₂⟩ := shellSize_width hH hNH (show U = N + N / H from rfl)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hUN : (N : ℝ) ≤ U := by exact_mod_cast hNU.le
  have hT : Real.log U ≤ Real.log N + 1 := by
    have h := Real.log_le_log (hN.trans_le hUN) hU
    rw [Real.log_mul (by norm_num) hN.ne'] at h
    linarith [Real.log_two_lt_d9]
  have hcw : c * U ≤ δ * w := by
    have hbound : (U : ℝ) ≤ 4 * (H : ℝ) * w := by linarith only [hU, hw₂]
    calc
      _ ≤ c * (4 * (H : ℝ) * w) := mul_le_mul_of_nonneg_left hbound hc.le
      _ = δ * w := by
        unfold c
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hL₁ : 1 ≤ Real.log N := by linarith only [hHr, hL]
  have hCl := (shellSize_sw hc hL₁ hC (Nat.cast_nonneg U)).trans hcw
  have hDu := (shellSize_sw hc hL₁ hD (Nat.cast_nonneg U)).trans hcw
  have hi := (hA U (hNA.trans hUN)).trans hcw
  have hn : 0 ≤ shellCount N U := Nat.cast_nonneg _
  have hlow := hlower N U h64 hNU
  have hupp := hupper N U (by omega) hNU
  change 2 * w - C * U / Real.log N ^ (16 : ℝ) - 4 * Real.sqrt U * Real.log U ≤
    shellCount N U * Real.log U at hlow
  change shellCount N U * Real.log N ≤ 2 * w + D * U / Real.log N ^ (16 : ℝ) at hupp
  apply shellSize_finish hHp (show 0 ≤ w from Nat.cast_nonneg _) hn hε hw₁ hw₂ hL hT hδ₁ hδε
  · linarith only [(div_le_iff₀ hδ).1 hδL]
  · linarith only [hlow, hCl, hi]
  · linarith only [hupp, hDu]

end FouvryIwaniec1997.Density
end ShellSizeSection

section ShellGrowthSection
/-! Uniform shell estimates on the middle range of the mesh. -/

open scoped Topology
open Filter

namespace FouvryIwaniec1997.Density

private lemma shellGrowth_log {r : ℝ} (hr : 0 < r) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log X ^ k ≤ (X : ℝ) ^ r := by
  have h : Tendsto (fun X : ℕ => Real.log X ^ k / (X : ℝ) ^ r) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h'.comp tendsto_natCast_atTop_atTop
  have ht := h.const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (ge_mem_nhds zero_lt_one)]
    with X hX he
  change C * (Real.log X ^ k / (X : ℝ) ^ r) ≤ 1 at he
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at he
  exact he

/-- The fixed-width shell and both error budgets hold uniformly in the middle range. -/
theorem eventually_shell_growth {A : ℝ} {H : ℕ} (ha : 100 ≤ A) (hh : 1 ≤ H) :
    ∀ᶠ X : ℕ in atTop, ∀ N U : ℕ, U = N + N / H → N < U → U ≤ 2 * N →
      (X : ℝ) ^ (1 / (2 * A)) ≤ N → (N : ℝ) * (X : ℝ) ^ (1 / (2 * A)) ≤ Real.sqrt X →
      5 ≤ N ∧ U ≤ X / N ∧ (H : ℝ) * Real.log X ≤ A * N ∧
      shellCount N U ≤ 8 * A * N / ((H : ℝ) * Real.log X) ∧
      400 * Real.log X * X / N ≤ (X : ℝ) / (A * H * Real.log X ^ 2) := by
  have hA : 0 < A := by linarith only [ha]
  have hH : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H from hh)
  have hr : 0 < 1 / (2 * A) := by positivity
  have hR := (tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_shellCount_bounds H hh 1 zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hR.eventually (eventually_ge_atTop 5),
    hR.eventually (eventually_ge_atTop (K : ℝ)), shellGrowth_log hr H 1,
    shellGrowth_log hr (400 * A * H) 3] with X hX h5 hk hscale herr
  intro N U hu hNU hU hlo hhi
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hn5 : 5 ≤ N := by exact_mod_cast (show (5 : ℝ) ≤ N from h5.trans hlo)
  have hkn : K ≤ N := by exact_mod_cast (show (K : ℝ) ≤ N from hk.trans hlo)
  have hn : 0 < N := by omega
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast hn
  refine ⟨hn5, ?_, ?_, ?_, ?_⟩
  · have ht : (2 : ℝ) ≤ (X : ℝ) ^ (1 / (2 * A)) := le_trans (by norm_num) h5
    have hus : (U : ℝ) ≤ Real.sqrt X := by
      calc
        _ ≤ 2 * (N : ℝ) := by exact_mod_cast hU
        _ = (N : ℝ) * 2 := mul_comm _ _
        _ ≤ _ := (mul_le_mul_of_nonneg_left ht hn0.le).trans hhi
    have hns : (N : ℝ) ≤ Real.sqrt X :=
      (show (N : ℝ) ≤ U by exact_mod_cast hNU.le).trans hus
    have hp : (U : ℝ) * N ≤ X :=
      (mul_le_mul hus hns hn0.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
    exact (Nat.le_div_iff_mul_le hn).2 (by exact_mod_cast hp)
  · rw [pow_one] at hscale
    exact (hscale.trans hlo).trans (le_mul_of_one_le_left hn0.le (by linarith only [ha]))
  · have hln := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    have hl := Real.log_le_log (by positivity) hlo
    rw [Real.log_rpow hx0, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hl
    rw [hu]
    refine (hK N hkn).2.2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * (N : ℝ) * H by positivity)]
  · rw [div_le_div_iff₀ hn0 (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (herr.trans hlo) hx0.le]

end FouvryIwaniec1997.Density
end ShellGrowthSection

section AvgBoundSection
/-! Relative form of FI97 TypeIIGrhPairAvgMain.pair_sum_avg_bound, using
TypeIIGrhSieveBounds.sieveV_bounds to normalize its additive error. -/

open scoped Classical
open Finset Filter Topology

namespace FouvryIwaniec1997.Density

private lemma avg_exp_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℕ in atTop,
      (1 + ε / 10) * Real.exp (4 / Real.sqrt (y : ℝ)) ≤ 1 + ε / 2 := by
  have h : Tendsto (fun y : ℕ => 4 / Real.sqrt (y : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he := h.rexp.const_mul (1 + ε / 10)
  rw [Real.exp_zero, mul_one] at he
  exact he.eventually (ge_mem_nhds (by linarith : 1 + ε / 10 < 1 + ε / 2))

private lemma avg_error_eventually (C : ℝ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2 * C * (Real.log N ^ (-(1 / 2 : ℝ)) +
      Real.log N ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ)) ≤ ε / 2 * c ^ 2 := by
  have h₁ : Tendsto (fun N : ℕ => Real.log N ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (fun N : ℕ => Real.log N ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  have ht := (h₁.add h₂).const_mul (2 * C)
  rw [add_zero, mul_zero] at ht
  exact ht.eventually (ge_mem_nhds (by positivity : 0 < ε / 2 * c ^ 2))

private lemma avg_pow_bound {N U L : ℝ} (hN : 0 < N) (hNU : N ≤ U) (hU : U ≤ 2 * N)
    (hL : 0 < L) :
    (U / L ^ (9 / 2 : ℝ) + U ^ (3 / 4 : ℝ)) * L ^ 4 ≤
      2 * N * (L ^ (-(1 / 2 : ℝ)) + L ^ 4 / N ^ (1 / 4 : ℝ)) := by
  have hu := hN.trans_le hNU
  have hp : U ^ (3 / 4 : ℝ) ≤ 2 * N / N ^ (1 / 4 : ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < N ^ (1 / 4 : ℝ))).2
    calc
      _ ≤ U ^ (3 / 4 : ℝ) * U ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hNU (by norm_num)) (by positivity)
      _ = U := by rw [← Real.rpow_add hu]; norm_num
      _ ≤ _ := hU
  have hl : L ^ 4 / L ^ (9 / 2 : ℝ) = L ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast L 4, ← Real.rpow_sub hL]; norm_num
  calc
    _ ≤ (2 * N / L ^ (9 / 2 : ℝ) + 2 * N / N ^ (1 / 4 : ℝ)) * L ^ 4 :=
      mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hU (by positivity)) hp)
        (by positivity)
    _ = _ := by rw [← hl]; ring

private lemma avg_sieve_lower {N y : ℕ} {c : ℝ} (hc : 0 < c) (hy : 5 ≤ y) (hyN : y ≤ N)
    (h₁ : c / Real.log y ≤ sieveV1 y) (h₀ : sieveV0 y ≤ 1) :
    c ^ 2 ≤ sieveV1 y ^ 2 / sieveV0 y * Real.log N ^ 2 := by
  have hy' : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hl := Real.log_pos hy'
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < y) (show (y : ℝ) ≤ N by exact_mod_cast hyN)
  have hv : 0 ≤ sieveV1 y := (div_nonneg hc.le hl.le).trans h₁
  have h : c ≤ sieveV1 y * Real.log N :=
    ((div_le_iff₀ hl).mp h₁).trans (mul_le_mul_of_nonneg_left hlog hv)
  calc
    _ ≤ (sieveV1 y * Real.log N) ^ 2 := pow_le_pow_left₀ hc.le h 2
    _ = sieveV1 y ^ 2 * Real.log N ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (sieveV0_pos y)).mpr
      (mul_le_of_le_one_right (sq_nonneg _) h₀)) (sq_nonneg _)

-- Two powers of log come from the shell count and two from the sieve ratio.
private lemma avg_absorb {N U n L C c ε V : ℝ}
    (hN : 0 < N) (hNU : N ≤ U) (hU : U ≤ 2 * N) (hL : 0 < L)
    (hn : 0 ≤ n) (hC : 0 < C) (hε : 0 < ε) (hcount : N ≤ n * L ^ 2)
    (hsieve : c ^ 2 ≤ V * L ^ 2)
    (herr : 2 * C * (L ^ (-(1 / 2 : ℝ)) + L ^ 4 / N ^ (1 / 4 : ℝ)) ≤ ε / 2 * c ^ 2) :
    C * n * (U / L ^ (9 / 2 : ℝ) + U ^ (3 / 4 : ℝ)) ≤ ε / 2 * n ^ 2 * V := by
  apply le_of_mul_le_mul_right _ (pow_pos hL 4)
  calc
    _ = C * n * ((U / L ^ (9 / 2 : ℝ) + U ^ (3 / 4 : ℝ)) * L ^ 4) := by ring
    _ ≤ C * n * (2 * N * (L ^ (-(1 / 2 : ℝ)) + L ^ 4 / N ^ (1 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (avg_pow_bound hN hNU hU hL) (by positivity)
    _ = (2 * C * (L ^ (-(1 / 2 : ℝ)) + L ^ 4 / N ^ (1 / 4 : ℝ))) * (n * N) := by ring
    _ ≤ ε / 2 * c ^ 2 * (n * N) := mul_le_mul_of_nonneg_right herr (by positivity)
    _ ≤ ε / 2 * (V * L ^ 2) * (n * (n * L ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsieve (by positivity))
        (mul_le_mul_of_nonneg_left hcount hn) (by positivity)
        (mul_nonneg (by positivity) ((sq_nonneg c).trans hsieve))
    _ = _ := by ring

private lemma avg_main_le {n A V E ε : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ V) (he : 0 ≤ E)
    (ha : A ≤ (1 + ε / 10) * n) (hexp : (1 + ε / 10) * E ≤ 1 + ε / 2) :
    n * A * V * E ≤ (1 + ε / 2) * n ^ 2 * V := by
  calc
    _ ≤ n * ((1 + ε / 10) * n) * V * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hn) hv) he
    _ = ((1 + ε / 10) * E) * n ^ 2 * V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (sq_nonneg n)) hv

/-- Relative pair average on any shell with the two indicated count estimates. -/
theorem pair_sum_avg_relative (ε : ℝ) (hε : 0 < ε) :
    ∃ Nmin : ℕ, ∀ N U y : ℕ, Nmin ≤ N → Nmin ≤ y → y ≤ N → N < U → U ≤ 2 * N →
      (N : ℝ) ≤ shellCount N U * Real.log N ^ 2 →
      2 * ((U - N : ℕ) : ℝ) / Real.log N ≤ (1 + ε / 10) * shellCount N U →
      (∑ z ∈ oddEvenPrimes N U, ∑ w ∈ (oddEvenPrimes N U).filter
        (fun w => determinantAbs z w ≠ 0), pairMain y z w) ≤
        (1 + ε) * shellCount N U ^ 2 * (sieveV1 y ^ 2 / sieveV0 y) := by
  obtain ⟨C, hC, B, hB, havg⟩ := pair_sum_avg_bound
  obtain ⟨c, hc, hs⟩ := sieveV_bounds
  obtain ⟨T, ht⟩ := eventually_atTop.1 ((avg_exp_eventually hε).and (avg_error_eventually C hε hc))
  refine ⟨max B T, ?_⟩
  intro N U y hN hy hyN hNU hU hcount hgap
  have hy5 : 5 ≤ y := by omega
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn : 0 ≤ shellCount N U := by unfold shellCount; positivity
  have hv := div_nonneg (sq_nonneg (sieveV1 y)) (sieveV0_pos y).le
  obtain ⟨_, hs₁, hs₀, _⟩ := hs y hy5
  have hlower := avg_sieve_lower hc hy5 hyN hs₁ hs₀
  have hmain := avg_main_le hn hv (Real.exp_pos _).le hgap (ht y (by omega)).1
  have herr := avg_absorb (by linarith : (0 : ℝ) < N) (show (N : ℝ) ≤ U by exact_mod_cast hNU.le)
    (show (U : ℝ) ≤ 2 * N by exact_mod_cast hU) (Real.log_pos hN1) hn hC hε hcount hlower
    (ht N (by omega)).2
  have h := havg y N U (by omega) (by omega) hNU hU
  refine le_trans ?_ ((add_le_add hmain herr).trans ?_)
  · simpa only [Finset.sum_filter, pairMain, determinantAbs, Int.natAbs_ne_zero, shellCount] using h
  · exact le_of_eq (by ring)

end FouvryIwaniec1997.Density
end AvgBoundSection

section UniformWindowSection
open Filter Topology Real
namespace FouvryIwaniec1997.Density

structure ShellAux (X N U M : ℕ) (R : ℝ) (y B : ℕ) (δ : ℝ) : Prop where
  hM : 16 ≤ M
  hN : 16 ≤ N
  hnB : B ≤ N
  hyB : B ≤ y
  hyr : (y : ℝ) ≤ R
  hrn : R ≤ (N : ℝ)
  hyn : y ≤ N
  hy : 5 ≤ y
  hcount : 0 < shellCount N U
  hNlog : (N : ℝ) ≤ shellCount N U * log N ^ 2
  hXlog : (N : ℝ) ≤ shellCount N U * log X ^ 2
  hratio : 2 * ((U - N : ℕ) : ℝ) / log N ≤ (1 + δ / 10) * shellCount N U

theorem eventually_shell_aux {ν : ℝ} (hv : 0 < ν) {S H : ℕ} (hs : 5 ≤ S)
    (hh : 1 ≤ H) (B : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (N U M : ℕ), U = N + N / H →
      Window X N U M ((X : ℝ) ^ ν) →
      ShellAux X N U M ((X : ℝ) ^ ν) (innerLevel X ν S) B δ := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (eventually_shellCount_bounds H hh (δ / 10) (by positivity))
  have hs0 : 0 < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (ν / S)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ν / S)).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun X : ℕ => innerLevel X ν S) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  filter_upwards [hy.eventually (eventually_ge_atTop (max (max B N₀) 16)),
    sieveRate hv (show 4 ≤ S by omega) 1 (by norm_num), eventually_ge_atTop 1] with X hY hr hX
  intro N U M heq W
  let R := (X : ℝ) ^ ν
  have hyr : (innerLevel X ν S : ℝ) ≤ R := hr.2.1
  have hR : 1 ≤ R := by exact le_trans (by norm_num) W.hR
  have hRN : R ≤ (N : ℝ) := le_trans (le_self_pow₀ hR (by norm_num : (24 : ℕ) ≠ 0)) W.hN
  have hyn : innerLevel X ν S ≤ N := by exact_mod_cast hyr.trans hRN
  have hn : 16 ≤ N := by omega
  have hm : 16 ≤ M := by
    have hx : (1 : ℝ) ≤ √(X : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hX)
    have h16 : (16 : ℝ) ≤ R := le_trans (by exact_mod_cast (show 16 ≤ innerLevel X ν S by omega)) hyr
    have h : (16 : ℝ) ≤ M := calc
      _ ≤ R := h16
      _ ≤ R ^ 24 := le_self_pow₀ hR (by norm_num)
      _ ≤ √(X : ℝ) * R ^ 24 := le_mul_of_one_le_left (by positivity) hx
      _ ≤ _ := W.hM
    exact_mod_cast h
  have hNX : (N : ℝ) ≤ X := le_trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ M by omega) : (1 : ℝ) ≤ M)) W.hhi
  subst U
  obtain ⟨hc,hav,_⟩ := h₀ N (by omega)
  have hcp : 0 < shellCount N (N + N / H) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (log (N : ℝ)))
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact (not_le_of_gt hpos) (hc.trans this)
  refine ⟨hm,hn,by omega,by omega,hyr,hRN,hyn,by omega,hcp,hc,hc.trans ?_,hav⟩
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < N) hNX
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hn') hlog 2) hcp.le

end FouvryIwaniec1997.Density
end UniformWindowSection

section UniformZeroSection
/-! Adapted from the case 0 estimate in FI97 TypeIIGrhDispersion (term 3),
using TypeIIGrhSieveBounds.siftedBall_card_upper with variable sieve depth.
The sieve factor and the lattice remainder each cost at most 5 / S!. -/


open Filter Real GaussianChen
namespace FouvryIwaniec1997.Density

theorem uniform_zero : UniformMoment ZeroBound := by
  intro ν hν _hνmax S H hS hH
  let δ : ℝ := 5 / (S.factorial : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have he : momentTolerance S = 5 * δ := by unfold momentTolerance; dsimp only [δ]; ring
  obtain ⟨C, hC, hupper⟩ := siftedBall_card_upper
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ν) atTop atTop :=
    (tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_shell_aux hν hS hH 0 hδ,
    sieveRate hν (show 4 ≤ S by omega) C hC0,
    ht.eventually (eventually_moment_slack C δ hδ)] with X haux hrate hslack
  intro N U M hU W
  let y := innerLevel X ν S
  let R := (X : ℝ) ^ ν
  let A := π * (M : ℝ) / 4 * sieveV0 y
  have ha := haux N U M hU W
  have hA : 0 ≤ A := mul_nonneg (by positivity) (sieveV0_pos y).le
  have herr : C * R ^ (6 / 5 : ℝ) * √(M : ℝ) ≤ A * δ := by
    calc
      _ = C * (R ^ (6 / 5 : ℝ) * √(M : ℝ)) := mul_assoc _ _ _
      _ ≤ C * ((M : ℝ) / R ^ 2) := mul_le_mul_of_nonneg_left (singleSqrt W) hC0.le
      _ = C / R ^ 2 * (M : ℝ) := by ring
      _ ≤ δ * (π / 4 * sieveV0 y) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (hslack y ha.hy ha.hyr).1 (by positivity)
      _ = A * δ := by dsimp only [A]; ring
  change ((siftedBall M y).card : ℝ) ≤ A * (1 + momentTolerance S)
  rw [he]
  refine (hupper M y R ha.hM ha.hy ha.hyr).trans ?_
  calc
    _ ≤ A * (1 + δ) + A * δ := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA) herr
      rw [add_assoc]
      exact add_le_add (le_refl _) hrate.2.2.2.1
    _ = A * (1 + 2 * δ) := by ring
    _ ≤ A * (1 + 5 * δ) := mul_le_mul_of_nonneg_left (by linarith only [hδ]) hA

end FouvryIwaniec1997.Density
end UniformZeroSection

section UniformOneSection
/-! Adapted from the first moment in FI97 TypeIIGrhDispersion (lines 1466–1479).
We apply TypeIIGrhSieveBounds.siftedBall_single_z_lower at the variable level
R = X^ν, paying one δ each for the sieve loss and the additive remainder. -/


open Filter Real
namespace FouvryIwaniec1997.Density

private lemma first_lower_budget {m V C R A B ψ η δ : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ V) (hc : 0 ≤ C) (hd : 0 < δ)
    (hpsi : ψ + η ≤ δ) (hrest : A * B ≤ 1000 * m / R ^ 2)
    (hslack : 1000 * C / R ^ 2 ≤ δ * (π / 2 * V)) :
    π / 2 * m * V * (1 - 5 * δ) ≤ π / 2 * m * V * (1 - ψ - η) - C * A * B := by
  have herr : C * A * B ≤ δ * (π / 2 * m * V) := calc
    _ = C * (A * B) := mul_assoc _ _ _
    _ ≤ C * (1000 * m / R ^ 2) := mul_le_mul_of_nonneg_left hrest hc
    _ = 1000 * C / R ^ 2 * m := by ring
    _ ≤ δ * (π / 2 * V) * m := mul_le_mul_of_nonneg_right hslack hm
    _ = _ := by ring
  have hmain := mul_le_mul_of_nonneg_left
    (show 1 - 5 * δ + δ ≤ 1 - ψ - η by linarith only [hd, hpsi])
    (show 0 ≤ π / 2 * m * V by positivity)
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ π / 2 * m * V * (1 - 5 * δ) + δ * (π / 2 * m * V) := add_le_add le_rfl herr
    _ = π / 2 * m * V * (1 - 5 * δ + δ) := by ring
    _ ≤ _ := hmain

theorem uniform_one : UniformMoment OneBound := by
  intro ν hν _ S H hS hH
  obtain ⟨C, hC, hsingle⟩ := siftedBall_single_z_lower
  have hc : 0 < C := zero_lt_one.trans_le hC
  let δ : ℝ := 5 / (S.factorial : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : momentTolerance S = 5 * δ := by unfold momentTolerance δ; ring
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ν) atTop atTop :=
    (tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_shell_aux hν hS hH 0 hd,
    sieveRate hν (show 4 ≤ S by omega) C hc,
    ht.eventually (eventually_moment_slack (1000 * C) δ hd)] with X haux hrate hslack
  intro N U M hU W
  have aux := haux N U M hU W
  let y := innerLevel X ν S
  have hs := (hslack y aux.hy aux.hyr).2.1
  unfold OneBound
  rw [he, show π * (M : ℝ) / 2 = π / 2 * M by ring, mul_right_comm _ (shellCount N U) _]
  apply shell_first_lower
  intro z hz
  refine le_trans ?_ (hsingle M y N U ((X : ℝ) ^ ν) z aux.hM aux.hy aux.hyr aux.hrn hz)
  exact first_lower_budget (Nat.cast_nonneg M) (sieveV1_pos y).le hc.le hd
    hrate.2.2.2.2 (singleRest W hz) hs

end FouvryIwaniec1997.Density
end UniformOneSection

section UniformTwoSection
/-! Adapted from FI97 TypeIIGrhDispersion, parts 1a and 1b. We use the
variable-loss pair sieve of PairNu and take a single ambient threshold
for the determinant strip, the pair remainder and the mean series. -/


open Filter GaussianChen Real
namespace FouvryIwaniec1997.Density

set_option maxHeartbeats 500000 in
theorem uniform_two : UniformMoment TwoBound := by
  intro ν hν hνmax S H hS hH
  let δ : ℝ := 5 / (S.factorial : ℝ)
  have hF : (5 : ℝ) ≤ S.factorial := by
    calc
      _ ≤ (Nat.factorial 5 : ℝ) := by norm_num [Nat.factorial]
      _ ≤ _ := Nat.cast_le.mpr (Nat.factorial_le hS)
  have hF0 : (0 : ℝ) < S.factorial := Nat.cast_pos.mpr (Nat.factorial_pos S)
  have hd : 0 < δ := div_pos (by norm_num) hF0
  have hd1 : δ ≤ 1 := (div_le_iff₀ hF0).mpr (by simpa using hF)
  have he : momentTolerance S = 5 * δ := by unfold momentTolerance δ; ring
  obtain ⟨C, hC, hpair⟩ := siftedBall_pair_upper_nu ν hν hνmax
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨B, havg⟩ := pair_sum_avg_relative δ hd
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ν) atTop atTop :=
    (tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_shell_aux hν hS hH B hd,
    sieveRate hν (show 4 ≤ S by omega) C hC0,
    ht.eventually (eventually_moment_slack (C * 1000000) δ hd)] with X haux hrate hslack
  intro N U M heq W
  let R := (X : ℝ) ^ ν
  let y := innerLevel X ν S
  have a := haux N U M heq W
  have hrem : C * 1000000 / R ^ 2 ≤ δ * (π * sieveV1 y ^ 2 / sieveV0 y) :=
    (hslack y a.hy a.hyr).2.2
  unfold TwoBound
  rw [he]
  refine shell_second_budget (D := pairCut N R) hd.le hd1 ?_
    (havg N U y a.hnB a.hyB a.hyn W.hNU W.hU a.hNlog a.hratio) ?_
  · refine (smallDet_pairMoment_le W y a.hXlog).trans ?_
    have hstrip : 10000 / R ^ 2 ≤ δ * (π * sieveV1 y ^ 2 / sieveV0 y) :=
      le_trans (div_le_div_of_nonneg_right (by linarith only [hC] : (10000 : ℝ) ≤ C * 1000000)
        (sq_nonneg R)) hrem
    calc
      _ = 10000 / R ^ 2 * ((M : ℝ) * shellCount N U ^ 2) := by ring
      _ ≤ δ * (π * sieveV1 y ^ 2 / sieveV0 y) * ((M : ℝ) * shellCount N U ^ 2) :=
        mul_le_mul_of_nonneg_right hstrip (by positivity)
      _ = _ := by ring
  · intro z hz w hw hcut
    have hne : z.re * w.im - z.im * w.re ≠ 0 :=
      Int.natAbs_ne_zero.mp (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hcut))
    have hK : 1 ≤ pairScale R := by
      have hR : 1 ≤ R := le_trans (by norm_num) W.hR
      have hk : (1 : ℝ) ≤ (pairScale R : ℝ) :=
        (one_le_pow₀ hR (n := 12)).trans (Nat.le_ceil _)
      exact_mod_cast hk
    let s := log R / log (y : ℝ)
    let E := sievePhi s + C * log R ^ (-(1 / 10 : ℝ)) * sieveHPlus s
    have hE : E ≤ δ := hrate.2.2.2.1
    have hp : pairMoment M y z w ≤ π * M * pairMain y z w * (1 + E) +
        C * pairRest M R ν z w := by
      simpa only [pairMoment, pairMain, pairRest, determinantAbs, E, s, mul_assoc, add_assoc]
        using hpair M y N U (pairScale R) R z w a.hM a.hy a.hyr a.hrn hK hz hw hne
    refine hp.trans (add_le_add ?_ ?_)
    · have hm := pairMain_nonneg y z w
      calc
        _ ≤ π * M * pairMain y z w * (1 + δ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (by positivity)
        _ = _ := by ring
    · calc
        _ ≤ C * (1000000 * (M : ℝ) / R ^ 2) :=
          mul_le_mul_of_nonneg_left (pairRest_le W hν rfl hz hw hcut) hC0.le
        _ = C * 1000000 / R ^ 2 * M := by ring
        _ ≤ δ * (π * sieveV1 y ^ 2 / sieveV0 y) * M :=
          mul_le_mul_of_nonneg_right hrem (Nat.cast_nonneg M)
        _ = _ := by ring

end FouvryIwaniec1997.Density
end UniformTwoSection

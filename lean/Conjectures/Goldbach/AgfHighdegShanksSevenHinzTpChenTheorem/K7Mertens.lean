import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.PNT
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
and Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2ChenSieveCore
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Chebyshev `kTheta` and `kPi` asymptotics, Mertens reciprocal-norm sum and product bounds,
and Lipschitz Mertens bucketing over primary primes of `𝓞 K7`. -/

open NumberField Finset Filter Topology Set MeasureTheory CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: `kTheta`, `kPsi`, proper prime powers, and `kTheta_error` -/

/-- Chebyshev theta function on primary primes of `𝓞 K7`. -/
def kTheta (X : ℕ) : ℝ :=
  ∑ p ∈ kPrimaryPrimes X, Real.log (CMGold.nrm p : ℝ)

/-- Chebyshev psi function on nonzero ideals of `𝓞 K7`. -/
def kPsi (X : ℕ) : ℝ :=
  ∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I

/-- Prime counting function on primary primes of `𝓞 K7`. -/
def kPi (X : ℕ) : ℕ :=
  (kPrimaryPrimes X).card

lemma kTheta_zero : kTheta 0 = 0 := by
  unfold kTheta
  have h : kPrimaryPrimes 0 = ∅ := by
    ext p
    simp only [mem_kPrimaryPrimes, Finset.notMem_empty, iff_false, not_and]
    intro hp hle
    have h2 := nrm_prime_ge_two hp.2
    omega
  rw [h, Finset.sum_empty]

lemma kTheta_one : kTheta 1 = 0 := by
  unfold kTheta
  have h : kPrimaryPrimes 1 = ∅ := by
    ext p
    simp only [mem_kPrimaryPrimes, Finset.notMem_empty, iff_false, not_and]
    intro hp hle
    have h2 := nrm_prime_ge_two hp.2
    omega
  rw [h, Finset.sum_empty]

lemma kTheta_nonneg (X : ℕ) : 0 ≤ kTheta X := by
  unfold kTheta
  refine Finset.sum_nonneg fun p hp => ?_
  have h2 := nrm_prime_ge_two (mem_kPrimaryPrimes.1 hp).1.2
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ CMGold.nrm p))

lemma kTheta_diff_eq (n : ℕ) (_hn : 1 ≤ n) :
    kTheta n - kTheta (n - 1) =
      (((kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n)).card : ℝ) * Real.log (n : ℝ) := by
  unfold kTheta
  have hsub : kPrimaryPrimes (n - 1) ⊆ kPrimaryPrimes n := by
    intro p hp
    rw [mem_kPrimaryPrimes] at hp ⊢
    exact ⟨hp.1, by omega⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hsdiff : kPrimaryPrimes n \ kPrimaryPrimes (n - 1) =
      (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_kPrimaryPrimes]
    constructor
    · rintro ⟨⟨hp, hle⟩, hnot⟩
      refine ⟨⟨hp, hle⟩, ?_⟩
      by_contra hne
      exact hnot ⟨hp, by omega⟩
    · rintro ⟨⟨hp, hle⟩, heq⟩
      exact ⟨⟨hp, hle⟩, fun ⟨_, hle'⟩ => by omega⟩
  rw [hsdiff]
  calc ∑ p ∈ (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n), Real.log (CMGold.nrm p : ℝ)
      = ∑ _p ∈ (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n), Real.log (n : ℝ) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n)).card : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma kTheta_eq_sum_prime_ideals (X : ℕ) :
    kTheta X = ∑ I ∈ (CMGold.idealBall K7 X).filter Prime, CMGold.vm I := by
  unfold kTheta
  have himg : kPrimaryPrimes X = ((CMGold.idealBall K7 X).filter Prime).image idealRep := by
    ext p
    simp only [mem_kPrimaryPrimes, Finset.mem_image, Finset.mem_filter, CMGold.mem_idealBall]
    constructor
    · rintro ⟨⟨hp_prim, hp_p⟩, hle⟩
      refine ⟨CMGold.spanI p, ⟨⟨mt CMGold.spanI_eq_zero.mp hp_prim.1, ?_⟩,
        CMGold.prime_spanI_iff.mpr hp_p⟩, hp_prim.2⟩
      rwa [CMGold.absNorm_spanI]
    · rintro ⟨I, ⟨⟨hI0, hle⟩, hIp⟩, rfl⟩
      have hp_p : Prime (idealRep I) := by
        rw [← CMGold.prime_spanI_iff, spanI_idealRep]
        exact hIp
      exact ⟨⟨isPrimary_idealRep hI0, hp_p⟩, (nrm_idealRep I).le.trans hle⟩
  rw [himg, Finset.sum_image idealRep_injective.injOn]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [nrm_idealRep, CMGold.vm_prime (Finset.mem_filter.1 hI).2]

lemma kPsi_sub_kTheta_le (X : ℕ) (hX : 2 ≤ X) :
    0 ≤ kPsi X - kTheta X ∧
      kPsi X - kTheta X ≤
        2 * kBallConst * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  rw [kTheta_eq_sum_prime_ideals]
  unfold kPsi
  have hsub : (CMGold.idealBall K7 X).filter Prime ⊆ CMGold.idealBall K7 X :=
    Finset.filter_subset _ _
  have hdiff : (∑ I ∈ CMGold.idealBall K7 X, CMGold.vm I) -
      (∑ I ∈ (CMGold.idealBall K7 X).filter Prime, CMGold.vm I) =
      ∑ I ∈ CMGold.idealBall K7 X \ (CMGold.idealBall K7 X).filter Prime, CMGold.vm I := by
    rw [← Finset.sum_sdiff hsub]
    ring
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun I _ => CMGold.vm_nonneg I, ?_⟩
  let T := (CMGold.idealBall K7 X \ (CMGold.idealBall K7 X).filter Prime).filter
    (fun I => CMGold.vm I ≠ 0)
  have hsumT : ∑ I ∈ CMGold.idealBall K7 X \ (CMGold.idealBall K7 X).filter Prime, CMGold.vm I =
      ∑ I ∈ T, CMGold.vm I := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : CMGold.vm I = 0 <;> simp [h]
  rw [hsumT]
  let P := (CMGold.idealBall K7 (Nat.sqrt X)) ×ˢ Finset.Icc 2 (Nat.log 2 X)
  have hcardT : T.card ≤ P.card := by
    refine Finset.card_le_card_of_surjOn (fun pk : Ideal (𝓞 K7) × ℕ => pk.1 ^ pk.2) ?_
    intro I hI
    obtain ⟨hImem, hvm⟩ := Finset.mem_filter.1 hI
    obtain ⟨hIball, hInotP⟩ := Finset.mem_sdiff.1 hImem
    have hnotPrime : ¬ Prime I := fun hp => hInotP (Finset.mem_filter.2 ⟨hIball, hp⟩)
    have hpp : IsPrimePow I := by
      by_contra h
      exact hvm (by rw [CMGold.vm, dite_eq_right h])
    obtain ⟨Q, k, hQ, hk, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      have hk1 : k ≠ 1 := fun h1 => by subst h1; rw [pow_one] at hnotPrime; exact hnotPrime hQ
      omega
    have hleX : Ideal.absNorm Q ^ k ≤ X := by
      rw [← map_pow]
      exact (CMGold.mem_idealBall.1 hIball).2
    have hQ2 : 2 ≤ Ideal.absNorm Q := CMGold.two_le_absNorm_of_prime hQ
    have hQsq : Ideal.absNorm Q ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt, ← sq]
      exact (Nat.pow_le_pow_right (by omega) hk2).trans hleX
    have hklog : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hQ2 k).trans hleX)
    exact ⟨(Q, k), Finset.mem_product.2 ⟨CMGold.mem_idealBall.2 ⟨hQ.ne_zero, hQsq⟩,
      Finset.mem_Icc.2 ⟨hk2, hklog⟩⟩, rfl⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hPcard : (P.card : ℝ) ≤ 2 * kBallConst * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hkb_pos := kBallConst_pos
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : ((CMGold.idealBall K7 (Nat.sqrt X)).card : ℝ) ≤ kBallConst * Real.sqrt (X : ℝ) := by
      rw [← card_kPrimaryBall]
      have hsqR : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
        exact_mod_cast Nat.sqrt_le X
      exact (card_kPrimaryBall_le (Nat.sqrt X)).trans
        (mul_le_mul_of_nonneg_left hsqR kBallConst_pos.le)
    have h2 : ((Finset.Icc 2 (Nat.log 2 X)).card : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hc : (Finset.Icc 2 (Nat.log 2 X)).card ≤ Nat.log 2 X := by simp
      have hnat := Real.natLog_le_logb X 2
      simp only [Nat.cast_ofNat, Real.logb] at hnat
      have hlog2 := Real.log_two_gt_d9
      have hnat2 : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        hnat.trans ((div_le_iff₀ (by linarith only [hlog2])).mpr (by nlinarith only [hlogX, hlog2]))
      exact le_trans (by exact_mod_cast hc) hnat2
    calc ((CMGold.idealBall K7 (Nat.sqrt X)).card : ℝ) *
          ((Finset.Icc 2 (Nat.log 2 X)).card : ℝ)
        ≤ (kBallConst * Real.sqrt (X : ℝ)) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * kBallConst * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
  calc ∑ I ∈ T, CMGold.vm I
      ≤ ∑ _I ∈ T, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun I hI => ?_
        have hIball := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hI).1).1
        obtain ⟨hI0, hIle⟩ := CMGold.mem_idealBall.1 hIball
        have hInpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast CMGold.absNorm_pos hI0
        exact (CMGold.vm_le_log_absNorm I).trans (Real.log_le_log hInpos (by exact_mod_cast hIle))
    _ = (T.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardT) hlogX
    _ ≤ (2 * kBallConst * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hPcard hlogX
    _ = 2 * kBallConst * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

/-- Prime Ideal Theorem for `K7` in Chebyshev `kTheta` form with arbitrary log-power saving. -/
theorem kTheta_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |kTheta X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C₁, hC₁, hpsi⟩ := shanks_prime_ideal_theorem A hA
  refine extend_log_bound (fun X => kTheta X - (X : ℝ)) A
    (M := C₁ + 2 * kBallConst) (by linarith [kBallConst_pos]) ?_
  have hev : ∀ᶠ X : ℕ in atTop,
      (Real.log (X : ℝ)) ^ (A + 2) ≤ (X : ℝ) ^ (1 / (2 : ℝ)) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (s := 1 / 2) (by norm_num))
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with X hp hX2
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLApos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
  rw [← Real.sqrt_eq_rpow] at hp
  have hsq : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    rw [le_div_iff₀ hLApos]
    have he : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A =
        (Real.log (X : ℝ)) ^ (A + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
      congr 1; push_cast; ring
    calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
        = Real.sqrt (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A) := by ring
      _ = Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) := by rw [he]
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
  obtain ⟨hdiff0, hdiffle⟩ := kPsi_sub_kTheta_le X hX2
  have hdiff_bd : kPsi X - kTheta X ≤ 2 * kBallConst * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc kPsi X - kTheta X
        ≤ 2 * kBallConst * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
          linarith only [hdiffle]
      _ ≤ 2 * kBallConst * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hsq (by linarith [kBallConst_pos])
      _ = 2 * kBallConst * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  have hpsiX : |kPsi X - (X : ℝ)| ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hpsi X hX2
  calc |kTheta X - (X : ℝ)|
      = |(kPsi X - (X : ℝ)) - (kPsi X - kTheta X)| := by ring_nf
    _ ≤ |kPsi X - (X : ℝ)| + |kPsi X - kTheta X| := abs_sub _ _
    _ = |kPsi X - (X : ℝ)| + (kPsi X - kTheta X) := by rw [abs_of_nonneg hdiff0]
    _ ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          2 * kBallConst * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
        (add_le_add hpsiX hdiff_bd)
    _ = (C₁ + 2 * kBallConst) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-! ### Part 2: Abel summation, `kPi_asymp`, and Mertens estimates on `kPrimeAnnulus` -/

lemma abel_sum_diff (S φ : ℕ → ℝ) {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (S n - S (n - 1)) * φ n =
      S b * φ b - S (a - 1) * φ a +
        ∑ n ∈ Finset.Ico a b, S n * (φ n - φ (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp; ring
  | succ k _hk ih =>
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_kPrimeAnnulus_eq_stieltjes (w z : ℕ) (hw : 2 ≤ w) (_hwz : w ≤ z) (f : ℕ → ℝ) :
    ∑ p ∈ kPrimeAnnulus w z, f (CMGold.nrm p) =
      ∑ n ∈ Finset.Ico w z, (kTheta n - kTheta (n - 1)) * (f n / Real.log (n : ℝ)) := by
  unfold kPrimeAnnulus
  have hpart : ∑ p ∈ (kPrimaryPrimes (z - 1)).filter (fun p => w ≤ CMGold.nrm p), f (CMGold.nrm p) =
      ∑ n ∈ Finset.Ico w z,
        ∑ p ∈ ((kPrimaryPrimes (z - 1)).filter (fun p => w ≤ CMGold.nrm p)).filter
          (fun p => CMGold.nrm p = n), f (CMGold.nrm p) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
    have h1 := (Finset.mem_filter.1 hp).1
    have h2 := (Finset.mem_filter.1 hp).2
    have hle := (mem_kPrimaryPrimes.1 h1).2
    exact Finset.mem_Ico.2 ⟨h2, by omega⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnw : w ≤ n := (Finset.mem_Ico.1 hn).1
  have hnz : n < z := (Finset.mem_Ico.1 hn).2
  have hn2 : 2 ≤ n := le_trans hw hnw
  have hlogpos : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hfilt : ((kPrimaryPrimes (z - 1)).filter (fun p => w ≤ CMGold.nrm p)).filter
      (fun p => CMGold.nrm p = n) = (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n) := by
    ext p
    simp only [Finset.mem_filter, mem_kPrimaryPrimes]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, _⟩, heq⟩; exact ⟨⟨hp, by omega⟩, heq⟩
    · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨⟨⟨hp, by omega⟩, by omega⟩, heq⟩
  rw [hfilt, kTheta_diff_eq n (by omega)]
  calc ∑ p ∈ (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n), f (CMGold.nrm p)
      = ∑ _p ∈ (kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n), f n :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n)).card : ℝ) * f n := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((kPrimaryPrimes n).filter (fun p => CMGold.nrm p = n)).card : ℝ) * Real.log (n : ℝ) *
          (f n / Real.log (n : ℝ)) := by field_simp [hlogpos]

/-- Prime Number Theorem for `kPi X = (kPrimaryPrimes X).card`. -/
theorem kPi_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      |(kPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hth⟩ := kTheta_error 2 (by norm_num)
  have hth_lin : ∀ n : ℕ, 2 ≤ n → kTheta n ≤ (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) := by
    intro n hn
    have h := (abs_le.1 (hth n hn)).2
    rw [Real.rpow_two] at h
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogn : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hdiv : C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ C₀ * (n : ℝ) / (Real.log 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hlog2.le hlogn 2)
    have hrew : (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) =
        (n : ℝ) + C₀ * (n : ℝ) / (Real.log 2) ^ 2 := by ring
    linarith only [h, hdiv, hrew]
  let K := 1 + C₀ / (Real.log 2) ^ 2
  have hK : 0 < K := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    dsimp [K]; positivity
  have hlogdiff : ∀ n : ℕ, 2 ≤ n →
      0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ∧
      1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
        1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ n + 1))
    have hln1pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln hln1
    have hsub : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hln.ne', hln1pos.ne']
    rw [hsub]
    refine ⟨div_nonneg (by linarith only [hln1]) (by positivity), ?_⟩
    have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by exact_mod_cast (by omega : n + 1 ≠ 0)) hn0.ne']
      have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1pos hn0)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn0.ne']; ring
      linarith only [h1, h2]
    calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
        ≤ (1 / (n : ℝ)) / (Real.log (n : ℝ) * Real.log (n : ℝ)) :=
          div_le_div₀ (by positivity) hdiff (by positivity)
            (mul_le_mul_of_nonneg_left hln1 hln.le)
      _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
  have hev : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (s := 1 / 2) (by norm_num))
    filter_upwards [h] with X hX
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hX
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let C₁ : ℝ := C₀ / Real.log 3 + 4 * K + K / (Real.log 2) ^ 2
  have hC₁ : 0 < C₁ := by
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    dsimp [C₁]; positivity
  let S := Finset.Ico 3 (max N₀ 9)
  let C₂ := ∑ X ∈ S, |(kPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| *
      (Real.log (X : ℝ)) ^ 2 / (X : ℝ)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun X hX => by
    have hX3 : 3 ≤ X := (Finset.mem_Ico.1 hX).1
    have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  refine ⟨C₁ + C₂, by linarith only [hC₁, hC₂], fun X hX3 => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : max N₀ 9 ≤ X
  · have hX9 : 9 ≤ X := le_trans (le_max_right _ _) hbig
    have hpi_eq : (kPi X : ℝ) = ∑ p ∈ kPrimeAnnulus 2 (X + 1), (1 : ℝ) := by
      unfold kPi kPrimeAnnulus
      have hfilt : (kPrimaryPrimes (X + 1 - 1)).filter (fun p => 2 ≤ CMGold.nrm p) =
          kPrimaryPrimes X := by
        simp only [Nat.add_sub_cancel]
        exact Finset.filter_true_of_mem fun p hp =>
          nrm_prime_ge_two (mem_kPrimaryPrimes.1 hp).1.2
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpi_eq, sum_kPrimeAnnulus_eq_stieltjes 2 (X + 1) le_rfl (by omega) (fun _ => 1)]
    have hIco_eq : Finset.Ico 2 (X + 1) = Finset.Icc 2 X := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco_eq]
    have habel := abel_sum_diff kTheta (fun n => 1 / Real.log (n : ℝ)) (a := 2) (b := X)
      (by omega) (by omega)
    rw [habel, show (2 : ℕ) - 1 = 1 by rfl, kTheta_one, zero_mul, sub_zero]
    have hrem_nonneg : 0 ≤ ∑ n ∈ Finset.Ico 2 X,
        kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun n hn =>
        mul_nonneg (kTheta_nonneg n) (hlogdiff n (Finset.mem_Ico.1 hn).1).1
    let m := Nat.sqrt X + 1
    have hm2 : 2 ≤ m := by
      dsimp [m]; have : 1 ≤ Nat.sqrt X := Nat.sqrt_pos.2 (by omega); omega
    have hsplit : Finset.Ico 2 X = Finset.Ico 2 m ∪ Finset.Ico m X := by
      have hmle : m ≤ X := by
        dsimp [m]
        have h1 := Nat.sqrt_le X
        by_contra hgt
        push Not at hgt
        have : X ≤ Nat.sqrt X := by omega
        nlinarith only [h1, hX9, this]
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 2 m) (Finset.Ico m X) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := (Finset.mem_Ico.1 h1).2
      have := (Finset.mem_Ico.1 h2).1
      omega
    have hrem_le : ∑ n ∈ Finset.Ico 2 X,
        kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [hsplit, Finset.sum_union hdisj]
      have hterm : ∀ n : ℕ, 2 ≤ n →
          kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          K / (Real.log (n : ℝ)) ^ 2 := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        calc kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ (K * (n : ℝ)) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) :=
              mul_le_mul (hth_lin n hn) (hlogdiff n hn).2 (hlogdiff n hn).1 (by positivity)
          _ = K / (Real.log (n : ℝ)) ^ 2 := by field_simp [hn0.ne']
      have h1 : ∑ n ∈ Finset.Ico 2 m,
          kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          (K / (Real.log 2) ^ 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hsqrtX : (Real.log (X : ℝ)) ^ 2 ≤ Real.sqrt (X : ℝ) :=
          hN₀ X (le_trans (le_max_left _ _) hbig)
        have hmcard : ((Finset.Ico 2 m).card : ℝ) ≤ Real.sqrt (X : ℝ) := by
          have hc : (Finset.Ico 2 m).card ≤ Nat.sqrt X := by
            simp only [Nat.card_Ico]; dsimp [m]; omega
          calc ((Finset.Ico 2 m).card : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hc
            _ ≤ Real.sqrt (X : ℝ) := by
                rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le, sq]
                exact_mod_cast Nat.sqrt_le X
        calc ∑ n ∈ Finset.Ico 2 m,
              kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ ∑ _n ∈ Finset.Ico 2 m, (K / (Real.log 2) ^ 2) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 := (Finset.mem_Ico.1 hn).1
              exact (hterm n hn2).trans (div_le_div_of_nonneg_left hK.le (by positivity)
                (pow_le_pow_left₀ hlog2.le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)) 2))
          _ = ((Finset.Ico 2 m).card : ℝ) * (K / (Real.log 2) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.sqrt (X : ℝ) * (K / (Real.log 2) ^ 2) :=
              mul_le_mul_of_nonneg_right hmcard (by positivity)
          _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) * (K / (Real.log 2) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [le_div_iff₀ (by positivity)]
              calc Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
                  ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrtX (Real.sqrt_nonneg _)
                _ = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          _ = (K / (Real.log 2) ^ 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      have h2 : ∑ n ∈ Finset.Ico m X,
          kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have hsqrt_le : ∀ n ∈ Finset.Ico m X, Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          intro n hn
          have hnm : m ≤ n := (Finset.mem_Ico.1 hn).1
          have hsqX : X < n ^ 2 := by
            have := Nat.lt_succ_sqrt X
            dsimp [m] at hnm
            nlinarith only [hnm, this]
          have hlogsq : Real.log (X : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
            Real.log_le_log hXpos (by exact_mod_cast hsqX.le)
          rw [Real.log_pow] at hlogsq
          push_cast at hlogsq
          linarith only [hlogsq]
        have hmcard : ((Finset.Ico m X).card : ℝ) ≤ (X : ℝ) := by
          have : (Finset.Ico m X).card ≤ X := by simp only [Nat.card_Ico]; omega
          exact_mod_cast this
        calc ∑ n ∈ Finset.Ico m X,
              kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
            ≤ ∑ _n ∈ Finset.Ico m X, (4 * K / (Real.log (X : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn2 : 2 ≤ n := le_trans hm2 (Finset.mem_Ico.1 hn).1
              have hln := hsqrt_le n hn
              refine (hterm n hn2).trans ?_
              have hsq : (Real.log (X : ℝ) / 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hln 2
              calc K / (Real.log (n : ℝ)) ^ 2
                  ≤ K / (Real.log (X : ℝ) / 2) ^ 2 :=
                    div_le_div_of_nonneg_left hK.le (by positivity) hsq
                _ = 4 * K / (Real.log (X : ℝ)) ^ 2 := by ring
          _ = ((Finset.Ico m X).card : ℝ) * (4 * K / (Real.log (X : ℝ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X : ℝ) * (4 * K / (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hmcard (by positivity)
          _ = 4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      have hadd := add_le_add h1 h2
      have hrew : K / (Real.log 2) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          4 * K * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
          (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [hadd, hrew]
    have hthX := hth X (by omega)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog3X : Real.log (3 : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX3)
    have hmain : |kTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| ≤
        (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hrew : kTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ) =
          (kTheta X - (X : ℝ)) / Real.log (X : ℝ) := by ring
      rw [hrew, abs_div, abs_of_pos hLX]
      calc |kTheta X - (X : ℝ)| / Real.log (X : ℝ)
          ≤ (C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) / Real.log (X : ℝ) :=
            div_le_div_of_nonneg_right (by simpa only [Real.rpow_two] using hthX) hLX.le
        _ = (C₀ / Real.log (X : ℝ)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
        _ ≤ (C₀ / Real.log 3) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC₀.le hlog3 hlog3X)
              (by positivity)
        _ = (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    have htot : |kTheta X * (1 / Real.log (X : ℝ)) +
        (∑ n ∈ Finset.Ico 2 X, kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
        (X : ℝ) / Real.log (X : ℝ)| ≤
        C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hrew : kTheta X * (1 / Real.log (X : ℝ)) +
          (∑ n ∈ Finset.Ico 2 X, kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
          (X : ℝ) / Real.log (X : ℝ) =
          (kTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)) +
          (∑ n ∈ Finset.Ico 2 X, kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
        ring
      rw [hrew]
      calc _ ≤ |kTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| +
              |∑ n ∈ Finset.Ico 2 X,
                kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
            abs_add_le _ _
        _ = |kTheta X * (1 / Real.log (X : ℝ)) - (X : ℝ) / Real.log (X : ℝ)| +
              ∑ n ∈ Finset.Ico 2 X,
                kTheta n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_of_nonneg hrem_nonneg]
        _ ≤ (C₀ / Real.log 3) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
              (K / (Real.log 2) ^ 2 + 4 * K) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
            (add_le_add hmain hrem_le)
        _ = C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by dsimp [C₁]; ring
    exact htot.trans (div_le_div_of_nonneg_right (by nlinarith only [hC₂, hXpos]) (by positivity))
  · have hmem : X ∈ S := Finset.mem_Ico.2 ⟨hX3, by omega⟩
    have hle : |(kPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| *
        (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ≤ C₂ :=
      Finset.single_le_sum (f := fun Y : ℕ =>
          |(kPi Y : ℝ) - (Y : ℝ) / Real.log (Y : ℝ)| * (Real.log (Y : ℝ)) ^ 2 / (Y : ℝ))
        (fun Y hY => by
          have hY3 : 3 ≤ Y := (Finset.mem_Ico.1 hY).1
          have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
          positivity) hmem
    have hle' : |(kPi X : ℝ) - (X : ℝ) / Real.log (X : ℝ)| ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hXpos).1 hle
      linarith only [this]
    exact hle'.trans (div_le_div_of_nonneg_right (by nlinarith only [hC₁, hXpos]) (by positivity))

private lemma mertens_step (n : ℕ) (hn : 2 ≤ n) :
    let φ : ℕ → ℝ := fun k => 1 / ((k : ℝ) * Real.log (k : ℝ))
    0 ≤ φ n - φ (n + 1) ∧
    |1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
      φ n - φ (n + 1) ∧
    (n : ℝ) * (φ n - φ (n + 1)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ∧
    ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1)) ≤
      (3 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  dsimp only
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn0 (by exact_mod_cast (by omega : n ≤ n + 1))
  have hln1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln hln_le
  have hln1_le2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n + 1 ≤ n ^ 2 := by nlinarith only [hn]
      exact_mod_cast this
    calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1 hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hdiff_up : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1.ne' hn0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn0.ne']; ring
    linarith only [h1, h2]
  have hdiff_lo : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    rw [← Real.log_div hn1.ne' hn0.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn0)
    have h2 : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hn0.ne', hn1.ne']; ring
    linarith only [h1, h2]
  have hφ_nonneg : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) -
      1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast (by omega : n ≤ n + 1)) hln_le hln.le hn1.le
    have hinv := one_div_le_one_div_of_le (by positivity) hle
    linarith only [hinv]
  have hloglog : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) =
      Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) :=
    (Real.log_div hln1.ne' hln.ne').symm
  have hll_up : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [hloglog]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hln1 hln)
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hln.ne']
    calc Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))
        ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
          linarith only [h1, h2]
      _ ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) := div_le_div_of_nonneg_right hdiff_up hln.le
      _ = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have hll_lo : 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
    rw [hloglog]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hln1 hln)
    have h2 : 1 - (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ))⁻¹ =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hln.ne', hln1.ne']
    calc 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
        = (1 / ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by ring
      _ ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hdiff_lo hln1.le
      _ ≤ Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) := by
          linarith only [h1, h2]
  have hmid_up : 1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
      1 / ((n : ℝ) * Real.log (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ n + 1)) hln.le)
  have hmid_lo : 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
      1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hln_le hn1.le)
  have habs_mid : |1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
      1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
    rw [abs_le]
    constructor <;> linarith only [hll_up, hll_lo, hmid_up, hmid_lo]
  have hid : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) -
      1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) =
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hn0.ne', hn1.ne', hln.ne', hln1.ne']
    ring
  have hinv_diff_lo : 1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have heq : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hln.ne', hln1.ne']
    rw [heq]
    calc 1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)
        = 2 * ((1 / ((n + 1 : ℕ) : ℝ)) / (Real.log (n : ℝ) * (2 * Real.log (n : ℝ)))) := by ring
      _ ≤ 2 * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div₀ (by positivity) hdiff_lo (by positivity)
            (mul_le_mul_of_nonneg_left hln1_le2 hln.le)
  have herr_step : ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
        (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (3 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hdecomp : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) =
        1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) +
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      linarith only [hid]
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hln hln_le; linarith only [this]
    have hratio : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn1).2 (by exact_mod_cast (by omega : n ≤ n + 1))
    have hpart1 : (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
        (2 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      calc (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)))
          = (1 / Real.log (n : ℝ)) * (1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2)) := by ring
        _ ≤ (1 / Real.log (n : ℝ)) *
              (2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_diff_lo (by positivity)
        _ = (2 / Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
    have hratio_log : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ) ≤ 1 := by
      rw [div_le_one hln]
      by_cases hn2 : n = 2
      · subst hn2
        simp only [Nat.cast_ofNat]
        have h2 : (2 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 2 / 3 := by norm_num
        rw [h2]; linarith only [Real.log_two_gt_d9]
      · have hn3 : 3 ≤ n := by omega
        have hlog3 : 1 ≤ Real.log (3 : ℝ) := by
          have h := Real.exp_one_lt_d9
          have h3 : Real.exp 1 ≤ (3 : ℝ) := by linarith only [h]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (3 : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
        have hlogn : 1 ≤ Real.log (n : ℝ) :=
          hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
        linarith only [hratio, hlogn]
    have hpart2' : (1 / (Real.log (n : ℝ)) ^ 2) *
          (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
        (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have hprod : (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          1 / Real.log (n : ℝ) := by
        calc (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))
            = (1 / Real.log (n : ℝ)) *
                (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ)) := by ring
          _ ≤ (1 / Real.log (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hratio_log (by positivity)
          _ = 1 / Real.log (n : ℝ) := mul_one _
      calc (1 / (Real.log (n : ℝ)) ^ 2) *
            (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
          = ((1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ))) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (1 / Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod hdiff_nn
    calc ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) *
            (1 / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
        = (1 / (Real.log (n : ℝ)) ^ 2) * ((n : ℝ) *
            (1 / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))) := by ring
      _ = (1 / (Real.log (n : ℝ)) ^ 2) * (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) +
          (1 / (Real.log (n : ℝ)) ^ 2) * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
          rw [hdecomp]; ring
      _ ≤ (2 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
          (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
          (add_le_add hpart1 hpart2')
      _ = (3 / Real.log (n : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
  exact ⟨hφ_nonneg, habs_mid, hid, herr_step⟩

/-- Telescoping Mertens sum estimate on `[w, z)` over primary primes of `𝓞 K7`. -/
theorem kMertens_sum_inv_error :
    ∃ C : ℝ, 0 < C ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      |(∑ p ∈ kPrimeAnnulus w z, (1 : ℝ) / (CMGold.nrm p : ℝ)) -
          Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))| ≤ C / Real.log (w : ℝ) := by
  obtain ⟨C₀, hC₀, hth⟩ := kTheta_error 2 (by norm_num)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9]
  have htelesc : ∀ (g : ℕ → ℝ) (a b : ℕ), a ≤ b →
      ∑ n ∈ Finset.Ico a b, (g n - g (n + 1)) = g a - g b := by
    intro g a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k _hk ih =>
      have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih]; ring
  let C := 8 + 10 * C₀ / Real.log 2
  refine ⟨C, by dsimp [C]; positivity, fun w z hw hwz => ?_⟩
  have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlw2 : Real.log (2 : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  by_cases heq : w = z
  · subst heq
    have hemp : kPrimeAnnulus w w = ∅ := by
      ext p
      simp only [mem_kPrimeAnnulus, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; omega
    rw [hemp, Finset.sum_empty, div_self hlw.ne', Real.log_one, sub_zero, abs_zero]
    positivity
  have hlt : w < z := lt_of_le_of_ne hwz heq
  have hwz1 : w ≤ z - 1 := by omega
  rw [sum_kPrimeAnnulus_eq_stieltjes w z hw hwz (fun n => 1 / (n : ℝ))]
  have hIco_eq : Finset.Ico w z = Finset.Icc w (z - 1) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq]
  have hrew_st : ∑ n ∈ Finset.Icc w (z - 1),
        (kTheta n - kTheta (n - 1)) * (1 / (n : ℝ) / Real.log (n : ℝ)) =
      ∑ n ∈ Finset.Icc w (z - 1),
        (kTheta n - kTheta (n - 1)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) :=
    Finset.sum_congr rfl fun n _ => by ring
  rw [hrew_st]
  let φ : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have habel := abel_sum_diff kTheta φ (a := w) (b := z - 1) (by omega) hwz1
  change ∑ n ∈ Finset.Icc w (z - 1), (kTheta n - kTheta (n - 1)) * φ n = _ at habel
  rw [habel]
  have htel_ll : ∑ n ∈ Finset.Ico w (z - 1),
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)) := by
    have h := htelesc (fun n => -Real.log (Real.log (n : ℝ))) w (z - 1) hwz1
    have h2 : ∑ n ∈ Finset.Ico w (z - 1),
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        ∑ n ∈ Finset.Ico w (z - 1),
          (-Real.log (Real.log (n : ℝ)) - -Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, h]; ring
  have hsum_err : |(∑ n ∈ Finset.Ico w (z - 1), kTheta n * (φ n - φ (n + 1))) -
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))| ≤
      (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    rw [← htel_ll, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Ico w (z - 1),
            (kTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
        ≤ ∑ n ∈ Finset.Ico w (z - 1),
            |kTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico w (z - 1),
            ((φ n - φ (n + 1)) +
             (1 + 3 * C₀ / Real.log (w : ℝ)) *
               (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnw : w ≤ n := (Finset.mem_Ico.1 hn).1
          have hn2 : 2 ≤ n := le_trans hw hnw
          obtain ⟨hφnn, hmid, hid, herr⟩ := mertens_step n hn2
          have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hlnw : Real.log (w : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hnw)
          have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
              (by exact_mod_cast (by omega : n ≤ n + 1))
          have hinv_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            have := one_div_le_one_div_of_le hln hln_le; linarith only [this]
          have hratio : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast (by omega : 0 < n + 1))).2
              (by exact_mod_cast (by omega : n ≤ n + 1))
          have hthn := hth n hn2
          rw [Real.rpow_two] at hthn
          have hsplit_n : kTheta n * (φ n - φ (n + 1)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
              (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
                (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
              ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
              (kTheta n - (n : ℝ)) * (φ n - φ (n + 1)) := by
            dsimp [φ] at hid ⊢
            linarith only [hid]
          rw [hsplit_n]
          have ht1 : |((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
              1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg (by positivity) hinv_nn)]
            exact mul_le_of_le_one_left hinv_nn hratio
          have ht2 : |(kTheta n - (n : ℝ)) * (φ n - φ (n + 1))| ≤
              (3 * C₀ / Real.log (w : ℝ)) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_mul, abs_of_nonneg hφnn]
            calc |kTheta n - (n : ℝ)| * (φ n - φ (n + 1))
                ≤ (C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1)) :=
                  mul_le_mul_of_nonneg_right hthn hφnn
              _ = C₀ * (((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (φ n - φ (n + 1))) := by ring
              _ ≤ C₀ * ((3 / Real.log (n : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left herr hC₀.le
              _ = (3 * C₀ / Real.log (n : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
              _ ≤ (3 * C₀ / Real.log (w : ℝ)) *
                    (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (by positivity) hlw hlnw) hinv_nn
          have ha1 := abs_add_le
            ((1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
             ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
            ((kTheta n - (n : ℝ)) * (φ n - φ (n + 1)))
          have ha2 := abs_add_le
            (1 / (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))
            (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
          have hcomb : (φ n - φ (n + 1)) +
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
                (3 * C₀ / Real.log (w : ℝ)) *
                  (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              (φ n - φ (n + 1)) +
                (1 + 3 * C₀ / Real.log (w : ℝ)) *
                  (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by ring
          linarith only [ha1, ha2, hmid, ht1, ht2, hcomb]
      _ = (∑ n ∈ Finset.Ico w (z - 1), (φ n - φ (n + 1))) +
            (1 + 3 * C₀ / Real.log (w : ℝ)) *
              ∑ n ∈ Finset.Ico w (z - 1),
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (φ w - φ (z - 1)) +
            (1 + 3 * C₀ / Real.log (w : ℝ)) *
              (1 / Real.log (w : ℝ) - 1 / Real.log ((z - 1 : ℕ) : ℝ)) := by
          rw [htelesc φ w (z - 1) hwz1,
              htelesc (fun n => 1 / Real.log (n : ℝ)) w (z - 1) hwz1]
      _ ≤ 1 / Real.log (w : ℝ) + (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) := by
          have hφz : 0 ≤ φ (z - 1) := by
            dsimp [φ]
            have : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
            positivity
          have hφw : φ w ≤ 1 / Real.log (w : ℝ) := by
            dsimp [φ]
            exact one_div_le_one_div_of_le hlw
              (le_mul_of_one_le_left hlw.le (by exact_mod_cast (by omega : 1 ≤ w)))
          have hlz : 0 ≤ 1 / Real.log ((z - 1 : ℕ) : ℝ) := by
            have : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
            positivity
          have h2 : (1 + 3 * C₀ / Real.log (w : ℝ)) *
                (1 / Real.log (w : ℝ) - 1 / Real.log ((z - 1 : ℕ) : ℝ)) ≤
              (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hlz]) (by positivity)
          linarith only [hφz, hφw, h2]
      _ ≤ (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
          have h1 : 3 * C₀ / Real.log (w : ℝ) ≤ 3 * C₀ / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2 hlw2
          have h2 : 3 * C₀ / Real.log 2 ≤ 6 * C₀ / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith only [hC₀]) hlog2.le
          have h3 : (1 + 3 * C₀ / Real.log (w : ℝ)) * (1 / Real.log (w : ℝ)) ≤
              (1 + 6 * C₀ / Real.log 2) * (1 / Real.log (w : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
          have hrew : 1 / Real.log (w : ℝ) + (1 + 6 * C₀ / Real.log 2) * (1 / Real.log (w : ℝ)) =
              (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) := by ring
          linarith only [h3, hrew]
  have hth_lin : ∀ n : ℕ, 1 ≤ n → kTheta n ≤ (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1; rw [kTheta_one]; positivity
    · have hn2 : 2 ≤ n := by omega
      have h := (abs_le.1 (hth n hn2)).2
      rw [Real.rpow_two] at h
      have hln : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hdiv : C₀ * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ C₀ * (n : ℝ) / (Real.log 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hlog2.le hln 2)
      have hrew : (1 + C₀ / (Real.log 2) ^ 2) * (n : ℝ) =
          (n : ℝ) + C₀ * (n : ℝ) / (Real.log 2) ^ 2 := by ring
      linarith only [h, hdiv, hrew]
  have hbd1 : |kTheta (z - 1) * φ (z - 1)| ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    have hz1pos : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hlz1 : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
    have hlwz1 : Real.log (w : ℝ) ≤ Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwz1)
    have hnn : 0 ≤ kTheta (z - 1) * φ (z - 1) := by
      dsimp [φ]; exact mul_nonneg (kTheta_nonneg _) (by positivity)
    rw [abs_of_nonneg hnn]
    have h1 : kTheta (z - 1) * φ (z - 1) ≤
        (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := by
      dsimp [φ]
      calc kTheta (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) * Real.log ((z - 1 : ℕ) : ℝ)))
          ≤ ((1 + C₀ / (Real.log 2) ^ 2) * ((z - 1 : ℕ) : ℝ)) *
              (1 / (((z - 1 : ℕ) : ℝ) * Real.log ((z - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (hth_lin (z - 1) (by omega)) (by positivity)
        _ = (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := by field_simp [hz1pos.ne']
    have h2 : C₀ / (Real.log 2) ^ 2 ≤ 2 * C₀ / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      nlinarith only [hC₀, hlog2, hlog2_gt, mul_pos hC₀ hlog2]
    calc kTheta (z - 1) * φ (z - 1)
        ≤ (1 + C₀ / (Real.log 2) ^ 2) / Real.log ((z - 1 : ℕ) : ℝ) := h1
      _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log ((z - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [h2]) hlz1.le
      _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlw hlwz1
  have hbd2 : |kTheta (w - 1) * φ w| ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) := by
    have hwpos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    have hnn : 0 ≤ kTheta (w - 1) * φ w := by
      dsimp [φ]; exact mul_nonneg (kTheta_nonneg _) (by positivity)
    rw [abs_of_nonneg hnn]
    have h1 : kTheta (w - 1) * φ w ≤ (1 + C₀ / (Real.log 2) ^ 2) / Real.log (w : ℝ) := by
      dsimp [φ]
      have hle_w : ((w - 1 : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : w - 1 ≤ w)
      calc kTheta (w - 1) * (1 / ((w : ℝ) * Real.log (w : ℝ)))
          ≤ ((1 + C₀ / (Real.log 2) ^ 2) * ((w - 1 : ℕ) : ℝ)) *
              (1 / ((w : ℝ) * Real.log (w : ℝ))) :=
            mul_le_mul_of_nonneg_right (hth_lin (w - 1) (by omega)) (by positivity)
        _ ≤ ((1 + C₀ / (Real.log 2) ^ 2) * (w : ℝ)) * (1 / ((w : ℝ) * Real.log (w : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle_w (by positivity)) (by positivity)
        _ = (1 + C₀ / (Real.log 2) ^ 2) / Real.log (w : ℝ) := by field_simp [hwpos.ne']
    have h2 : C₀ / (Real.log 2) ^ 2 ≤ 2 * C₀ / Real.log 2 := by
      rw [div_le_div_iff₀ (by positivity) hlog2]
      nlinarith only [hC₀, hlog2, hlog2_gt, mul_pos hC₀ hlog2]
    exact h1.trans (div_le_div_of_nonneg_right (by linarith only [h2]) hlw.le)
  have hbd3 : |Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ))| ≤
      1 / Real.log (w : ℝ) := by
    have hz1pos : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hlz1 : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < z - 1))
    have hlz : Real.log ((z - 1 : ℕ) : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hz1pos (by exact_mod_cast (by omega : z - 1 ≤ z))
    have hlz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hlz1 hlz
    have hlwz1 : Real.log (w : ℝ) ≤ Real.log ((z - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwz1)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hlz1 hlz)),
      ← Real.log_div hlz_pos.ne' hlz1.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlz_pos hlz1)
    have h2 : Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ) - 1 =
        (Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) := by
      field_simp [hlz1.ne']
    have h3 : Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ) ≤ 1 / ((z - 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hzpos.ne' hz1pos.ne']
      have ha := Real.log_le_sub_one_of_pos (div_pos hzpos hz1pos)
      have hb : (z : ℝ) / ((z - 1 : ℕ) : ℝ) - 1 = 1 / ((z - 1 : ℕ) : ℝ) := by
        have hcast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z)]; simp
        rw [hcast]; field_simp [show (z : ℝ) - 1 ≠ 0 by linarith only [hz1pos, hcast]]; ring
      linarith only [ha, hb]
    calc Real.log (Real.log (z : ℝ) / Real.log ((z - 1 : ℕ) : ℝ))
        ≤ (Real.log (z : ℝ) - Real.log ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) := by
          linarith only [h1, h2]
      _ ≤ (1 / ((z - 1 : ℕ) : ℝ)) / Real.log ((z - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h3 hlz1.le
      _ ≤ 1 / Real.log ((z - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ z - 1)) hz1pos.le) hlz1.le
      _ ≤ 1 / Real.log (w : ℝ) := one_div_le_one_div_of_le hlw hlwz1
  have hlog_div : Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) =
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ)) :=
    Real.log_div (Real.log_pos (by exact_mod_cast (by omega : 1 < z))).ne' hlw.ne'
  rw [hlog_div]
  have hrew : kTheta (z - 1) * φ (z - 1) - kTheta (w - 1) * φ w +
      (∑ n ∈ Finset.Ico w (z - 1), kTheta n * (φ n - φ (n + 1))) -
      (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (w : ℝ))) =
      kTheta (z - 1) * φ (z - 1) - kTheta (w - 1) * φ w +
      ((∑ n ∈ Finset.Ico w (z - 1), kTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))) +
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ))) := by ring
  rw [hrew]
  have h1 := abs_add_le
    (kTheta (z - 1) * φ (z - 1) - kTheta (w - 1) * φ w +
      ((∑ n ∈ Finset.Ico w (z - 1), kTheta n * (φ n - φ (n + 1))) -
        (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ)))))
    (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (z : ℝ)))
  have h2 := abs_add_le
    (kTheta (z - 1) * φ (z - 1) - kTheta (w - 1) * φ w)
    ((∑ n ∈ Finset.Ico w (z - 1), kTheta n * (φ n - φ (n + 1))) -
      (Real.log (Real.log ((z - 1 : ℕ) : ℝ)) - Real.log (Real.log (w : ℝ))))
  have h3 := abs_sub (kTheta (z - 1) * φ (z - 1)) (kTheta (w - 1) * φ w)
  calc _ ≤ (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            (1 + 2 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            (2 + 6 * C₀ / Real.log 2) / Real.log (w : ℝ) +
            1 / Real.log (w : ℝ) := by linarith only [h1, h2, h3, hbd1, hbd2, hsum_err, hbd3]
    _ = (5 + 10 * C₀ / Real.log 2) / Real.log (w : ℝ) := by ring
    _ ≤ C / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp [C]; linarith only) hlw.le

/-- Tail bound `∑_{w ≤ N(p) < z} 1 / N(p)^2 ≤ 4 * kBallConst / w`. -/
lemma sum_kPrimeAnnulus_inv_sq_le (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    ∑ p ∈ kPrimeAnnulus w z, (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) ≤
      4 * kBallConst / (w : ℝ) := by
  by_cases heq : w = z
  · subst heq
    have hemp : kPrimeAnnulus w w = ∅ := by
      ext p; simp only [mem_kPrimeAnnulus, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; omega
    rw [hemp, Finset.sum_empty]
    have := kBallConst_pos
    positivity
  have hlt : w < z := lt_of_le_of_ne hwz heq
  let A : ℕ → ℝ := fun n => ((kPrimaryBall n).card : ℝ)
  have hle_ball : ∑ p ∈ kPrimeAnnulus w z, (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc w (z - 1), (A n - A (n - 1)) * (1 / ((n : ℝ) ^ 2)) := by
    have hsub : kPrimeAnnulus w z ⊆ (kPrimaryBall (z - 1)).filter (fun p => w ≤ CMGold.nrm p) := by
      intro p hp
      obtain ⟨hpp, hw_le, hlt_z⟩ := mem_kPrimeAnnulus.1 hp
      exact Finset.mem_filter.2 ⟨mem_kPrimaryBall.2 ⟨hpp.1, by omega⟩, hw_le⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hpart : ∑ p ∈ (kPrimaryBall (z - 1)).filter (fun p => w ≤ CMGold.nrm p),
          (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) =
        ∑ n ∈ Finset.Icc w (z - 1),
          ∑ p ∈ ((kPrimaryBall (z - 1)).filter (fun p => w ≤ CMGold.nrm p)).filter
            (fun p => CMGold.nrm p = n), (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_Icc.2 ⟨h2, (mem_kPrimaryBall.1 h1).2⟩
    rw [hpart]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hnw, hnz⟩ := Finset.mem_Icc.1 hn
    have hfilt : ((kPrimaryBall (z - 1)).filter (fun p => w ≤ CMGold.nrm p)).filter
        (fun p => CMGold.nrm p = n) = kPrimaryBall n \ kPrimaryBall (n - 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_kPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hp, _⟩, _⟩, heq⟩; exact ⟨⟨hp, by omega⟩, fun ⟨_, hle⟩ => by omega⟩
      · rintro ⟨⟨hp, hle⟩, hnot⟩
        have hgn : CMGold.nrm p = n := by
          by_contra hne; exact hnot ⟨hp, by omega⟩
        exact ⟨⟨⟨hp, by omega⟩, by omega⟩, hgn⟩
    have hsubn : kPrimaryBall (n - 1) ⊆ kPrimaryBall n := by
      intro p hp; rw [mem_kPrimaryBall] at hp ⊢; exact ⟨hp.1, by omega⟩
    have hcard : ((kPrimaryBall n \ kPrimaryBall (n - 1)).card : ℝ) = A n - A (n - 1) := by
      dsimp [A]
      rw [Finset.card_sdiff_of_subset hsubn, Nat.cast_sub (Finset.card_le_card hsubn)]
    rw [hfilt]
    have hsum : ∑ p ∈ kPrimaryBall n \ kPrimaryBall (n - 1),
          (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) =
        ∑ _p ∈ kPrimaryBall n \ kPrimaryBall (n - 1), (1 : ℝ) / ((n : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 := (mem_kPrimaryBall.1 (Finset.mem_sdiff.1 hp).1).2
      have h2 := (Finset.mem_sdiff.1 hp).2
      have hgn : CMGold.nrm p = n := by
        by_contra hne
        exact h2 (mem_kPrimaryBall.2 ⟨(mem_kPrimaryBall.1 (Finset.mem_sdiff.1 hp).1).1, by omega⟩)
      rw [hgn]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
  refine hle_ball.trans ?_
  rw [abel_sum_diff A (fun n => 1 / ((n : ℝ) ^ 2)) (by omega) (by omega)]
  have hkb := kBallConst_pos.le
  have h1 : A (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2)) ≤ kBallConst / (w : ℝ) := by
    have hz1 : (0 : ℝ) < (z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < z - 1)
    calc A (z - 1) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2))
        ≤ (kBallConst * ((z - 1 : ℕ) : ℝ)) * (1 / (((z - 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (card_kPrimaryBall_le (z - 1)) (by positivity)
      _ = kBallConst / ((z - 1 : ℕ) : ℝ) := by field_simp [hz1.ne']
      _ ≤ kBallConst / (w : ℝ) := div_le_div_of_nonneg_left hkb
          (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast (by omega : w ≤ z - 1))
  have h2 : 0 ≤ A (w - 1) * (1 / ((w : ℝ) ^ 2)) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have h3 : ∑ n ∈ Finset.Ico w (z - 1),
      A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      3 * kBallConst / (w : ℝ) := by
    have htel : ∀ a b : ℕ, a ≤ b →
        ∑ n ∈ Finset.Ico a b, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
          1 / (a : ℝ) - 1 / (b : ℝ) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k _hk ih =>
        have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]; ring
    calc ∑ n ∈ Finset.Ico w (z - 1),
            A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2))
        ≤ ∑ n ∈ Finset.Ico w (z - 1),
            (3 * kBallConst) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnw := (Finset.mem_Ico.1 hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hdiff_nn : 0 ≤ 1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
            have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
            have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
              (pow_le_pow_left₀ hn0.le hnle 2)
            linarith only [this]
          calc A n * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2))
              ≤ (kBallConst * (n : ℝ)) *
                  (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right (card_kPrimaryBall_le n) hdiff_nn
            _ ≤ (3 * kBallConst) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
                have hid1 : (n : ℝ) * (1 / ((n : ℝ) ^ 2) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) =
                    (2 * (n : ℝ) + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
                  push_cast; field_simp [hn0.ne', hn1.ne']; ring
                have hid2 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
                    1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
                  push_cast; field_simp [hn0.ne', hn1.ne']; ring
                rw [mul_assoc, hid1, hid2]
                have h2n : 2 * (n : ℝ) + 1 ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
                  push_cast; linarith only [hn0]
                calc kBallConst * ((2 * (n : ℝ) + 1) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
                    ≤ kBallConst *
                        ((3 * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
                      gcongr
                  _ = (3 * kBallConst) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
                      field_simp [hn0.ne', hn1.ne']
      _ = (3 * kBallConst) * (1 / (w : ℝ) - 1 / ((z - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum, htel w (z - 1) (by omega)]
      _ ≤ 3 * kBallConst / (w : ℝ) := by
          have hsub_le : 1 / (w : ℝ) - 1 / ((z - 1 : ℕ) : ℝ) ≤ 1 / (w : ℝ) := by
            have : 0 ≤ 1 / ((z - 1 : ℕ) : ℝ) := by positivity
            linarith only [this]
          calc (3 * kBallConst) * (1 / (w : ℝ) - 1 / ((z - 1 : ℕ) : ℝ))
              ≤ (3 * kBallConst) * (1 / (w : ℝ)) :=
                mul_le_mul_of_nonneg_left hsub_le (by positivity)
            _ = 3 * kBallConst / (w : ℝ) := by ring
  have h4 : kBallConst / (w : ℝ) + 3 * kBallConst / (w : ℝ) = 4 * kBallConst / (w : ℝ) := by ring
  linarith only [h1, h2, h3, h4]

/-- Rosser linear sieve Mertens product upper bound (`Ω_2(1, L)`) for primary primes of `𝓞 K7`.
Note that every prime of `𝓞 K7` has norm `≥ 7 ≥ 3`! -/
theorem kMertens_prod_upper :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∏ p ∈ kPrimeAnnulus w z, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ ≤
        (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + L / Real.log (w : ℝ)) := by
  obtain ⟨C, hC, hmert⟩ := kMertens_sum_inv_error
  let C' := C + 24 * kBallConst
  have hC' : 0 < C' := by dsimp [C']; linarith [hC, kBallConst_pos]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let L := max 1 (max (2 * C') (Real.exp (C' / Real.log 2) * C'))
  refine ⟨L, le_max_left _ _, fun w z hw hwz => ?_⟩
  have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlw2 : Real.log (2 : ℝ) ≤ Real.log (w : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hw)
  let P := kPrimeAnnulus w z
  have hfac_pos : ∀ p ∈ P, 0 < (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ := by
    intro p hp
    have h3 : (3 : ℝ) ≤ CMGold.nrm p := by
      exact_mod_cast nrm_prime_ge_three (mem_kPrimeAnnulus.1 hp).1.2
    have hsub : 0 < 1 - 1 / ((CMGold.nrm p : ℝ) - 1) := by
      have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
      linarith only [h1]
    exact inv_pos.2 hsub
  have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos hfac_pos
  have hlog_prod : Real.log (∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹) ≤
      Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ) := by
    rw [Real.log_prod (fun p hp => (hfac_pos p hp).ne')]
    have hterm : ∀ p ∈ P,
        Real.log ((1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹) ≤
          1 / (CMGold.nrm p : ℝ) + 6 / ((CMGold.nrm p : ℝ) ^ 2) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ CMGold.nrm p := by
        exact_mod_cast nrm_prime_ge_three (mem_kPrimeAnnulus.1 hp).1.2
      set x : ℝ := 1 / ((CMGold.nrm p : ℝ) - 1)
      have hx0 : 0 < x := by dsimp [x]; exact one_div_pos.2 (by linarith only [h3])
      have hx12 : x ≤ 1 / 2 := by
        dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
      have h1mx : 0 < 1 - x := by linarith only [hx12]
      have hlog_x : Real.log ((1 - x)⁻¹) ≤ x + 2 * x ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1mx)
        have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
        have h3' : x / (1 - x) ≤ x + 2 * x ^ 2 := by
          rw [div_le_iff₀ h1mx]
          nlinarith only [hx0, hx12]
        linarith only [h1, h2, h3']
      have hgn : (0 : ℝ) < CMGold.nrm p := by linarith only [h3]
      have hgn1 : (0 : ℝ) < (CMGold.nrm p : ℝ) - 1 := by linarith only [h3]
      have hdiff : x - 1 / (CMGold.nrm p : ℝ) =
          1 / ((CMGold.nrm p : ℝ) * ((CMGold.nrm p : ℝ) - 1)) := by
        dsimp [x]; field_simp [hgn.ne', hgn1.ne']; ring
      have hd1' : 1 / ((CMGold.nrm p : ℝ) * ((CMGold.nrm p : ℝ) - 1)) ≤
          (3 / 2) / ((CMGold.nrm p : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h3]
      have hd2' : 2 * x ^ 2 ≤ (9 / 2) / ((CMGold.nrm p : ℝ) ^ 2) := by
        dsimp [x]
        rw [div_pow, one_pow, mul_div_assoc', mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h3]
      have hsum4 : (3 / 2) / ((CMGold.nrm p : ℝ) ^ 2) + (9 / 2) / ((CMGold.nrm p : ℝ) ^ 2) =
          6 / ((CMGold.nrm p : ℝ) ^ 2) := by ring
      linarith only [hlog_x, hdiff, hd1', hd2', hsum4]
    calc ∑ p ∈ P, Real.log ((1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹)
        ≤ ∑ p ∈ P, (1 / (CMGold.nrm p : ℝ) + 6 / ((CMGold.nrm p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ P, (1 : ℝ) / (CMGold.nrm p : ℝ)) +
            6 * ∑ p ∈ P, (1 : ℝ) / ((CMGold.nrm p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C / Real.log (w : ℝ)) +
            6 * (4 * kBallConst / (w : ℝ)) := by
          have h1 := (abs_le.1 (hmert w z hw hwz)).2
          have h2 := sum_kPrimeAnnulus_inv_sq_le w z hw hwz
          linarith only [h1, h2]
      _ ≤ Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ) := by
          have hlogw_le_w : Real.log (w : ℝ) ≤ (w : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos
              (by exact_mod_cast (by omega : 0 < w) : (0 : ℝ) < w)
            linarith only [h1]
          have hinv : 1 / (w : ℝ) ≤ 1 / Real.log (w : ℝ) :=
            one_div_le_one_div_of_le hlw hlogw_le_w
          have hkb := kBallConst_pos.le
          have h24 : 6 * (4 * kBallConst / (w : ℝ)) ≤ 24 * kBallConst / Real.log (w : ℝ) := by
            calc 6 * (4 * kBallConst / (w : ℝ))
                = (24 * kBallConst) * (1 / (w : ℝ)) := by ring
              _ ≤ (24 * kBallConst) * (1 / Real.log (w : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 24 * kBallConst / Real.log (w : ℝ) := by ring
          have heq : C / Real.log (w : ℝ) + 24 * kBallConst / Real.log (w : ℝ) =
              C' / Real.log (w : ℝ) := by dsimp [C']; ring
          linarith only [h24, heq]
  have hexp_bound : Real.exp (C' / Real.log (w : ℝ)) ≤ 1 + L / Real.log (w : ℝ) := by
    by_cases hu : C' / Real.log (w : ℝ) ≤ 1
    · have hexp := Real.exp_bound (x := C' / Real.log (w : ℝ)) (n := 2)
        (by rw [abs_of_nonneg (by positivity)]; exact hu) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one, Nat.succ_eq_add_one] at hexp
      have hpos_u : 0 ≤ C' / Real.log (w : ℝ) := by positivity
      rw [abs_of_nonneg hpos_u] at hexp
      have hle2 := (abs_le.1 hexp).2
      have hsq : (C' / Real.log (w : ℝ)) ^ 2 ≤ C' / Real.log (w : ℝ) := by
        nlinarith only [hpos_u, hu]
      have h2C : 2 * C' ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
      have hdivL : 2 * C' / Real.log (w : ℝ) ≤ L / Real.log (w : ℝ) :=
        div_le_div_of_nonneg_right h2C hlw.le
      have hnum : ((2 : ℕ) + 1 : ℕ) = (3 : ℕ) := rfl
      rw [hnum] at hle2
      norm_num at hle2
      have h2u : 2 * (C' / Real.log (w : ℝ)) = 2 * C' / Real.log (w : ℝ) := by ring
      linarith only [hle2, hsq, hdivL, h2u, hpos_u]
    · push Not at hu
      have hle_exp : Real.exp (C' / Real.log (w : ℝ)) ≤ Real.exp (C' / Real.log 2) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_left hC'.le hlog2 hlw2)
      have hlogw_le : Real.log (w : ℝ) ≤ C' := by
        have := (one_lt_div hlw).1 hu; linarith only [this]
      have hLge : Real.exp (C' / Real.log 2) * C' ≤ L :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hdiv : Real.exp (C' / Real.log 2) ≤ L / Real.log (w : ℝ) := by
        rw [le_div_iff₀ hlw]
        exact (mul_le_mul_of_nonneg_left hlogw_le (Real.exp_pos _).le).trans hLge
      linarith only [hle_exp, hdiv]
  calc ∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹
      = Real.exp (Real.log (∏ p ∈ P, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))⁻¹)) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp (Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) + C' / Real.log (w : ℝ)) :=
        Real.exp_le_exp.2 hlog_prod
    _ = (Real.log (z : ℝ) / Real.log (w : ℝ)) * Real.exp (C' / Real.log (w : ℝ)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlz hlw)]
    _ ≤ (Real.log (z : ℝ) / Real.log (w : ℝ)) * (1 + L / Real.log (w : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_bound (div_pos hlz hlw).le

/-- Mertens product lower bound for primary primes of `𝓞 K7` below `z`. -/
theorem kMertens_prod_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 3 ≤ z →
      c / Real.log (z : ℝ) ≤
        ∏ p ∈ kPrimaryPrimes (z - 1), (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
  obtain ⟨L, hL, hup⟩ := kMertens_prod_upper
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c := Real.log 2 / (1 + L / Real.log 2)
  refine ⟨c, by dsimp [c]; positivity, fun z hz => ?_⟩
  have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hset : kPrimeAnnulus 2 z = kPrimaryPrimes (z - 1) := by
    ext p
    simp only [kPrimeAnnulus, Finset.mem_filter, mem_kPrimaryPrimes]
    exact ⟨fun h => h.1, fun h => ⟨h, nrm_prime_ge_two h.1.2⟩⟩
  have hprod_up := hup 2 z le_rfl (by omega)
  rw [hset] at hprod_up
  simp only [Nat.cast_ofNat] at hprod_up
  rw [Finset.prod_inv_distrib] at hprod_up
  have hpos : 0 < ∏ p ∈ kPrimaryPrimes (z - 1), (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
    refine Finset.prod_pos fun p hp => ?_
    have h3 : (3 : ℝ) ≤ CMGold.nrm p := by
      exact_mod_cast nrm_prime_ge_three (mem_kPrimaryPrimes.1 hp).1.2
    have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    linarith only [h1]
  have hinv := (inv_le_comm₀ hpos (by positivity)).1 hprod_up
  have hrew : ((Real.log (z : ℝ) / Real.log 2) * (1 + L / Real.log 2))⁻¹ =
      c / Real.log (z : ℝ) := by
    dsimp [c]; field_simp [hlz.ne', hlog2.ne']
  rwa [hrew] at hinv

/-! ### Part 3: General Lipschitz Mertens-Bucketing Upper Bound -/

/-- General Mertens-bucketing upper bound for `∑_{p ∈ kPrimeAnnulus w_lo w_hi} f(log N(p) / log Y) / N(p)`
for any nonnegative, bounded, `L`-Lipschitz function `f` on `[a, b]`. -/
theorem sum_kPrimeAnnulus_comp_le :
    ∃ C_b : ℝ, 1 ≤ C_b ∧ ∀ (Y a b F_max L : ℝ) (M w_lo w_hi : ℕ),
      Real.exp 2 ≤ Y → 0 < a → a ≤ b → 2 ≤ Y ^ a →
      Y ^ a ≤ (w_lo : ℝ) → (w_hi : ℝ) ≤ Y ^ b →
      1 ≤ M → 0 ≤ F_max → 0 ≤ L →
      ∀ f : ℝ → ℝ,
        (∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ F_max) →
        (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|) →
        ∑ p ∈ kPrimeAnnulus w_lo w_hi,
            (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤
          (∫ t in a..b, f t / t) +
          2 * L * ((b - a) / (M : ℝ)) * Real.log (b / a) +
          (M : ℝ) * (F_max + L * ((b - a) / (M : ℝ))) * (C_b / (a * Real.log Y)) := by
  obtain ⟨C_m, hCm, hmert⟩ := kMertens_sum_inv_error
  refine ⟨C_m + 1, by linarith only [hCm],
    fun Y a b F_max L M w_lo w_hi hY ha hab hYa hw_lo hw_hi hM hFmax hL f hf_bd hf_lip => ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hY
  have hlogY : 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos 2) hY
    rwa [Real.log_exp] at h
  have hlogY_pos : 0 < Real.log Y := by linarith only [hlogY]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  by_cases heq : a = b
  · subst heq
    have hw_ge : w_hi ≤ w_lo := by
      have : (w_hi : ℝ) ≤ (w_lo : ℝ) := hw_hi.trans hw_lo
      exact_mod_cast this
    have hemp : kPrimeAnnulus w_lo w_hi = ∅ := by
      ext p; simp only [mem_kPrimeAnnulus, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩; omega
    rw [hemp, Finset.sum_empty, intervalIntegral.integral_same]
    have hnn : 0 ≤ (M : ℝ) * (F_max + L * ((a - a) / (M : ℝ))) *
        ((C_m + 1) / (a * Real.log Y)) := by
      simp only [sub_self, zero_div, mul_zero]; positivity
    have hzero : 0 + 2 * L * ((a - a) / (M : ℝ)) * Real.log (a / a) = 0 := by ring
    linarith only [hnn, hzero]
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  set Δ : ℝ := (b - a) / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.2 hab_lt) hM_pos
  let x : ℕ → ℝ := fun j => a + (j : ℝ) * Δ
  let u : ℕ → ℕ := fun j => ⌈Y ^ (x j)⌉₊
  have hx0 : x 0 = a := by simp [x]
  have hxM : x M = b := by dsimp only [x, Δ]; field_simp [hM_pos.ne']; ring
  have hx_mem : ∀ j ≤ M, x j ∈ Set.Icc a b := fun j hj => by
    have hj_r : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    constructor
    · dsimp only [x]
      have hnn : 0 ≤ (j : ℝ) * Δ := by positivity
      linarith only [hnn]
    · dsimp only [x, Δ]
      have h1 : (j : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_r hΔ_pos.le
      have h2 : (M : ℝ) * ((b - a) / (M : ℝ)) = b - a := by field_simp [hM_pos.ne']
      linarith only [h1, h2]
  have hx_step : ∀ j, x (j + 1) = x j + Δ := fun j => by
    dsimp only [x]; push_cast; ring
  have hY1 : 1 ≤ Y := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hY
  have hu_mono : ∀ j, u j ≤ u (j + 1) := fun j => by
    refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
    rw [hx_step]; linarith only [hΔ_pos]
  have hu_ge2 : ∀ j, 2 ≤ u j := fun j => by
    have h1 : (2 : ℝ) ≤ Y ^ (x j) := hYa.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by
      dsimp only [x]
      have hnn : 0 ≤ (j : ℝ) * Δ := by positivity
      linarith only [hnn]))
    have h2 : (2 : ℝ) ≤ (u j : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hu_le_of_le : ∀ {i j : ℕ}, i ≤ j → u i ≤ u j := fun {i j} hij => by
    refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
    dsimp only [x]
    have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith only [hij_r, hΔ_pos]
  have hu0_le : u 0 ≤ w_lo := by
    dsimp only [u]; rw [hx0]; exact Nat.ceil_le.2 hw_lo
  have hwhi_le : w_hi ≤ u M := by
    dsimp only [u]; rw [hxM]
    exact_mod_cast (hw_hi.trans (Nat.le_ceil (Y ^ b)))
  have hcov : kPrimeAnnulus w_lo w_hi ⊆
      (Finset.range M).biUnion (fun j => kPrimeAnnulus (u j) (u (j + 1))) := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := mem_kPrimeAnnulus.1 hp
    have hge0 : u 0 ≤ CMGold.nrm p := le_trans hu0_le hlo
    have hltM : CMGold.nrm p < u M := lt_of_lt_of_le hhi hwhi_le
    have hex_j : ∃ j < M, u j ≤ CMGold.nrm p ∧ CMGold.nrm p < u (j + 1) := by
      have hS_ne : ((Finset.range M).filter (fun j => u j ≤ CMGold.nrm p)).Nonempty :=
        ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge0⟩⟩
      set j := ((Finset.range M).filter (fun j => u j ≤ CMGold.nrm p)).max' hS_ne
      have hj_mem := Finset.max'_mem _ hS_ne
      have hj_lt : j < M := Finset.mem_range.1 (Finset.mem_filter.1 hj_mem).1
      have hj_le : u j ≤ CMGold.nrm p := (Finset.mem_filter.1 hj_mem).2
      refine ⟨j, hj_lt, hj_le, ?_⟩
      by_cases hlast : j + 1 = M
      · rwa [hlast]
      · by_contra hge; push Not at hge
        have hmem1 : j + 1 ∈ (Finset.range M).filter (fun i => u i ≤ CMGold.nrm p) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge⟩
        have := Finset.le_max' _ (j + 1) hmem1
        omega
    obtain ⟨j, hj, hlo_j, hhi_j⟩ := hex_j
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      mem_kPrimeAnnulus.2 ⟨hpp, hlo_j, hhi_j⟩⟩
  have hterm_nn : ∀ p ∈ (Finset.range M).biUnion (fun j => kPrimeAnnulus (u j) (u (j + 1))),
      0 ≤ (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨j, hj, hpj⟩
    have hj_lt := Finset.mem_range.1 hj
    obtain ⟨_, hlo_p, hhi_p⟩ := mem_kPrimeAnnulus.1 hpj
    have hY_lo : Y ^ (x j) ≤ (CMGold.nrm p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlo_p)
    have hY_hi : (CMGold.nrm p : ℝ) < Y ^ (x (j + 1)) := Nat.lt_ceil.1 hhi_p
    have htp_lo : x j ≤ Real.log (CMGold.nrm p : ℝ) / Real.log Y := by
      rw [le_div_iff₀ hlogY_pos]
      have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hY_lo
      rwa [Real.log_rpow hY_pos] at h
    have htp_hi : Real.log (CMGold.nrm p : ℝ) / Real.log Y ≤ x (j + 1) := by
      rw [div_le_iff₀ hlogY_pos]
      have hgp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos _) hY_lo
      have h := Real.log_le_log hgp_pos hY_hi.le
      rwa [Real.log_rpow hY_pos] at h
    have htp_mem : Real.log (CMGold.nrm p : ℝ) / Real.log Y ∈ Set.Icc a b :=
      ⟨le_trans (hx_mem j (by omega)).1 htp_lo, le_trans htp_hi (hx_mem (j + 1) (by omega)).2⟩
    exact mul_nonneg (by positivity) (hf_bd _ htp_mem).1
  have hsum_cov : ∑ p ∈ kPrimeAnnulus w_lo w_hi,
        (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤
      ∑ j ∈ Finset.range M, ∑ p ∈ kPrimeAnnulus (u j) (u (j + 1)),
        (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ => hterm_nn p hp)).trans ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ)
        (fun j => kPrimeAnnulus (u j) (u (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      obtain ⟨_, hi_lo, hi_hi⟩ := mem_kPrimeAnnulus.1 hpi
      obtain ⟨_, hj_lo, hj_hi⟩ := mem_kPrimeAnnulus.1 hpj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hu_le_of_le (show i + 1 ≤ j by omega); omega
      · have := hu_le_of_le (show j + 1 ≤ i by omega); omega
    rw [Finset.sum_biUnion hdisj]
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |f s - f t| ≤ L * |s - t| := hf_lip s hs t ht
      _ ≤ (L + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hfdiv_cont : ContinuousOn (fun t => f t / t) (Set.Icc a b) :=
    hf_cont.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1)
  have hbucket : ∀ j ∈ Finset.range M,
      ∑ p ∈ kPrimeAnnulus (u j) (u (j + 1)),
          (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤
        (∫ t in (x j)..(x (j + 1)), f t / t) +
        2 * L * Δ * Real.log (x (j + 1) / x j) +
        (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) := by
    intro j hj
    have hj_lt := Finset.mem_range.1 hj
    have hxj_mem := hx_mem j (by omega)
    have hxj1_mem := hx_mem (j + 1) (by omega)
    have hxj_pos : 0 < x j := lt_of_lt_of_le ha hxj_mem.1
    have hxj1_pos : 0 < x (j + 1) := lt_of_lt_of_le ha hxj1_mem.1
    have hpt : ∑ p ∈ kPrimeAnnulus (u j) (u (j + 1)),
          (1 / (CMGold.nrm p : ℝ)) * f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤
        (f (x j) + L * Δ) *
          ∑ p ∈ kPrimeAnnulus (u j) (u (j + 1)), (1 : ℝ) / (CMGold.nrm p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hlo_p, hhi_p⟩ := mem_kPrimeAnnulus.1 hp
      have hY_lo : Y ^ (x j) ≤ (CMGold.nrm p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hlo_p)
      have hY_hi : (CMGold.nrm p : ℝ) < Y ^ (x (j + 1)) := Nat.lt_ceil.1 hhi_p
      have htp_lo : x j ≤ Real.log (CMGold.nrm p : ℝ) / Real.log Y := by
        rw [le_div_iff₀ hlogY_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hY_lo
        rwa [Real.log_rpow hY_pos] at h
      have htp_hi : Real.log (CMGold.nrm p : ℝ) / Real.log Y ≤ x (j + 1) := by
        rw [div_le_iff₀ hlogY_pos]
        have hgp_pos : (0 : ℝ) < (CMGold.nrm p : ℝ) :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos _) hY_lo
        have h := Real.log_le_log hgp_pos hY_hi.le
        rwa [Real.log_rpow hY_pos] at h
      have htp_mem : Real.log (CMGold.nrm p : ℝ) / Real.log Y ∈ Set.Icc a b :=
        ⟨le_trans hxj_mem.1 htp_lo, le_trans htp_hi hxj1_mem.2⟩
      have hlip := hf_lip (Real.log (CMGold.nrm p : ℝ) / Real.log Y) htp_mem (x j) hxj_mem
      have habs_le : |Real.log (CMGold.nrm p : ℝ) / Real.log Y - x j| ≤ Δ := by
        rw [abs_of_nonneg (sub_nonneg.2 htp_lo)]; rw [hx_step] at htp_hi; linarith only [htp_hi]
      have hf_le : f (Real.log (CMGold.nrm p : ℝ) / Real.log Y) ≤ f (x j) + L * Δ := by
        have h1 := (abs_le.1 hlip).2
        have h2 := mul_le_mul_of_nonneg_left habs_le hL
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hf_le (by positivity : (0 : ℝ) ≤ 1 / (CMGold.nrm p : ℝ))
      linarith only [hmul]
    have hmert_j : ∑ p ∈ kPrimeAnnulus (u j) (u (j + 1)), (1 : ℝ) / (CMGold.nrm p : ℝ) ≤
        Real.log (x (j + 1) / x j) + (C_m + 1) / (a * Real.log Y) := by
      have hm := (abs_le.1 (hmert (u j) (u (j + 1)) (hu_ge2 j) (hu_mono j))).2
      have hlog_uj_ge : x j * Real.log Y ≤ Real.log (u j : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) (Nat.le_ceil (Y ^ (x j)))
        rwa [Real.log_rpow hY_pos] at h
      have hlog_uj_pos : 0 < Real.log (u j : ℝ) :=
        lt_of_lt_of_le (mul_pos hxj_pos hlogY_pos) hlog_uj_ge
      have hlog_uj1_le : Real.log (u (j + 1) : ℝ) ≤ x (j + 1) * Real.log Y + 1 := by
        have hceil_lt : (u (j + 1) : ℝ) ≤ Y ^ (x (j + 1)) + 1 :=
          (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hY_pos _).le).le
        have hY_ge1 : 1 ≤ Y ^ (x (j + 1)) := by
          have h2 : 2 ≤ Y ^ (x (j + 1)) :=
            hYa.trans (Real.rpow_le_rpow_of_exponent_le hY1 hxj1_mem.1)
          linarith only [h2]
        have hlog1 : Real.log (u (j + 1) : ℝ) - x (j + 1) * Real.log Y ≤
            1 / Y ^ (x (j + 1)) := by
          rw [← Real.log_rpow hY_pos,
            ← Real.log_div (by positivity) (Real.rpow_pos_of_pos hY_pos _).ne']
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by positivity : (0 : ℝ) < (u (j + 1) : ℝ))
              (Real.rpow_pos_of_pos hY_pos (x (j + 1))))
          have h2 : (u (j + 1) : ℝ) / Y ^ (x (j + 1)) - 1 ≤ 1 / Y ^ (x (j + 1)) := by
            rw [sub_le_iff_le_add, div_add_one (Real.rpow_pos_of_pos hY_pos _).ne',
              div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hY_pos _)]
            linarith only [hceil_lt]
          linarith only [h1, h2]
        have hinv1 : 1 / Y ^ (x (j + 1)) ≤ 1 :=
          div_le_one_of_le₀ hY_ge1 (by linarith only [hY_ge1])
        linarith only [hlog1, hinv1]
      have hlog_ratio : Real.log (Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ)) ≤
          Real.log (x (j + 1) / x j) + 1 / (a * Real.log Y) := by
        have hdiv_le : Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) ≤
            (x (j + 1) / x j) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
          have hnum : Real.log (u (j + 1) : ℝ) ≤
              (x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
            have heq : (x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y)) =
                x (j + 1) * Real.log Y + 1 := by
              field_simp [hxj1_pos.ne', hlogY_pos.ne']
            linarith only [hlog_uj1_le, heq]
          have h1 : Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) ≤
              Real.log (u (j + 1) : ℝ) / (x j * Real.log Y) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by
                exact_mod_cast (by have := hu_ge2 (j + 1); omega : 1 ≤ u (j + 1))))
              (mul_pos hxj_pos hlogY_pos) hlog_uj_ge
          have h2 : Real.log (u (j + 1) : ℝ) / (x j * Real.log Y) ≤
              ((x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y))) /
                (x j * Real.log Y) :=
            div_le_div_of_nonneg_right hnum (mul_pos hxj_pos hlogY_pos).le
          have h3 : ((x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y))) /
                (x j * Real.log Y) =
              (x (j + 1) / x j) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
            field_simp [hxj_pos.ne', hlogY_pos.ne']
          linarith only [h1, h2, h3]
        have hpos_lhs : 0 < Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) :=
          div_pos (Real.log_pos (by
            exact_mod_cast (by have := hu_ge2 (j + 1); omega : 1 < u (j + 1)))) hlog_uj_pos
        have hl1 := Real.log_le_log hpos_lhs hdiv_le
        rw [Real.log_mul (div_pos hxj1_pos hxj_pos).ne' (by positivity)] at hl1
        have hl2 := Real.log_le_sub_one_of_pos
          (by positivity : 0 < 1 + 1 / (x (j + 1) * Real.log Y))
        have hinv_a : 1 / (x (j + 1) * Real.log Y) ≤ 1 / (a * Real.log Y) :=
          one_div_le_one_div_of_le (mul_pos ha hlogY_pos)
            (mul_le_mul_of_nonneg_right hxj1_mem.1 hlogY_pos.le)
        linarith only [hl1, hl2, hinv_a]
      have hCm_le : C_m / Real.log (u j : ℝ) ≤ C_m / (a * Real.log Y) :=
        div_le_div_of_nonneg_left hCm.le (mul_pos ha hlogY_pos)
          (le_trans (mul_le_mul_of_nonneg_right hxj_mem.1 hlogY_pos.le) hlog_uj_ge)
      have hadd : C_m / (a * Real.log Y) + 1 / (a * Real.log Y) =
          (C_m + 1) / (a * Real.log Y) := by ring
      linarith only [hm, hlog_ratio, hCm_le, hadd]
    have hint_cmp : f (x j) * Real.log (x (j + 1) / x j) ≤
        (∫ t in (x j)..(x (j + 1)), f t / t) + L * Δ * Real.log (x (j + 1) / x j) := by
      have hlog_int : Real.log (x (j + 1) / x j) = ∫ t in (x j)..(x (j + 1)), t⁻¹ :=
        (integral_inv_of_pos hxj_pos hxj1_pos).symm
      have hxj_le : x j ≤ x (j + 1) := by rw [hx_step]; linarith only [hΔ_pos]
      have hsub_Icc : Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hxj_le]
        exact Set.Icc_subset_Icc hxj_mem.1 hxj1_mem.2
      have hi_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume (x j) (x (j + 1)) :=
        (continuousOn_id.inv₀ fun t ht =>
          ne_of_gt (lt_of_lt_of_le ha (hsub_Icc ht).1)).intervalIntegrable
      have hi_f : IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume (x j) (x (j + 1)) :=
        (hfdiv_cont.mono hsub_Icc).intervalIntegrable
      have hle_int : ∫ t in (x j)..(x (j + 1)), f (x j) * t⁻¹ ≤
          ∫ t in (x j)..(x (j + 1)), (f t / t + L * Δ * t⁻¹) := by
        refine intervalIntegral.integral_mono_on hxj_le (hi_inv.const_mul _)
          (hi_f.add (hi_inv.const_mul _)) fun t ht => ?_
        have ht_mem : t ∈ Set.Icc a b := ⟨le_trans hxj_mem.1 ht.1, le_trans ht.2 hxj1_mem.2⟩
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht_mem.1
        have hlip := hf_lip (x j) hxj_mem t ht_mem
        have habs : |x j - t| ≤ Δ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1)]
          have := ht.2; rw [hx_step] at this; linarith only [this]
        have hf_le : f (x j) ≤ f t + L * Δ := by
          have h1 := (abs_le.1 hlip).2
          have h2 := mul_le_mul_of_nonneg_left habs hL
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_right hf_le (inv_nonneg.2 ht_pos.le)
        rw [div_eq_mul_inv]; linarith only [hmul]
      rw [intervalIntegral.integral_const_mul, ← hlog_int,
        intervalIntegral.integral_add hi_f (hi_inv.const_mul _),
        intervalIntegral.integral_const_mul, ← hlog_int] at hle_int
      exact hle_int
    have hfj_nn : 0 ≤ f (x j) + L * Δ := by
      have h1 := (hf_bd (x j) hxj_mem).1
      have h2 : 0 ≤ L * Δ := by positivity
      linarith only [h1, h2]
    have hfj_le : f (x j) + L * Δ ≤ F_max + L * Δ := by
      have := (hf_bd (x j) hxj_mem).2; linarith only [this]
    have hstep1 := hpt.trans (mul_le_mul_of_nonneg_left hmert_j hfj_nn)
    have herr_le : (f (x j) + L * Δ) * ((C_m + 1) / (a * Real.log Y)) ≤
        (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) :=
      mul_le_mul_of_nonneg_right hfj_le (by positivity)
    linarith only [hstep1, hint_cmp, herr_le]
  have hsum_all := hsum_cov.trans (Finset.sum_le_sum hbucket)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have htel_int : ∑ j ∈ Finset.range M, ∫ t in (x j)..(x (j + 1)), f t / t =
      ∫ t in a..b, f t / t := by
    have haux : ∀ k ≤ M, ∑ j ∈ Finset.range k, ∫ t in (x j)..(x (j + 1)), f t / t =
        ∫ t in a..(x k), f t / t := by
      intro k hk
      induction k with
      | zero => simp [hx0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsub1 : Set.uIcc a (x k) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le (hx_mem k (by omega)).1]
          exact Set.Icc_subset_Icc le_rfl (hx_mem k (by omega)).2
        have hsub2 : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le (by rw [hx_step]; linarith only [hΔ_pos])]
          exact Set.Icc_subset_Icc (hx_mem k (by omega)).1 (hx_mem (k + 1) hk).2
        exact intervalIntegral.integral_add_adjacent_intervals
          (hfdiv_cont.mono hsub1).intervalIntegrable (hfdiv_cont.mono hsub2).intervalIntegrable
    rw [haux M le_rfl, hxM]
  have htel_log : ∑ j ∈ Finset.range M, Real.log (x (j + 1) / x j) = Real.log (b / a) := by
    have h1 : ∀ j ∈ Finset.range M,
        Real.log (x (j + 1) / x j) = Real.log (x (j + 1)) - Real.log (x j) := fun j hj =>
      Real.log_div (lt_of_lt_of_le ha (hx_mem (j + 1) (by
          have := Finset.mem_range.1 hj; omega)).1).ne'
        (lt_of_lt_of_le ha (hx_mem j (by have := Finset.mem_range.1 hj; omega)).1).ne'
    rw [Finset.sum_congr rfl h1]
    have haux : ∀ k : ℕ, ∑ j ∈ Finset.range k, (Real.log (x (j + 1)) - Real.log (x j)) =
        Real.log (x k) - Real.log a := by
      intro k
      induction k with
      | zero => simp [hx0]
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [haux M, hxM, Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']
  have hsum2 : ∑ j ∈ Finset.range M, 2 * L * Δ * Real.log (x (j + 1) / x j) =
      2 * L * Δ * Real.log (b / a) := by
    rw [← Finset.mul_sum, htel_log]
  have hsum3 : ∑ _j ∈ Finset.range M, (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) =
      (M : ℝ) * (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  linarith only [hsum_all, htel_int, hsum2, hsum3]

end Shanks7
end

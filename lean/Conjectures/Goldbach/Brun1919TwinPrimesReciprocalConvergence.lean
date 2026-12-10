import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

namespace Conjectures.Goldbach.Brun1919Aux

noncomputable section

open Finset OAI.Problem337

private lemma twin_root_card_eq (d : ℕ) [NeZero d] :
    (Finset.univ.filter (fun x : ZMod d => x * (x + ((2 : ℕ) : ZMod d)) = 0)).card =
      goldbachSieveRootCount 2 d := by
  classical
  rw [goldbachSieveRootCount_eq_filter_card 2 d]
  have himg :
      (Finset.univ.filter (fun x : ZMod d => x * (x + ((2 : ℕ) : ZMod d)) = 0)).image
        (fun x : ZMod d => -x) =
      Finset.univ.filter (fun y : ZMod d => y * (((2 : ℕ) : ZMod d) - y) = 0) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hring : (-x) * (((2 : ℕ) : ZMod d) - (-x)) =
          -(x * (x + ((2 : ℕ) : ZMod d))) := by ring
      rw [hring, hx, neg_zero]
    · intro hy
      refine ⟨-y, ?_, neg_neg y⟩
      have hring : (-y) * ((-y) + ((2 : ℕ) : ZMod d)) =
          -(y * (((2 : ℕ) : ZMod d) - y)) := by ring
      rw [hring, hy, neg_zero]
  rw [← himg, Finset.card_image_of_injective _ neg_injective]

private lemma twin_dvd_iff_zmod (d n : ℕ) :
    d ∣ n * (n + 2) ↔ (n : ZMod d) * ((n : ZMod d) + ((2 : ℕ) : ZMod d)) = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

private lemma twin_count_density_discrepancy (N d : ℕ) [NeZero d] :
    |(((Finset.Icc 1 N).filter (fun n => d ∣ n * (n + 2))).card : ℝ) -
      goldbachSieveDensity 2 d * ((Finset.Icc 1 N).card : ℝ)| ≤
        goldbachSieveRootCount 2 d := by
  classical
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hI : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfilter : (Finset.Icc 1 N).filter (fun n => d ∣ n * (n + 2)) =
      (Finset.Ico 1 (1 + N)).filter
        (fun n : ℕ => (n : ZMod d) * ((n : ZMod d) + ((2 : ℕ) : ZMod d)) = 0) := by
    rw [← hI]
    apply Finset.filter_congr
    intro n _
    exact twin_dvd_iff_zmod d n
  have hdisc := zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * (x + ((2 : ℕ) : ZMod d)) = 0) 1 N
  have hdens : (N : ℝ) * (goldbachSieveRootCount 2 d : ℝ) / (d : ℝ) =
      goldbachSieveDensity 2 d * (N : ℝ) := by
    rw [goldbachSieveDensity_apply]
    ring
  rw [hfilter, hcard]
  rw [twin_root_card_eq d] at hdisc
  rwa [hdens] at hdisc

private def twinSieve (N P : ℕ) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.Icc 1 N) (fun x => x * (x + 2)) P hP
    (goldbachSieveDensity 2) (goldbachSieveDensity_isMultiplicative 2)
    (fun p hp _ => goldbachSieveDensity_prime_pos 2 p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one 2 p hp (fun _ => dvd_refl 2))

private lemma twinSieve_normalizer (N P z : ℕ) (hP : Squarefree P) :
    SelbergOptimal.normalizer (twinSieve N P hP) z = GoldbachSelberg.denominator 2 P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply Finset.sum_congr rfl
  intro d _
  rw [BoundingSieve.selbergTerms_apply]
  rfl

private lemma twinSieve_rem_lcm_bound (N P : ℕ) (hP : Squarefree P)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(twinSieve N P hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have ha2 := goldbachSieveRootCount_le_two_pow 2 a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow 2 b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  have hrem : |(twinSieve N P hP).rem (Nat.lcm a b)| ≤
      (goldbachSieveRootCount 2 (Nat.lcm a b) : ℝ) := by
    unfold twinSieve
    rw [PrimePairSieve.imageSieve_rem]
    simpa using twin_count_density_discrepancy N (Nat.lcm a b)
  calc
    |(twinSieve N P hP).rem (Nat.lcm a b)|
        ≤ (goldbachSieveRootCount 2 (Nat.lcm a b) : ℝ) := hrem
    _ ≤ (goldbachSieveRootCount 2 a : ℝ) * goldbachSieveRootCount 2 b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le 2 a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

private lemma twin_card_le_sifted (N y : ℕ) {z : ℕ} (hz : 1 ≤ z)
    {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))} :
    ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
        (Finset.Icc 2 N)).card : ℝ) ≤
      (N : ℝ) / GoldbachSelberg.denominator 2 (primorial y) z +
        (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 + (y : ℝ) := by
  let sifted := (Finset.Icc 1 N).filter (fun x => (primorial y).Coprime (x * (x + 2)))
  let s := twinSieve N (primorial y) (squarefree_primorial y)
  have he := SelbergOptimal.siftedSum_le_log_error s hz
    (fun a ha b hb => twinSieve_rem_lcm_bound N (primorial y) (squarefree_primorial y) a ha b hb)
  have hsum : s.siftedSum = (sifted.card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = (N : ℝ) := by
    simp [s, twinSieve, PrimePairSieve.imageSieve]
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator 2 (primorial y) z :=
    twinSieve_normalizer N (primorial y) z (squarefree_primorial y)
  rw [hsum, hmass, hnorm] at he
  let twins := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst (Finset.Icc 2 N)
  have hsub : twins ⊆ sifted ∪ Finset.Icc 1 y := by
    intro p hp
    obtain ⟨hpI, hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpge, hple⟩ := Finset.mem_Icc.mp hpI
    by_cases hpy : p ≤ y
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hpy⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, ?_⟩
      have hnd1 : ¬ (p ∣ primorial y) := by
        intro hd
        have hm := Nat.mem_primeFactors.mpr ⟨hp1, hd, primorial_ne_zero y⟩
        rw [primeFactors_primorial] at hm
        have := (Nat.mem_primesLE.mp hm).1
        omega
      have hnd2 : ¬ (p + 2 ∣ primorial y) := by
        intro hd
        have hm := Nat.mem_primeFactors.mpr ⟨hp2, hd, primorial_ne_zero y⟩
        rw [primeFactors_primorial] at hm
        have := (Nat.mem_primesLE.mp hm).1
        omega
      exact ((hp1.coprime_iff_not_dvd.mpr hnd1).symm).mul_right
        ((hp2.coprime_iff_not_dvd.mpr hnd2).symm)
  have hcard_nat : twins.card ≤ sifted.card + y := by
    calc
      twins.card ≤ (sifted ∪ Finset.Icc 1 y).card := Finset.card_le_card hsub
      _ ≤ sifted.card + (Finset.Icc 1 y).card := Finset.card_union_le _ _
      _ = sifted.card + y := by simp
  have hcard_real : (twins.card : ℝ) ≤ (sifted.card : ℝ) + (y : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

private lemma twin_card_le_div_log_sq :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))},
        ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
            (Finset.Icc 2 N)).card : ℝ) ≤
          C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp CentralSelberg.scales
  let C₀ : ℝ := 4096 * CentralSelberg.singular 2 + 18 + (Real.log ((max X 2 : ℕ) : ℝ)) ^ 2
  have hsing : 1 ≤ CentralSelberg.singular 2 := CentralSelberg.singular_one_le 2
  have hC₀ : 0 < C₀ := by
    have hsq0 : 0 ≤ (Real.log ((max X 2 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    linarith
  refine ⟨C₀, hC₀, ?_⟩
  intro N hN inst
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [le_div_iff₀ (pow_pos hlogN 2)]
  let twins := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst (Finset.Icc 2 N)
  by_cases hlt : N < max X 2
  · have hcardN : (twins.card : ℝ) ≤ (N : ℝ) := by
      have h1 : twins.card ≤ (Finset.Icc 2 N).card := Finset.card_filter_le _ _
      have h2 : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
      exact_mod_cast h1.trans h2
    have hmono : Real.log (N : ℝ) ≤ Real.log ((max X 2 : ℕ) : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hlt.le)
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log ((max X 2 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogN.le hmono 2
    calc
      (twins.card : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hcardN (sq_nonneg _)
      _ ≤ (N : ℝ) * (Real.log ((max X 2 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hNpos.le
      _ ≤ C₀ * (N : ℝ) := by
          have hrest : 0 ≤ (4096 * CentralSelberg.singular 2 + 18) * (N : ℝ) :=
            mul_nonneg (by linarith) hNpos.le
          linarith
  · have hge : X ≤ N := (le_max_left X 2).trans (by omega : max X 2 ≤ N)
    obtain ⟨y, hy, hlog, herr⟩ := hX N hge
    have hzpos : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
    let D := GoldbachSelberg.denominator 2 (primorial y) (y ^ 8)
    have hD : 0 < D :=
      GoldbachSelberg.denominator_pos 2 (primorial y) (dvd_refl 2) (squarefree_primorial y) hzpos
    have hEu := CentralSelberg.euler_mass 2 y (dvd_refl 2) (by norm_num)
    have hcut := CentralSelberg.retained 2 y (dvd_refl 2) hy
    change (Real.log ((y : ℝ) + 1)) ^ 2 ≤ 2 * CentralSelberg.singular 2 * CentralSelberg.mass 2 y at hEu
    change CentralSelberg.mass 2 y ≤ 2 * D at hcut
    have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (32 * Real.log ((y : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hlogN.le hlog 2
    have hDen : (Real.log (N : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular 2 * D := by
      calc
        (Real.log (N : ℝ)) ^ 2 ≤ (32 * Real.log ((y : ℝ) + 1)) ^ 2 := hsq
        _ = 1024 * (Real.log ((y : ℝ) + 1)) ^ 2 := by ring
        _ ≤ 1024 * (2 * CentralSelberg.singular 2 * CentralSelberg.mass 2 y) :=
          mul_le_mul_of_nonneg_left hEu (by norm_num)
        _ ≤ 1024 * (2 * CentralSelberg.singular 2 * (2 * D)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hcut (by linarith)
        _ = 4096 * CentralSelberg.singular 2 * D := by ring
    have hfirst : ((N : ℝ) / D) * (Real.log (N : ℝ)) ^ 2 ≤
        4096 * CentralSelberg.singular 2 * (N : ℝ) := by
      calc
        ((N : ℝ) / D) * (Real.log (N : ℝ)) ^ 2
            ≤ ((N : ℝ) / D) * (4096 * CentralSelberg.singular 2 * D) :=
          mul_le_mul_of_nonneg_left hDen (by positivity)
        _ = 4096 * CentralSelberg.singular 2 * (N : ℝ) := by field_simp
    have herr1 : (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) *
        (Real.log (N : ℝ)) ^ 2 ≤ 18 * (N : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans herr
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
      linarith
    have hs := twin_card_le_sifted (inst := inst) N y hzpos
    calc
      (twins.card : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ ((N : ℝ) / D + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) *
              (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = ((N : ℝ) / D) * (Real.log (N : ℝ)) ^ 2 +
            (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + (y : ℝ)) *
              (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ 4096 * CentralSelberg.singular 2 * (N : ℝ) + 18 * (N : ℝ) := by exact add_le_add hfirst herr1
      _ ≤ C₀ * (N : ℝ) := by
            have htail : (0 : ℝ) ≤ (Real.log ((max X 2 : ℕ) : ℝ)) ^ 2 * (N : ℝ) := by positivity
            linarith

private lemma one_le_log_log_sq {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ (Real.log (Real.log (N : ℝ))) ^ 2 := by
  have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log (2 : ℝ) := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    norm_num
  have hexp_le : Real.exp 1 ≤ Real.log (N : ℝ) := by
    have hmono : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9, hlog16]
  have hll : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le
    rwa [Real.log_exp] at h
  nlinarith

private lemma nat_le_two_pow_succ (n : ℕ) : n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.pow_add 2 (n + 1) 1, Nat.pow_one]
    omega

private lemma dyadic_step_bound {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcard : ∀ M : ℕ, 2 ≤ M →
      ∀ {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))},
        ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
            (Finset.Icc 2 M)).card : ℝ) ≤
          C₀ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2)
    {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))} (K : ℕ) :
    Finset.sum
      (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
        (Finset.Icc (2 ^ (K + 1) + 1) (2 ^ (K + 2))))
      (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) ≤
      4 * C₀ / (Real.log (2 : ℝ)) ^ 2 *
        (1 / ((K + 1 : ℕ) : ℝ) - 1 / ((K + 2 : ℕ) : ℝ)) := by
  let B := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
    (Finset.Icc (2 ^ (K + 1) + 1) (2 ^ (K + 2)))
  let T := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
    (Finset.Icc 2 (2 ^ (K + 2)))
  have h2pow_ge : 2 ≤ 2 ^ (K + 1) := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ K + 1)
    simpa using h
  have h2pow2_ge : 2 ≤ 2 ^ (K + 2) := by
    rw [Nat.pow_add 2 (K + 1) 1, Nat.pow_one]; omega
  have hsub : B ⊆ T := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hpI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpr⟩
  have hBcard : (B.card : ℝ) ≤ C₀ * ((2 ^ (K + 2) : ℕ) : ℝ) /
      (Real.log ((2 ^ (K + 2) : ℕ) : ℝ)) ^ 2 := by
    have hc : (B.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (hcard (2 ^ (K + 2)) h2pow2_ge)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
  have hterm : ∀ p ∈ B,
      (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ) ≤ 2 / (2 : ℝ) ^ (K + 1) := by
    intro p hp
    have hp1 : 2 ^ (K + 1) ≤ p := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega
    have hpR : (2 : ℝ) ^ (K + 1) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hp2R : (2 : ℝ) ^ (K + 1) ≤ ((p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (K + 1) ≤ p + 2)
    have h1 := one_div_le_one_div_of_le hpow_pos hpR
    have h2 := one_div_le_one_div_of_le hpow_pos hp2R
    have htwo : (1 : ℝ) / (2 : ℝ) ^ (K + 1) + 1 / (2 : ℝ) ^ (K + 1) =
        2 / (2 : ℝ) ^ (K + 1) := by ring
    linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hlog_pow : Real.log ((2 ^ (K + 2) : ℕ) : ℝ) = ((K + 2 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hcast_pow : ((2 ^ (K + 2) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (K + 1) := by
    rw [Nat.pow_add 2 (K + 1) 1, Nat.pow_one]; push_cast; ring
  have htele : 1 / ((K + 2 : ℕ) : ℝ) ^ 2 ≤
      1 / ((K + 1 : ℕ) : ℝ) - 1 / ((K + 2 : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
    have hk2 : ((K + 2 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hk2]
    have hdiff : 1 / ((K + 1 : ℕ) : ℝ) - 1 / (((K + 1 : ℕ) : ℝ) + 1) =
        1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc
    Finset.sum B (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ))
        ≤ Finset.sum B (fun _ => 2 / (2 : ℝ) ^ (K + 1)) := Finset.sum_le_sum hterm
    _ = (B.card : ℝ) * (2 / (2 : ℝ) ^ (K + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₀ * ((2 ^ (K + 2) : ℕ) : ℝ) / (Real.log ((2 ^ (K + 2) : ℕ) : ℝ)) ^ 2) *
          (2 / (2 : ℝ) ^ (K + 1)) :=
        mul_le_mul_of_nonneg_right hBcard (by positivity)
    _ = 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (1 / ((K + 2 : ℕ) : ℝ) ^ 2) := by
        rw [hlog_pow, hcast_pow]; field_simp; ring
    _ ≤ 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 *
          (1 / ((K + 1 : ℕ) : ℝ) - 1 / ((K + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htele (by positivity)

private lemma dyadic_reciprocal_sum_le {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcard : ∀ M : ℕ, 2 ≤ M →
      ∀ {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))},
        ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
            (Finset.Icc 2 M)).card : ℝ) ≤
          C₀ * (M : ℝ) / (Real.log (M : ℝ)) ^ 2)
    {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))} (K : ℕ) :
    Finset.sum
      (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
        (Finset.Icc 2 (2 ^ (K + 1))))
      (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) ≤
      4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (2 - 1 / ((K + 1 : ℕ) : ℝ)) := by
  induction K with
  | zero =>
    have h1 : 2 ^ (0 + 1) = 2 := by norm_num
    have hEmpty : @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
        (Finset.Icc 2 (2 ^ (0 + 1))) = ∅ := by
      rw [h1]
      ext p
      constructor
      · intro hp
        obtain ⟨hpI, _, hp4⟩ := Finset.mem_filter.mp hp
        obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hpI
        have hp2 : p = 2 := by omega
        subst hp2
        exact absurd hp4 (by decide)
      · intro hp
        simp at hp
    rw [hEmpty, Finset.sum_empty]
    have hlog2 : 0 < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    have hfac : (0 : ℝ) ≤ 2 - 1 / ((0 + 1 : ℕ) : ℝ) := by norm_num
    exact mul_nonneg (by positivity) hfac
  | succ K ih =>
    let T1 := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
      (Finset.Icc 2 (2 ^ (K + 1)))
    let B := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
      (Finset.Icc (2 ^ (K + 1) + 1) (2 ^ (K + 2)))
    let T2 := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
      (Finset.Icc 2 (2 ^ (K + 2)))
    have h2pow_ge : 2 ≤ 2 ^ (K + 1) := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ K + 1)
      simpa using h
    have hpow_le : 2 ^ (K + 1) ≤ 2 ^ (K + 2) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : K + 1 ≤ K + 2)
    have hdisj : Disjoint T1 B := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have hunion : T2 = T1 ∪ B := by
      ext p
      simp only [T2, T1, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hpr⟩
        by_cases hle : p ≤ 2 ^ (K + 1)
        · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
      · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
        · exact ⟨⟨h1, h2.trans hpow_le⟩, hpr⟩
        · exact ⟨⟨by omega, h2⟩, hpr⟩
    have hstep := dyadic_step_bound hC₀ hcard (inst := inst) K
    change Finset.sum T2 _ ≤ _
    rw [hunion, Finset.sum_union hdisj]
    calc
      Finset.sum T1 (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) +
          Finset.sum B (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ))
          ≤ 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (2 - 1 / ((K + 1 : ℕ) : ℝ)) +
              4 * C₀ / (Real.log (2 : ℝ)) ^ 2 *
                (1 / ((K + 1 : ℕ) : ℝ) - 1 / ((K + 2 : ℕ) : ℝ)) := by exact add_le_add ih hstep
      _ = 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (2 - 1 / ((K + 1 + 1 : ℕ) : ℝ)) := by
        rw [show ((K + 1 + 1 : ℕ) : ℝ) = ((K + 2 : ℕ) : ℝ) from rfl]
        ring

theorem brun1919_main {inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))} :
    (∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 16 ≤ N →
        ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
            (Finset.Icc 2 N)).card : ℝ) ≤
          C * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2) ∧
    (∃ B : ℝ, 0 < B ∧
      ∀ N : ℕ,
        Finset.sum (@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
            (Finset.Icc 2 N))
          (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) ≤ B) := by
  obtain ⟨C₀, hC₀, hcard⟩ := twin_card_le_div_log_sq
  constructor
  · refine ⟨C₀, hC₀, ?_⟩
    intro N hN
    have h0 := hcard N (by omega : 2 ≤ N) (inst := inst)
    have h1 := one_le_log_log_sq hN
    have hCN : 0 ≤ C₀ * (N : ℝ) := by positivity
    have hnum : C₀ * (N : ℝ) ≤ C₀ * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 :=
      le_mul_of_one_le_right hCN h1
    exact h0.trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))
  · have hlog2 : 0 < Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
    refine ⟨8 * C₀ / (Real.log (2 : ℝ)) ^ 2, by positivity, ?_⟩
    intro N
    have hNpow : N ≤ 2 ^ (N + 1) := nat_le_two_pow_succ N
    let SN := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst (Finset.Icc 2 N)
    let SP := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)) inst
      (Finset.Icc 2 (2 ^ (N + 1)))
    have hsub : SN ⊆ SP := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hpI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hNpow⟩, hpr⟩
    have hsum_le :
        Finset.sum SN (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) ≤
        Finset.sum SP (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hdyad := dyadic_reciprocal_sum_le hC₀ hcard (inst := inst) N
    have hinv_nn : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    have hfac : 2 - 1 / ((N + 1 : ℕ) : ℝ) ≤ 2 := by linarith
    have htop : 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (2 - 1 / ((N + 1 : ℕ) : ℝ)) ≤
        8 * C₀ / (Real.log (2 : ℝ)) ^ 2 := by
      calc
        4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * (2 - 1 / ((N + 1 : ℕ) : ℝ))
            ≤ 4 * C₀ / (Real.log (2 : ℝ)) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 8 * C₀ / (Real.log (2 : ℝ)) ^ 2 := by ring
    exact hsum_le.trans (hdyad.trans htop)

end

end Conjectures.Goldbach.Brun1919Aux

theorem Conjectures.Goldbach.Brun1919TwinPrimesReciprocalConvergence : (letI := Classical.propDecidable;
(∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 16 ≤ N →
    (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℝ) ≤
      C * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ 2 / (Real.log (N : ℝ)) ^ 2) ∧
(∃ B : ℝ, 0 < B ∧
  ∀ N : ℕ,
    Finset.sum ((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2)))
      (fun p : ℕ => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ)) ≤ B)) := by
  exact Conjectures.Goldbach.Brun1919Aux.brun1919_main

import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSieveBounds
import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.Anon12Density.Moments
import Conjectures.Goldbach.Anon12Density.Dispersion
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic

section SmallUpperSection
/-!
# Small sieve for sequence A: upper bound

Adapted from the divisibility setup of `BuchstabSieveBase`'s `siftedSum_z0_lower`.
We use the upper projections of the Gaussian linear sieve and compare its error
with the Type I sum by injecting the good subproducts into the rational moduli.
-/

open scoped BigOperators Classical
open GaussianChen

namespace FouvryIwaniec1997.Density

/-- Upper counterpart of `siftedSum_z0_lower`, uniform in the sieve level and cutoff. -/
lemma siftedSum_z0_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X z0 : ℕ) (D : ℝ),
      16 ≤ X → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      siftedSum X z0 ≤ totalMass X * sieveProdA z0 *
        (1 + sievePhi s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) +
        C * (X : ℝ) ^ (99 / 100 : ℝ) := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, _, htypeI⟩ := typeI_beyond_half
  refine ⟨max Cs Ct, hCs.trans (le_max_left _ _), ?_⟩
  intro X z0 D hX hz0 hzD hDX s
  have hz : (2 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0)
  have hD : 1 < D := by linarith only [hz, hzD]
  have hs : 1 ≤ s := (one_le_div (Real.log_pos (by linarith only [hz] : 1 < (z0 : ℝ)))).2
    (Real.log_le_log (by linarith only [hz]) hzD)
  let L := sieveListII z0
  let ω := multOfLocal omega1Local
  have hmem : ∀ p ∈ L, p ∈ sievePrimesII z0 := fun _ hp => (sortPrimaryPrimes_mem _).1 hp
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec (hmem p hp)).1
  have hnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := by simp [gPrimeFactors_one]
  let A : GaussianInt → ℝ := fun d =>
    ∑ lm ∈ (admissiblePairs X).filter (fun lm => d ∣ elemA z0 lm), pairWeight lm
  let r : GaussianInt → ℝ := fun d => A d - totalMass X * ω d
  have hA : A = fun d => totalMass X * ω d + r d := by funext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (admissiblePairs X) pairWeight
    (fun lm _ => pairWeight_nonneg lm) (elemA z0) D 1 isPrimary_one L hLp hnd hdisj).1
  have hfilt : (admissiblePairs X).filter (fun lm => (1 : GaussianInt) ∣ elemA z0 lm ∧
      ∀ p ∈ L, ¬ p ∣ elemA z0 lm) = (admissiblePairs X).filter (fun lm =>
        ∀ q : ℕ, Nat.Prime q → q < z0 → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) := by
    simpa [L] using (admissible_sift_eq_filter_elemA X z0 (fun _ => True)).symm
  rw [hfilt] at hsift
  change siftedSum X z0 ≤ sieveUpperSum A D 1 L at hsift
  rw [hA, (sieveUpperLower_linear (totalMass X) ω r D 1 L).1,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) D 1 isPrimary_one L hLp hnd hdisj).1,
    show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  refine hsift.trans (add_le_add ?_ ?_)
  · -- Both the pointwise and the Mertens hypotheses follow from the same local bound.
    have hlocal : ∀ p ∈ sievePrimesII z0, 0 ≤ ω p ∧ ω p < 1 ∧
        ω p ≤ if Nat.Prime (gnorm p) then 2 / ((gnorm p : ℝ) - 1) else 1 / (gnorm p : ℝ) := by
      intro p hp
      have hsp := mem_sievePrimesII_spec hp
      have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
      dsimp only [ω]
      rw [multOfLocal_prime _ hsp.1]
      unfold omega1Local
      split_ifs
      · exact ⟨by positivity, (div_lt_one (by linarith only [h5])).2 (by linarith only [h5]),
          div_le_div_of_nonneg_left (by norm_num) (by linarith only [h5]) (sub_le_self _ zero_le_one)⟩
      · exact ⟨le_rfl, zero_lt_one, by positivity⟩
    have hlin' : sieveAPlus ω D L ≤ sieveV ω L *
        (sievePhi s + Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s) :=
      (hlin ω L (fun p hp => le_trans (by decide : 2 ≤ 5)
          (mem_sievePrimesII_spec (hmem p hp)).2.2.1)
        (fun p hp => ⟨(hlocal p (hmem p hp)).1, (hlocal p (hmem p hp)).2.1⟩)
        (sortPrimaryPrimes_pairwise _)
        (hmert z0 ω fun p hp => ⟨(hlocal p hp).1, (hlocal p hp).2.2⟩)
        D z0 hz hzD (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec (hmem p hp)).2.1.le)).1
    have hV : sieveV ω L = sieveProdA z0 :=
      (sieveV_omega_eq z0 1).2.1.trans (sieveV1_eq_sieveProdA z0)
    have hV0 : 0 ≤ sieveProdA z0 := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos z0).le
    have hE := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cs Ct)
        (Real.rpow_nonneg (Real.log_nonneg hD.le) (-(1 / 10 : ℝ)))) (sieveHPlus_pos hs).le) hV0
    unfold sieveAPlus at hlin'
    rw [hV] at hlin'
    rw [mul_assoc (totalMass X) (sieveProdA z0)]
    have hmass : 0 ≤ totalMass X := Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm
    apply mul_le_mul_of_nonneg_left _ hmass
    linarith only [hlin', hE]
  · -- Only split subproducts contribute; their norms occur without multiplicity.
    have hrem := (abs_sieveUpperLower_le r D hD 1 isPrimary_one L hLp hnd hdisj).1
    rw [gnorm_one, Nat.cast_one, one_mul] at hrem
    refine (le_abs_self _).trans (hrem.trans ?_)
    let S := (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D)
    let E := fun n : ℕ => |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X|
    have hred : ∑ d ∈ S, |r d| = ∑ d ∈ S.filter (fun d => IsGoodModulus (gnorm d)), E (gnorm d) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdS : d ∈ subProds 1 (sieveListII z0) := (Finset.mem_filter.1 hd).1
      rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hqd, hω, _⟩ | ⟨hg, hω, _⟩
      · have hbad : ¬ IsGoodModulus (gnorm d) := fun hg => by
          have := hg.2.2 q hq hqd
          omega
        have hzero : A d = 0 := by
          refine Finset.sum_eq_zero fun lm hlm => ?_
          obtain ⟨hlmA, hdvd⟩ := Finset.mem_filter.1 hlm
          obtain ⟨_, _, hl, hm, hcop, _⟩ := mem_admissiblePairs.1 hlmA
          have := prime_dvd_admissible_mod_four hl hm hcop hq
            (hqd.trans ((subProds_dvd_elemA_iff hdS lm).1 hdvd))
          omega
        simp only [r, ω, hzero, hω, mul_zero, sub_zero, abs_zero, if_neg hbad]
      · have hdiv : A d = divMass X (gnorm d) := by
          unfold A divMass
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext lm
          simp only [Finset.mem_filter, subProds_dvd_elemA_iff hdS]
        dsimp only [r, ω, E]
        rw [if_pos hg, hdiv, ← hω, mul_comm (totalMass X)]
    change ∑ d ∈ S, |r d| ≤ _
    rw [hred]
    refine le_trans ?_ ((htypeI X hX).trans (mul_le_mul_of_nonneg_right (le_max_right Cs Ct)
      (by positivity)))
    have hinj : Set.InjOn gnorm (↑(S.filter (fun d => IsGoodModulus (gnorm d))) : Set GaussianInt) :=
      (subProds_sieveListII_inj_gnorm z0).mono fun d hd =>
        (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
    rw [← Finset.sum_image (f := E) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨hd', hg⟩ := Finset.mem_filter.1 hd
    have hlt : (gnorm d : ℝ) < D := (Finset.mem_filter.1 hd').2
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hg.1, Nat.le_floor (hlt.le.trans hDX)⟩, hg⟩

end FouvryIwaniec1997.Density
end SmallUpperSection

section SmallLowerSection
/-!
Lower small-sieve bound for the Gaussian ball (sequence B, before the inert-prime correction).
Adapted from the zero-moment setup of FI's `siftedBall_card_upper` in
`TypeIIGrhSieveBounds`. We use its divisibility and support lemmas directly and take
both lower components (sifting and main term) of GaussianChen's linear sieve.
-/

open scoped BigOperators Classical
open Finset GaussianChen

namespace FouvryIwaniec1997.Density

noncomputable section

/-- Check the linear sieve and Mertens hypotheses together at each prime. -/
private lemma ball_local_bounds {z : ℕ} {p : GaussianInt} (hp : p ∈ sievePrimesII z) :
    (0 ≤ multOfLocal omega0Local p ∧ multOfLocal omega0Local p < 1) ∧
    multOfLocal omega0Local p ≤
      if Nat.Prime (gnorm p) then 2 / ((gnorm p : ℝ) - 1) else 1 / (gnorm p : ℝ) := by
  have h := mem_sievePrimesII_spec hp
  have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast h.2.2.1
  rw [multOfLocal_prime _ h.1]
  unfold omega0Local
  split_ifs
  · have hpos : 0 < (gnorm p : ℝ) := by linarith
    have hlo : 1 / (gnorm p : ℝ) ^ 2 ≤ 2 / (gnorm p : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    have hhi : 2 / (gnorm p : ℝ) - 1 / (gnorm p : ℝ) ^ 2 ≤ 2 / ((gnorm p : ℝ) - 1) :=
      calc
        _ ≤ 2 / (gnorm p : ℝ) := sub_le_self _ (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    exact ⟨⟨sub_nonneg.mpr hlo, hhi.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith)⟩, hhi⟩
  · exact ⟨⟨by positivity, by rw [div_lt_iff₀ (by linarith)]; linarith⟩, le_rfl⟩

private def ballResidual (M z : ℕ) (d : GaussianInt) : ℝ :=
  (∑ _w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z w), (1 : ℝ)) -
    (Real.pi * (M : ℝ) / 4) * multOfLocal omega0Local d

/-- The absolute error on the common support of the two sieve weights. -/
private lemma ballResidual_sum_le :
    ∃ K : ℝ, ∀ (M z : ℕ) (R : ℝ), 16 ≤ M → 1 < R →
      (∑ d ∈ (subProds 1 (sieveListII z)).filter (fun d => (gnorm d : ℝ) < R),
        |ballResidual M z d|) ≤ K * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
  obtain ⟨D, hD, hτ⟩ := card_divisors_le_rpow (ε := 1 / 10) (by norm_num)
  refine ⟨40 * D ^ 2, ?_⟩
  intro M z R hM hR
  have hR0 : 0 < R := by linarith
  have hgeom : 10 * Real.sqrt (M : ℝ) + 29 ≤ 40 * Real.sqrt (M : ℝ) := by
    have hroot : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by omega : 1 ≤ M)
    linarith
  let S := (subProds 1 (sieveListII z)).filter (fun d => (gnorm d : ℝ) < R)
  let E := D ^ 2 * R ^ (1 / 5 : ℝ) * (40 * Real.sqrt (M : ℝ))
  have hpoint : ∀ d ∈ S, |ballResidual M z d| ≤ E := by
    intro d hd
    obtain ⟨hdS, hdR⟩ := Finset.mem_filter.mp hd
    have hf : (oddEvenBall M).filter (fun w => d ∣ elemII z w) =
        (oddEvenBall M).filter (fun w => gnorm d ∣ gnorm w) := by
      ext w
      simp only [Finset.mem_filter, subProds_dvd_elemII_iff hdS]
    rw [ballResidual, Finset.sum_const, nsmul_eq_mul, mul_one, hf]
    have hn : 1 ≤ gnorm d :=
      (gnorm_pos_iff d).2 (isPrimary_ne_zero (subProds_sieveListII_spec hdS).1)
    have ht : ((Nat.divisors (gnorm d)).card : ℝ) ≤ D * R ^ (1 / 10 : ℝ) :=
      (hτ _ hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hdR.le (by norm_num)) hD.le)
    have ht2 := pow_le_pow_left₀ (by positivity) ht 2
    rw [mul_pow, sq (R ^ (1 / 10 : ℝ)), ← Real.rpow_add hR0,
      show (1 / 10 : ℝ) + 1 / 10 = 1 / 5 by norm_num] at ht2
    exact (oddEvenBall_dvd_gnorm_card_err M z hdS).trans
      (mul_le_mul ((three_pow_gPrimeFactors_le_divisors_sq hdS).trans ht2)
        hgeom (by positivity) (by positivity))
  calc
    (∑ d ∈ S, |ballResidual M z d|) ≤ ∑ _d ∈ S, E := Finset.sum_le_sum hpoint
    _ = (S.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R * E := mul_le_mul_of_nonneg_right (card_subProds_lt_le z R hR.le)
      (by dsimp only [E]; positivity)
    _ = 40 * D ^ 2 * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add hR0, Real.rpow_one]
      dsimp only [E]
      ring

/-- Lower counterpart of FI's `siftedBall_card_upper`, with the same range and error scale. -/
theorem siftedBall_card_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M z_sieve : ℕ) (R : ℝ),
      16 ≤ M → 5 ≤ z_sieve → (z_sieve : ℝ) ≤ R →
      let s := Real.log R / Real.log (z_sieve : ℝ)
      (Real.pi * (M : ℝ) / 4) * sieveV0 z_sieve *
          (1 - sievePsi s - C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) -
        C * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ) ≤
      ((siftedBall M z_sieve).card : ℝ) := by
  obtain ⟨B, hB, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds B hB
  obtain ⟨K, hK⟩ := ballResidual_sum_le
  let C := max Cs K
  refine ⟨C, hCs.trans (le_max_left _ _), ?_⟩
  intro M z R hM hz hzR s
  have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
  have hR : 1 < R := by linarith
  let X := Real.pi * (M : ℝ) / 4
  let L := sieveListII z
  let ω := multOfLocal omega0Local
  have hmem : ∀ p ∈ L, p ∈ sievePrimesII z := fun _ hp => (sortPrimaryPrimes_mem _).1 hp
  have hp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec (hmem p hp)).1
  have hnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := by simp [gPrimeFactors_one]
  have hmain : X * sieveV0 z *
      (1 - sievePsi s - C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      X * sieveGMinus ω R L := by
    have hA := (hlin ω L
      (fun p h => le_trans (by decide : 2 ≤ 5) (mem_sievePrimesII_spec (hmem p h)).2.2.1)
      (fun p h => (ball_local_bounds (hmem p h)).1) (sortPrimaryPrimes_pairwise _)
      (hmert z ω fun _ h => ⟨(ball_local_bounds h).1.1, (ball_local_bounds h).2⟩)
      R z hz2 hzR (fun p h => by exact_mod_cast (mem_sievePrimesII_spec (hmem p h)).2.1.le)).2
    unfold sieveAMinus at hA
    rw [(sieveV_omega_eq z 1).1] at hA
    change sieveV0 z - sieveGMinus ω R L ≤ sieveV0 z *
      (sievePsi s + Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) at hA
    have hc : Cs * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤
        C * (Real.log R) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cs K)
        (Real.rpow_nonneg (Real.log_nonneg hR.le) _)) (sieveHMinus_pos s).le
    rw [mul_assoc X]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [X]; positivity)
    linarith only [hA, mul_le_mul_of_nonneg_left hc (sieveV0_pos z).le]
  have herr : -(C * R ^ (6 / 5 : ℝ) * Real.sqrt (M : ℝ)) ≤
      sieveLowerSum (ballResidual M z) R 1 L := by
    have h := (abs_sieveUpperLower_le (ballResidual M z) R hR 1 isPrimary_one L hp hnd hdisj).2
    rw [gnorm_one, Nat.cast_one, one_mul] at h
    have hR0 : 0 < R := by linarith
    exact (abs_le.mp ((h.trans (hK M z R hM hR)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right Cs K)
        (by positivity)) (by positivity)))).1
  have hs := (sieveUpperLower_sift_bounds (oddEvenBall M) (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) (elemII z) R 1 isPrimary_one L hp hnd hdisj).2
  have hsplit : (fun d : GaussianInt =>
      ∑ _w ∈ (oddEvenBall M).filter (fun w => d ∣ elemII z w), (1 : ℝ)) =
      fun d => X * ω d + ballResidual M z d := by
    funext d
    dsimp only [ballResidual, X, ω]
    ring
  rw [← siftedBall_eq_filter_elemII M z, Finset.sum_const, nsmul_eq_mul, mul_one,
    hsplit, (sieveUpperLower_linear X ω (ballResidual M z) R 1 L).2,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega0Local) R 1 isPrimary_one L hp hnd hdisj).2,
    show ω 1 = 1 from multOfLocal_one _, one_mul] at hs
  rw [sub_eq_add_neg]
  exact (add_le_add hmain herr).trans hs

end

end FouvryIwaniec1997.Density
end SmallLowerSection

section OuterBudgetSection
/-! Budget for comparing the two outer sieves. Normalize both main terms
by X V₀(z), not by Y V₀(z), so the radius error is explicit. -/

namespace FouvryIwaniec1997.Density
open Real

theorem outer_sandwich {f m u v r s a d e : ℝ} (hm : 0 ≤ m)
    (hu : u + v ≤ e) (hl : r + s ≤ e)
    (hup : f ≤ m * (1 + u + v) + a) (hlo : m * (1 - r - s) - d ≤ f)
    {η : ℝ} (ha : a ≤ η) (hd : d ≤ η) : |f - m| ≤ m * e + η := by
  rw [abs_le]
  constructor
  · linarith only [hlo, hd, mul_le_mul_of_nonneg_left hl hm]
  · linarith only [hup, ha, mul_le_mul_of_nonneg_left hu hm]

private lemma outer_center {m r y b ε : ℝ}
    (hr : |r| ≤ 2) (hb : |b| ≤ 2) (hm : |m - π / 8| ≤ ε)
    (hby : |r - b| ≤ ε) (hy : |y - 1| ≤ ε) :
    |m * r - b / 2 * (π / 4 * y)| ≤ 4 * ε := by
  have hπ : |π / 8| ≤ 1 / 2 := by rw [abs_of_pos (by positivity)]; linarith [pi_lt_four]
  have h₁ : |(m - π / 8) * r| ≤ ε * 2 := by
    rw [abs_mul]; exact mul_le_mul hm hr (abs_nonneg _) ((abs_nonneg _).trans hm)
  have h₂ : |(r - b) * (π / 8)| ≤ ε * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul hby hπ (abs_nonneg _) ((abs_nonneg _).trans hm)
  have h₃ : |(y - 1) * b * (π / 8)| ≤ ε * 2 * (1 / 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hy hb (abs_nonneg _) ((abs_nonneg _).trans hm)) hπ
      (abs_nonneg _) (by have := (abs_nonneg _).trans hm; positivity)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem outer_comparison {f g m r y b W ε η : ℝ}
    (hb : 0 < b) (hb' : b ≤ 3 / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hW : 0 ≤ W) (hbudget : ε * W ≤ 6 * η)
    (hm : |m - π / 8| ≤ ε) (hr : |r - b| ≤ ε) (hy : |y - 1| ≤ ε)
    (hf : |f - m * r * W| ≤ m * r * W * ε + η)
    (hg : |g - π / 4 * y * W| ≤ π / 4 * y * W * ε + 2 * η) :
    |f - b / 2 * g| ≤ 60 * η := by
  have hr' : |r| ≤ 2 := by rw [abs_le]; have := abs_le.mp hr; constructor <;> linarith
  have hb2 : |b| ≤ 2 := by rw [abs_of_pos hb]; linarith
  have hcenter := outer_center hr' hb2 hm hr hy
  have hm' : |m| ≤ 1 := by
    rw [abs_le]; have := abs_le.mp hm; constructor <;> linarith [pi_lt_four, pi_pos]
  have hmr : m * r ≤ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hm' hr' (abs_nonneg _) zero_le_one
  have hpy : π / 4 * y ≤ 2 := by
    have hy2 : y ≤ 2 := by linarith [(abs_le.mp hy).2]
    linarith only [mul_le_mul_of_nonneg_left hy2 pi_pos.le, pi_lt_four]
  have hη : 0 ≤ η := by linarith [mul_nonneg hε hW]
  have hf' : |f - m * r * W| ≤ 13 * η := by
    refine hf.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hmr (mul_nonneg hε hW), hbudget]
  have hg' : |g - π / 4 * y * W| ≤ 14 * η := by
    refine hg.trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpy (mul_nonneg hε hW), hbudget]
  have hc := mul_le_mul_of_nonneg_right hcenter hW
  rw [← abs_of_nonneg hW, ← abs_mul] at hc
  rw [abs_of_nonneg hW] at hc
  have hbg := mul_le_mul_of_nonneg_left hg' (show 0 ≤ b / 2 by positivity)
  rw [abs_le] at hf' hc ⊢
  rw [← abs_of_pos (show 0 < b / 2 by positivity), ← abs_mul, abs_of_pos (show 0 < b / 2 by positivity), abs_le] at hbg
  constructor <;> linarith only [hf'.1, hf'.2, hc.1, hc.2, hbg.1, hbg.2,
    hbudget, mul_le_mul_of_nonneg_right hb' hη, hη]

end FouvryIwaniec1997.Density
end OuterBudgetSection

section OuterMassSection
/-! Normalized FI97 mass and power-saving errors in the two outer sieves. -/

open scoped Topology
open Filter

namespace FouvryIwaniec1997.Density

-- Adapted from Anon12Density.WindowReal.window_log_bound and
-- Anon12Density.ShellGrowth.shellGrowth_log, with a variable target coefficient.
private lemma outer_log_small {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * Real.log X ^ k < δ * (X : ℝ) ^ r := by
  have h : Tendsto (fun X : ℕ => Real.log X ^ k / (X : ℝ) ^ r) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h'.comp tendsto_natCast_atTop_atTop
  have ht := h.const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (gt_mem_nhds hδ)] with X hX he
  change C * (Real.log X ^ k / (X : ℝ) ^ r) < δ at he
  rwa [← mul_div_assoc, div_lt_iff₀ (by positivity)] at he

private lemma outer_sublinear {s δ : ℝ} (hs : s < 1) (hδ : 0 < δ) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ s * Real.log X ^ k < δ * X := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), outer_log_small (sub_pos.mpr hs) hδ C k]
    with X hX he
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ = C * Real.log X ^ k * (X : ℝ) ^ s := mul_right_comm _ _ _
    _ < δ * (X : ℝ) ^ (1 - s) * (X : ℝ) ^ s :=
      mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hx _)
    _ = δ * X := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

/-- Normalize the FI97 TypeISmallD mass estimate by the radius parameter. -/
theorem tendsto_total_mass :
    Tendsto (fun X : ℕ => totalMass X / (X : ℝ)) atTop (𝓝 (Real.pi / 8)) := by
  obtain ⟨C, _, hC⟩ := totalMass_asymp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    outer_sublinear (show (3 / 4 : ℝ) < 1 by norm_num) hε C 3] with X hX he
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.dist_eq, div_sub' hx.ne', mul_comm (X : ℝ) (Real.pi / 8), abs_div,
    abs_of_pos hx, div_lt_iff₀ hx]
  exact lt_of_le_of_lt (hC X hX) he

-- The +1 puts the cutoff above x^r, and taking the integer square root costs at most a factor two.
private lemma outer_sqrt_cut {x r : ℝ} (hx : 0 < x) :
    x ^ (r * (1 / 2 : ℝ)) ≤ 2 * (Nat.sqrt (⌊x ^ r⌋₊ + 1) : ℝ) := by
  let z := ⌊x ^ r⌋₊ + 1
  have hcut : x ^ r ≤ (z : ℝ) := by
    simp only [z, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hs : (1 : ℝ) ≤ Nat.sqrt z := by
    exact_mod_cast (show 1 ≤ Nat.sqrt z from Nat.sqrt_pos.mpr (Nat.succ_pos _))
  calc
    _ = Real.sqrt (x ^ r) := by rw [Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hcut
    _ ≤ (Nat.sqrt z : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
    _ ≤ 2 * (Nat.sqrt z : ℝ) := by linarith only [hs]

/-- A common error scale for the actual and model outer sieves, uniformly in Y. -/
theorem outer_power_error {A : ℝ} (ha : 0 < A) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      let D := (X : ℝ) ^ (1 / 4 : ℝ)
      let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
      let T := (X : ℝ) / Real.log X
      C * (X : ℝ) ^ (99 / 100 : ℝ) ≤ 1 / A * T ∧
        (∀ Y : ℕ, Y ≤ 3 * X → C * D ^ (6 / 5 : ℝ) * Real.sqrt Y ≤ 1 / A * T ∧
          80 * (Y : ℝ) / Nat.sqrt z ≤ 1 / A * T ∧ 100 * (Y : ℝ) / z ≤ 1 / A * T) := by
  have hA : 0 < 1 / A := by positivity
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    outer_sublinear (show (99 / 100 : ℝ) < 1 by norm_num) hA C 1,
    outer_sublinear (show (4 / 5 : ℝ) < 1 by norm_num) hA (2 * |C|) 1,
    outer_log_small (show 0 < 1 / A * (1 / 2 : ℝ) by positivity) hA 600 1]
    with X hX hactual hmodel hcut
  rw [pow_one] at hactual hmodel hcut
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  refine ⟨?_, fun Y hY => ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hL]
    exact hactual.le
  have hy : (Y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hY
  constructor
  · have hroot : Real.sqrt Y ≤ 2 * Real.sqrt X := by
      rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hx0.le]
      exact ⟨by positivity, by linarith only [hy, hx0]⟩
    calc
      _ ≤ |C| * ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (6 / 5 : ℝ) * (2 * Real.sqrt X) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hroot
          (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * |C| * (X : ℝ) ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow,
          show (4 / 5 : ℝ) = 1 / 4 * (6 / 5) + 1 / 2 by norm_num, Real.rpow_add hx0]
        ring
      _ ≤ 1 / A * ((X : ℝ) / Real.log X) := by
        rw [← mul_div_assoc, le_div_iff₀ hL]
        exact hmodel.le
  let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
  have hs : (0 : ℝ) < Nat.sqrt z := by
    exact_mod_cast (show 0 < Nat.sqrt z from Nat.sqrt_pos.mpr (Nat.succ_pos _))
  have hscale : 300 * Real.log X ≤ 1 / A * (Nat.sqrt z : ℝ) := by
    have hb : (X : ℝ) ^ (1 / A * (1 / 2 : ℝ)) ≤ 2 * (Nat.sqrt z : ℝ) := outer_sqrt_cut hx0
    linarith only [hcut, mul_le_mul_of_nonneg_left hb hA.le]
  have htail : 100 * (Y : ℝ) / Nat.sqrt z ≤ 1 / A * ((X : ℝ) / Real.log X) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hs hL]
    linarith only [mul_le_mul_of_nonneg_right hy hL.le,
      mul_le_mul_of_nonneg_right hscale hx0.le]
  constructor
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (80 : ℝ) ≤ 100) (Nat.cast_nonneg Y)) hs.le).trans htail
  · have hsz : (Nat.sqrt z : ℝ) ≤ z := by exact_mod_cast Nat.sqrt_le_self z
    exact (div_le_div_of_nonneg_left (show 0 ≤ 100 * (Y : ℝ) by positivity) hs hsz).trans htail

end FouvryIwaniec1997.Density
end OuterMassSection

section OuterRateSection
/-! Adapted from Anon12Density.SieveRate (including its private factorial lemma).
The sieve envelopes come from GaussianChenRepresentation.GaussianLinearSieve.
For the strict cutoff ⌊X^(1/A)⌋ + 1, use X^(2/A) as an upper bound instead. -/


open Filter GaussianChen
open scoped Topology

namespace FouvryIwaniec1997.Density

private lemma outerRate_cutoff {x A : ℝ} {S : ℕ} (hx : 1 ≤ x) (hS : 4 ≤ (S : ℝ))
    (hA : A = 8 * (S : ℝ)) (ht : 5 ≤ x ^ (1 / A)) :
    let z := ⌊x ^ (1 / A)⌋₊ + 1
    5 ≤ z ∧ (z : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ Real.log x ≤ A * Real.log (z : ℝ) ∧
      (S : ℝ) ≤ Real.log (x ^ (1 / 4 : ℝ)) / Real.log (z : ℝ) := by
  let t := x ^ (1 / A)
  let z := ⌊t⌋₊ + 1
  change 5 ≤ t at ht
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hA0 : 0 < A := by linarith only [hA, hS]
  have hcast : (z : ℝ) = (⌊t⌋₊ : ℝ) + 1 := by
    unfold z
    rw [Nat.cast_add, Nat.cast_one]
  have htz : t < (z : ℝ) := by
    rw [hcast]
    exact Nat.lt_floor_add_one t
  have hz5 : 5 ≤ z := by exact_mod_cast ht.trans htz.le
  have hz2 : (z : ℝ) ≤ x ^ (2 / A) := by
    calc
      (z : ℝ) ≤ t + 1 := by
        rw [hcast]
        exact add_le_add (Nat.floor_le (by linarith only [ht] : 0 ≤ t)) le_rfl
      _ ≤ t * t := by nlinarith only [ht, sq_nonneg (t - 1)]
      _ = x ^ (2 / A) := by
        unfold t
        rw [← Real.rpow_add hx0, ← add_div, show (1 : ℝ) + 1 = 2 by norm_num]
  have he : 2 / A ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hA0]
    linarith only [hS, hA]
  refine ⟨hz5, hz2.trans (Real.rpow_le_rpow_of_exponent_le hx he), ?_, ?_⟩
  · have hl := Real.log_le_log (Real.rpow_pos_of_pos hx0 (1 / A)) htz.le
    rw [Real.log_rpow hx0] at hl
    calc
      Real.log x = A * (1 / A * Real.log x) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hA0.ne', one_mul]
      _ ≤ A * Real.log (z : ℝ) := mul_le_mul_of_nonneg_left hl hA0.le
  · have hz1 : 1 < (z : ℝ) := by linarith only [ht, htz]
    apply (le_div_iff₀ (Real.log_pos hz1)).2
    have hl := Real.log_le_log (zero_lt_one.trans hz1) hz2
    rw [Real.log_rpow hx0] at hl ⊢
    have hcancel : (S : ℝ) * (2 / A) = 1 / 4 := by
      rw [← mul_div_assoc, div_eq_div_iff hA0.ne' (by norm_num : (4 : ℝ) ≠ 0), hA]
      ring
    calc
      (S : ℝ) * Real.log (z : ℝ) ≤ (S : ℝ) * (2 / A * Real.log x) :=
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg S)
      _ = 1 / 4 * Real.log x := by rw [← mul_assoc, hcancel]

private lemma outerRate_factorial {S : ℕ} {s E : ℝ} (hS : 4 ≤ (S : ℝ))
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

/-- Both outer sieve rates at level X^(1/4) with the strict small-prime cutoff. -/
theorem outer_rate {S : ℕ} (hs : 4 ≤ S) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ X : ℕ in atTop,
      let A := 8 * (S : ℝ)
      let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
      let D := (X : ℝ) ^ (1 / 4 : ℝ)
      let s := Real.log D / Real.log (z : ℝ)
      5 ≤ z ∧ (z : ℝ) ≤ D ∧ Real.log X ≤ A * Real.log (z : ℝ) ∧
      sievePhi s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHPlus s ≤ 5 / (S.factorial : ℝ) ∧
      sievePsi s + C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤ 5 / (S.factorial : ℝ) := by
  let A := 8 * (S : ℝ)
  have hS4 : (4 : ℝ) ≤ S := by exact_mod_cast hs
  have hA : 0 < A := by unfold A; linarith only [hS4]
  have hX : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / A)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos zero_lt_one hA)).comp hX
  have hD : Tendsto (fun X : ℕ => Real.log ((X : ℝ) ^ (1 / 4 : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hX)
  have he : Tendsto (fun X : ℕ => C * (Real.log ((X : ℝ) ^ (1 / 4 : ℝ))) ^ (-(1 / 10 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hD).const_mul C
  filter_upwards [hX.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop 5),
    hD.eventually (eventually_ge_atTop 0),
    he.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (S.factorial : ℝ)))]
    with X hx ht5 hlog hsmall
  obtain ⟨hz, hzD, hlogz, hsieve⟩ := outerRate_cutoff (A := A) hx hS4 rfl ht5
  exact ⟨hz, hzD, hlogz, outerRate_factorial hS4 hsieve
    (mul_nonneg hc.le (Real.rpow_nonneg hlog _)) hsmall⟩

end FouvryIwaniec1997.Density
end OuterRateSection

section OuterParamsSection
open Filter Real Topology
namespace FouvryIwaniec1997.Density

/-- The integer radii stay in the admissible interval before any limiting argument. -/
lemma radii_order {X H : ℕ} (hx : 48 ≤ X) (hh : 1 ≤ H) :
    let L := X * H / (H + 1)
    let R := X + X / H + 1
    X / 2 ≤ L ∧ L ≤ X ∧ X ≤ R ∧ R ≤ 3 * X ∧ X ≤ 3 * L ∧ 16 ≤ L := by
  have hlo : X / 2 ≤ X * H / (H + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
    calc
      _ ≤ X / 2 * (2 * H) := Nat.mul_le_mul_left _ (by omega)
      _ = X / 2 * 2 * H := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right H (Nat.div_mul_le_self X 2)
  have hhi : X * H / (H + 1) ≤ X := by
    calc
      _ ≤ X * (H + 1) / (H + 1) := Nat.div_le_div_right (Nat.mul_le_mul_left X (Nat.le_succ _))
      _ = X := Nat.mul_div_cancel _ (Nat.succ_pos _)
  have := Nat.div_le_self X H
  exact ⟨hlo, hhi, (Nat.le_add_right X (X / H)).trans (Nat.le_succ _),
    by omega, by omega, by omega⟩

theorem eventually_radius_close {A : ℝ} {H : ℕ} (ha : 100 ≤ A) (hh : 1 ≤ H)
    (hH : A ^ 3 ≤ (H : ℝ)) :
    ∀ᶠ X : ℕ in atTop, |((X * H / (H + 1) : ℕ) : ℝ) / X - 1| ≤ 1 / A ^ 2 ∧
      |((X + X / H + 1 : ℕ) : ℝ) / X - 1| ≤ 1 / A ^ 2 := by
  have ha0 : 0 < A := by linarith
  have ha2 : A ^ 2 < (H : ℝ) := lt_of_lt_of_le
    (by rw [pow_succ A 2]; exact lt_mul_of_one_lt_right (by positivity) (by linarith)) hH
  have hh0 : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H from hh)
  obtain ⟨hl, hr⟩ := tendsto_radius_ratios H hh
  have h₁ : |(H : ℝ) / (H + 1) - 1| < 1 / A ^ 2 := by
    rw [show (H : ℝ) / (H + 1) - 1 = -(1 / ((H : ℝ) + 1)) by field_simp; ring,
      abs_neg, abs_of_pos (by positivity)]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h₂ : |1 + 1 / (H : ℝ) - 1| < 1 / A ^ 2 := by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    exact one_div_lt_one_div_of_lt (by positivity) ha2
  exact ((hl.sub_const 1).abs.eventually (ge_mem_nhds h₁)).and
    ((hr.sub_const 1).abs.eventually (ge_mem_nhds h₂))

-- As in VarianceBox.eventually_box_sqrt_error, dominate S² by 4^S.
theorem eventually_outer_factorial : ∀ᶠ S : ℕ in atTop,
    100 ≤ 8 * (S : ℝ) ∧ 4 ≤ S ∧ 5 / (S.factorial : ℝ) ≤ 1 / (8 * (S : ℝ)) ^ 2 := by
  filter_upwards [eventually_ge_atTop 13,
    FloorSemiring.eventually_mul_pow_lt_factorial_sub (320 : ℝ) 4 0] with S hs hf
  have hs' : (13 : ℝ) ≤ S := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < S := by linarith
  have htwo : (S : ℝ) ≤ 2 ^ S := by exact_mod_cast S.lt_two_pow_self.le
  have hsq : (S : ℝ) ^ 2 ≤ 4 ^ S := by
    calc
      _ ≤ ((2 : ℝ) ^ S) ^ 2 := by gcongr
      _ = 4 ^ S := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  refine ⟨by linarith, by omega, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : 320 * (S : ℝ) ^ 2 ≤ (S.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 320)).trans hf.le
  linarith only [ht]

end FouvryIwaniec1997.Density
end OuterParamsSection

section OuterRawSection
/-! Use one outer level for both columns. The level is a fourth power
root of the ambient radius, so both kinds of remainder have power savings. -/

open Filter Real GaussianChen
namespace FouvryIwaniec1997.Density

theorem eventually_outer_raw {S : ℕ} (hs : 4 ≤ S) :
    ∀ᶠ X : ℕ in atTop, let A := 8 * (S : ℝ)
    let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
    let e := 5 / (S.factorial : ℝ)
    let η := 1 / A * ((X : ℝ) / log X)
    let f := totalMass X * sieveProdA z
    log X ≤ A * log z ∧ |siftedSum X z - f| ≤ f * e + η ∧
      ∀ Y : ℕ, 16 ≤ Y → Y ≤ 3 * X →
        let g := π * Y / 4 * sieveV0 z
        |((ballSifted Y z).card : ℝ) - g| ≤ g * e + 2 * η := by
  obtain ⟨C₁, hc₁, ha₁⟩ := siftedSum_z0_upper
  obtain ⟨C₂, hc₂, ha₂⟩ := siftedSum_z0_lower
  obtain ⟨C₃, hc₃, hb₁⟩ := siftedBall_card_upper
  obtain ⟨C₄, hc₄, hb₂⟩ := siftedBall_card_lower
  let A := 8 * (S : ℝ)
  have hs0 : 0 < S := by omega
  have ha : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop 16, outer_rate hs C₁ (zero_lt_one.trans_le hc₁),
    outer_rate hs C₂ (zero_lt_one.trans_le hc₂), outer_rate hs C₃ (zero_lt_one.trans_le hc₃),
    outer_rate hs C₄ (zero_lt_one.trans_le hc₄), outer_power_error ha C₁,
    outer_power_error ha C₂, outer_power_error ha C₃, outer_power_error ha C₄]
    with X hx h₁ h₂ h₃ h₄ p₁ p₂ p₃ p₄
  let D := (X : ℝ) ^ (1/4 : ℝ)
  let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
  have hz : 5 ≤ z := h₁.1
  have hD : (z : ℝ) ≤ D := h₁.2.1
  have hDX : D ≤ (X : ℝ) ^ (56 / 100 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hf : 0 ≤ totalMass X * sieveProdA z := by
    rw [← sieveV1_eq_sieveProdA]
    exact mul_nonneg (Finset.sum_nonneg fun p _ => pairWeight_nonneg p) (sieveV1_pos z).le
  refine ⟨h₁.2.2.1, outer_sandwich hf h₁.2.2.2.1 h₂.2.2.2.2
    (ha₁ X z D hx hz hD hDX) (ha₂ X z D hx hz hD hDX) p₁.1 p₂.1, ?_⟩
  intro Y hy hyx
  have hg : 0 ≤ π * Y / 4 * sieveV0 z := mul_nonneg (by positivity) (sieveV0_pos z).le
  have hgs := outer_sandwich hg h₃.2.2.2.1 h₄.2.2.2.2 (hb₁ Y z D hy hz hD)
    (hb₂ Y z D hy hz hD) (p₃.2 Y hyx).1 (p₄.2 Y hyx).1
  obtain ⟨hi, hi'⟩ := siftedBall_card_sub_ballSifted_card Y z hz
  have hi'' := hi'.trans (p₃.2 Y hyx).2.1
  rw [abs_le] at hgs ⊢
  constructor <;> linarith only [hi, hi'', hgs.1, hgs.2]

end FouvryIwaniec1997.Density
end OuterRawSection

section OuterCompareSection
open Filter Real Topology
namespace FouvryIwaniec1997.Density

private lemma outer_scale {A X L l v : ℝ} (ha : 0 < A) (hx : 0 < X) (hl : 0 < L)
    (hl' : 0 < l) (hL : L ≤ A * l) (hv : v ≤ 6 / l) :
    1 / A ^ 2 * (X * v) ≤ 6 * (1 / A * (X / L)) := by
  have h : v ≤ 6 * A / L := hv.trans (by
    rw [div_le_div_iff₀ hl' hl]; linarith only [hL])
  calc
    _ ≤ 1 / A ^ 2 * (X * (6 * A / L)) := by gcongr
    _ = _ := by field_simp

/-- Compare with every nearby radius, using the same bias as the middle band. -/
theorem eventually_outer_compare {S : ℕ} {b : ℝ} (hs : 4 ≤ S)
    (ha : 100 ≤ 8 * (S : ℝ)) (he : 5 / (S.factorial : ℝ) ≤ 1 / (8 * (S : ℝ)) ^ 2)
    (hb : 0 < b) (hb' : b ≤ 3 / 2)
    (hlim : Tendsto (fun z => sieveV1 z / sieveV0 z) atTop (𝓝 b)) :
    ∀ᶠ X : ℕ in atTop, let A := 8 * (S : ℝ)
    let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
    ∀ Y : ℕ, 16 ≤ Y → Y ≤ 3 * X → |(Y : ℝ) / X - 1| ≤ 1 / A ^ 2 →
      |siftedSum X z - b / 2 * (ballSifted Y z).card| ≤ 60 * (1 / A * ((X : ℝ) / log X)) := by
  let A := 8 * (S : ℝ)
  let ε := 1 / A ^ 2
  have ha0 : 0 < A := by unfold A; linarith
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 / 2 := by
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    change 100 ≤ A at ha
    nlinarith
  obtain ⟨K, _, hv⟩ := sieveProdB_upper
  have ht : Tendsto (fun X : ℕ => ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun X => Nat.le_succ _) ?_
    exact tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by positivity : 0 < 1 / A)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, eventually_outer_raw hs,
    ht.eventually (eventually_ge_atTop K), Metric.tendsto_nhds.mp (hlim.comp ht) ε hε,
    Metric.tendsto_nhds.mp tendsto_total_mass ε hε] with X hx hraw hk hr hm
  dsimp only
  intro Y hy hyx hnear
  let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
  have hx' : (1 : ℝ) < X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx'
  have hL := log_pos hx'
  have hv0 := sieveV0_pos z
  obtain ⟨_, _, hv', hlog⟩ := hv z hk
  have hbgt := outer_scale ha0 hx0 hL (by linarith : 0 < log z) hraw.1 hv'
  rw [Real.dist_eq] at hr hm
  have hfeq : totalMass X / (X : ℝ) * (sieveV1 z / sieveV0 z) * (X * sieveV0 z) =
      totalMass X * sieveProdA z := by rw [← sieveV1_eq_sieveProdA]; field_simp
  have hgeq : π / 4 * ((Y : ℝ) / X) * (X * sieveV0 z) = π * Y / 4 * sieveV0 z := by
    field_simp
  refine outer_comparison (W := (X : ℝ) * sieveV0 z) hb hb' hε.le hε' (by positivity)
    hbgt hm.le (show |sieveV1 z / sieveV0 z - b| ≤ ε from hr.le) hnear ?_ ?_
  · rw [hfeq]
    have hf : 0 ≤ totalMass X * sieveProdA z := by
      rw [← sieveV1_eq_sieveProdA]
      exact mul_nonneg (Finset.sum_nonneg fun p _ => pairWeight_nonneg p) (sieveV1_pos z).le
    exact hraw.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left he hf) le_rfl)
  · rw [hgeq]
    exact (hraw.2.2 Y hy hyx).trans (add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl)

end FouvryIwaniec1997.Density
end OuterCompareSection

section GlobalBoundSection
/-! The sieve depth is fixed first. Its threshold on X may depend on the
mesh denominator, chosen here after the depth. The bias never changes. -/

open Filter Real Topology
namespace FouvryIwaniec1997.Density

set_option maxHeartbeats 600000 in
theorem eventually_global_bound {b : ℝ} (hb : 0 < b) (hb' : b ≤ 3 / 2)
    (hlim : Tendsto (fun z => sieveV1 z / sieveV0 z) atTop (𝓝 b)) (hd : ShellDispersion b) :
    ∀ᶠ S : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      |siftedSum X (Nat.sqrt X + 1) - b * ((X : ℝ) / log X)| ≤
        130562 / (8 * (S : ℝ)) * ((X : ℝ) / log X) := by
  filter_upwards [eventually_outer_factorial] with S hS
  obtain ⟨ha, hs, he⟩ := hS
  let A := 8 * (S : ℝ)
  have ha0 : 0 < A := by unfold A; linarith
  obtain ⟨H, hH⟩ := exists_nat_gt (A ^ 3)
  have hh : 1 ≤ H := Nat.cast_pos.mp (lt_trans (by positivity : 0 < A ^ 3) hH)
  filter_upwards [eventually_ge_atTop 48, eventually_middle_bound ha hh hH.le hb hb' hd,
    eventually_radius_close ha hh hH.le, eventually_outer_compare hs ha he hb hb' hlim,
    eventually_thin_recip ha, eventually_thin_actual ha, eventually_thin_model ha,
    eventually_radius_ends ha0 hb hh, outer_power_error ha0 1]
    with X hx hm hnear hout hrec hact hmodel hend hpow
  let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
  let L := X * H / (H + 1)
  let R := X + X / H + 1
  let T := (X : ℝ) / log X
  have hlog := log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have ht : 0 ≤ T := by unfold T; positivity
  obtain ⟨w, hz, hzw, hw, hw' , hmid⟩ := hm
  obtain ⟨hL, hLX, hXR, hR, hXL, h16⟩ := radii_order hx hh
  have hqL : w ≤ Nat.sqrt L + 1 := hw'.trans (Nat.succ_le_succ (Nat.sqrt_le_sqrt hL))
  have hq : w ≤ Nat.sqrt X + 1 := hqL.trans (Nat.succ_le_succ (Nat.sqrt_le_sqrt hLX))
  have hqR : w ≤ Nat.sqrt R + 1 := hq.trans (Nat.succ_le_succ (Nat.sqrt_le_sqrt hXR))
  have hL3 : L ≤ 3 * X := hLX.trans (by omega)
  have h16R : 16 ≤ R := le_trans (by omega : 16 ≤ X) hXR
  have hleft := (abs_le.mp (hout L h16 hL3 hnear.1)).2
  have hright := (abs_le.mp (hout R h16R hR hnear.2)).1
  have hthin := hact w hw hq (hrec w _ hw hq le_rfl)
  have htail := (modelInertSum_le L z (Nat.sqrt L + 1) hz (hzw.trans hqL)).trans
    (hpow.2 L hL3).2.2
  have hsmall := hmodel L w hXL hLX hw hqL
  have hstrip : b / 2 * (modelBand L w (Nat.sqrt L + 1) + modelInertSum L z (Nat.sqrt L + 1)) ≤
      501 / A * T := by
    calc
      _ ≤ 1 * (500 / A * T + 1 / A * T) := mul_le_mul (by linarith only [hb'])
        (add_le_add hsmall htail) (add_nonneg (modelBand_nonneg _ _ _) (modelInertSum_nonneg _ _ _))
        zero_le_one
      _ = _ := by ring
  have htotal := buchstab_bridge (eB := 60 * (1 / A * T)) (eM := 30000 / A * T)
    hb.le hz hzw hq hqL hqR hthin (by linarith only [hleft]) (by linarith only [hright])
    hmid hend.1 hend.2 hstrip
  refine htotal.trans (le_of_eq ?_)
  unfold A T
  ring

end FouvryIwaniec1997.Density
end GlobalBoundSection

section PrimeTailSection
/-!
# Prime norms lost at the square-root sieve cutoff

The definitions, nonnegativity of the weights and the lower inequality come from
FI Basic. For the reverse estimate we count the omitted pairs in a smaller box.
-/


open scoped BigOperators Classical
open Filter Topology ArithmeticFunction

namespace FouvryIwaniec1997.Density

lemma primeSum_sub_siftedSum_nonneg (X : ℕ) :
    0 ≤ primeSum X - siftedSum X (Nat.sqrt X + 1) :=
  sub_nonneg.mpr (siftedSum_le_primeSum X)

/-- A prime norm exceeding the cutoff survives, so only the smaller disk is lost. -/
lemma primeSum_sub_siftedSum_le_totalMass (X : ℕ) :
    primeSum X - siftedSum X (Nat.sqrt X + 1) ≤ totalMass (Nat.sqrt X) := by
  let P := (admissiblePairs X).filter (fun p => Nat.Prime (p.1 ^ 2 + p.2 ^ 2))
  let small := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 ≤ Nat.sqrt X
  apply sub_le_iff_le_add.mpr
  calc
    primeSum X = (∑ p ∈ P.filter small, pairWeight p) +
        ∑ p ∈ P.filter (fun p => ¬ small p), pairWeight p :=
      (Finset.sum_filter_add_sum_filter_not P small pairWeight).symm
    _ ≤ totalMass (Nat.sqrt X) + siftedSum X (Nat.sqrt X + 1) := by
      apply add_le_add
      · unfold totalMass
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => pairWeight_nonneg p)
        intro p hp
        obtain ⟨hP, hs⟩ := Finset.mem_filter.mp hp
        obtain ⟨hl, hm, ho, he, hc, _⟩ := mem_admissiblePairs.mp (Finset.mem_filter.mp hP).1
        exact mem_admissiblePairs.mpr ⟨hl, hm, ho, he, hc, hs⟩
      · unfold siftedSum
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => pairWeight_nonneg p)
        intro p hp
        obtain ⟨hP, hs⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, hprime⟩ := Finset.mem_filter.mp hP
        refine Finset.mem_filter.mpr ⟨ha, ?_⟩
        intro q hq hlt hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq hq hprime).mp hdvd
        exact hs (heq.ge.trans (Nat.le_of_lt_succ hlt))

private lemma admissiblePairs_card_le_box (Y : ℕ) : (admissiblePairs Y).card ≤ Y := by
  let I := Finset.Icc 1 (Nat.sqrt Y)
  have hsub : admissiblePairs Y ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨hl, hm, _, _, _, hnorm⟩ := mem_admissiblePairs.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hl, Nat.le_sqrt'.mpr ((Nat.le_add_right _ _).trans hnorm)⟩,
       Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt'.mpr ((Nat.le_add_left _ _).trans hnorm)⟩⟩
  have hcard : I.card = Nat.sqrt Y := by simp [I]
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, hcard]; exact Nat.sqrt_le Y)

/-- The positive-coordinate box has at most `√X` points, each of weight at most `log X`. -/
lemma primeSum_sub_siftedSum_le (X : ℕ) :
    primeSum X - siftedSum X (Nat.sqrt X + 1) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hcard : ((admissiblePairs (Nat.sqrt X)).card : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hsqrt : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' X
    exact le_trans (by exact_mod_cast admissiblePairs_card_le_box (Nat.sqrt X)) hsqrt
  refine (primeSum_sub_siftedSum_le_totalMass X).trans ?_
  unfold totalMass
  calc
    _ ≤ ∑ _p ∈ admissiblePairs (Nat.sqrt X), Real.log (X : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hl, _, _, _, _, hn⟩ := mem_admissiblePairs.mp hp
      have hbox : p.1 ≤ Nat.sqrt (Nat.sqrt X) :=
        Nat.le_sqrt'.mpr ((Nat.le_add_right _ _).trans hn)
      have hle := hbox.trans ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self X))
      unfold pairWeight
      exact (vonMangoldt_le_log (n := p.1)).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < p.1 from hl)) (by exact_mod_cast hle))
    _ = ((admissiblePairs (Nat.sqrt X)).card : ℝ) * Real.log (X : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg X)

/-- The omitted mass is negligible on the scale `X / log X`. -/
theorem tendsto_primeSum_sub_siftedSum_normalized :
    Tendsto (fun X : ℕ => (primeSum X - siftedSum X (Nat.sqrt X + 1)) *
      Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun X => div_nonneg
      (mul_nonneg (primeSum_sub_siftedSum_nonneg X) (Real.log_natCast_nonneg X)) (Nat.cast_nonneg X)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    have hx : (0 : ℝ) < X := by exact_mod_cast hX
    calc
      _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) * Real.log (X : ℝ) / (X : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (primeSum_sub_siftedSum_le X) (Real.log_natCast_nonneg X)) hx.le
      _ = Real.log (X : ℝ) ^ 2 / Real.sqrt (X : ℝ) := by
        rw [div_eq_div_iff hx.ne' (Real.sqrt_pos.2 hx).ne']
        calc
          _ = Real.log (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hx.le]

end FouvryIwaniec1997.Density
end PrimeTailSection

section WeightedLimitSection
open Filter Real Topology
namespace FouvryIwaniec1997.Density

/-- First choose a sieve depth for the requested accuracy, then let X grow. -/
theorem exists_prime_sum_limit :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun X : ℕ => primeSum X * log X / X) atTop (𝓝 b) := by
  obtain ⟨b, hb, hb', _, hr, hd⟩ := exists_shell_dispersion
  have hbound := eventually_global_bound hb hb' hr hd
  have hlim : Tendsto (fun X : ℕ => siftedSum X (Nat.sqrt X + 1) * log X / X) atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun S : ℕ => 130562 / (8 * (S : ℝ))) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).const_div_atTop _
    obtain ⟨S, hs, hsmall⟩ := (hbound.and (ht.eventually (gt_mem_nhds hε))).exists
    filter_upwards [hs, eventually_gt_atTop 1] with X hx hX
    have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
    have hx0 := zero_lt_one.trans hx1
    have hl := log_pos hx1
    have hT : 0 < (X : ℝ) / log X := by positivity
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ hsmall
    rw [show siftedSum X (Nat.sqrt X + 1) * log X / X - b =
        (siftedSum X (Nat.sqrt X + 1) - b * ((X : ℝ) / log X)) / ((X : ℝ) / log X) by
          field_simp, abs_div, abs_of_pos hT, div_le_iff₀ hT]
    exact hx
  refine ⟨b, hb, ?_⟩
  have h := tendsto_primeSum_sub_siftedSum_normalized.add hlim
  rw [zero_add] at h
  refine h.congr fun X => ?_
  ring

end FouvryIwaniec1997.Density
end WeightedLimitSection

section UnweightSection
/-! Removing the first-coordinate weight in the FI prime sum.
We use FI97 Basic's oriented uniqueness and its one-dimensional proper-power bound.
The upper estimate also follows the rectangle argument of its
`targetPrimes_lower_of_primeSum`; the reverse comparison uses a variable cutoff.
-/

open scoped Classical Topology
open Finset Filter ArithmeticFunction

namespace FouvryIwaniec1997.Density
noncomputable section

/-- The frozen counting set, including representations whose first coordinate is two. -/
def representedPrimes (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2 + m^2

def primeNormPairs (X : ℕ) :=
  (admissiblePairs X).filter fun p => Nat.Prime (p.1 ^ 2 + p.2 ^ 2)

def oddPrimeReps (X : ℕ) := (primeNormPairs X).filter fun p => Nat.Prime p.1

private lemma coord_bounds {X : ℕ} {p : ℕ × ℕ} (hp : p ∈ primeNormPairs X) :
    p.1 ∈ Icc 1 (Nat.sqrt X) ∧ p.2 ∈ Icc 1 (Nat.sqrt X) := by
  obtain ⟨hl, hm, _, _, _, h⟩ := mem_admissiblePairs.mp (mem_filter.mp hp).1
  exact ⟨mem_Icc.mpr ⟨hl, Nat.le_sqrt.mpr (by nlinarith)⟩,
    mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (by nlinarith)⟩⟩

private lemma natSqrt_cast_le (X : ℕ) : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
  rw [Real.le_sqrt (by positivity) (by positivity), sq]
  exact_mod_cast Nat.sqrt_le X

/-- The exceptional image may overlap the odd image, so we only use subadditivity. -/
theorem oddPrimeReps_card_bounds (X : ℕ) :
    (oddPrimeReps X).card ≤ (representedPrimes X).card ∧
    (representedPrimes X).card ≤ (oddPrimeReps X).card + Nat.sqrt X := by
  let f := fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2
  constructor
  · apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨⟨ha, hn⟩, hl⟩ := show (p ∈ admissiblePairs X ∧ Nat.Prime (f p)) ∧
          Nat.Prime p.1 from by simpa only [mem_coe, oddPrimeReps, primeNormPairs, mem_filter, f] using hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.pos, (mem_admissiblePairs.mp ha).2.2.2.2.2⟩,
        hn, p.1, p.2, hl, rfl⟩
    · intro p hp q hq he
      simp only [mem_coe, oddPrimeReps, primeNormPairs, mem_filter, mem_admissiblePairs] at hp hq
      obtain ⟨e₁, e₂⟩ := prime_sq_add_sq_unique hp.1.2 rfl he.symm
        hp.1.1.2.2.1 hp.1.1.2.2.2.1 hq.1.1.2.2.1 hq.1.1.2.2.2.1
      exact Prod.ext e₁ e₂
  · let g := fun m : ℕ => 2 ^ 2 + m ^ 2
    have sub : representedPrimes X ⊆ (oddPrimeReps X).image f ∪ (Icc 1 (Nat.sqrt X)).image g := by
      intro n hn
      obtain ⟨hi, hprime, l, m, hl, rfl⟩ := mem_filter.mp hn
      have hx := (mem_Icc.mp hi).2
      have hnd : ¬ l ∣ m := by
        intro hd
        have hd' : l ∣ l ^ 2 + m ^ 2 := dvd_add (dvd_pow_self _ two_ne_zero) (dvd_pow hd two_ne_zero)
        rcases hprime.eq_one_or_self_of_dvd l hd' with h | h <;> nlinarith [hl.two_le]
      have hm : m ≠ 0 := fun e => hnd (e.symm ▸ dvd_zero l)
      rcases hl.eq_two_or_odd with rfl | ho
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨m, mem_Icc.mpr
          ⟨by omega, Nat.le_sqrt.mpr (by nlinarith)⟩, rfl⟩))
      · have he : m % 2 = 0 := by
          by_contra h
          have hm' : m % 2 = 1 := by omega
          have hn2 : (l ^ 2 + m ^ 2) % 2 = 0 := by
            rw [Nat.add_mod, sq, sq, Nat.mul_mod, Nat.mul_mod m, ho, hm']
          rcases hprime.eq_two_or_odd with ht | ht
          · nlinarith [hl.two_le]
          · omega
        refine mem_union.mpr (.inl (mem_image.mpr ⟨(l, m), ?_, rfl⟩))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_admissiblePairs.mpr
          ⟨hl.pos, by change 2 ≤ m; omega, ho, he, hl.coprime_iff_not_dvd.mpr hnd, hx⟩, hprime⟩, hl⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      Nat.add_le_add (card_image_le (s := oddPrimeReps X) (f := f))
        (card_image_le (s := Icc 1 (Nat.sqrt X)) (f := g))

/-- Proper prime powers in the first coordinate are sparse even before sieving the norm. -/
theorem properPower_weight_le {X : ℕ} (hx : 4 ≤ X) :
    ∑ p ∈ (primeNormPairs X).filter (fun p => ¬ Nat.Prime p.1), pairWeight p ≤
      4 * (X : ℝ) ^ (3 / 4 : ℝ) * Real.log X ^ 2 := by
  let k := Nat.sqrt X
  let A := (Icc 1 k).filter fun l => ¬ Nat.Prime l
  have hk : 2 ≤ k := Nat.le_sqrt.mpr hx
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hxr : 0 < (X : ℝ) := by positivity
  have hlog : Real.log k ≤ Real.log X :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.sqrt_le_self X)
  have hroot : (k : ℝ) * Real.sqrt k ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    refine (mul_le_mul (natSqrt_cast_le X) (Real.sqrt_le_sqrt (natSqrt_cast_le X))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hxr.le, ← Real.rpow_add hxr]
    norm_num
  calc
    _ ≤ ∑ p ∈ A ×ˢ Icc 1 k, pairWeight p := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => pairWeight_nonneg p)
      intro p hp
      obtain ⟨hn, hl⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(coord_bounds hn).1, hl⟩, (coord_bounds hn).2⟩
    _ = (k : ℝ) * ∑ l ∈ A, vonMangoldt l := by
      simp only [sum_product, pairWeight, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_sum]
    _ ≤ (k : ℝ) * (4 * Real.sqrt k * Real.log k ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_prime_le k hk) (by positivity)
    _ = 4 * ((k : ℝ) * Real.sqrt k) * Real.log k ^ 2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hroot (by norm_num))
      (pow_le_pow_left₀ (Real.log_nonneg hkr) hlog 2) (by positivity) (by positivity)

/-- Upper bound for the FI sum, with the sharp coefficient of the main term. -/
theorem primeSum_upper_count {X : ℕ} (hx : 4 ≤ X) :
    primeSum X ≤ ((representedPrimes X).card : ℝ) * (Real.log X / 2) +
      4 * (X : ℝ) ^ (3 / 4 : ℝ) * Real.log X ^ 2 := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  change ∑ p ∈ primeNormPairs X, pairWeight p ≤ _
  rw [← sum_filter_add_sum_filter_not (primeNormPairs X) (fun p => Nat.Prime p.1) pairWeight]
  refine add_le_add ?_ (properPower_weight_le hx)
  calc
    _ ≤ ∑ _p ∈ oddPrimeReps X, Real.log X / 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hn, hl⟩ := mem_filter.mp hp
      have hle : (p.1 : ℝ) ≤ Real.sqrt X :=
        le_trans (by exact_mod_cast (mem_Icc.mp (coord_bounds hn).1).2) (natSqrt_cast_le X)
      rw [pairWeight, vonMangoldt_apply_prime hl, ← Real.log_sqrt (Nat.cast_nonneg X)]
      exact Real.log_le_log (by exact_mod_cast hl.pos) hle
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (oddPrimeReps_card_bounds X).1)
        (div_nonneg hlog (by norm_num))

/-- Any real cutoff works; using a floor avoids adding a boundary row. -/
theorem primeSum_lower_cutoff (X : ℕ) {T : ℝ} (hT : 0 < T) (hlog : 0 ≤ Real.log T) :
    (((representedPrimes X).card : ℝ) - Real.sqrt X - T * Real.sqrt X) * Real.log T ≤
      primeSum X := by
  let B := (oddPrimeReps X).filter fun p => T ≤ (p.1 : ℝ)
  let C := (oddPrimeReps X).filter fun p => ¬ T ≤ (p.1 : ℝ)
  have hc : (C.card : ℝ) ≤ T * Real.sqrt X := by
    have hs : C ⊆ Icc 1 ⌊T⌋₊ ×ˢ Icc 1 (Nat.sqrt X) := by
      intro p hp
      obtain ⟨hb, hlt⟩ := mem_filter.mp hp
      obtain ⟨hl, hm⟩ := coord_bounds (mem_filter.mp hb).1
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hl).1,
        Nat.le_floor (lt_of_not_ge hlt).le⟩, hm⟩
    have hcard := card_le_card hs
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact le_trans (by exact_mod_cast hcard : (C.card : ℝ) ≤ (⌊T⌋₊ : ℝ) * Nat.sqrt X)
      (mul_le_mul (Nat.floor_le hT.le) (natSqrt_cast_le X) (by positivity) hT.le)
  have hcount : (representedPrimes X).card ≤ B.card + C.card + Nat.sqrt X := by
    dsimp only [B, C]
    rw [card_filter_add_card_filter_not]
    exact (oddPrimeReps_card_bounds X).2
  have hreal : ((representedPrimes X).card : ℝ) ≤ (B.card : ℝ) + C.card + Nat.sqrt X := by
    exact_mod_cast hcount
  calc
    _ ≤ (B.card : ℝ) * Real.log T := mul_le_mul_of_nonneg_right
      (by linarith only [hreal, hc, natSqrt_cast_le X]) hlog
    _ = ∑ _p ∈ B, Real.log T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ B, pairWeight p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hb, ht⟩ := mem_filter.mp hp
      rw [pairWeight, vonMangoldt_apply_prime (mem_filter.mp hb).2]
      exact Real.log_le_log hT ht
    _ ≤ primeSum X := by
      change _ ≤ ∑ p ∈ primeNormPairs X, pairWeight p
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1) (fun p _ _ => pairWeight_nonneg p)

def countRatio (X : ℕ) : ℝ := ((representedPrimes X).card : ℝ) * Real.log X ^ 2 / X

def cutoffFactor (X : ℕ) : ℝ := 1 / 2 - 3 * (Real.log (Real.log X) / Real.log X)

/-- The two inequalities are stated with the count in the middle for squeezing. -/
theorem countRatio_sandwich {X : ℕ} (hx : 4 ≤ X) (hc : 0 < cutoffFactor X) :
    2 * (primeSum X * Real.log X / X - 4 * (Real.log X ^ 3 / (X : ℝ) ^ (1 / 4 : ℝ))) ≤
      countRatio X ∧
    countRatio X ≤ primeSum X * Real.log X / X / cutoffFactor X +
      Real.log X ^ 2 / Real.sqrt X + 1 / Real.log X := by
  have hx' : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hx0 : (0 : ℝ) < X := by linarith
  have hl := Real.log_pos hx'
  constructor
  · have h34 : (X : ℝ) ^ (3 / 4 : ℝ) = X / (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hx0 _).ne', ← Real.rpow_add hx0]
      norm_num
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (primeSum_upper_count hx) hl.le) hx0.le
    rw [h34] at h
    have he : (((representedPrimes X).card : ℝ) * (Real.log X / 2) +
        4 * (X / (X : ℝ) ^ (1 / 4 : ℝ)) * Real.log X ^ 2) * Real.log X / X =
        countRatio X / 2 + 4 * (Real.log X ^ 3 / (X : ℝ) ^ (1 / 4 : ℝ)) := by
      unfold countRatio
      field_simp
    rw [he] at h
    linarith only [h]
  · let T := Real.sqrt X / Real.log X ^ 3
    have hT : 0 < T := by unfold T; positivity
    have he : Real.log T = cutoffFactor X * Real.log X := by
      unfold T cutoffFactor
      rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hx0.le, Real.log_pow]
      push_cast
      field_simp
    have h := primeSum_lower_cutoff X hT (by rw [he]; exact (mul_pos hc hl).le)
    have hs : T * Real.sqrt X = X / Real.log X ^ 3 := by
      unfold T
      rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt hx0.le]
    have hr : Real.sqrt X * Real.log X ^ 2 / X = Real.log X ^ 2 / Real.sqrt X := by
      rw [div_eq_div_iff hx0.ne' (Real.sqrt_pos.mpr hx0).ne']
      linear_combination Real.log X ^ 2 * Real.sq_sqrt hx0.le
    have ht : X / Real.log X ^ 3 * Real.log X ^ 2 / X = 1 / Real.log X := by
      field_simp
    rw [he, hs] at h
    have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hl.le) hx0.le
    have hbound : (countRatio X - Real.log X ^ 2 / Real.sqrt X - 1 / Real.log X) *
        cutoffFactor X ≤ primeSum X * Real.log X / X := by
      refine le_trans (le_of_eq ?_) h'
      rw [← hr, ← ht, countRatio]
      ring
    linarith only [(le_div_iff₀ hc).mpr hbound]

private lemma logPower_div_rpow_zero (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℕ => Real.log X ^ n / (X : ℝ) ^ s) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop

/-- A limit for the FI sum gives exactly twice that limit for the frozen count. -/
theorem tendsto_countRatio_of_primeSum {b : ℝ}
    (h : Tendsto (fun X : ℕ => primeSum X * Real.log X / X) atTop (𝓝 b)) :
    Tendsto countRatio atTop (𝓝 (2 * b)) := by
  have hL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log X) / Real.log X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hfac : Tendsto cutoffFactor atTop (𝓝 (1 / 2)) := by
    have hh := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hll.const_mul 3)
    rw [mul_zero, sub_zero] at hh
    exact hh
  have hrec : Tendsto (fun X : ℕ => 1 / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hroot : Tendsto (fun X : ℕ => Real.log X ^ 2 / Real.sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using logPower_div_rpow_zero 2 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpow := logPower_div_rpow_zero 3 (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlo := (h.sub (hpow.const_mul 4)).const_mul 2
  have hhi := ((h.div hfac (by norm_num)).add hroot).add hrec
  rw [mul_zero, sub_zero] at hlo
  rw [show b / (1 / 2) + 0 + 0 = 2 * b by ring] at hhi
  have hs := (eventually_ge_atTop (4 : ℕ)).and (hfac.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hs.mono fun _ hx => (countRatio_sandwich hx.1 hx.2).1)
    (hs.mono fun _ hx => (countRatio_sandwich hx.1 hx.2).2)

/-- The positive-limit specialization, with the exact predicate and range of problem 335. -/
theorem anon12_of_primeSum {b : ℝ} (hb : 0 < b)
    (h : Tendsto (fun X : ℕ => primeSum X * Real.log X / X) atTop (𝓝 b)) :
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2 + m^2
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun X : ℕ => (((Icc 1 X).filter F).card : ℝ) *
      Real.log X ^ 2 / X) atTop (𝓝 c) := by
  exact ⟨2 * b, by positivity, tendsto_countRatio_of_primeSum h⟩

end
end FouvryIwaniec1997.Density
end UnweightSection

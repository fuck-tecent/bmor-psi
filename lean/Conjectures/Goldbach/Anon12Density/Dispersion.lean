import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhDispersionBase
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhBase
import Conjectures.Goldbach.Anon12Density.Moments
import Conjectures.Goldbach.Anon12Density.Boxes
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfResult

/-!
Apache-2.0, under this repository's LICENSE. Adapted from yuch5517's
FouvryIwaniec1997PrimesX2PlusP2/BuchstabSieveBase.lean, lines 26–92 and 627–1198,
commit 827d9d9375fe071bc4fd0d7b6e557cf2825342d0 in CGandGameEngineLearner/goldbach-proofs.
Only the weighted identities, linear sieve and thin-strip inputs are retained.
We use a separate namespace and narrower dependencies: the fixed Type II
estimate and the original fixed-parameter asymptotic lower bound are not needed.
These auxiliary results are due to the upstream author.
-/
section SieveInputsSection
open scoped BigOperators Classical
open Filter Topology ArithmeticFunction GaussianChen
namespace FouvryIwaniec1997.Density

/-- Exact 1-step Buchstab identity on `admissiblePairs X` splitting `[z0, sq)` at `z1`. -/
lemma buchstab_admissible_identity (X z0 z1 sq : ℕ) (h01 : z0 ≤ z1) (h1s : z1 ≤ sq) :
    siftedSum X sq = siftedSum X z0 -
      (∑ p ∈ (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p) -
      (∑ p ∈ (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p) := by
  set P_all := (Finset.Ico z0 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P_lo := (Finset.Ico z0 z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set P_hi := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hP_union : P_all = P_lo ∪ P_hi := by
    ext p; simp only [P_all, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases h : p < z1
      · left; exact ⟨⟨h1, h⟩, hp⟩
      · right; exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hP_disj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  suffices hmain : siftedSum X z0 = siftedSum X sq + ∑ p ∈ P_all, siftedSumDiv X p p by
    rw [hP_union, Finset.sum_union hP_disj] at hmain; linarith
  unfold siftedSum siftedSumDiv
  set S_z0 := (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z0 → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  set S_sq := (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < sq → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  let F : ℕ → Finset (ℕ × ℕ) := fun p =>
    (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2 ∧
      ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2)
  have hF_disj : ∀ p1 ∈ P_all, ∀ p2 ∈ P_all, p1 ≠ p2 → Disjoint (F p1) (F p2) := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.disjoint_left]; intro lm h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨_, hd1, hno1⟩
    rcases Finset.mem_filter.1 h2 with ⟨_, hd2, hno2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno2 p1 (Finset.mem_filter.1 hp1).2.1 hlt hd1
    · exact hno1 p2 (Finset.mem_filter.1 hp2).2.1 hgt hd2
  have hS_disj : Disjoint S_sq (P_all.biUnion F) := by
    rw [Finset.disjoint_left]; intro lm h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨_, hno⟩
    rcases Finset.mem_biUnion.1 h2 with ⟨p, hp, hlmF⟩
    exact hno p (Finset.mem_filter.1 hp).2.1 (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).2
      (Finset.mem_filter.1 hlmF).2.1
  have hS_eq : S_z0 = S_sq ∪ P_all.biUnion F := by
    ext lm; simp only [S_z0, S_sq, P_all, F, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hlmA, hno0⟩
      by_cases hnosq : ∀ q : ℕ, Nat.Prime q → q < sq → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2
      · exact Or.inl ⟨hlmA, hnosq⟩
      · right
        have hge5 : 5 ≤ lm.1 ^ 2 + lm.2 ^ 2 := admissible_norm_ge_five hlmA
        set p := (lm.1 ^ 2 + lm.2 ^ 2).minFac
        have hpr : Nat.Prime p := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ lm.1 ^ 2 + lm.2 ^ 2 := Nat.minFac_dvd _
        have hno_lt : ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2 := fun q hq hqlt hqdvd =>
          not_lt.2 (Nat.minFac_le_of_dvd hq.two_le hqdvd) hqlt
        have hp_ge_z0 : z0 ≤ p := by
          by_contra hlt; exact hno0 p hpr (by omega) hpdvd
        have hp_lt_sq : p < sq := by
          by_contra hge
          apply hnosq; intro q hq hqlt hqdvd
          exact hno_lt q hq (by omega) hqdvd
        have hmemA := mem_admissiblePairs.1 hlmA
        have hp4 : p % 4 = 1 :=
          prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hpr hpdvd
        exact ⟨p, ⟨⟨hp_ge_z0, hp_lt_sq⟩, hpr, hp4⟩, hlmA, hpdvd, hno_lt⟩
    · rintro (⟨hlmA, hnosq⟩ | ⟨p, ⟨⟨hp0, _⟩, _, _⟩, hlmA, _, hnop⟩)
      · exact ⟨hlmA, fun q hq hqlt => hnosq q hq (by omega)⟩
      · exact ⟨hlmA, fun q hq hqlt => hnop q hq (by omega)⟩
  rw [hS_eq, Finset.sum_union hS_disj, Finset.sum_biUnion hF_disj]
/-! ### Section 3: Lower Bound on `siftedSum X z0` and Thin-Strip Upper Bound via `typeI_beyond_half` -/

/-- Sifting element for `(l, m) ∈ admissiblePairs X`: product of `π ∈ sievePrimesII z` with `gnorm π ∣ l^2 + m^2`. -/
noncomputable def elemA (z : ℕ) (lm : ℕ × ℕ) : GaussianInt :=
  ∏ π ∈ (sievePrimesII z).filter (fun π => gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2), π

lemma prime_dvd_elemA_iff {z : ℕ} {π : GaussianInt} (hπ : π ∈ sievePrimesII z) (lm : ℕ × ℕ) :
    π ∣ elemA z lm ↔ gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
  have hpp := (mem_sievePrimesII_spec hπ).1
  constructor
  · intro hdvd
    unfold elemA at hdvd
    have hprime_prod : ∀ s : Finset GaussianInt, (∀ q ∈ s, IsPrimaryPrime q) →
        π ∣ ∏ q ∈ s, q → π ∈ s := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ h; simp at h; exact absurd (isUnit_of_dvd_one h) hpp.2.not_isUnit
      | @insert a t ha ih =>
        intro hs h; rw [Finset.prod_insert ha] at h
        rcases hpp.2.dvd_or_dvd h with hpa | hpt
        · have ha_pp := hs a (Finset.mem_insert_self a t)
          have hass : Associated π a := hpp.2.associated_of_dvd ha_pp.2 hpa
          exact (primary_unique hpp.1 ha_pp.1 hass) ▸ Finset.mem_insert_self a t
        · exact Finset.mem_insert_of_mem (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) hpt)
    exact (Finset.mem_filter.1 (hprime_prod _ (fun q hq => (mem_sievePrimesII_spec (Finset.mem_filter.1 hq).1).1) hdvd)).2
  · intro hgn; unfold elemA; exact Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨hπ, hgn⟩)

lemma subProds_dvd_elemA_iff {z : ℕ} {d : GaussianInt}
    (hd : d ∈ subProds 1 (sieveListII z)) (lm : ℕ × ℕ) :
    d ∣ elemA z lm ↔ gnorm d ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
  have hs := subProds_sieveListII_spec hd
  have hd_eq : Associated d (∏ π ∈ gPrimeFactors d, π) := by
    have hfac := associated_prod_gPrimeFactors d (isPrimary_ne_zero hs.1)
    have hprod : ∏ π ∈ gPrimeFactors d, π ^ gVal d π = ∏ π ∈ gPrimeFactors d, π :=
      Finset.prod_congr rfl fun π hπ => by rw [hs.2.2.1 π hπ, pow_one]
    rwa [hprod] at hfac
  constructor
  · intro hd_dvd
    rw [hs.2.2.2]
    have hprod_dvd : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z →
        (∀ π ∈ s, gnorm π ∣ lm.1 ^ 2 + lm.2 ^ 2) → (∏ π ∈ s, gnorm π) ∣ lm.1 ^ 2 + lm.2 ^ 2 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hsub hdiv; rw [Finset.prod_insert ha]
        have hcop : Nat.Coprime (gnorm a) (∏ π ∈ t, gnorm π) := Nat.Coprime.prod_right fun π hπ =>
          sievePrimesII_coprime_gnorm (hsub (Finset.mem_insert_self a t)) (hsub (Finset.mem_insert_of_mem hπ))
            (fun h => ha (h ▸ hπ))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hsub (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    exact hprod_dvd (gPrimeFactors d) hs.2.1 fun π hπ =>
      (prime_dvd_elemA_iff (hs.2.1 hπ) lm).1 ((mem_gPrimeFactors.1 hπ).2.2.trans hd_dvd)
  · intro hgn_dvd
    rw [hd_eq.dvd_iff_dvd_left]
    have hprod_dvd_g : ∀ s : Finset GaussianInt, s ⊆ sievePrimesII z →
        (∀ π ∈ s, π ∣ elemA z lm) → (∏ π ∈ s, π) ∣ elemA z lm := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a t ha ih =>
        intro hsub hdiv; rw [Finset.prod_insert ha]
        have ha_pp := (mem_sievePrimesII_spec (hsub (Finset.mem_insert_self a t))).1
        have hcop : IsCoprime a (∏ π ∈ t, π) := IsCoprime.prod_right fun π hπ => by
          have hπ_pp := (mem_sievePrimesII_spec (hsub (Finset.mem_insert_of_mem hπ))).1
          rw [← gCoprime_iff_isCoprime ha_pp.2.ne_zero hπ_pp.2.ne_zero]
          refine ⟨ha_pp.2.ne_zero, hπ_pp.2.ne_zero, ?_⟩
          rw [gPrimeFactors_prime ha_pp, gPrimeFactors_prime hπ_pp, Finset.disjoint_singleton]
          exact fun h => ha (h ▸ hπ)
        exact hcop.mul_dvd (hdiv a (Finset.mem_insert_self a t))
          (ih (fun π hπ => hsub (Finset.mem_insert_of_mem hπ)) (fun π hπ => hdiv π (Finset.mem_insert_of_mem hπ)))
    exact hprod_dvd_g (gPrimeFactors d) hs.2.1 fun π hπ =>
      (prime_dvd_elemA_iff (hs.2.1 hπ) lm).2 (dvd_trans (Finset.dvd_prod_of_mem gnorm hπ) (hs.2.2.2 ▸ hgn_dvd))

/-- On `admissiblePairs X`, no inert prime divides `l^2 + m^2`, so sifting by `sieveListII z` equals `siftedSum X z`! -/
lemma admissible_sift_eq_filter_elemA (X z : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((admissiblePairs X).filter P).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) =
    ((admissiblePairs X).filter P).filter (fun lm => (1 : GaussianInt) ∣ elemA z lm ∧ ∀ π ∈ sieveListII z, ¬ π ∣ elemA z lm) := by
  ext lm; simp only [Finset.mem_filter, one_dvd, true_and]
  constructor
  · rintro ⟨⟨hlmA, hP⟩, hno⟩
    refine ⟨⟨hlmA, hP⟩, fun π hπ => ?_⟩
    have hmem : π ∈ sievePrimesII z := (sortPrimaryPrimes_mem _).1 hπ
    rw [prime_dvd_elemA_iff hmem]
    rcases (mem_sievePrimesII_spec hmem).2.2.2.2 with ⟨hp, _, _⟩ | ⟨q, hq, _, hq2, _, hgn⟩
    · exact hno (gnorm π) hp (mem_sievePrimesII_spec hmem).2.1
    · rw [hgn]; intro hq2d
      exact hno q hq (by nlinarith [hq.two_le]) (dvd_trans (dvd_pow_self q (by norm_num)) hq2d)
  · rintro ⟨⟨hlmA, hP⟩, hall⟩
    refine ⟨⟨hlmA, hP⟩, fun q hq hqlt hqdvd => ?_⟩
    have hmemA := mem_admissiblePairs.1 hlmA
    have hq4 : q % 4 = 1 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq hqdvd
    have hmem : repPrime q ∈ sievePrimesII z := Finset.mem_union_left _
      (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 hqlt, hq, hq4⟩, rfl⟩)
    have hnd := hall (repPrime q) ((sortPrimaryPrimes_mem _).2 hmem)
    rw [prime_dvd_elemA_iff hmem, (repPrime_spec hq hq4).2] at hnd
    exact hnd hqdvd

/-- **Lower bound on `siftedSum X z0`** at level `D = X^{56/100}` (`s ≥ 7`) using `typeI_beyond_half`. -/
lemma siftedSum_z0_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X z0 : ℕ) (D : ℝ),
      16 ≤ X → 5 ≤ z0 → (z0 : ℝ) ≤ D → D ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      let s := Real.log D / Real.log (z0 : ℝ)
      totalMass X * sieveProdA z0 *
          (1 - sievePsi s - C * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) -
        C * (X : ℝ) ^ (99 / 100 : ℝ) ≤ siftedSum X z0 := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, hCt, htypeI⟩ := typeI_beyond_half
  refine ⟨max Cs (Ct + 1), le_trans hCs (le_max_left _ _), fun X z0 D hX hz0 hz0D hDX => ?_⟩
  intro s
  have hz0_2 : (2 : ℝ) ≤ (z0 : ℝ) := by exact_mod_cast (by omega : 2 ≤ z0)
  have hD1 : 1 < D := by linarith
  set L := sieveListII z0
  have hLp : ∀ p ∈ L, IsPrimaryPrime p := fun p hp => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ p ∈ L, p ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal omega1Local
  let A_wt : GaussianInt → ℝ := fun d => ∑ lm ∈ (admissiblePairs X).filter (fun lm => d ∣ elemA z0 lm), pairWeight lm
  let r : GaussianInt → ℝ := fun d => A_wt d - totalMass X * ω d
  have hA_eq : A_wt = fun d => totalMass X * ω d + r d := by ext d; dsimp only [r]; ring
  have hsift := (sieveUpperLower_sift_bounds (admissiblePairs X) pairWeight (fun lm _ => pairWeight_nonneg lm)
    (elemA z0) D 1 isPrimary_one L hLp hLnd hLdisj).2
  have hfilt_eq : (admissiblePairs X).filter (fun lm => (1 : GaussianInt) ∣ elemA z0 lm ∧ ∀ π ∈ L, ¬ π ∣ elemA z0 lm) =
      (admissiblePairs X).filter (fun lm => ∀ q : ℕ, Nat.Prime q → q < z0 → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) := by
    have h := admissible_sift_eq_filter_elemA X z0 (fun _ => True)
    simpa using h.symm
  rw [hfilt_eq] at hsift
  change sieveLowerSum A_wt D 1 L ≤ siftedSum X z0 at hsift
  rw [hA_eq, (sieveUpperLower_linear (totalMass X) ω r D 1 L).2,
    (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) D 1 isPrimary_one L hLp hLnd hLdisj).2] at hsift
  rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
  have hω_bd : ∀ p ∈ L, 0 ≤ ω p ∧ ω p < 1 := fun p hp => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · have : 2 / (gnorm p : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun p => decide (w₁ ≤ (gnorm p : ℝ) ∧ (gnorm p : ℝ) ≤ z₁))).map (fun p => (1 - ω p)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert z0 ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hmain_sieve := (hlin ω L (fun p hp => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.2.1; omega)
    hω_bd hLpair hmert_ω D (z0 : ℝ) hz0_2 hz0D
    (fun p hp => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hp)).2.1.le)).2
  have hV_eq : sieveV ω L = sieveProdA z0 := by
    rw [← sieveV1_eq_sieveProdA]; exact (sieveV_omega_eq z0 1).2.1
  have hG_ge : sieveProdA z0 * (1 - sievePsi s - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      sieveGMinus ω D L := by
    unfold sieveAMinus at hmain_sieve; rw [hV_eq] at hmain_sieve; linarith
  -- Remainder sum via typeI_beyond_half!
  have hrem := (abs_sieveUpperLower_le r D hD1 1 isPrimary_one L hLp hLnd hLdisj).2
  rw [gnorm_one, Nat.cast_one, one_mul] at hrem
  set S_good := ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < D)).filter (fun d => IsGoodModulus (gnorm d))
  have hrem_zero : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), d ∉ S_good → r d = 0 := by
    intro d hd hnot
    rcases Finset.mem_filter.1 hd with ⟨hdS, _⟩
    rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, hω0, _⟩ | ⟨hgood, _, _⟩
    · have hA0 : A_wt d = 0 := by
        dsimp only [A_wt]
        refine Finset.sum_eq_zero fun lm hlm => ?_
        rcases Finset.mem_filter.1 hlm with ⟨hlmA, hd_dvd⟩
        have hgn_dvd : gnorm d ∣ lm.1 ^ 2 + lm.2 ^ 2 := (subProds_dvd_elemA_iff hdS lm).1 hd_dvd
        have hmemA := mem_admissiblePairs.1 hlmA
        have hq4 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq (hq_dvd.trans hgn_dvd)
        omega
      dsimp only [r, ω]; rw [hA0, hω0, mul_zero, sub_zero]
    · exact False.elim (hnot (Finset.mem_filter.2 ⟨hd, hgood⟩))
  have hsum_rem : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| ≤ Ct * (X : ℝ) ^ (99 / 100 : ℝ) := by
    have hred : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < D), |r d| = ∑ d ∈ S_good, |r d| := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      rw [hrem_zero d hd hnot, abs_zero]
    rw [hred]
    have hmatch : ∀ d ∈ S_good, |r d| = |divMass X (gnorm d) - ((rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ)) * totalMass X| := by
      intro d hd
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, _⟩
      have hAd : A_wt d = divMass X (gnorm d) := by
        dsimp only [A_wt, divMass]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext lm; simp only [Finset.mem_filter, subProds_dvd_elemA_iff hdS]
      have hω_eq : ω d = (rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ) := by
        rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, _, _⟩ | ⟨_, hω1, _⟩
        · exfalso; have := hgood.2.2 q hq hq_dvd; omega
        · exact hω1.symm
      dsimp only [r]; rw [hAd, hω_eq, mul_comm (totalMass X)]
    rw [Finset.sum_congr rfl hmatch]
    have hinj : Set.InjOn gnorm (S_good : Set GaussianInt) :=
      (subProds_sieveListII_inj_gnorm z0).mono fun d hd => (Finset.mem_filter.1 (Finset.mem_filter.1 hd).1).1
    rw [← Finset.sum_image (f := fun n : ℕ => |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X|) hinj]
    have hsub_Icc : S_good.image gnorm ⊆ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus := by
      intro n hn
      rcases Finset.mem_image.1 hn with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨_, hlt⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hgood.1, Nat.le_floor (hlt.le.trans hDX)⟩, hgood⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => abs_nonneg _)).trans (htypeI X hX)
  have htot_nn : 0 ≤ totalMass X := Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm
  have hV_nn : 0 ≤ sieveProdA z0 := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos z0).le
  have hH_nn : 0 ≤ sieveHMinus s := (sieveHMinus_pos s).le
  have hmain_ge : totalMass X * sieveProdA z0 *
        (1 - sievePsi s - max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) ≤
      totalMass X * sieveGMinus ω D L := by
    have h1 := mul_le_mul_of_nonneg_left hG_ge htot_nn
    rw [← mul_assoc] at h1
    have h2 : Cs ≤ max Cs (Ct + 1) := le_max_left _ _
    have h3 : 0 ≤ (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s :=
      mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hD1.le) _) hH_nn
    have hstep : 1 - sievePsi s - max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s ≤
        1 - sievePsi s - Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s := by
      have hm := mul_le_mul_of_nonneg_right h2 h3
      have hrew1 : Cs * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s = Cs * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) := by ring
      have hrew2 : max Cs (Ct + 1) * (Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s = max Cs (Ct + 1) * ((Real.log D) ^ (-(1 / 10 : ℝ)) * sieveHMinus s) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hstep (mul_nonneg htot_nn hV_nn)).trans h1
  have hrem_ge : -(max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ)) ≤ sieveLowerSum r D 1 L := by
    have hC2 : Ct ≤ max Cs (Ct + 1) := le_trans (by linarith) (le_max_right Cs (Ct + 1))
    have habs : |sieveLowerSum r D 1 L| ≤ max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ) :=
      hrem.trans (hsum_rem.trans (mul_le_mul_of_nonneg_right hC2 (by positivity)))
    exact (abs_le.1 habs).1
  linarith only [hsift, hmain_ge, hrem_ge]

/-- **Thin-strip upper bound (`thin_strip_upper`)**:
For `5 ≤ zp < z1 ≤ sq`, `zp ≤ X^{56/100} / sq`:
`∑_{z1 ≤ p < sq, p ≡ 1(4)} siftedSumDiv X p p`
`≤ totalMass X * sieveProdA zp * (5 / 3 + C * (log (X^{56/100} / sq))^{-1/10}) * (∑_{z1 ≤ p < sq, p ≡ 1(4)} 2 / p)`
`  + C * X^{99/100}`,
where all remainders fold with multiplicity 1 into `typeI_beyond_half`! -/
lemma thin_strip_upper :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X zp z1 sq : ℕ),
      16 ≤ X → 5 ≤ zp → zp < z1 → z1 ≤ sq →
      (zp : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ) →
      let P_thin := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
      let D_min := (X : ℝ) ^ (56 / 100 : ℝ) / (sq : ℝ)
      ∑ p ∈ P_thin, siftedSumDiv X p p ≤
        totalMass X * sieveProdA zp * (5 / 3 + C * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
          (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) +
        C * (X : ℝ) ^ (99 / 100 : ℝ) := by
  obtain ⟨LM, hLM, hmert⟩ := mertens_sieveListII
  obtain ⟨Cs, hCs, hlin⟩ := linear_sieve_main_bounds LM hLM
  obtain ⟨Ct, hCt, htypeI⟩ := typeI_beyond_half
  refine ⟨max Cs (Ct + 1), le_trans hCs (le_max_left _ _), fun X zp z1 sq hX hzp hzp1 h1s hD3 => ?_⟩
  intro P_thin D_min
  have hzp_2 : (2 : ℝ) ≤ (zp : ℝ) := by exact_mod_cast (by omega : 2 ≤ zp)
  have hzp_pos : (0 : ℝ) < (zp : ℝ) := by linarith
  have hDmin_ge_zp3 : (zp : ℝ) ^ (3 : ℕ) ≤ D_min := hD3
  have hDmin_ge_zp : (zp : ℝ) ≤ D_min := by
    have : (zp : ℝ) ≤ (zp : ℝ) ^ (3 : ℕ) := by
      calc (zp : ℝ) = (zp : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (zp : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hDmin_1 : 1 < D_min := by linarith
  have hlogDmin_pos : 0 < Real.log D_min := Real.log_pos hDmin_1
  set L := sieveListII zp
  have hLp : ∀ q ∈ L, IsPrimaryPrime q := fun q hq => (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).1
  have hLnd : L.Nodup := (sortPrimaryPrimes_perm _).nodup_iff.2 (Finset.nodup_toList _)
  have hLdisj : ∀ q ∈ L, q ∉ gPrimeFactors 1 := fun _ _ h => by simp [gPrimeFactors_one] at h
  have hLpair : L.Pairwise (fun a b => gnorm b ≤ gnorm a) := sortPrimaryPrimes_pairwise _
  set ω := multOfLocal omega1Local
  have hω_bd : ∀ q ∈ L, 0 ≤ ω q ∧ ω q < 1 := fun q hq => by
    have hsp := mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · have : 2 / (gnorm q : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
      exact ⟨by positivity, by linarith⟩
    · norm_num
  have hmert_ω : ∀ w₁ z₁ : ℝ, 2 ≤ w₁ → w₁ ≤ z₁ →
      ((L.filter (fun q => decide (w₁ ≤ (gnorm q : ℝ) ∧ (gnorm q : ℝ) ≤ z₁))).map (fun q => (1 - ω q)⁻¹)).prod ≤
        (Real.log z₁ / Real.log w₁) * (1 + LM / Real.log w₁) := by
    refine hmert zp ω fun π hπ => ?_
    have hsp := mem_sievePrimesII_spec hπ
    dsimp only [ω]; rw [multOfLocal_prime _ hsp.1]
    have h5 : (5 : ℝ) ≤ (gnorm π : ℝ) := by exact_mod_cast hsp.2.2.1
    unfold omega1Local; split_ifs
    · exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, by positivity⟩
  have hV_eq : sieveV ω L = sieveProdA zp := by
    rw [← sieveV1_eq_sieveProdA]; exact (sieveV_omega_eq zp 1).2.1
  -- Per-prime upper bound with explicit remainder sum!
  let remP : ℕ → ℝ := fun p =>
    ∑ d ∈ ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ))).filter
        (fun d => IsGoodModulus (gnorm d)),
      |divMass X (p * gnorm d) - ((rhoSqNegOne (p * gnorm d) : ℝ) / ((p * gnorm d : ℕ) : ℝ)) * totalMass X|
  have hpt : ∀ p ∈ P_thin,
      siftedSumDiv X p p ≤
        totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) +
        remP p := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
    rcases Finset.mem_Ico.1 hpI with ⟨hz1p, hpsq⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpsq_R : (p : ℝ) ≤ (sq : ℝ) := by exact_mod_cast hpsq.le
    set Dp : ℝ := (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ)
    have hDmin_le_Dp : D_min ≤ Dp := div_le_div_of_nonneg_left (by positivity) hp_pos hpsq_R
    have hDp_ge_zp3 : (zp : ℝ) ^ (3 : ℕ) ≤ Dp := hDmin_ge_zp3.trans hDmin_le_Dp
    have hDp_ge_zp : (zp : ℝ) ≤ Dp := hDmin_ge_zp.trans hDmin_le_Dp
    have hDp1 : 1 < Dp := lt_of_lt_of_le hDmin_1 hDmin_le_Dp
    -- Step 1: siftedSumDiv X p p ≤ siftedSumDiv X p zp
    have hmon : siftedSumDiv X p p ≤ siftedSumDiv X p zp := by
      unfold siftedSumDiv
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun lm hlm => ?_) (fun lm _ _ => pairWeight_nonneg lm)
      rcases Finset.mem_filter.1 hlm with ⟨hlmA, hpd, hno⟩
      exact Finset.mem_filter.2 ⟨hlmA, hpd, fun q hq hqlt => hno q hq (by omega)⟩
    -- Step 2: Apply Rosser-Iwaniec upper sieve to A_p := {lm ∈ admissiblePairs X | p ∣ lm.1^2 + lm.2^2}!
    set Ap := (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2)
    set Xp : ℝ := ((2 : ℝ) / (p : ℝ)) * totalMass X
    let A_wt : GaussianInt → ℝ := fun d => ∑ lm ∈ Ap.filter (fun lm => d ∣ elemA zp lm), pairWeight lm
    let r : GaussianInt → ℝ := fun d => A_wt d - Xp * ω d
    have hA_eq : A_wt = fun d => Xp * ω d + r d := by ext d; dsimp only [r]; ring
    have hsift := (sieveUpperLower_sift_bounds Ap pairWeight (fun lm _ => pairWeight_nonneg lm)
      (elemA zp) Dp 1 isPrimary_one L hLp hLnd hLdisj).1
    have hfilt_eq : Ap.filter (fun lm => (1 : GaussianInt) ∣ elemA zp lm ∧ ∀ q ∈ L, ¬ q ∣ elemA zp lm) =
        (admissiblePairs X).filter (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2 ∧
          ∀ q : ℕ, Nat.Prime q → q < zp → ¬ q ∣ lm.1 ^ 2 + lm.2 ^ 2) := by
      rw [← admissible_sift_eq_filter_elemA X zp (fun lm => p ∣ lm.1 ^ 2 + lm.2 ^ 2)]
      ext lm; simp only [Ap, Finset.mem_filter]; tauto
    rw [hfilt_eq] at hsift
    change siftedSumDiv X p zp ≤ sieveUpperSum A_wt Dp 1 L at hsift
    rw [hA_eq, (sieveUpperLower_linear Xp ω r Dp 1 L).1,
      (sieveUpperLower_eq_mul_G ω (multOfLocal_mul omega1Local) Dp 1 isPrimary_one L hLp hLnd hLdisj).1] at hsift
    rw [show ω 1 = 1 from multOfLocal_one _, one_mul] at hsift
    have hmain_sieve := (hlin ω L (fun q hq => by have := (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).2.2.1; omega)
      hω_bd hLpair hmert_ω Dp (zp : ℝ) hzp_2 hDp_ge_zp
      (fun q hq => by exact_mod_cast (mem_sievePrimesII_spec ((sortPrimaryPrimes_mem _).1 hq)).2.1.le)).1
    set sp : ℝ := Real.log Dp / Real.log (zp : ℝ)
    have hsp3 : (3 : ℝ) ≤ sp := by
      dsimp only [sp]; rw [le_div_iff₀ (Real.log_pos (by linarith))]
      have h1 := Real.log_le_log (by positivity) hDp_ge_zp3
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hPhi_le : sievePhi sp ≤ 2 / 3 := by
      have h1 := sievePhi_antitone (by norm_num : (1 : ℝ) ≤ 3) (by linarith : (1 : ℝ) ≤ sp) hsp3
      have h2 := (abs_le.1 (abs_sievePhi_le (s := 3) (by norm_num))).2
      have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
      rw [hfl] at h2; norm_num [Nat.factorial] at h2; linarith
    have hHP_le1 : sieveHPlus sp ≤ 1 := by
      unfold sieveHPlus; split_ifs with h3
      · have hsp_eq : sp = 3 := le_antisymm h3 hsp3
        rw [hsp_eq, div_self (by norm_num), one_mul]; exact Real.exp_le_one_iff.2 (by norm_num)
      · exact Real.exp_le_one_iff.2 (by linarith)
    have hlog_mono : (Real.log Dp) ^ (-(1 / 10 : ℝ)) ≤ (Real.log D_min) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlogDmin_pos (Real.log_le_log (by linarith) hDmin_le_Dp) (by norm_num)
    have hG_le : sieveGPlus ω Dp L ≤ sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) := by
      unfold sieveAPlus at hmain_sieve; rw [hV_eq] at hmain_sieve
      have hV_nn : 0 ≤ sieveProdA zp := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos zp).le
      have h1 : 1 + sievePhi sp + Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * sieveHPlus sp ≤
          5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := by
        have ha : Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * sieveHPlus sp ≤ Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := by
          calc _ ≤ Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hHP_le1 (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg hDp1.le) _))
            _ = Cs * (Real.log Dp) ^ (-(1 / 10 : ℝ)) := mul_one _
            _ ≤ Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hV_nn
      linarith
    -- Match remainder sum with remP p!
    have hrem := (abs_sieveUpperLower_le r Dp hDp1 1 isPrimary_one L hLp hLnd hLdisj).1
    rw [gnorm_one, Nat.cast_one, one_mul] at hrem
    have hrem_eq : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), |r d| = remP p := by
      set S_good := ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp)).filter (fun d => IsGoodModulus (gnorm d))
      have hzero : ∀ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), d ∉ S_good → r d = 0 := by
        intro d hd hnot
        rcases Finset.mem_filter.1 hd with ⟨hdS, _⟩
        rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, hω0, _⟩ | ⟨hgood, _, _⟩
        · have hA0 : A_wt d = 0 := by
            dsimp only [A_wt]; refine Finset.sum_eq_zero fun lm hlm => ?_
            rcases Finset.mem_filter.1 hlm with ⟨hlmAp, hd_dvd⟩
            have hlmA := (Finset.mem_filter.1 hlmAp).1
            have hgn_dvd := (subProds_dvd_elemA_iff hdS lm).1 hd_dvd
            have hmemA := mem_admissiblePairs.1 hlmA
            have hq4 := prime_dvd_admissible_mod_four hmemA.2.2.1 hmemA.2.2.2.1 hmemA.2.2.2.2.1 hq (hq_dvd.trans hgn_dvd)
            omega
          dsimp only [r, ω]; rw [hA0, hω0, mul_zero, sub_zero]
        · exact False.elim (hnot (Finset.mem_filter.2 ⟨hd, hgood⟩))
      have hred : ∑ d ∈ (subProds 1 L).filter (fun d => (gnorm d : ℝ) < Dp), |r d| = ∑ d ∈ S_good, |r d| := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => by rw [hzero d hd hnot, abs_zero]
      rw [hred]
      refine Finset.sum_congr rfl fun d hd => ?_
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, _⟩
      have hcop_pd : Nat.Coprime p (gnorm d) := by
        refine (hpr.coprime_iff_not_dvd).2 fun hp_dvd => ?_
        have hs := subProds_sieveListII_spec hdS
        rw [hs.2.2.2] at hp_dvd
        have hex : ∃ π ∈ gPrimeFactors d, p ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr.dvd_mul.1 h with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a t, h1⟩
              · rcases ih h2 with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ hp_dvd
        rcases hex with ⟨π, hπ, hpπ⟩
        have hπ_sp := mem_sievePrimesII_spec (hs.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hpπ
        omega
      have hAd : A_wt d = divMass X (p * gnorm d) := by
        dsimp only [A_wt, Ap, divMass]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext lm; simp only [Finset.mem_filter, subProds_dvd_elemA_iff hdS]
        constructor
        · rintro ⟨⟨hlmA, hpd⟩, hdd⟩; exact ⟨hlmA, hcop_pd.mul_dvd_of_dvd_of_dvd hpd hdd⟩
        · rintro ⟨hlmA, hpd⟩; exact ⟨⟨hlmA, dvd_trans (dvd_mul_right p _) hpd⟩, dvd_trans (dvd_mul_left _ p) hpd⟩
      have hgood_pd : IsGoodModulus (p * gnorm d) := by
        refine ⟨Nat.mul_pos hpr.pos hgood.1, (Nat.squarefree_mul hcop_pd).2 ⟨hpr.squarefree, hgood.2.1⟩, fun q hq hqd => ?_⟩
        rcases hq.dvd_mul.1 hqd with hqp | hqdn
        · rcases (Nat.dvd_prime hpr).1 hqp with h1 | h2
          · exact absurd h1 hq.ne_one
          · rwa [h2]
        · exact hgood.2.2 q hq hqdn
      have hω_eq : Xp * ω d = ((rhoSqNegOne (p * gnorm d) : ℝ) / ((p * gnorm d : ℕ) : ℝ)) * totalMass X := by
        have hω1 : (rhoSqNegOne (gnorm d) : ℝ) / (gnorm d : ℝ) = ω d := by
          rcases subProds_split_or_inert hdS 1 with ⟨q, hq, hq3, hq_dvd, _, _⟩ | ⟨_, hω1, _⟩
          · exfalso; have := hgood.2.2 q hq hq_dvd; omega
          · exact hω1
        have hrho_mul : rhoSqNegOne (p * gnorm d) = 2 * rhoSqNegOne (gnorm d) := by
          rw [rhoSqNegOne_eq_two_pow hgood_pd, rhoSqNegOne_eq_two_pow hgood,
              Nat.primeFactors_mul hpr.ne_zero (Nat.ne_of_gt hgood.1), hpr.primeFactors,
              Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.2 fun h => by
                have hdv := Nat.dvd_of_mem_primeFactors h
                exact hpr.not_dvd_one ((Nat.dvd_gcd dvd_rfl hdv).trans (by rw [hcop_pd.gcd_eq_one]))),
              Finset.card_singleton, pow_add, pow_one]
        dsimp only [Xp]; rw [← hω1, hrho_mul]; push_cast; ring
      dsimp only [r]; rw [hAd, hω_eq]
    have hXp_nn : 0 ≤ Xp := mul_nonneg (by positivity) (Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm)
    have hmain_p : Xp * sieveGPlus ω Dp L ≤
        totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) := by
      calc Xp * sieveGPlus ω Dp L
          ≤ Xp * (sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hG_le hXp_nn
        _ = totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) * ((2 : ℝ) / (p : ℝ)) := by
              dsimp only [Xp]; ring
    have hrem_p : sieveUpperSum r Dp 1 L ≤ remP p := (le_abs_self _).trans (hrem.trans hrem_eq.le)
    linarith [hmon, hsift, hmain_p, hrem_p]
  -- Sum hpt over p ∈ P_thin and fold ∑_{p ∈ P_thin} remP p with multiplicity 1 into typeI_beyond_half!
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  have hfold_rem : ∑ p ∈ P_thin, remP p ≤ Ct * (X : ℝ) ^ (99 / 100 : ℝ) := by
    let S_p : ℕ → Finset GaussianInt := fun p =>
      ((subProds 1 L).filter (fun d => (gnorm d : ℝ) < (X : ℝ) ^ (56 / 100 : ℝ) / (p : ℝ))).filter
        (fun d => IsGoodModulus (gnorm d))
    let Im_p : ℕ → Finset ℕ := fun p => (S_p p).image (fun d => p * gnorm d)
    have hIm_eq : ∀ p ∈ P_thin, remP p = ∑ n ∈ Im_p p, |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X| := by
      intro p hp
      have hpr := (Finset.mem_filter.1 hp).2.1
      have hinj : Set.InjOn (fun d : GaussianInt => p * gnorm d) (S_p p : Set GaussianInt) := by
        intro d1 hd1 d2 hd2 heq
        have hgn_eq : gnorm d1 = gnorm d2 := mul_left_cancel₀ hpr.ne_zero heq
        exact subProds_sieveListII_inj_gnorm zp
          (Finset.mem_filter.1 (Finset.mem_filter.1 hd1).1).1
          (Finset.mem_filter.1 (Finset.mem_filter.1 hd2).1).1 hgn_eq
      exact (Finset.sum_image (f := fun n : ℕ => |divMass X n - ((rhoSqNegOne n : ℝ) / (n : ℝ)) * totalMass X|) hinj).symm
    rw [Finset.sum_congr rfl hIm_eq]
    have hIm_disj : ∀ p1 ∈ P_thin, ∀ p2 ∈ P_thin, p1 ≠ p2 → Disjoint (Im_p p1) (Im_p p2) := by
      intro p1 hp1 p2 hp2 hne
      rw [Finset.disjoint_left]; intro n h1 h2
      rcases Finset.mem_image.1 h1 with ⟨d1, hd1, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨d2, hd2, heq⟩
      have hpr1 := (Finset.mem_filter.1 hp1).2.1; have hpr2 := (Finset.mem_filter.1 hp2).2.1
      have hz1_p2 : z1 ≤ p2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp2).1).1
      have hp2_dvd : p2 ∣ p1 * gnorm d1 := ⟨gnorm d2, heq.symm⟩
      rcases hpr2.dvd_mul.1 hp2_dvd with h21 | h2d
      · rcases (Nat.dvd_prime hpr1).1 h21 with h1' | h2'
        · exact hpr2.ne_one h1'
        · exact hne h2'.symm
      · have hs1 := subProds_sieveListII_spec (Finset.mem_filter.1 (Finset.mem_filter.1 hd1).1).1
        rw [hs1.2.2.2] at h2d
        have hex : ∃ π ∈ gPrimeFactors d1, p2 ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p2 ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p2 ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr2.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr2.dvd_mul.1 h with ha' | ht'
              · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
              · rcases ih ht' with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ h2d
        rcases hex with ⟨π, hπ, hp2π⟩
        have hπ_sp := mem_sievePrimesII_spec (hs1.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hp2π
        omega
    rw [← Finset.sum_biUnion hIm_disj]
    have hsub_all : P_thin.biUnion Im_p ⊆ (Finset.Icc 1 ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊).filter IsGoodModulus := by
      intro n hn
      rcases Finset.mem_biUnion.1 hn with ⟨p, hp, hnIm⟩
      rcases Finset.mem_image.1 hnIm with ⟨d, hd, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
      rcases Finset.mem_filter.1 hd with ⟨hdF, hgood⟩
      rcases Finset.mem_filter.1 hdF with ⟨hdS, hlt⟩
      have hcop_pd : Nat.Coprime p (gnorm d) := by
        refine hpr.coprime_iff_not_dvd.2 fun hpd => ?_
        have hs := subProds_sieveListII_spec hdS; rw [hs.2.2.2] at hpd
        have hex : ∃ π ∈ gPrimeFactors d, p ∣ gnorm π := by
          have hind : ∀ s : Finset GaussianInt, p ∣ ∏ π ∈ s, gnorm π → ∃ π ∈ s, p ∣ gnorm π := by
            intro s; induction s using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hpr.ne_one
            | @insert a t ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hpr.dvd_mul.1 h with ha' | ht'
              · exact ⟨a, Finset.mem_insert_self a t, ha'⟩
              · rcases ih ht' with ⟨π, hπ, hpπ⟩; exact ⟨π, Finset.mem_insert_of_mem hπ, hpπ⟩
          exact hind _ hpd
        rcases hex with ⟨π, hπ, hpπ⟩
        have hπ_sp := mem_sievePrimesII_spec (hs.2.1 hπ)
        have hle := Nat.le_of_dvd (by omega) hpπ
        have := (Finset.mem_Ico.1 hpI).1; omega
      have hgood_pd : IsGoodModulus (p * gnorm d) := by
        refine ⟨Nat.mul_pos hpr.pos hgood.1, (Nat.squarefree_mul hcop_pd).2 ⟨hpr.squarefree, hgood.2.1⟩, fun q hq hqd => ?_⟩
        rcases hq.dvd_mul.1 hqd with hqp | hqdn
        · rcases (Nat.dvd_prime hpr).1 hqp with h1 | h2
          · exact absurd h1 hq.ne_one
          · rwa [h2]
        · exact hgood.2.2 q hq hqdn
      have hle_D : p * gnorm d ≤ ⌊(X : ℝ) ^ (56 / 100 : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have := (lt_div_iff₀ hp_pos).1 hlt
        push_cast; linarith
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos hpr.pos hgood.1, hle_D⟩, hgood_pd⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => abs_nonneg _)).trans (htypeI X hX)
  have hC1 : Cs ≤ max Cs (Ct + 1) := le_max_left _ _
  have hC2 : Ct ≤ max Cs (Ct + 1) := le_trans (by linarith) (le_max_right Cs (Ct + 1))
  have htot_nn : 0 ≤ totalMass X := Finset.sum_nonneg fun lm _ => pairWeight_nonneg lm
  have hV_nn : 0 ≤ sieveProdA zp := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos zp).le
  have hlog_nn : 0 ≤ (Real.log D_min) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hlogDmin_pos.le _
  have hsum_nn : 0 ≤ ∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hmain_up : totalMass X * sieveProdA zp * (5 / 3 + Cs * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
        (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) ≤
      totalMass X * sieveProdA zp * (5 / 3 + max Cs (Ct + 1) * (Real.log D_min) ^ (-(1 / 10 : ℝ))) *
        (∑ p ∈ P_thin, (2 : ℝ) / (p : ℝ)) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg htot_nn hV_nn)) hsum_nn
    nlinarith
  have hrem_up : Ct * (X : ℝ) ^ (99 / 100 : ℝ) ≤ max Cs (Ct + 1) * (X : ℝ) ^ (99 / 100 : ℝ) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  linarith

/-! ### Section 4: Final Buchstab Sieve Assembly (`primeSum_lower_bound`) -/

/-- Comparison `∑_{z1 ≤ p < sq, p ≡ 1(4)} 2 / p ≤ ∑_{π ∈ gPrimeAnnulus z1 sq} 1 / gnorm π`. -/
lemma sum_thin_two_div_le_gPrimeAnnulus (z1 sq : ℕ) (hz1 : 5 ≤ z1) (h1s : z1 ≤ sq) :
    ∑ p ∈ (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / (p : ℝ) ≤
      ∑ π ∈ gPrimeAnnulus z1 sq, (1 : ℝ) / (gnorm π : ℝ) := by
  set P := (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  set A := gPrimeAnnulus z1 sq
  let fib : ℕ → Finset GaussianInt := fun p => A.filter (fun π => gnorm π = p)
  have hfib_card : ∀ p ∈ P, (fib p).card = 2 := fun p hp => by
    rcases Finset.mem_filter.1 hp with ⟨hpI, hpr, hp4⟩
    rcases Finset.mem_Ico.1 hpI with ⟨h1, h2⟩
    have heq : fib p = (gPrimaryPrimes p).filter (fun π => gnorm π = p) := by
      ext π; simp only [fib, A, gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes]
      constructor
      · rintro ⟨⟨⟨hπpp, _⟩, _⟩, hgn⟩; exact ⟨⟨hπpp, hgn.le⟩, hgn⟩
      · rintro ⟨⟨hπpp, _⟩, hgn⟩; exact ⟨⟨⟨hπpp, by omega⟩, by omega⟩, hgn⟩
    rw [heq]; exact card_primaryPrimes_with_gnorm_split hpr hp4
  have hfib_disj : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → Disjoint (fib p1) (fib p2) :=
    fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hsub : P.biUnion fib ⊆ A := Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
  have hsum_eq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) = ∑ π ∈ P.biUnion fib, (1 : ℝ) / (gnorm π : ℝ) := by
    rw [Finset.sum_biUnion hfib_disj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hconst : ∀ π ∈ fib p, (1 : ℝ) / (gnorm π : ℝ) = (1 : ℝ) / (p : ℝ) := fun π hπ => by
      rw [(Finset.mem_filter.1 hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card p hp]; ring
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end FouvryIwaniec1997.Density
end SieveInputsSection

section VarianceSection
/-!
Finite moment calculation for §3 of research/goldbach/fi335-precheck.md.
Here m, u, v, n correspond to M, V₁(y), V₀(y), |Z|. The subset estimate uses
Mathlib's `sq_sum_le_card_mul_sum_sq` (Algebra.Order.Chebyshev).
-/

namespace FouvryIwaniec1997.Density

open scoped BigOperators Real

/-- A common relative error in the three moment estimates gives a variance
bound on the whole set and a discrepancy bound on every subset. -/
theorem variance_and_subset_sum_le {α : Type*} {H W : Finset α} {f : α → ℝ}
    {m u v n e : ℝ} (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (he : e ∈ Set.Icc (0 : ℝ) 1) (hWH : W ⊆ H)
    (h₀ : (H.card : ℝ) ≤ π * m / 4 * v * (1 + e))
    (h₁ : π * m / 2 * u * n * (1 - e) ≤ ∑ x ∈ H, f x)
    (h₂ : (∑ x ∈ H, f x ^ 2) ≤ π * m * n ^ 2 * u ^ 2 / v * (1 + e)) :
    (∑ x ∈ H, (f x - 2 * u / v * n) ^ 2) ≤ 4 * e * π * m * n ^ 2 * u ^ 2 / v ∧
    |(∑ x ∈ W, f x) - 2 * u / v * n * (W.card : ℝ)| ≤
      2 * Real.sqrt e * π * m * n * u := by
  let c := 2 * u / v * n
  have hc : 0 ≤ 2 * c := by
    dsimp [c]
    positivity
  have hvar : (∑ x ∈ H, (f x - c) ^ 2) ≤ 4 * e * π * m * n ^ 2 * u ^ 2 / v := by
    calc
      _ = ∑ x ∈ H, (f x ^ 2 - 2 * c * f x + c ^ 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      _ = (∑ x ∈ H, f x ^ 2) - 2 * c * (∑ x ∈ H, f x) + (H.card : ℝ) * c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum H f (2 * c),
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ π * m * n ^ 2 * u ^ 2 / v * (1 + e) - 2 * c * (π * m / 2 * u * n * (1 - e)) +
          π * m / 4 * v * (1 + e) * c ^ 2 := by
        exact add_le_add (sub_le_sub h₂ (mul_le_mul_of_nonneg_left h₁ hc))
          (mul_le_mul_of_nonneg_right h₀ (sq_nonneg c))
      _ = _ := by
        dsimp [c]
        field_simp
        ring
  refine ⟨hvar, ?_⟩
  have hcard : (W.card : ℝ) ≤ π * m * v := by
    calc
      _ ≤ (H.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hWH)
      _ ≤ π * m / 4 * v * (1 + e) := h₀
      _ ≤ π * m / 4 * v * 4 :=
        mul_le_mul_of_nonneg_left (by linarith only [he.2]) (by positivity)
      _ = _ := by ring
  have hsub : (∑ x ∈ W, (f x - c) ^ 2) ≤ ∑ x ∈ H, (f x - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hWH (fun _ _ _ => sq_nonneg _)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = (∑ x ∈ W, (f x - c)) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (W.card : ℝ) c]
    _ ≤ (W.card : ℝ) * ∑ x ∈ W, (f x - c) ^ 2 :=
      sq_sum_le_card_mul_sum_sq (s := W) (f := fun x => f x - c)
    _ ≤ (π * m * v) * (4 * e * π * m * n ^ 2 * u ^ 2 / v) :=
      mul_le_mul hcard (hsub.trans hvar) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt he.1]
      rw [← mul_div_assoc, div_eq_iff hv.ne']
      ring

end FouvryIwaniec1997.Density
end VarianceSection

section BiasSection
/-!
Both truncations exhaust the same absolutely convergent product. We use
`partialBias_bounds` from TypeIIGrhDispersionBase for strict positivity and
`sieveV0_pos` from TypeIIGrhPairAvgMain for division.
-/

open Filter Topology

namespace FouvryIwaniec1997.Density

private lemma multipliable_localBias : Multipliable localBias := by
  have h : Summable (fun p : ℕ => localBias p - 1) := by
    have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 3] with p hp
    have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    have bound (x : ℝ) (hx : (p : ℝ) ^ 2 ≤ 4 * x) :
        |1 / x| ≤ 4 * (1 / (p : ℝ) ^ 2) := by
      have hx0 : 0 < x := by nlinarith
      rw [abs_of_pos (by positivity)]
      field_simp <;> linarith
    rw [Real.norm_eq_abs, localBias]
    split_ifs
    · rw [add_sub_cancel_left]
      apply bound
      nlinarith
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg]
      apply bound
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    · rw [sub_self, abs_zero]
      positivity
  exact (Real.multipliable_one_add_of_summable h).congr (fun p => by ring)

-- Inert primes enter the Gaussian sieve only when their squared norm is below z.
private def biasCut (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter fun p => p % 4 ≠ 3 ∨ p ^ 2 < z

private lemma biasCut_tendsto : Tendsto biasCut atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab p hp
    simp only [biasCut, Finset.mem_filter, Finset.mem_range] at hp ⊢
    omega
  · intro p
    refine ⟨p + p ^ 2 + 1, ?_⟩
    simp only [biasCut, Finset.mem_filter, Finset.mem_range]
    omega

private lemma sieveRatio_eq_prod (z : ℕ) :
    sieveV1 z / sieveV0 z = ∏ p ∈ biasCut z, localBias p := by
  rw [div_eq_iff (sieveV0_pos z).ne']
  simp only [sieveV1, sieveV0, biasCut, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hpr : Nat.Prime p
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    by_cases h3 : p % 4 = 3
    · by_cases hz : p ^ 2 < z
      · have hden : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        simp [localBias, hpr, h3, hz]
        field_simp [hden] <;> ring
      · simp [localBias, hpr, h3, hz]
    · by_cases h1 : p % 4 = 1
      · have hden : (p : ℝ) - 1 ≠ 0 := by linarith
        simp [localBias, hpr, h3, h1]
        field_simp [hden] <;> ring
      · simp [localBias, hpr, h3, h1]
  · simp [localBias, hpr]

theorem exists_bias_limit :
    ∃ b : ℝ, 0 < b ∧ Tendsto partialBias atTop (𝓝 b) ∧
      Tendsto (fun z => sieveV1 z / sieveV0 z) atTop (𝓝 b) := by
  obtain ⟨b, hb⟩ := multipliable_localBias
  have ht : Tendsto partialBias atTop (𝓝 b) := by
    refine hb.tendsto_prod_nat.congr' (Eventually.of_forall fun z => ?_)
    symm
    unfold partialBias
    refine Finset.prod_subset (fun p hp => Finset.mem_range.mpr (Finset.mem_Ico.mp hp).2) ?_
    intro p hp hn
    have hlt : p < 3 := by
      simp only [Finset.mem_Ico, Finset.mem_range] at hp hn
      omega
    interval_cases p <;> norm_num [localBias]
  have hlo : 1 / 2 ≤ b := ge_of_tendsto ht (Eventually.of_forall fun z => (partialBias_bounds z).1)
  refine ⟨b, by linarith, ht, ?_⟩
  exact (hb.comp biasCut_tendsto).congr' (Eventually.of_forall fun z => (sieveRatio_eq_prod z).symm)

end FouvryIwaniec1997.Density
end BiasSection

section InertTailSection
/-! Compare the sieves of TypeIIGrhSieve and TypeIIGrhBase. The pointwise
lattice estimate is TypeIIGrhBase.card_oddEvenBall_dvd_prime_le; parity uses
Basic.two_dvd_sub_one_iff as in TypeIIGrhDispersionBase. -/

open scoped Classical BigOperators
open GaussianChen

namespace FouvryIwaniec1997.Density

lemma ballSifted_subset_siftedBall (M z : ℕ) : ballSifted M z ⊆ siftedBall M z := by
  intro w hw
  obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨hwB, fun p hp _ => hs p hp, ?_⟩
  intro q hq _ hsq
  have hle : q ≤ q ^ 2 := by nlinarith [hq.two_le]
  exact hs q hq (hle.trans_lt hsq)

private lemma norm_not_even_of_mem_ball {M : ℕ} {w : GaussianInt} (hw : w ∈ oddEvenBall M) :
    ¬ 2 ∣ gnorm w := by
  obtain ⟨hr, hi⟩ := (two_dvd_sub_one_iff w).mp (Finset.mem_filter.mp hw).2
  have sqmod (a : ℤ) : a ^ 2 % 2 = (a % 2 * (a % 2)) % 2 := by
    rw [sq, Int.mul_emod]
  have h : (gnorm w : ℤ) % 2 = 1 := by
    rw [gnorm_eq_int, Int.add_emod, sqmod w.re, sqmod w.im]
    norm_num [hr, hi]
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private lemma inert_dvd_card_le (M q : ℕ) (hq : Nat.Prime q) (h3 : q % 4 = 3) :
    (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ) ≤
      40 * (M : ℝ) * (1 / (q : ℝ) ^ 2) := by
  have hb := card_oddEvenBall_dvd_prime_le M q hq (by omega)
  rw [if_neg (by omega : q % 4 ≠ 1)] at hb
  by_cases hsq : q ^ 2 ≤ M
  · rw [if_pos hsq, mul_div_assoc] at hb
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hx : 1 ≤ (M : ℝ) / (q : ℝ) ^ 2 :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hsq)
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hx)
    have hpi := mul_le_mul_of_nonneg_right (show Real.pi / 4 ≤ 1 by linarith [Real.pi_le_four])
      (show 0 ≤ (M : ℝ) / (q : ℝ) ^ 2 by positivity)
    calc
      _ ≤ 40 * ((M : ℝ) / (q : ℝ) ^ 2) := by linarith only [hb, hx, hs, hpi]
      _ = _ := by ring
  · rw [if_neg hsq] at hb
    exact hb.trans (by positivity)

private lemma sum_inv_sq_Ico_le {s z : ℕ} (hs : 0 < s) (hsz : s ≤ z) :
    ∑ q ∈ Finset.Ico s z, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / (s : ℝ) := by
  calc
    _ ≤ ∑ q ∈ Finset.Ico s z, (-(2 / ((q + 1 : ℕ) : ℝ)) - -(2 / (q : ℝ))) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : (1 : ℝ) ≤ q := by
        exact_mod_cast (show 1 ≤ q from hs.trans_le (Finset.mem_Ico.mp hq).1)
      have hq0 : (0 : ℝ) < q := by linarith
      push_cast
      field_simp <;> linarith
    _ = -(2 / (z : ℝ)) - -(2 / (s : ℝ)) :=
      Finset.sum_Ico_sub (fun q : ℕ => -(2 / (q : ℝ))) hsz
    _ ≤ _ := by linarith [show 0 ≤ (2 : ℝ) / z by positivity]

/-- An inert prime missed by the Gaussian sieve satisfies `q < z ≤ q²`. In
particular equality at the square endpoint must be included in the tail. -/
theorem siftedBall_card_sub_ballSifted_card (M z : ℕ) (hz : 5 ≤ z) :
    0 ≤ ((siftedBall M z).card : ℝ) - ((ballSifted M z).card : ℝ) ∧
    ((siftedBall M z).card : ℝ) - ((ballSifted M z).card : ℝ) ≤
      80 * (M : ℝ) / (Nat.sqrt z : ℝ) := by
  rw [← Finset.cast_card_sdiff (ballSifted_subset_siftedBall M z)]
  refine ⟨by positivity, ?_⟩
  let Q := (Finset.Ico (Nat.sqrt z) z).filter fun q =>
    Nat.Prime q ∧ q % 4 = 3 ∧ z ≤ q ^ 2
  let D := fun q : ℕ => (oddEvenBall M).filter fun w => q ∣ gnorm w
  have cover : siftedBall M z \ ballSifted M z ⊆ Q.biUnion D := by
    intro w hw
    obtain ⟨hwS, hwN⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwB, hsplit, hinert⟩ := Finset.mem_filter.mp hwS
    have hex : ∃ q : ℕ, Nat.Prime q ∧ q < z ∧ q ∣ gnorm w := by
      by_contra hn
      exact hwN (Finset.mem_filter.mpr ⟨hwB, fun q hp hlt hd => hn ⟨q, hp, hlt, hd⟩⟩)
    obtain ⟨q, hp, hlt, hd⟩ := hex
    have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
      intro heq
      subst q
      exact norm_not_even_of_mem_ball hwB hd)
    have h1 : q % 4 ≠ 1 := fun heq => hsplit q hp heq hlt hd
    have h3 : q % 4 = 3 := by omega
    have hsq : z ≤ q ^ 2 := le_of_not_gt fun h => hinert q hp h3 h hd
    have hlo : Nat.sqrt z ≤ q := (Nat.sqrt_le_sqrt hsq).trans_eq (Nat.sqrt_eq' q)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hlo, hlt⟩, hp, h3, hsq⟩, Finset.mem_filter.mpr ⟨hwB, hd⟩⟩
  have hs : 0 < Nat.sqrt z := Nat.sqrt_pos.mpr (by omega)
  calc
    _ ≤ ∑ q ∈ Q, ((D q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s := Q) (t := D))
    _ ≤ ∑ q ∈ Q, 40 * (M : ℝ) * (1 / (q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, hp, h3, _⟩ := Finset.mem_filter.mp hq
      exact inert_dvd_card_le M q hp h3
    _ ≤ ∑ q ∈ Finset.Ico (Nat.sqrt z) z, 40 * (M : ℝ) * (1 / (q : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 40 * (M : ℝ) * (2 / (Nat.sqrt z : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le hs (Nat.sqrt_le_self z)) (by positivity)
    _ = _ := by ring

end FouvryIwaniec1997.Density
end InertTailSection

section VarianceBoxSection
/-! Pass from the three moments on the larger sieve to the box discrepancy.
The limit bias is chosen once; the sieve parameter is fixed before the cutoff. -/

open scoped Classical Real
open Filter Topology

namespace FouvryIwaniec1997.Density

private lemma shift_box_center {m n u v e w q b : ℝ} (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hcard : w ≤ π * m / 2 * v)
    (h : |q - 2 * u / v * n * w| ≤ 2 * Real.sqrt e * π * m * n * u) :
    |q - 2 * b * (n * w)| ≤ (2 * Real.sqrt e * π * u + π * |u / v - b| * v) * m * n := by
  calc
    _ ≤ |q - 2 * u / v * n * w| + |2 * u / v * n * w - 2 * b * (n * w)| :=
      abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt e * π * m * n * u + |u / v - b| * (2 * n * (π * m / 2 * v)) := by
      refine add_le_add h ?_
      rw [show 2 * u / v * n * w - 2 * b * (n * w) = (u / v - b) * (2 * n * w) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * n * w)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity))
        (abs_nonneg _)
    _ = _ := by ring

/-- The sharper subset cardinality bound from the zeroth moment saves a factor two
in the cost of changing from the finite sieve ratio to any fixed bias. -/
theorem variance_box {M t N U y : ℕ} {e : ℝ} (b : ℝ)
    (hyt : y ≤ t) (hM : 0 < M) (hn : 0 < shellCount N U) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : ((siftedBall M y).card : ℝ) ≤ π * M / 4 * sieveV0 y * (1 + e))
    (h₁ : π * M / 2 * sieveV1 y * shellCount N U * (1 - e) ≤
      ∑ w ∈ siftedBall M y, shellWeight N U w)
    (h₂ : (∑ w ∈ siftedBall M y, shellWeight N U w ^ 2) ≤
      π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y * (1 + e)) :
    |boxWeight M t N U - 2 * b * boxSize M t N U| ≤
      (2 * Real.sqrt e * π * sieveV1 y + π * |sieveV1 y / sieveV0 y - b| * sieveV0 y) *
        M * shellCount N U := by
  have hWH : ballSifted M t ⊆ siftedBall M y := by
    intro w hw
    apply ballSifted_subset_siftedBall M y
    obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwB, fun p hp hpy => hs p hp (hpy.trans_le hyt)⟩
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hv := sieveV0_pos y
  have h := (variance_and_subset_sum_le (f := shellWeight N U) hm (sieveV1_pos y) hv
    hn he hWH h₀ h₁ h₂).2
  have hcard : ((ballSifted M t).card : ℝ) ≤ π * M / 2 * sieveV0 y := by
    calc
      _ ≤ ((siftedBall M y).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hWH)
      _ ≤ π * M / 4 * sieveV0 y * (1 + e) := h₀
      _ ≤ π * M / 4 * sieveV0 y * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [he.2]) (by positivity)
      _ = _ := by ring
  exact shift_box_center (b := b) hn.le (Nat.cast_nonneg _) hcard h

-- As in FI97 TypeIIGrhDispersion, using the product identity from Basic.
private lemma box_sieveV1_le (y : ℕ) : sieveV1 y ≤ 3 / 2 * sieveV0 y := by
  rw [sieveV1_eq_sieveProdA, ← partialBias_mul_sieveProdB]
  calc
    _ ≤ partialBias y * sieveV0 y :=
      mul_le_mul_of_nonneg_left (sieveProdB_le_sieveV0 y) (by linarith [(partialBias_bounds y).1])
    _ ≤ _ := mul_le_mul_of_nonneg_right (partialBias_bounds y).2 (sieveV0_pos y).le

private lemma eventually_box_sqrt_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, ∀ e : ℝ, 0 ≤ e → e ≤ 100 / (S.factorial : ℝ) →
      e ≤ 1 ∧ Real.sqrt e * S ≤ ε := by
  filter_upwards [eventually_ge_atTop 5,
    FloorSemiring.eventually_mul_pow_lt_factorial_sub (100 / ε ^ 2) 4 0] with S hS hpow
  have hF : (100 : ℝ) ≤ S.factorial := by
    calc
      _ ≤ (Nat.factorial 5 : ℝ) := by norm_num [Nat.factorial]
      _ ≤ _ := Nat.cast_le.mpr (Nat.factorial_le hS)
  have hF0 : (0 : ℝ) < S.factorial := Nat.cast_pos.mpr (Nat.factorial_pos S)
  have hsq : (S : ℝ) ^ 2 ≤ 4 ^ S := by
    have htwo : (S : ℝ) ≤ 2 ^ S := by exact_mod_cast S.lt_two_pow_self.le
    calc
      _ ≤ ((2 : ℝ) ^ S) ^ 2 := by gcongr
      _ = 4 ^ S := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hbound : 100 * (S : ℝ) ^ 2 ≤ ε ^ 2 * (S.factorial : ℝ) := by
    rw [mul_comm (ε ^ 2), ← div_le_iff₀ (by positivity : 0 < ε ^ 2), mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 100 / ε ^ 2)).trans hpow.le
  intro e he hef
  refine ⟨hef.trans ((div_le_iff₀ hF0).mpr (by simpa using hF)), ?_⟩
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hε.le)
  rw [mul_pow, Real.sq_sqrt he]
  calc
    _ ≤ 100 / (S.factorial : ℝ) * (S : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hef (sq_nonneg _)
    _ = 100 * (S : ℝ) ^ 2 / S.factorial := by ring
    _ ≤ _ := (div_le_iff₀ hF0).mpr hbound

private lemma box_coefficient_le {y S : ℕ} {e b A C ε L : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) (hL : 0 < L)
    (hscale : L ≤ C * S * Real.log y) (hlog : 0 < Real.log y)
    (hv : sieveV0 y ≤ 6 / Real.log y)
    (hs : Real.sqrt e * S ≤ ε) (hb : |sieveV1 y / sieveV0 y - b| * S ≤ ε)
    (hbudget : 4 * ε * 6 * (π * A ^ 2 * C) ≤ 1) :
    2 * Real.sqrt e * π * sieveV1 y + π * |sieveV1 y / sieveV0 y - b| * sieveV0 y ≤
      1 / (A ^ 2 * L) := by
  let d := |sieveV1 y / sieveV0 y - b|
  have hd : 0 ≤ d := abs_nonneg _
  have hv0 := sieveV0_pos y
  have hc : 2 * Real.sqrt e * π * sieveV1 y + π * d * sieveV0 y ≤
      (3 * Real.sqrt e + d) * π * sieveV0 y := by
    linarith only [mul_le_mul_of_nonneg_left (box_sieveV1_le y)
      (show 0 ≤ 2 * Real.sqrt e * π by positivity)]
  have hsmall : (3 * Real.sqrt e + d) * S ≤ 4 * ε := by
    change d * S ≤ ε at hb
    linarith only [hs, hb]
  rw [le_div_iff₀ (by positivity : 0 < A ^ 2 * L)]
  calc
    _ ≤ (3 * Real.sqrt e + d) * π * sieveV0 y * (A ^ 2 * (C * S * Real.log y)) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left hscale (sq_nonneg _)) (by positivity) (by positivity)
    _ = ((3 * Real.sqrt e + d) * S) * (sieveV0 y * Real.log y) * (π * A ^ 2 * C) := by ring
    _ ≤ 4 * ε * 6 * (π * A ^ 2 * C) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hsmall ((le_div_iff₀ hlog).mp hv) (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := hbudget

/-- A single limiting bias works for all budgets. Fix A and C first, then a
large integer S, then take y large. The scale condition allows log y of order
log X / S; C can absorb the reciprocal inner exponent and rounding losses. -/
theorem exists_variance_box_bias :
    ∃ b : ℝ, 0 < b ∧ b ≤ 3 / 2 ∧ Tendsto partialBias atTop (𝓝 b) ∧
      Tendsto (fun y => sieveV1 y / sieveV0 y) atTop (𝓝 b) ∧
      ∀ A C : ℝ, 0 < A → 0 < C → ∀ᶠ S : ℕ in atTop, ∀ᶠ y : ℕ in atTop,
      ∀ (X M t N U : ℕ) (e : ℝ), 0 < Real.log X → Real.log X ≤ C * S * Real.log y →
      y ≤ t → 0 < M → 0 < shellCount N U → 0 ≤ e → e ≤ 100 / (S.factorial : ℝ) →
      ((siftedBall M y).card : ℝ) ≤ π * M / 4 * sieveV0 y * (1 + e) →
      π * M / 2 * sieveV1 y * shellCount N U * (1 - e) ≤
        (∑ w ∈ siftedBall M y, shellWeight N U w) →
      (∑ w ∈ siftedBall M y, shellWeight N U w ^ 2) ≤
        π * M * shellCount N U ^ 2 * sieveV1 y ^ 2 / sieveV0 y * (1 + e) →
      |boxWeight M t N U - 2 * b * boxSize M t N U| ≤
        M * shellCount N U / (A ^ 2 * Real.log X) := by
  obtain ⟨b, hb, hp, hr⟩ := exists_bias_limit
  have hb' : b ≤ 3 / 2 := le_of_tendsto hp (Eventually.of_forall fun z => (partialBias_bounds z).2)
  refine ⟨b, hb, hb', hp, hr, ?_⟩
  intro A C hA hC
  let ε := 1 / (24 * (π * A ^ 2 * C))
  have hε : 0 < ε := by unfold ε; positivity
  have hbudget : 4 * ε * 6 * (π * A ^ 2 * C) ≤ 1 := by
    apply le_of_eq
    unfold ε
    field_simp <;> ring
  obtain ⟨y₀, _, hV⟩ := sieveProdB_upper
  filter_upwards [eventually_ge_atTop 1, eventually_box_sqrt_error hε] with S hS herr
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  filter_upwards [eventually_ge_atTop y₀,
    Metric.tendsto_nhds.mp hr (ε / S) (by positivity)] with y hy hratio
  rw [Real.dist_eq] at hratio
  have hby : |sieveV1 y / sieveV0 y - b| * S ≤ ε := (le_div_iff₀ hS0).mp hratio.le
  obtain ⟨_, _, hv, hlog⟩ := hV y hy
  intro X M t N U e hX hscale hyt hM hn he hef h₀ h₁ h₂
  obtain ⟨he1, hs⟩ := herr e he hef
  have hc := box_coefficient_le hA hC hε hX hscale (by linarith only [hlog]) hv hs hby hbudget
  refine (variance_box b hyt hM hn ⟨he, he1⟩ h₀ h₁ h₂).trans ?_
  calc
    _ ≤ 1 / (A ^ 2 * Real.log X) * M * shellCount N U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hn.le
    _ = _ := by ring

end FouvryIwaniec1997.Density
end VarianceBoxSection

section DispersionSection
/-! Eliminate the inner cutoff and the factorial parameter before choosing
any shell. Both radii therefore use the same bias and the same threshold. -/

open Filter Topology Real
namespace FouvryIwaniec1997.Density

def ShellDispersion (b : ℝ) : Prop :=
  ∀ (A ν : ℝ) (H : ℕ), 0 < A → 0 < ν → ν ≤ 1 / 4000 → 1 ≤ H →
  ∀ᶠ X : ℕ in atTop, ∀ N U : ℕ, U = N + N / H → N < U → U ≤ 2 * N →
    (X : ℝ) ^ (32 * ν) ≤ N → (N : ℝ) * (X : ℝ) ^ (32 * ν) ≤ √(X : ℝ) →
    ∀ t : ℕ, t = N ∨ t = U →
      |boxWeight (X / t) t N U - 2 * b * boxSize (X / t) t N U| ≤
        ((X / t : ℕ) : ℝ) * shellCount N U / (A ^ 2 * log X)

theorem dispersion_of_moments (h₀ : UniformMoment ZeroBound) (h₁ : UniformMoment OneBound)
    (h₂ : UniformMoment TwoBound) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 3 / 2 ∧ Tendsto partialBias atTop (𝓝 b) ∧
      Tendsto (fun y => sieveV1 y / sieveV0 y) atTop (𝓝 b) ∧ ShellDispersion b := by
  obtain ⟨b, hb, hb', hlim, hlim', hvar⟩ := exists_variance_box_bias
  refine ⟨b, hb, hb', hlim, hlim', ?_⟩
  intro A ν H ha hv hv' hh
  obtain ⟨S, hs, hsy⟩ := ((eventually_ge_atTop (5 : ℕ)).and
    (hvar A (2 / ν) ha (by positivity))).exists
  have hs0 : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have ht : Tendsto (fun X : ℕ => innerLevel X ν S) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by positivity : 0 < ν / S)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually hsy, sieveRate hv (show 4 ≤ S by omega) 1 (by norm_num),
    eventually_shell_aux hv hs hh 0 (show (0 : ℝ) < 1 by norm_num),
    eventually_window_real hv hv', h₀ ν hv hv' S H hs hh, h₁ ν hv hv' S H hs hh,
    h₂ ν hv hv' S H hs hh] with X hy hr haux hwin hz ho ht'
  intro N U heq hnu hu hlow hhigh t ht
  have hm : X / t = X / N ∨ X / t = X / U := ht.imp (congrArg (X / ·)) (congrArg (X / ·))
  have W := hwin N U (X / t) hnu hu hlow hhigh hm
  have E := haux N U (X / t) heq W
  have hlog : log X ≤ 2 / ν * S * log (innerLevel X ν S : ℝ) := by
    calc
      _ = 2 / ν * S * (ν / (2 * S) * log X) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr.2.2.1 (by positivity)
  have hnt : N ≤ t := by omega
  exact hy X (X / t) t N U (momentTolerance S) (lt_of_lt_of_le zero_lt_one W.hL)
    hlog (E.hyn.trans hnt) (lt_of_lt_of_le (by decide : 0 < 16) E.hM) E.hcount
    (by unfold momentTolerance; positivity)
    (div_le_div_of_nonneg_right (by norm_num : (25 : ℝ) ≤ 100) (Nat.cast_nonneg _))
    (hz N U (X / t) heq W) (ho N U (X / t) heq W) (ht' N U (X / t) heq W)

end FouvryIwaniec1997.Density
end DispersionSection

section ShellTheoremSection
open Filter Topology
namespace FouvryIwaniec1997.Density

/-- The bias and dispersion estimate are simultaneous, with no moment assumptions. -/
theorem exists_shell_dispersion :
    ∃ b : ℝ, 0 < b ∧ b ≤ 3 / 2 ∧ Tendsto partialBias atTop (𝓝 b) ∧
      Tendsto (fun y => sieveV1 y / sieveV0 y) atTop (𝓝 b) ∧ ShellDispersion b :=
  dispersion_of_moments uniform_zero uniform_one uniform_two

end FouvryIwaniec1997.Density
end ShellTheoremSection

section BoxBudgetSection
/-! Adapted from the two-radius argument in §4 of fi335-precheck, using
BoxCompare for the comparison and Budget for its three error terms. -/


namespace FouvryIwaniec1997.Density

/-- Use the larger quotient radius for both endpoint discrepancies. -/
theorem box_budget {X N U Ylo Yhi H : ℕ} {A b : ℝ}
    (hx : 16 ≤ X) (hl : 0 < Real.log X) (ha : 0 < A) (hh : A ^ 3 ≤ (H : ℝ))
    (hn : 5 ≤ N) (hu : N < U) (hum : U ≤ X / N) (hb : 0 ≤ b) (hb' : b ≤ 3 / 2)
    (hlo : Ylo * U ≤ X * N) (hhi : X * U ≤ Yhi * N)
    (hscale : (H : ℝ) * Real.log X ≤ A * N)
    (hpr : shellCount N U ≤ 8 * A * N / ((H : ℝ) * Real.log X))
    (hbad : 400 * Real.log X * X / N ≤ (X : ℝ) / (A * H * Real.log X ^ 2))
    (hd : ∀ t : ℕ, t = N ∨ t = U →
      |boxWeight (X / t) t N U - 2 * b * boxSize (X / t) t N U| ≤
        ((X / t : ℕ) : ℝ) * shellCount N U / (A ^ 2 * Real.log X)) :
    b / 2 * modelBox Ylo N U - 6000 * X / (A * H * Real.log X ^ 2) ≤ actualBox X N U ∧
    actualBox X N U ≤ b / 2 * modelBox Yhi N U + 6000 * X / (A * H * Real.log X ^ 2) := by
  have hn0 : 0 < N := by omega
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn0
  have hxR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hs : 0 ≤ shellCount N U := Nat.cast_nonneg _
  let err := ((X / N : ℕ) : ℝ) * shellCount N U / (A ^ 2 * Real.log X)
  have hrad : ((X / U : ℕ) : ℝ) ≤ ((X / N : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_div_left hu.le hn0)
  have hdlo : |boxWeight (X / U) U N U - 2 * b * boxSize (X / U) U N U| ≤ err :=
    (hd U (Or.inr rfl)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrad hs) (by positivity))
  obtain ⟨hleft, hright⟩ := actualBox_compare hn hu hb hlo hhi hdlo (hd N (Or.inl rfl))
  have hsize : ((X / N : ℕ) : ℝ) * N ≤ X := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.div_mul_le_self X N)
  have hgap : boxGap X N U ≤
      200 * ((X / N : ℕ) : ℝ) / N * (1 + shellCount N U) * shellCount N U := by
    rw [boxGap, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (modelBadQuotients_card_le_oddEvenPrimes (X / N) N U hn hu hum) hs
  have cost (bad : ℝ) (h : bad ≤ (X : ℝ) / (A * H * Real.log X ^ 2)) :
      (err + bad + 2 * b * boxGap X N U) / 8 ≤ 6000 * X / (A * H * Real.log X ^ 2) :=
    single_box_budget hxR hl ha hh hnR (Nat.cast_nonneg _) hs hb hb' hsize hscale hpr
      le_rfl hgap h
  have hlow := cost _ ((weightedBoxError_le_log_mul_div X N U hx hn hu).trans hbad)
  have hupp := cost 0 (by positivity)
  rw [add_zero] at hupp
  exact ⟨(sub_le_sub le_rfl hlow).trans hleft, hright.trans (add_le_add le_rfl hupp)⟩

end FouvryIwaniec1997.Density
end BoxBudgetSection

section MiddleBandSection
/-! Comparison across the whole middle band. The stop is shared by all
three radii, but lies below the square-root cutoff of even the smaller model. -/

open Filter Real Topology
namespace FouvryIwaniec1997.Density

def MiddleBound (X z w H : ℕ) (A b : ℝ) : Prop :=
  b / 2 * modelBand (X * H / (H + 1)) z w - 30000 / A * (X / log X) ≤ actualBand X z w ∧
  actualBand X z w ≤ b / 2 * modelBand (X + X / H + 1) z w + 30000 / A * (X / log X)

theorem eventually_middle_bound {A b : ℝ} {H : ℕ} (ha : 100 ≤ A) (hh : 1 ≤ H)
    (hH : A ^ 3 ≤ (H : ℝ)) (hb : 0 < b) (hb' : b ≤ 3 / 2) (hd : ShellDispersion b) :
    ∀ᶠ X : ℕ in atTop, let z := ⌊(X : ℝ) ^ (1 / A)⌋₊ + 1
    ∃ w : ℕ, 5 ≤ z ∧ z ≤ w ∧ (X : ℝ) ^ (1 / 2 - 1 / A) ≤ (w : ℝ) ∧
      w ≤ Nat.sqrt (X / 2) + 1 ∧ MiddleBound X z w H A b := by
  have ha0 : 0 < A := by linarith
  let ν := 1 / (2 * A) / 32
  have hv : 0 < ν := by unfold ν; positivity
  have hv' : ν ≤ 1 / 4000 := by
    unfold ν
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32), div_le_iff₀ (by positivity : 0 < 2 * A)]
    linarith
  have hpow : 32 * ν = 1 / (2 * A) := by unfold ν; ring
  filter_upwards [eventually_ge_atTop 16, eventually_mesh_crossing ha hh,
    eventually_shell_growth ha hh, hd A ν H ha0 hv hv' hh] with X hx hc hg hs
  let a := ⌊(X : ℝ) ^ (1 / A)⌋₊
  obtain ⟨J, hha, h5, hmin, hj, hstop, htop⟩ := hc
  have hx' : 1 < X := by omega
  have hl : 0 < log X := log_pos (by exact_mod_cast hx')
  refine ⟨mesh H a J + 1, Nat.le.step h5, Nat.succ_le_succ (le_mesh H a J),
    hstop.trans (Nat.cast_le.mpr (Nat.le_succ _)), Nat.succ_le_succ htop, ?_⟩
  apply mesh_transfer hx' hh hha ha0 (fun j h => (hj j h).1)
  intro j h
  let N := mesh H a j
  let U := mesh H a (j + 1)
  have heq : U = N + N / H := mesh_succ H a j
  have hnu : N < U := mesh_strictMono hh hha (Nat.lt_succ_self j)
  have hu : U ≤ 2 * N := by rw [heq, two_mul]; exact Nat.add_le_add le_rfl (Nat.div_le_self N H)
  have hlow : (X : ℝ) ^ (1 / (2 * A)) ≤ N := hmin.trans (Nat.cast_le.mpr (le_mesh H a j))
  have hhigh := (hj j h).2
  obtain ⟨hn, hum, hscale, hpr, hbad⟩ := hg N U heq hnu hu hlow hhigh
  obtain ⟨hlo, hhi⟩ := mesh_radius_bounds hh a j X
  have hdisp := hs N U heq hnu hu
  rw [hpow] at hdisp
  exact box_budget hx hl ha0 hH hn hnu hum hb.le hb' hlo hhi hscale hpr hbad
    (hdisp hlow hhigh)

end FouvryIwaniec1997.Density
end MiddleBandSection

section ModelPntSection
/-!
The model sieve at the square-root endpoint. We use FI's interval estimates
`oddEvenPrimes_card_lower` (TypeIIGrhPairAvgMain) and `oddEvenPrimes_card_upper`
(TypeIIGrhDispersionBase), and GaussianChen's unit classification and disk bound.
The cutoff ⌈X / log² X⌉ makes the two logarithms asymptotically equal, while the
whole discarded disk has negligible cardinality on the prime scale.
-/


open scoped Classical
open Filter Topology GaussianChen

namespace FouvryIwaniec1997.Density

/-- At the endpoint, the only exceptions to prime norm are the two real units. -/
theorem ballSifted_sqrt_eq (X : ℕ) (hX : 1 ≤ X) :
    ballSifted X (Nat.sqrt X + 1) = oddEvenPrimes (Nat.sqrt X) X ∪ {1, -1} := by
  ext z
  simp only [ballSifted, oddEvenBall, Finset.mem_filter, mem_gBall, Finset.mem_union,
    mem_oddEvenPrimes, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hle, hodd⟩, hs⟩
    have hre : z.re ≠ 0 := by
      obtain ⟨q, hq⟩ := hodd
      have h := congrArg Zsqrtd.re hq
      simp at h
      omega
    by_cases hu : gnorm z = 1
    · right
      have hm := (mem_gUnits_iff z).2 ((isUnit_iff_gnorm_eq_one z).2 hu)
      simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hre (by subst z; rfl)).elim
      · exact (hre (by subst z; rfl)).elim
    left
    have hpos : 0 < gnorm z := (gnorm_pos_iff z).2 (fun h => hre (by subst z; rfl))
    have hp : Nat.Prime (gnorm z) := by
      by_contra hn
      have hmin : (gnorm z).minFac ≤ Nat.sqrt X :=
        Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self hpos hn).trans hle)
      exact hs _ (Nat.minFac_prime hu) (Nat.lt_succ_of_le hmin) (Nat.minFac_dvd _)
    refine ⟨prime_of_natPrime_gnorm hp, ?_, hle, hp, hodd⟩
    exact lt_of_not_ge fun h => hs _ hp (Nat.lt_succ_of_le h) (dvd_refl _)
  · rintro (⟨_, hgt, hle, hp, hodd⟩ | hu)
    · refine ⟨⟨hle, hodd⟩, fun q hq hlt hd => ?_⟩
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · exact hq.ne_one h
      · omega
    · have hnorm : gnorm z = 1 := by
        rcases hu with rfl | rfl <;> simp [gnorm_neg, gnorm_one]
      have hd : (2 : GaussianInt) ∣ z - 1 := by
        rcases hu with rfl | rfl
        · simp
        · exact ⟨-1, by ring⟩
      rw [hnorm]
      exact ⟨⟨hX, hd⟩, fun q hq _ h => hq.ne_one (Nat.eq_one_of_dvd_one h)⟩

/-- Exact signed count, including the units even for X = 1. -/
theorem ballSifted_sqrt_card (X : ℕ) (hX : 1 ≤ X) :
    (ballSifted X (Nat.sqrt X + 1)).card = (oddEvenPrimes (Nat.sqrt X) X).card + 2 := by
  have hd : Disjoint (oddEvenPrimes (Nat.sqrt X) X) ({1, -1} : Finset GaussianInt) := by
    rw [Finset.disjoint_left]
    intro z hz hu
    have hp := (mem_oddEvenPrimes.1 hz).2.2.2.1.ne_one
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> apply hp <;> simp [gnorm_neg, gnorm_one]
  rw [ballSifted_sqrt_eq X hX, Finset.card_union_of_disjoint hd,
    Finset.card_pair (show (1 : GaussianInt) ≠ -1 by decide)]

private lemma model_interval_bounds (X N : ℕ) (hX : 1 ≤ X) (hN : Nat.sqrt X ≤ N)
    (h64 : 64 ≤ N) :
    ((oddEvenPrimes N X).card : ℝ) ≤ (ballSifted X (Nat.sqrt X + 1)).card ∧
    ((ballSifted X (Nat.sqrt X + 1)).card : ℝ) ≤ ((oddEvenPrimes N X).card : ℝ) + 43 * (N : ℝ) := by
  have hlo : oddEvenPrimes N X ⊆ ballSifted X (Nat.sqrt X + 1) := by
    rw [ballSifted_sqrt_eq X hX]
    intro z hz
    obtain ⟨hp, hgt, hr⟩ := mem_oddEvenPrimes.1 hz
    exact Finset.mem_union.2 (Or.inl (mem_oddEvenPrimes.2 ⟨hp, hN.trans_lt hgt, hr⟩))
  have hhi : ballSifted X (Nat.sqrt X + 1) ⊆ oddEvenPrimes N X ∪ gBall N := by
    rw [ballSifted_sqrt_eq X hX]
    intro z hz
    by_cases h : gnorm z ≤ N
    · exact Finset.mem_union.2 (Or.inr (mem_gBall.2 h))
    rcases Finset.mem_union.1 hz with hz | hu
    · obtain ⟨hp, _, hr⟩ := mem_oddEvenPrimes.1 hz
      exact Finset.mem_union.2 (Or.inl (mem_oddEvenPrimes.2 ⟨hp, lt_of_not_ge h, hr⟩))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [gnorm_neg, gnorm_one] at h <;> omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : Real.sqrt N ≤ (N : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hb : ((gBall N).card : ℝ) ≤ 43 * (N : ℝ) := by
    linarith [(abs_le.1 (gBall_card_approx N)).2,
      mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α := ℝ) N)]
  refine ⟨by exact_mod_cast Finset.card_le_card hlo, ?_⟩
  calc
    _ ≤ ((oddEvenPrimes N X).card : ℝ) + (gBall N).card := by
      exact_mod_cast (Finset.card_le_card hhi).trans (Finset.card_union_le _ _)
    _ ≤ _ := add_le_add_right hb _

private noncomputable def modelCut (X : ℕ) : ℕ := ⌈(X : ℝ) / Real.log X ^ 2⌉₊

private lemma modelCut_bounds (X : ℕ) (hX : 4096 ≤ X) (hL : 2 ≤ Real.log X)
    (hll : Real.log (Real.log X) / Real.log X ≤ 1 / 4) :
    64 ≤ modelCut X ∧ modelCut X < X ∧ Real.sqrt X ≤ (modelCut X : ℝ) ∧
    (modelCut X : ℝ) * Real.log X ≤ 2 * ((X : ℝ) / Real.log X) ∧
    Real.log X - 2 * Real.log (Real.log X) ≤ Real.log (modelCut X : ℝ) := by
  have hx : (4096 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hl : 0 < Real.log X := by linarith
  have hq := (div_le_iff₀ hl).1 hll
  have he : Real.log ((X : ℝ) / Real.log X ^ 2) =
      Real.log X - 2 * Real.log (Real.log X) := by
    rw [Real.log_div hx0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hs : Real.sqrt X ≤ (X : ℝ) / Real.log X ^ 2 := by
    apply (Real.log_le_log_iff (by positivity : 0 < Real.sqrt X)
      (by positivity : 0 < (X : ℝ) / Real.log X ^ 2)).1
    rw [Real.log_sqrt hx0.le, he]
    linarith only [hq]
  have hs64 : 64 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hx0.le).2 (by linarith)
  have hlow : (X : ℝ) / Real.log X ^ 2 ≤ (modelCut X : ℝ) := Nat.le_ceil _
  have hhigh : (modelCut X : ℝ) < (X : ℝ) / Real.log X ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ (X : ℝ) / Real.log X ^ 2)
  have hmul : (modelCut X : ℝ) * Real.log X ^ 2 ≤ 2 * (X : ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < Real.log X ^ 2)).1
    rw [mul_div_assoc]
    linarith only [hs64, hs, hhigh]
  have h64 : (64 : ℝ) ≤ modelCut X := hs64.trans (hs.trans hlow)
  have hlt : (modelCut X : ℝ) < X := by
    have h4 : (4 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
    linarith only [hmul, h64, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (modelCut X))]
  refine ⟨by exact_mod_cast h64, by exact_mod_cast hlt, hs.trans hlow, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hl, mul_assoc, ← sq]
    exact hmul
  · rw [← he]
    exact Real.log_le_log (by positivity) hlow

/-- Prime number theorem for the fully sifted odd-even Gaussian model. -/
theorem tendsto_ballSifted_sqrt :
    Tendsto (fun X : ℕ => ((ballSifted X (Nat.sqrt X + 1)).card : ℝ) * Real.log X / X)
      atTop (𝓝 2) := by
  obtain ⟨C, _, hlow⟩ := oddEvenPrimes_card_lower
  obtain ⟨D, _, hupp⟩ := oddEvenPrimes_card_upper
  have hL : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log X) / Real.log X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hev : ∀ᶠ X : ℕ in atTop, 4096 ≤ X ∧ 2 ≤ Real.log X ∧
      Real.log (Real.log X) / Real.log X ≤ 1 / 4 :=
    (eventually_ge_atTop 4096).and ((hL.eventually (eventually_ge_atTop 2)).and
      (hll.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  have hK : Tendsto (fun X : ℕ => Real.log (modelCut X : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hL.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hev] with X h
    obtain ⟨hx, hl, hq⟩ := h
    have hb := (modelCut_bounds X hx hl hq).2.2.2.2
    change Real.log X / 2 ≤ Real.log (modelCut X : ℝ)
    linarith only [hb, (div_le_iff₀ (by linarith : 0 < Real.log X)).1 hq]
  have hratio : Tendsto (fun X : ℕ => Real.log (modelCut X : ℝ) / Real.log X) atTop (𝓝 1) := by
    have hleft : Tendsto (fun X : ℕ => 1 - 2 * (Real.log (Real.log X) / Real.log X))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hll.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with X h
      obtain ⟨hx, hl, hq⟩ := h
      have hl0 : 0 < Real.log X := by linarith
      rw [le_div_iff₀ hl0, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hl0.ne']
      exact (modelCut_bounds X hx hl hq).2.2.2.2
    · filter_upwards [hev] with X h
      obtain ⟨hx, hl, hq⟩ := h
      obtain ⟨hn, hlt, _⟩ := modelCut_bounds X hx hl hq
      rw [div_le_iff₀ (by linarith : 0 < Real.log X), one_mul]
      exact Real.log_le_log (by exact_mod_cast (show 0 < modelCut X by omega))
        (by exact_mod_cast hlt.le)
  have hp : Tendsto (fun X : ℕ => Real.log (modelCut X : ℝ) ^ (16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16)).comp hK
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hlo := (htwo.sub (hp.const_div_atTop C)).sub (hL.const_div_atTop 12)
  have hhi := ((htwo.add (hp.const_div_atTop D)).add (hL.const_div_atTop 86)).div hratio
    (by norm_num : (1 : ℝ) ≠ 0)
  rw [sub_zero, sub_zero] at hlo
  rw [add_zero, add_zero, div_one] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with X h
    obtain ⟨hx, hl, hq⟩ := h
    obtain ⟨hn, hlt, hs, hm, _⟩ := modelCut_bounds X hx hl hq
    have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hl0 : 0 < Real.log X := by linarith
    have hs' : Nat.sqrt X ≤ modelCut X := by
      have hnat : (Nat.sqrt X : ℝ) ≤ Real.sqrt X :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
      exact_mod_cast hnat.trans hs
    have hcard := (model_interval_bounds X (modelCut X) (by omega) hs' hn).1
    have hpr := hlow (modelCut X) X hn hlt
    rw [Nat.cast_sub hlt.le] at hpr
    have hsq := mul_le_mul_of_nonneg_right hs hl0.le
    have hnL := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (modelCut X))
    rw [le_div_iff₀ hx0]
    calc
      _ = 2 * (X : ℝ) - C * X / Real.log (modelCut X : ℝ) ^ (16 : ℝ) -
          12 * ((X : ℝ) / Real.log X) := by ring
      _ ≤ _ := by linarith only [hpr, hm, hsq, hnL, mul_le_mul_of_nonneg_right hcard hl0.le]
  · filter_upwards [hev] with X h
    obtain ⟨hx, hl, hq⟩ := h
    obtain ⟨hn, hlt, hs, hm, _⟩ := modelCut_bounds X hx hl hq
    have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hl0 : 0 < Real.log X := by linarith
    have hk0 : 0 < Real.log (modelCut X : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < modelCut X by omega))
    have hkl := Real.log_le_log (by exact_mod_cast (show 0 < modelCut X by omega) :
      (0 : ℝ) < modelCut X) (show (modelCut X : ℝ) ≤ X by exact_mod_cast hlt.le)
    have hs' : Nat.sqrt X ≤ modelCut X := by
      have hnat : (Nat.sqrt X : ℝ) ≤ Real.sqrt X :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
      exact_mod_cast hnat.trans hs
    have hcard := (model_interval_bounds X (modelCut X) (by omega) hs' hn).2
    have hpr := hupp (modelCut X) X (by omega) hlt
    rw [Nat.cast_sub hlt.le] at hpr
    have hnK := mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (α := ℝ) (modelCut X))
    change _ ≤ (2 + D / Real.log (modelCut X : ℝ) ^ (16 : ℝ) + 86 / Real.log X) /
      (Real.log (modelCut X : ℝ) / Real.log X)
    rw [le_div_iff₀ (div_pos hk0 hl0)]
    calc
      _ = ((ballSifted X (Nat.sqrt X + 1)).card : ℝ) * Real.log (modelCut X : ℝ) / X := by
        field_simp <;> ring
      _ ≤ _ := by
        rw [div_le_iff₀ hx0]
        calc
          _ ≤ 2 * (X : ℝ) + D * X / Real.log (modelCut X : ℝ) ^ (16 : ℝ) +
              86 * ((X : ℝ) / Real.log X) := by
            linarith only [hpr, hm, hnK, mul_le_mul_of_nonneg_right hcard hk0.le,
              Nat.cast_nonneg (α := ℝ) (modelCut X)]
          _ = _ := by ring

end FouvryIwaniec1997.Density
end ModelPntSection

section ModelRadiusSection
open Filter Topology GaussianChen

namespace FouvryIwaniec1997.Density

/-- Transfer the model prime count to a radius asymptotic to a positive multiple of X. -/
theorem tendsto_model_radius {Y : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hy : Tendsto (fun X : ℕ => (Y X : ℝ) / X) atTop (𝓝 r)) :
    Tendsto (fun X : ℕ => ((ballSifted (Y X) (Nat.sqrt (Y X) + 1)).card : ℝ) * Real.log X / X)
      atTop (𝓝 (2 * r)) := by
  have hx : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hyt : Tendsto (fun X : ℕ => (Y X : ℝ)) atTop atTop := by
    refine (hy.pos_mul_atTop hr hx).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with X hX
    exact div_mul_cancel₀ _ (ne_of_gt hX)
  have hY : Tendsto Y atTop atTop := tendsto_natCast_atTop_iff.mp hyt
  have hL : Tendsto (fun X : ℕ => Real.log (Y X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hyt
  -- log X / log Y = 1 - log (Y / X) / log Y eventually.
  have he := (hy.log hr.ne').div_atTop hL
  have h := ((tendsto_ballSifted_sqrt.comp hY).mul hy).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub he)
  rw [sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    hyt.eventually (eventually_gt_atTop 1)] with X hX hYX
  have hx0 : (0 : ℝ) < X := hX
  have hy0 : (0 : ℝ) < Y X := zero_lt_one.trans hYX
  have hl : 0 < Real.log (Y X) := Real.log_pos hYX
  simp only [Function.comp_apply, Real.log_div hy0.ne' hx0.ne']
  field_simp <;> ring

/-- The lower and upper integer radii of the mesh, relative to X. -/
theorem tendsto_radius_ratios (H : ℕ) (hh : 1 ≤ H) :
    Tendsto (fun X : ℕ => ((X * H / (H+1) : ℕ) : ℝ) / X) atTop (𝓝 ((H : ℝ) / (H+1))) ∧
    Tendsto (fun X : ℕ => ((X + X/H + 1 : ℕ) : ℝ) / X) atTop (𝓝 (1 + 1 / (H : ℝ))) := by
  have hx : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · have ha : 0 ≤ (H : ℝ) / (H + 1) := by positivity
    refine ((tendsto_nat_floor_mul_div_atTop ha).comp hx).congr ?_
    intro X
    rw [Function.comp_apply, div_mul_eq_mul_div, mul_comm (H : ℝ) (X : ℝ),
      ← Nat.cast_mul, ← Nat.cast_succ, Nat.floor_div_eq_div]
  · have ha : 0 < 1 / (H : ℝ) := one_div_pos.mpr (by exact_mod_cast (show 0 < H from hh))
    have hb : Tendsto (fun X : ℕ => ((X / H : ℕ) : ℝ) / X) atTop (𝓝 (1 / (H : ℝ))) := by
      refine ((tendsto_nat_floor_mul_div_atTop ha.le).comp hx).congr ?_
      intro X
      rw [Function.comp_apply, div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hb).add (hx.const_div_atTop 1)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with X hX
    have hx0 : (0 : ℝ) < X := hX
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_div, add_div, div_self hx0.ne']

end FouvryIwaniec1997.Density
end ModelRadiusSection

section RadiusEndsSection
/-! Specialize the two limits from ModelRadius to the one-sided endpoint
bounds of buchstab_bridge, using the eventual-neighborhood argument of Slack. -/


open Filter Topology GaussianChen

namespace FouvryIwaniec1997.Density

theorem eventually_radius_ends {A b : ℝ} {H : ℕ} (ha : 0 < A) (hb : 0 < b) (hh : 1 ≤ H) :
    ∀ᶠ X : ℕ in atTop,
      let L := X * H / (H + 1)
      let R := X + X / H + 1
      let T := (X : ℝ) / Real.log X
      b / 2 * (ballSifted L (Nat.sqrt L + 1)).card ≤ b * T + 1 / A * T ∧
      b * T - 1 / A * T ≤ b / 2 * (ballSifted R (Nat.sqrt R + 1)).card := by
  have hH : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H from hh)
  obtain ⟨hl, hr⟩ := tendsto_radius_ratios H hh
  have hL := (tendsto_model_radius (Y := fun X => X * H / (H + 1))
    (show 0 < (H : ℝ) / (H + 1) by positivity) hl).const_mul (b / 2)
  have hR := (tendsto_model_radius (Y := fun X => X + X / H + 1)
    (show 0 < 1 + 1 / (H : ℝ) by positivity) hr).const_mul (b / 2)
  -- The two limits already lie on opposite sides of b for every fixed H.
  have hleft : b / 2 * (2 * ((H : ℝ) / (H + 1))) < b + 1 / A := by
    rw [← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
    have hs : (H : ℝ) / (H + 1) < 1 :=
      (div_lt_one (show 0 < (H : ℝ) + 1 by positivity)).mpr (lt_add_of_pos_right _ zero_lt_one)
    exact (mul_lt_of_lt_one_right hb hs).trans (lt_add_of_pos_right b (one_div_pos.mpr ha))
  have hright : b - 1 / A < b / 2 * (2 * (1 + 1 / (H : ℝ))) := by
    rw [← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
    have hs : 1 < 1 + 1 / (H : ℝ) := lt_add_of_pos_right 1 (one_div_pos.mpr hH)
    exact (sub_lt_self b (one_div_pos.mpr ha)).trans (lt_mul_of_one_lt_right hb hs)
  filter_upwards [eventually_gt_atTop (1 : ℕ), hL.eventually (ge_mem_nhds hleft),
    hR.eventually (le_mem_nhds hright)] with X hX hsmall hlarge
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hT : 0 < (X : ℝ) / Real.log X := div_pos (zero_lt_one.trans hx) (Real.log_pos hx)
  have scale (y : ℝ) : b / 2 * y / ((X : ℝ) / Real.log X) = b / 2 * (y * Real.log X / X) := by
    rw [div_div_eq_mul_div, mul_assoc, mul_div_assoc]
  constructor
  · rw [← add_mul, ← div_le_iff₀ hT, scale]
    exact hsmall
  · rw [← sub_mul, ← le_div_iff₀ hT, scale]
    exact hlarge

end FouvryIwaniec1997.Density
end RadiusEndsSection

section ModelSplitSection
/-! Exact model counterpart to FI's BuchstabSieveBase.buchstab_ball_upper.
We telescope successive sieve cutoffs. The inert estimate uses FI's
TypeIIGrhBase.card_oddEvenBall_dvd_prime_le and the reciprocal-difference
comparison of Anon12Density/InertTail, here starting at z rather than √z. -/


open scoped Classical BigOperators
open GaussianChen

namespace FouvryIwaniec1997.Density

/-- Model points removed at an inert least prime in [z, sq). -/
noncomputable def modelInertSum (Y z sq : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ico z sq).filter (fun p => Nat.Prime p ∧ p % 4 = 3),
    ((ballSiftedDiv Y p p).card : ℝ)

private lemma model_step (Y p : ℕ) :
    ((ballSifted Y p).card : ℝ) - ((ballSifted Y (p + 1)).card : ℝ) =
      if Nat.Prime p then ((ballSiftedDiv Y p p).card : ℝ) else 0 := by
  have hsub : ballSifted Y (p + 1) ⊆ ballSifted Y p := by
    intro w hw
    obtain ⟨hB, hs⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hB, fun q hq hlt => hs q hq (by omega)⟩
  have hdiff : ballSifted Y p \ ballSifted Y (p + 1) =
      if Nat.Prime p then ballSiftedDiv Y p p else ∅ := by
    ext w
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hw, hn⟩
      obtain ⟨hB, hs⟩ := Finset.mem_filter.mp hw
      have hp : Nat.Prime p ∧ p ∣ gnorm w := by
        by_contra h
        apply hn
        refine Finset.mem_filter.mpr ⟨hB, ?_⟩
        intro q hq hlt hd
        by_cases he : q = p
        · subst q
          exact h ⟨hq, hd⟩
        · exact hs q hq (by omega) hd
      rw [if_pos hp.1]
      exact Finset.mem_filter.mpr ⟨hB, hp.2, hs⟩
    · by_cases hp : Nat.Prime p
      · rw [if_pos hp]
        intro hw
        obtain ⟨hB, hd, hs⟩ := Finset.mem_filter.mp hw
        exact ⟨Finset.mem_filter.mpr ⟨hB, hs⟩,
          fun hn => (Finset.mem_filter.mp hn).2 p hp (Nat.lt_succ_self p) hd⟩
      · simp [hp]
  rw [← Finset.cast_card_sdiff hsub, hdiff]
  by_cases hp : Nat.Prime p <;> simp [hp]

/-- Exact two-interval split; no relation between the radius and sq is required. -/
theorem buchstab_ball_identity (Y z z1 sq : ℕ) (hz : 5 ≤ z) (h01 : z ≤ z1) (h1s : z1 ≤ sq) :
    ((ballSifted Y z).card : ℝ) - ((ballSifted Y sq).card : ℝ) =
      (∑ p ∈ (Finset.Ico z z1).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        ((ballSiftedDiv Y p p).card : ℝ)) +
      (∑ p ∈ (Finset.Ico z1 sq).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        ((ballSiftedDiv Y p p).card : ℝ)) + modelInertSum Y z sq := by
  unfold modelInertSum
  simp only [Finset.sum_filter]
  rw [Finset.sum_Ico_consecutive _ h01 h1s, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ Finset.Ico z sq,
        (((ballSifted Y p).card : ℝ) - ((ballSifted Y (p + 1)).card : ℝ)) := by
      simpa only [neg_sub_neg] using
        (Finset.sum_Ico_sub (fun n : ℕ => -((ballSifted Y n).card : ℝ)) (h01.trans h1s)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [model_step]
      by_cases hpr : Nat.Prime p
      · have hzp := (Finset.mem_Ico.mp hp).1
        have hodd := hpr.eq_two_or_odd.resolve_left (by omega)
        rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> simp [hpr, h]
      · simp [hpr]

lemma modelInertSum_nonneg (Y z sq : ℕ) : 0 ≤ modelInertSum Y z sq := by
  unfold modelInertSum
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma inert_step_le (Y p : ℕ) (hp : Nat.Prime p) (h3 : p % 4 = 3) :
    ((ballSiftedDiv Y p p).card : ℝ) ≤ 50 * ((Y : ℝ) / (p : ℝ) ^ 2) := by
  have hsub : ballSiftedDiv Y p p ⊆ (oddEvenBall Y).filter (fun w => p ∣ gnorm w) := by
    intro w hw
    obtain ⟨hB, hd, _⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hB, hd⟩
  have hb := card_oddEvenBall_dvd_prime_le Y p hp (by omega)
  rw [if_neg (by omega : p % 4 ≠ 1)] at hb
  refine le_trans ?_ (hb.trans ?_)
  · exact_mod_cast Finset.card_le_card hsub
  split
  · rename_i hsq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hratio : 1 ≤ (Y : ℝ) / (p : ℝ) ^ 2 :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast hsq)
    have hroot := Real.sqrt_le_self_iff.mpr (Or.inr hratio)
    have hmain := mul_le_mul_of_nonneg_right (show Real.pi / 4 ≤ 1 by linarith [Real.pi_le_four])
      (show 0 ≤ (Y : ℝ) / (p : ℝ) ^ 2 by positivity)
    rw [mul_div_assoc]
    linarith only [hmain, hroot, hratio]
  · positivity

/-- Uniform in the upper cutoff, including the empty interval. -/
theorem modelInertSum_le (Y z sq : ℕ) (hz : 5 ≤ z) (hzs : z ≤ sq) :
    modelInertSum Y z sq ≤ 100 * (Y : ℝ) / (z : ℝ) := by
  unfold modelInertSum
  calc
    _ ≤ ∑ p ∈ (Finset.Ico z sq).filter (fun p => Nat.Prime p ∧ p % 4 = 3),
        50 * ((Y : ℝ) / (p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hpr, h3⟩ := Finset.mem_filter.mp hp
      exact inert_step_le Y p hpr h3
    _ ≤ ∑ p ∈ Finset.Ico z sq, 50 * ((Y : ℝ) / (p : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Finset.Ico z sq,
        (-(100 * (Y : ℝ) / ((p + 1 : ℕ) : ℝ)) - -(100 * (Y : ℝ) / (p : ℝ))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (show 1 ≤ p from le_trans (by omega : 1 ≤ z) (Finset.mem_Ico.mp hp).1)
      have hp0 : (0 : ℝ) < p := by linarith
      have htel : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) - 2 / ((p : ℝ) + 1) := by
        field_simp <;> linarith
      push_cast
      calc
        _ = 50 * (Y : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
        _ ≤ 50 * (Y : ℝ) * (2 / (p : ℝ) - 2 / ((p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left htel (by positivity)
        _ = _ := by ring
    _ = -(100 * (Y : ℝ) / (sq : ℝ)) - -(100 * (Y : ℝ) / (z : ℝ)) :=
      Finset.sum_Ico_sub (fun p : ℕ => -(100 * (Y : ℝ) / (p : ℝ))) hzs
    _ ≤ _ := by linarith [show 0 ≤ 100 * (Y : ℝ) / (sq : ℝ) by positivity]

end FouvryIwaniec1997.Density
end ModelSplitSection

section BuchstabBridgeSection
/-! Only the smaller model needs a thin-strip upper bound. On the larger
model the discarded terms have the right sign for the lower estimate. -/

namespace FouvryIwaniec1997.Density

lemma actualBand_nonneg (X z w : ℕ) : 0 ≤ actualBand X z w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => pairWeight_nonneg p

lemma modelBand_nonneg (Y z w : ℕ) : 0 ≤ modelBand Y z w :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma model_top_split {Y z w q : ℕ} (hz : 5 ≤ z) (hzw : z ≤ w) (hw : w ≤ q) :
    ((ballSifted Y z).card : ℝ) - modelBand Y z w =
      ((ballSifted Y q).card : ℝ) + modelBand Y w q + modelInertSum Y z q := by
  have he := buchstab_ball_identity Y z w q hz hzw hw
  unfold modelBand
  linarith only [he]

theorem buchstab_bridge {X L R z w q l r : ℕ} {b main eA eB eM eT eS : ℝ}
    (hb : 0 ≤ b) (hz : 5 ≤ z) (hzw : z ≤ w) (hw : w ≤ q) (hl : w ≤ l) (hr : w ≤ r)
    (ha : actualBand X w q ≤ eA)
    (hlo : siftedSum X z ≤ b / 2 * (ballSifted L z).card + eB)
    (hhi : b / 2 * (ballSifted R z).card - eB ≤ siftedSum X z)
    (hm : b / 2 * modelBand L z w - eM ≤ actualBand X z w ∧
      actualBand X z w ≤ b / 2 * modelBand R z w + eM)
    (htl : b / 2 * (ballSifted L l).card ≤ main + eT)
    (htr : main - eT ≤ b / 2 * (ballSifted R r).card)
    (hs : b / 2 * (modelBand L w l + modelInertSum L z l) ≤ eS) :
    |siftedSum X q - main| ≤ eA + eB + eM + eT + eS := by
  have he : siftedSum X q = siftedSum X z - actualBand X z w - actualBand X w q :=
    buchstab_admissible_identity X z w q hzw hw
  have hn := actualBand_nonneg X w q
  have h0 := div_nonneg hb (by norm_num : (0 : ℝ) ≤ 2)
  have hS0 := mul_nonneg h0 (add_nonneg (modelBand_nonneg L w l) (modelInertSum_nonneg L z l))
  have hR0 := mul_nonneg h0 (add_nonneg (modelBand_nonneg R w r) (modelInertSum_nonneg R z r))
  rw [he, abs_le]
  constructor
  · have h := congrArg (fun x : ℝ => b / 2 * x) (model_top_split (Y := R) hz hzw hr)
    linarith only [h, ha, hhi, hm.2, htr, hR0, hS0, hs]
  · have h := congrArg (fun x : ℝ => b / 2 * x) (model_top_split (Y := L) hz hzw hl)
    linarith only [h, ha, hn, hlo, hm.1, htl, hs]

end FouvryIwaniec1997.Density
end BuchstabBridgeSection

section ThinRecipSection
/-! Adapted from FouvryIwaniec1997PrimesX2PlusP2.BuchstabSieve,
`primeSum_thin_strip_upper` (the square-root estimate and `hsum_inv_thin`,
lines 304–309 and 376–395), with variable endpoints and error budget. -/


open Filter Real

namespace FouvryIwaniec1997.Density

/-- Uniform reciprocal mass of split primes in the strip just below √X. -/
theorem eventually_thin_recip {A : ℝ} (ha : 100 ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ w q : ℕ, (X : ℝ) ^ (1 / 2 - 1 / A) ≤ (w : ℝ) →
      w ≤ q → q ≤ Nat.sqrt X + 1 →
      (∑ p ∈ (Finset.Ico w q).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / p) ≤
        10 / A := by
  obtain ⟨C, _, hmert⟩ := GaussianChen.gMertens_sum_inv_error
  have hA : 0 < A := by linarith only [ha]
  have he : 1 / A ≤ 1 / (4 : ℝ) := by
    rw [div_le_iff₀ hA]
    linarith only [ha]
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / A)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / A)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ), ht.eventually (eventually_ge_atTop 5),
    hl.eventually (eventually_ge_atTop (2 * C * A))] with X hX h5 hC
  intro w q hw hwq hq
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans hx
  have hw5 : 5 ≤ w := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hx.le
      (show 1 / A ≤ 1 / 2 - 1 / A by linarith only [he])
    exact_mod_cast (show (5 : ℝ) ≤ w from h5.trans (hpow.trans hw))
  have hwpos : 0 < log (w : ℝ) := log_pos (by exact_mod_cast (show 1 < w by omega))
  have hqpos : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hw
  rw [Real.log_rpow hx0] at hlo
  have hhi : log (q : ℝ) ≤ (1 / 2 + 1 / A) * log (X : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
    have hs1 := Real.one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / A) := le_trans (by norm_num) h5
    rw [← Real.log_rpow hx0]
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast (show 0 < q by omega)
    rw [Real.rpow_add hx0]
    calc
      (q : ℝ) ≤ (Nat.sqrt X : ℝ) + 1 := by exact_mod_cast hq
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * 2 := by linarith only [hs, hs1]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hscale : log (X : ℝ) ≤ 4 * log (w : ℝ) := by
    linarith only [hlo, mul_le_mul_of_nonneg_right he (log_pos hx).le]
  have hmain : log (log (q : ℝ) / log (w : ℝ)) ≤ 8 * (1 / A) := by
    refine (Real.log_le_sub_one_of_pos (div_pos hqpos hwpos)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hwpos]
    linarith only [hlo, hhi, mul_le_mul_of_nonneg_left hscale (show 0 ≤ 1 / A by positivity)]
  have herr : C / log (w : ℝ) ≤ 2 / A := by
    rw [div_le_div_iff₀ hwpos hA]
    linarith only [hC, hscale]
  have hsum := sum_thin_two_div_le_gPrimeAnnulus w q hw5 hwq
  have hm := (abs_le.mp (hmert w q (by omega) hwq)).2
  refine hsum.trans (le_trans ?_ (show 8 * (1 / A) + 2 / A = 10 / A by ring).le)
  linarith only [hm, hmain, herr]

end FouvryIwaniec1997.Density
end ThinRecipSection

section ThinQuotientSection
/-! Thin-strip model estimate. Adapted from the quotient cover in ModelBox and
its filter argument (modelBox_bound), using the endpoint limit in ModelPnt.
The conversion from a real exponent to a cube follows PairPower.rest_three_halves. -/


open scoped Classical
open Filter Topology GaussianChen

namespace FouvryIwaniec1997.Density

private lemma thinQuotient_cube {X p : ℕ} (hx : (1 : ℝ) < X)
    (hlo : (X : ℝ) ^ (49 / 100 : ℝ) ≤ (p : ℝ)) : X < p ^ 3 := by
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans hx
  have h : (X : ℝ) < (p : ℝ) ^ 3 := by
    calc
      (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (X : ℝ) ^ ((49 / 100 : ℝ) * (↑(3 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
      _ = ((X : ℝ) ^ (49 / 100 : ℝ)) ^ 3 := Real.rpow_mul_natCast hx0.le _ 3
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hlo 3
  exact_mod_cast h

/-- For a split prime in the thin strip, the quotient already has the full
square-root sieve. The bound is uniform for radii between X/3 and X. -/
theorem eventually_thin_quotient :
    ∀ᶠ X : ℕ in atTop, ∀ Y p : ℕ, X ≤ 3 * Y → Y ≤ X → Nat.Prime p → p % 4 = 1 →
      (X : ℝ) ^ (49 / 100 : ℝ) ≤ (p : ℝ) → p ≤ Nat.sqrt Y →
      ((ballSiftedDiv Y p p).card : ℝ) ≤ 50 * ((X : ℝ) / Real.log X) * (2 / (p : ℝ)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (tendsto_ballSifted_sqrt.eventually (ge_mem_nhds (by norm_num : (2 : ℝ) < 3)))
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_ge_atTop (3 * (K + 3) ^ 2)]
    with X hX hlarge
  intro Y p hXY hYX hp hp4 hlo hhi
  let M := Y / p
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  -- The two ends of the prime range give the cutoff and the uniform PNT threshold.
  have hcut : Nat.sqrt M + 1 ≤ p := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    apply lt_of_not_ge
    intro hge
    apply (not_le_of_gt (hYX.trans_lt (thinQuotient_cube hx hlo)))
    rw [pow_succ]
    exact (Nat.le_div_iff_mul_le hp.pos).1 hge
  have hsub : ballSifted M p ⊆ ballSifted M (Nat.sqrt M + 1) := by
    intro w hw
    obtain ⟨hB, hs⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hB, fun q hq hlt => hs q hq (hlt.trans_le hcut)⟩
  have hcard : ((ballSiftedDiv Y p p).card : ℝ) ≤
      2 * ((ballSifted M (Nat.sqrt M + 1)).card : ℝ) := by
    exact_mod_cast (card_ballSiftedDiv_le_two_mul (Y := Y) (M := M) hp hp4 le_rfl).trans
      (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  have hroot : Nat.sqrt Y ≤ M :=
    (Nat.le_div_iff_mul_le hp.pos).2 ((Nat.mul_le_mul_left _ hhi).trans (Nat.sqrt_le Y))
  have hKM : K + 3 ≤ M := (Nat.le_sqrt'.2 (show (K + 3) ^ 2 ≤ Y by omega)).trans hroot
  have hm3 : 3 ≤ M := by omega
  have hm0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hP : ((ballSifted M (Nat.sqrt M + 1)).card : ℝ) * Real.log M ≤ 3 * (M : ℝ) :=
    (div_le_iff₀ hm0).1 (hK M (by omega))
  -- Absorb rounding in the fourth power before taking logarithms.
  have hfour : X ≤ M ^ 4 := by
    have h2 : 2 * (M + 1) ≤ M ^ 2 := by
      rw [pow_two]
      exact (show 2 * (M + 1) ≤ 3 * M by omega).trans (Nat.mul_le_mul_right M hm3)
    calc
      X ≤ 3 * Y := hXY
      _ ≤ 4 * (M + 1) ^ 2 := Nat.mul_le_mul (by decide)
        ((Nat.lt_succ_sqrt' Y).le.trans (pow_le_pow_left₀ (by positivity)
          (Nat.succ_le_succ hroot) 2))
      _ = (2 * (M + 1)) ^ 2 := by ring
      _ ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = M ^ 4 := by ring
  have hlog : Real.log X ≤ 4 * Real.log M := by
    have h := Real.log_le_log hx0 (show (X : ℝ) ≤ (M : ℝ) ^ 4 by exact_mod_cast hfour)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hbound : ((ballSiftedDiv Y p p).card : ℝ) * Real.log X ≤ 24 * (M : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hcard hL.le, hP,
      mul_le_mul_of_nonneg_left hlog
        (show (0 : ℝ) ≤ (ballSifted M (Nat.sqrt M + 1)).card by positivity)]
  have hprod : (M : ℝ) * p ≤ X := by exact_mod_cast (Nat.div_mul_le_self Y p).trans hYX
  calc
    _ ≤ 100 * (X : ℝ) / (Real.log X * p) := by
      apply (le_div_iff₀ (mul_pos hL hp0)).2
      linarith only [mul_le_mul_of_nonneg_right hbound hp0.le, hprod, hx0]
    _ = _ := by field_simp <;> ring

end FouvryIwaniec1997.Density
end ThinQuotientSection

section ThinActualSection
/-! Adapted from FouvryIwaniec1997PrimesX2PlusP2.BuchstabSieve,
depending only on its base estimates: in place of the fixed strip in
the private lemma `primeSum_thin_strip_upper`, keep the reciprocal sum explicit
and use the cutoff ⌊X^(19/1000)⌋. -/


open scoped Classical Topology
open Filter Real

namespace FouvryIwaniec1997.Density

-- Logarithmic absorption as in Anon12Density.ShellGrowth.shellGrowth_log.
private lemma thinActual_power {a ε : ℝ} (ha : a < 1) (hε : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ a * log X ^ k ≤ ε * X := by
  have h : Tendsto (fun X : ℕ => log X ^ k / (X : ℝ) ^ (1 - a)) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr ha)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h'.comp tendsto_natCast_atTop_atTop
  have ht := h.const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (ge_mem_nhds hε)] with X hX he
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  change C * (log X ^ k / (X : ℝ) ^ (1 - a)) ≤ ε at he
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at he
  calc
    _ = C * log X ^ k * (X : ℝ) ^ a := by ring
    _ ≤ ε * (X : ℝ) ^ (1 - a) * (X : ℝ) ^ a := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private lemma thinActual_mass : ∀ᶠ X : ℕ in atTop, totalMass X ≤ (X : ℝ) := by
  obtain ⟨C, _, hC⟩ := totalMass_asymp
  filter_upwards [eventually_ge_atTop 16, thinActual_power (by norm_num : (3 : ℝ) / 4 < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) C 3] with X hx herr
  have hmain := mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) X)
  linarith only [hmain, (abs_le.mp ((hC X hx).trans herr)).2]

private lemma thinActual_product :
    ∀ᶠ X : ℕ in atTop, let z := ⌊(X : ℝ) ^ (19 / 1000 : ℝ)⌋₊
    5 ≤ z ∧ sieveProdA z ≤ 1000 / log X := by
  obtain ⟨z₀, hz₀, hV⟩ := sieveProdB_upper
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (19 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop (z₀ : ℝ))]
    with X hX hcut
  let z := ⌊(X : ℝ) ^ (19 / 1000 : ℝ)⌋₊
  have hz : z₀ ≤ z := Nat.le_floor hcut
  have hz5 : 5 ≤ z := by omega
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  obtain ⟨_, _, hv, hlog⟩ := hV z hz
  have hlz : 0 < log z := by linarith only [hlog]
  -- As in Anon12Density.SieveRate.sieveRate_cutoff, the floor loses at most
  -- a factor of two on the logarithmic scale.
  have hsq : (X : ℝ) ^ (19 / 1000 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have hlt : (X : ℝ) ^ (19 / 1000 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have hz' : (5 : ℝ) ≤ z := by exact_mod_cast hz5
    nlinarith only [hlt, hz', sq_nonneg ((z : ℝ) - 1)]
  have hscale := Real.log_le_log (by positivity) hsq
  rw [Real.log_rpow hx0, Real.log_pow] at hscale
  push_cast at hscale
  obtain ⟨hb, hb'⟩ := partialBias_bounds z
  refine ⟨hz5, ?_⟩
  calc
    sieveProdA z = partialBias z * sieveProdB z := (partialBias_mul_sieveProdB z).symm
    _ ≤ partialBias z * (6 / log z) := mul_le_mul_of_nonneg_left
      ((sieveProdB_le_sieveV0 z).trans hv) (by linarith only [hb])
    _ ≤ (3 / 2) * (6 / log z) := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = 9 / log z := by ring
    _ ≤ 1000 / log X := by
      rw [div_le_div_iff₀ hlz hl]
      linarith only [hscale, hl]

private lemma thinActual_level : ∀ᶠ X : ℕ in atTop,
    (X : ℝ) ^ (57 / 1000 : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) / ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (3 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 2)] with X hX h2
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx
  have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hx0.le, sq]
    exact_mod_cast Nat.sqrt_le X
  have hq : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hone : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
    push_cast
    linarith only [hs, hone]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (X : ℝ) ^ (57 / 1000 : ℝ) * ((X : ℝ) ^ (3 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
        (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num

/-- The actual thin band costs O(1/A) on the X/log X scale, uniformly in w. -/
theorem eventually_thin_actual {A : ℝ} (ha : 100 ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ w : ℕ, (X : ℝ) ^ (1/2 - 1/A) ≤ (w : ℝ) →
      w ≤ Nat.sqrt X + 1 →
      (let q := Nat.sqrt X + 1;
        (∑ p ∈ (Finset.Ico w q).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) / p) ≤ 10 / A) →
      actualBand X w (Nat.sqrt X + 1) ≤ 100000 / A * ((X : ℝ) / Real.log X) := by
  obtain ⟨C, hC, hthin⟩ := thin_strip_upper
  have ha0 : 0 < A := by linarith only [ha]
  have hc0 : 0 < C := by linarith only [hC]
  let D := fun X : ℕ => (X : ℝ) ^ (56 / 100 : ℝ) / ((Nat.sqrt X + 1 : ℕ) : ℝ)
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (57 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 57 / 1000)).comp tendsto_natCast_atTop_atTop
  have hD : Tendsto D atTop atTop := tendsto_atTop_mono' atTop thinActual_level hpow
  have hL : Tendsto (fun X => log (D X)) atTop atTop := Real.tendsto_log_atTop.comp hD
  have he : Tendsto (fun X => C * (log (D X)) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hL).const_mul C
  filter_upwards [eventually_ge_atTop 16, thinActual_mass, thinActual_product, thinActual_level,
    hL.eventually (eventually_ge_atTop 0), he.eventually (ge_mem_nhds zero_lt_one),
    thinActual_power (by norm_num : (99 : ℝ) / 100 < 1) (by positivity : 0 < 1 / A) C 1]
    with X hX hmass hprod hlevel hlogD herr hrem
  intro w hw hwq hsum
  let z := ⌊(X : ℝ) ^ (19 / 1000 : ℝ)⌋₊
  let q := Nat.sqrt X + 1
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hz : (z : ℝ) ≤ (X : ℝ) ^ (19 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hzw : z < w := by
    have hinv : 1 / A ≤ (1 / 100 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    have hexp : (19 / 1000 : ℝ) < 1 / 2 - 1 / A := by linarith only [hinv]
    exact Nat.cast_lt.mp ((hz.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx hexp)).trans_le hw)
  have hz3 : (z : ℝ) ^ (3 : ℕ) ≤ D X := by
    calc
      _ ≤ ((X : ℝ) ^ (19 / 1000 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hz 3
      _ = (X : ℝ) ^ (57 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ _ := hlevel
  have hcoef : 5 / 3 + C * (log (D X)) ^ (-(1 / 10 : ℝ)) ≤ 3 := by linarith only [herr]
  have hcoef0 : 0 ≤ 5 / 3 + C * (log (D X)) ^ (-(1 / 10 : ℝ)) := by
    exact add_nonneg (by norm_num) (mul_nonneg hc0.le (Real.rpow_nonneg hlogD _))
  have hv0 : 0 ≤ sieveProdA z := by rw [← sieveV1_eq_sieveProdA]; exact (sieveV1_pos z).le
  have hm : totalMass X * sieveProdA z ≤ X * (1000 / log X) :=
    mul_le_mul hmass hprod.2 hv0 (Nat.cast_nonneg _)
  have hr : C * (X : ℝ) ^ (99 / 100 : ℝ) ≤ 1 / A * ((X : ℝ) / log X) := by
    rw [← mul_div_assoc, le_div_iff₀ hl]
    simpa only [pow_one] using hrem
  have hs0 : 0 ≤ ∑ p ∈ (Finset.Ico w q).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
      (2 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  refine (hthin X z w q hX hprod.1 hzw hwq hz3).trans ?_
  calc
    _ ≤ (X : ℝ) * (1000 / log X) * 3 * (10 / A) + 1 / A * ((X : ℝ) / log X) :=
      by exact add_le_add (mul_le_mul (mul_le_mul hm hcoef hcoef0 (by positivity)) hsum hs0 (by positivity)) hr
    _ = 30001 / A * ((X : ℝ) / log X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) ha0.le) (by positivity)

end FouvryIwaniec1997.Density
end ThinActualSection

section ThinModelSection
open Finset Filter Real
namespace FouvryIwaniec1997.Density

/-- Use the same reciprocal sum as for the actual strip, but with a
possibly smaller upper endpoint. The model radius never exceeds X. -/
theorem eventually_thin_model {A : ℝ} (ha : 100 ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∀ Y w : ℕ, X ≤ 3 * Y → Y ≤ X →
      (X : ℝ) ^ (1 / 2 - 1 / A) ≤ (w : ℝ) → w ≤ Nat.sqrt Y + 1 →
      modelBand Y w (Nat.sqrt Y + 1) ≤ 500 / A * ((X : ℝ) / log X) := by
  have ha0 : 0 < A := by linarith
  have he : (49 / 100 : ℝ) ≤ 1 / 2 - 1 / A := by
    have h : 1 / A ≤ 1 / 100 := (div_le_iff₀ ha0).mpr (by linarith only [ha])
    linarith
  filter_upwards [eventually_gt_atTop 1, eventually_thin_quotient, eventually_thin_recip ha]
    with X hx hpt hsum
  intro Y w hxy hy hw hwq
  have hx' : (1 : ℝ) < X := by exact_mod_cast hx
  have hl := log_pos hx'
  have hq := Nat.succ_le_succ (Nat.sqrt_le_sqrt hy)
  let P := (Ico w (Nat.sqrt Y + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  let C := 50 * ((X : ℝ) / log X)
  change (∑ p ∈ P, ((ballSiftedDiv Y p p).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ p ∈ P, C * (2 / (p : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi, hp, hp4⟩ := mem_filter.mp hp
      obtain ⟨hwp, hpq⟩ := mem_Ico.mp hi
      exact hpt Y p hxy hy hp hp4
        ((rpow_le_rpow_of_exponent_le hx'.le he).trans (hw.trans (Nat.cast_le.mpr hwp)))
        (Nat.le_of_lt_succ hpq)
    _ = C * ∑ p ∈ P, 2 / (p : ℝ) := (mul_sum _ _ _).symm
    _ ≤ C * (10 / A) := mul_le_mul_of_nonneg_left (hsum w _ hw hwq hq) (by unfold C; positivity)
    _ = _ := by unfold C; ring

end FouvryIwaniec1997.Density
end ThinModelSection

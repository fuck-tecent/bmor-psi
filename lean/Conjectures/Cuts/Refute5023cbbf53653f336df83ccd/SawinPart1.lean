import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinCompat
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/

/-!
# Sawin's explicit bound

We combine a finite multiquadratic construction and a lattice estimate
with a proof of the required unbounded tower. The tower argument uses a
finite filtration inequality, central extensions and quadratic norm bounds.
The final step compares restricted zeta functions by translation of a weighted
lattice sum. Attribution for adapted project proofs appears in the sections below.
-/

section
/-!
# Sawin's explicit bound using an absolute class number estimate

This route uses 42 quadratic generators and 376 inert primes, all 1 modulo 4.
The greater multiplicity makes a Minkowski representative and a convergent
series at 17/16 sufficient. It avoids the relative residue estimate.

H1 is the infinite extension input from Sawin, arXiv:2605.20579, Lemma 11.
H2 is the finite multiquadratic construction. H3 is a one-field estimate.
The transfer lemmas below are adapted from @rautej1's R1.H2.R1.H1.R1.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
open NumberField Module Real Filter EuclideanGeometry
open scoped NumberField EuclideanGeometry

/-- The inert case of the totally real tower construction. -/
def H1 : Prop :=
  ∀ (T S : List ℕ), T.Nodup → S.Nodup →
    (∀ q ∈ T, q.Prime ∧ q % 2 = 1) → T.prod % 4 = 3 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p) →
    4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 →
    ∀ (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
      (r : {q : ℕ // q ∈ T} → M),
      (∀ q, (r q)^2 = (q.val : M)) → Algebra.adjoin ℚ (Set.range r) = ⊤ →
      finrank ℚ M = 2^T.length →
      ∀ N : ℕ, ∃ (F : Type) (_ : Field F) (_ : NumberField F)
        (_ : IsTotallyReal F) (_ : Algebra M F),
        N ≤ finrank ℚ F ∧ differentIdeal (𝓞 M) (𝓞 F) = ⊤ ∧
        ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
          Nat.card (P.primesOver (𝓞 F)) = finrank M F

/-- Adjoin the positive square roots. Control the discriminant and all
unramified local degrees away from the radicands. -/
def H2 : Prop :=
  ∀ (L S : List ℕ), L.Nodup → (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    12 * L.prod ≤ 2^254 →
    (∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∀ q ∈ L, q < p) →
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsTotallyReal M)
      (r : {q : ℕ // q ∈ L ++ [3]} → M),
      (∀ q, (r q)^2 = (q.val : M)) ∧ Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
      finrank ℚ M = 2^(L ++ [3]).length ∧
      |(discr M : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ M ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2

/-- A finite field-to-plane bound. There is no asymptotic class number input. -/
def H3 : Prop :=
  ∀ (S : List ℕ), S.Nodup → S.length = 376 →
    (∀ p ∈ S, p.Prime ∧ p % 4 = 1) → 144 * S.prod^2 + 1 < (2^133)^70 →
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
      |(discr F : ℝ)| ≤ ((2:ℝ)^127)^finrank ℚ F →
      (∀ q ∈ ([3,5,7] : List ℕ), ∃ x : F, x^2 = q) →
      (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F),
        P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ ≤ 2) →
      ∃ U : Finset SawinPlane, ((2:ℝ)^270)^finrank ℚ F ≤ U.card ∧
        (U.card : ℝ) ^ (1 + 1/70 : ℝ) ≤ (Erdos90.maxUnitDistances U.card : ℝ)

section Transfer
variable {M F : Type*} [Field M] [NumberField M] [Field F] [NumberField F] [Algebra M F]

theorem ef_eq_one_of_split_count (p : Ideal (𝓞 M)) [p.IsPrime]
    (split : Nat.card (p.primesOver (𝓞 F)) = Module.finrank M F)
    (Q : p.primesOver (𝓞 F)) :
    Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1 := by
  classical
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let mass := fun q : p.primesOver (𝓞 F) => q.1.ramificationIdx (𝓞 M) * q.1.inertiaDeg (𝓞 M)
  have total : ∑ q : p.primesOver (𝓞 F), mass q = Module.finrank M F := by
    rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
    exact Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F)
  have ge (q : p.primesOver (𝓞 F)) : 1 ≤ mass q :=
    Nat.mul_pos (Ideal.ramificationIdx_pos (𝓞 M) q.1) (Ideal.inertiaDeg_pos q.1 _)
  have one : mass Q = 1 := by
    by_contra h
    have lt : (∑ _ : p.primesOver (𝓞 F), 1) < ∑ q : p.primesOver (𝓞 F), mass q :=
      Finset.sum_lt_sum (fun q _ => ge q) ⟨Q,Finset.mem_univ _, Nat.lt_of_le_of_ne (ge Q) (Ne.symm h)⟩
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,split,total,lt_self_iff_false] at lt
  exact (mul_eq_one_iff_of_one_le (Ideal.ramificationIdx_pos (𝓞 M) Q.1) (Ideal.inertiaDeg_pos Q.1 _)).mp one

private theorem abs_discr_natAbs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem baseTower_transfer {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.1.ramificationIdx ℤ = e p ∧ P.1.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      Q.1.ramificationIdx (𝓞 M) = 1 ∧ Q.1.inertiaDeg (𝓞 M) = 1) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.1.ramificationIdx ℤ = e p ∧ Q.1.inertiaDeg ℤ ≤ 2) := by
  refine ⟨?_,?_,?_⟩
  · have d : (discr F).natAbs = (discr M).natAbs ^ Module.finrank M F := by
      simpa [unram] using natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        M (𝓞 M) F (𝓞 F)
    calc
      |(discr F : ℝ)| = |(discr M : ℝ)| ^ Module.finrank M F := by
        simpa only [abs_discr_natAbs, Nat.cast_pow] using congrArg (Nat.cast (R:=ℝ)) d
      _ ≤ (R ^ Module.finrank ℚ M) ^ Module.finrank M F :=
        pow_le_pow_left₀ (abs_nonneg _) root _
      _ = _ := by rw [← pow_mul,Module.finrank_mul_finrank]
  · intro q hq
    obtain ⟨x,hx⟩ := radicals q hq
    exact ⟨algebraMap M F x, by simpa using congrArg (algebraMap M F) hx⟩
  · intro p hp Q
    let B := Q.1.under (𝓞 M)
    let P := Ideal.primesOver.mk (Ideal.span {(p : ℤ)}) B
    obtain ⟨he,hf⟩ := base p hp P
    obtain ⟨heQ,hfQ⟩ := split p hp Q
    simpa only [Ideal.ramificationIdx_tower (R:=ℤ) B Q.1,Ideal.inertiaDeg_tower (R:=ℤ) B Q.1,
      heQ,hfQ,mul_one] using And.intro he hf

theorem baseTower_of_split_count {S T : List ℕ} {e : ℕ → ℕ} {R : ℝ}
    (root : |(discr M : ℝ)| ≤ R ^ Module.finrank ℚ M)
    (radicals : ∀ q ∈ T, ∃ x : M, x^2=q)
    (base : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      P.ramificationIdx ℤ = e p ∧ P.inertiaDeg ℤ ≤ 2)
    (unram : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (split : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
      Nat.card (P.primesOver (𝓞 F)) = Module.finrank M F) :
    |(discr F : ℝ)| ≤ R ^ Module.finrank ℚ F ∧
      (∀ q ∈ T, ∃ x : F, x^2=q) ∧
      (∀ p ∈ S, ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        Q.ramificationIdx ℤ = e p ∧ Q.inertiaDeg ℤ ≤ 2) := by
  obtain ⟨d,r,localData⟩ := baseTower_transfer root radicals
    (fun p hp P => base p hp P.1 P.2) unram (fun p hp Q => by
      let P := Q.1.under (𝓞 M)
      let basePrime := Ideal.primesOver.mk (Ideal.span {(p:ℤ)}) P
      exact ef_eq_one_of_split_count P (split p hp P basePrime.2)
        (Ideal.primesOver.mk P Q.1))
  exact ⟨d,r,fun p hp Q hQ => localData p hp ⟨Q,hQ⟩⟩

end Transfer

lemma nonsquare {p D : ℕ} (pr : p.Prime) (large : 3 < p) (one : p % 4 = 1)
    (test : (D % p)^((p-1)/2) % p = p-1) : ∀ x : ℕ, x*x % p ≠ D % p := by
  intro x hx
  rw [← hx, ← Nat.pow_mod, ← sq, ← pow_mul, show 2*((p-1)/2) = p-1 by omega] at test
  by_cases h : p ∣ x
  · have hz := Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega : p-1 ≠ 0))
    omega
  · have hm := Nat.ModEq.pow_card_sub_one_eq_one pr (pr.coprime_iff_not_dvd.mpr h).symm
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega

lemma small_factor_test {p : ℕ} (lo : 191 < p) (hi : p < 14400)
    (cop : Nat.gcd p (Nat.factorial 120) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm le dvd
  have bound : Nat.sqrt p < 120 := Nat.sqrt_lt.mpr (by omega)
  have h := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) (by omega : m ≤ 120))
  rw [cop] at h
  have := Nat.le_of_dvd (by decide) h
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → Erdos90.SawinExplicitStatement := by
  intro tower base finite
  let L : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
  let T := L ++ [3]
  let S : List ℕ :=
    [197,241,257,313,373,389,409,421,449,457,461,541,557,569,577,593,
     617,641,673,757,761,797,821,829,853,857,881,929,937,1021,1033,1129,
     1181,1213,1229,1249,1277,1301,1373,1381,1433,1493,1601,1693,1697,1709,1733,1741,
     1753,1777,1801,1861,1873,1889,1949,1973,1993,2053,2069,2081,2089,2137,2141,2153,
     2221,2237,2269,2297,2309,2333,2357,2377,2389,2393,2441,2477,2549,2557,2593,2693,
     2741,2777,2801,2833,2861,2897,2909,2953,2957,2969,3037,3049,3061,3089,3109,3121,
     3137,3169,3209,3217,3221,3253,3301,3329,3361,3373,3389,3433,3449,3461,3469,3529,
     3533,3541,3593,3613,3637,3697,3701,3769,3793,3797,3881,3889,3929,4021,4073,4093,
     4133,4157,4217,4229,4241,4289,4297,4337,4349,4373,4397,4421,4441,4457,4481,4493,
     4549,4649,4729,4793,4813,4861,4877,4937,4957,4969,4993,5021,5077,5113,5189,5197,
     5209,5261,5273,5297,5309,5381,5393,5417,5437,5449,5477,5501,5521,5569,5581,5693,
     5701,5741,5857,5881,6073,6113,6121,6197,6217,6221,6229,6301,6353,6389,6421,6449,
     6473,6481,6521,6661,6673,6781,6833,6857,6977,6997,7001,7013,7057,7069,7121,7129,
     7253,7297,7309,7349,7417,7481,7489,7517,7537,7541,7589,7681,7817,7853,7901,7937,
     7949,7993,8009,8053,8101,8117,8161,8233,8273,8293,8297,8329,8377,8389,8429,8501,
     8513,8581,8669,8693,8713,8737,8753,8761,8837,8861,8893,8929,8969,9001,9013,9029,
     9041,9049,9173,9241,9257,9277,9281,9293,9341,9433,9437,9497,9533,9601,9649,9677,
     9949,9973,10009,10037,10093,10133,10141,10177,10253,10273,10301,10321,10333,10337,10433,10501,
     10513,10529,10597,10601,10613,10733,10753,10781,10789,10861,10949,10957,10993,11093,11117,11149,
     11173,11177,11197,11257,11261,11321,11329,11353,11369,11393,11489,11549,11597,11617,11621,11633,
     11777,11833,11897,11969,11981,12037,12041,12277,12301,12329,12373,12377,12401,12409,12421,12457,
     12517,12553,12569,12613,12641,12653,12689,12697,12713,12721,12821,12893,12953,12973,13001,13037,
     13109,13121,13177,13229,13241,13297,13309,13381,13397,13421,13441,13513,13553,13577,13597,13613,
     13633,13649,13669,13681,13693,13709,13729,13781]
  have aux : T.Nodup ∧ (∀ q ∈ T, q.Prime ∧ q % 2 = 1) ∧ T.prod % 4 = 3 ∧
      L.Nodup ∧ (∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧ 12 * L.prod ≤ 2^254 ∧
      (∀ q ∈ L, q ≤ 191) ∧ ∀ q ∈ ([3,5,7] : List ℕ), q ∈ T := by
    unfold T L
    decide +kernel
  obtain ⟨tn,odd,parity,ln,lp,dc,small,sub⟩ := aux
  have sorted : S.IsChain (· < ·) := by unfold S; decide +kernel
  have sn := sorted.pairwise.nodup
  have budget : 4 * (T.length + S.length + 1) ≤ (T.length - 1)^2 := by
    unfold T L S
    decide +kernel
  have len : S.length = 376 := by unfold S; decide +kernel
  have cost : 144 * S.prod^2 + 1 < (2^133)^70 := by unfold S; decide +kernel
  have tests : S.all (fun p => decide (191 < p ∧ p < 14400 ∧ p % 4 = 1 ∧
      Nat.gcd p (Nat.factorial 120) = 1 ∧ (T.prod % p)^((p-1)/2) % p = p-1)) = true := by
    unfold T L S
    decide +kernel
  have info (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ 191 < p ∧ p % 4 = 1 ∧ ∀ x : ℕ, x*x % p ≠ T.prod % p := by
    obtain ⟨lo,hi,one,cop,test⟩ := of_decide_eq_true (List.all_eq_true.mp tests p hp)
    have pr := small_factor_test lo hi cop
    exact ⟨pr,lo,one,nonsquare pr (by omega) one test⟩
  obtain ⟨M,fM,nM,tM,r,sq,gen,degree,root,localM⟩ := base L S ln lp dc (by
    intro p hp
    obtain ⟨pr,lo,_⟩ := info p hp
    exact ⟨pr,by omega,fun q hq => (small q hq).trans_lt lo⟩)
  have ext := tower T S tn sn odd parity
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2⟩) budget M r sq gen degree
  have rad : ∀ q ∈ ([3,5,7] : List ℕ), ∃ x : M, x^2=q :=
    fun q hq => ⟨r ⟨q,sub q hq⟩,sq _⟩
  unfold Erdos90.SawinExplicitStatement
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by decide : (270:ℕ) ≠ 0))).eventually
      (eventually_gt_atTop (N:ℝ))).exists_forall_of_atTop
  obtain ⟨F,fF,nF,rF,alg,large,unram,split⟩ := ext D
  obtain ⟨disc,radF,localF⟩ := baseTower_of_split_count (S := S) (e := fun _ => 1)
    root rad localM unram split
  obtain ⟨U,size,pairs⟩ := finite S sn len
    (fun p hp => ⟨(info p hp).1,(info p hp).2.2.1⟩) cost F disc radF localF
  have gt : N < U.card := Nat.cast_lt.mp ((hD _ large).trans_le size)
  have hn1 : (1:ℝ) ≤ U.card := by exact_mod_cast (by omega : 1 ≤ U.card)
  exact ⟨U.card, (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num :
    (1.014114 : ℝ) ≤ 1 + 1/70)).trans pairs, gt⟩

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3
end

section
/-! Finite multiquadratic construction. Adapted from @ValyKay, PR 164266,
and @rautej1's residue-degree proof in R1.H2.R1.H1.R1. The ramification
argument uses the action of inertia on the individual square roots. -/
/- Residue degrees in a multiquadratic Galois extension of the rationals
divide two, including primes ramified in that extension. -/
namespace OMA.SawinLocal
open NumberField
open scoped NumberField

theorem exponent_two_of_quadratic_generators {A K : Type*} [Field A] [Field K] [Algebra A K]
    (s : Set K) (gen : Algebra.adjoin A s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : A, x^2=algebraMap A K b) (σ : K ≃ₐ[A] K) : σ^2=1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  obtain ⟨b,hb⟩ := quadratic x hx
  have h2 : (σ x)^2=x^2 := by rw [← map_pow,hb,σ.commutes]
  change σ (σ x) = x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [h,h]
  · rw [h,map_neg,h,neg_neg]

theorem inertia_dvd_exponent {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {n : ℕ} (expo : ∀ σ : Gal(M/ℚ), σ^n=1)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ∣ n := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p:ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nonzero : pI ≠ ⊥ := by simp [pI,hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nonzero
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  let := Ring.HasFiniteQuotients.finiteQuotient nonzero
  let := Ring.HasFiniteQuotients.finiteQuotient <|
    Ideal.ne_bot_of_mem_primesOver nonzero (Ideal.primesOver.mk pI P).2
  let := Fintype.ofFinite (ℤ ⧸ pI)
  let := Fintype.ofFinite (𝓞 M ⧸ P)
  let := Ideal.Quotient.field pI
  let := Ideal.Quotient.field P
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) := IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  have := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/ℚ) pI P frob
  have localExp : τ^n=1 := Subtype.ext (expo τ.1)
  have lifted : frob^n=1 := by rw [← hτ,← map_pow,localExp,map_one]
  have deg := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pI) (𝓞 M ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal pI P,← deg]
  exact orderOf_dvd_of_pow_eq_one lifted

open Polynomial in
theorem galois_of_quadratic_generators {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b) : IsGalois ℚ M := by
  refine isGalois_iff.mpr ⟨inferInstance,normal_iff.mpr fun z => ⟨.of_finite _ _,?_⟩⟩
  apply IntermediateField.splits_of_mem_adjoin (F:=ℚ) (K:=M) (L:=M) (S:=s) (x:=z)
  · intro x hx
    obtain ⟨b,hb⟩ := quadratic x hx
    let f : ℚ[X] := X^2-C b
    have factor : f.map (algebraMap ℚ M) = (X-C x)*(X-C (-x)) := by
      simp only [f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,← hb,map_pow,map_neg]
      ring
    have root : aeval x f=0 := by simp [f,hb]
    have div := Polynomial.map_dvd (algebraMap ℚ M) (minpoly.dvd ℚ x root)
    rw [factor] at div
    exact ⟨.of_finite _ _,((Splits.X_sub_C x).mul (Splits.X_sub_C (-x))).of_dvd
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) div⟩
  · rw [IntermediateField.adjoin_eq_top_of_algebra (F:=ℚ) (S:=s) gen]
    trivial

theorem multiquadratic_inertia_le_two {M : Type*} [Field M] [NumberField M]
    (s : Set M) (gen : Algebra.adjoin ℚ s = ⊤)
    (quadratic : ∀ x ∈ s, ∃ b : ℚ, x^2=algebraMap ℚ M b)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  have := galois_of_quadratic_generators s gen quadratic
  exact Nat.le_of_dvd (by decide)
    (inertia_dvd_exponent (exponent_two_of_quadratic_generators s gen quadratic) hp P)

theorem radical_generated_inertia {M : Type*} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2=(q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r)=⊤)
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p:ℤ)})] : P.inertiaDeg ℤ ≤ 2 := by
  apply multiquadratic_inertia_le_two (Set.range r) gen _ hp P
  rintro x ⟨q,rfl⟩
  exact ⟨q.val,by simpa using sq q⟩

end OMA.SawinLocal

/-!
Ramification away from a list of quadratic generators.
An inertia automorphism can only change signs. A sign change forces the
underlying odd prime to divide the radicand.
-/

namespace SawinUniform
open NumberField Polynomial
open scoped NumberField

theorem unramified_radicals {M : Type} [Field M] [NumberField M]
    {T : List ℕ} (r : {q : ℕ // q ∈ T} → M)
    (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤)
    {p : ℕ} (hp : p.Prime) (odd : 2 < p) (coprime : ∀ q ∈ T, ¬ p ∣ q)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    P.ramificationIdx ℤ = 1 := by
  classical
  let : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators
    (Set.range r) gen (by
      rintro x ⟨q,rfl⟩
      exact ⟨q.val, by simpa using sq q⟩)
  let pI := Ideal.span {(p : ℤ)}
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : pI ≠ ⊥ := by simp [pI, hp.ne_zero]
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal nz
  let := Ring.HasFiniteQuotients.finiteQuotient nz
  let : Finite pI.ResidueField := Finite.of_surjective
    (algebraMap (ℤ ⧸ pI) pI.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective pI z
      exact ⟨algebraMap ℤ (ℤ ⧸ pI) x, (IsScalarTower.algebraMap_apply ℤ (ℤ ⧸ pI) _ x).symm⟩)
  let : MulSemiringAction Gal(M/ℚ) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/ℚ) ℤ (𝓞 M) ℚ M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx pI P Gal(M/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/ℚ)) pI P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1, fun σ => Subtype.ext ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro x ⟨q,rfl⟩
  change σ.val (r q) = r q
  have hs : (σ.val (r q))^2 = (r q)^2 := by rw [← map_pow, sq, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  have hi : IsIntegral ℤ (r q) := by
    refine ⟨(X^2 - C (q.val : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [sq]
  let y : 𝓞 M := ⟨r q, hi⟩
  have hy : y^2 = (q.val : 𝓞 M) := by ext; exact sq q
  have neg : σ.val • y = -y := by
    apply Subtype.ext
    exact (algebraMap_galRestrict_apply ℤ σ.val y).trans h
  have hm : σ.val • y - y ∈ P := σ.property y
  rw [neg] at hm
  have hm' := P.mul_mem_left (-y) hm
  rw [show -y * (-y - y) = 2 * y^2 by ring, hy] at hm'
  have hd : ((2 * q.val : ℕ) : ℤ) ∈ pI :=
    (Ideal.mem_of_liesOver P pI _).mpr (by simpa using hm')
  have dvd := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hd)
  exact False.elim (coprime _ q.property ((hp.dvd_mul.mp dvd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) odd)))

end SawinUniform

/-! A new prime gives a genuine quadratic step. Its square root would force
ramification of index at least two, contradicting the previous layer. -/
namespace SawinDegree
open NumberField Polynomial
open scoped NumberField

theorem sqrt_forces_ramification {K : Type} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) {x : K} (hx : x^2 = q) :
    ∃ P ∈ (Ideal.span {(q:ℤ)}).primesOver (𝓞 K), 2 ≤ P.ramificationIdx ℤ := by
  let I := Ideal.span {(q:ℤ)}
  have ip : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  let : I.IsPrime := (Ideal.span_singleton_prime ip.ne_zero).mpr ip
  have nz : I ≠ ⊥ := by simp [I, hq.ne_zero]
  let : I.IsMaximal := (inferInstance : I.IsPrime).isMaximal nz
  obtain ⟨P,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let : P.IsPrime := hm.isPrime
  refine ⟨P,⟨inferInstance,hl⟩,?_⟩
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hx]
  let y : 𝓞 K := ⟨x,hi⟩
  have hy : y^2 = (q : 𝓞 K) := by ext; exact hx
  have hmem : y^2 ∈ P := by
    rw [hy]
    simpa using (Ideal.mem_of_liesOver P I (q:ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  have hyP : y ∈ P := (inferInstance : P.IsPrime).mem_of_pow_mem 2 hmem
  have hmap : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot nz
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P hmap]
  have hn : ¬ IsUnit P := by
    rw [Ideal.isUnit_iff]
    exact (inferInstance : P.IsPrime).ne_top
  apply (FiniteMultiplicity.of_not_isUnit hn hmap).pow_dvd_iff_le_multiplicity.mp
  rw [Ideal.dvd_iff_le]
  unfold I
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa [hy] using (Ideal.pow_mem_pow hyP 2)

end SawinDegree
namespace OMA.SawinH1

open NumberField Polynomial
open scoped NumberField

private def HasField (L : List ℕ) (D : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
    (r : {q : ℕ // q ∈ L} → K),
    (∀ q, (r q) ^ 2 = (q.val : K)) ∧
    Algebra.adjoin ℚ (Set.range r) = ⊤ ∧
    Module.finrank ℚ K = 2^L.length ∧
    (discr K).natAbs ^ 2 ≤ D ^ Module.finrank ℚ K ∧
    ∀ p : ℕ, p.Prime → ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.ramificationIdx ℤ ≤ if p = 2 ∨ p ∈ L then 2 else 1

private lemma adjoin_of_not_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    (deg : Module.finrank F K = 2) (σ : K ≃ₐ[F] K)
    (x : K) (hx : σ x ≠ x) : Algebra.adjoin F {x} = ⊤ := by
  have hprime : (Module.finrank F K).Prime := by rw [deg]; decide
  apply ((Subalgebra.isSimpleOrder_of_finrank_prime F K hprime).eq_bot_or_eq_top
    (Algebra.adjoin F {x})).resolve_left
  intro h
  have hmem : x ∈ Algebra.adjoin F ({x} : Set K) := Algebra.subset_adjoin (by simp)
  rw [h] at hmem
  obtain ⟨y, rfl⟩ := Algebra.mem_bot.mp hmem
  exact hx (σ.commutes y)

private lemma derivative_mem_int {K : Type*} [Field K] [NumberField K]
    (x : 𝓞 K) (primitive : Algebra.adjoin ℚ {(x : K)} = ⊤)
    (f : ℤ[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal ℤ (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma derivative_mem {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    (x : 𝓞 K) (primitive : Algebra.adjoin F {(x : K)} = ⊤)
    (f : (𝓞 F)[X]) (ann : aeval x f = 0) :
    aeval x (derivative f) ∈ differentIdeal (𝓞 F) (𝓞 K) := by
  have h := aeval_derivative_mem_differentIdeal (𝓞 F) F K x primitive
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) ann
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ h

private lemma not_sq_three_rat : ∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x := by
  intro x hx
  have hsq : IsSquare ((3 : ℕ) : ℚ) := ⟨x, by rw [← pow_two, Nat.cast_ofNat]; linear_combination -hx⟩
  rw [Rat.isSquare_natCast_iff] at hsq
  exact (by decide : Nat.Prime 3).not_isSquare hsq

private lemma totallyReal_quadraticAlgebra (K : Type) [Field K] [IsTotallyReal K] (q : ℕ)
    [Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x)] :
    IsTotallyReal (QuadraticAlgebra K (q : K) 0) := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let φK : K →+* ℂ := φ.comp (algebraMap K (QuadraticAlgebra K (q : K) 0))
  have hK : ∀ t : K, starRingEnd ℂ (φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t)) =
      φ (algebraMap K (QuadraticAlgebra K (q : K) 0) t) := fun t => by
    have hr := NumberField.ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal φK)
    exact RingHom.congr_fun hr t
  let c : ℂ := φ QuadraticAlgebra.omega
  have hc2 : c ^ 2 = (q : ℂ) := by
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 =
        algebraMap K (QuadraticAlgebra K (q : K) 0) (q : K) := by
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simpa [c, map_pow, map_natCast] using congrArg φ hω
  have hc_im : c.im = 0 := by
    have hre : c.re * c.re - c.im * c.im = (q : ℝ) := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hc2
    have him : c.re * c.im + c.im * c.re = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hc2
    have him2 : c.re = 0 ∨ c.im = 0 := mul_eq_zero.mp (by linarith)
    rcases him2 with hre0 | him0
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hcim2 : c.im * c.im = 0 := by nlinarith [mul_self_nonneg c.im]
      exact mul_self_eq_zero.mp hcim2
    · exact him0
  have hconj_c : starRingEnd ℂ c = c := Complex.conj_eq_iff_im.mpr hc_im
  refine RingHom.ext fun z => ?_
  change starRingEnd ℂ (φ z) = φ z
  rcases z with ⟨x, y⟩
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  simp only [map_add, map_mul, hK, show starRingEnd ℂ (φ QuadraticAlgebra.omega) =
    φ QuadraticAlgebra.omega from hconj_c]

private lemma two_le_ramificationIdx_of_mem_sq {M : Type} [Field M] [NumberField M]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 M)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hmem : (p : 𝓞 M) ∈ P ^ 2) :
    2 ≤ P.ramificationIdx ℤ := by
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmap : pI.map (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    simp [pI, Ideal.map_span]
  have hpI : pI.map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  have hP0 : P ≠ ⊥ := by
    intro hbot
    rw [hbot, ← Ideal.zero_eq_bot, zero_pow (by decide), Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hp0 hmem
  have hdvd : P ^ 2 ∣ pI.map (algebraMap ℤ (𝓞 M)) := by
    rw [Ideal.dvd_iff_le, hmap]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hem := pow_dvd_iff_le_emultiplicity.mp hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hP0 inferInstance).irreducible hpI,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pI P hpI] at hem
  exact Nat.cast_le.mp hem

private lemma ramificationIdx_le_two_int {L : Type} [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 2)
    (p : Ideal ℤ) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx ℤ ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx ℤ ≤ P.ramificationIdx ℤ * P.inertiaDeg ℤ :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P ℤ)
  have hle2 : Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma ramificationIdx_le_two_tower {F L : Type} [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] (hdeg : Module.finrank F L = 2)
    (p : Ideal (𝓞 F)) [p.IsPrime]
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (𝓞 F) ≤ 2 := by
  classical
  letI : Fintype (p.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, hdeg] at hsum
  let Q : p.primesOver (𝓞 L) := Ideal.primesOver.mk p P
  have hle1 : P.ramificationIdx (𝓞 F) ≤ P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) :=
    Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos P (𝓞 F))
  have hle2 : Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) ≤
      ∑ q : p.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F) :=
    Finset.single_le_sum (f := fun q : p.primesOver (𝓞 L) =>
      q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
  exact hle1.trans (hle2.trans hsum.le)

private lemma hasField_base : HasField [3] 12 := by
  classical
  haveI : Fact (∀ x : ℚ, x ^ 2 ≠ (3 : ℚ) + 0 * x) := ⟨not_sq_three_rat⟩
  let K₁ := QuadraticAlgebra ℚ (3 : ℚ) 0
  letI : Field K₁ := inferInstanceAs (Field (QuadraticAlgebra ℚ (3 : ℚ) 0))
  letI : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  letI : IsTotallyReal K₁ := totallyReal_quadraticAlgebra ℚ 3
  have hdeg : Module.finrank ℚ K₁ = 2 := QuadraticAlgebra.finrank_eq_two (3 : ℚ) 0
  let ω : K₁ := QuadraticAlgebra.omega
  have hω : ω ^ 2 = (3 : K₁) := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (3 : ℚ) 0) ^ 2 = 3
    simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  let r : {q : ℕ // q ∈ ([3] : List ℕ)} → K₁ := fun _ => ω
  have hr : ∀ q, (r q) ^ 2 = (q.val : K₁) := by
    intro q
    have hq3 : q.val = 3 := by simpa using q.2
    rw [hq3]
    exact hω
  have hgenω : Algebra.adjoin ℚ ({ω} : Set K₁) = ⊤ := by
    apply top_unique
    rintro ⟨x, y⟩ _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    exact (Algebra.adjoin ℚ ({ω} : Set K₁)).add_mem
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).algebraMap_mem _)
      ((Algebra.adjoin ℚ ({ω} : Set K₁)).smul_mem
        (Algebra.subset_adjoin (Set.mem_singleton _)) _)
  have hgen : Algebra.adjoin ℚ (Set.range r) = ⊤ := by
    have hrange : Set.range r = ({ω} : Set K₁) := by
      ext z
      simp [r]
    rw [hrange]
    exact hgenω
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hω]
  let ω_int : 𝓞 K₁ := ⟨ω, hω_int⟩
  have hω_int_sq : ω_int ^ 2 = (3 : 𝓞 K₁) := Subtype.ext hω
  have hder : 2 * ω_int ∈ differentIdeal ℤ (𝓞 K₁) := by
    have h := derivative_mem_int ω_int hgenω (X ^ 2 - C 3) (by simp [hω_int_sq, map_ofNat])
    simpa [derivative_pow, map_ofNat] using h
  have hdvd : (differentIdeal ℤ (𝓞 K₁)).absNorm ∣ (Ideal.span {2 * ω_int}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hder)
  have hsq : (discr K₁).natAbs ^ 2 ≤ 12 ^ Module.finrank ℚ K₁ := by
    have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
    have h12 : (2 * ω_int) ^ 2 = ((12 : ℕ) : 𝓞 K₁) := by
      calc (2 * ω_int) ^ 2 = 4 * ω_int ^ 2 := by ring
      _ = 4 * (3 : 𝓞 K₁) := by rw [hω_int_sq]
      _ = ((12 : ℕ) : 𝓞 K₁) := by rw [Nat.cast_ofNat]; norm_num
    have hnorm_sq : (Ideal.span {2 * ω_int}).absNorm ^ 2 = 12 ^ Module.finrank ℚ K₁ := by
      rw [← map_pow, Ideal.span_singleton_pow, h12, Ideal.absNorm_span_natCast,
        ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K₁) K₁]
    rw [hnorm_sq, NumberField.absNorm_differentIdeal K₁ (𝓞 K₁)] at hdvd2
    exact Nat.le_of_dvd (pow_pos (by decide) _) hdvd2
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, r, hr, hgen, hdeg, hsq, ?_⟩
  intro p hp P hP
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  split_ifs with hcond
  · have hpInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpInt.ne_zero).mpr hpInt
    exact ramificationIdx_le_two_int hdeg (Ideal.span {(p : ℤ)}) P
  · have hp2 : p ≠ 2 := fun h => hcond (Or.inl h)
    have hp3 : p ≠ 3 := fun h => hcond (Or.inr (by simp [h]))
    have hnotmem : 2 * ω_int ∉ P := by
      intro hmem
      have h12P : ((12 : ℤ) : 𝓞 K₁) ∈ P := by
        have h12eq : ((12 : ℤ) : 𝓞 K₁) = (2 * ω_int) ^ 2 := by
          calc ((12 : ℤ) : 𝓞 K₁) = 4 * (3 : 𝓞 K₁) := by norm_num
          _ = 4 * ω_int ^ 2 := by rw [hω_int_sq]
          _ = (2 * ω_int) ^ 2 := by ring
        rw [h12eq, pow_two]
        exact P.mul_mem_left _ hmem
      have hcomap : (12 : ℤ) ∈ P.under ℤ := h12P
      rw [← Ideal.over_def P (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
      have hpdvd : p ∣ 12 := Int.ofNat_dvd.mp hcomap
      have : p = 2 ∨ p = 3 := by
        have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> simp_all <;> contradiction
      rcases this with rfl | rfl <;> contradiction
    have hndvd : ¬ P ∣ differentIdeal ℤ (𝓞 K₁) := by
      intro hd
      exact hnotmem ((Ideal.dvd_iff_le.mp hd) hder)
    have hunram : Algebra.IsUnramifiedAt ℤ P := not_dvd_differentIdeal_iff.mp hndvd
    exact le_of_eq (Ideal.ramificationIdx_eq_one P ℤ)

private lemma hasField_cons {L : List ℕ} {D q : ℕ}
    (h3 : 3 ∈ L) (hq : q.Prime) (hq2 : q ≠ 2) (hqL : q ∉ L)
    (h : HasField L D) : HasField (q :: L) (D * q) := by
  classical
  rcases h with ⟨K, _, _, _, r, hr, hgen, degree, hD, hram⟩
  by_cases hsq : ∃ x : K, x ^ 2 = (q : K)
  · rcases hsq with ⟨x, hx⟩
    obtain ⟨P,hP,ge⟩ := SawinDegree.sqrt_forces_ramification hq hx
    have le := hram q hq P hP
    rw [if_neg (not_or.mpr ⟨hq2,hqL⟩)] at le
    omega
  · haveI : Fact (∀ x : K, x ^ 2 ≠ (q : K) + 0 * x) :=
      ⟨by simpa only [zero_mul, add_zero] using fun x hx => hsq ⟨x, hx⟩⟩
    let K' := QuadraticAlgebra K (q : K) 0
    letI : Field K' := inferInstanceAs (Field (QuadraticAlgebra K (q : K) 0))
    letI : NumberField K' := NumberField.of_module_finite K K'
    letI : IsTotallyReal K' := totallyReal_quadraticAlgebra K q
    have hdeg : Module.finrank K K' = 2 := QuadraticAlgebra.finrank_eq_two (q : K) 0
    let ω : K' := QuadraticAlgebra.omega
    have hω : ω ^ 2 = (q : K') := by
      change (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) ^ 2 = (q : K')
      simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    have hqK'_ne : (q : K') ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hω_ne : ω ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at hω
      exact hqK'_ne hω.symm
    let σ : K' ≃ₐ[K] K' :=
      { toFun := star
        invFun := star
        left_inv := star_involutive
        right_inv := star_involutive
        map_mul' := fun x y => by rw [star_mul, mul_comm]
        map_add' := star_add
        commutes' := fun t => by
          change star (⟨t, 0⟩ : QuadraticAlgebra K (q : K) 0) = ⟨t, 0⟩
          rw [QuadraticAlgebra.star_mk]
          simp }
    have hσω : σ ω = -ω := by
      change star (QuadraticAlgebra.omega : QuadraticAlgebra K (q : K) 0) =
        -QuadraticAlgebra.omega
      apply QuadraticAlgebra.ext <;> simp
    let r' : {n : ℕ // n ∈ q :: L} → K' := fun n =>
      if hn : n.val = q then ω
      else algebraMap K K' (r ⟨n.val, (List.mem_cons.mp n.2).resolve_left hn⟩)
    have hr' : ∀ n, (r' n) ^ 2 = (n.val : K') := by
      intro n
      by_cases hn : n.val = q
      · simp only [r', dif_pos hn, hn, hω]
      · simp only [r', dif_neg hn, ← map_pow, hr, map_natCast]
    have hgen' : Algebra.adjoin ℚ (Set.range r') = ⊤ := by
      have hω_mem : ω ∈ Algebra.adjoin ℚ (Set.range r') := by
        have hreq : r' ⟨q, List.mem_cons_self⟩ = ω := dif_pos rfl
        exact hreq ▸ Algebra.subset_adjoin ⟨⟨q, List.mem_cons_self⟩, rfl⟩
      have hK_mem : ∀ z : K, algebraMap K K' z ∈ Algebra.adjoin ℚ (Set.range r') := by
        let S' : Subalgebra ℚ K :=
          (Algebra.adjoin ℚ (Set.range r')).comap (IsScalarTower.toAlgHom ℚ K K')
        have hsub : Algebra.adjoin ℚ (Set.range r) ≤ S' := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨p, rfl⟩
          change algebraMap K K' (r p) ∈ Algebra.adjoin ℚ (Set.range r')
          have hpne : p.val ≠ q := fun he => hqL (he ▸ p.2)
          have hreq : r' ⟨p.val, List.mem_cons_of_mem q p.2⟩ = algebraMap K K' (r p) := by
            simp only [r', dif_neg hpne]
          exact hreq ▸ Algebra.subset_adjoin ⟨⟨p.val, List.mem_cons_of_mem q p.2⟩, rfl⟩
        rw [hgen] at hsub
        intro z
        exact hsub trivial
      refine top_unique fun z _ => ?_
      rcases z with ⟨x, y⟩
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
      exact Subalgebra.add_mem _ (hK_mem x) (Subalgebra.mul_mem _ (hK_mem y) hω_mem)
    have hω_int_prop : IsIntegral ℤ ω := by
      refine ⟨(X ^ 2 - C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
      simp [hω]
    let ω_int : 𝓞 K' := ⟨ω, hω_int_prop⟩
    have hω_int_sq : ω_int ^ 2 = (q : 𝓞 K') := Subtype.ext hω
    have hω_diff : ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
      have hmod : q % 4 = 1 ∨ q % 4 = 3 := by
        have := hq.eq_two_or_odd
        omega
      rcases hmod with hq1 | hq3
      · let k : ℕ := q / 4
        have hk : q = 4 * k + 1 := by omega
        let u : K' := (1 + ω) / 2
        have hu : u ^ 2 = u + (k : K') := by
          have hqK : (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          dsimp [u]
          linear_combination (hω + hqK) / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ u = u := he
          dsimp [u] at he'
          simp only [map_div₀, map_add, map_one, hσω, map_ofNat] at he'
          linear_combination -he'
        have hder := derivative_mem (F := K) (K := K') u_int hu_prim
          (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
        have hder' : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          simpa [derivative_pow, map_ofNat] using hder
        have hωeq : 2 * u_int - 1 = ω_int := by
          apply RingOfIntegers.ext
          simp only [map_sub, map_mul, map_ofNat, map_one]
          change 2 * u - 1 = ω
          dsimp [u]
          ring
        rwa [hωeq] at hder'
      · let k : ℕ := (3 * q) / 4
        have hk : 3 * q = 4 * k + 1 := by omega
        have hω_prim : Algebra.adjoin K {(ω_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply hω_ne
          have he' : σ ω = ω := he
          rw [hσω] at he'
          linear_combination -he' / 2
        have hderω : 2 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') ω_int hω_prim
            (X ^ 2 - C (q : 𝓞 K)) (by simp [hω_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        let a : K := r ⟨3, h3⟩
        have ha : a ^ 2 = (3 : K) := hr ⟨3, h3⟩
        let t : K' := algebraMap K K' a
        have ht : t ^ 2 = (3 : K') := by
          simpa only [t, map_pow, map_ofNat] using congrArg (algebraMap K K') ha
        have ht_ne : t ≠ 0 := by
          intro hz
          rw [hz] at ht
          norm_num at ht
        have ht_int_prop : IsIntegral ℤ t := by
          refine ⟨(X ^ 2 - C 3 : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
          simp [ht]
        let t_int : 𝓞 K' := ⟨t, ht_int_prop⟩
        have ht_int_sq : t_int ^ 2 = (3 : 𝓞 K') := Subtype.ext ht
        let u : K' := (1 + t * ω) / 2
        have htw2 : (t * ω) ^ 2 = 4 * (k : K') + 1 := by
          have h3q : (3 : K') * (q : K') = 4 * (k : K') + 1 := by exact_mod_cast hk
          calc (t * ω) ^ 2 = t ^ 2 * ω ^ 2 := by ring
          _ = 3 * (q : K') := by rw [ht, hω]
          _ = 4 * (k : K') + 1 := h3q
        have hu : u ^ 2 = u + (k : K') := by
          dsimp [u]
          linear_combination htw2 / 4
        have hu_int_prop : IsIntegral ℤ u := by
          refine ⟨(X ^ 2 - (X + C (k : ℤ)) : ℤ[X]), ?_, ?_⟩
          · refine monic_X_pow_sub ?_
            exact (degree_add_le _ _).trans_lt (max_lt (by simp) (degree_C_le.trans_lt (by norm_num)))
          · simp [hu]
        let u_int : 𝓞 K' := ⟨u, hu_int_prop⟩
        have hu_int_sq : u_int ^ 2 = u_int + (k : 𝓞 K') := Subtype.ext hu
        have hu_prim : Algebra.adjoin K {(u_int : K')} = ⊤ := by
          apply adjoin_of_not_fixed hdeg σ
          intro he
          apply mul_ne_zero ht_ne hω_ne
          have he' : σ u = u := he
          dsimp [u, t] at he' ⊢
          simp only [map_div₀, map_add, map_one, map_mul, hσω, AlgEquiv.commutes, map_ofNat] at he'
          linear_combination -he'
        have hderu : 2 * u_int - 1 ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have h := derivative_mem (F := K) (K := K') u_int hu_prim
            (X ^ 2 - X - C (k : 𝓞 K)) (by simp [hu_int_sq])
          simpa [derivative_pow, map_ofNat] using h
        have htw_mem : t_int * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have heq : 2 * u_int - 1 = t_int * ω_int := by
            apply RingOfIntegers.ext
            simp only [map_sub, map_mul, map_ofNat, map_one]
            change 2 * u - 1 = t * ω
            dsimp [u]
            ring
          rwa [heq] at hderu
        have h3ω : 3 * ω_int ∈ differentIdeal (𝓞 K) (𝓞 K') := by
          have hmul := (differentIdeal (𝓞 K) (𝓞 K')).mul_mem_left t_int htw_mem
          have heq : t_int * (t_int * ω_int) = 3 * ω_int := by
            calc t_int * (t_int * ω_int) = t_int ^ 2 * ω_int := by ring
            _ = 3 * ω_int := by rw [ht_int_sq]
          rwa [heq] at hmul
        have heq1 : 3 * ω_int - 2 * ω_int = ω_int := by ring
        rw [← heq1]
        exact (differentIdeal (𝓞 K) (𝓞 K')).sub_mem h3ω hderω
    have hdiff_bound : (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 ≤ q ^ Module.finrank ℚ K' := by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hω_diff)
      have hdvd2 := pow_dvd_pow_of_dvd hdvd 2
      have hnorm_sq : (Ideal.span {ω_int}).absNorm ^ 2 = q ^ Module.finrank ℚ K' := by
        rw [← map_pow, Ideal.span_singleton_pow, hω_int_sq, Ideal.absNorm_span_natCast,
          ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K') K']
      rw [hnorm_sq] at hdvd2
      exact Nat.le_of_dvd (pow_pos hq.pos _) hdvd2
    have hD' : (discr K').natAbs ^ 2 ≤ (D * q) ^ Module.finrank ℚ K' := by
      have hdisc := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) K' (𝓞 K')
      have hfin : Module.finrank ℚ K' = 2 * Module.finrank ℚ K := by
        rw [← Module.finrank_mul_finrank ℚ K K', hdeg, mul_comm]
      calc (discr K').natAbs ^ 2
          = (differentIdeal (𝓞 K) (𝓞 K')).absNorm ^ 2 * ((discr K).natAbs ^ 2) ^ 2 := by
            rw [hdisc, hdeg]; ring
      _ ≤ q ^ Module.finrank ℚ K' * (D ^ Module.finrank ℚ K) ^ 2 :=
            Nat.mul_le_mul hdiff_bound (Nat.pow_le_pow_left hD 2)
      _ = q ^ (2 * Module.finrank ℚ K) * D ^ (2 * Module.finrank ℚ K) := by
            rw [hfin, ← pow_mul, mul_comm (Module.finrank ℚ K) 2]
      _ = (D * q) ^ (2 * Module.finrank ℚ K) := by
            rw [mul_pow, mul_comm (q ^ _)]
      _ = (D * q) ^ Module.finrank ℚ K' := by rw [hfin]
    have degree' : Module.finrank ℚ K' = 2^(q :: L).length := by
      rw [← Module.finrank_mul_finrank ℚ K K', hdeg, degree, List.length_cons, pow_succ]
    refine ⟨K', inferInstance, inferInstance, inferInstance, r', hr', hgen', degree', hD', ?_⟩
    intro p hp P' hP'
    letI : P'.IsPrime := hP'.1
    letI : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'.2
    let P := P'.under (𝓞 K)
    letI : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.tower_bot P' P (Ideal.span {(p : ℤ)})
    haveI : P.IsPrime := Ideal.isPrime_of_liesOver P' P
    have hP_bound := hram p hp P ⟨inferInstance, inferInstance⟩
    have htower := Ideal.ramificationIdx_tower (R := ℤ) P P'
    by_cases hpq : p = q
    · have hpq2 : ¬ (p = 2 ∨ p ∈ L) := by
        rw [hpq]
        exact not_or.mpr ⟨hq2, hqL⟩
      rw [if_neg hpq2] at hP_bound
      have hloc : P'.ramificationIdx (𝓞 K) ≤ 2 :=
        ramificationIdx_le_two_tower hdeg P P'
      have hcond : p = 2 ∨ p ∈ q :: L := Or.inr (hpq ▸ List.mem_cons_self)
      rw [if_pos hcond, htower]
      nlinarith
    · have hnotmem : ω_int ∉ P' := by
        intro hmem
        have hqP : ((q : ℤ) : 𝓞 K') ∈ P' := by
          have hqeq : ((q : ℤ) : 𝓞 K') = ω_int ^ 2 := by
            simpa using hω_int_sq.symm
          rw [hqeq, pow_two]
          exact P'.mul_mem_left _ hmem
        have hcomap : (q : ℤ) ∈ P'.under ℤ := hqP
        rw [← Ideal.over_def P' (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hcomap
        have hpdvd : p ∣ q := Int.ofNat_dvd.mp hcomap
        exact hpq ((Nat.dvd_prime hq).mp hpdvd |>.resolve_left hp.ne_one)
      have hndvd : ¬ P' ∣ differentIdeal (𝓞 K) (𝓞 K') := by
        intro hd
        exact hnotmem ((Ideal.dvd_iff_le.mp hd) hω_diff)
      have hunram : Algebra.IsUnramifiedAt (𝓞 K) P' := not_dvd_differentIdeal_iff.mp hndvd
      have he1 : P'.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one P' (𝓞 K)
      rw [htower, he1, mul_one]
      refine hP_bound.trans ?_
      split_ifs with h1 h2
      · exact le_rfl
      · simp_all
      · exact by decide
      · exact le_rfl

private lemma hasField_append : ∀ (qs L : List ℕ) (D : ℕ),
    3 ∈ L → (∀ q ∈ qs, q.Prime ∧ q ≠ 2 ∧ q ∉ L) → qs.Nodup →
    HasField L D → HasField (qs ++ L) (D * qs.prod)
  | [], _, D, _, _, _, h => by simpa using h
  | q :: rest, L, D, h3, hprops, hnodup, h => by
    rw [List.nodup_cons] at hnodup
    have hrest : HasField (rest ++ L) (D * rest.prod) :=
      hasField_append rest L D h3
        (fun x hx => hprops x (List.mem_cons_of_mem q hx)) hnodup.2 h
    have hq_prop := hprops q List.mem_cons_self
    have h3' : 3 ∈ rest ++ L := List.mem_append_right rest h3
    have hq_not : q ∉ rest ++ L := by
      rw [List.mem_append]
      exact not_or.mpr ⟨hnodup.1, hq_prop.2.2⟩
    have hcons := hasField_cons h3' hq_prop.1 hq_prop.2.1 hq_not hrest
    simpa only [List.cons_append, List.prod_cons, show (D * rest.prod) * q = D * (q * rest.prod) by ring]
      using hcons

end OMA.SawinH1

open NumberField OMA.SawinH1 SawinUniform
open scoped NumberField

theorem OMA.r3base : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H2 := by
  intro L S nodup props bound bigger
  obtain ⟨M, fM, nM, tM, r, sq, gen, degree, disc, _⟩ :=
    hasField_append L [3] 12 (by decide) (by
      intro q hq
      obtain ⟨pr,ne2,ne3⟩ := props q hq
      exact ⟨pr,ne2,by simpa using ne3⟩) nodup hasField_base
  refine ⟨M,fM,nM,tM,r,sq,gen,degree,?_,?_⟩
  · have hnat := disc.trans (Nat.pow_le_pow_left bound (Module.finrank ℚ M))
    have hr : ((discr M).natAbs : ℝ)^2 ≤ ((2:ℝ)^254)^Module.finrank ℚ M := by
      exact_mod_cast hnat
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← pow_mul (2:ℝ) 254, show 254 * Module.finrank ℚ M =
      127 * (Module.finrank ℚ M * 2) by ring, pow_mul, pow_mul] at hr
    exact hr
  · intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    obtain ⟨pr,large,small⟩ := bigger p hp
    refine ⟨unramified_radicals r sq gen pr (by omega) ?_ P,
      OMA.SawinLocal.radical_generated_inertia r sq gen pr P⟩
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Nat.not_dvd_of_pos_of_lt (props q h).1.pos (small q h)
    · have e : q = 3 := List.mem_singleton.mp h
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
end

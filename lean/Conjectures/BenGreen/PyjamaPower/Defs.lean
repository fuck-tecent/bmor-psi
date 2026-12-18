import Mathlib

/-!
# Shared Definitions and Core Combinatorial Primitives for Korsky's Pyjama Upper Bound

This module contains the frozen shared definitions for the formalization of
Samuel Korsky's December 2026 upper bound on the Pyjama Problem:
- `Beal55SplitHyp`, `PrimeMod4Hyp`, `PrimesMod12Hyp`: prime distribution hypotheses.
- `distInt`, `Hits`, `gaussToC`: real distance to integers, stripe hitting, and Gaussian integers.
- `exists_hitting_finset`, `exists_hitting_finset_log`: probabilistic union-bound hitting-set lemmas.
- `chebC`, `minPolyXi`, `RealRing`, `CycloGauss`, `CycloGaussMod`, `circleGroup`, `emb`:
  explicit polynomial-quotient model of `R = ℤ[i][ζ + ζ⁻¹]` and its finite circle groups `G_m`.
-/

noncomputable section

namespace PyjamaUpper

open Finset Real Polynomial
open scoped BigOperators

/-! ## Verbatim Imported Hypothesis and Prime Helpers -/

/-- Exact statement of `Conjectures.Erdos.Beal55SplitPrimeEstimate`. -/
abbrev Beal55SplitHyp : Prop :=
  letI := Classical.propDecidable
  let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    let n := Module.finrank ℚ K
    let split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
      Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
    ∀ X : ℕ, 100 ≤ X →
      |(((primes X).filter split).card : ℝ) - ((primes X).card : ℝ) / n| ≤
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / n)

/-- Hypothesis providing a prime `P ≡ 1 (mod 4)` in `[X, X^2]` for all large `X`. -/
abbrev PrimeMod4Hyp : Prop :=
  ∃ X₀ : ℕ, 100 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    ∃ P : ℕ, P.Prime ∧ P % 4 = 1 ∧ X ≤ P ∧ P ≤ X ^ 2

/-- Hypothesis providing `K` distinct primes `ℓ ≡ 11 (mod 12)` in `[1, K^2]` for all large `K`. -/
abbrev PrimesMod12Hyp : Prop :=
  ∃ K₀ : ℕ, 10 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
    ∃ S : Finset ℕ, S.card = K ∧ ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ % 12 = 11 ∧ ℓ ≤ K ^ 2

/-! ## Distance to Nearest Integer and Pyjama Hitting -/

/-- Distance from a real number `x` to the nearest integer. -/
def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  by_cases h : k = round x
  · subst h; exact le_rfl
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have habs : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      have : ((1 : ℤ) : ℝ) ≤ (|round x - k| : ℤ) := by exact_mod_cast habs
      simpa [Int.cast_abs] using this
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      calc |(round x : ℝ) - (k : ℝ)|
          = |-(x - (round x : ℝ)) + (x - (k : ℝ))| := by ring_nf
        _ ≤ |-(x - (round x : ℝ))| + |x - (k : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (k : ℝ)| := by rw [abs_neg]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    unfold distInt
    linarith

lemma distInt_le_iff {x ε : ℝ} : distInt x ≤ ε ↔ ∃ k : ℤ, |x - (k : ℝ)| ≤ ε := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨k, hk⟩
    exact (distInt_le_abs_sub_int x k).trans hk

lemma distInt_le_abs (x : ℝ) : distInt x ≤ |x| := by
  simpa using distInt_le_abs_sub_int x 0

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_sub_int (x : ℝ) (k : ℤ) : distInt (x - (k : ℝ)) = distInt x := by
  simpa [sub_eq_add_neg] using distInt_add_int x (-k)

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · rw [distInt_le_iff]
    refine ⟨-round x, ?_⟩
    push_cast
    rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    rfl
  · rw [distInt_le_iff]
    refine ⟨-round (-x), ?_⟩
    push_cast
    rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    rfl

lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  rw [distInt_le_iff]
  refine ⟨round x + round y, ?_⟩
  push_cast
  calc |x + y - ((round x : ℝ) + (round y : ℝ))|
      = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  simpa [sub_eq_add_neg, distInt_neg] using distInt_add_le x (-y)

lemma distInt_add_le_of_abs (x y : ℝ) : distInt (x + y) ≤ distInt x + |y| :=
  (distInt_add_le x y).trans (add_le_add_right (distInt_le_abs y) _)

/-- A unit complex number `u` hits `z` at half-width `ε`. -/
def Hits (ε : ℝ) (u z : ℂ) : Prop :=
  ‖u‖ = 1 ∧ distInt (u * z).re ≤ ε

lemma hits_iff_exists_int {ε : ℝ} {u z : ℂ} :
    Hits ε u z ↔ ‖u‖ = 1 ∧ ∃ k : ℤ, |(u * z).re - (k : ℝ)| ≤ ε := by
  simp [Hits, distInt_le_iff]

lemma hits_of_close {ε₁ ε₂ : ℝ} {u z₁ z₂ : ℂ}
    (h1 : Hits ε₁ u z₁) (hclose : ‖z₂ - z₁‖ ≤ ε₂) :
    Hits (ε₁ + ε₂) u z₂ := by
  refine ⟨h1.1, ?_⟩
  have heq : (u * z₂).re = (u * z₁).re + (u * (z₂ - z₁)).re := by
    have : u * z₂ = u * z₁ + u * (z₂ - z₁) := by ring
    rw [this, Complex.add_re]
  rw [heq]
  have hre : |(u * (z₂ - z₁)).re| ≤ ε₂ := by
    calc |(u * (z₂ - z₁)).re| ≤ ‖u * (z₂ - z₁)‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖z₂ - z₁‖ := norm_mul _ _
      _ = ‖z₂ - z₁‖ := by rw [h1.1, one_mul]
      _ ≤ ε₂ := hclose
  exact (distInt_add_le_of_abs _ _).trans (add_le_add h1.2 hre)

/-- Covering the plane by a finite set of unit complex numbers bounds the target `sInf`. -/
lemma pyjama_sInf_le_of_unit_finset {ε : ℝ} (U : Finset ℂ)
    (hunit : ∀ u ∈ U, ‖u‖ = 1) (hcov : ∀ z : ℂ, ∃ u ∈ U, Hits ε u z) :
    sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧ ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
      (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧ Complex.exp ((θ : ℂ) * Complex.I) * w = z} ≤ U.card := by
  classical
  let T : Finset ℝ := U.image (fun u => -Complex.arg u)
  have hmem : T.card ∈ {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧ ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ,
      (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧ Complex.exp ((θ : ℂ) * Complex.I) * w = z} := by
    refine ⟨T, rfl, fun z => ?_⟩
    obtain ⟨u, huU, hu_hits⟩ := hcov z
    refine ⟨-Complex.arg u, Finset.mem_image_of_mem _ huU, u * z, distInt_le_iff.mp hu_hits.2, ?_⟩
    have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hunit u huU, Complex.ofReal_one, one_mul] at h
      exact h
    have hu_ne : u ≠ 0 := by
      intro h0
      have := hunit u huU
      simp [h0] at this
    calc Complex.exp (((-Complex.arg u : ℝ) : ℂ) * Complex.I) * (u * z)
        = Complex.exp (-((Complex.arg u : ℂ) * Complex.I)) * (u * z) := by
          push_cast; ring_nf
      _ = (Complex.exp ((Complex.arg u : ℂ) * Complex.I))⁻¹ * (u * z) := by
          rw [Complex.exp_neg]
      _ = u⁻¹ * (u * z) := by rw [hu_exp]
      _ = z := inv_mul_cancel_left₀ hu_ne z
  exact (Nat.sInf_le hmem).trans Finset.card_image_le

/-! ## Gaussian Integers Embedded in `ℂ` -/

/-- Ring homomorphism embedding `GaussianInt` (`ℤ[i]`) into `ℂ`. -/
def gaussToC : GaussianInt →+* ℂ where
  toFun a := (a.re : ℂ) + (a.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' a b := by
    change ((a.re * b.re + (-1) * a.im * b.im : ℤ) : ℂ) +
        ((a.re * b.im + a.im * b.re : ℤ) : ℂ) * Complex.I =
      ((a.re : ℂ) + (a.im : ℂ) * Complex.I) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I)
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' a b := by
    change ((a.re + b.re : ℤ) : ℂ) + ((a.im + b.im : ℤ) : ℂ) * Complex.I = _
    push_cast
    ring

@[simp] lemma gaussToC_re (a : GaussianInt) : (gaussToC a).re = (a.re : ℝ) := by
  simp [gaussToC]

@[simp] lemma gaussToC_im (a : GaussianInt) : (gaussToC a).im = (a.im : ℝ) := by
  simp [gaussToC]

lemma gaussToC_star (a : GaussianInt) :
    gaussToC (star a) = starRingEnd ℂ (gaussToC a) := by
  apply Complex.ext <;> simp [gaussToC]

lemma norm_gaussToC_sq (a : GaussianInt) :
    ‖gaussToC a‖ ^ 2 = (a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [gaussToC, sq]

lemma norm_gaussToC_eq_sqrt_norm (a : GaussianInt) :
    ‖gaussToC a‖ ^ 2 = (a.norm : ℝ) := by
  rw [norm_gaussToC_sq]
  simp [Zsqrtd.norm, sq]

lemma gaussToC_injective : Function.Injective gaussToC := by
  intro a b hab
  have hre := congr_arg Complex.re hab
  have him := congr_arg Complex.im hab
  simp only [gaussToC_re, gaussToC_im, Int.cast_inj] at hre him
  ext <;> assumption

/-! ## Finite Probabilistic Union Bound (Hitting Set Lemma) -/

/-- Probabilistic method on a finite type: if each test in `Tests` is hit with probability
at least `p`, and `Tests.card * (1 - p)^s < 1`, then there is a set of at most `s` elements
hitting every test. -/
lemma exists_hitting_finset {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (Tests : Finset ι) (hits : Ω → ι → Prop) [∀ ω t, Decidable (hits ω t)]
    {p : ℝ}
    (hprob : ∀ t ∈ Tests, p * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω => hits ω t).card : ℝ))
    {s : ℕ} (hs : (Tests.card : ℝ) * (1 - p) ^ s < 1) :
    ∃ S : Finset Ω, S.card ≤ s ∧ ∀ t ∈ Tests, ∃ ω ∈ S, hits ω t := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_pow_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ s := pow_pos hcard_pos s
  let bad (t : ι) : Finset (Fin s → Ω) :=
    Finset.univ.filter (fun f : Fin s → Ω => ∀ i : Fin s, ¬ hits (f i) t)
  have hbad_card : ∀ t ∈ Tests,
      ((bad t).card : ℝ) ≤ ((1 - p) * (Fintype.card Ω : ℝ)) ^ s := by
    intro t ht
    let miss : Finset Ω := Finset.univ.filter (fun ω : Ω => ¬ hits ω t)
    have hbij : bad t = Fintype.piFinset (fun _ : Fin s => miss) := by
      ext f
      simp [bad, miss, Fintype.mem_piFinset]
    rw [hbij, Fintype.card_piFinset_const, Nat.cast_pow]
    have hmiss : (miss.card : ℝ) ≤ (1 - p) * (Fintype.card Ω : ℝ) := by
      have hcomp : (Finset.univ.filter fun ω : Ω => hits ω t).card + miss.card =
          Fintype.card Ω := by
        simpa [miss, Finset.card_univ] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω))
            (p := fun ω => hits ω t)
      have hcompR : ((Finset.univ.filter fun ω : Ω => hits ω t).card : ℝ) +
          (miss.card : ℝ) = (Fintype.card Ω : ℝ) := by
        exact_mod_cast hcomp
      linarith [hprob t ht]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmiss s
  let allBad : Finset (Fin s → Ω) := Tests.biUnion bad
  have hallBad_lt : (allBad.card : ℝ) < (Fintype.card (Fin s → Ω) : ℝ) := by
    calc (allBad.card : ℝ)
        ≤ ∑ t ∈ Tests, ((bad t).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Tests, ((1 - p) * (Fintype.card Ω : ℝ)) ^ s :=
          Finset.sum_le_sum hbad_card
      _ = (Tests.card : ℝ) * ((1 - p) ^ s * (Fintype.card Ω : ℝ) ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      _ = ((Tests.card : ℝ) * (1 - p) ^ s) * (Fintype.card Ω : ℝ) ^ s := by ring
      _ < 1 * (Fintype.card Ω : ℝ) ^ s :=
          mul_lt_mul_of_pos_right hs hcard_pow_pos
      _ = (Fintype.card (Fin s → Ω) : ℝ) := by
          rw [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hallBad_lt_nat : allBad.card < (Finset.univ : Finset (Fin s → Ω)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hallBad_lt
  obtain ⟨f, _, hf_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hallBad_lt_nat
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := by simp
  · intro t ht
    have hnot : f ∉ bad t := fun h => hf_not_bad (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hi⟩

/-- Explicit logarithmic bound version of `exists_hitting_finset`. -/
lemma exists_hitting_finset_log {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (Tests : Finset ι) (hits : Ω → ι → Prop) [∀ ω t, Decidable (hits ω t)]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hprob : ∀ t ∈ Tests, p * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun ω : Ω => hits ω t).card : ℝ)) :
    ∃ S : Finset Ω,
      S.card ≤ Nat.ceil ((Real.log ((Tests.card : ℝ) + 1) + 1) / p) ∧
      ∀ t ∈ Tests, ∃ ω ∈ S, hits ω t := by
  set s := Nat.ceil ((Real.log ((Tests.card : ℝ) + 1) + 1) / p)
  apply exists_hitting_finset Tests hits hprob (s := s)
  have hs_ge : (Real.log ((Tests.card : ℝ) + 1) + 1) / p ≤ (s : ℝ) := Nat.le_ceil _
  have hps : Real.log ((Tests.card : ℝ) + 1) + 1 ≤ p * (s : ℝ) := by
    rwa [div_le_iff₀ hp0, mul_comm] at hs_ge
  have h1p : 1 - p ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow : (1 - p) ^ s ≤ Real.exp (-p * (s : ℝ)) := by
    calc (1 - p) ^ s ≤ (Real.exp (-p)) ^ s := pow_le_pow_left₀ h1p_nn h1p s
      _ = Real.exp ((s : ℝ) * (-p)) := (Real.exp_nat_mul (-p) s).symm
      _ = Real.exp (-p * (s : ℝ)) := by ring_nf
  have hexp_lt : Real.exp (-p * (s : ℝ)) < ((Tests.card : ℝ) + 1)⁻¹ := by
    have hpos : (0 : ℝ) < (Tests.card : ℝ) + 1 := by positivity
    rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hN_lt : (Tests.card : ℝ) < (Tests.card : ℝ) + 1 := lt_add_one _
  calc (Tests.card : ℝ) * (1 - p) ^ s
      ≤ (Tests.card : ℝ) * Real.exp (-p * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ ((Tests.card : ℝ) + 1) * Real.exp (-p * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hN_lt.le (Real.exp_pos _).le
    _ < ((Tests.card : ℝ) + 1) * ((Tests.card : ℝ) + 1)⁻¹ :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-! ## Explicit Polynomial-Quotient Model of `R_ℓ = ℤ[i][ζ + ζ⁻¹]` and `G_m` -/

/-- Chebyshev polynomials `C_k(T) ∈ ℤ[T]` satisfying `C_k(u + u⁻¹) = u^k + u^(-k)`. -/
def chebC : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => X
  | k + 2 => X * chebC (k + 1) - chebC k

@[simp] lemma chebC_zero : chebC 0 = 2 := rfl
@[simp] lemma chebC_one : chebC 1 = X := rfl
lemma chebC_add_two (k : ℕ) : chebC (k + 2) = X * chebC (k + 1) - chebC k := rfl

lemma chebC_natDegree_and_monic :
    ∀ k : ℕ, 1 ≤ k → (chebC k).natDegree = k ∧ (chebC k).Monic
  | 0, hk => absurd hk (by omega)
  | 1, _ => ⟨natDegree_X, monic_X⟩
  | 2, _ => by
      have h2 : chebC 2 = X ^ 2 - 2 := by
        simp [chebC_add_two, sq]
      rw [h2]
      refine ⟨?_, ?_⟩
      · compute_degree!
      · exact (monic_X_pow 2).sub_of_left (by compute_degree!)
  | k + 3, _ => by
      have h1 := chebC_natDegree_and_monic (k + 2) (by omega)
      have h0 := chebC_natDegree_and_monic (k + 1) (by omega)
      rw [chebC_add_two]
      have hmul_mon : (X * chebC (k + 2)).Monic := monic_X.mul h1.2
      have hmul_deg : (X * chebC (k + 2)).natDegree = k + 3 := by
        rw [monic_X.natDegree_mul h1.2, natDegree_X, h1.1]; omega
      have hlt_nat : (chebC (k + 1)).natDegree < (X * chebC (k + 2)).natDegree := by
        rw [h0.1, hmul_deg]; omega
      have hlt : (chebC (k + 1)).degree < (X * chebC (k + 2)).degree := by
        rw [degree_eq_natDegree h0.2.ne_zero, degree_eq_natDegree hmul_mon.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt_nat
      refine ⟨?_, hmul_mon.sub_of_left hlt⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt_nat, hmul_deg]

lemma chebC_natDegree {k : ℕ} (hk : 1 ≤ k) : (chebC k).natDegree = k :=
  (chebC_natDegree_and_monic k hk).1

lemma chebC_monic {k : ℕ} (hk : 1 ≤ k) : (chebC k).Monic :=
  (chebC_natDegree_and_monic k hk).2

lemma chebC_eval₂_unit {A : Type*} [CommRing A] (u : Aˣ) :
    ∀ k : ℕ, Polynomial.eval₂ (Int.castRingHom A) ((u : A) + ((u⁻¹ : Aˣ) : A)) (chebC k) =
      (u : A) ^ k + ((u⁻¹ : Aˣ) : A) ^ k
  | 0 => by simp [chebC_zero]; ring
  | 1 => by simp [chebC_one]
  | k + 2 => by
      rw [chebC_add_two, eval₂_sub, eval₂_mul, eval₂_X,
          chebC_eval₂_unit u (k + 1), chebC_eval₂_unit u k]
      have hu : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
      have hinv : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := u.inv_mul
      calc ((u : A) + ((u⁻¹ : Aˣ) : A)) * ((u : A) ^ (k + 1) + ((u⁻¹ : Aˣ) : A) ^ (k + 1)) -
            ((u : A) ^ k + ((u⁻¹ : Aˣ) : A) ^ k)
          = (u : A) ^ (k + 2) + ((u⁻¹ : Aˣ) : A) ^ (k + 2) +
              ((u : A) * ((u⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A) ^ k +
              (((u⁻¹ : Aˣ) : A) * (u : A)) * (u : A) ^ k -
              ((u : A) ^ k + ((u⁻¹ : Aˣ) : A) ^ k) := by ring
        _ = (u : A) ^ (k + 2) + ((u⁻¹ : Aˣ) : A) ^ (k + 2) := by rw [hu, hinv]; ring

/-- Minimal polynomial `P_ξ(T) = 1 + ∑_{k=1}^{d} C_k(T) ∈ ℤ[T]` for `ξ = ζ_ℓ + ζ_ℓ⁻¹`. -/
def minPolyXi (ℓ : ℕ) : Polynomial ℤ :=
  1 + ∑ k ∈ Finset.Icc 1 ((ℓ - 1) / 2), chebC k

lemma minPolyXi_natDegree_and_monic {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (minPolyXi ℓ).natDegree = (ℓ - 1) / 2 ∧ (minPolyXi ℓ).Monic := by
  set d := (ℓ - 1) / 2
  have hd : 1 ≤ d := by omega
  have hsplit : minPolyXi ℓ =
      chebC d + (1 + ∑ k ∈ Finset.Icc 1 (d - 1), chebC k) := by
    unfold minPolyXi
    have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : d ∉ Finset.Icc 1 (d - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    ring
  rw [hsplit]
  have htop_mon : (chebC d).Monic := chebC_monic hd
  have htop_deg : (chebC d).natDegree = d := chebC_natDegree hd
  have hrest_deg : (1 + ∑ k ∈ Finset.Icc 1 (d - 1), chebC k).degree < (chebC d).degree := by
    rw [degree_eq_natDegree htop_mon.ne_zero, htop_deg]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr hd)
    · refine (degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [degree_eq_natDegree (chebC_monic hk.1).ne_zero, chebC_natDegree hk.1]
      have hkd : k < d := by omega
      exact WithBot.coe_lt_coe.mpr hkd
  refine ⟨?_, htop_mon.add_of_left hrest_deg⟩
  rw [natDegree_add_eq_left_of_degree_lt hrest_deg, htop_deg]

lemma minPolyXi_monic {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : (minPolyXi ℓ).Monic :=
  (minPolyXi_natDegree_and_monic hℓ).2

lemma minPolyXi_natDegree {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : (minPolyXi ℓ).natDegree = (ℓ - 1) / 2 :=
  (minPolyXi_natDegree_and_monic hℓ).1

lemma minPolyXi_eval₂_unit {A : Type*} [CommRing A] {ℓ : ℕ} (hℓ_odd : Odd ℓ) (u : Aˣ) :
    (u : A) ^ ((ℓ - 1) / 2) *
        Polynomial.eval₂ (Int.castRingHom A) ((u : A) + ((u⁻¹ : Aˣ) : A)) (minPolyXi ℓ) =
      ∑ j ∈ Finset.range ℓ, (u : A) ^ j := by
  set d := (ℓ - 1) / 2
  have h2d : 2 * d + 1 = ℓ := by
    obtain ⟨m, rfl⟩ := hℓ_odd
    omega
  unfold minPolyXi
  rw [eval₂_add, eval₂_one]
  have hev_sum :
      Polynomial.eval₂ (Int.castRingHom A) ((u : A) + ((u⁻¹ : Aˣ) : A))
        (∑ k ∈ Finset.Icc 1 d, chebC k) =
      ∑ k ∈ Finset.Icc 1 d,
        Polynomial.eval₂ (Int.castRingHom A) ((u : A) + ((u⁻¹ : Aˣ) : A)) (chebC k) :=
    map_sum (Polynomial.eval₂RingHom (Int.castRingHom A) ((u : A) + ((u⁻¹ : Aˣ) : A))) _ _
  rw [hev_sum]
  simp_rw [chebC_eval₂_unit u]
  rw [mul_add, mul_one, Finset.mul_sum]
  have hu : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
  have hpow_mul : ∀ k : ℕ, k ≤ d → (u : A) ^ d * ((u⁻¹ : Aˣ) : A) ^ k = (u : A) ^ (d - k) := by
    intro k hk
    have hsplit : d = (d - k) + k := by omega
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 d, (u : A) ^ d * ((u : A) ^ k + ((u⁻¹ : Aˣ) : A) ^ k) =
      (∑ k ∈ Finset.Icc 1 d, (u : A) ^ (d + k)) +
      (∑ k ∈ Finset.Icc 1 d, (u : A) ^ (d - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_add, ← pow_add, hpow_mul k (Finset.mem_Icc.mp hk).2]
  rw [hsum_eq]
  have hlow : ∑ k ∈ Finset.Icc 1 d, (u : A) ^ (d - k) = ∑ j ∈ Finset.range d, (u : A) ^ j := by
    refine Finset.sum_nbij (fun k => d - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨d - j, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only; omega
    · intro _ _; rfl
  have hhigh : ∑ k ∈ Finset.Icc 1 d, (u : A) ^ (d + k) =
      ∑ j ∈ Finset.Ico (d + 1) ℓ, (u : A) ^ j := by
    refine Finset.sum_nbij (fun k => d + k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      refine ⟨j - d, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only; omega
    · intro _ _; rfl
  rw [hlow, hhigh]
  have hrange : Finset.range ℓ =
      Finset.range d ∪ insert d (Finset.Ico (d + 1) ℓ) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range d) (insert d (Finset.Ico (d + 1) ℓ)) := by
    rw [Finset.disjoint_left]
    intro j hj
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico] at hj ⊢
    omega
  have hnotmem : d ∉ Finset.Ico (d + 1) ℓ := by
    simp only [Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_union hdisj1, Finset.sum_insert hnotmem]
  ring

/-- The real subring `ℤ[ξ] = ℤ[T]/(P_ξ(T))`. -/
abbrev RealRing (ℓ : ℕ) : Type := AdjoinRoot (minPolyXi ℓ)

/-- The ring `R_ℓ = ℤ[i][ξ]` represented explicitly as pairs `(re, im) : RealRing ℓ × RealRing ℓ`. -/
structure CycloGauss (ℓ : ℕ) where
  re : RealRing ℓ
  im : RealRing ℓ

namespace CycloGauss

variable {ℓ : ℕ}

lemma ext {a b : CycloGauss ℓ} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; congr

instance : Zero (CycloGauss ℓ) := ⟨⟨0, 0⟩⟩
instance : One (CycloGauss ℓ) := ⟨⟨1, 0⟩⟩
instance : Add (CycloGauss ℓ) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (CycloGauss ℓ) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (CycloGauss ℓ) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (CycloGauss ℓ) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (CycloGauss ℓ) := ⟨fun n => ⟨(n : RealRing ℓ), 0⟩⟩
instance : IntCast (CycloGauss ℓ) := ⟨fun n => ⟨(n : RealRing ℓ), 0⟩⟩

@[simp] lemma zero_re : (0 : CycloGauss ℓ).re = 0 := rfl
@[simp] lemma zero_im : (0 : CycloGauss ℓ).im = 0 := rfl
@[simp] lemma one_re : (1 : CycloGauss ℓ).re = 1 := rfl
@[simp] lemma one_im : (1 : CycloGauss ℓ).im = 0 := rfl
@[simp] lemma add_re (a b : CycloGauss ℓ) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : CycloGauss ℓ) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : CycloGauss ℓ) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : CycloGauss ℓ) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : CycloGauss ℓ) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : CycloGauss ℓ) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : CycloGauss ℓ) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : CycloGauss ℓ) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : CycloGauss ℓ).re = (n : RealRing ℓ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : CycloGauss ℓ).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : CycloGauss ℓ).re = (n : RealRing ℓ) := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : CycloGauss ℓ).im = 0 := rfl

instance : CommRing (CycloGauss ℓ) :=
  { zero_add := fun a => by apply ext <;> simp
    nsmul := nsmulRec, add_assoc := fun a b c => by apply ext <;> simp [add_assoc]
    zsmul := zsmulRec, add_zero := fun a => by apply ext <;> simp
    neg_add_cancel := fun a => by apply ext <;> simp, add_comm := fun a b => by apply ext <;> simp [add_comm]
    sub_eq_add_neg := fun a b => by apply ext <;> simp [sub_eq_add_neg]
    mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    one_mul := fun a => by apply ext <;> simp
    mul_one := fun a => by apply ext <;> simp
    left_distrib := fun a b c => by apply ext <;> simp <;> ring
    right_distrib := fun a b c => by apply ext <;> simp <;> ring
    zero_mul := fun a => by apply ext <;> simp
    mul_zero := fun a => by apply ext <;> simp
    mul_comm := fun a b => by apply ext <;> simp <;> ring
    natCast_zero := by apply ext <;> simp
    natCast_succ := fun n => by apply ext <;> simp
    intCast_ofNat := fun n => by apply ext <;> simp
    intCast_negSucc := fun n => by apply ext <;> simp }

/-- Complex conjugation on `CycloGauss ℓ`, fixing `RealRing ℓ` and negating `i`. -/
def conj (ℓ : ℕ) : CycloGauss ℓ →+* CycloGauss ℓ where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by apply ext <;> simp
  map_mul' a b := by
    apply ext
    · simp
    · simp; ring
  map_zero' := by apply ext <;> simp
  map_add' a b := by apply ext <;> simp [add_comm]

/-- Canonical inclusion `ℤ[i] →+* CycloGauss ℓ`. -/
def gaussToR (ℓ : ℕ) : GaussianInt →+* CycloGauss ℓ where
  toFun a := ⟨(a.re : RealRing ℓ), (a.im : RealRing ℓ)⟩
  map_one' := by apply ext <;> simp
  map_mul' a b := by
    apply ext
    · change (((a.re * b.re + (-1) * a.im * b.im : ℤ) : RealRing ℓ)) =
        (a.re : RealRing ℓ) * (b.re : RealRing ℓ) - (a.im : RealRing ℓ) * (b.im : RealRing ℓ)
      push_cast; ring
    · change (((a.re * b.im + a.im * b.re : ℤ) : RealRing ℓ)) =
        (a.re : RealRing ℓ) * (b.im : RealRing ℓ) + (a.im : RealRing ℓ) * (b.re : RealRing ℓ)
      push_cast; ring
  map_zero' := by apply ext <;> simp
  map_add' a b := by
    apply ext
    · change (((a.re + b.re : ℤ) : RealRing ℓ)) = (a.re : RealRing ℓ) + (b.re : RealRing ℓ)
      push_cast; rfl
    · change (((a.im + b.im : ℤ) : RealRing ℓ)) = (a.im : RealRing ℓ) + (b.im : RealRing ℓ)
      push_cast; rfl

/-- The basis elements `x_0 = 1`, `x_k = C_k(ξ)` (`1 ≤ k < d`) in `CycloGauss ℓ`. -/
def xElem (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) : CycloGauss ℓ :=
  if k.val = 0 then 1 else ⟨AdjoinRoot.mk (minPolyXi ℓ) (chebC k.val), 0⟩

end CycloGauss

/-- The real quotient ring `ℤ[ξ] / m ℤ[ξ] ≃ (ℤ/mℤ)[T]/(P_ξ mod m)`. -/
abbrev RealRingMod (ℓ m : ℕ) : Type :=
  AdjoinRoot ((minPolyXi ℓ).map (Int.castRingHom (ZMod m)))

/-- The finite ring `R_ℓ / m R_ℓ`. -/
structure CycloGaussMod (ℓ m : ℕ) where
  re : RealRingMod ℓ m
  im : RealRingMod ℓ m

namespace CycloGaussMod

variable {ℓ m : ℕ}

lemma ext {a b : CycloGaussMod ℓ m} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; congr

instance : Zero (CycloGaussMod ℓ m) := ⟨⟨0, 0⟩⟩
instance : One (CycloGaussMod ℓ m) := ⟨⟨1, 0⟩⟩
instance : Add (CycloGaussMod ℓ m) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (CycloGaussMod ℓ m) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (CycloGaussMod ℓ m) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (CycloGaussMod ℓ m) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (CycloGaussMod ℓ m) := ⟨fun n => ⟨(n : RealRingMod ℓ m), 0⟩⟩
instance : IntCast (CycloGaussMod ℓ m) := ⟨fun n => ⟨(n : RealRingMod ℓ m), 0⟩⟩

@[simp] lemma zero_re : (0 : CycloGaussMod ℓ m).re = 0 := rfl
@[simp] lemma zero_im : (0 : CycloGaussMod ℓ m).im = 0 := rfl
@[simp] lemma one_re : (1 : CycloGaussMod ℓ m).re = 1 := rfl
@[simp] lemma one_im : (1 : CycloGaussMod ℓ m).im = 0 := rfl
@[simp] lemma add_re (a b : CycloGaussMod ℓ m) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : CycloGaussMod ℓ m) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : CycloGaussMod ℓ m) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : CycloGaussMod ℓ m) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : CycloGaussMod ℓ m) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : CycloGaussMod ℓ m) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : CycloGaussMod ℓ m) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : CycloGaussMod ℓ m) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : CycloGaussMod ℓ m).re = (n : RealRingMod ℓ m) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : CycloGaussMod ℓ m).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : CycloGaussMod ℓ m).re = (n : RealRingMod ℓ m) := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : CycloGaussMod ℓ m).im = 0 := rfl

instance : CommRing (CycloGaussMod ℓ m) :=
  { zero_add := fun a => by apply ext <;> simp
    nsmul := nsmulRec, add_assoc := fun a b c => by apply ext <;> simp [add_assoc]
    zsmul := zsmulRec, add_zero := fun a => by apply ext <;> simp
    neg_add_cancel := fun a => by apply ext <;> simp, add_comm := fun a b => by apply ext <;> simp [add_comm]
    sub_eq_add_neg := fun a b => by apply ext <;> simp [sub_eq_add_neg]
    mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    one_mul := fun a => by apply ext <;> simp
    mul_one := fun a => by apply ext <;> simp
    left_distrib := fun a b c => by apply ext <;> simp <;> ring
    right_distrib := fun a b c => by apply ext <;> simp <;> ring
    zero_mul := fun a => by apply ext <;> simp
    mul_zero := fun a => by apply ext <;> simp
    mul_comm := fun a b => by apply ext <;> simp <;> ring
    natCast_zero := by apply ext <;> simp
    natCast_succ := fun n => by apply ext <;> simp
    intCast_ofNat := fun n => by apply ext <;> simp
    intCast_negSucc := fun n => by apply ext <;> simp }

/-- Conjugation on `CycloGaussMod ℓ m`. -/
def conjMod (ℓ m : ℕ) : CycloGaussMod ℓ m →+* CycloGaussMod ℓ m where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by apply ext <;> simp
  map_mul' a b := by
    apply ext
    · simp
    · simp; ring
  map_zero' := by apply ext <;> simp
  map_add' a b := by apply ext <;> simp [add_comm]

/-- Reduction homomorphism `RealRing ℓ →+* RealRingMod ℓ m`. -/
def redReal (ℓ m : ℕ) : RealRing ℓ →+* RealRingMod ℓ m :=
  AdjoinRoot.lift
    ((AdjoinRoot.of ((minPolyXi ℓ).map (Int.castRingHom (ZMod m)))).comp (Int.castRingHom (ZMod m)))
    (AdjoinRoot.root ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))))
    (by
      rw [← Polynomial.eval₂_map]
      exact AdjoinRoot.eval₂_root _)

/-- Reduction homomorphism `CycloGauss ℓ →+* CycloGaussMod ℓ m`. -/
def redMod (ℓ m : ℕ) : CycloGauss ℓ →+* CycloGaussMod ℓ m where
  toFun a := ⟨redReal ℓ m a.re, redReal ℓ m a.im⟩
  map_one' := by apply ext <;> simp
  map_mul' a b := by apply ext <;> simp
  map_zero' := by apply ext <;> simp
  map_add' a b := by apply ext <;> simp

/-- Inclusion `ℤ[i] →+* CycloGaussMod ℓ m`. -/
def gaussToRMod (ℓ m : ℕ) : GaussianInt →+* CycloGaussMod ℓ m where
  toFun a := ⟨(a.re : RealRingMod ℓ m), (a.im : RealRingMod ℓ m)⟩
  map_one' := by apply ext <;> simp
  map_mul' a b := by
    apply ext
    · change (((a.re * b.re + (-1) * a.im * b.im : ℤ) : RealRingMod ℓ m)) =
        (a.re : RealRingMod ℓ m) * (b.re : RealRingMod ℓ m) -
        (a.im : RealRingMod ℓ m) * (b.im : RealRingMod ℓ m)
      push_cast; ring
    · change (((a.re * b.im + a.im * b.re : ℤ) : RealRingMod ℓ m)) =
        (a.re : RealRingMod ℓ m) * (b.im : RealRingMod ℓ m) +
        (a.im : RealRingMod ℓ m) * (b.re : RealRingMod ℓ m)
      push_cast; ring
  map_zero' := by apply ext <;> simp
  map_add' a b := by
    apply ext
    · change (((a.re + b.re : ℤ) : RealRingMod ℓ m)) =
        (a.re : RealRingMod ℓ m) + (b.re : RealRingMod ℓ m)
      push_cast; rfl
    · change (((a.im + b.im : ℤ) : RealRingMod ℓ m)) =
        (a.im : RealRingMod ℓ m) + (b.im : RealRingMod ℓ m)
      push_cast; rfl

/-- The homomorphism `u ↦ u / conj(u)` on `(CycloGaussMod ℓ m)ˣ`. -/
def unitRatioHom (ℓ m : ℕ) : (CycloGaussMod ℓ m)ˣ →* (CycloGaussMod ℓ m)ˣ where
  toFun u := u * (Units.map (conjMod ℓ m).toMonoidHom u)⁻¹
  map_one' := by simp
  map_mul' u v := by
    rw [map_mul, mul_inv]
    ac_rfl

/-- The finite circle group `G_m = {b / conj(b) : b ∈ (R_ℓ / m R_ℓ)ˣ}`. -/
def circleGroup (ℓ m : ℕ) : Subgroup (CycloGaussMod ℓ m)ˣ :=
  (unitRatioHom ℓ m).range

/-- `RealRingMod ℓ m` is finite whenever `3 ≤ ℓ` and `NeZero m`. -/
lemma finite_realRingMod (ℓ m : ℕ) (hℓ : 3 ≤ ℓ) [NeZero m] :
    Finite (RealRingMod ℓ m) := by
  have hmon : ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).Monic :=
    (minPolyXi_monic hℓ).map _
  let pb := AdjoinRoot.powerBasis' hmon
  exact Finite.of_equiv (Fin pb.dim → ZMod m) pb.basis.equivFun.symm.toEquiv

/-- `CycloGaussMod ℓ m` is finite whenever `3 ≤ ℓ` and `NeZero m`. -/
lemma finite_cycloGaussMod (ℓ m : ℕ) (hℓ : 3 ≤ ℓ) [NeZero m] :
    Finite (CycloGaussMod ℓ m) := by
  have := finite_realRingMod ℓ m hℓ
  exact Finite.of_equiv (RealRingMod ℓ m × RealRingMod ℓ m)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.re, x.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma natCard_cycloGaussMod (ℓ m : ℕ) (hℓ : 3 ≤ ℓ) [NeZero m] :
    Nat.card (CycloGaussMod ℓ m) = m ^ (2 * ((ℓ - 1) / 2)) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hsubR : Subsingleton (RealRingMod ℓ 1) := by
      refine ⟨fun x y => ?_⟩
      induction x using AdjoinRoot.induction_on with | ih p =>
      induction y using AdjoinRoot.induction_on with | ih q =>
      have hpq : p = q := by ext i; exact Subsingleton.elim _ _
      rw [hpq]
    have hsubC : Subsingleton (CycloGaussMod ℓ 1) := ⟨fun x y => by apply ext <;> exact Subsingleton.elim _ _⟩
    have : Unique (CycloGaussMod ℓ 1) := uniqueOfSubsingleton 0
    simp
  · have hm2 : 1 < m := by
      have hne0 : m ≠ 0 := NeZero.ne m
      omega
    have : Fact (1 < m) := ⟨hm2⟩
    have hmon : ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).Monic :=
      (minPolyXi_monic hℓ).map _
    let pb := AdjoinRoot.powerBasis' hmon
    have hdim : pb.dim = (ℓ - 1) / 2 := by
      change ((minPolyXi ℓ).map (Int.castRingHom (ZMod m))).natDegree = (ℓ - 1) / 2
      rw [(minPolyXi_monic hℓ).natDegree_map, minPolyXi_natDegree hℓ]
    have hreal : Nat.card (RealRingMod ℓ m) = m ^ ((ℓ - 1) / 2) := by
      rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
          ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin, hdim]
    have heq : CycloGaussMod ℓ m ≃ RealRingMod ℓ m × RealRingMod ℓ m :=
      { toFun := fun x => (x.re, x.im)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_prod, hreal, ← pow_add, two_mul]

end CycloGaussMod

/-! ## Complex Embeddings of `RealRing ℓ` and `CycloGauss ℓ` -/

/-- The `j`-th conjugate `2 cos(2π(j+1)/ℓ)` of `ξ` (`0 ≤ j < (ℓ-1)/2`). -/
def xiVal (ℓ : ℕ) (j : Fin ((ℓ - 1) / 2)) : ℝ :=
  2 * Real.cos (2 * Real.pi * ((j.val : ℝ) + 1) / (ℓ : ℝ))

/-- The `k`-th basis value `x_k = 1` (`k = 0`) or `2 cos(2πk/ℓ)` (`1 ≤ k < d`) in `ℂ`. -/
def xVal (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) : ℂ :=
  if k.val = 0 then 1 else ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)

lemma norm_xVal_le_two (ℓ : ℕ) (k : Fin ((ℓ - 1) / 2)) : ‖xVal ℓ k‖ ≤ 2 := by
  unfold xVal
  split_ifs
  · norm_num
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.abs_cos_le_one (2 * Real.pi * (k.val : ℝ) / (ℓ : ℝ))]

private lemma exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  have h1 : -((θ : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by ring
  rw [h1]
  ring

lemma minPolyXi_eval_xiVal {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j : Fin ((ℓ - 1) / 2)) :
    Polynomial.eval₂ (Int.castRingHom ℝ) (xiVal ℓ j) (minPolyXi ℓ) = 0 := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * ((j.val : ℝ) + 1) / (ℓ : ℝ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 z hz_ne
  have hu_add : (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) = (xiVal ℓ j : ℂ) := by
    have hinv : ((u⁻¹ : ℂˣ) : ℂ) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      change z⁻¹ = _
      rw [← Complex.exp_neg]
    change z + ((u⁻¹ : ℂˣ) : ℂ) = _
    rw [hinv, xiVal]
    exact exp_add_exp_neg_eq_two_cos θ
  have hgeom : ∑ r ∈ Finset.range ℓ, (u : ℂ) ^ r = 0 := by
    have hu_pow : (u : ℂ) ^ ℓ = 1 := by
      change z ^ ℓ = 1
      rw [← Complex.exp_nat_mul]
      have harg : (ℓ : ℂ) * ((θ : ℂ) * Complex.I) =
          (((j.val + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        dsimp [θ]
        have hℓc : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hℓc]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hu_ne1 : (u : ℂ) ≠ 1 := by
      intro h1
      have hre := congr_arg Complex.re h1
      change (Complex.exp ((θ : ℂ) * Complex.I)).re = 1 at hre
      rw [Complex.exp_mul_I] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one] at hre
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im] at hre
      have hθ_pos : 0 < θ := by
        dsimp [θ]; positivity
      have hθ_lt : θ < Real.pi := by
        dsimp [θ]
        rw [div_lt_iff₀ hℓpos]
        have hj : (j.val : ℝ) + 1 ≤ ((ℓ - 1) / 2 : ℕ) := by
          exact_mod_cast j.isLt
        have h2 : (2 : ℝ) * (((ℓ - 1) / 2 : ℕ) : ℝ) < (ℓ : ℝ) := by
          have : 2 * ((ℓ - 1) / 2) < ℓ := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos θ < 1 := by
        calc Real.cos θ < Real.cos 0 :=
              Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
                ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos
          _ = 1 := Real.cos_zero
      linarith
    have hmul : (∑ r ∈ Finset.range ℓ, (u : ℂ) ^ r) * ((u : ℂ) - 1) = (u : ℂ) ^ ℓ - 1 :=
      geom_sum_mul (u : ℂ) ℓ
    rw [hu_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hu_ne1)
  have hevalC : Polynomial.eval₂ (Int.castRingHom ℂ) (xiVal ℓ j : ℂ) (minPolyXi ℓ) = 0 := by
    have hkey := minPolyXi_eval₂_unit hℓ_odd u
    rw [hu_add, hgeom] at hkey
    exact (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero _ u.ne_zero)
  have hcast : ((Polynomial.eval₂ (Int.castRingHom ℝ) (xiVal ℓ j) (minPolyXi ℓ) : ℝ) : ℂ) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (xiVal ℓ j : ℂ) (minPolyXi ℓ) := by
    have hhom := Polynomial.hom_eval₂ (minPolyXi ℓ) (Int.castRingHom ℝ) Complex.ofRealHom (xiVal ℓ j)
    have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
      RingHom.ext fun _ => by simp
    rw [hcomp] at hhom
    exact hhom
  exact Complex.ofReal_eq_zero.mp (hcast.trans hevalC)

/-- The `j`-th real embedding `RealRing ℓ →+* ℝ`. -/
def embReal {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j : Fin ((ℓ - 1) / 2)) : RealRing ℓ →+* ℝ :=
  AdjoinRoot.lift (Int.castRingHom ℝ) (xiVal ℓ j) (minPolyXi_eval_xiVal hℓ_odd hℓ3 j)

/-- The `j`-th complex embedding `CycloGauss ℓ →+* ℂ` fixing `i`. -/
def emb {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j : Fin ((ℓ - 1) / 2)) : CycloGauss ℓ →+* ℂ where
  toFun a := (embReal hℓ_odd hℓ3 j a.re : ℂ) + (embReal hℓ_odd hℓ3 j a.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' a b := by
    simp only [CycloGauss.mul_re, CycloGauss.mul_im, map_sub, map_add, map_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' a b := by
    simp only [CycloGauss.add_re, CycloGauss.add_im, map_add]
    push_cast
    ring

lemma emb_conj {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j : Fin ((ℓ - 1) / 2)) (a : CycloGauss ℓ) :
    emb hℓ_odd hℓ3 j (CycloGauss.conj ℓ a) = starRingEnd ℂ (emb hℓ_odd hℓ3 j a) := by
  apply Complex.ext <;> simp [emb, CycloGauss.conj]

lemma emb_gaussToR {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j : Fin ((ℓ - 1) / 2)) (a : GaussianInt) :
    emb hℓ_odd hℓ3 j (CycloGauss.gaussToR ℓ a) = gaussToC a := by
  change (embReal hℓ_odd hℓ3 j (a.re : RealRing ℓ) : ℂ) +
      (embReal hℓ_odd hℓ3 j (a.im : RealRing ℓ) : ℂ) * Complex.I =
    (a.re : ℂ) + (a.im : ℂ) * Complex.I
  rw [map_intCast, map_intCast, Complex.ofReal_intCast, Complex.ofReal_intCast]

lemma emb_xElem {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (j k : Fin ((ℓ - 1) / 2)) :
    emb hℓ_odd hℓ3 j (CycloGauss.xElem ℓ k) =
      if k.val = 0 then 1
      else ((2 * Real.cos (2 * Real.pi * ((j.val : ℝ) + 1) * (k.val : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) := by
  unfold CycloGauss.xElem
  split_ifs with hk
  · simp
  · change (embReal hℓ_odd hℓ3 j (AdjoinRoot.mk (minPolyXi ℓ) (chebC k.val)) : ℂ) +
        (embReal hℓ_odd hℓ3 j 0 : ℂ) * Complex.I = _
    rw [map_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have hlift : embReal hℓ_odd hℓ3 j (AdjoinRoot.mk (minPolyXi ℓ) (chebC k.val)) =
        Polynomial.eval₂ (Int.castRingHom ℝ) (xiVal ℓ j) (chebC k.val) :=
      AdjoinRoot.lift_mk _ _
    rw [hlift]
    let θ : ℝ := 2 * Real.pi * ((j.val : ℝ) + 1) / (ℓ : ℝ)
    let u : ℂˣ := Units.mk0 (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
    have hu_add : (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) = (xiVal ℓ j : ℂ) := by
      have hinv : ((u⁻¹ : ℂˣ) : ℂ) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        change (Complex.exp _)⁻¹ = _; rw [← Complex.exp_neg]
      change Complex.exp _ + ((u⁻¹ : ℂˣ) : ℂ) = _
      rw [hinv, xiVal]
      exact exp_add_exp_neg_eq_two_cos θ
    have hcast : ((Polynomial.eval₂ (Int.castRingHom ℝ) (xiVal ℓ j) (chebC k.val) : ℝ) : ℂ) =
        Polynomial.eval₂ (Int.castRingHom ℂ) (xiVal ℓ j : ℂ) (chebC k.val) := by
      have hhom := Polynomial.hom_eval₂ (chebC k.val) (Int.castRingHom ℝ) Complex.ofRealHom (xiVal ℓ j)
      have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
        RingHom.ext fun _ => by simp
      rw [hcomp] at hhom
      exact hhom
    rw [hcast, ← hu_add, chebC_eval₂_unit u k.val]
    have hpow1 : (u : ℂ) ^ k.val = Complex.exp ((((k.val : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      change (Complex.exp _) ^ k.val = _
      rw [← Complex.exp_nat_mul]
      push_cast; ring_nf
    have hpow2 : ((u⁻¹ : ℂˣ) : ℂ) ^ k.val =
        Complex.exp (-((((k.val : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
      have : ((u⁻¹ : ℂˣ) : ℂ) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
        change (Complex.exp _)⁻¹ = _; rw [← Complex.exp_neg]
      rw [this, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hpow1, hpow2]
    have harg : 2 * Real.pi * ((j.val : ℝ) + 1) * (k.val : ℝ) / (ℓ : ℝ) = (k.val : ℝ) * θ := by
      dsimp [θ]; ring
    rw [harg]
    exact exp_add_exp_neg_eq_two_cos ((k.val : ℝ) * θ)

lemma emb_zero_xElem {ℓ : ℕ} (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (k : Fin ((ℓ - 1) / 2)) :
    emb hℓ_odd hℓ3 ⟨0, by omega⟩ (CycloGauss.xElem ℓ k) = xVal ℓ k := by
  rw [emb_xElem]
  unfold xVal
  split_ifs
  · rfl
  · simp

end PyjamaUpper

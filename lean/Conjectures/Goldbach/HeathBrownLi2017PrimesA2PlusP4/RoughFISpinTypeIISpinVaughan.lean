import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISpinBil

/-!
# Type I Polya-Vinogradov, Gaussian Vaughan Identity, and Spin Multiplicity (Pod 4)

1. `gSpin` multiplicativity for all primary Gaussian integers and 1D Polya-Vinogradov on APs.
2. Ideal congruence `u0 | z <-> b = lam * a (mod m)` and `typeI_single_u_gSpin_bound`.
3. FI-primary divisors, Mobius/von Mangoldt functions, and Gaussian Vaughan identity.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

private lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  GaussianChen.gnorm_nonneg_int z

lemma card_gDisk_le (R : ℕ) (hR : 1 ≤ R) :
    (gDisk R).card ≤ 9 * R := by
  unfold gDisk
  set s := Nat.sqrt R
  have h1 : ((Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).card ≤
      (Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)).card :=
    Finset.card_image_le
  have hcard_Icc : (Finset.Icc (-(s : ℤ)) (s : ℤ)).card = 2 * s + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.card_product, hcard_Icc] at h1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsq : s * s ≤ R := Nat.sqrt_le R
  nlinarith

noncomputable def primPrimary (n : ℕ) : Finset GaussianInt := by
  letI := Classical.propDecidable
  exact (gDisk n).filter (fun w => IsPrimary w ∧ IsPrimitive w ∧ w.norm = (n : ℤ))

lemma mem_primPrimary_iff {n : ℕ} {w : GaussianInt} :
    w ∈ primPrimary n ↔ IsPrimary w ∧ IsPrimitive w ∧ w.norm = (n : ℤ) := by
  unfold primPrimary
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_gDisk_of_norm_le (le_of_eq h.2.2), h⟩⟩

private lemma exists_unique_primary_assoc_v {w : GaussianInt} (hodd : Odd w.norm) :
    ∃! z : GaussianInt, Associated w z ∧ IsPrimary z := by
  obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate hodd
  have hu_unit : IsUnit u := isUnit_iff_dvd_one.mpr ⟨star u, by rw [mul_star_eq_norm, hu_norm]; rfl⟩
  obtain ⟨uU, huU⟩ := hu_unit
  refine ⟨u * w, ⟨⟨uU, by rw [huU, mul_comm]⟩, hu_prim⟩, fun z ⟨hz_ass, hz_prim⟩ => ?_⟩
  exact eq_of_associated_primary hz_prim hu_prim (hz_ass.symm.trans ⟨uU, by rw [huU, mul_comm]⟩)

open scoped BigOperators Classical
open Real (pi sqrt exp)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau gLambda gPrimaryBall primary)

/-! ### Section 1: Spin Multiplicativity for All Primary Elements and 1D Polya-Vinogradov on APs -/


lemma isPrimary_of_mul_right {u v : GaussianInt} (hu : IsPrimary u) (huv : IsPrimary (u * v)) :
    IsPrimary v := by
  have huv_odd : Odd (u * v).norm := odd_norm_of_isPrimary huv
  rw [Zsqrtd.norm_mul] at huv_odd
  have hv_odd : Odd v.norm := (Int.odd_mul.mp huv_odd).2
  obtain ⟨w, ⟨hw_assoc, hw_prim⟩, _⟩ := exists_unique_primary_assoc_v hv_odd
  rcases hw_assoc with ⟨ε, hε⟩
  have huw_prim : IsPrimary (u * w) := isPrimary_mul hu hw_prim
  have hassoc : Associated (u * v) (u * w) := ⟨ε, by rw [mul_assoc, hε]⟩
  have heq : u * v = u * w := eq_of_associated_primary huv huw_prim hassoc
  have hu_ne : u ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hu)
  have hvw : v = w := mul_left_cancel₀ hu_ne heq
  rwa [hvw]

lemma gSpin_eq_zero_of_not_isPrimitive {w : GaussianInt} (hw : IsPrimary w) (hnp : ¬ IsPrimitive w) :
    gSpin w = 0 := by
  unfold IsPrimitive at hnp
  have hw_ne : w ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hw)
  have hg_ne0 : Int.gcd w.re w.im ≠ 0 := fun h0 => by
    have h1 := Int.gcd_eq_zero_iff.mp h0
    exact hw_ne (Zsqrtd.ext h1.1 h1.2)
  have hnc : ¬ Nat.Coprime w.im.natAbs w.re.natAbs := by
    intro hcop
    apply hnp
    have : Int.gcd w.re w.im = Nat.gcd w.re.natAbs w.im.natAbs := rfl
    rw [this, Nat.gcd_comm]
    exact hcop
  unfold gSpin
  have hre_ne0 : w.re.natAbs ≠ 0 := by
    have := hw.1; omega
  rw [jacobiSym.eq_zero_iff]
  refine ⟨hre_ne0, ?_⟩
  intro hcop
  apply hnc
  have hgcd : Int.gcd w.im (w.re.natAbs : ℤ) = Nat.gcd w.im.natAbs w.re.natAbs := by
    rw [Int.gcd, Int.natAbs_natCast]
  exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd ▸ hcop)

lemma not_isPrimitive_mul_right {u v : GaussianInt} (hv : IsPrimary v) (hnp : ¬ IsPrimitive v) :
    ¬ IsPrimitive (u * v) := by
  intro hp
  apply hnp
  have hv_ne : v ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hv)
  have hg_pos : 0 < Int.gcd v.re v.im := by
    by_contra h0
    have h1 := Int.gcd_eq_zero_iff.mp (by omega : Int.gcd v.re v.im = 0)
    exact hv_ne (Zsqrtd.ext h1.1 h1.2)
  set g := Int.gcd v.re v.im
  have hd1 : (g : ℤ) ∣ v.re := Int.gcd_dvd_left v.re v.im
  have hd2 : (g : ℤ) ∣ v.im := Int.gcd_dvd_right v.re v.im
  have hre : (g : ℤ) ∣ (u * v).re := by
    rw [gmul_re]; exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have him : (g : ℤ) ∣ (u * v).im := by
    rw [gmul_im]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
  have hgd : g ∣ Int.gcd (u * v).re (u * v).im :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hre) (Int.natCast_dvd.mp him)
  rw [hp] at hgd
  exact Nat.eq_one_of_dvd_one hgd

lemma gSpin_mul_eq_spinSign_primary {u v : GaussianInt} (hu : IsPrimary u) (hv : IsPrimary v) :
    gSpin (u * v) = spinSign u v * gSpin u * gSpin v * gQuad u (star v) := by
  by_cases hup : IsPrimitive u
  · by_cases hvp : IsPrimitive v
    · exact gSpin_mul_eq_spinSign hu hv hup hvp
    · have hnp : ¬ IsPrimitive (u * v) := not_isPrimitive_mul_right hv hvp
      rw [gSpin_eq_zero_of_not_isPrimitive (isPrimary_mul hu hv) hnp,
          gSpin_eq_zero_of_not_isPrimitive hv hvp]
      ring
  · have hnp : ¬ IsPrimitive (u * v) := by
      rw [mul_comm]; exact not_isPrimitive_mul_right hu hup
    rw [gSpin_eq_zero_of_not_isPrimitive (isPrimary_mul hu hv) hnp,
        gSpin_eq_zero_of_not_isPrimitive hu hup]
    ring

/-- The part of `m` built from primes dividing `step`. -/
def spinSmoothPart (step m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p ∣ step), p ^ (m.factorization p)

/-- The part of `m` coprime to `step`. -/
def spinCoprimePart (step m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ step), p ^ (m.factorization p)

lemma smoothPart_mul_coprimePart {step m : ℕ} (hm : m ≠ 0) :
    spinSmoothPart step m * spinCoprimePart step m = m := by
  unfold spinSmoothPart spinCoprimePart
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

lemma coprime_step_coprimePart (step m : ℕ) : Nat.Coprime step (spinCoprimePart step m) := by
  unfold spinCoprimePart
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hpf, hnd⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  exact (hpp.coprime_iff_not_dvd.mpr hnd).symm.pow_right _

lemma jacobiSym_add_mul_smoothPart (r : ℤ) (step m : ℕ) (k : ℤ) :
    jacobiSym (r + (step : ℤ) * k) (spinSmoothPart step m) = jacobiSym r (spinSmoothPart step m) := by
  unfold spinSmoothPart
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ step) →
      jacobiSym (r + (step : ℤ) * k) (∏ p ∈ S, p ^ (m.factorization p)) =
      jacobiSym r (∏ p ∈ S, p ^ (m.factorization p)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp : p.Prime := (hS p (Finset.mem_insert_self p s)).1
      have hps : p ∣ step := (hS p (Finset.mem_insert_self p s)).2
      have hs : ∀ q ∈ s, q.Prime ∧ q ∣ step := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have : NeZero (p ^ (m.factorization p)) := ⟨pow_ne_zero _ hpp.ne_zero⟩
      have : NeZero (∏ q ∈ s, q ^ (m.factorization q)) :=
        ⟨Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero⟩
      rw [Finset.prod_insert hp, jacobiSym.mul_right, jacobiSym.mul_right,
          ih hs, jacobiSym.pow_right, jacobiSym.pow_right]
      congr 2
      have hmod : (r + (step : ℤ) * k) % (p : ℤ) = r % (p : ℤ) := by
        rcases hps with ⟨t, ht⟩
        rw [ht]; push_cast
        rw [show r + (p : ℤ) * (t : ℤ) * k = r + (p : ℤ) * ((t : ℤ) * k) by ring]
        exact Int.add_mul_emod_self_left r (p : ℤ) ((t : ℤ) * k)
      exact jacobiSym.mod_left' hmod
  exact hprod _ (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)

/-- 1D Polya-Vinogradov bound for `jacobiSym (r + step * k) m` over `k ∈ Finset.Icc a b`,
whenever `m` is odd and `spinCoprimePart step m` is not a square. -/
lemma jacobiSym_ap_Icc_bound {m step : ℕ} (hodd : Odd m) (hm1 : 1 ≤ m) (_hstep : 1 ≤ step)
    (hnsq : ¬ IsSquare (spinCoprimePart step m)) (r a b : ℤ) :
    |∑ k ∈ Finset.Icc a b, (jacobiSym (r + (step : ℤ) * k) m : ℝ)| ≤
      (m.divisors.card : ℝ) * sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  have hm_ne : m ≠ 0 := by omega
  set mb := spinSmoothPart step m
  set mg := spinCoprimePart step m
  have hfac : mb * mg = m := smoothPart_mul_coprimePart hm_ne
  have hmg_dvd : mg ∣ m := ⟨mb, by rw [mul_comm]; exact hfac.symm⟩
  have hmg_odd : Odd mg := Odd.of_dvd_nat hodd hmg_dvd
  have hmg_pos : 0 < mg := Nat.pos_of_dvd_of_pos hmg_dvd (by omega)
  have hmg_ge2 : 2 ≤ mg := by
    by_contra hlt
    have h1 : mg = 1 := by omega
    exact hnsq ⟨1, by omega⟩
  have hcop : Nat.Coprime step mg := coprime_step_coprimePart step m
  have : NeZero mg := ⟨by omega⟩
  have : NeZero mb := ⟨by intro h0; rw [h0, zero_mul] at hfac; omega⟩
  set c : ℤ := (((step : ZMod mg)⁻¹ * (r : ZMod mg)).val : ℤ)
  have hc_mod : ((step : ℤ) * c) % (mg : ℤ) = r % (mg : ℤ) := by
    have hsu : IsUnit (step : ZMod mg) := (ZMod.isUnit_iff_coprime step mg).mpr hcop
    have hzeq : (((step : ℤ) * c : ℤ) : ZMod mg) = (r : ZMod mg) := by
      push_cast; dsimp only [c]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← mul_assoc,
          ZMod.mul_inv_of_unit _ hsu, one_mul]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hzeq |> fun hd =>
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (dvd_sub_comm.mp hd))
  have hterm : ∀ k : ℤ, (jacobiSym (r + (step : ℤ) * k) m : ℝ) =
      (jacobiSym r mb : ℝ) * (jacobiSym (step : ℤ) mg : ℝ) * (jacobiSym (k + c) mg : ℝ) := fun k => by
    have h1 : jacobiSym (r + (step : ℤ) * k) m =
        jacobiSym (r + (step : ℤ) * k) mb * jacobiSym (r + (step : ℤ) * k) mg := by
      rw [← hfac, jacobiSym.mul_right]
    rw [h1, jacobiSym_add_mul_smoothPart]
    have hmod_k : (r + (step : ℤ) * k) % (mg : ℤ) = ((step : ℤ) * (k + c)) % (mg : ℤ) := by
      rw [Int.add_emod, ← hc_mod, ← Int.add_emod]
      congr 1; ring
    have h2 : jacobiSym (r + (step : ℤ) * k) mg = jacobiSym (step : ℤ) mg * jacobiSym (k + c) mg := by
      rw [jacobiSym.mod_left' hmod_k, jacobiSym.mul_left]
    rw [h2]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hconst_le : |(jacobiSym r mb : ℝ) * (jacobiSym (step : ℤ) mg : ℝ)| ≤ 1 := by
    rw [abs_mul]
    have h1 : |(jacobiSym r mb : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy r mb with h | h | h <;> rw [h] <;> norm_num
    have h2 : |(jacobiSym (step : ℤ) mg : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (step : ℤ) mg with h | h | h <;> rw [h] <;> norm_num
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hsum_le : |∑ k ∈ Finset.Icc a b, (jacobiSym (k + c) mg : ℝ)| ≤
      (mg.divisors.card : ℝ) * sqrt (mg : ℝ) * (Real.log (mg : ℝ) + 1) := by
    by_cases hab : a ≤ b
    · set sh : ℕ := (-(a + c)).toNat + 1
      set M : ℕ := (a + c + (sh : ℤ) * (mg : ℤ)).toNat - 1
      set L : ℕ := (b - a + 1).toNat
      have hpos_a : 1 ≤ a + c + (sh : ℤ) * (mg : ℤ) := by
        have h1 : -(a + c) ≤ ((-(a + c)).toNat : ℤ) := Int.self_le_toNat _
        have hsh_eq : (sh : ℤ) = ((-(a + c)).toNat : ℤ) + 1 := by dsimp only [sh]; push_cast; ring
        have hmg1 : (1 : ℤ) ≤ (mg : ℤ) := by exact_mod_cast hmg_pos
        nlinarith
      have hM_eq : ((M + 1 : ℕ) : ℤ) = a + c + (sh : ℤ) * (mg : ℤ) := by
        dsimp only [M]; omega
      have hbij : ∑ k ∈ Finset.Icc a b, (jacobiSym (k + c) mg : ℝ) =
          ∑ n ∈ Finset.Icc (M + 1) (M + L), (jacobiSym (n : ℤ) mg : ℝ) := by
        refine Finset.sum_bij (fun k _ => (k + c + (sh : ℤ) * (mg : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hak, hkb⟩
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · omega
          · dsimp only [M, L]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩
          omega
        · intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
          refine ⟨(n : ℤ) - c - (sh : ℤ) * (mg : ℤ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
          · omega
          · dsimp only [M, L] at hn2; omega
          · omega
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hak, _⟩
          have hnn : 0 ≤ k + c + (sh : ℤ) * (mg : ℤ) := by omega
          have hcast : (((k + c + (sh : ℤ) * (mg : ℤ)).toNat : ℕ) : ℤ) = k + c + (sh : ℤ) * (mg : ℤ) :=
            Int.toNat_of_nonneg hnn
          have hmod_sh : (k + c) % (mg : ℤ) = (k + c + (sh : ℤ) * (mg : ℤ)) % (mg : ℤ) := by
            rw [show k + c + (sh : ℤ) * (mg : ℤ) = (k + c) + (mg : ℤ) * (sh : ℤ) by ring,
                Int.add_mul_emod_self_left]
          rw [hcast, jacobiSym.mod_left' hmod_sh]
      rw [hbij]
      exact polya_vinogradov_jacobi_Icc hmg_odd hmg_ge2 hnsq M L
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, abs_zero]
      have hlog : 0 ≤ Real.log (mg : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ mg))
      positivity
  have hmg_le : mg ≤ m := Nat.le_of_dvd (by omega) hmg_dvd
  have hdiv_le : (mg.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hm_ne hmg_dvd)
  have hsq_le : sqrt (mg : ℝ) ≤ sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmg_le)
  have hlog_le : Real.log (mg : ℝ) + 1 ≤ Real.log (m : ℝ) + 1 := by
    have h1 : (0 : ℝ) < (mg : ℝ) := by exact_mod_cast hmg_pos
    have h2 : (mg : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmg_le
    linarith [Real.log_le_log h1 h2]
  have hlog_mg_nn : 0 ≤ Real.log (mg : ℝ) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (mg : ℝ) by exact_mod_cast (by omega : 1 ≤ mg))]
  rw [abs_mul]
  calc |(jacobiSym r mb : ℝ) * (jacobiSym (step : ℤ) mg : ℝ)| *
          |∑ k ∈ Finset.Icc a b, (jacobiSym (k + c) mg : ℝ)|
      ≤ 1 * ((mg.divisors.card : ℝ) * sqrt (mg : ℝ) * (Real.log (mg : ℝ) + 1)) :=
        mul_le_mul hconst_le hsum_le (abs_nonneg _) zero_le_one
    _ = (mg.divisors.card : ℝ) * sqrt (mg : ℝ) * (Real.log (mg : ℝ) + 1) := one_mul _
    _ ≤ (m.divisors.card : ℝ) * sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
        exact mul_le_mul (mul_le_mul hdiv_le hsq_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
          hlog_le hlog_mg_nn (by positivity)

/-- Counts `m ∈ Finset.Icc 1 R` with `IsSquare (spinCoprimePart step m)`: at most `τ(step) * (√R + 1)`. -/
lemma card_square_spinCoprimePart_le {step R : ℕ} (hstep : 1 ≤ step) :
    ((Finset.Icc 1 R).filter (fun m => IsSquare (spinCoprimePart step m))).card ≤
      step.divisors.card * (Nat.sqrt R + 1) := by
  set S := (Finset.Icc 1 R).filter (fun m => IsSquare (spinCoprimePart step m))
  set T := step.divisors ×ˢ Finset.Icc 0 (Nat.sqrt R)
  have hT_card : T.card = step.divisors.card * (Nat.sqrt R + 1) := by
    rw [Finset.card_product, Nat.card_Icc]; simp
  rw [← hT_card]
  have hdecomp : ∀ m ∈ S, ∃ s t : ℕ, s ∣ step ∧ m = s * t ^ 2 ∧ t ≤ Nat.sqrt R := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hmI, hsq⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmR⟩
    rcases hsq with ⟨t₀, ht₀⟩
    have hm_ne : m ≠ 0 := by omega
    set P := m.primeFactors.filter (fun p => p ∣ step)
    set s := ∏ p ∈ P.filter (fun p => Odd (m.factorization p)), p
    set u := ∏ p ∈ P, p ^ (m.factorization p / 2)
    have hs_dvd : s ∣ step := by
      have haux : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ∣ step) → (∏ p ∈ Q, p) ∣ step := by
        intro Q
        induction Q using Finset.induction_on with
        | empty => intro _; simp
        | insert p q hp ih =>
          intro hQ
          rw [Finset.prod_insert hp]
          have hpp := (hQ p (Finset.mem_insert_self p q)).1
          have hpd := (hQ p (Finset.mem_insert_self p q)).2
          have hqd : (∏ x ∈ q, x) ∣ step := ih (fun x hx => hQ x (Finset.mem_insert_of_mem hx))
          have hcop : Nat.Coprime p (∏ x ∈ q, x) :=
            Nat.coprime_prod_right_iff.mpr fun x hx =>
              (Nat.coprime_primes hpp (hQ x (Finset.mem_insert_of_mem hx)).1).mpr
                (fun heq => hp (heq ▸ hx))
          exact hcop.mul_dvd_of_dvd_of_dvd hpd hqd
      exact haux _ fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
         (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
    have hmb : spinSmoothPart step m = s * u ^ 2 := by
      unfold spinSmoothPart
      have h2 : u ^ 2 = ∏ p ∈ P, p ^ (2 * (m.factorization p / 2)) := by
        dsimp only [u]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      rw [h2, show s = ∏ p ∈ P, (if Odd (m.factorization p) then p else 1) from by rw [Finset.prod_ite, Finset.prod_const_one, mul_one],
          ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs with hodd
      · rw [← pow_succ']; congr 1; rcases hodd with ⟨k, hk⟩; omega
      · rw [one_mul]; congr 1
        have hev := Nat.not_odd_iff_even.mp hodd
        rcases hev with ⟨k, hk⟩; omega
    have hm_eq : m = s * (u * t₀) ^ 2 := by
      rw [← smoothPart_mul_coprimePart hm_ne, hmb, ht₀]; ring
    have hs_pos : 1 ≤ s := by
      by_contra h0; have : s = 0 := by omega
      rw [this, zero_mul] at hm_eq; omega
    have ht_le : u * t₀ ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by
      have h1 : (u * t₀) ^ 2 ≤ s * (u * t₀) ^ 2 := Nat.le_mul_of_pos_left _ hs_pos
      rw [← sq]; omega)
    exact ⟨s, u * t₀, hs_dvd, hm_eq, ht_le⟩
  choose s_fn t_fn hst using hdecomp
  refine Finset.card_le_card_of_injOn (fun m => if hm : m ∈ S then (s_fn m hm, t_fn m hm) else (0, 0)) ?_ ?_
  · intro m hm
    have hmS : m ∈ S := Finset.mem_coe.mp hm
    simp only [hmS, ↓reduceDIte, Finset.mem_coe]
    rcases hst m hmS with ⟨hdvd, _, htle⟩
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, htle⟩⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 : m₁ ∈ S := Finset.mem_coe.mp hm₁
    have h2 : m₂ ∈ S := Finset.mem_coe.mp hm₂
    simp only [h1, h2, ↓reduceDIte] at heq
    have hs : s_fn m₁ h1 = s_fn m₂ h2 := congrArg Prod.fst heq
    have ht : t_fn m₁ h1 = t_fn m₂ h2 := congrArg Prod.snd heq
    rw [(hst m₁ h1).2.1, (hst m₂ h2).2.1, hs, ht]

/-! ### Section 2: Ideal Congruence and Type I Gaussian Spin Bound -/

/-- For primitive `u₀`, if `u₀ ∣ ⟨a, b₁⟩`, then `u₀ ∣ ⟨a, b₂⟩ ↔ u₀.norm ∣ (b₂ - b₁)`. -/
lemma dvd_sub_im_iff_of_isPrimitive {u₀ : GaussianInt} (hprim : IsPrimitive u₀)
    {a b₁ b₂ : ℤ} (hu1 : u₀ ∣ (⟨a, b₁⟩ : GaussianInt)) :
    u₀ ∣ (⟨a, b₂⟩ : GaussianInt) ↔ u₀.norm ∣ (b₂ - b₁) := by
  have hu_star : u₀ * star u₀ = ⟨u₀.norm, 0⟩ := by
    ext
    · rw [gmul_re, gnorm_eq]
      change u₀.re * u₀.re - u₀.im * (-u₀.im) = u₀.re ^ 2 + u₀.im ^ 2; ring
    · rw [gmul_im]
      change u₀.re * (-u₀.im) + u₀.im * u₀.re = 0; ring
  have hdiff : (⟨a, b₂⟩ : GaussianInt) - ⟨a, b₁⟩ = ⟨0, b₂ - b₁⟩ := by
    ext <;> simp
  constructor
  · intro hu2
    have hd : u₀ ∣ (⟨0, b₂ - b₁⟩ : GaussianInt) := hdiff ▸ dvd_sub hu2 hu1
    rcases hd with ⟨w, hw⟩
    have hmul : (⟨0, b₂ - b₁⟩ : GaussianInt) * star u₀ = ⟨u₀.norm, 0⟩ * w := by
      rw [← hu_star, mul_assoc, mul_comm (star u₀) w, ← mul_assoc, ← hw]
    have hre : (b₂ - b₁) * u₀.im = u₀.norm * w.re := by
      have h1 := congrArg Zsqrtd.re hmul
      rw [gmul_re, gmul_re] at h1
      change 0 * u₀.re - (b₂ - b₁) * (-u₀.im) = u₀.norm * w.re - 0 * w.im at h1
      linarith
    have him : (b₂ - b₁) * u₀.re = u₀.norm * w.im := by
      have h1 := congrArg Zsqrtd.im hmul
      rw [gmul_im, gmul_im] at h1
      change 0 * (-u₀.im) + (b₂ - b₁) * u₀.re = u₀.norm * w.im + 0 * w.re at h1
      linarith
    have hd_re : u₀.norm ∣ (b₂ - b₁) * u₀.re := ⟨w.im, him⟩
    have hd_im : u₀.norm ∣ (b₂ - b₁) * u₀.im := ⟨w.re, hre⟩
    have hbez : (Int.gcd u₀.re u₀.im : ℤ) = u₀.re * Int.gcdA u₀.re u₀.im + u₀.im * Int.gcdB u₀.re u₀.im :=
      Int.gcd_eq_gcd_ab u₀.re u₀.im
    rw [hprim, Nat.cast_one] at hbez
    have hlin : b₂ - b₁ = ((b₂ - b₁) * u₀.re) * Int.gcdA u₀.re u₀.im +
        ((b₂ - b₁) * u₀.im) * Int.gcdB u₀.re u₀.im := by
      calc b₂ - b₁ = (b₂ - b₁) * 1 := (mul_one _).symm
        _ = (b₂ - b₁) * (u₀.re * Int.gcdA u₀.re u₀.im + u₀.im * Int.gcdB u₀.re u₀.im) := by rw [← hbez]
        _ = ((b₂ - b₁) * u₀.re) * Int.gcdA u₀.re u₀.im + ((b₂ - b₁) * u₀.im) * Int.gcdB u₀.re u₀.im := by ring
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_left hd_re _) (dvd_mul_of_dvd_left hd_im _)
  · rintro ⟨t, ht⟩
    have hd0 : u₀ ∣ (⟨0, b₂ - b₁⟩ : GaussianInt) := by
      refine ⟨star u₀ * ⟨0, t⟩, ?_⟩
      rw [← mul_assoc, hu_star]
      ext
      · rw [gmul_re]; simp
      · rw [gmul_im]; simp [ht]
    have hsum : (⟨a, b₁⟩ : GaussianInt) + ⟨0, b₂ - b₁⟩ = ⟨a, b₂⟩ := by
      ext <;> simp
    exact hsum ▸ dvd_add hu1 hd0

private lemma arg_lt_pi_div_two_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    -(pi / 2) < Complex.arg z ∧ Complex.arg z < pi / 2 := by
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hcr : z.re = ‖z‖ * Real.cos (Complex.arg z) := (Complex.norm_mul_cos_arg z).symm
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    by_contra hle; push Not at hle; nlinarith
  constructor
  · by_contra hle; push Not at hle
    have hlo := Complex.neg_pi_lt_arg z
    have hc : 0 ≤ Real.cos (Complex.arg z + pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_add_pi] at hc; linarith
  · by_contra hge; push Not at hge
    have hhi := Complex.arg_le_pi z
    have hc : 0 ≤ Real.cos (Complex.arg z - pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_sub_pi] at hc; linarith

/-- Monotonicity of `b ↦ Complex.arg (gToComplex ⟨a, b⟩)` on `b ≥ 0` or `b < 0` for fixed `a ≠ 0`. -/
private lemma arg_gToComplex_mono_pos {a b₁ b₂ : ℤ} (ha : 0 < a) (hb : b₁ ≤ b₂) :
    Complex.arg (gToComplex ⟨a, b₁⟩) ≤ Complex.arg (gToComplex ⟨a, b₂⟩) := by
  set z₁ := gToComplex ⟨a, b₁⟩
  set z₂ := gToComplex ⟨a, b₂⟩
  have hre1 : 0 < z₁.re := by simp [z₁, gToComplex]; exact_mod_cast ha
  have hre2 : 0 < z₂.re := by simp [z₂, gToComplex]; exact_mod_cast ha
  have hz1_ne : z₁ ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have hz2_ne : z₂ ≠ 0 := fun h => by rw [h] at hre2; simp at hre2
  have h1 := arg_lt_pi_div_two_of_re_pos hre1
  have h2 := arg_lt_pi_div_two_of_re_pos hre2
  have hsin : 0 ≤ Real.sin (Complex.arg z₂ - Complex.arg z₁) := by
    have hn1 : 0 < ‖z₁‖ := norm_pos_iff.mpr hz1_ne
    have hn2 : 0 < ‖z₂‖ := norm_pos_iff.mpr hz2_ne
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz1_ne, Complex.sin_arg, Complex.cos_arg hz2_ne]
    have hz1r : z₁.re = (a : ℝ) := by simp [z₁, gToComplex]
    have hz1i : z₁.im = (b₁ : ℝ) := by simp [z₁, gToComplex]
    have hz2r : z₂.re = (a : ℝ) := by simp [z₂, gToComplex]
    have hz2i : z₂.im = (b₂ : ℝ) := by simp [z₂, gToComplex]
    rw [hz1r, hz1i, hz2r, hz2i]
    have hnum : 0 ≤ (a : ℝ) * ((b₂ : ℝ) - (b₁ : ℝ)) :=
      mul_nonneg (by exact_mod_cast ha.le) (sub_nonneg.mpr (by exact_mod_cast hb))
    have hrew : (b₂ : ℝ) / ‖z₂‖ * ((a : ℝ) / ‖z₁‖) - (a : ℝ) / ‖z₂‖ * ((b₁ : ℝ) / ‖z₁‖) =
        (a : ℝ) * ((b₂ : ℝ) - (b₁ : ℝ)) / (‖z₁‖ * ‖z₂‖) := by ring
    rw [hrew]; exact div_nonneg hnum (mul_pos hn1 hn2).le
  by_contra hlt; push Not at hlt
  have hneg : Real.sin (Complex.arg z₂ - Complex.arg z₁) < 0 := by
    have : 0 < Real.sin (Complex.arg z₁ - Complex.arg z₂) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h1.2, h2.1])
    rw [show Complex.arg z₂ - Complex.arg z₁ = -(Complex.arg z₁ - Complex.arg z₂) by ring, Real.sin_neg]
    linarith
  linarith

private lemma arg_le_of_re_neg_diff_lt_pi {a b₁ b₂ : ℤ} (ha : a < 0) (hb : b₁ ≤ b₂)
    (hdiff : Complex.arg (gToComplex ⟨a, b₂⟩) - Complex.arg (gToComplex ⟨a, b₁⟩) < pi) :
    Complex.arg (gToComplex ⟨a, b₂⟩) ≤ Complex.arg (gToComplex ⟨a, b₁⟩) := by
  set z₁ := gToComplex ⟨a, b₁⟩
  set z₂ := gToComplex ⟨a, b₂⟩
  have hre1 : z₁.re < 0 := by simp [z₁, gToComplex]; exact_mod_cast ha
  have hre2 : z₂.re < 0 := by simp [z₂, gToComplex]; exact_mod_cast ha
  have hz1_ne : z₁ ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have hz2_ne : z₂ ≠ 0 := fun h => by rw [h] at hre2; simp at hre2
  have hsin : 0 ≤ Real.sin (Complex.arg z₁ - Complex.arg z₂) := by
    have hn1 : 0 < ‖z₁‖ := norm_pos_iff.mpr hz1_ne
    have hn2 : 0 < ‖z₂‖ := norm_pos_iff.mpr hz2_ne
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz2_ne, Complex.sin_arg, Complex.cos_arg hz1_ne]
    have hnum : 0 ≤ (-(a : ℝ)) * ((b₂ : ℝ) - (b₁ : ℝ)) :=
      mul_nonneg (neg_nonneg.mpr (Int.cast_nonpos.mpr ha.le)) (sub_nonneg.mpr (by exact_mod_cast hb))
    have hrew : z₁.im / ‖z₁‖ * (z₂.re / ‖z₂‖) - z₁.re / ‖z₁‖ * (z₂.im / ‖z₂‖) =
        (-(a : ℝ)) * ((b₂ : ℝ) - (b₁ : ℝ)) / (‖z₁‖ * ‖z₂‖) := by
      simp [z₁, z₂, gToComplex]; ring
    rw [hrew]; exact div_nonneg hnum (mul_pos hn1 hn2).le
  by_contra hlt; push Not at hlt
  have hpos : 0 < Real.sin (Complex.arg z₂ - Complex.arg z₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hdiff
  rw [show Complex.arg z₁ - Complex.arg z₂ = -(Complex.arg z₂ - Complex.arg z₁) by ring,
      Real.sin_neg] at hsin
  linarith

private lemma arg_gToComplex_anti_neg_nonneg {a b₁ b₂ : ℤ} (ha : a < 0) (hb1 : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    Complex.arg (gToComplex ⟨a, b₂⟩) ≤ Complex.arg (gToComplex ⟨a, b₁⟩) := by
  refine arg_le_of_re_neg_diff_lt_pi ha hb ?_
  let z₁ := gToComplex ⟨a, b₁⟩
  have hre1 : z₁.re < 0 := by simp [z₁, gToComplex]; exact_mod_cast ha
  have him1 : 0 ≤ z₁.im := by simp [z₁, gToComplex]; exact_mod_cast hb1
  have h1lo : pi / 2 < Complex.arg z₁ := by
    have hnn := Complex.arg_nonneg_iff.mpr him1
    by_contra h; push Not at h
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
    nlinarith [norm_nonneg z₁, Complex.norm_mul_cos_arg z₁]
  dsimp only [z₁] at h1lo
  linarith [Complex.arg_le_pi (gToComplex ⟨a, b₂⟩), Real.pi_pos]

private lemma arg_gToComplex_anti_neg_neg {a b₁ b₂ : ℤ} (ha : a < 0) (hb2 : b₂ < 0) (hb : b₁ ≤ b₂) :
    Complex.arg (gToComplex ⟨a, b₂⟩) ≤ Complex.arg (gToComplex ⟨a, b₁⟩) := by
  refine arg_le_of_re_neg_diff_lt_pi ha hb ?_
  let z₂ := gToComplex ⟨a, b₂⟩
  have hre2 : z₂.re < 0 := by simp [z₂, gToComplex]; exact_mod_cast ha
  have him2 : z₂.im < 0 := by simp [z₂, gToComplex]; exact_mod_cast hb2
  have h2hi : Complex.arg z₂ < -(pi / 2) := by
    have hneg := Complex.arg_neg_iff.mpr him2
    by_contra h; push Not at h
    have hc := Real.cos_nonneg_of_mem_Icc ⟨h, by linarith⟩
    nlinarith [norm_nonneg z₂, Complex.norm_mul_cos_arg z₂]
  dsimp only [z₂] at h2hi
  linarith [Complex.neg_pi_lt_arg (gToComplex ⟨a, b₁⟩), Real.pi_pos]

/-- Any convex subset of `Finset.Icc lo hi` equals `Finset.Icc lo' hi'` for some `lo', hi' : ℤ`. -/
private lemma exists_Icc_of_convex {S : Finset ℤ}
    (hconv : ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S) :
    ∃ lo hi : ℤ, S = Finset.Icc lo hi := by
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, S.max' hne, ?_⟩
    ext z
    simp only [Finset.mem_Icc]
    exact ⟨fun hz => ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩,
           fun ⟨h1, h2⟩ => hconv _ (Finset.min'_mem S hne) _ (Finset.max'_mem S hne) z h1 h2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 0, by rw [hne]; rfl⟩

/-- Bound on `∑_{1 ≤ n ≤ R} τ(n) ≤ R * (Real.log R + 2)`. -/
private lemma sum_divisors_card_Icc_le {R : ℕ} (hR : 1 ≤ R) :
    ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) ≤ (R : ℝ) * (Real.log (R : ℝ) + 2) := by
  have h1 : (∑ n ∈ Finset.Icc 1 R, n.divisors.card : ℕ) =
      ∑ d ∈ Finset.Icc 1 R, R / d := by
    have hpair : ∑ n ∈ Finset.Icc 1 R, n.divisors.card =
        ∑ n ∈ Finset.Icc 1 R, ∑ d ∈ Finset.Icc 1 R, if d ∣ n then 1 else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnR : n ≤ R := (Finset.mem_Icc.mp hn).2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnR⟩, hd⟩
      · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    rw [hpair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : ((Finset.Icc 1 R).filter (fun n => d ∣ n)).card = (Finset.Icc 1 (R / d)).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hdn⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnR⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnR⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1' := (Finset.mem_filter.mp hn₁).2
        have h2' := (Finset.mem_filter.mp hn₂).2
        rw [← Nat.mul_div_cancel' h1', ← Nat.mul_div_cancel' h2', heq]
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkR⟩
        have hdk : d * k ≤ R := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hkR
          linarith
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdk⟩, dvd_mul_right d k⟩,
                Nat.mul_div_cancel_left k (by omega)⟩
    rw [hbij, Nat.card_Icc]; simp
  have hcast : ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) = ∑ d ∈ Finset.Icc 1 R, ((R / d : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [hcast]
  have hharm : ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) ≤ Real.log (R : ℝ) + 2 := by
    have hstep : ∀ k : ℕ, 1 ≤ k → ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ) ≤ Real.log (k : ℝ) + 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; norm_num
        · have hm1 : 1 ≤ m := by omega
          have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
            have hinv : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
            have hle := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
            have hpos_rhs : 0 < 1 - 1 / ((m + 1 : ℕ) : ℝ) := by rw [← hinv]; positivity
            have hlog_inv : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ -(1 / ((m + 1 : ℕ) : ℝ)) := by
              rw [Real.log_le_iff_le_exp (by positivity), hinv]; linarith
            rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog_inv
            rw [Real.log_div hm1_pos.ne' hm_pos.ne']; linarith
          linarith [ih hm1]
    linarith [hstep R hR]
  calc ∑ d ∈ Finset.Icc 1 R, ((R / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 R, (R : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hd1)]
        exact_mod_cast Nat.div_mul_le_self R d
    _ = (R : ℝ) * ∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (R : ℝ) * (Real.log (R : ℝ) + 2) := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg _)

set_option maxHeartbeats 400000 in
/-- **Type I Single-Base Gaussian Spin Bound** via 1D Polya-Vinogradov on the ideal lattice `u₀ ∣ z`:
for any fixed primary primitive `u₀`, `1 ≤ D₁`, `1 ≤ Q`, norm window `[L_z, R_z]` with `R_z ≤ D₁`,
congruence `(Q, a₀, b₀)`, and sector `[θ₁, θ₂]`,
`‖∑ z ∈ (gDisk D₁).filter IsPrimary, if u₀ ∣ z ∧ ... then (gSpin z : ℂ) else 0‖`
`≤ 80 * ((D₁ : ℝ)^(3/4) * (Real.log D₁ + 2)^2 + (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ)^(1/4))`. -/
theorem typeI_single_u_gSpin_bound {u₀ : GaussianInt} (hu₀ : IsPrimary u₀) (hprim : IsPrimitive u₀)
    {D₁ L_z R_z Q : ℕ} (hD₁ : 1 ≤ D₁) (hQ : 1 ≤ Q) (hR : R_z ≤ D₁)
    (a₀ b₀ : ℤ) (θ₁ θ₂ : ℝ) :
    ‖∑ z ∈ (gDisk D₁).filter IsPrimary,
      if u₀ ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
         (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
         θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
      then (gSpin z : ℂ) else 0‖ ≤
      80 * ((D₁ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (D₁ : ℝ) + 2) ^ 2 +
            (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
  set m := u₀.norm.toNat
  have hm_pos : 0 < m := by
    have hodd := odd_norm_of_isPrimary hu₀
    have hnn := gnorm_nonneg u₀
    have hne : u₀.norm ≠ 0 := fun h0 => by rw [h0] at hodd; simp at hodd
    omega
  have hm_Z : (m : ℤ) = u₀.norm := Int.toNat_of_nonneg (gnorm_nonneg u₀)
  set step : ℕ := Nat.lcm (Nat.lcm 4 Q) m
  have h4_dvd : 4 ∣ step := dvd_trans (Nat.dvd_lcm_left 4 Q) (Nat.dvd_lcm_left _ m)
  have hQ_dvd : Q ∣ step := dvd_trans (Nat.dvd_lcm_right 4 Q) (Nat.dvd_lcm_left _ m)
  have hm_dvd : m ∣ step := Nat.dvd_lcm_right _ m
  have h4Q_ne : Nat.lcm 4 Q ≠ 0 := Nat.lcm_ne_zero (by norm_num) (by omega)
  have hstep_pos : 1 ≤ step := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h4Q_ne (by omega))
  have hstep_le : step ≤ 4 * Q * m := by
    have h1 : Nat.lcm 4 Q ≤ 4 * Q :=
      Nat.le_of_dvd (by positivity) (Nat.lcm_dvd (dvd_mul_right 4 Q) (dvd_mul_left Q 4))
    have h2 : step ≤ Nat.lcm 4 Q * m :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero h4Q_ne) hm_pos)
        (Nat.lcm_dvd (dvd_mul_right _ m) (dvd_mul_left m _))
    exact h2.trans (Nat.mul_le_mul_right m h1)
  set R : ℕ := Nat.sqrt D₁
  have hR_pos : 1 ≤ R := Nat.le_sqrt.mpr (by omega)
  have hR_le_sq : (R : ℝ) ≤ sqrt (D₁ : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le D₁
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hsq_rpow : sqrt (D₁ : ℝ) = (D₁ : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hq4_rpow : sqrt (sqrt (D₁ : ℝ)) = (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD₁_pos.le]; norm_num
  have h34_rpow : (D₁ : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ ((1 : ℝ) / 2) = (D₁ : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hD₁_pos]; norm_num
  let P (a b : ℤ) : Prop :=
    IsPrimary ⟨a, b⟩ ∧ u₀ ∣ (⟨a, b⟩ : GaussianInt) ∧
    (L_z : ℤ) ≤ a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 ≤ (R_z : ℤ) ∧
    (Q : ℤ) ∣ (a - a₀) ∧ (Q : ℤ) ∣ (b - b₀) ∧
    θ₁ ≤ Complex.arg (gToComplex ⟨a, b⟩) ∧ Complex.arg (gToComplex ⟨a, b⟩) ≤ θ₂
  have hsum_eq : (∑ z ∈ (gDisk D₁).filter IsPrimary,
      if u₀ ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
         (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
         θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂
      then (gSpin z : ℂ) else 0) =
      ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if P a b then (jacobiSym b a.natAbs : ℂ) else 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij_ne_zero (fun z _ _ => (z.re, z.im)) ?_ ?_ ?_ ?_
    · intro z _ hne
      have hcond : u₀ ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
          (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
          θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂ := by
        by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
      have hle : z.norm ≤ (D₁ : ℤ) := hcond.2.2.1.trans (by exact_mod_cast hR)
      rw [gnorm_eq] at hle
      have hre : z.re.natAbs ≤ R := Nat.le_sqrt.mpr (by
        have hsq : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = z.re ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
        exact_mod_cast (by nlinarith [sq_nonneg z.im] : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) ≤ (D₁ : ℤ)))
      have him : z.im.natAbs ≤ R := Nat.le_sqrt.mpr (by
        have hsq : ((z.im.natAbs * z.im.natAbs : ℕ) : ℤ) = z.im ^ 2 := by rw [Nat.cast_mul, ← sq, Int.natAbs_sq]
        exact_mod_cast (by nlinarith [sq_nonneg z.re] : ((z.im.natAbs * z.im.natAbs : ℕ) : ℤ) ≤ (D₁ : ℤ)))
      have hre_abs : |z.re| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hre
      have him_abs : |z.im| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast him
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hre_abs), Finset.mem_Icc.mpr (abs_le.mp him_abs)⟩
    · intro z₁ _ _ z₂ _ _ heq
      exact Zsqrtd.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · intro p _ hne
      have hpP : P p.1 p.2 := by
        by_contra hno; exact hne (ite_eq_right_iff.mpr fun h => absurd h hno)
      have ⟨hpr, hu, hL, hRz, hQa, hQb, hθ1, hθ2⟩ := hpP
      have hdisk : (⟨p.1, p.2⟩ : GaussianInt) ∈ gDisk D₁ :=
        mem_gDisk_of_norm_le (by rw [gnorm_eq]; exact hRz.trans (by exact_mod_cast hR))
      refine ⟨⟨p.1, p.2⟩, Finset.mem_filter.mpr ⟨hdisk, hpr⟩, ?_, rfl⟩
      have hcond : u₀ ∣ (⟨p.1, p.2⟩ : GaussianInt) ∧ (L_z : ℤ) ≤ (⟨p.1, p.2⟩ : GaussianInt).norm ∧
          (⟨p.1, p.2⟩ : GaussianInt).norm ≤ (R_z : ℤ) ∧ (Q : ℤ) ∣ (p.1 - a₀) ∧ (Q : ℤ) ∣ (p.2 - b₀) ∧
          θ₁ ≤ Complex.arg (gToComplex ⟨p.1, p.2⟩) ∧ Complex.arg (gToComplex ⟨p.1, p.2⟩) ≤ θ₂ := by
        refine ⟨hu, ?_, ?_, hQa, hQb, hθ1, hθ2⟩ <;> rwa [gnorm_eq]
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      intro h0
      exact hne (by rw [ite_eq_left_iff.mpr (fun h => absurd hpP h)]; exact h0)
    · intro z hz _
      have hpr : IsPrimary z := (Finset.mem_filter.mp hz).2
      have hiff : (u₀ ∣ z ∧ (L_z : ℤ) ≤ z.norm ∧ z.norm ≤ (R_z : ℤ) ∧
          (Q : ℤ) ∣ (z.re - a₀) ∧ (Q : ℤ) ∣ (z.im - b₀) ∧
          θ₁ ≤ Complex.arg (gToComplex z) ∧ Complex.arg (gToComplex z) ≤ θ₂) ↔ P z.re z.im := by
        dsimp only [P]
        have hz_eq : (⟨z.re, z.im⟩ : GaussianInt) = z := by cases z; rfl
        rw [hz_eq, gnorm_eq]
        exact ⟨fun h => ⟨hpr, h⟩, fun h => h.2⟩
      by_cases hc : P z.re z.im
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc) h),
            ite_eq_left_iff.mpr (fun h => absurd hc h)]; rfl
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc),
            ite_eq_right_iff.mpr (fun h => absurd h hc)]
  rw [hsum_eq]
  let row (a : ℤ) : ℝ :=
    ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if P a b then (jacobiSym b a.natAbs : ℝ) else 0
  have hcast : ‖∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        if P a b then (jacobiSym b a.natAbs : ℂ) else 0‖ =
      |∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), row a| := by
    have heq : (∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          if P a b then (jacobiSym b a.natAbs : ℂ) else 0) =
        ((∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), row a : ℝ) : ℂ) := by
      dsimp only [row]; push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast]
  let cong (a b : ℤ) : Prop := IsPrimary ⟨a, b⟩ ∧ u₀ ∣ (⟨a, b⟩ : GaussianInt) ∧ (Q : ℤ) ∣ (b - b₀)
  have hcong_iff : ∀ a b₁ b₂ : ℤ, cong a b₁ → (cong a b₂ ↔ (step : ℤ) ∣ (b₂ - b₁)) := fun a b₁ b₂ h1 => by
    rcases h1 with ⟨hp1, hu1, hQ1⟩
    dsimp only [cong]
    rw [dvd_sub_im_iff_of_isPrimitive hprim hu1, ← hm_Z]
    constructor
    · rintro ⟨hp2, hdm, hQ2⟩
      have hd4 : (4 : ℤ) ∣ (b₂ - b₁) := Int.dvd_of_emod_eq_zero
        (by have : (a + b₁) % 4 = 1 := hp1.2.2; have : (a + b₂) % 4 = 1 := hp2.2.2; omega)
      have hdQ : (Q : ℤ) ∣ (b₂ - b₁) := by simpa [sub_sub_sub_cancel_right] using dvd_sub hQ2 hQ1
      exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Nat.lcm_dvd (Int.natCast_dvd.mp hd4) (Int.natCast_dvd.mp hdQ))
        (Int.natCast_dvd.mp hdm))
    · intro hst
      have hd4 : (4 : ℤ) ∣ (b₂ - b₁) := dvd_trans (Int.natCast_dvd_natCast.mpr h4_dvd) hst
      have hdQ : (Q : ℤ) ∣ (b₂ - b₁) := dvd_trans (Int.natCast_dvd_natCast.mpr hQ_dvd) hst
      have hdm : (m : ℤ) ∣ (b₂ - b₁) := dvd_trans (Int.natCast_dvd_natCast.mpr hm_dvd) hst
      refine ⟨⟨hp1.1, ?_, ?_⟩, hdm, by simpa [sub_add_sub_cancel'] using dvd_add hQ1 hdQ⟩
      · have : b₁ % 2 = 0 := hp1.2.1; rcases hd4 with ⟨t, ht⟩; show b₂ % 2 = 0; omega
      · have : (a + b₁) % 4 = 1 := hp1.2.2; rcases hd4 with ⟨t, ht⟩; show (a + b₂) % 4 = 1; omega
  have hap_interval : ∀ (a lo hi : ℤ), Odd a.natAbs → 1 ≤ a.natAbs → ¬ IsSquare (spinCoprimePart step a.natAbs) →
      |∑ b ∈ (Finset.Icc lo hi).filter (cong a), (jacobiSym b a.natAbs : ℝ)| ≤
        (a.natAbs.divisors.card : ℝ) * sqrt (a.natAbs : ℝ) * (Real.log (a.natAbs : ℝ) + 1) := by
    intro a lo hi hodd ha1 hnsq
    set S := (Finset.Icc lo hi).filter (cong a)
    by_cases hne : S.Nonempty
    · set b₁ := S.min' hne
      have hb1_mem : b₁ ∈ S := Finset.min'_mem S hne
      have hb1_C := (Finset.mem_filter.mp hb1_mem).2
      set K : ℤ := (hi - b₁) / (step : ℤ)
      have hbij : ∑ b ∈ S, (jacobiSym b a.natAbs : ℝ) =
          ∑ k ∈ Finset.Icc 0 K, (jacobiSym (b₁ + (step : ℤ) * k) a.natAbs : ℝ) := by
        refine (Finset.sum_bij (fun k _ => b₁ + (step : ℤ) * k) ?_ ?_ ?_ (fun _ _ => rfl)).symm
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk0, hkK⟩
          have hst_pos : (0 : ℤ) < (step : ℤ) := by exact_mod_cast hstep_pos
          have h1 : (step : ℤ) * k ≤ (step : ℤ) * K := mul_le_mul_of_nonneg_left hkK hst_pos.le
          have hmod_nn : 0 ≤ (hi - b₁) % (step : ℤ) := Int.emod_nonneg (hi - b₁) hst_pos.ne'
          have hdiv_eq := Int.mul_ediv_add_emod (hi - b₁) (step : ℤ)
          dsimp only [K] at h1
          have hlo1 : lo ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by linarith⟩,
            (hcong_iff a b₁ (b₁ + (step : ℤ) * k) hb1_C).mpr ⟨k, by ring⟩⟩
        · intro k₁ _ k₂ _ (heq : b₁ + (step : ℤ) * k₁ = b₁ + (step : ℤ) * k₂)
          exact mul_left_cancel₀ (show (step : ℤ) ≠ 0 by exact_mod_cast (by omega : step ≠ 0)) (by linarith)
        · intro b hb
          have hb_ge : b₁ ≤ b := Finset.min'_le S b hb
          have hb_hi : b ≤ hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          rcases (hcong_iff a b₁ b hb1_C).mp (Finset.mem_filter.mp hb).2 with ⟨k, hk⟩
          have hst_pos : (0 : ℤ) < (step : ℤ) := by exact_mod_cast hstep_pos
          exact ⟨k, Finset.mem_Icc.mpr ⟨by nlinarith, (Int.le_ediv_iff_mul_le hst_pos).mpr (by linarith)⟩, by linarith⟩
      rw [hbij]; exact jacobiSym_ap_Icc_bound hodd ha1 hstep_pos hnsq b₁ 0 K
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      have : 0 ≤ Real.log (a.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
      positivity
  have hrow_nsq : ∀ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      ¬ IsSquare (spinCoprimePart step a.natAbs) →
      |row a| ≤ 2 * ((a.natAbs.divisors.card : ℝ) * sqrt (a.natAbs : ℝ) * (Real.log (a.natAbs : ℝ) + 1)) := by
    intro a _ hnsq
    by_cases hodd : Odd a.natAbs
    · have ha_ne0 : a ≠ 0 := by rintro rfl; simp at hodd
      have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha_ne0
      by_cases hQa : (Q : ℤ) ∣ (a - a₀)
      · let geom (b : ℤ) : Prop := (L_z : ℤ) ≤ a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 ≤ (R_z : ℤ) ∧
          θ₁ ≤ Complex.arg (gToComplex ⟨a, b⟩) ∧ Complex.arg (gToComplex ⟨a, b⟩) ≤ θ₂
        have hP_eq : ∀ b : ℤ, P a b ↔ geom b ∧ cong a b := fun b => by dsimp only [P, geom, cong]; tauto
        set B_pos := (Finset.Icc 0 (R : ℤ)).filter geom
        set B_neg := (Finset.Icc (-(R : ℤ)) (-1)).filter geom
        have hpos_conv : ∀ x ∈ B_pos, ∀ y ∈ B_pos, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ B_pos := by
          intro x hx y hy z hxz hzy
          rcases Finset.mem_filter.mp hx with ⟨hxI, hxL, hxR, hx1, hx2⟩
          rcases Finset.mem_filter.mp hy with ⟨hyI, hyL, hyR, hy1, hy2⟩
          rcases Finset.mem_Icc.mp hxI with ⟨hx0, _⟩; rcases Finset.mem_Icc.mp hyI with ⟨_, hyhi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx0.trans hxz, hzy.trans hyhi⟩, by nlinarith, by nlinarith, ?_, ?_⟩
          · rcases lt_or_gt_of_ne ha_ne0 with hal | hag
            · exact hy1.trans (arg_gToComplex_anti_neg_nonneg hal (hx0.trans hxz) hzy)
            · exact hx1.trans (arg_gToComplex_mono_pos hag hxz)
          · rcases lt_or_gt_of_ne ha_ne0 with hal | hag
            · exact (arg_gToComplex_anti_neg_nonneg hal hx0 hxz).trans hx2
            · exact (arg_gToComplex_mono_pos hag hzy).trans hy2
        have hneg_conv : ∀ x ∈ B_neg, ∀ y ∈ B_neg, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ B_neg := by
          intro x hx y hy z hxz hzy
          rcases Finset.mem_filter.mp hx with ⟨hxI, hxL, hxR, hx1, hx2⟩
          rcases Finset.mem_filter.mp hy with ⟨hyI, hyL, hyR, hy1, hy2⟩
          rcases Finset.mem_Icc.mp hxI with ⟨hxlo, _⟩; rcases Finset.mem_Icc.mp hyI with ⟨_, hyhi⟩
          have hz_neg : z < 0 := lt_of_le_of_lt (hzy.trans hyhi) (by norm_num)
          have hy_neg : y < 0 := lt_of_le_of_lt hyhi (by norm_num)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxlo.trans hxz, hzy.trans hyhi⟩, by nlinarith, by nlinarith, ?_, ?_⟩
          · rcases lt_or_gt_of_ne ha_ne0 with hal | hag
            · exact hy1.trans (arg_gToComplex_anti_neg_neg hal hy_neg hzy)
            · exact hx1.trans (arg_gToComplex_mono_pos hag hxz)
          · rcases lt_or_gt_of_ne ha_ne0 with hal | hag
            · exact (arg_gToComplex_anti_neg_neg hal hz_neg hxz).trans hx2
            · exact (arg_gToComplex_mono_pos hag hzy).trans hy2
        obtain ⟨lo₁, hi₁, hBpos_eq⟩ := exists_Icc_of_convex hpos_conv
        obtain ⟨lo₂, hi₂, hBneg_eq⟩ := exists_Icc_of_convex hneg_conv
        have hsplit : row a = (∑ b ∈ B_pos.filter (cong a), (jacobiSym b a.natAbs : ℝ)) +
            (∑ b ∈ B_neg.filter (cong a), (jacobiSym b a.natAbs : ℝ)) := by
          dsimp only [row]; rw [← Finset.sum_filter]
          have hdisj : Disjoint (B_pos.filter (cong a)) (B_neg.filter (cong a)) := by
            rw [Finset.disjoint_left]; intro b h1 h2
            linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1,
              (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2]
          rw [← Finset.sum_union hdisj]; congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, hP_eq, B_pos, B_neg]
          refine ⟨fun ⟨⟨hlo, hhi⟩, hg, hc⟩ => ?_, fun h => ?_⟩
          · by_cases hb0 : 0 ≤ b
            · exact Or.inl ⟨⟨⟨hb0, hhi⟩, hg⟩, hc⟩
            · exact Or.inr ⟨⟨⟨hlo, by linarith⟩, hg⟩, hc⟩
          · rcases h with ⟨⟨⟨hb0, hhi⟩, hg⟩, hc⟩ | ⟨⟨⟨hlo, hb1⟩, hg⟩, hc⟩
            · exact ⟨⟨(neg_nonpos.mpr (Nat.cast_nonneg R)).trans hb0, hhi⟩, hg, hc⟩
            · exact ⟨⟨hlo, hb1.trans (by linarith [Nat.cast_nonneg (α := ℤ) R])⟩, hg, hc⟩
        rw [hsplit, hBpos_eq, hBneg_eq]
        exact (abs_add_le _ _).trans (by linarith [hap_interval a lo₁ hi₁ hodd ha1 hnsq, hap_interval a lo₂ hi₂ hodd ha1 hnsq])
      · have hzero : row a = 0 := Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr (fun h => absurd h.2.2.2.2.1 hQa)
        rw [hzero, abs_zero]
        have : 0 ≤ Real.log (a.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
        positivity
    · have hzero : row a = 0 := Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => absurd (by
          have hre : a % 2 = 1 := h.1.1
          have h1 : (a.natAbs : ℤ) % 2 = 1 := by
            rcases le_total 0 a with h0 | h0
            · rwa [Int.natAbs_of_nonneg h0]
            · have : (a.natAbs : ℤ) = -a := by linarith [Int.ofNat_natAbs_of_nonpos h0]
              omega
          exact Nat.odd_iff.mpr (by exact_mod_cast h1)) hodd
      rw [hzero, abs_zero]
      by_cases ha0 : a = 0
      · subst ha0; norm_num
      · have : 0 ≤ Real.log (a.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr ha0)
        positivity
  have hrow_sq : ∀ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), |row a| ≤ (2 * (R : ℝ)) / (step : ℝ) + 1 := by
    intro a _
    set S := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (cong a)
    have hle_card : |row a| ≤ (S.card : ℝ) := by
      calc |row a| ≤ ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), |if P a b then (jacobiSym b a.natAbs : ℝ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), if b ∈ S then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun b hb => ?_
            by_cases hPab : P a b
            · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hb, hPab.1, hPab.2.1, hPab.2.2.2.2.2.1⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hPab h), ite_eq_left_iff.mpr (fun h => absurd hbS h)]
              rcases jacobiSym.trichotomy b a.natAbs with h | h | h <;> rw [h] <;> norm_num
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hPab), abs_zero]; split_ifs <;> norm_num
        _ = (S.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast congrArg Finset.card
              (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _)))
    refine hle_card.trans ?_
    by_cases hne : S.Nonempty
    · set b₁ := S.min' hne
      have hb1_mem := Finset.min'_mem S hne
      have hb1_C := (Finset.mem_filter.mp hb1_mem).2
      have hb1_lo : -(R : ℤ) ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).1
      set K : ℕ := (2 * R) / step
      have hcard_le : S.card ≤ K + 1 := by
        have hsub : S ⊆ (Finset.range (K + 1)).image (fun k : ℕ => b₁ + (step : ℤ) * (k : ℤ)) := by
          intro b hb
          have hb_ge : b₁ ≤ b := Finset.min'_le S b hb
          have hb_hi : b ≤ (R : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          rcases (hcong_iff a b₁ b hb1_C).mp (Finset.mem_filter.mp hb).2 with ⟨k, hk⟩
          have hst_pos : (0 : ℤ) < (step : ℤ) := by exact_mod_cast hstep_pos
          have hk0 : 0 ≤ k := by nlinarith
          have hk_nat : k.toNat ≤ K := (Nat.le_div_iff_mul_le hstep_pos).mpr (by
            have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
            have : (step : ℤ) * (k.toNat : ℤ) ≤ 2 * (R : ℤ) := by rw [hcast]; linarith
            exact_mod_cast (by linarith : (k.toNat : ℤ) * (step : ℤ) ≤ (2 * R : ℤ)))
          exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_nat),
            by rw [Int.toNat_of_nonneg hk0]; linarith⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
      have hK_le : (K : ℝ) ≤ (2 * (R : ℝ)) / (step : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hstep_pos)]; exact_mod_cast Nat.div_mul_le_self (2 * R) step
      have hcR : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  set A_all := Finset.Icc (-(R : ℤ)) (R : ℤ)
  set A_nsq := A_all.filter (fun a => ¬ IsSquare (spinCoprimePart step a.natAbs))
  set A_sq := A_all.filter (fun a => IsSquare (spinCoprimePart step a.natAbs) ∧ a ≠ 0)
  have h0_zero : row 0 = 0 := Finset.sum_eq_zero fun _ _ =>
    ite_eq_right_iff.mpr (fun h => by have := h.1.1; simp at this)
  have htri : |∑ a ∈ A_all, row a| ≤ (∑ a ∈ A_nsq, |row a|) + (∑ a ∈ A_sq, |row a|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not A_all (fun a => ¬ IsSquare (spinCoprimePart step a.natAbs))]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha0 : a = 0
    · subst ha0; rw [h0_zero, abs_zero]; split_ifs <;> norm_num
    · by_cases hsq : IsSquare (spinCoprimePart step a.natAbs) <;> simp [hsq, ha0]
  have hpart_nsq : ∑ a ∈ A_nsq, |row a| ≤ 4 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (D₁ : ℝ) + 2) ^ 2 := by
    have hle1 : ∑ a ∈ A_nsq, |row a| ≤
        ∑ a ∈ A_nsq, 2 * ((a.natAbs.divisors.card : ℝ) * sqrt (a.natAbs : ℝ) * (Real.log (a.natAbs : ℝ) + 1)) :=
      Finset.sum_le_sum fun a ha => hrow_nsq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have hle2 : ∑ a ∈ A_nsq, 2 * ((a.natAbs.divisors.card : ℝ) * sqrt (a.natAbs : ℝ) * (Real.log (a.natAbs : ℝ) + 1)) ≤
        ∑ a ∈ A_all.filter (· ≠ 0), 2 * ((a.natAbs.divisors.card : ℝ) * sqrt (R : ℝ) * (Real.log (D₁ : ℝ) + 2)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun a ha _ => ?_)).trans
        (Finset.sum_le_sum fun a ha => ?_)
      · rcases Finset.mem_filter.mp ha with ⟨haA, hnsq⟩
        exact Finset.mem_filter.mpr ⟨haA, fun h0 => by subst h0; exact hnsq ⟨1, by simp [spinCoprimePart]⟩⟩
      · have : 0 ≤ Real.log (a.natAbs : ℝ) := Real.log_nonneg (by exact_mod_cast Int.natAbs_pos.mpr (Finset.mem_filter.mp ha).2)
        positivity
      · rcases Finset.mem_filter.mp ha with ⟨haA, ha0⟩; rcases Finset.mem_Icc.mp haA with ⟨hlo, hhi⟩
        have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
        have haR : a.natAbs ≤ R := by
          have habs : |a| ≤ (R : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
          rw [← Int.natCast_natAbs] at habs; exact_mod_cast habs
        have haD : a.natAbs ≤ D₁ := haR.trans (Nat.sqrt_le_self D₁)
        have hsq : sqrt (a.natAbs : ℝ) ≤ sqrt (R : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast haR)
        have hlog : Real.log (a.natAbs : ℝ) + 1 ≤ Real.log (D₁ : ℝ) + 2 := by
          linarith [Real.log_le_log (show (0 : ℝ) < (a.natAbs : ℝ) by exact_mod_cast ha1)
            (show (a.natAbs : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast haD)]
        have hlog_nn : 0 ≤ Real.log (a.natAbs : ℝ) + 1 := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (a.natAbs : ℝ) by exact_mod_cast ha1)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)) hlog hlog_nn (by positivity)) zero_le_two
    have hsym : ∑ a ∈ A_all.filter (· ≠ 0), (a.natAbs.divisors.card : ℝ) =
        2 * ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) := by
      have hpart : A_all.filter (· ≠ 0) = Finset.Icc (1 : ℤ) (R : ℤ) ∪ Finset.Icc (-(R : ℤ)) (-1) := by
        ext a; simp only [A_all, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
        refine ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ?_, fun h => ?_⟩
        · rcases lt_or_gt_of_ne hne with hl | hg
          · exact Or.inr ⟨h1, by linarith⟩
          · exact Or.inl ⟨by linarith, h2⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨(neg_nonpos.mpr (Nat.cast_nonneg R)).trans (by linarith), h2⟩, by linarith⟩
          · exact ⟨⟨h1, h2.trans (by linarith [Nat.cast_nonneg (α := ℤ) R])⟩, by linarith⟩
      have hdisj : Disjoint (Finset.Icc (1 : ℤ) (R : ℤ)) (Finset.Icc (-(R : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]; intro a h1 h2; linarith [(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h2).2]
      rw [hpart, Finset.sum_union hdisj]
      have hpos : ∑ a ∈ Finset.Icc (1 : ℤ) (R : ℤ), (a.natAbs.divisors.card : ℝ) =
          ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) := by
        refine Finset.sum_bij (fun a _ => a.natAbs) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
          have heq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by linarith)
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (heq.symm ▸ h1 : (1 : ℤ) ≤ (a.natAbs : ℤ)),
            by exact_mod_cast (heq.symm ▸ h2 : (a.natAbs : ℤ) ≤ (R : ℤ))⟩
        · intro a₁ h1 a₂ h2 heq
          have := Int.natAbs_of_nonneg (by linarith [(Finset.mem_Icc.mp h1).1] : 0 ≤ a₁)
          have := Int.natAbs_of_nonneg (by linarith [(Finset.mem_Icc.mp h2).1] : 0 ≤ a₂)
          linarith [congrArg (Nat.cast (R := ℤ)) heq]
        · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, Int.natAbs_natCast n⟩
      have hneg : ∑ a ∈ Finset.Icc (-(R : ℤ)) (-1), (a.natAbs.divisors.card : ℝ) =
          ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) := by
        refine Finset.sum_bij (fun a _ => a.natAbs) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
          have heq : (a.natAbs : ℤ) = -a := by linarith [Int.ofNat_natAbs_of_nonpos (by linarith : a ≤ 0)]
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (by linarith : (1 : ℤ) ≤ (a.natAbs : ℤ)),
            by exact_mod_cast (by linarith : (a.natAbs : ℤ) ≤ (R : ℤ))⟩
        · intro a₁ h1 a₂ h2 heq
          have := Int.ofNat_natAbs_of_nonpos (by linarith [(Finset.mem_Icc.mp h1).2] : a₁ ≤ 0)
          have := Int.ofNat_natAbs_of_nonpos (by linarith [(Finset.mem_Icc.mp h2).2] : a₂ ≤ 0)
          linarith [congrArg (Nat.cast (R := ℤ)) heq]
        · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact ⟨-(n : ℤ), Finset.mem_Icc.mpr ⟨neg_le_neg (by exact_mod_cast h2), neg_le_neg (by exact_mod_cast h1)⟩, by simp⟩
      rw [hpos, hneg]; ring
    have hsum_tau : ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ) ≤ (R : ℝ) * (Real.log (D₁ : ℝ) + 2) := by
      refine (sum_divisors_card_Icc_le hR_pos).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      linarith [Real.log_le_log (show (0 : ℝ) < (R : ℝ) by exact_mod_cast hR_pos)
        (show (R : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast Nat.sqrt_le_self D₁)]
    have hsqR : sqrt (R : ℝ) ≤ (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by rw [← hq4_rpow]; exact Real.sqrt_le_sqrt hR_le_sq
    have hlogD_nn : 0 ≤ Real.log (D₁ : ℝ) + 2 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
    have hfac2 : ∑ a ∈ A_all.filter (· ≠ 0), 2 * ((a.natAbs.divisors.card : ℝ) * sqrt (R : ℝ) * (Real.log (D₁ : ℝ) + 2)) =
        2 * sqrt (R : ℝ) * (Real.log (D₁ : ℝ) + 2) * ∑ a ∈ A_all.filter (· ≠ 0), (a.natAbs.divisors.card : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    calc ∑ a ∈ A_nsq, |row a|
        ≤ 2 * sqrt (R : ℝ) * (Real.log (D₁ : ℝ) + 2) * (2 * ∑ n ∈ Finset.Icc 1 R, (n.divisors.card : ℝ)) := by
          rw [← hsym, ← hfac2]; exact hle1.trans hle2
      _ ≤ 4 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (D₁ : ℝ) + 2) * ((D₁ : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (D₁ : ℝ) + 2)) := by
          have hR_pow : (R : ℝ) ≤ (D₁ : ℝ) ^ ((1 : ℝ) / 2) := by rw [← hsq_rpow]; exact hR_le_sq
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqR zero_le_two) hlogD_nn
          have h2 := mul_le_mul_of_nonneg_left (hsum_tau.trans (mul_le_mul_of_nonneg_right hR_pow hlogD_nn)) zero_le_two
          have hprod := mul_le_mul h1 h2 (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hD₁_pos.le _)) hlogD_nn)
          linarith
      _ = 4 * ((D₁ : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ ((1 : ℝ) / 2)) * (Real.log (D₁ : ℝ) + 2) ^ 2 := by ring
      _ = 4 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (D₁ : ℝ) + 2) ^ 2 := by rw [h34_rpow]
  have hpart_sq : ∑ a ∈ A_sq, |row a| ≤
      16 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) + 16 * (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by
    have hcard_Asq : A_sq.card ≤ 2 * (step.divisors.card * (Nat.sqrt R + 1)) := by
      set S_nat := (Finset.Icc 1 R).filter (fun k => IsSquare (spinCoprimePart step k))
      have hsub : A_sq ⊆ S_nat.image (fun k : ℕ => (k : ℤ)) ∪ S_nat.image (fun k : ℕ => -(k : ℤ)) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haA, hsq, ha0⟩; rcases Finset.mem_Icc.mp haA with ⟨hlo, hhi⟩
        have haR : a.natAbs ≤ R := by
          have habs : |a| ≤ (R : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
          rw [← Int.natCast_natAbs] at habs; exact_mod_cast habs
        have hmem : a.natAbs ∈ S_nat := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr ha0, haR⟩, hsq⟩
        rcases lt_or_gt_of_ne ha0 with hal | hag
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.natAbs, hmem, by linarith [Int.ofNat_natAbs_of_nonpos hal.le]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.natAbs, hmem, Int.natAbs_of_nonneg hag.le⟩)
      calc A_sq.card ≤ (S_nat.image (fun k : ℕ => (k : ℤ))).card + (S_nat.image (fun k : ℕ => -(k : ℤ))).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ S_nat.card + S_nat.card := by exact add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * S_nat.card := by ring
        _ ≤ 2 * (step.divisors.card * (Nat.sqrt R + 1)) := Nat.mul_le_mul_left 2 (card_square_spinCoprimePart_le hstep_pos)
    have hdiv_le_step : (step.divisors.card : ℝ) ≤ (step : ℝ) := by
      exact_mod_cast (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hstep_pos,
         Nat.le_of_dvd hstep_pos (Nat.mem_divisors.mp hd).1⟩)).trans (by rw [Nat.card_Icc]; omega)
    have hsqR1 : ((Nat.sqrt R + 1 : ℕ) : ℝ) ≤ 2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (Nat.sqrt R : ℝ) ≤ sqrt (R : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le R
      have h2 : sqrt (R : ℝ) ≤ (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by rw [← hq4_rpow]; exact Real.sqrt_le_sqrt hR_le_sq
      have h3 : (1 : ℝ) ≤ (D₁ : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast hD₁) (by norm_num)
      push_cast; linarith
    have hst_R : (step : ℝ) ≤ 4 * (Q : ℝ) * (u₀.norm : ℝ) := by
      have h1 : (step : ℝ) ≤ ((4 * Q * m : ℕ) : ℝ) := by exact_mod_cast hstep_le
      have h2 : (m : ℝ) = (u₀.norm : ℝ) := by exact_mod_cast hm_Z
      push_cast at h1; rw [h2] at h1; exact h1
    have hR_pow : (R : ℝ) ≤ (D₁ : ℝ) ^ ((1 : ℝ) / 2) := by rw [← hsq_rpow]; exact hR_le_sq
    calc ∑ a ∈ A_sq, |row a|
        ≤ ∑ _a ∈ A_sq, ((2 * (R : ℝ)) / (step : ℝ) + 1) := Finset.sum_le_sum fun a ha => hrow_sq a (Finset.mem_filter.mp ha).1
      _ = (A_sq.card : ℝ) * ((2 * (R : ℝ)) / (step : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (step.divisors.card : ℝ) * ((Nat.sqrt R + 1 : ℕ) : ℝ)) * ((2 * (R : ℝ)) / (step : ℝ) + 1) := by
          have hst_posR : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
          have hrhs_nn : 0 ≤ (2 * (R : ℝ)) / (step : ℝ) + 1 := by
            exact add_nonneg (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg R)) hst_posR.le) zero_le_one
          refine mul_le_mul_of_nonneg_right ?_ hrhs_nn
          have h1 : (A_sq.card : ℝ) ≤ ((2 * (step.divisors.card * (Nat.sqrt R + 1)) : ℕ) : ℝ) := by exact_mod_cast hcard_Asq
          push_cast at h1 ⊢; linarith
      _ = 4 * ((step.divisors.card : ℝ) / (step : ℝ)) * (R : ℝ) * ((Nat.sqrt R + 1 : ℕ) : ℝ) +
          2 * (step.divisors.card : ℝ) * ((Nat.sqrt R + 1 : ℕ) : ℝ) := by ring
      _ ≤ 4 * 1 * (D₁ : ℝ) ^ ((1 : ℝ) / 2) * (2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) +
          2 * (4 * (Q : ℝ) * (u₀.norm : ℝ)) * (2 * (D₁ : ℝ) ^ ((1 : ℝ) / 4)) := by
          have hst_posR : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep_pos
          have hratio : (step.divisors.card : ℝ) / (step : ℝ) ≤ 1 := (div_le_one hst_posR).mpr hdiv_le_step
          have ht1_a := mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 4)) hR_pow (Nat.cast_nonneg R) (by norm_num)
          have ht1 := mul_le_mul ht1_a hsqR1 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg hD₁_pos.le _))
          have hdiv_le := hdiv_le_step.trans hst_R
          have hu_nn : (0 : ℝ) ≤ 4 * (Q : ℝ) * (u₀.norm : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg Q)) (by exact_mod_cast gnorm_nonneg u₀)
          have ht2 := mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) hsqR1 (Nat.cast_nonneg _) (mul_nonneg zero_le_two hu_nn)
          exact add_le_add ht1 ht2
      _ = 8 * ((D₁ : ℝ) ^ ((1 : ℝ) / 4) * (D₁ : ℝ) ^ ((1 : ℝ) / 2)) +
          16 * (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ 16 * (D₁ : ℝ) ^ ((3 : ℝ) / 4) + 16 * (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [h34_rpow]; linarith [Real.rpow_nonneg hD₁_pos.le ((3 : ℝ) / 4)]
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (D₁ : ℝ) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D₁ : ℝ) by exact_mod_cast hD₁)]
  have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log (D₁ : ℝ) + 2) ^ 2 := by nlinarith
  have hD34_nn : 0 ≤ (D₁ : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hD₁_pos.le _
  have hQm_nn : 0 ≤ (Q : ℝ) * (u₀.norm : ℝ) * (D₁ : ℝ) ^ ((1 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by exact_mod_cast gnorm_nonneg u₀)) (Real.rpow_nonneg hD₁_pos.le _)
  linarith [htri, hpart_nsq, hpart_sq, mul_le_mul_of_nonneg_left hlog_sq_ge1 hD34_nn]

/-! ### Section 3: Discrete Abel Summation, FI-Primary Arithmetic, and Gaussian Vaughan Identity -/

private lemma abel_sum_Icc_eq (a : ℕ → ℂ) (f : ℕ → ℝ) (R : ℕ) :
    ∑ n ∈ Finset.Icc 1 R, a n * (f n : ℂ) =
      (∑ m ∈ Finset.Icc 1 R, a m) * (f R : ℂ) +
      ∑ t ∈ Finset.Icc 1 (R - 1),
        (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ) := by
  induction R with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have ht_split :
          (∑ t ∈ Finset.Icc 1 k, (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)) =
          (∑ m ∈ Finset.Icc 1 k, a m) * (((f k - f (k + 1)) : ℝ) : ℂ) +
          ∑ t ∈ Finset.Icc 1 (k - 1), (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ) := by
        conv_lhs => rw [h2]
        exact Finset.sum_insert (by simp; omega)
      rw [hsub, h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, ht_split]
      push_cast; ring

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) {R : ℕ} (hR : 1 ≤ R) :
    ∑ t ∈ Finset.Icc 1 (R - 1), (f (t + 1) - f t) = f R - f 1 := by
  induction R with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have h2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      show ∑ t ∈ Finset.Icc 1 k, (f (t + 1) - f t) = f (k + 1) - f 1
      rw [h2, Finset.sum_insert (by simp; omega), ih hk1]; ring

lemma abel_sum_nondecreasing_bound (a : ℕ → ℂ) (f : ℕ → ℝ) {R : ℕ} (hR : 1 ≤ R)
    (hf1 : 0 ≤ f 1) (hmono : ∀ t ∈ Finset.Icc 1 (R - 1), f t ≤ f (t + 1))
    {B : ℝ} (hB : 0 ≤ B) (hS : ∀ t ∈ Finset.Icc 1 R, ‖∑ m ∈ Finset.Icc 1 t, a m‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 R, a n * (f n : ℂ)‖ ≤ 2 * B * f R := by
  have hfR_ge : f 1 ≤ f R := by
    have htel := sum_Icc_sub_succ f hR
    have hnn : 0 ≤ ∑ t ∈ Finset.Icc 1 (R - 1), (f (t + 1) - f t) :=
      Finset.sum_nonneg fun t ht => sub_nonneg.mpr (hmono t ht)
    linarith
  have hfR_nn : 0 ≤ f R := hf1.trans hfR_ge
  rw [abel_sum_Icc_eq]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(∑ m ∈ Finset.Icc 1 R, a m) * (f R : ℂ)‖ ≤ B * f R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfR_nn]
    exact mul_le_mul_of_nonneg_right (hS R (Finset.mem_Icc.mpr ⟨hR, le_rfl⟩)) hfR_nn
  have h2 : ‖∑ t ∈ Finset.Icc 1 (R - 1), (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖ ≤
      B * (f R - f 1) := by
    calc ‖∑ t ∈ Finset.Icc 1 (R - 1), (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖
        ≤ ∑ t ∈ Finset.Icc 1 (R - 1), ‖(∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 (R - 1), B * (f (t + 1) - f t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show |f t - f (t + 1)| = f (t + 1) - f t from by
                rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hmono t ht))]
          rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
          exact mul_le_mul_of_nonneg_right (hS t (Finset.mem_Icc.mpr ⟨ht1, ht2.trans (Nat.sub_le R 1)⟩))
            (sub_nonneg.mpr (hmono t ht))
      _ = B * ∑ t ∈ Finset.Icc 1 (R - 1), (f (t + 1) - f t) := (Finset.mul_sum _ _ _).symm
      _ = B * (f R - f 1) := by rw [sum_Icc_sub_succ f hR]
  nlinarith

lemma abel_sum_nonincreasing_bound (a : ℕ → ℂ) (f : ℕ → ℝ) {R : ℕ} (hR : 1 ≤ R)
    (hfR : 0 ≤ f R) (hanti : ∀ t ∈ Finset.Icc 1 (R - 1), f (t + 1) ≤ f t)
    {B : ℝ} (_hB : 0 ≤ B) (hS : ∀ t ∈ Finset.Icc 1 R, ‖∑ m ∈ Finset.Icc 1 t, a m‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 R, a n * (f n : ℂ)‖ ≤ B * f 1 := by
  rw [abel_sum_Icc_eq]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(∑ m ∈ Finset.Icc 1 R, a m) * (f R : ℂ)‖ ≤ B * f R := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfR]
    exact mul_le_mul_of_nonneg_right (hS R (Finset.mem_Icc.mpr ⟨hR, le_rfl⟩)) hfR
  have h2 : ‖∑ t ∈ Finset.Icc 1 (R - 1), (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖ ≤
      B * (f 1 - f R) := by
    calc ‖∑ t ∈ Finset.Icc 1 (R - 1), (∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖
        ≤ ∑ t ∈ Finset.Icc 1 (R - 1), ‖(∑ m ∈ Finset.Icc 1 t, a m) * (((f t - f (t + 1)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 (R - 1), B * (f t - f (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr (hanti t ht))]
          rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
          exact mul_le_mul_of_nonneg_right (hS t (Finset.mem_Icc.mpr ⟨ht1, ht2.trans (Nat.sub_le R 1)⟩))
            (sub_nonneg.mpr (hanti t ht))
      _ = B * (- ∑ t ∈ Finset.Icc 1 (R - 1), (f (t + 1) - f t)) := by
          rw [← Finset.sum_neg_distrib, ← Finset.mul_sum]
          refine congrArg (B * ·) (Finset.sum_congr rfl fun _ _ => by ring)
      _ = B * (f 1 - f R) := by rw [sum_Icc_sub_succ f hR]; ring
  linarith

/-- FI-congruence-primary divisors of an FI-primary Gaussian integer `z`. -/
noncomputable def fiDivisors (z : GaussianInt) : Finset GaussianInt :=
  (gDisk z.norm.toNat).filter (fun d => IsPrimary d ∧ d ∣ z)

/-- FI-primary Mobius function (transported from `GaussianChen.gMu`). -/
noncomputable def fiMu (z : GaussianInt) : ℤ := gMu (primary z)

/-- FI-primary von Mangoldt function (transported from `GaussianChen.gLambda`). -/
noncomputable def fiLambda (z : GaussianInt) : ℝ := gLambda (primary z)

private lemma isPrimary_one_FI : IsPrimary (1 : GaussianInt) :=
  ⟨by decide, by decide, by decide⟩

lemma mem_fiDivisors_iff {z d : GaussianInt} (hz : IsPrimary z) :
    d ∈ fiDivisors z ↔ IsPrimary d ∧ d ∣ z := by
  unfold fiDivisors
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ⟨hdp, hdz⟩ => ⟨?_, hdp, hdz⟩⟩
  have hz_ne : z ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hz)
  have hle_gn : gnorm d ≤ gnorm z := GaussianChen.gnorm_le_of_dvd hz_ne hdz
  have hle_Z : d.norm ≤ (z.norm.toNat : ℤ) := by
    rw [← GaussianChen.gnorm_coe_int d, Int.toNat_of_nonneg (gnorm_nonneg z),
        ← GaussianChen.gnorm_coe_int z]
    exact_mod_cast hle_gn
  exact mem_gDisk_of_norm_le hle_Z

lemma cofactor_mem_fiDivisors {z d : GaussianInt} (hz : IsPrimary z) (hd : d ∈ fiDivisors z) :
    d * (z / d) = z ∧ z / d ∈ fiDivisors z ∧ z / (z / d) = d := by
  rcases (mem_fiDivisors_iff hz).mp hd with ⟨hdp, hdz⟩
  have hd_ne : d ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hdp)
  have hmul : d * (z / d) = z := EuclideanDomain.mul_div_cancel' hd_ne hdz
  have hqp : IsPrimary (z / d) := isPrimary_of_mul_right hdp (hmul.symm ▸ hz)
  have hq_ne : z / d ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hqp)
  have hqdvd : z / d ∣ z := ⟨d, by rw [mul_comm, hmul]⟩
  have hmul2 : (z / d) * (z / (z / d)) = z := EuclideanDomain.mul_div_cancel' hq_ne hqdvd
  have hinv : z / (z / d) = d := mul_left_cancel₀ hq_ne (by rw [hmul2, mul_comm, hmul])
  exact ⟨hmul, (mem_fiDivisors_iff hz).mpr ⟨hqp, hqdvd⟩, hinv⟩

lemma sum_fiDivisors_eq_sum_gDivisors {α : Type*} [AddCommMonoid α]
    {z : GaussianInt} (hz : IsPrimary z) (F : GaussianInt → α) :
    ∑ d ∈ fiDivisors z, F (primary d) = ∑ a ∈ gDivisors z, F a := by
  have hz_odd : Odd z.norm := odd_norm_of_isPrimary hz
  have hz_ne : z ≠ 0 := ne_zero_of_odd_norm hz_odd
  refine Finset.sum_bij (fun d _ => primary d) ?_ ?_ ?_ ?_
  · intro d hd
    rcases (mem_fiDivisors_iff hz).mp hd with ⟨hdp, hdz⟩
    have hd_ne : d ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hdp)
    have hsp := primary_assoc_spec hd_ne
    exact GaussianChen.mem_gDivisors.mpr ⟨hz_ne, hsp.2.1, hsp.1.dvd_iff_dvd_left.mp hdz⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1p := ((mem_fiDivisors_iff hz).mp hd₁).1
    have h2p := ((mem_fiDivisors_iff hz).mp hd₂).1
    exact eq_of_associated_primary h1p h2p (GaussianChen.associated_iff_primary_eq.mpr heq)
  · intro a ha
    rcases GaussianChen.mem_gDivisors.mp ha with ⟨_, hap, haz⟩
    have ha_odd : Odd a.norm := by
      rcases haz with ⟨q, rfl⟩
      rw [Zsqrtd.norm_mul] at hz_odd
      exact (Int.odd_mul.mp hz_odd).1
    obtain ⟨d, ⟨hassoc, hdp⟩, _⟩ := exists_unique_primary_assoc_v ha_odd
    have hdz : d ∣ z := hassoc.dvd_iff_dvd_left.mp haz
    refine ⟨d, (mem_fiDivisors_iff hz).mpr ⟨hdp, hdz⟩, ?_⟩
    exact (GaussianChen.associated_iff_primary_eq.mp hassoc.symm).trans
      (GaussianChen.primary_eq_self hap)
  · intro _ _; rfl

lemma sum_fiDivisors_fiMu {z : GaussianInt} (hz : IsPrimary z) :
    ∑ d ∈ fiDivisors z, fiMu d = if z = 1 then 1 else 0 := by
  have hz_ne : z ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hz)
  unfold fiMu
  rw [sum_fiDivisors_eq_sum_gDivisors hz gMu, GaussianChen.sum_gDivisors_gMu hz_ne]
  have hu_iff : IsUnit z ↔ z = 1 := by
    refine ⟨fun hu => ?_, fun h1 => h1 ▸ isUnit_one⟩
    have hassoc : Associated z 1 := ⟨hu.unit⁻¹, by simp⟩
    exact eq_of_associated_primary hz isPrimary_one_FI hassoc
  exact if_congr hu_iff rfl rfl

lemma sum_fiDivisors_fiLambda {z : GaussianInt} (hz : IsPrimary z) :
    ∑ d ∈ fiDivisors z, fiLambda d = Real.log (z.norm : ℝ) := by
  have hz_ne : z ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hz)
  unfold fiLambda
  rw [sum_fiDivisors_eq_sum_gDivisors hz gLambda, GaussianChen.sum_gDivisors_gLambda hz_ne]
  congr 1
  exact_mod_cast GaussianChen.gnorm_coe_int z

lemma abs_fiMu_le (z : GaussianInt) : |(fiMu z : ℝ)| ≤ 1 := by
  unfold fiMu GaussianChen.gMu
  split_ifs
  · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
  · norm_num

lemma fiLambda_nonneg (z : GaussianInt) : 0 ≤ fiLambda z :=
  GaussianChen.gLambda_nonneg (primary z)

/-- Vaughan Type I_2 coefficient on FI-primary Gaussian integers. -/
noncomputable def fiVaughanA (U_V V_V : ℕ) (u : GaussianInt) : ℝ :=
  ∑ a ∈ (fiDivisors u).filter (fun a => a.norm ≤ (U_V : ℤ) ∧ (u / a).norm ≤ (V_V : ℤ)),
    (fiMu a : ℝ) * fiLambda (u / a)

/-- Vaughan Type II coefficient on FI-primary Gaussian integers. -/
noncomputable def fiVaughanC (V_V : ℕ) (u : GaussianInt) : ℝ :=
  ∑ b ∈ (fiDivisors u).filter (fun b => (V_V : ℤ) < b.norm), fiLambda b

lemma abs_fiVaughanA_le {U_V V_V : ℕ} {u : GaussianInt} (hu : IsPrimary u) :
    |fiVaughanA U_V V_V u| ≤ Real.log (u.norm : ℝ) := by
  unfold fiVaughanA
  calc |∑ a ∈ (fiDivisors u).filter (fun a => a.norm ≤ (U_V : ℤ) ∧ (u / a).norm ≤ (V_V : ℤ)),
          (fiMu a : ℝ) * fiLambda (u / a)|
      ≤ ∑ a ∈ (fiDivisors u).filter (fun a => a.norm ≤ (U_V : ℤ) ∧ (u / a).norm ≤ (V_V : ℤ)),
          |(fiMu a : ℝ) * fiLambda (u / a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ fiDivisors u, fiLambda (u / a) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (fiLambda_nonneg _)]
        exact (mul_le_mul_of_nonneg_right (abs_fiMu_le a) (fiLambda_nonneg _)).trans_eq (one_mul _)
    _ = ∑ b ∈ fiDivisors u, fiLambda b := by
        refine Finset.sum_bij (fun a _ => u / a) ?_ ?_ ?_ ?_
        · intro a ha; exact (cofactor_mem_fiDivisors hu ha).2.1
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (cofactor_mem_fiDivisors hu ha₁).2.2
          have h2 := (cofactor_mem_fiDivisors hu ha₂).2.2
          rw [← h1, ← h2, heq]
        · intro b hb
          exact ⟨u / b, (cofactor_mem_fiDivisors hu hb).2.1, (cofactor_mem_fiDivisors hu hb).2.2⟩
        · intro _ _; rfl
    _ = Real.log (u.norm : ℝ) := sum_fiDivisors_fiLambda hu

lemma fiVaughanC_nonneg (V_V : ℕ) (u : GaussianInt) : 0 ≤ fiVaughanC V_V u :=
  Finset.sum_nonneg fun _ _ => fiLambda_nonneg _

lemma fiVaughanC_le {V_V : ℕ} {u : GaussianInt} (hu : IsPrimary u) :
    fiVaughanC V_V u ≤ Real.log (u.norm : ℝ) := by
  unfold fiVaughanC
  calc ∑ b ∈ (fiDivisors u).filter (fun b => (V_V : ℤ) < b.norm), fiLambda b
      ≤ ∑ b ∈ fiDivisors u, fiLambda b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => fiLambda_nonneg _)
    _ = Real.log (u.norm : ℝ) := sum_fiDivisors_fiLambda hu

/-- **FI-Primary Gaussian Vaughan Identity**: for every FI-primary `w` with `(V_V : ℤ) < w.norm`,
`fiLambda w` decomposes exactly into Type I_1, Type I_2, and Type II divisor sums. -/
theorem fi_vaughan_identity {U_V V_V : ℕ} {w : GaussianInt}
    (hw : IsPrimary w) (hwV : (V_V : ℤ) < w.norm) :
    fiLambda w =
      (∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ (U_V : ℤ)),
        (fiMu u : ℝ) * Real.log ((w / u).norm : ℝ)) -
      (∑ u ∈ (fiDivisors w).filter (fun u => u.norm ≤ ((U_V * V_V : ℕ) : ℤ)),
        fiVaughanA U_V V_V u) +
      (∑ u ∈ (fiDivisors w).filter (fun u => (V_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
        fiVaughanC V_V u * (fiMu (w / u) : ℝ)) := by
  set D := fiDivisors w
  set T := (D ×ˢ D).filter (fun p => p.1 * p.2 ∣ w)
  let g (p : GaussianInt × GaussianInt) : ℝ := (fiMu p.1 : ℝ) * fiLambda p.2
  have hmul_dvd_iff : ∀ a ∈ D, ∀ b : GaussianInt,
      (b ∈ D ∧ a * b ∣ w) ↔ b ∈ fiDivisors (w / a) := fun a ha b => by
    have hcof := cofactor_mem_fiDivisors hw ha
    have hap : IsPrimary a := ((mem_fiDivisors_iff hw).mp ha).1
    have ha_ne : a ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hap)
    have hqp : IsPrimary (w / a) := ((mem_fiDivisors_iff hw).mp hcof.2.1).1
    rw [mem_fiDivisors_iff hw, mem_fiDivisors_iff hqp]
    constructor
    · rintro ⟨⟨hbp, _⟩, ⟨c, hc⟩⟩
      refine ⟨hbp, c, mul_left_cancel₀ ha_ne ?_⟩
      rw [← mul_assoc, ← hc, hcof.1]
    · rintro ⟨hbp, ⟨c, hc⟩⟩
      have hab : a * b ∣ w := ⟨c, by rw [← hcof.1, hc, mul_assoc]⟩
      exact ⟨⟨hbp, dvd_trans (dvd_mul_left b a) hab⟩, hab⟩
  have hmul_dvd_iff_right : ∀ b ∈ D, ∀ a : GaussianInt,
      (a ∈ D ∧ a * b ∣ w) ↔ a ∈ fiDivisors (w / b) := fun b hb a => by
    rw [mul_comm]; exact hmul_dvd_iff b hb a
  have htot : ∑ p ∈ T, g p = fiLambda w := by
    have h1 : ∑ p ∈ T, g p =
        ∑ b ∈ D, fiLambda b * ∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ) := by
      dsimp only [T, g]
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfeq : D.filter (fun a => a * b ∣ w) = fiDivisors (w / b) := by
        ext a; simp only [Finset.mem_filter]; exact hmul_dvd_iff_right b hb a
      rw [hfeq]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [h1]
    have hsingle : ∀ b ∈ D,
        fiLambda b * (∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ)) =
          if b = w then fiLambda w else 0 := fun b hb => by
      have hcof := cofactor_mem_fiDivisors hw hb
      have hqp : IsPrimary (w / b) := ((mem_fiDivisors_iff hw).mp hcof.2.1).1
      have hmu : ∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ) = if w / b = 1 then 1 else 0 := by
        have := congrArg (Int.cast (R := ℝ)) (sum_fiDivisors_fiMu hqp)
        push_cast at this; simpa using this
      rw [hmu]
      have hbw_iff : w / b = 1 ↔ b = w :=
        ⟨fun h => by have hmul := hcof.1; rw [h, mul_one] at hmul; exact hmul,
         fun h => by
           have hmul := hcof.1
           rw [h] at hmul ⊢
           exact mul_left_cancel₀ (ne_zero_of_odd_norm (odd_norm_of_isPrimary hw))
             (hmul.trans (mul_one w).symm)⟩
      by_cases hbw : b = w
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hbw_iff.mpr hbw) h),
            ite_eq_left_iff.mpr (fun h => absurd hbw h), hbw, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hbw_iff.mp h) hbw),
            ite_eq_right_iff.mpr (fun h => absurd h hbw), mul_zero]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' D w]
    have hwD : w ∈ D := (mem_fiDivisors_iff hw).mpr ⟨hw, dvd_refl w⟩
    exact ite_eq_left_iff.mpr (fun h => absurd hwD h)
  set T₁ := T.filter (fun p => p.1.norm ≤ (U_V : ℤ))
  set T₂ := T.filter (fun p => (U_V : ℤ) < p.1.norm ∧ (V_V : ℤ) < p.2.norm)
  set T₃ := T.filter (fun p => (U_V : ℤ) < p.1.norm ∧ p.2.norm ≤ (V_V : ℤ))
  have hpart : ∑ p ∈ T, g p = (∑ p ∈ T₁, g p) + (∑ p ∈ T₂, g p) + (∑ p ∈ T₃, g p) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun p => p.1.norm ≤ (U_V : ℤ))]
    have hnot1 : T.filter (fun p => ¬ p.1.norm ≤ (U_V : ℤ)) =
        T.filter (fun p => (U_V : ℤ) < p.1.norm) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [hnot1]
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (T.filter (fun p => (U_V : ℤ) < p.1.norm)) (fun p => (V_V : ℤ) < p.2.norm) g).symm
    have h2eq : (T.filter (fun p => (U_V : ℤ) < p.1.norm)).filter (fun p => (V_V : ℤ) < p.2.norm) = T₂ := by
      ext p; simp only [T₂, Finset.mem_filter]; tauto
    have h3eq : (T.filter (fun p => (U_V : ℤ) < p.1.norm)).filter (fun p => ¬ (V_V : ℤ) < p.2.norm) = T₃ := by
      ext p; simp only [T₃, Finset.mem_filter, not_lt]; tauto
    rw [hsplit2, h2eq, h3eq, add_assoc]
  have hS1 : ∑ p ∈ T₁, g p =
      ∑ u ∈ D.filter (fun u => u.norm ≤ (U_V : ℤ)),
        (fiMu u : ℝ) * Real.log ((w / u).norm : ℝ) := by
    have hrew : T₁ = ((D.filter (fun u => u.norm ≤ (U_V : ℤ))) ×ˢ D).filter (fun p => p.1 * p.2 ∣ w) := by
      ext p; simp only [T₁, T, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hrew, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haD : a ∈ D := (Finset.mem_filter.mp ha).1
    have hqp : IsPrimary (w / a) := ((mem_fiDivisors_iff hw).mp (cofactor_mem_fiDivisors hw haD).2.1).1
    rw [← Finset.sum_filter]
    have hfeq : D.filter (fun b => a * b ∣ w) = fiDivisors (w / a) := by
      ext b; simp only [Finset.mem_filter]; exact hmul_dvd_iff a haD b
    rw [hfeq]
    dsimp only [g]
    rw [← Finset.mul_sum, sum_fiDivisors_fiLambda hqp]
  have hS2 : ∑ p ∈ T₂, g p =
      ∑ u ∈ D.filter (fun u => (V_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
        fiVaughanC V_V u * (fiMu (w / u) : ℝ) := by
    have h1 : ∑ p ∈ T₂, g p =
        ∑ a ∈ D.filter (fun a => (U_V : ℤ) < a.norm),
          (fiMu a : ℝ) * fiVaughanC V_V (w / a) := by
      have hrew : T₂ = ((D.filter (fun a => (U_V : ℤ) < a.norm)) ×ˢ
          (D.filter (fun b => (V_V : ℤ) < b.norm))).filter (fun p => p.1 * p.2 ∣ w) := by
        ext p; simp only [T₂, T, Finset.mem_filter, Finset.mem_product]; tauto
      rw [hrew, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haD : a ∈ D := (Finset.mem_filter.mp ha).1
      rw [← Finset.sum_filter]
      have hfeq : (D.filter (fun b => (V_V : ℤ) < b.norm)).filter (fun b => a * b ∣ w) =
          (fiDivisors (w / a)).filter (fun b => (V_V : ℤ) < b.norm) := by
        ext b; simp only [Finset.mem_filter]
        have := hmul_dvd_iff a haD b
        tauto
      rw [hfeq]; dsimp only [g]; rw [← Finset.mul_sum]; rfl
    rw [h1]
    have hbij : ∑ a ∈ D.filter (fun a => (U_V : ℤ) < a.norm ∧ (V_V : ℤ) < (w / a).norm),
          (fiMu a : ℝ) * fiVaughanC V_V (w / a) =
        ∑ u ∈ D.filter (fun u => (V_V : ℤ) < u.norm ∧ (U_V : ℤ) < (w / u).norm),
          fiVaughanC V_V u * (fiMu (w / u) : ℝ) := by
      refine Finset.sum_bij (fun a _ => w / a) ?_ ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haD, haU, hqV⟩
        have hcof := cofactor_mem_fiDivisors hw haD
        refine Finset.mem_filter.mpr ⟨hcof.2.1, hqV, ?_⟩
        rwa [hcof.2.2]
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1' := (cofactor_mem_fiDivisors hw (Finset.mem_filter.mp ha₁).1).2.2
        have h2' := (cofactor_mem_fiDivisors hw (Finset.mem_filter.mp ha₂).1).2.2
        rw [← h1', ← h2', heq]
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huD, huV, hqU⟩
        have hcof := cofactor_mem_fiDivisors hw huD
        refine ⟨w / u, Finset.mem_filter.mpr ⟨hcof.2.1, hqU, ?_⟩, hcof.2.2⟩
        rwa [hcof.2.2]
      · intro a ha
        rw [(cofactor_mem_fiDivisors hw (Finset.mem_filter.mp ha).1).2.2, mul_comm]
    rw [← hbij]
    refine (Finset.sum_subset (fun a ha => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩) (fun a ha hnot => ?_)).symm
    rcases Finset.mem_filter.mp ha with ⟨haD, haU⟩
    have hleV : (w / a).norm ≤ (V_V : ℤ) := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_filter.mpr ⟨haD, haU, hgt⟩)
    have hC0 : fiVaughanC V_V (w / a) = 0 := by
      unfold fiVaughanC
      refine Finset.sum_eq_zero fun b hb => ?_
      rcases Finset.mem_filter.mp hb with ⟨hbD, hbV⟩
      have hqp : IsPrimary (w / a) := ((mem_fiDivisors_iff hw).mp (cofactor_mem_fiDivisors hw haD).2.1).1
      have hqa_ne : w / a ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hqp)
      have hble : gnorm b ≤ gnorm (w / a) :=
        GaussianChen.gnorm_le_of_dvd hqa_ne ((mem_fiDivisors_iff hqp).mp hbD).2
      have hbleZ : b.norm ≤ (w / a).norm := by
        rw [← GaussianChen.gnorm_coe_int b, ← GaussianChen.gnorm_coe_int (w / a)]
        exact_mod_cast hble
      linarith
    rw [hC0, mul_zero]
  have hS3 : ∑ p ∈ T₃, g p =
      - ∑ u ∈ D.filter (fun u => u.norm ≤ ((U_V * V_V : ℕ) : ℤ)), fiVaughanA U_V V_V u := by
    set T_leV := T.filter (fun p => p.2.norm ≤ (V_V : ℤ))
    set T₄ := T.filter (fun p => p.1.norm ≤ (U_V : ℤ) ∧ p.2.norm ≤ (V_V : ℤ))
    have hleV_zero : ∑ p ∈ T_leV, g p = 0 := by
      have hrew : T_leV = (D ×ˢ (D.filter (fun b => b.norm ≤ (V_V : ℤ)))).filter
          (fun p => p.1 * p.2 ∣ w) := by
        ext p; simp only [T_leV, T, Finset.mem_filter, Finset.mem_product]; tauto
      rw [hrew, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_eq_zero fun b hb => ?_
      rcases Finset.mem_filter.mp hb with ⟨hbD, hbV⟩
      rw [← Finset.sum_filter]
      have hfeq : D.filter (fun a => a * b ∣ w) = fiDivisors (w / b) := by
        ext a; simp only [Finset.mem_filter]; exact hmul_dvd_iff_right b hbD a
      rw [hfeq]; dsimp only [g]
      have hpull : ∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ) * fiLambda b =
          fiLambda b * ∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hpull]
      have hcof := cofactor_mem_fiDivisors hw hbD
      have hqp : IsPrimary (w / b) := ((mem_fiDivisors_iff hw).mp hcof.2.1).1
      have hne1 : w / b ≠ 1 := fun h1 => by
        have hbw : b = w := by have := hcof.1; rw [h1, mul_one] at this; exact this
        rw [hbw] at hbV; linarith
      have hmu0 : ∑ a ∈ fiDivisors (w / b), (fiMu a : ℝ) = 0 := by
        have := congrArg (Int.cast (R := ℝ)) (sum_fiDivisors_fiMu hqp)
        push_cast at this; simpa [hne1] using this
      rw [hmu0, mul_zero]
    have hsplitV : ∑ p ∈ T_leV, g p = (∑ p ∈ T₄, g p) + (∑ p ∈ T₃, g p) := by
      rw [← Finset.sum_filter_add_sum_filter_not T_leV (fun p => p.1.norm ≤ (U_V : ℤ))]
      have h4eq : T_leV.filter (fun p => p.1.norm ≤ (U_V : ℤ)) = T₄ := by
        ext p; simp only [T_leV, T₄, Finset.mem_filter]; tauto
      have h3eq : T_leV.filter (fun p => ¬ p.1.norm ≤ (U_V : ℤ)) = T₃ := by
        ext p; simp only [T_leV, T₃, Finset.mem_filter, not_le]; tauto
      rw [h4eq, h3eq]
    have hT4_eq : ∑ p ∈ T₄, g p =
        ∑ u ∈ D.filter (fun u => u.norm ≤ ((U_V * V_V : ℕ) : ℤ)), fiVaughanA U_V V_V u := by
      set USet := D.filter (fun u => u.norm ≤ ((U_V * V_V : ℕ) : ℤ))
      have hmaps : ∀ p ∈ T₄, p.1 * p.2 ∈ USet := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpT, haU, hbV⟩
        rcases Finset.mem_filter.mp hpT with ⟨hpD, hab_dvd⟩
        have hap : IsPrimary p.1 := ((mem_fiDivisors_iff hw).mp (Finset.mem_product.mp hpD).1).1
        have hbp : IsPrimary p.2 := ((mem_fiDivisors_iff hw).mp (Finset.mem_product.mp hpD).2).1
        refine Finset.mem_filter.mpr ⟨(mem_fiDivisors_iff hw).mpr ⟨isPrimary_mul hap hbp, hab_dvd⟩, ?_⟩
        rw [Zsqrtd.norm_mul]; push_cast
        exact mul_le_mul haU hbV (gnorm_nonneg p.2) (Nat.cast_nonneg U_V)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun u hu => ?_
      have huD : u ∈ D := (Finset.mem_filter.mp hu).1
      have hup : IsPrimary u := ((mem_fiDivisors_iff hw).mp huD).1
      have hu_dvd : u ∣ w := ((mem_fiDivisors_iff hw).mp huD).2
      unfold fiVaughanA
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp4, hmul_eq⟩
        rcases Finset.mem_filter.mp hp4 with ⟨hpT, haU, hbV⟩
        have hap : IsPrimary p.1 :=
          ((mem_fiDivisors_iff hw).mp (Finset.mem_product.mp (Finset.mem_filter.mp hpT).1).1).1
        have ha_ne : p.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hap)
        have ha_u : p.1 ∈ fiDivisors u := (mem_fiDivisors_iff hup).mpr ⟨hap, ⟨p.2, hmul_eq.symm⟩⟩
        have hdiv_eq : u / p.1 = p.2 :=
          mul_left_cancel₀ ha_ne (by rw [(cofactor_mem_fiDivisors hup ha_u).1, ← hmul_eq])
        exact Finset.mem_filter.mpr ⟨ha_u, haU, hdiv_eq ▸ hbV⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hm1 := (Finset.mem_filter.mp hp₁).2
        have hm2 := (Finset.mem_filter.mp hp₂).2
        have hap : IsPrimary p₁.1 :=
          ((mem_fiDivisors_iff hw).mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).1).1).1
        have ha_ne : p₁.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hap)
        have heq2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha_ne (by rw [hm1, ← hm2, heq])
        exact Prod.ext heq heq2
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha_u, haU, hqV⟩
        have hap : IsPrimary a := ((mem_fiDivisors_iff hup).mp ha_u).1
        have hcof_u := cofactor_mem_fiDivisors hup ha_u
        have hqp : IsPrimary (u / a) := ((mem_fiDivisors_iff hup).mp hcof_u.2.1).1
        have haD : a ∈ D := (mem_fiDivisors_iff hw).mpr ⟨hap, dvd_trans ((mem_fiDivisors_iff hup).mp ha_u).2 hu_dvd⟩
        have hqD : u / a ∈ D := (mem_fiDivisors_iff hw).mpr ⟨hqp, dvd_trans ((mem_fiDivisors_iff hup).mp hcof_u.2.1).2 hu_dvd⟩
        have hpT : (a, u / a) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haD, hqD⟩, hcof_u.1.symm ▸ hu_dvd⟩
        exact ⟨(a, u / a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, haU, hqV⟩, hcof_u.1⟩, rfl⟩
      · intro p hp
        have hm := (Finset.mem_filter.mp hp).2
        have hap : IsPrimary p.1 :=
          ((mem_fiDivisors_iff hw).mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1).1).1
        have ha_ne : p.1 ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hap)
        have ha_u : p.1 ∈ fiDivisors u := (mem_fiDivisors_iff hup).mpr ⟨hap, ⟨p.2, hm.symm⟩⟩
        have hdiv_eq : u / p.1 = p.2 :=
          mul_left_cancel₀ ha_ne (by rw [(cofactor_mem_fiDivisors hup ha_u).1, ← hm])
        dsimp only [g]; rw [hdiv_eq]
    linarith
  linarith

private lemma prime_of_gnorm_prime_FI {w : GaussianInt} (hp : (gnorm w).Prime) : Prime w :=
  GaussianChen.prime_of_natPrime_gnorm hp

private lemma gnorm_prime_of_prime_isPrimitive {w : GaussianInt}
    (hw_prime : Prime w) (hprim : IsPrimitive w) : (gnorm w).Prime := by
  have hge2 : 2 ≤ gnorm w := GaussianChen.gnorm_prime_ge_two hw_prime
  set q : ℕ := (gnorm w).minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_gn : q ∣ gnorm w := Nat.minFac_dvd (gnorm w)
  have hnot_cop : ¬ IsCoprime w (q : GaussianInt) := by
    intro hcop
    have hcop_star : IsCoprime (star w) (q : GaussianInt) := by
      rcases hcop with ⟨a, b, hab⟩
      refine ⟨star a, star b, ?_⟩
      have hst := congrArg star hab
      have hq_star : star (q : GaussianInt) = (q : GaussianInt) := by
        ext <;> simp
      simpa [hq_star] using hst
    rcases hcop.mul_left hcop_star with ⟨c, d, hcd⟩
    have hw_star : w * star w = ⟨w.norm, 0⟩ := by
      ext
      · rw [gmul_re, gnorm_eq]; change w.re * w.re - w.im * (-w.im) = w.re ^ 2 + w.im ^ 2; ring
      · rw [gmul_im]; change w.re * (-w.im) + w.im * w.re = 0; ring
    have hre := congrArg Zsqrtd.re hcd
    rw [hw_star] at hre
    have hre_eq : c.re * w.norm + d.re * (q : ℤ) = 1 := by
      have h1 : (c * ⟨w.norm, 0⟩ + d * (q : GaussianInt)).re = c.re * w.norm + d.re * (q : ℤ) := by
        simp
      have h2 : (1 : GaussianInt).re = 1 := rfl
      linarith
    have hq_dvd_norm : (q : ℤ) ∣ w.norm := by
      rw [← GaussianChen.gnorm_coe_int]
      exact Int.natCast_dvd_natCast.mpr hq_dvd_gn
    have hq_dvd_1 : (q : ℤ) ∣ 1 := by
      rw [← hre_eq]
      exact dvd_add (dvd_mul_of_dvd_right hq_dvd_norm c.re) (dvd_mul_left (q : ℤ) d.re)
    exact hqp.not_dvd_one (Int.natCast_dvd_natCast.mp hq_dvd_1)
  have hw_dvd_q : w ∣ (q : GaussianInt) := by
    by_contra hnd
    exact hnot_cop (hw_prime.irreducible.coprime_iff_not_dvd.mpr hnd)
  have hgn_dvd : gnorm w ∣ q ^ 2 := by
    rw [← GaussianChen.gnorm_natCast q]
    exact GaussianChen.gnorm_dvd_of_dvd hw_dvd_q
  rcases (Nat.dvd_prime_pow hqp).mp hgn_dvd with ⟨j, hj_le, hj_eq⟩
  have hj_cases : j = 1 ∨ j = 2 := by
    by_cases hj0 : j = 0
    · subst hj0; simp at hj_eq; omega
    · omega
  rcases hj_cases with rfl | rfl
  · rw [pow_one] at hj_eq; rwa [hj_eq]
  · exfalso
    rcases hw_dvd_q with ⟨u, hu⟩
    have hgnu : gnorm u = 1 := by
      have hm := congrArg gnorm hu
      rw [GaussianChen.gnorm_natCast, GaussianChen.gnorm_mul, hj_eq] at hm
      have hq2_pos : 0 < q ^ 2 := pow_pos hqp.pos 2
      nlinarith
    rcases (GaussianChen.isUnit_iff_gnorm_eq_one u).mpr hgnu with ⟨v, rfl⟩
    have hw_eq : w = (q : GaussianInt) * ((v⁻¹ : GaussianIntˣ) : GaussianInt) := by
      have h1 : w * (v : GaussianInt) * ((v⁻¹ : GaussianIntˣ) : GaussianInt) =
          (q : GaussianInt) * ((v⁻¹ : GaussianIntˣ) : GaussianInt) := by rw [← hu]
      simpa [mul_assoc] using h1
    have hd_re : (q : ℤ) ∣ w.re := by
      rw [hw_eq, gmul_re]; simp [dvd_mul_right]
    have hd_im : (q : ℤ) ∣ w.im := by
      rw [hw_eq, gmul_im]; simp [dvd_mul_right]
    have hd_gcd : q ∣ Int.gcd w.re w.im :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hd_re) (Int.natCast_dvd.mp hd_im)
    rw [hprim] at hd_gcd
    exact hqp.not_dvd_one hd_gcd

/-- Comparison between the `Real.log p`-weighted sum over split primes `π ∈ primPrimary p`
(`p ∈ [L', t]` odd prime) and the `fiLambda w`-weighted sum over FI-primary `w` with
`w.norm ∈ [L', t]`, for any `F : GaussianInt → ℂ` with `‖F w‖ ≤ 1` that vanishes on
non-primitive `w` (`¬ IsPrimitive w → F w = 0`): the difference comes solely from prime powers
`k ≥ 2` and has norm at most `18 * sqrt (R' : ℝ) * (Real.log (R' : ℝ) + 2) ^ 2`. -/
lemma prime_split_sub_fiLambda_bound {L' t R' : ℕ} (hR' : 1 ≤ R') (ht : t ≤ R') (hL' : 2 ≤ L')
    (F : GaussianInt → ℂ) (hF_bd : ∀ w, ‖F w‖ ≤ 1)
    (hF_np : ∀ w, IsPrimary w → ¬ IsPrimitive w → F w = 0) :
    ‖(∑ p ∈ (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p),
        (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π) -
      (∑ w ∈ (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ)),
        (fiLambda w : ℂ) * F w)‖ ≤
      18 * sqrt (R' : ℝ) * (Real.log (R' : ℝ) + 2) ^ 2 := by
  set W_all := (gDisk R').filter (fun w => IsPrimary w ∧ (L' : ℤ) ≤ w.norm ∧ w.norm ≤ (t : ℤ))
  set W_pr := W_all.filter (fun w => IsPrimitive w ∧ w.norm.toNat.Prime)
  have hsplit_eq :
      (∑ p ∈ (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p),
        (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π) =
      ∑ w ∈ W_pr, (fiLambda w : ℂ) * F w := by
    set PSet := (Finset.Icc L' t).filter (fun p => p.Prime ∧ Odd p)
    have hsigma : (∑ p ∈ PSet, (Real.log (p : ℝ) : ℂ) * ∑ π ∈ primPrimary p, F π) =
        ∑ x ∈ PSet.sigma (fun p => primPrimary p), (Real.log (x.1 : ℝ) : ℂ) * F x.2 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
    rw [hsigma]
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hpP, hπ⟩
      rcases Finset.mem_filter.mp hpP with ⟨hpI, hpp, _⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hLp, hpt⟩
      rcases mem_primPrimary_iff.mp hπ with ⟨hπ_pr, hπ_prim, hπ_norm⟩
      have hdisk : x.2 ∈ gDisk R' :=
        mem_gDisk_of_norm_le (by rw [hπ_norm]; exact_mod_cast hpt.trans ht)
      have htoNat : x.2.norm.toNat = x.1 := by rw [hπ_norm]; exact Int.toNat_natCast x.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdisk, hπ_pr,
        by rw [hπ_norm]; exact_mod_cast hLp, by rw [hπ_norm]; exact_mod_cast hpt⟩,
        hπ_prim, htoNat ▸ hpp⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hn1 := (mem_primPrimary_iff.mp (Finset.mem_sigma.mp hx₁).2).2.2
      have hn2 := (mem_primPrimary_iff.mp (Finset.mem_sigma.mp hx₂).2).2.2
      have hp_eq : x₁.1 = x₂.1 := by
        have : (x₁.1 : ℤ) = (x₂.1 : ℤ) := by rw [← hn1, ← hn2, heq]
        exact_mod_cast this
      exact Sigma.ext hp_eq (heq_of_eq heq)
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwA, hw_prim, hw_p⟩
      rcases Finset.mem_filter.mp hwA with ⟨_, hw_pr, hwL, hwt⟩
      set p := w.norm.toNat
      have hp_Z : (p : ℤ) = w.norm := Int.toNat_of_nonneg (gnorm_nonneg w)
      have hp_odd : Odd p := by
        have hoddZ : Odd w.norm := odd_norm_of_isPrimary hw_pr
        rw [← hp_Z] at hoddZ
        exact Nat.odd_iff.mpr (by have := Int.odd_iff.mp hoddZ; omega)
      have hpP : p ∈ PSet := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast (hp_Z.symm ▸ hwL : (L' : ℤ) ≤ (p : ℤ)),
          by exact_mod_cast (hp_Z.symm ▸ hwt : (p : ℤ) ≤ (t : ℤ))⟩, hw_p, hp_odd⟩
      exact ⟨⟨p, w⟩, Finset.mem_sigma.mpr ⟨hpP, mem_primPrimary_iff.mpr ⟨hw_pr, hw_prim, hp_Z.symm⟩⟩, rfl⟩
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hpP, hπ⟩
      have hpp : x.1.Prime := (Finset.mem_filter.mp hpP).2.1
      have hπ_norm : x.2.norm = (x.1 : ℤ) := (mem_primPrimary_iff.mp hπ).2.2
      have hgn : gnorm x.2 = x.1 := by
        have : (gnorm x.2 : ℤ) = (x.1 : ℤ) := by rw [GaussianChen.gnorm_coe_int, hπ_norm]
        exact_mod_cast this
      have hprime_g : Prime x.2 := prime_of_gnorm_prime_FI (hgn ▸ hpp)
      have hlam : fiLambda x.2 = Real.log (x.1 : ℝ) := by
        unfold fiLambda
        rw [GaussianChen.gLambda_prime (GaussianChen.isPrimaryPrime_primary hprime_g),
            GaussianChen.gnorm_primary, hgn]
      rw [hlam]
  rw [hsplit_eq]
  have hdiff_eq : (∑ w ∈ W_pr, (fiLambda w : ℂ) * F w) - (∑ w ∈ W_all, (fiLambda w : ℂ) * F w) =
      - ∑ w ∈ W_all.filter (fun w => ¬ (IsPrimitive w ∧ w.norm.toNat.Prime)),
          (fiLambda w : ℂ) * F w := by
    rw [← Finset.sum_filter_add_sum_filter_not W_all (fun w => IsPrimitive w ∧ w.norm.toNat.Prime)]
    ring
  rw [hdiff_eq, norm_neg]
  set W_rem := W_all.filter (fun w => IsPrimitive w ∧ ¬ w.norm.toNat.Prime ∧ fiLambda w ≠ 0)
  have hrem_eq : ∑ w ∈ W_all.filter (fun w => ¬ (IsPrimitive w ∧ w.norm.toNat.Prime)),
        (fiLambda w : ℂ) * F w =
      ∑ w ∈ W_rem, (fiLambda w : ℂ) * F w := by
    symm
    refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
    · rcases Finset.mem_filter.mp hw with ⟨hwA, hpr, hnp, _⟩
      exact Finset.mem_filter.mpr ⟨hwA, fun h => hnp h.2⟩
    · rcases Finset.mem_filter.mp hw with ⟨hwA, hnot_both⟩
      by_cases hpr : IsPrimitive w
      · have hnp : ¬ w.norm.toNat.Prime := fun hp => hnot_both ⟨hpr, hp⟩
        have hlam0 : fiLambda w = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hwA, hpr, hnp, hne⟩)
        rw [hlam0]; simp
      · rw [hF_np w (Finset.mem_filter.mp hwA).2.1 hpr, mul_zero]
  rw [hrem_eq]
  set K_max : ℕ := Nat.log 2 R' + 1
  set P_ball := gDisk (Nat.sqrt R') ×ˢ Finset.Icc 2 K_max
  have hcard_rem : W_rem.card ≤ P_ball.card := by
    have hex : ∀ w ∈ W_rem, ∃ pk ∈ P_ball, primary w = primary (pk.1 ^ pk.2) := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwA, hw_prim, hnp, hlam_ne⟩
      rcases Finset.mem_filter.mp hwA with ⟨_, hw_pr, hwL, hwt⟩
      unfold fiLambda GaussianChen.gLambda at hlam_ne
      obtain ⟨℘, h℘_mem, h℘_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlam_ne
      have hpw_eq : primary w = primary (℘ ^ GaussianChen.gVal (primary w) ℘) := by
        by_contra hne; simp [hne] at h℘_ne
      set k := GaussianChen.gVal (primary w) ℘
      have h℘_pp : GaussianChen.IsPrimaryPrime ℘ := (GaussianChen.mem_gPrimeFactors.mp h℘_mem).2.1
      have hpw_ne : primary w ≠ 0 :=
        GaussianChen.primary_ne_zero_iff.mpr (ne_zero_of_odd_norm (odd_norm_of_isPrimary hw_pr))
      have hk1 : 1 ≤ k :=
        (GaussianChen.gVal_pos_iff hpw_ne h℘_pp.2).mpr (GaussianChen.mem_gPrimeFactors.mp h℘_mem).2.2
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq1 : k = 1 := by omega
        rw [hk_eq1, pow_one, GaussianChen.primary_eq_self h℘_pp.1] at hpw_eq
        have hassoc_w : Associated w ℘ :=
          hpw_eq ▸ (primary_assoc_spec (ne_zero_of_odd_norm (odd_norm_of_isPrimary hw_pr))).1
        have hw_prime : Prime w := hassoc_w.symm.prime h℘_pp.2
        have hgn_pr : (gnorm w).Prime := gnorm_prime_of_prime_isPrimitive hw_prime hw_prim
        have hgn_eq : gnorm w = w.norm.toNat := by
          have : (gnorm w : ℤ) = (w.norm.toNat : ℤ) := by
            rw [GaussianChen.gnorm_coe_int, Int.toNat_of_nonneg (gnorm_nonneg w)]
          exact_mod_cast this
        exact hnp (hgn_eq ▸ hgn_pr)
      have hgn_pow : gnorm ℘ ^ k = gnorm w := by
        have h1 := congrArg gnorm hpw_eq
        rw [GaussianChen.gnorm_primary, GaussianChen.gnorm_primary, GaussianChen.gnorm_pow] at h1
        exact h1.symm
      have hgn_w_le : gnorm w ≤ R' := by
        have : (gnorm w : ℤ) ≤ (R' : ℤ) := by
          rw [GaussianChen.gnorm_coe_int]; exact hwt.trans (by exact_mod_cast ht)
        exact_mod_cast this
      have h℘_ge2 : 2 ≤ gnorm ℘ := GaussianChen.gnorm_prime_ge_two h℘_pp.2
      have h℘_sq_le : gnorm ℘ * gnorm ℘ ≤ R' := by
        have h1 : gnorm ℘ ^ 2 ≤ gnorm ℘ ^ k := Nat.pow_le_pow_right (by omega) hk_ge2
        rw [sq] at h1; exact h1.trans (hgn_pow.trans_le hgn_w_le)
      have h℘_disk : ℘ ∈ gDisk (Nat.sqrt R') := by
        refine mem_gDisk_of_norm_le ?_
        rw [← GaussianChen.gnorm_coe_int]
        exact_mod_cast Nat.le_sqrt.mpr h℘_sq_le
      have hk_le : k ≤ K_max := by
        have h2k : 2 ^ k ≤ R' :=
          (Nat.pow_le_pow_left h℘_ge2 k).trans (hgn_pow.trans_le hgn_w_le)
        have hlog : k ≤ Nat.log 2 R' := Nat.le_log_of_pow_le (by norm_num) h2k
        dsimp only [K_max]; omega
      exact ⟨(℘, k), Finset.mem_product.mpr ⟨h℘_disk, Finset.mem_Icc.mpr ⟨hk_ge2, hk_le⟩⟩, hpw_eq⟩
    choose pk_fn hpk using hex
    refine Finset.card_le_card_of_injOn
      (fun w => if hw : w ∈ W_rem then pk_fn w hw else (0, 0)) ?_ ?_
    · intro w hw
      have hwR : w ∈ W_rem := Finset.mem_coe.mp hw
      simp only [hwR, ↓reduceDIte, Finset.mem_coe]
      exact (hpk w hwR).1
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ ∈ W_rem := Finset.mem_coe.mp hw₁
      have h2 : w₂ ∈ W_rem := Finset.mem_coe.mp hw₂
      simp only [h1, h2, ↓reduceDIte] at heq
      have hpw : primary w₁ = primary w₂ := by
        rw [(hpk w₁ h1).2, (hpk w₂ h2).2, heq]
      have h1p : IsPrimary w₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have h2p : IsPrimary w₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
      exact eq_of_associated_primary h1p h2p (GaussianChen.associated_iff_primary_eq.mpr hpw)
  have hlam_le : ∀ w ∈ W_rem, fiLambda w ≤ Real.log (R' : ℝ) := fun w hw => by
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hw).1 with ⟨_, hw_pr, hwL, hwt⟩
    have hwD : w ∈ fiDivisors w := (mem_fiDivisors_iff hw_pr).mpr ⟨hw_pr, dvd_refl w⟩
    have h1 : fiLambda w ≤ ∑ d ∈ fiDivisors w, fiLambda d :=
      Finset.single_le_sum (fun _ _ => fiLambda_nonneg _) hwD
    rw [sum_fiDivisors_fiLambda hw_pr] at h1
    have hw_pos : (0 : ℝ) < (w.norm : ℝ) := by
      have : (2 : ℤ) ≤ w.norm := (by exact_mod_cast hL' : (2 : ℤ) ≤ (L' : ℤ)).trans hwL
      exact_mod_cast (by omega : (0 : ℤ) < w.norm)
    have hw_leR : (w.norm : ℝ) ≤ (R' : ℝ) := by
      exact_mod_cast hwt.trans (by exact_mod_cast ht)
    exact h1.trans (Real.log_le_log hw_pos hw_leR)
  have hsqR'_pos : 1 ≤ Nat.sqrt R' := Nat.le_sqrt.mpr (by omega)
  have hcard_P : (P_ball.card : ℝ) ≤ 9 * sqrt (R' : ℝ) * (2 * (Real.log (R' : ℝ) + 2)) := by
    rw [Finset.card_product, Nat.card_Icc]
    have hc1 : ((gDisk (Nat.sqrt R')).card : ℝ) ≤ 9 * sqrt (R' : ℝ) := by
      have h1 : (gDisk (Nat.sqrt R')).card ≤ 9 * Nat.sqrt R' := card_gDisk_le _ hsqR'_pos
      have h2 : (Nat.sqrt R' : ℝ) ≤ sqrt (R' : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le R'
      calc ((gDisk (Nat.sqrt R')).card : ℝ) ≤ 9 * (Nat.sqrt R' : ℝ) := by exact_mod_cast h1
        _ ≤ 9 * sqrt (R' : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hc2 : ((K_max + 1 - 2 : ℕ) : ℝ) ≤ 2 * (Real.log (R' : ℝ) + 2) := by
      have hk_eq : K_max + 1 - 2 = Nat.log 2 R' := by dsimp only [K_max]; omega
      rw [hk_eq]
      by_cases hR0 : Nat.log 2 R' = 0
      · rw [hR0, Nat.cast_zero]
        have : 0 ≤ Real.log (R' : ℝ) := Real.log_nonneg (by exact_mod_cast hR')
        linarith
      · have hpow : (2 : ℝ) ^ (Nat.log 2 R') ≤ (R' : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : R' ≠ 0)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog_pow : (Nat.log 2 R' : ℝ) * Real.log 2 ≤ Real.log (R' : ℝ) := by
          have := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at this
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
          have h2 : Real.log (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) :=
            (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
          rw [one_div, Real.log_inv] at h2
          linarith
        have hnn : 0 ≤ (Nat.log 2 R' : ℝ) := Nat.cast_nonneg _
        nlinarith
    push_cast
    exact mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hlogR_nn : 0 ≤ Real.log (R' : ℝ) := Real.log_nonneg (by exact_mod_cast hR')
  calc ‖∑ w ∈ W_rem, (fiLambda w : ℂ) * F w‖
      ≤ ∑ w ∈ W_rem, ‖(fiLambda w : ℂ) * F w‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ W_rem, Real.log (R' : ℝ) := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fiLambda_nonneg w)]
        exact (mul_le_mul (hlam_le w hw) (hF_bd w) (norm_nonneg _) hlogR_nn).trans_eq (mul_one _)
    _ = (W_rem.card : ℝ) * Real.log (R' : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P_ball.card : ℝ) * (Real.log (R' : ℝ) + 2) :=
        mul_le_mul (by exact_mod_cast hcard_rem) (by linarith) hlogR_nn (Nat.cast_nonneg _)
    _ ≤ (9 * sqrt (R' : ℝ) * (2 * (Real.log (R' : ℝ) + 2))) * (Real.log (R' : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hcard_P (by linarith)
    _ = 18 * sqrt (R' : ℝ) * (Real.log (R' : ℝ) + 2) ^ 2 := by ring

/-! ### Section 4: Hyperbola Bilinear Wrapper, Single-Base Prime Spin Bound, and Final Theorem -/

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

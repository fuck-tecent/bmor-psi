import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionTailsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPrimeGrossenFI

/-!
# Type II Dispersion Main-Term Tail Reduction & Exact Local Expansion (FI 1998)

1. Defines `superGoodOffPos` (refining `OffPos` by `τ(|Δ|) ≤ ⌊(log x)^40⌋₊`, no `s > P0Clean x`
   with `s^2 ∣ Δ`, no `m > P0Clean x` with `m ∣ z₁.re ∧ m ∣ z₂.re`, and `ω(N(zᵢ)) ≤ rBonf x`).
2. Proves `bonf_main_diff_reduce_to_superGood`, reducing
   `∑_{OffPos} αClean(N(z₁)) αClean(N(z₂)) (bonfMainS2 - bonfMainS0)` to
   `∑_{superGoodOffPos} α(N(z₁)) α(N(z₂)) archMain * (fullDensS2 - fullDensS0)` up to
   `(1 / 16) * (D₁ * √x / (576 * (log x)^42))`.
3. Proves the exact algebraic factorization `fullDensS2_sub_fullDensS0_expand` on `superGoodOffPos`,
   splitting `fullDensS2 - fullDensS0` into:
   - the `d = 1` pure `p ≤ P₀` difference `∏_{p ≤ P₀} localF2NonJac - ∏_{p ≤ P₀} localF0`, and
   - the `d > 1` squarefree Jacobi sum over `d ∣ qClean z₁ z₂`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Norm-Multiplicity, Dyadic Divisor-Square Tails, and `superGoodOffPos` -/

/-- Clean off-diagonal pair set with sharp `P₀ = P0Clean x` square/real-gcd cutoffs and
`ω(N(zᵢ)) ≤ rBonf x` (allowing `αClean` to be swapped back to `α`). -/
noncomputable def superGoodOffPos (x δ : ℝ) (D₀ D₁ : ℕ) : Finset (GaussianInt × GaussianInt) :=
  let T_τ := ⌊(Real.log x) ^ 40⌋₊
  let P₀ := P0Clean x
  let r := rBonf x
  ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
    (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
    0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)).filter (fun zz =>
      (gCross zz.1 zz.2).natAbs.divisors.card ≤ T_τ ∧
      (∀ s : ℕ, P₀ < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2) ∧
      (∀ m : ℕ, P₀ < m → ¬ ((m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)) ∧
      zz.1.norm.toNat.primeFactors.card ≤ r ∧
      zz.2.norm.toNat.primeFactors.card ≤ r)

/-- Cardinality of `{z ∈ gBoxAll D₀ D₁ : z.norm.toNat = d}` is at most `4 * τ(d)` for odd `d ≥ 1`. -/
lemma card_gBoxAll_norm_eq_le_exp {D₀ D₁ d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    ((gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d)).card ≤ 4 * d.divisors.card := by
  set S := (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d)
  set U : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}
  have hsub : S ⊆ (U ×ˢ primPrimary d).image (fun p => p.1 * p.2) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzBox, hzN⟩
    rcases mem_gBoxAll_iff.mp hzBox with ⟨hz_prim, hz_odd, _, _⟩
    have hz_norm : z.norm = (d : ℤ) := by
      have hnn := gnorm_nonneg z
      omega
    obtain ⟨w, ⟨hw_assoc, hw_prim⟩, _⟩ := exists_unique_primary_associate hz_odd
    rcases hw_assoc.symm with ⟨u, hu⟩
    have hw_prim_g : IsPrimitive w := by
      unfold IsPrimitive
      by_contra hne1
      have hg0 : Int.gcd w.re w.im ≠ 0 := by
        intro h0
        have hr0 : w.re = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
        have hi0 : w.im = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h0)
        have hw0 : w = 0 := by ext <;> assumption
        rw [hw0, zero_mul] at hu; rw [← hu] at hz_odd; simp at hz_odd
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hre : (q : ℤ) ∣ w.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_left _ _)))
      have him : (q : ℤ) ∣ w.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (dvd_trans hqdvd (Nat.gcd_dvd_right _ _)))
      have hqz_re : (q : ℤ) ∣ z.re := by
        rw [← hu, gmul_re]; exact dvd_sub (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
      have hqz_im : (q : ℤ) ∣ z.im := by
        rw [← hu, gmul_im]; exact dvd_add (dvd_mul_of_dvd_left hre _) (dvd_mul_of_dvd_left him _)
      have hqg : q ∣ Int.gcd z.re z.im :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqz_re))
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hqz_im))
      rw [hz_prim] at hqg; exact hq.not_dvd_one hqg
    have hw_norm : w.norm = (d : ℤ) := by
      have hun : (u : GaussianInt).norm = 1 := by
        rcases gaussian_unit_cases u with h | h | h | h <;> rw [h] <;> norm_num [Zsqrtd.norm]
      have hn := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, hun, mul_one] at hn
      exact hn.trans hz_norm
    have hu_mem : (u : GaussianInt) ∈ U := by
      rcases gaussian_unit_cases u with h | h | h | h <;> simp [U, h]
    rw [Finset.mem_image]
    refine ⟨((u : GaussianInt), w), Finset.mem_product.mpr ⟨hu_mem,
      mem_primPrimary_iff.mpr ⟨hw_prim, hw_prim_g, hw_norm⟩⟩, ?_⟩
    rw [mul_comm]; exact hu
  calc S.card ≤ ((U ×ˢ primPrimary d).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ primPrimary d).card := Finset.card_image_le
    _ = U.card * (primPrimary d).card := Finset.card_product _ _
    _ ≤ 4 * d.divisors.card := by
        have hU4 : U.card ≤ 4 := by decide
        have hP : (primPrimary d).card ≤ d.divisors.card := by
          rw [card_primPrimary_eq_fiModelWeight d hd hodd]
          exact fiModelWeight_le_divisors_card d
        exact Nat.mul_le_mul hU4 hP

/-- Cardinality of `{z ∈ gBoxAll D₀ D₁ : r < ω(z.norm)}` is at most
`4 * D₁ * (log D₁ + 1)^3 / 2^r`. -/
lemma card_gBoxAll_largeOmega_le {D₀ D₁ r : ℕ} (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) :
    (((gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)).card : ℝ) ≤
      4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  set BadZ := (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)
  set BadD := (Finset.Icc 1 D₁).filter (fun d => r < d.primeFactors.card)
  have hsub : BadZ ⊆ BadD.biUnion (fun d => (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hr⟩
    rcases mem_gBoxAll_iff.mp hzB with ⟨_, _, hlo, hhi⟩
    refine Finset.mem_biUnion.mpr ⟨z.norm.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hr⟩,
      Finset.mem_filter.mpr ⟨hzB, rfl⟩⟩
  have hcardN : BadZ.card ≤ ∑ d ∈ BadD, 4 * d.divisors.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd => ?_))
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    by_cases hodd : Odd d
    · exact card_gBoxAll_norm_eq_le_exp hd1 hodd
    · have hemp : (gBoxAll D₀ D₁).filter (fun z => z.norm.toNat = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzB, hzd⟩
        rcases mem_gBoxAll_iff.mp hzB with ⟨_, hz_odd, hlo, _⟩
        have h1 : (d : ℤ) = z.norm := by omega
        apply hodd
        rcases hz_odd with ⟨m, hm⟩
        refine ⟨m.toNat, ?_⟩
        omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hcardR : (BadZ.card : ℝ) ≤ 4 * ∑ d ∈ BadD, (d.divisors.card : ℝ) := by
    have h1 : (BadZ.card : ℝ) ≤ ((∑ d ∈ BadD, 4 * d.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcardN
    push_cast at h1; rwa [← Finset.mul_sum] at h1
  calc (BadZ.card : ℝ) ≤ 4 * ∑ d ∈ BadD, (d.divisors.card : ℝ) := hcardR
    _ ≤ 4 * ((D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_divisors_bad_omega_le hD₁) (by norm_num)
    _ = 4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ) := by ring

/-- Subadditivity of a nonnegative sum over a union of two finsets. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ ∑ a ∈ s₁, f a + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith only [h, Finset.sum_nonneg (s := s₁ ∩ s₂) (fun a _ => hf a)]

/-- Subadditivity of a nonnegative sum over a `Finset.biUnion`. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

set_option maxHeartbeats 600000 in
/-- Dyadic sum bound `∑_{m ∈ Ioc Q N} τ(m)^4 / m^2 ≤ 32 * (log (2 * N) + 1)^16 / Q`. -/
lemma sum_divisors_pow4_div_sq_Ioc_le {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Ioc Q N, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) ≤
      32 * (Real.log (2 * (N : ℝ)) + 1) ^ 16 / (Q : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN1]
    linarith only [Real.log_nonneg h2N]
  by_cases hQN : N ≤ Q
  · have hemp : Finset.Ioc Q N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hQN
    set J := Nat.log 2 N + 1
    let Sj : ℕ → Finset ℕ := fun j =>
      (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun m => Q < m ∧ m ≤ N)
    have hsub : Finset.Ioc Q N ⊆ (Finset.range J).biUnion Sj := by
      intro m hm
      rcases Finset.mem_Ioc.mp hm with ⟨hmQ, hmN⟩
      have hm1 : 1 ≤ m := by omega
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 m, Finset.mem_range.mpr ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by norm_num) m)⟩, hmQ, hmN⟩⟩
      exact Nat.lt_succ_of_le (Nat.log_mono_right hmN)
    have hstep1 : ∑ m ∈ Finset.Ioc Q N, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) ≤
        ∑ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)),
          ∑ m ∈ Sj j, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (sq_nonneg _))).trans ?_
      refine (sum_biUnion_le_of_nonneg
        (fun _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (sq_nonneg _))).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => Q < 2 ^ (j + 1))]
      have hzero : ∑ j ∈ (Finset.range J).filter (fun j => ¬ Q < 2 ^ (j + 1)),
            ∑ m ∈ Sj j, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hle : 2 ^ (j + 1) ≤ Q := not_lt.mp (Finset.mem_filter.mp hj).2
        have hemp : Sj j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have h2 := (Finset.mem_filter.mp hm).2.1
          omega
        rw [hemp, Finset.sum_empty]
      rw [hzero, add_zero]
    have hper_j : ∀ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)),
        (∑ m ∈ Sj j, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2))) ≤
          (4 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / ((2 ^ j : ℕ) : ℝ) := by
      intro j hj
      have hj_lt : j < J := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsub_m : Sj j ⊆ Finset.Icc 1 (2 ^ (j + 1)) := fun m hm =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hm).2.1; omega,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans (Nat.sub_le _ 1)⟩
      have h2jp1_le : 2 ^ (j + 1) ≤ 2 * N := by
        have hj_le : j ≤ Nat.log 2 N := by omega
        have hpow : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by norm_num) hj_le).trans (Nat.pow_log_le_self 2 (by omega))
        rw [pow_succ]; omega
      have hterm : ∀ m ∈ Sj j,
          (m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2) ≤ (m.divisors.card : ℝ) ^ 4 / (((2 ^ j : ℕ) : ℝ) ^ 2) := by
        intro m hm
        have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) 4) (sq_pos_of_pos h2j_pos)
          (pow_le_pow_left₀ h2j_pos.le hlo 2)
      have hMj1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by omega)
      have hsd := sum_divisors_pow_le 4 hMj1
      have hsum_sub : ∑ m ∈ Sj j, (m.divisors.card : ℝ) ^ 4 ≤
          ∑ m ∈ Finset.Icc 1 (2 ^ (j + 1)), (m.divisors.card : ℝ) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun m _ _ => pow_nonneg (Nat.cast_nonneg _) 4)
      have hstep1 : ∑ m ∈ Sj j, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) ≤
          (∑ m ∈ Sj j, (m.divisors.card : ℝ) ^ 4) / (((2 ^ j : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum hterm
      have hstep2 : (∑ m ∈ Sj j, (m.divisors.card : ℝ) ^ 4) / (((2 ^ j : ℕ) : ℝ) ^ 2) ≤
          (∑ m ∈ Finset.Icc 1 (2 ^ (j + 1)), (m.divisors.card : ℝ) ^ 4) / (((2 ^ j : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsum_sub (sq_nonneg _)
      have hstep3 : (∑ m ∈ Finset.Icc 1 (2 ^ (j + 1)), (m.divisors.card : ℝ) ^ 4) / (((2 ^ j : ℕ) : ℝ) ^ 2) ≤
          (((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 16) / (((2 ^ j : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsd (sq_nonneg _)
      have hlog_le : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
        have h1 : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h2jp1_le
        linarith [Real.log_le_log (by positivity) h1]
      have hlog1_nn : 0 ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hMj1
        linarith [Real.log_nonneg h1]
      have hstep4 : (((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 16) / (((2 ^ j : ℕ) : ℝ) ^ 2) ≤
          (((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / (((2 ^ j : ℕ) : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog1_nn hlog_le 16) (Nat.cast_nonneg _)) (sq_nonneg _)
      have hstep5 : (((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / (((2 ^ j : ℕ) : ℝ) ^ 2) =
          (2 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / ((2 ^ j : ℕ) : ℝ) := by
        have h2s : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
        rw [h2s]; field_simp [h2j_pos.ne']
      have hstep6 : (2 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / ((2 ^ j : ℕ) : ℝ) ≤
          (4 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / ((2 ^ j : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [pow_nonneg hlog_nn 16]) h2j_pos.le
      exact (((hstep1.trans hstep2).trans hstep3).trans hstep4).trans (hstep5.le.trans hstep6)
    -- Geometric series `∑_{j : Q < 2^(j+1)} 1 / 2^j ≤ 8 / Q`
    set j₀ := Nat.log 2 Q
    have hgeom : ∑ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤
        8 / (Q : ℝ) := by
      have hsub_j : (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)) ⊆ Finset.Ico j₀ J := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjR, hjQ⟩
        refine Finset.mem_Ico.mpr ⟨?_, Finset.mem_range.mp hjR⟩
        by_contra hlt; push_neg at hlt
        have hle : j + 1 ≤ j₀ := hlt
        have hpow := (Nat.pow_le_pow_right (by norm_num) hle).trans (Nat.pow_log_le_self 2 (by omega))
        omega
      have hsum_Ico : ∑ j ∈ Finset.Ico j₀ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ 2 / ((2 ^ j₀ : ℕ) : ℝ) := by
        by_cases hJle : J ≤ j₀
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
        · push_neg at hJle
          have hbij : ∑ j ∈ Finset.Ico j₀ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) =
              ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) * ∑ k ∈ Finset.range (J - j₀), ((1 / 2 : ℝ) ^ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
            · intro j₁ hj₁ j₂ hj₂ heq; have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega
            · intro k hk; refine ⟨j₀ + k, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
            · intro j hj
              have hjge : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
              have hpow : ((2 ^ j : ℕ) : ℝ) = ((2 ^ j₀ : ℕ) : ℝ) * (2 : ℝ) ^ (j - j₀) := by
                have : j₀ + (j - j₀) = j := Nat.add_sub_of_le hjge
                conv_lhs => rw [← this, pow_add]
                push_cast; rfl
              rw [hpow, one_div_pow]; field_simp
          rw [hbij]
          have hgs : ∑ k ∈ Finset.range (J - j₀), ((1 / 2 : ℝ) ^ k) ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (J - j₀) := by positivity
            have heq : ((1 / 2 : ℝ) ^ (J - j₀) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (J - j₀) := by ring
            linarith only [heq, hnn]
          calc ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) * ∑ k ∈ Finset.range (J - j₀), (1 / 2 : ℝ) ^ k
              ≤ ((1 : ℝ) / ((2 ^ j₀ : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left hgs (by positivity)
            _ = 2 / ((2 ^ j₀ : ℕ) : ℝ) := by ring
      have h2j0_ge : (Q : ℝ) / 2 ≤ ((2 ^ j₀ : ℕ) : ℝ) := by
        have hlt : Q < 2 ^ j₀ * 2 := by simpa [pow_succ] using Nat.lt_pow_succ_log_self (by norm_num) Q
        have hltR : (Q : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) * 2 := by exact_mod_cast hlt
        linarith only [hltR]
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have h2j0_pos : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) := by positivity
      calc ∑ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.Ico j₀ J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_j (fun _ _ _ => by positivity)
        _ ≤ 2 / ((2 ^ j₀ : ℕ) : ℝ) := hsum_Ico
        _ ≤ 2 / ((Q : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2j0_ge
        _ = 4 / (Q : ℝ) := by field_simp [hQpos.ne']; ring
        _ ≤ 8 / (Q : ℝ) := div_le_div_of_nonneg_right (by norm_num) hQpos.le
    calc ∑ m ∈ Finset.Ioc Q N, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2))
        ≤ ∑ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)),
            ((4 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) / ((2 ^ j : ℕ) : ℝ)) :=
          hstep1.trans (Finset.sum_le_sum hper_j)
      _ = (4 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) *
            ∑ j ∈ (Finset.range J).filter (fun j => Q < 2 ^ (j + 1)), (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (4 * (Real.log (2 * (N : ℝ)) + 1) ^ 16) * (8 / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 32 * (Real.log (2 * (N : ℝ)) + 1) ^ 16 / (Q : ℝ) := by ring

set_option maxHeartbeats 600000 in
/-- Sharp direct divisor-square tail for `∃ s > Q, s^2 ∣ gCross z₁ z₂`:
`∑_{badSq(Q)} (τ(|Δ|)^2 + 1) ≤ 36864 * D₁^2 * (log (4 * D₁) + 1)^20 / Q`. -/
theorem sum_badSq_divisors_sq_le {D₀ D₁ Q : ℕ} (hD₀ : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁)
    (hD₁₂ : D₁ ≤ 2 * D₀) (hQ : 1 ≤ Q) :
    ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, Q < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
        (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      41472 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (Q : ℝ) := by
  have hD₁ : 1 ≤ D₁ := le_trans hD₀ hD₀₁
  set B := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, Q < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)
  set N := Nat.sqrt (2 * D₁)
  have hN1 : 1 ≤ N := Nat.le_sqrt.mpr (by omega)
  have hsub : B ⊆ (Finset.Ioc Q N).biUnion (fun s =>
      (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, s, hsQ, hsdvd⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have hΔ_le : (gCross zz.1 zz.2).natAbs ≤ 2 * D₁ := (gCross_natAbs_le hz1 hz2).trans (by omega)
    have hs2_le : s ^ 2 ≤ 2 * D₁ :=
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hsdvd)).trans hΔ_le
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Ioc.mpr ⟨hsQ, Nat.le_sqrt.mpr (by simpa [sq] using hs2_le)⟩,
      Finset.mem_filter.mpr ⟨hpr, hne, hsdvd⟩⟩
  have hper_s : ∀ s ∈ Finset.Ioc Q N,
      (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
          (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) ≤
        1296 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 * ((s.divisors.card : ℝ) ^ 4 / ((s : ℝ) ^ 2)) := by
    intro s hs
    have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
    have hs2_pos : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs1
    have hs2_le : s ^ 2 ≤ 2 * D₁ := by
      have := (Finset.mem_Ioc.mp hs).2
      have := Nat.mul_self_le_mul_self this
      simpa [sq] using this.trans (Nat.sqrt_le (2 * D₁))
    set M := 2 * D₁ / s ^ 2
    have hM1 : 1 ≤ M := Nat.div_pos hs2_le hs2_pos
    have hterm : ∀ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤
          2 * ((s.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2 := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨_, hne, hdvd⟩
      have hnat_dvd : s ^ 2 ∣ (gCross zz.1 zz.2).natAbs := Int.natCast_dvd.mp hdvd
      have hmul_eq : s ^ 2 * ((gCross zz.1 zz.2).natAbs / s ^ 2) = (gCross zz.1 zz.2).natAbs :=
        Nat.mul_div_cancel' hnat_dvd
      have hq_ne : (gCross zz.1 zz.2).natAbs / s ^ 2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul_eq; exact Int.natAbs_ne_zero.mpr hne hmul_eq.symm
      have htau1 : (gCross zz.1 zz.2).natAbs.divisors.card ≤
          (s ^ 2).divisors.card * ((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card := by
        conv_lhs => rw [← hmul_eq]
        exact divisors_card_mul_le (by omega) hq_ne
      have htau_s2 : (s ^ 2).divisors.card ≤ s.divisors.card ^ 2 := by
        rw [sq, sq]; exact divisors_card_mul_le (by omega) (by omega)
      have htau_le : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤
          (s.divisors.card : ℝ) ^ 2 * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) := by
        exact_mod_cast htau1.trans (Nat.mul_le_mul_right _ htau_s2)
      have hge1 : (1 : ℝ) ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr hne)⟩
      have hsq : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤
          ((s.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2 := by
        calc ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2
            ≤ ((s.divisors.card : ℝ) ^ 2 * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) htau_le 2
          _ = ((s.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2 := by ring
      nlinarith
    -- Group pairs by `(z₁, k = |Δ| / s^2)` using `card_z2_of_gCross_eq_le` (≤ 16 choices of `z₂` for `± s^2 k`)!
    have hgroup : (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
          (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2) ≤
        ((gBoxAll D₀ D₁).card : ℝ) * (18 * ∑ k ∈ Finset.Icc 1 M, (k.divisors.card : ℝ) ^ 2) := by
      have hfib : (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2) ⊆
          (gBoxAll D₀ D₁ ×ˢ Finset.Icc 1 M).biUnion (fun zk =>
            ((gBoxAll D₀ D₁).filter (fun z₂ => (gCross zk.1 z₂).natAbs = s ^ 2 * zk.2)).image (fun z₂ => (zk.1, z₂))) := by
        intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, hdvd⟩
        rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
        have hnat_dvd : s ^ 2 ∣ (gCross zz.1 zz.2).natAbs := Int.natCast_dvd.mp hdvd
        have hmul_eq : s ^ 2 * ((gCross zz.1 zz.2).natAbs / s ^ 2) = (gCross zz.1 zz.2).natAbs :=
          Nat.mul_div_cancel' hnat_dvd
        have hΔ_le : (gCross zz.1 zz.2).natAbs ≤ 2 * D₁ := (gCross_natAbs_le hz1 hz2).trans (by omega)
        have hk1 : 1 ≤ (gCross zz.1 zz.2).natAbs / s ^ 2 := by
          have hpos : 0 < (gCross zz.1 zz.2).natAbs := Int.natAbs_pos.mpr hne
          exact Nat.div_pos (Nat.le_of_dvd hpos hnat_dvd) hs2_pos
        have hkM : (gCross zz.1 zz.2).natAbs / s ^ 2 ≤ M := Nat.div_le_div_right hΔ_le
        refine Finset.mem_biUnion.mpr ⟨(zz.1, (gCross zz.1 zz.2).natAbs / s ^ 2),
          Finset.mem_product.mpr ⟨hz1, Finset.mem_Icc.mpr ⟨hk1, hkM⟩⟩,
          Finset.mem_image.mpr ⟨zz.2, Finset.mem_filter.mpr ⟨hz2, hmul_eq.symm⟩, rfl⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hfib (fun _ _ _ => sq_nonneg _)).trans ?_
      refine (sum_biUnion_le_of_nonneg (fun _ => sq_nonneg _)).trans ?_
      rw [Finset.sum_product, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z₁ hz₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcard_z2 : (((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = s ^ 2 * k)).card : ℝ) ≤ 18 := by
        have hsub2 : (gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = s ^ 2 * k) ⊆
            (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = ((s ^ 2 * k : ℕ) : ℤ)) ∪
            (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = -((s ^ 2 * k : ℕ) : ℤ)) := by
          intro z₂ hz₂
          rcases Finset.mem_filter.mp hz₂ with ⟨hz2B, habs⟩
          rcases Int.natAbs_eq (gCross z₁ z₂) with hpos | hneg
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz2B, by rw [hpos, habs]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz2B, by rw [hneg, habs]⟩)
        have hc1 := card_z2_of_gCross_eq_le hD₀ hD₁₂ hz₁ ((s ^ 2 * k : ℕ) : ℤ)
        have hc2 := card_z2_of_gCross_eq_le hD₀ hD₁₂ hz₁ (-((s ^ 2 * k : ℕ) : ℤ))
        have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        exact_mod_cast hle.trans (by omega)
      have hsum_img : (∑ zz ∈ ((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = s ^ 2 * k)).image (fun z₂ => (z₁, z₂)),
            (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2) =
          (((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = s ^ 2 * k)).card : ℝ) * (k.divisors.card : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have hconst : ∀ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = s ^ 2 * k),
            (((gCross z₁ z₂).natAbs / s ^ 2).divisors.card : ℝ) ^ 2 = (k.divisors.card : ℝ) ^ 2 := by
          intro z₂ hz₂
          rw [(Finset.mem_filter.mp hz₂).2, Nat.mul_div_cancel_left k hs2_pos]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_img]
      exact mul_le_mul_of_nonneg_right hcard_z2 (sq_nonneg _)
    have hsum_M : ∑ k ∈ Finset.Icc 1 M, (k.divisors.card : ℝ) ^ 2 ≤
        (2 * (D₁ : ℝ) / ((s : ℝ) ^ 2)) * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 := by
      have h1 := sum_divisors_pow_le 2 hM1
      have hM_le : (M : ℝ) ≤ 2 * (D₁ : ℝ) / ((s : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : M * s ^ 2 ≤ 2 * D₁ := Nat.div_mul_le_self (2 * D₁) (s ^ 2)
        exact_mod_cast this
      have hlog_le : Real.log (M : ℝ) + 1 ≤ Real.log (2 * (D₁ : ℝ)) + 1 := by
        have hle : (M : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast Nat.div_le_self (2 * D₁) (s ^ 2)
        linarith [Real.log_le_log (by exact_mod_cast hM1) hle]
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
      have hpow4 : (Real.log (M : ℝ) + 1) ^ (2 ^ 2) ≤ (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hlogM_nn hlog_le 4
      exact h1.trans (mul_le_mul hM_le hpow4 (pow_nonneg hlogM_nn _) (by positivity))
    have hbox_le : ((gBoxAll D₀ D₁).card : ℝ) ≤ 18 * (D₁ : ℝ) := by
      have h16 : ((gBoxAll D₀ D₁).card : ℝ) ≤ 16 * (D₁ : ℝ) := by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁
      linarith only [h16, (Nat.cast_nonneg D₁ : (0 : ℝ) ≤ (D₁ : ℝ))]
    calc ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
        ≤ ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
            (2 * ((s.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * ((s.divisors.card : ℝ) ^ 4) *
            ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
              gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
              (((gCross zz.1 zz.2).natAbs / s ^ 2).divisors.card : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((s.divisors.card : ℝ) ^ 4) *
            ((18 * (D₁ : ℝ)) * (18 * ((2 * (D₁ : ℝ) / ((s : ℝ) ^ 2)) * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4))) := by
          refine mul_le_mul_of_nonneg_left (hgroup.trans (mul_le_mul hbox_le
            (mul_le_mul_of_nonneg_left hsum_M (by norm_num)) (by positivity) (by positivity))) (by positivity)
      _ = 1296 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 * ((s.divisors.card : ℝ) ^ 4 / ((s : ℝ) ^ 2)) := by ring
  have hlog_N : Real.log (2 * (N : ℝ)) + 1 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
    have hNle : N ≤ 2 * D₁ := Nat.sqrt_le_self (2 * D₁)
    have hle : 2 * (N : ℝ) ≤ 4 * (D₁ : ℝ) := by
      have : (N : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast hNle
      linarith
    linarith [Real.log_le_log (by positivity) hle]
  have hlog2D : Real.log (2 * (D₁ : ℝ)) + 1 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
    linarith [Real.log_le_log (by positivity) (by linarith : 2 * (D₁ : ℝ) ≤ 4 * (D₁ : ℝ))]
  have hlog2D_nn : 0 ≤ Real.log (2 * (D₁ : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
    have h2 : (1 : ℝ) ≤ 2 * (D₁ : ℝ) := by linarith only [h1]
    linarith only [Real.log_nonneg h2]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h2 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [h1]
    linarith only [Real.log_nonneg h2]
  calc ∑ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
      ≤ ∑ s ∈ Finset.Ioc Q N, ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2),
          (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => add_nonneg (sq_nonneg _) zero_le_one)).trans
          (sum_biUnion_le_of_nonneg (fun _ => add_nonneg (sq_nonneg _) zero_le_one))
    _ ≤ ∑ s ∈ Finset.Ioc Q N, (1296 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 *
          ((s.divisors.card : ℝ) ^ 4 / ((s : ℝ) ^ 2))) := Finset.sum_le_sum hper_s
    _ = 1296 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 *
          ∑ s ∈ Finset.Ioc Q N, ((s.divisors.card : ℝ) ^ 4 / ((s : ℝ) ^ 2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 1296 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 4 *
          (32 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 16 / (Q : ℝ)) := by
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.Ioc Q N, ((s.divisors.card : ℝ) ^ 4 / ((s : ℝ) ^ 2)) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (sq_nonneg _)
        have hfac_nn : 0 ≤ 1296 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 4 :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith only [hlog2D_nn, hlog2D]) 4)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2D_nn hlog2D 4) (mul_nonneg (by norm_num) (sq_nonneg _)))
          ((sum_divisors_pow4_div_sq_Ioc_le hQ hN1).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2N_nn hlog_N 16) (by norm_num))
              (Nat.cast_nonneg Q))) hsum_nn hfac_nn
    _ = 41472 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (Q : ℝ) := by ring

set_option maxHeartbeats 600000 in
/-- Sharp direct divisor-square tail for `∃ m > Q, m ∣ z₁.re ∧ m ∣ z₂.re`:
`∑_{badRe(Q)} (τ(|Δ|)^2 + 1) ≤ 32768 * D₁^2 * (log (4 * D₁) + 1)^20 / Q`. -/
theorem sum_badRe_divisors_sq_le {D₀ D₁ Q : ℕ} (hD₀ : 2 ≤ D₀) (hD₀₁ : D₀ ≤ D₁)
    (hD₁₂ : D₁ ≤ 2 * D₀) (hQ : 1 ≤ Q) :
    ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ ∃ m : ℕ, Q < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
        (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
      36864 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (Q : ℝ) := by
  have hD₁ : 1 ≤ D₁ := by omega
  set B := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ ∃ m : ℕ, Q < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)
  set N := Nat.sqrt D₁
  have hN1 : 1 ≤ N := Nat.le_sqrt.mpr (by omega)
  have hsub : B ⊆ (Finset.Ioc Q N).biUnion (fun m =>
      (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
        gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)) := by
    intro zz hzz
    rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, m, hmQ, hd1, hd2⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have hhi := (mem_gBoxAll_iff.mp hz1).2.2.2
    have hre_ne := gBoxAll_re_ne_zero hD₀ hz1
    have hre_le : zz.1.re.natAbs ≤ N := Nat.le_sqrt.mpr (by
      have : (zz.1.re.natAbs : ℤ) ^ 2 ≤ (D₁ : ℤ) := by
        rw [Int.natAbs_sq]; rw [gnorm_eq] at hhi; nlinarith [sq_nonneg zz.1.im]
      exact_mod_cast (by simpa [sq] using this : (zz.1.re.natAbs * zz.1.re.natAbs : ℤ) ≤ (D₁ : ℤ)))
    have hm_le : m ≤ N :=
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hre_ne) (Int.natCast_dvd.mp hd1)).trans hre_le
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ioc.mpr ⟨hmQ, hm_le⟩,
      Finset.mem_filter.mpr ⟨hpr, hne, hd1, hd2⟩⟩
  have hper_m : ∀ m ∈ Finset.Ioc Q N,
      (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
          (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) ≤
        1152 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 * ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm_le : m ≤ 2 * D₁ := by
      have := (Finset.mem_Ioc.mp hm).2
      exact this.trans ((Nat.sqrt_le_self D₁).trans (by omega))
    set M := 2 * D₁ / m
    have hM1 : 1 ≤ M := Nat.div_pos hm_le hm1
    have hterm : ∀ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
        ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤
          2 * ((m.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2 := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨_, hne, hd1, hd2⟩
      have hdvd_g : (m : ℤ) ∣ gCross zz.1 zz.2 := by
        unfold gCross; exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
      have hnat_dvd : m ∣ (gCross zz.1 zz.2).natAbs := Int.natCast_dvd.mp hdvd_g
      have hmul_eq : m * ((gCross zz.1 zz.2).natAbs / m) = (gCross zz.1 zz.2).natAbs := Nat.mul_div_cancel' hnat_dvd
      have hq_ne : (gCross zz.1 zz.2).natAbs / m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul_eq; exact Int.natAbs_ne_zero.mpr hne hmul_eq.symm
      have htau1 : (gCross zz.1 zz.2).natAbs.divisors.card ≤
          m.divisors.card * ((gCross zz.1 zz.2).natAbs / m).divisors.card := by
        conv_lhs => rw [← hmul_eq]
        exact divisors_card_mul_le (by omega) hq_ne
      have htau_le : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤
          (m.divisors.card : ℝ) * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) := by exact_mod_cast htau1
      have hge1 : (1 : ℝ) ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr hne)⟩
      have hm_ge1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hm2_le4 : (m.divisors.card : ℝ) ^ 2 ≤ (m.divisors.card : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := one_le_pow₀ hm_ge1
        calc (m.divisors.card : ℝ) ^ 2 = (m.divisors.card : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (m.divisors.card : ℝ) ^ 2 * (m.divisors.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (m.divisors.card : ℝ) ^ 4 := by ring
      have hsq : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤
          ((m.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2 := by
        calc ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2
            ≤ ((m.divisors.card : ℝ) * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) htau_le 2
          _ = (m.divisors.card : ℝ) ^ 2 * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2 := by ring
          _ ≤ (m.divisors.card : ℝ) ^ 4 * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hm2_le4 (sq_nonneg _)
      nlinarith
    set Z1m := (gBoxAll D₀ D₁).filter (fun z => (m : ℤ) ∣ z.re)
    have hgroup : (∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
          (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2) ≤
        (Z1m.card : ℝ) * (18 * ∑ k ∈ Finset.Icc 1 M, (k.divisors.card : ℝ) ^ 2) := by
      have hfib : (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re) ⊆
          (Z1m ×ˢ Finset.Icc 1 M).biUnion (fun zk =>
            ((gBoxAll D₀ D₁).filter (fun z₂ => (gCross zk.1 z₂).natAbs = m * zk.2)).image (fun z₂ => (zk.1, z₂))) := by
        intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨hpr, hne, hd1, hd2⟩
        rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
        have hdvd_g : (m : ℤ) ∣ gCross zz.1 zz.2 := by
          unfold gCross; exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
        have hnat_dvd : m ∣ (gCross zz.1 zz.2).natAbs := Int.natCast_dvd.mp hdvd_g
        have hmul_eq : m * ((gCross zz.1 zz.2).natAbs / m) = (gCross zz.1 zz.2).natAbs := Nat.mul_div_cancel' hnat_dvd
        have hΔ_le : (gCross zz.1 zz.2).natAbs ≤ 2 * D₁ := (gCross_natAbs_le hz1 hz2).trans (by omega)
        have hk1 : 1 ≤ (gCross zz.1 zz.2).natAbs / m :=
          Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat_dvd) hm1
        have hkM : (gCross zz.1 zz.2).natAbs / m ≤ M := Nat.div_le_div_right hΔ_le
        refine Finset.mem_biUnion.mpr ⟨(zz.1, (gCross zz.1 zz.2).natAbs / m),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, hd1⟩, Finset.mem_Icc.mpr ⟨hk1, hkM⟩⟩,
          Finset.mem_image.mpr ⟨zz.2, Finset.mem_filter.mpr ⟨hz2, hmul_eq.symm⟩, rfl⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hfib (fun _ _ _ => sq_nonneg _)).trans ?_
      refine (sum_biUnion_le_of_nonneg (fun _ => sq_nonneg _)).trans ?_
      rw [Finset.sum_product, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z₁ hz₁ => ?_
      have hz₁B : z₁ ∈ gBoxAll D₀ D₁ := (Finset.mem_filter.mp hz₁).1
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hcard_z2 : (((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = m * k)).card : ℝ) ≤ 18 := by
        have hsub2 : (gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = m * k) ⊆
            (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = ((m * k : ℕ) : ℤ)) ∪
            (gBoxAll D₀ D₁).filter (fun z₂ => gCross z₁ z₂ = -((m * k : ℕ) : ℤ)) := by
          intro z₂ hz₂
          rcases Finset.mem_filter.mp hz₂ with ⟨hz2B, habs⟩
          rcases Int.natAbs_eq (gCross z₁ z₂) with hpos | hneg
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz2B, by rw [hpos, habs]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz2B, by rw [hneg, habs]⟩)
        have hc1 := card_z2_of_gCross_eq_le (by omega) hD₁₂ hz₁B ((m * k : ℕ) : ℤ)
        have hc2 := card_z2_of_gCross_eq_le (by omega) hD₁₂ hz₁B (-((m * k : ℕ) : ℤ))
        have hle := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
        exact_mod_cast hle.trans (by omega)
      have hsum_img : (∑ zz ∈ ((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = m * k)).image (fun z₂ => (z₁, z₂)),
            (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2) =
          (((gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = m * k)).card : ℝ) * (k.divisors.card : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have hconst : ∀ z₂ ∈ (gBoxAll D₀ D₁).filter (fun z₂ => (gCross z₁ z₂).natAbs = m * k),
            (((gCross z₁ z₂).natAbs / m).divisors.card : ℝ) ^ 2 = (k.divisors.card : ℝ) ^ 2 := by
          intro z₂ hz₂
          rw [(Finset.mem_filter.mp hz₂).2, Nat.mul_div_cancel_left k hm1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_img]
      exact mul_le_mul_of_nonneg_right hcard_z2 (sq_nonneg _)
    have hsum_M : ∑ k ∈ Finset.Icc 1 M, (k.divisors.card : ℝ) ^ 2 ≤
        (2 * (D₁ : ℝ) / (m : ℝ)) * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 := by
      have h1 := sum_divisors_pow_le 2 hM1
      have hM_le : (M : ℝ) ≤ 2 * (D₁ : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * D₁) m
      have hlog_le : Real.log (M : ℝ) + 1 ≤ Real.log (2 * (D₁ : ℝ)) + 1 := by
        have hle : (M : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast Nat.div_le_self (2 * D₁) m
        linarith [Real.log_le_log (by exact_mod_cast hM1) hle]
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
      have hpow4 : (Real.log (M : ℝ) + 1) ^ (2 ^ 2) ≤ (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 := by
        simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hlogM_nn hlog_le 4
      exact h1.trans (mul_le_mul hM_le hpow4 (pow_nonneg hlogM_nn _) (by positivity))
    have hZ1m_le : (Z1m.card : ℝ) ≤ 16 * (D₁ : ℝ) / (m : ℝ) := card_gBoxAll_re_dvd_le hD₀ hD₀₁ hm1
    calc ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
        ≤ ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
            gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
            (2 * ((m.divisors.card : ℝ) ^ 4) * (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = 2 * ((m.divisors.card : ℝ) ^ 4) *
            ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
              gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
              (((gCross zz.1 zz.2).natAbs / m).divisors.card : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((m.divisors.card : ℝ) ^ 4) *
            ((16 * (D₁ : ℝ) / (m : ℝ)) * (18 * ((2 * (D₁ : ℝ) / (m : ℝ)) * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4))) := by
          refine mul_le_mul_of_nonneg_left (hgroup.trans (mul_le_mul hZ1m_le
            (mul_le_mul_of_nonneg_left hsum_M (by norm_num)) (by positivity) (by positivity))) (by positivity)
      _ = 1152 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 * ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) := by ring
  have hlog_N : Real.log (2 * (N : ℝ)) + 1 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
    have hNle : N ≤ D₁ := Nat.sqrt_le_self D₁
    have hle : 2 * (N : ℝ) ≤ 4 * (D₁ : ℝ) := by
      have : (N : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hNle
      linarith
    linarith [Real.log_le_log (by positivity) hle]
  have hlog2D : Real.log (2 * (D₁ : ℝ)) + 1 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
    linarith [Real.log_le_log (by positivity) (by linarith : 2 * (D₁ : ℝ) ≤ 4 * (D₁ : ℝ))]
  have hlog2D_nn : 0 ≤ Real.log (2 * (D₁ : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁
    have h2 : (1 : ℝ) ≤ 2 * (D₁ : ℝ) := by linarith only [h1]
    linarith only [Real.log_nonneg h2]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h2 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [h1]
    linarith only [Real.log_nonneg h2]
  calc ∑ zz ∈ B, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
      ≤ ∑ m ∈ Finset.Ioc Q N, ∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
          gCross zz.1 zz.2 ≠ 0 ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re),
          (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => add_nonneg (sq_nonneg _) zero_le_one)).trans
          (sum_biUnion_le_of_nonneg (fun _ => add_nonneg (sq_nonneg _) zero_le_one))
    _ ≤ ∑ m ∈ Finset.Ioc Q N, (1152 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 *
          ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2))) := Finset.sum_le_sum hper_m
    _ = 1152 * (D₁ : ℝ) ^ 2 * (Real.log (2 * (D₁ : ℝ)) + 1) ^ 4 *
          ∑ m ∈ Finset.Ioc Q N, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 1152 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 4 *
          (32 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 16 / (Q : ℝ)) := by
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ioc Q N, ((m.divisors.card : ℝ) ^ 4 / ((m : ℝ) ^ 2)) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (sq_nonneg _)
        have hfac_nn : 0 ≤ 1152 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 4 :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (by linarith only [hlog2D_nn, hlog2D]) 4)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2D_nn hlog2D 4) (mul_nonneg (by norm_num) (sq_nonneg _)))
          ((sum_divisors_pow4_div_sq_Ioc_le hQ hN1).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2N_nn hlog_N 16) (by norm_num))
              (Nat.cast_nonneg Q))) hsum_nn hfac_nn
    _ = 36864 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (Q : ℝ) := by ring

/-! ### Section 2: Master Reduction from `OffPos` (`bonfMainS2 - bonfMainS0`) to `superGoodOffPos` -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- **Main-Term Tail Reduction (FI 1998)**:
reduces the off-diagonal main-term difference
`∑_{OffPos} αClean(N(z₁)) αClean(N(z₂)) (bonfMainS2 - bonfMainS0)`
to the clean `fullDensS2 - fullDensS0` sum over `superGoodOffPos` with `α` (not `αClean`),
at a total error cost of at most `(1 / 16) * (D₁ * √x / (576 * (Real.log x)^42))`. -/
theorem bonf_main_diff_reduce_to_superGood :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X₀ : ℝ, 16 ≤ X₀ ∧
        ∀ x : ℝ, X₀ ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            |∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              αClean (rBonf x) α zz.1.norm.toNat * αClean (rBonf x) α zz.2.norm.toNat *
                (bonfMainS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2)| ≤
            (1 / 16 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) +
            |∑ zz ∈ superGoodOffPos x δ D₀ D₁,
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                archMain k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 *
                (fullDensS2 (P0Clean x) zz.1 zz.2 - fullDensS0 (P0Clean x) zz.1 zz.2)| := by
  intro δ hδ0 hδle
  -- Choose a single large `X₀` so `Real.log x ≥ 10^4` and `(Real.log x)` beats all explicit constants.
  -- Notice `Real.exp 10000 ≤ x` ALREADY gives `10000 ≤ Real.log x`, which makes every polylog inequality explicit!
  have hX0_ge16 : (16 : ℝ) ≤ Real.exp (10 ^ 6) := by
    have h1 := Real.add_one_le_exp (10 ^ 6 : ℝ); linarith only [h1]
  refine ⟨Real.exp (10 ^ 6), hX0_ge16, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_fl hD₀₁ hD₁₂ hD₁_hi hM₀ hM₀₁ hM₁₂ hDM_hi hDM_lo _hk hα
  have hlog_ge : (10 ^ 6 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx_ge16 : (16 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (10 ^ 6 : ℝ); linarith
  set L : ℝ := Real.log x
  set δ_ang : ℝ := 1 / L ^ 44
  set P₀ : ℕ := P0Clean x
  set r : ℕ := rBonf x
  set T_τ : ℕ := ⌊L ^ 40⌋₊
  set OffPos := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
    (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
               0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  set Good := superGoodOffPos x δ D₀ D₁
  have hGood_sub : Good ⊆ OffPos := Finset.filter_subset _ _
  have hD₀_ge2 : 2 ≤ D₀ := by
    have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
      have hx2 : (2 : ℝ) ^ 4 ≤ x := by linarith
      have h4 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hx2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; exact this
      exact h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    exact (Nat.le_floor h1).trans hD₀_fl
  have hD₀_ge1 : 1 ≤ D₀ := by omega
  have hD₁_ge1 : 1 ≤ D₁ := by omega
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    push_cast at h1; exact h1.trans (Nat.floor_le hx_pos.le)
  have hD₁_le_x : (D₁ : ℝ) ≤ x := by
    have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
    nlinarith
  have hδ_pos : 0 < δ_ang := by positivity
  have hδ_le2 : δ_ang ≤ 1 / 2 := by
    dsimp only [δ_ang]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ≤ L := by linarith
    have : (2 : ℝ) ^ 44 ≤ L ^ 44 := pow_le_pow_left₀ (by norm_num) h1 44
    norm_num at this; linarith
  -- Uniform `archMain` bound on `OffPos`: `archMain ≤ 4 * √x * L / D₁`!
  have harch_bd : ∀ zz ∈ OffPos, archMain k δ_ang M₀ M₁ zz.1 zz.2 ≤ 200 * (Real.sqrt x / (D₁ : ℝ)) * L := by
    intro zz hzz
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hzz).1 with ⟨hz1, hz2⟩
    have h1 := archMain_le (k := k) (M₀ := M₀) (M₁ := M₁) hδ_pos hδ_le2 hD₀_ge1 hz1 hz2
    have hlog_ang : Real.log (2 / δ_ang) ≤ 50 * L := by
      have h2d : 2 / δ_ang = 2 * L ^ 44 := by dsimp only [δ_ang]; field_simp
      rw [h2d]
      have hle : 2 * L ^ 44 ≤ L ^ 45 := by nlinarith [pow_pos hlog_pos 44]
      have hlogL_le : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hlog_pos) (by linarith)
      calc Real.log (2 * L ^ 44) ≤ Real.log (L ^ 45) := Real.log_le_log (by positivity) hle
        _ = 45 * Real.log L := by rw [Real.log_pow]; norm_num
        _ ≤ 45 * L := by linarith
        _ ≤ 50 * L := by linarith
    have hratio : Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) ≤ 2 * (Real.sqrt x / (D₁ : ℝ)) := by
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
      have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
      have hD1_le_2D0 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁₂
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hD0_pos)]
      calc Real.sqrt (2 * (M₁ : ℝ))
          = Real.sqrt (2 * (D₁ : ℝ) * (M₁ : ℝ)) / Real.sqrt (D₁ : ℝ) := by
            rw [show 2 * (D₁ : ℝ) * (M₁ : ℝ) = (D₁ : ℝ) * (2 * (M₁ : ℝ)) by ring,
                Real.sqrt_mul hD1_pos.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hD1_pos).ne']
        _ ≤ Real.sqrt (2 * x) / Real.sqrt (D₁ : ℝ) :=
            div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * Real.sqrt x / Real.sqrt (D₁ : ℝ) := by rw [Real.sqrt_mul zero_le_two]
        _ ≤ 2 * (Real.sqrt x / (D₁ : ℝ)) * Real.sqrt (D₀ : ℝ) := by
            rw [show 2 * (Real.sqrt x / (D₁ : ℝ)) * Real.sqrt (D₀ : ℝ) =
              2 * Real.sqrt (D₀ : ℝ) * Real.sqrt x / (D₁ : ℝ) by ring,
              div_le_div_iff₀ (Real.sqrt_pos.mpr hD1_pos) hD1_pos]
            have hsqD1 : (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := (Real.mul_self_sqrt hD1_pos.le).symm
            have hD1_le_sq : Real.sqrt 2 * Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt (D₀ : ℝ) := by
              rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * Real.sqrt (D₀ : ℝ) = Real.sqrt (4 * (D₀ : ℝ)) by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
              exact Real.sqrt_le_sqrt (by linarith)
            calc Real.sqrt 2 * Real.sqrt x * (D₁ : ℝ)
                = Real.sqrt 2 * Real.sqrt x * (Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ)) := by rw [← hsqD1]
              _ = (Real.sqrt 2 * Real.sqrt (D₁ : ℝ)) * Real.sqrt (D₁ : ℝ) * Real.sqrt x := by ring
              _ ≤ (2 * Real.sqrt (D₀ : ℝ)) * Real.sqrt (D₁ : ℝ) * Real.sqrt x :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD1_le_sq (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
              _ = 2 * Real.sqrt (D₀ : ℝ) * Real.sqrt x * Real.sqrt (D₁ : ℝ) := by ring
    calc archMain k δ_ang M₀ M₁ zz.1 zz.2
        ≤ (Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)) * Real.log (2 / δ_ang) := by
          linarith [show Real.sqrt (2 * (M₁ : ℝ)) * Real.log (2 / δ_ang) / Real.sqrt (D₀ : ℝ) =
            (Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ)) * Real.log (2 / δ_ang) by ring]
      _ ≤ (2 * (Real.sqrt x / (D₁ : ℝ))) * (50 * L) :=
          mul_le_mul hratio hlog_ang (Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)) (by positivity)
      _ = 100 * (Real.sqrt x / (D₁ : ℝ)) * L := by ring
      _ ≤ 200 * (Real.sqrt x / (D₁ : ℝ)) * L := by nlinarith [show 0 ≤ (Real.sqrt x / (D₁ : ℝ)) * L by positivity]
  -- Useful polylog lower bounds for `L ≥ 10^6`
  have hL100_ge2 : (2 : ℝ) ≤ L ^ 100 := by
    have h2 : (2 : ℝ) ≤ L := by linarith only [hlog_ge]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
  have hP0_lo : (1 / 2 : ℝ) * L ^ 100 ≤ (P₀ : ℝ) := by
    have hgt : L ^ 100 - 1 < (P₀ : ℝ) := by
      have h1 := Nat.sub_one_lt_floor ((Real.log x ^ 10) ^ 10)
      have h2 : (Real.log x ^ 10) ^ 10 = L ^ 100 := by dsimp only [L]; rw [← pow_mul]
      change L ^ 100 - 1 < (⌊(Real.log x ^ 10) ^ 10⌋₊ : ℝ)
      linarith only [h1, h2]
    linarith only [hgt, hL100_ge2]
  have hP0_ge1 : 1 ≤ P₀ := by
    have : (1 : ℝ) ≤ (P₀ : ℝ) := by linarith only [hP0_lo, hL100_ge2]
    exact_mod_cast this
  have hL40_ge2 : (2 : ℝ) ≤ L ^ 40 := by
    have h2 : (2 : ℝ) ≤ L := by linarith only [hlog_ge]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ L ^ 40 := pow_le_pow_left₀ (by norm_num) h2 40
  have hTτ_lo : (1 / 2 : ℝ) * L ^ 40 ≤ (T_τ : ℝ) := by
    have hgt : L ^ 40 - 1 < (T_τ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hgt, hL40_ge2]
  have hTτ_ge1 : 1 ≤ T_τ := by
    have : (1 : ℝ) ≤ (T_τ : ℝ) := by linarith only [hTτ_lo, hL40_ge2]
    exact_mod_cast this
  have hlog4D_le : Real.log (4 * (D₁ : ℝ)) + 1 ≤ 2 * L := by
    have h4x : 4 * (D₁ : ℝ) ≤ 4 * x := by linarith only [hD₁_le_x]
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 := pow_le_pow_left₀ (by norm_num) h1 2
        rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    calc Real.log (4 * (D₁ : ℝ)) + 1 ≤ Real.log (4 * x) + 1 := by
          linarith only [Real.log_le_log (by positivity) h4x]
      _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hx_pos.ne']
      _ ≤ 2 * L := by linarith only [hlog4, hlog_ge]
  have hlogD_le : Real.log (D₁ : ℝ) + 1 ≤ 2 * L := by
    have : Real.log (D₁ : ℝ) ≤ Real.log (4 * (D₁ : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    linarith
  -- Step 1: Bonferroni truncation error `|bonfDensS2 - fullDensS2| + |bonfDensS0 - fullDensS0|`
  -- Using `r = rBonf x ≥ 200 * log L` and `N = ⌊L^4⌋₊`: `(1/4)^r ≤ L^(-200)`, `exp(...) ≤ e^12 * L^4`!
  have hBonf_err : ∑ zz ∈ OffPos,
        |αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
          archMain k δ_ang M₀ M₁ zz.1 zz.2 *
          ((bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
           (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))| ≤
      (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by
    have hr_lo : 200 * Real.log L ≤ (r : ℝ) := by
      unfold r rBonf
      have h1 : 100 * Real.log L ≤ (⌈100 * Real.log L⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have h4r_le : (1 / 4 : ℝ) ^ r ≤ L ^ (-(200 : ℝ)) := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
      have hpow : L ^ (200 : ℝ) ≤ (4 : ℝ) ^ r := by
        rw [Real.rpow_def_of_pos hlog_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ r), Real.log_pow]
        apply Real.exp_le_exp.mpr
        calc Real.log L * 200 = 200 * Real.log L := by ring
          _ ≤ (r : ℝ) * 1 := by linarith
          _ ≤ (r : ℝ) * Real.log 4 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg r)
      rw [one_div, inv_pow, Real.rpow_neg hlog_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hpow
    set N_b := ⌊L ^ 2⌋₊
    have hL2_ge2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith only [hlog_ge]
    have hNb_ge1 : 1 ≤ N_b := Nat.le_floor (by push_cast; linarith only [hL2_ge2])
    have hNb_lo : (1 / 2 : ℝ) * L ^ 2 ≤ (N_b : ℝ) := by
      have h1 := Nat.sub_one_lt_floor (L ^ 2); linarith only [h1, hL2_ge2]
    have hNb_le : (N_b : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
    have hpt_bonf : ∀ zz ∈ OffPos,
        |(bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
          (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)| ≤
        (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) * (L ^ (-(180 : ℝ))) := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨hpr, hcross_gt, _⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have h1 := mem_gBoxAll_iff.mp hz1
      have h2 := mem_gBoxAll_iff.mp hz2
      have hne1 : zz.1.norm ≠ 0 := by omega
      have hne2 : zz.2.norm ≠ 0 := by omega
      have hcross_ne : gCross zz.1 zz.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hcross_gt; omega
      have hb0 := abs_bonfDensS0_sub_fullDensS0_le P₀ r hne1 hne2
      have hb2 := abs_bonfDensS2_sub_fullDensS2_le P₀ r N_b hNb_ge1 h1.1 h2.1 hne1 hne2 hcross_ne
      have hΔ_le : ((gCross zz.1 zz.2).natAbs : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast gCross_natAbs_le hz1 hz2
      have hlogΔ : Real.log ((gCross zz.1 zz.2).natAbs : ℝ) ≤ 2 * L := by
        have h1' : Real.log ((gCross zz.1 zz.2).natAbs : ℝ) ≤ Real.log (4 * (D₁ : ℝ)) :=
          Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr hcross_ne) (by linarith only [hΔ_le, (Nat.cast_nonneg D₁ : (0 : ℝ) ≤ (D₁ : ℝ))])
        linarith only [h1', hlog4D_le]
      have hdiv_le : 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hNb_ge1)]
        have : 4 * L ≤ (1 / 2 : ℝ) * L ^ 2 := by nlinarith only [hlog_ge]
        linarith only [hlogΔ, hNb_lo, this]
      have hlogNb : Real.log (N_b : ℝ) ≤ 2 * Real.log L := by
        calc Real.log (N_b : ℝ) ≤ Real.log (L ^ 2) := Real.log_le_log (by exact_mod_cast hNb_ge1) hNb_le
          _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
      have hexp_le : Real.exp (4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ))) ≤
          Real.exp 12 * L ^ (8 : ℝ) := by
        have harg : 4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ)) ≤
            12 + 8 * Real.log L := by linarith
        calc Real.exp _ ≤ Real.exp (12 + 8 * Real.log L) := Real.exp_le_exp.mpr harg
          _ = Real.exp 12 * Real.exp (8 * Real.log L) := Real.exp_add _ _
          _ = Real.exp 12 * L ^ (8 : ℝ) := by rw [Real.rpow_def_of_pos hlog_pos]; ring_nf
      have hexp12 : Real.exp 12 ≤ L ^ (12 : ℝ) := by
        have h1' : (12 : ℝ) ≤ 12 * Real.log L := by
          have : (1 : ℝ) ≤ Real.log L := by
            have : Real.exp 1 ≤ L := le_trans Real.exp_one_lt_d9.le (by linarith)
            exact (Real.le_log_iff_exp_le hlog_pos).mpr this
          linarith
        rw [Real.rpow_def_of_pos hlog_pos, mul_comm]; exact Real.exp_le_exp.mpr h1'
      have hprod_le : (1 / 4 : ℝ) ^ r * Real.exp (4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ))) ≤
          L ^ (-(180 : ℝ)) := by
        calc (1 / 4 : ℝ) ^ r * Real.exp _
            ≤ L ^ (-(200 : ℝ)) * (L ^ (12 : ℝ) * L ^ (8 : ℝ)) :=
              mul_le_mul h4r_le (hexp_le.trans (mul_le_mul_of_nonneg_right hexp12 (Real.rpow_nonneg hlog_pos.le _)))
                (Real.exp_nonneg _) (Real.rpow_nonneg hlog_pos.le _)
          _ = L ^ (-(180 : ℝ)) := by
              rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hb0_le : |bonfDensS0 P₀ r zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2| ≤ L ^ (-(180 : ℝ)) := by
        have he4 : Real.exp 4 ≤ L ^ (20 : ℝ) := by
          have h1' : Real.exp 4 ≤ Real.exp 12 := Real.exp_le_exp.mpr (by norm_num)
          exact (h1'.trans hexp12).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        calc |bonfDensS0 P₀ r zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2|
            ≤ (1 / 4 : ℝ) ^ r * Real.exp 4 := hb0
          _ ≤ L ^ (-(200 : ℝ)) * L ^ (20 : ℝ) := mul_le_mul h4r_le he4 (Real.exp_nonneg _) (Real.rpow_nonneg hlog_pos.le _)
          _ = L ^ (-(180 : ℝ)) := by rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
      have hb2_le : |bonfDensS2 P₀ r zz.1 zz.2 - fullDensS2 P₀ zz.1 zz.2| ≤
          ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 * L ^ (-(180 : ℝ)) := by
        calc |bonfDensS2 P₀ r zz.1 zz.2 - fullDensS2 P₀ zz.1 zz.2|
            ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 *
                ((1 / 4 : ℝ) ^ r * Real.exp (4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ)))) := by
              linarith [show ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 * (1 / 4 : ℝ) ^ r *
                Real.exp (4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ))) =
                ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 *
                ((1 / 4 : ℝ) ^ r * Real.exp (4 * (2 + Real.log (N_b : ℝ) + 2 * Real.log ((gCross zz.1 zz.2).natAbs : ℝ) / (N_b : ℝ)))) by ring]
          _ ≤ ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 * L ^ (-(180 : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      have htri : |(bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
            (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)| ≤
          |bonfDensS2 P₀ r zz.1 zz.2 - fullDensS2 P₀ zz.1 zz.2| +
          |bonfDensS0 P₀ r zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2| := by
        have heq : (bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
            (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2) =
            (bonfDensS2 P₀ r zz.1 zz.2 - fullDensS2 P₀ zz.1 zz.2) -
            (bonfDensS0 P₀ r zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    have hsum_tau : ∑ zz ∈ OffPos, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        576 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 4 := by
      have hsub_ne : OffPos ⊆ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz => gCross zz.1 zz.2 ≠ 0) := by
        intro zz hzz
        rcases Finset.mem_filter.mp hzz with ⟨hpr, hgt, _⟩
        exact Finset.mem_filter.mpr ⟨hpr, fun h0 => by rw [h0, abs_zero] at hgt; omega⟩
      have h2 := sum_nonzero_gCross_divisors_pow_le 2 hD₀_ge1 hD₀₁ hD₁₂
      have hcard : (OffPos.card : ℝ) ≤ 256 * (D₁ : ℝ) ^ 2 := by
        have h1 : OffPos.card ≤ (gBoxAll D₀ D₁).card ^ 2 := by
          rw [sq, ← Finset.card_product]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have h2' := card_gBoxAll_le (D₀ := D₀) hD₁_ge1
        have h3' : OffPos.card ≤ 256 * D₁ ^ 2 := by
          calc OffPos.card ≤ (gBoxAll D₀ D₁).card ^ 2 := h1
            _ ≤ (16 * D₁) ^ 2 := Nat.pow_le_pow_left h2' 2
            _ = 256 * D₁ ^ 2 := by ring
        exact_mod_cast h3'
      have hsum_sq : ∑ zz ∈ OffPos, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤
          288 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 4 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_ne (fun _ _ _ => sq_nonneg _)).trans (h2.trans ?_)
        have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
        rw [h4]
        have hlogD_nn : 0 ≤ Real.log (D₁ : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
          linarith only [Real.log_nonneg h1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogD_nn hlogD_le 4) (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2L4 : (1 : ℝ) ≤ (2 * L) ^ 4 := one_le_pow₀ (by linarith only [hlog_ge])
      have hcard4 : (OffPos.card : ℝ) ≤ 256 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 4 := by
        calc (OffPos.card : ℝ) ≤ 256 * (D₁ : ℝ) ^ 2 := hcard
          _ = 256 * (D₁ : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ 256 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left h2L4 (mul_nonneg (by norm_num) (sq_nonneg _))
      linarith only [hsum_sq, hcard4]
    have hcoeff_bd : 200 * L * L ^ (-(180 : ℝ)) * (576 * (2 * L) ^ 4) ≤ 1 / (64 * 576 * L ^ 42) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlog_pos 42))]
      have hrew : L ^ (-(180 : ℝ)) = 1 / L ^ 180 := by
        rw [Real.rpow_neg hlog_pos.le, one_div, show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrew]
      have hL180 : (0 : ℝ) < L ^ 180 := pow_pos hlog_pos 180
      have hsimp : 200 * L * (1 / L ^ 180) * (576 * (2 * L) ^ 4) * (64 * 576 * L ^ 42) =
          (200 * 576 * 16 * 64 * 576) * L ^ 47 / L ^ 180 := by
        have h1 : L * L ^ 4 * L ^ 42 = L ^ 47 := by rw [← pow_succ', ← pow_add]
        calc 200 * L * (1 / L ^ 180) * (576 * (2 * L) ^ 4) * (64 * 576 * L ^ 42)
            = (200 * 576 * 16 * 64 * 576) * (L * L ^ 4 * L ^ 42) / L ^ 180 := by ring
          _ = (200 * 576 * 16 * 64 * 576) * L ^ 47 / L ^ 180 := by rw [h1]
      rw [hsimp, div_le_one hL180]
      have hconst : (200 * 576 * 16 * 64 * 576 : ℝ) ≤ L ^ 2 := by
        have h2 : ((10 ^ 6 : ℝ)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hlog_ge 2
        norm_num at h2 ⊢; linarith only [h2]
      have hpow : L ^ 2 * L ^ 47 ≤ L ^ 180 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
      calc (200 * 576 * 16 * 64 * 576 : ℝ) * L ^ 47
          ≤ L ^ 2 * L ^ 47 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hlog_pos.le 47)
        _ ≤ L ^ 180 := hpow
    calc ∑ zz ∈ OffPos, |αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
            archMain k δ_ang M₀ M₁ zz.1 zz.2 *
            ((bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
             (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))|
        ≤ ∑ zz ∈ OffPos, (200 * (Real.sqrt x / (D₁ : ℝ)) * L * L ^ (-(180 : ℝ)) *
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) := by
          refine Finset.sum_le_sum fun zz hzz => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (archMain_nonneg k δ_ang M₀ M₁ zz.1 zz.2)]
          have ha1 := αClean_bound r hα zz.1.norm.toNat
          have ha2 := αClean_bound r hα zz.2.norm.toNat
          have ha12 : |αClean r α zz.1.norm.toNat| * |αClean r α zz.2.norm.toNat| ≤ 1 := by
            have := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one; linarith only [this]
          have h12 := mul_le_mul ha12 (harch_bd zz hzz) (archMain_nonneg _ _ _ _ _ _) zero_le_one
          rw [one_mul] at h12
          exact (mul_le_mul h12 (hpt_bonf zz hzz) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))) hlog_pos.le)).trans_eq (by ring)
      _ = (200 * (Real.sqrt x / (D₁ : ℝ)) * L * L ^ (-(180 : ℝ))) *
            ∑ zz ∈ OffPos, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (200 * (Real.sqrt x / (D₁ : ℝ)) * L * L ^ (-(180 : ℝ))) * (576 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_tau (by positivity)
      _ = (200 * L * L ^ (-(180 : ℝ)) * (576 * (2 * L) ^ 4)) * ((D₁ : ℝ) * Real.sqrt x) := by
          have hD1ne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : D₁ ≠ 0)
          field_simp [hD1ne]
      _ ≤ (1 / (64 * 576 * L ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hcoeff_bd (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      _ = (1 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by ring
  -- Step 2: Pair-set tail `OffPos \ Good` on `fullDensS2 - fullDensS0`!
  -- Any `zz ∈ OffPos \ Good` belongs to one of 4 bad sets:
  -- (A) `T_τ < τ(|Δ|)`, (B) `∃ s > P₀, s^2 ∣ Δ`, (C) `∃ m > P₀, m ∣ z₁.re ∧ m ∣ z₂.re`, (D) `r < ω(N(z₁)) ∨ r < ω(N(z₂))` (with `τ(|Δ|) ≤ T_τ`).
  have hTail_err : ∑ zz ∈ OffPos \ Good,
        |αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
          archMain k δ_ang M₀ M₁ zz.1 zz.2 *
          (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)| ≤
      (3 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by
    set B_tau := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ T_τ < (gCross zz.1 zz.2).natAbs.divisors.card)
    set B_sq := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ ∃ s : ℕ, P₀ < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2)
    set B_re := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter (fun zz =>
      gCross zz.1 zz.2 ≠ 0 ∧ ∃ m : ℕ, P₀ < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re)
    set B_om := OffPos.filter (fun zz =>
      (gCross zz.1 zz.2).natAbs.divisors.card ≤ T_τ ∧
      (r < zz.1.norm.toNat.primeFactors.card ∨ r < zz.2.norm.toNat.primeFactors.card))
    have hsub_u : OffPos \ Good ⊆ B_tau ∪ B_sq ∪ B_re ∪ B_om := by
      intro zz hzz
      rcases Finset.mem_sdiff.mp hzz with ⟨hOff, hnotG⟩
      rcases Finset.mem_filter.mp hOff with ⟨hpr, hgt, _⟩
      have hne : gCross zz.1 zz.2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hgt; omega
      by_cases h1 : T_τ < (gCross zz.1 zz.2).natAbs.divisors.card
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpr, hne, h1⟩)))
      · by_cases h2 : ∃ s : ℕ, P₀ < s ∧ ((s ^ 2 : ℕ) : ℤ) ∣ gCross zz.1 zz.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpr, hne, h2⟩)))
        · by_cases h3 : ∃ m : ℕ, P₀ < m ∧ (m : ℤ) ∣ zz.1.re ∧ (m : ℤ) ∣ zz.2.re
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hpr, hne, h3⟩))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hOff, not_lt.mp h1, ?_⟩)
            by_contra hom
            push_neg at hom
            apply hnotG
            exact Finset.mem_filter.mpr ⟨hOff, not_lt.mp h1,
              fun s hs hd => h2 ⟨s, hs, hd⟩, fun m hm hd => h3 ⟨m, hm, hd⟩, hom.1, hom.2⟩
    have hpt_dens : ∀ zz ∈ OffPos,
        |αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
          archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)| ≤
        (200 * (Real.sqrt x / (D₁ : ℝ)) * L) * (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨hpr, hgt, _⟩
      rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
      have hne : gCross zz.1 zz.2 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hgt; omega
      have h1 := mem_gBoxAll_iff.mp hz1
      have h2 := mem_gBoxAll_iff.mp hz2
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (archMain_nonneg k δ_ang M₀ M₁ zz.1 zz.2)]
      have ha1 := αClean_bound r hα zz.1.norm.toNat
      have ha2 := αClean_bound r hα zz.2.norm.toNat
      have ha12 : |αClean r α zz.1.norm.toNat| * |αClean r α zz.2.norm.toNat| ≤ 1 := by
        have := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one; linarith only [this]
      have h12 := mul_le_mul ha12 (harch_bd zz hzz) (archMain_nonneg _ _ _ _ _ _) zero_le_one
      rw [one_mul] at h12
      have hd : |fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2| ≤
          ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 :=
        (abs_sub _ _).trans (add_le_add (abs_fullDensS2_le_divisors_sq P₀ h1.1 h2.1 hne)
          (abs_fullDensS0_le_one P₀ zz.1 zz.2))
      exact mul_le_mul h12 hd (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))) hlog_pos.le)
    -- Bound sum of `τ(|Δ|)^2 + 1` over each of `B_tau`, `B_sq`, `B_re`, `B_om` by `(D₁^2) / (10^8 * L^43)`!
    have hS_tau : ∑ zz ∈ B_tau, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by
      have h1 := sum_largeTau_divisors_sq_le hD₀_ge1 hD₀₁ hD₁₂ hTτ_ge1
      have hT2 : (1 / 4 : ℝ) * L ^ 80 ≤ (T_τ : ℝ) ^ 2 := by
        calc (1 / 4 : ℝ) * L ^ 80 = ((1 / 2 : ℝ) * L ^ 40) ^ 2 := by rw [mul_pow, ← pow_mul]; norm_num
          _ ≤ (T_τ : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hlog_pos.le 40)) hTτ_lo 2
      have hlog16 : (Real.log (D₁ : ℝ) + 1) ^ 16 ≤ (2 * L) ^ 16 := by
        have hnn : 0 ≤ Real.log (D₁ : ℝ) + 1 := by
          have hd1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
          linarith only [Real.log_nonneg hd1]
        exact pow_le_pow_left₀ hnn hlogD_le 16
      have hfrac : 576 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80) ≤ 1 / (10 ^ 8 * L ^ 43) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlog_pos 80)) (mul_pos (by norm_num) (pow_pos hlog_pos 43)), one_mul]
        have hrew : 576 * (2 * L) ^ 16 * (10 ^ 8 * L ^ 43) = (576 * 2 ^ 16 * 10 ^ 8) * L ^ 59 := by
          rw [mul_pow, show 576 * (2 ^ 16 * L ^ 16) * (10 ^ 8 * L ^ 43) = (576 * 2 ^ 16 * 10 ^ 8) * (L ^ 16 * L ^ 43) by ring, ← pow_add]
        rw [hrew]
        have hc : (576 * 2 ^ 16 * 10 ^ 8 : ℝ) ≤ (1 / 4 : ℝ) * L ^ 3 := by
          have h3 : ((10 ^ 6 : ℝ)) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
          norm_num at h3 ⊢; linarith only [h3]
        have hp : L ^ 3 * L ^ 59 ≤ L ^ 80 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
        calc (576 * 2 ^ 16 * 10 ^ 8 : ℝ) * L ^ 59
            ≤ ((1 / 4 : ℝ) * L ^ 3) * L ^ 59 := mul_le_mul_of_nonneg_right hc (pow_nonneg hlog_pos.le 59)
          _ = (1 / 4 : ℝ) * (L ^ 3 * L ^ 59) := by ring
          _ ≤ (1 / 4 : ℝ) * L ^ 80 := mul_le_mul_of_nonneg_left hp (by norm_num)
      calc ∑ zz ∈ B_tau, _ ≤ 576 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 16 / ((T_τ : ℝ) ^ 2) := h1
        _ ≤ 576 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg zero_le_two hlog_pos.le) 16))
              (mul_le_mul_of_nonneg_left hlog16 (mul_nonneg (by norm_num) (sq_nonneg _)))
              (mul_pos (by norm_num) (pow_pos hlog_pos 80)) hT2
        _ = (576 * (2 * L) ^ 16 / ((1 / 4 : ℝ) * L ^ 80)) * (D₁ : ℝ) ^ 2 := by ring
        _ ≤ (1 / (10 ^ 8 * L ^ 43)) * (D₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by ring
    have hS_sq : ∑ zz ∈ B_sq, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by
      have h1 := sum_badSq_divisors_sq_le hD₀_ge1 hD₀₁ hD₁₂ hP0_ge1
      have hlog20 : (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 ≤ (2 * L) ^ 20 := by
        have hnn : 0 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
          have hd1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
          have h4d : (1 : ℝ) ≤ 4 * (D₁ : ℝ) := by linarith only [hd1]
          linarith only [Real.log_nonneg h4d]
        exact pow_le_pow_left₀ hnn hlog4D_le 20
      have hfrac : 41472 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) ≤ 1 / (10 ^ 8 * L ^ 43) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlog_pos 100)) (mul_pos (by norm_num) (pow_pos hlog_pos 43)), one_mul]
        have hrew : 41472 * (2 * L) ^ 20 * (10 ^ 8 * L ^ 43) = (41472 * 2 ^ 20 * 10 ^ 8) * L ^ 63 := by
          rw [mul_pow, show 41472 * (2 ^ 20 * L ^ 20) * (10 ^ 8 * L ^ 43) = (41472 * 2 ^ 20 * 10 ^ 8) * (L ^ 20 * L ^ 43) by ring, ← pow_add]
        rw [hrew]
        have hc : (41472 * 2 ^ 20 * 10 ^ 8 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 4 := by
          have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
          norm_num at h4 ⊢; linarith only [h4]
        have hp : L ^ 4 * L ^ 63 ≤ L ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
        calc (41472 * 2 ^ 20 * 10 ^ 8 : ℝ) * L ^ 63
            ≤ ((1 / 2 : ℝ) * L ^ 4) * L ^ 63 := mul_le_mul_of_nonneg_right hc (pow_nonneg hlog_pos.le 63)
          _ = (1 / 2 : ℝ) * (L ^ 4 * L ^ 63) := by ring
          _ ≤ (1 / 2 : ℝ) * L ^ 100 := mul_le_mul_of_nonneg_left hp (by norm_num)
      calc ∑ zz ∈ B_sq, _ ≤ 41472 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (P₀ : ℝ) := h1
        _ ≤ 41472 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg zero_le_two hlog_pos.le) 20))
              (mul_le_mul_of_nonneg_left hlog20 (mul_nonneg (by norm_num) (sq_nonneg _)))
              (mul_pos (by norm_num) (pow_pos hlog_pos 100)) hP0_lo
        _ = (41472 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100)) * (D₁ : ℝ) ^ 2 := by ring
        _ ≤ (1 / (10 ^ 8 * L ^ 43)) * (D₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by ring
    have hS_re : ∑ zz ∈ B_re, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by
      have h1 := sum_badRe_divisors_sq_le hD₀_ge2 hD₀₁ hD₁₂ hP0_ge1
      have hlog20 : (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 ≤ (2 * L) ^ 20 := by
        have hnn : 0 ≤ Real.log (4 * (D₁ : ℝ)) + 1 := by
          have hd1 : (1 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge1
          have h4d : (1 : ℝ) ≤ 4 * (D₁ : ℝ) := by linarith only [hd1]
          linarith only [Real.log_nonneg h4d]
        exact pow_le_pow_left₀ hnn hlog4D_le 20
      have hfrac : 36864 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) ≤ 1 / (10 ^ 8 * L ^ 43) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlog_pos 100)) (mul_pos (by norm_num) (pow_pos hlog_pos 43)), one_mul]
        have hrew : 36864 * (2 * L) ^ 20 * (10 ^ 8 * L ^ 43) = (36864 * 2 ^ 20 * 10 ^ 8) * L ^ 63 := by
          rw [mul_pow, show 36864 * (2 ^ 20 * L ^ 20) * (10 ^ 8 * L ^ 43) = (36864 * 2 ^ 20 * 10 ^ 8) * (L ^ 20 * L ^ 43) by ring, ← pow_add]
        rw [hrew]
        have hc : (36864 * 2 ^ 20 * 10 ^ 8 : ℝ) ≤ (1 / 2 : ℝ) * L ^ 4 := by
          have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
          norm_num at h4 ⊢; linarith only [h4]
        have hp : L ^ 4 * L ^ 63 ≤ L ^ 100 := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hlog_ge]) (by omega)
        calc (36864 * 2 ^ 20 * 10 ^ 8 : ℝ) * L ^ 63
            ≤ ((1 / 2 : ℝ) * L ^ 4) * L ^ 63 := mul_le_mul_of_nonneg_right hc (pow_nonneg hlog_pos.le 63)
          _ = (1 / 2 : ℝ) * (L ^ 4 * L ^ 63) := by ring
          _ ≤ (1 / 2 : ℝ) * L ^ 100 := mul_le_mul_of_nonneg_left hp (by norm_num)
      calc ∑ zz ∈ B_re, _ ≤ 36864 * (D₁ : ℝ) ^ 2 * (Real.log (4 * (D₁ : ℝ)) + 1) ^ 20 / (P₀ : ℝ) := h1
        _ ≤ 36864 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg zero_le_two hlog_pos.le) 20))
              (mul_le_mul_of_nonneg_left hlog20 (mul_nonneg (by norm_num) (sq_nonneg _)))
              (mul_pos (by norm_num) (pow_pos hlog_pos 100)) hP0_lo
        _ = (36864 * (2 * L) ^ 20 / ((1 / 2 : ℝ) * L ^ 100)) * (D₁ : ℝ) ^ 2 := by ring
        _ ≤ (1 / (10 ^ 8 * L ^ 43)) * (D₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by ring
    have hS_om : ∑ zz ∈ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by
      have hcard_om : (B_om.card : ℝ) ≤ 128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / (2 ^ r : ℝ) := by
        set BadZ := (gBoxAll D₀ D₁).filter (fun z => r < z.norm.toNat.primeFactors.card)
        have hsub_om : B_om ⊆ (BadZ ×ˢ gBoxAll D₀ D₁) ∪ (gBoxAll D₀ D₁ ×ˢ BadZ) := by
          intro zz hzz
          rcases Finset.mem_filter.mp hzz with ⟨hOff, _, h1 | h2⟩
          · rcases Finset.mem_product.mp (Finset.mem_filter.mp hOff).1 with ⟨hz1, hz2⟩
            exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, h1⟩, hz2⟩)
          · rcases Finset.mem_product.mp (Finset.mem_filter.mp hOff).1 with ⟨hz1, hz2⟩
            exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hz1, Finset.mem_filter.mpr ⟨hz2, h2⟩⟩)
        have hcN : B_om.card ≤ 2 * (BadZ.card * (gBoxAll D₀ D₁).card) := by
          have h1 := (Finset.card_le_card hsub_om).trans (Finset.card_union_le _ _)
          rw [Finset.card_product, Finset.card_product, mul_comm (gBoxAll D₀ D₁).card] at h1; omega
        have hcR : (B_om.card : ℝ) ≤ 2 * ((BadZ.card : ℝ) * ((gBoxAll D₀ D₁).card : ℝ)) := by exact_mod_cast hcN
        have hBadZ := card_gBoxAll_largeOmega_le (r := r) hD₀_ge1 hD₀₁
        have hBox : ((gBoxAll D₀ D₁).card : ℝ) ≤ 16 * (D₁ : ℝ) := by exact_mod_cast card_gBoxAll_le (D₀ := D₀) hD₁_ge1
        have hlog3 : (Real.log (D₁ : ℝ) + 1) ^ 3 ≤ (2 * L) ^ 3 := by
          have hnn : 0 ≤ Real.log (D₁ : ℝ) + 1 := by
            linarith [Real.log_nonneg (by exact_mod_cast hD₁_ge1 : (1 : ℝ) ≤ (D₁ : ℝ))]
          exact pow_le_pow_left₀ hnn hlogD_le 3
        calc (B_om.card : ℝ) ≤ 2 * ((4 * (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ)) * (16 * (D₁ : ℝ))) :=
              hcR.trans (mul_le_mul_of_nonneg_left (mul_le_mul hBadZ hBox (Nat.cast_nonneg _) (by positivity)) zero_le_two)
          _ = 128 * (D₁ : ℝ) ^ 2 * (Real.log (D₁ : ℝ) + 1) ^ 3 / (2 ^ r : ℝ) := by ring
          _ ≤ 128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / (2 ^ r : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity)
      have h2r_ge : L ^ 130 ≤ (2 ^ r : ℝ) := by
        have hr_lo : 200 * Real.log L ≤ (r : ℝ) := by
          unfold r rBonf; have := Nat.le_ceil (100 * Real.log L); push_cast; linarith only [this]
        have hlog2 : (65 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos zero_lt_two r
        change L ^ 130 ≤ (2 : ℝ) ^ r
        rw [← Real.exp_log (pow_pos hlog_pos 130), Real.log_pow,
            ← Real.exp_log h2r_pos, Real.log_pow]
        apply Real.exp_le_exp.mpr
        have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hlog_ge])
        calc ((130 : ℕ) : ℝ) * Real.log L = 200 * Real.log L * (65 / 100 : ℝ) := by norm_num; ring
          _ ≤ (r : ℝ) * Real.log 2 := mul_le_mul hr_lo hlog2 (by norm_num) (Nat.cast_nonneg r)
      have hTτ_le : (T_τ : ℝ) ≤ L ^ 40 := Nat.floor_le (pow_nonneg hlog_pos.le 40)
      have hterm_om : ∀ zz ∈ B_om, ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1 ≤ 2 * L ^ 80 := by
        intro zz hzz
        have hle : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ L ^ 40 :=
          (by exact_mod_cast (Finset.mem_filter.mp hzz).2.1 : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ≤ (T_τ : ℝ)).trans hTτ_le
        have hsq : ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤ L ^ 80 := by
          calc ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 ≤ (L ^ 40) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
            _ = L ^ 80 := by rw [← pow_mul]
        have hL80 : (1 : ℝ) ≤ L ^ 80 := one_le_pow₀ (by linarith only [hlog_ge])
        linarith only [hsq, hL80]
      have hfrac : 256 * (2 * L) ^ 3 * L ^ 80 / L ^ 130 ≤ 1 / (10 ^ 8 * L ^ 43) := by
        rw [div_le_div_iff₀ (pow_pos hlog_pos 130) (mul_pos (by norm_num) (pow_pos hlog_pos 43)), one_mul]
        have hrew : 256 * (2 * L) ^ 3 * L ^ 80 * (10 ^ 8 * L ^ 43) = (256 * 8 * 10 ^ 8) * L ^ 126 := by
          have h1 : L ^ 3 * L ^ 80 * L ^ 43 = L ^ 126 := by rw [← pow_add, ← pow_add]
          calc 256 * (2 * L) ^ 3 * L ^ 80 * (10 ^ 8 * L ^ 43)
              = (256 * 8 * 10 ^ 8) * (L ^ 3 * L ^ 80 * L ^ 43) := by ring
            _ = (256 * 8 * 10 ^ 8) * L ^ 126 := by rw [h1]
        rw [hrew]
        have hc : (256 * 8 * 10 ^ 8 : ℝ) ≤ L ^ 4 := by
          have h4 : ((10 ^ 6 : ℝ)) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
          norm_num at h4 ⊢; linarith only [h4]
        calc (256 * 8 * 10 ^ 8 : ℝ) * L ^ 126 ≤ L ^ 4 * L ^ 126 := mul_le_mul_of_nonneg_right hc (pow_nonneg hlog_pos.le 126)
          _ = L ^ 130 := by rw [← pow_add]
      calc ∑ zz ∈ B_om, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)
          ≤ ∑ _zz ∈ B_om, (2 * L ^ 80) := Finset.sum_le_sum hterm_om
        _ = (B_om.card : ℝ) * (2 * L ^ 80) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (128 * (D₁ : ℝ) ^ 2 * (2 * L) ^ 3 / L ^ 130) * (2 * L ^ 80) :=
            mul_le_mul_of_nonneg_right (hcard_om.trans (div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg zero_le_two hlog_pos.le) 3))
              (pow_pos hlog_pos 130) h2r_ge))
              (mul_nonneg zero_le_two (pow_nonneg hlog_pos.le 80))
        _ = (256 * (2 * L) ^ 3 * L ^ 80 / L ^ 130) * (D₁ : ℝ) ^ 2 := by ring
        _ ≤ (1 / (10 ^ 8 * L ^ 43)) * (D₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = (D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43) := by ring
    -- Combine the 4 bad-set sums!
    have hsum_4 : ∑ zz ∈ OffPos \ Good, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) ≤
        4 * ((D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43)) := by
      let f : GaussianInt × GaussianInt → ℝ := fun zz => ((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1
      have hf_nn : ∀ zz, 0 ≤ f zz := fun _ => add_nonneg (sq_nonneg _) zero_le_one
      have hu1 : ∑ zz ∈ OffPos \ Good, f zz ≤ ∑ zz ∈ B_tau ∪ B_sq ∪ B_re ∪ B_om, f zz :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun zz _ _ => hf_nn zz)
      have hu2 : ∑ zz ∈ B_tau ∪ B_sq ∪ B_re ∪ B_om, f zz ≤
          ∑ zz ∈ B_tau ∪ B_sq ∪ B_re, f zz + ∑ zz ∈ B_om, f zz :=
        sum_union_le_of_nonneg hf_nn
      have hu3 : ∑ zz ∈ B_tau ∪ B_sq ∪ B_re, f zz ≤
          ∑ zz ∈ B_tau ∪ B_sq, f zz + ∑ zz ∈ B_re, f zz :=
        sum_union_le_of_nonneg hf_nn
      have hu4 : ∑ zz ∈ B_tau ∪ B_sq, f zz ≤
          ∑ zz ∈ B_tau, f zz + ∑ zz ∈ B_sq, f zz :=
        sum_union_le_of_nonneg hf_nn
      linarith only [hu1, hu2, hu3, hu4, hS_tau, hS_sq, hS_re, hS_om]
    calc ∑ zz ∈ OffPos \ Good, |αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
            archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)|
        ≤ ∑ zz ∈ OffPos \ Good, ((200 * (Real.sqrt x / (D₁ : ℝ)) * L) *
            (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1)) :=
          Finset.sum_le_sum fun zz hzz => hpt_dens zz (Finset.mem_sdiff.mp hzz).1
      _ = (200 * (Real.sqrt x / (D₁ : ℝ)) * L) *
            ∑ zz ∈ OffPos \ Good, (((gCross zz.1 zz.2).natAbs.divisors.card : ℝ) ^ 2 + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (200 * (Real.sqrt x / (D₁ : ℝ)) * L) * (4 * ((D₁ : ℝ) ^ 2 / (10 ^ 8 * L ^ 43))) :=
          mul_le_mul_of_nonneg_left hsum_4 (by positivity)
      _ = (800 / 10 ^ 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / L ^ 42) := by
          have hD1ne : (D₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : D₁ ≠ 0)
          have hLne : L ≠ 0 := hlog_pos.ne'
          have hL43 : L ^ 43 = L * L ^ 42 := pow_succ' L 42
          have hL42ne : L ^ 42 ≠ 0 := pow_ne_zero 42 hLne
          rw [hL43]; field_simp [hD1ne, hLne, hL42ne]; ring
      _ ≤ (3 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) := by
          have hnn : 0 ≤ (D₁ : ℝ) * Real.sqrt x / L ^ 42 :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hlog_pos.le 42)
          have hnum : (800 / 10 ^ 8 : ℝ) ≤ (3 / 64 : ℝ) / 576 := by norm_num
          have heq : (3 / 64 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * L ^ 42)) =
              ((3 / 64 : ℝ) / 576) * ((D₁ : ℝ) * Real.sqrt x / L ^ 42) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hnum hnn
  -- Step 3: On `Good`, `αClean r α zz.i.norm.toNat = α zz.i.norm.toNat` identically!
  have hGood_eq : ∑ zz ∈ Good, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2) =
      ∑ zz ∈ Good, α zz.1.norm.toNat * α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2) := by
    refine Finset.sum_congr rfl fun zz hzz => ?_
    have hmem := (Finset.mem_filter.mp hzz).2
    unfold αClean
    rw [if_pos hmem.2.2.2.1, if_pos hmem.2.2.2.2]
  -- Assemble the 3-way triangle inequality!
  have hsplit : ∑ zz ∈ OffPos, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        (bonfMainS2 P₀ r k δ_ang M₀ M₁ zz.1 zz.2 - bonfMainS0 P₀ r k δ_ang M₀ M₁ zz.1 zz.2) =
      (∑ zz ∈ OffPos, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 *
        ((bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
         (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))) +
      (∑ zz ∈ OffPos \ Good, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)) +
      (∑ zz ∈ Good, α zz.1.norm.toNat * α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)) := by
    rw [← hGood_eq, add_assoc, Finset.sum_sdiff hGood_sub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun zz _ => ?_
    rw [bonfMainS2_eq_archMain_mul, bonfMainS0_eq_archMain_mul]; ring
  rw [hsplit]
  have h1 := abs_add_le
    ((∑ zz ∈ OffPos, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 *
        ((bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
         (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))) +
      (∑ zz ∈ OffPos \ Good, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)))
    (∑ zz ∈ Good, α zz.1.norm.toNat * α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))
  have h2 := abs_add_le
    (∑ zz ∈ OffPos, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 *
        ((bonfDensS2 P₀ r zz.1 zz.2 - bonfDensS0 P₀ r zz.1 zz.2) -
         (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2)))
    (∑ zz ∈ OffPos \ Good, αClean r α zz.1.norm.toNat * αClean r α zz.2.norm.toNat *
        archMain k δ_ang M₀ M₁ zz.1 zz.2 * (fullDensS2 P₀ zz.1 zz.2 - fullDensS0 P₀ zz.1 zz.2))
  have ha := (Finset.abs_sum_le_sum_abs _ _).trans hBonf_err
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans hTail_err
  linarith

/-! ### Section 3: Exact Local Factorization of `fullDensS2 - fullDensS0` on `superGoodOffPos` -/

/-- Non-Jacobi part of `localF2 P₀ z₁ z₂ p` at an odd prime `p ≤ P₀`:
replaces `(1 - 1/p) * (1 + (z₁.re * z₂.re / p))` by `(1 - 1/p)` when `p ∥ Δ` and `p ∤ z₁.re`. -/
noncomputable def localF2NonJac (P₀ : ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) : ℝ :=
  if padicValNat p (gCross z₁ z₂).natAbs = 1 ∧ ¬ (p : ℤ) ∣ z₁.re then
    1 - 1 / (p : ℝ)
  else
    localF2 P₀ z₁ z₂ p

/-- Clean odd squarefree part of `|gCross z₁ z₂|`: product of odd primes `p ∥ |gCross|` with `p ∤ z₁.re`. -/
noncomputable def qClean (z₁ z₂ : GaussianInt) : ℕ :=
  ∏ p ∈ (gCross z₁ z₂).natAbs.primeFactors.filter
    (fun p => Odd p ∧ padicValNat p (gCross z₁ z₂).natAbs = 1 ∧ ¬ (p : ℤ) ∣ z₁.re), p

/-- Bad odd prime-power part of `|gCross z₁ z₂|`: product of `p^{v_p(|gCross|)}` for odd primes `p`
with `p^2 ∣ |gCross|` or `p ∣ z₁.re`. -/
noncomputable def bBad (z₁ z₂ : GaussianInt) : ℕ :=
  ∏ p ∈ (gCross z₁ z₂).natAbs.primeFactors.filter
    (fun p => Odd p ∧ (2 ≤ padicValNat p (gCross z₁ z₂).natAbs ∨ (p : ℤ) ∣ z₁.re)),
    p ^ padicValNat p (gCross z₁ z₂).natAbs

/-- Purely multiplicative Jacobi weight on clean primes `p ∣ d`:
`(1 - 1 / p)` for all `p` (both `p ≤ P₀` and `p > P₀`!). -/
noncomputable def jacWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))

/-- Product of pairwise-coprime natural numbers dividing `N` divides `N`. -/
private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → ℕ} {N : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ N) :
    (∏ a ∈ s, f a) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun x hx y hy hne => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)
          (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

/-- Exact `bBad` bound on `superGoodOffPos`: `bBad z₁ z₂ ≤ P₀ ^ 4`! -/
theorem bBad_le_pow_four {P₀ : ℕ} (hP₀ : 1 ≤ P₀) {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hcross : gCross z₁ z₂ ≠ 0)
    (hsq : ∀ s : ℕ, P₀ < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂)
    (hre : ∀ m : ℕ, P₀ < m → ¬ ((m : ℤ) ∣ z₁.re ∧ (m : ℤ) ∣ z₂.re)) :
    bBad z₁ z₂ ≤ P₀ ^ 4 := by
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_ne : Δ ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  set S_sq := Δ.primeFactors.filter (fun p => Odd p ∧ 2 ≤ padicValNat p Δ)
  set S_re := Δ.primeFactors.filter (fun p => Odd p ∧ padicValNat p Δ = 1 ∧ (p : ℤ) ∣ z₁.re)
  have hdisj : Disjoint S_sq S_re := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h2).2.2.1; omega
  have hunion : Δ.primeFactors.filter (fun p => Odd p ∧ (2 ≤ padicValNat p Δ ∨ (p : ℤ) ∣ z₁.re)) =
      S_sq ∪ S_re := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, S_sq, S_re]
    constructor
    · rintro ⟨hp, hodd, h2 | hre1⟩
      · exact Or.inl ⟨hp, hodd, h2⟩
      · by_cases h2' : 2 ≤ padicValNat p Δ
        · exact Or.inl ⟨hp, hodd, h2'⟩
        · have hge1 : 1 ≤ padicValNat p Δ := by
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hdvd := Nat.dvd_of_mem_primeFactors hp
            rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpp]
            exact (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using hdvd)
          exact Or.inr ⟨hp, hodd, by omega, hre1⟩
    · rintro (⟨hp, hodd, h2⟩ | ⟨hp, hodd, _, hre1⟩)
      · exact ⟨hp, hodd, Or.inl h2⟩
      · exact ⟨hp, hodd, Or.inr hre1⟩
  have hprod_eq : bBad z₁ z₂ = (∏ p ∈ S_sq, p ^ padicValNat p Δ) * (∏ p ∈ S_re, p) := by
    unfold bBad; rw [hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2.1, pow_one]
  -- Bound `∏_{S_sq} p^{v_p(Δ)} ≤ P₀ ^ 3`: let `s = ∏_{S_sq} p^{v_p(Δ)/2}`, then `s^2 ∣ Δ` so `s ≤ P₀`,
  -- and `v_p(Δ) ≤ 3 * (v_p(Δ) / 2)` for all `v_p(Δ) ≥ 2`!
  have hsq_le : ∏ p ∈ S_sq, p ^ padicValNat p Δ ≤ P₀ ^ 3 := by
    set s := ∏ p ∈ S_sq, p ^ (padicValNat p Δ / 2)
    have hs2_dvd : s ^ 2 ∣ Δ := by
      have h1 : s ^ 2 = ∏ p ∈ S_sq, p ^ (2 * (padicValNat p Δ / 2)) := by
        dsimp only [s]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      rw [h1]
      refine nat_prod_dvd_of_pairwise_coprime ?_ ?_
      · intro p hp q hq hne
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hle : 2 * (padicValNat p Δ / 2) ≤ Δ.factorization p := by
          rw [Nat.factorization_def _ hpp, ← Nat.padicValNat_def]; omega
        exact (hpp.pow_dvd_iff_le_factorization hΔ_ne).mpr hle
    have hs_le : s ≤ P₀ := by
      by_contra hgt; push_neg at hgt
      exact hsq s hgt (Int.natCast_dvd.mpr hs2_dvd)
    calc ∏ p ∈ S_sq, p ^ padicValNat p Δ
        ≤ ∏ p ∈ S_sq, p ^ (3 * (padicValNat p Δ / 2)) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2.2
          exact Nat.pow_le_pow_right hpp.pos (by omega)
      _ = s ^ 3 := by
          dsimp only [s]; rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      _ ≤ P₀ ^ 3 := Nat.pow_le_pow_left hs_le 3
  -- Bound `∏_{S_re} p ≤ P₀`: every `p ∈ S_re` divides both `z₁.re` and `z₂.re` (since `z₁` is primitive and `p ∣ Δ`)!
  have hre_le : ∏ p ∈ S_re, p ≤ P₀ := by
    set m := ∏ p ∈ S_re, p
    have hm_dvd1 : (m : ℤ) ∣ z₁.re := by
      have : m ∣ z₁.re.natAbs := nat_prod_dvd_of_pairwise_coprime
        (fun p hp q hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hne)
        (fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2.2.2)
      exact Int.natCast_dvd.mpr this
    have hm_dvd2 : (m : ℤ) ∣ z₂.re := by
      have : m ∣ z₂.re.natAbs := nat_prod_dvd_of_pairwise_coprime
        (fun p hp q hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hne)
        (fun p hp => by
          have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
          have hdΔ : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          have hdre1 : (p : ℤ) ∣ z₁.re := (Finset.mem_filter.mp hp).2.2.2
          have hndim1 : ¬ (p : ℤ) ∣ z₁.im := by
            intro hdim1
            have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hdre1) (Int.natCast_dvd.mp hdim1)
            rw [hz₁] at hg; exact hpp.not_dvd_one hg
          have hprod : (p : ℤ) ∣ z₁.im * z₂.re := by
            have hid : z₁.im * z₂.re = z₁.re * z₂.im - gCross z₁ z₂ := by unfold gCross; ring
            rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hdre1 _) hdΔ
          exact Int.natCast_dvd.mp ((hpZ.dvd_or_dvd hprod).resolve_left hndim1))
      exact Int.natCast_dvd.mpr this
    by_contra hgt; push_neg at hgt
    exact hre m hgt ⟨hm_dvd1, hm_dvd2⟩
  rw [hprod_eq, show P₀ ^ 4 = P₀ ^ 3 * P₀ by ring]
  exact Nat.mul_le_mul hsq_le hre_le

/-- If a natural prime `p` divides `∏ a ∈ s, f a`, then `p ∣ f a` for some `a ∈ s`. -/
private lemma nat_prime_dvd_finset_prod {ι : Type*} [DecidableEq ι]
    {p : ℕ} (hp : p.Prime) {s : Finset ι} {f : ι → ℕ}
    (hd : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  induction s using Finset.induction_on with
  | empty => simp at hd; exact absurd hd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨b, hb, hdb⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hdb⟩

/-- Exact Euler-product expansion of `fullDensS2 - fullDensS0` into:
1. the `d = 1` pure `p ≤ P₀` difference `∏_{p ≤ P₀} localF2NonJac - ∏_{p ≤ P₀} localF0`, plus
2. the `d > 1` Jacobi sum over `d ∈ (qClean z₁ z₂).divisors.filter (1 < ·)`! -/
theorem fullDensS2_sub_fullDensS0_expand {P₀ : ℕ} {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) (hcross : gCross z₁ z₂ ≠ 0)
    (hsq : ∀ s : ℕ, P₀ < s → ¬ ((s ^ 2 : ℕ) : ℤ) ∣ gCross z₁ z₂)
    (hre : ∀ m : ℕ, P₀ < m → ¬ ((m : ℤ) ∣ z₁.re ∧ (m : ℤ) ∣ z₂.re)) :
    fullDensS2 P₀ z₁ z₂ - fullDensS0 P₀ z₁ z₂ =
      ((∏ p ∈ oddPrimesLe P₀, localF2NonJac P₀ z₁ z₂ p) - (∏ p ∈ oddPrimesLe P₀, localF0 P₀ z₁ z₂ p)) +
      ∑ d ∈ (qClean z₁ z₂).divisors.filter (fun d => 1 < d),
        (∏ p ∈ oddPrimesLe P₀ \ d.primeFactors, localF2NonJac P₀ z₁ z₂ p) *
          jacWeight d * (jacobiSym (z₁.re * z₂.re) d : ℝ) := by
  set Δ := (gCross z₁ z₂).natAbs
  have hΔ_ne : Δ ≠ 0 := Int.natAbs_ne_zero.mpr hcross
  set Pclean := Δ.primeFactors.filter (fun p => Odd p ∧ padicValNat p Δ = 1 ∧ ¬ (p : ℤ) ∣ z₁.re)
  set Psm_clean := Pclean.filter (fun p => p ≤ P₀)
  set Pbg_clean := Pclean.filter (fun p => P₀ < p)
  -- Step 1: Every `p ∈ bigOddPrimes P₀ z₁ z₂` belongs to `Pbg_clean` (and conversely)!
  have hbig_eq : bigOddPrimes P₀ z₁ z₂ = Pbg_clean := by
    ext p; simp only [bigOddPrimes, Pbg_clean, Pclean, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hodd, hgt⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have he1 : padicValNat p Δ = 1 := by
        have hge1 : 1 ≤ padicValNat p Δ := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ hpp]
          exact (hpp.pow_dvd_iff_le_factorization hΔ_ne).mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
        have hlt2 : padicValNat p Δ < 2 := by
          by_contra h2; push_neg at h2
          have hd2 : p ^ 2 ∣ Δ := by
            rw [hpp.pow_dvd_iff_le_factorization hΔ_ne, Nat.factorization_def _ hpp, ← Nat.padicValNat_def]; exact h2
          exact hsq p hgt (Int.natCast_dvd.mpr hd2)
        omega
      have hre1 : ¬ (p : ℤ) ∣ z₁.re := by
        intro hd1
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
        have hndim1 : ¬ (p : ℤ) ∣ z₁.im := by
          intro hdim1
          have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hdim1)
          rw [hz₁] at hg; exact hpp.not_dvd_one hg
        have hdΔ : (p : ℤ) ∣ gCross z₁ z₂ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
        have hd2 : (p : ℤ) ∣ z₂.re := (hpZ.dvd_or_dvd (by
          have hid : z₁.im * z₂.re = z₁.re * z₂.im - gCross z₁ z₂ := by unfold gCross; ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hd1 _) hdΔ)).resolve_left hndim1
        exact hre p hgt ⟨hd1, hd2⟩
      exact ⟨⟨hp, hodd, he1, hre1⟩, hgt⟩
    · rintro ⟨⟨hp, hodd, _, _⟩, hgt⟩
      exact ⟨hp, hodd, hgt⟩
  -- Step 2: Expand `fullDensS2` as a sum over `S ⊆ Pclean`!
  have hS2_expand : fullDensS2 P₀ z₁ z₂ =
      ∑ S ∈ Pclean.powerset,
        (∏ p ∈ oddPrimesLe P₀ \ S, localF2NonJac P₀ z₁ z₂ p) *
          (∏ p ∈ S, (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)) := by
    unfold fullDensS2
    have hsm_sub : Psm_clean ⊆ oddPrimesLe P₀ := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hpc, hle⟩
      rcases Finset.mem_filter.mp hpc with ⟨hpf, hodd, _, _⟩
      exact mem_oddPrimesLe_iff.mpr ⟨Nat.prime_of_mem_primeFactors hpf, hodd, hle⟩
    have hsm_split : ∏ p ∈ oddPrimesLe P₀, localF2 P₀ z₁ z₂ p =
        (∏ p ∈ oddPrimesLe P₀ \ Psm_clean, localF2NonJac P₀ z₁ z₂ p) *
        (∏ p ∈ Psm_clean, (localF2NonJac P₀ z₁ z₂ p + (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ))) := by
      rw [← Finset.prod_sdiff hsm_sub]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        rcases Finset.mem_sdiff.mp hp with ⟨hpO, hpNot⟩
        have hi := mem_oddPrimesLe_iff.mp hpO
        unfold localF2NonJac
        split_ifs with hcond
        · exfalso; apply hpNot
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hi.2.1, hcond.1, hcond.2⟩, hi.2.2⟩
          refine Nat.mem_primeFactors.mpr ⟨hi.1, ?_, hΔ_ne⟩
          by_contra hnd
          have h0 : padicValNat p (gCross z₁ z₂).natAbs = 0 := by
            rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnd
          exact absurd hcond.1 (by rw [h0]; decide)
        · rfl
      · refine Finset.prod_congr rfl fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpc, hle⟩
        rcases Finset.mem_filter.mp hpc with ⟨hpf, hodd, he1, hre1⟩
        have hpp := Nat.prime_of_mem_primeFactors hpf
        rw [localF2_le_P0_of_exact_dvd hpp hodd hle hz₂ he1 hre1]
        unfold localF2NonJac
        rw [if_pos ⟨he1, hre1⟩]; ring
    have hbg_eval : ∏ p ∈ bigOddPrimes P₀ z₁ z₂, localS2Factor P₀ ∅ z₁ z₂ p =
        ∏ p ∈ Pbg_clean, (1 + (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)) := by
      rw [hbig_eq]
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hpc, hgt⟩
      rcases Finset.mem_filter.mp hpc with ⟨hpf, hodd, he1, hre1⟩
      have hpp := Nat.prime_of_mem_primeFactors hpf
      rw [localS2Factor_gt_P0_of_exact_dvd hpp hodd hgt hz₁ hz₂ he1 hre1]
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      field_simp [hp_ne]
    -- Combine `Psm_clean` and `Pbg_clean` into `Pclean` via `Finset.prod_add`!
    rw [hsm_split, hbg_eval, mul_assoc]
    have hdisj_sb : Disjoint Psm_clean Pbg_clean := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion_sb : Psm_clean ∪ Pbg_clean = Pclean := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Psm_clean, Pbg_clean]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hle : p ≤ P₀; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩
    let a_fn : ℕ → ℝ := fun p => if p ≤ P₀ then localF2NonJac P₀ z₁ z₂ p else 1
    let b_fn : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)
    have hcomb : (∏ p ∈ Psm_clean, (localF2NonJac P₀ z₁ z₂ p + b_fn p)) *
          (∏ p ∈ Pbg_clean, (1 + b_fn p)) =
        ∏ p ∈ Pclean, (b_fn p + a_fn p) := by
      rw [← hunion_sb, Finset.prod_union hdisj_sb]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        dsimp only [a_fn]; rw [if_pos (Finset.mem_filter.mp hp).2]; ring
      · refine Finset.prod_congr rfl fun p hp => ?_
        dsimp only [a_fn]; rw [if_neg (by have := (Finset.mem_filter.mp hp).2; omega)]; ring
    rw [hcomb, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS_sub : S ⊆ Pclean := Finset.mem_powerset.mp hS
    have hA_eq : (∏ p ∈ oddPrimesLe P₀ \ Psm_clean, localF2NonJac P₀ z₁ z₂ p) *
          (∏ p ∈ Pclean \ S, a_fn p) =
        ∏ p ∈ oddPrimesLe P₀ \ S, localF2NonJac P₀ z₁ z₂ p := by
      have hPclean_sdiff : ∏ p ∈ Pclean \ S, a_fn p = ∏ p ∈ Psm_clean \ S, localF2NonJac P₀ z₁ z₂ p := by
        have hdisj2 : Disjoint (Psm_clean \ S) (Pbg_clean \ S) := hdisj_sb.mono Finset.sdiff_subset Finset.sdiff_subset
        have hu2 : Pclean \ S = (Psm_clean \ S) ∪ (Pbg_clean \ S) := by
          rw [← hunion_sb, Finset.union_sdiff_distrib]
        rw [hu2, Finset.prod_union hdisj2]
        have h1 : ∏ p ∈ Psm_clean \ S, a_fn p = ∏ p ∈ Psm_clean \ S, localF2NonJac P₀ z₁ z₂ p :=
          Finset.prod_congr rfl fun p hp => by dsimp only [a_fn]; rw [if_pos (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2]
        have h2 : ∏ p ∈ Pbg_clean \ S, a_fn p = 1 :=
          Finset.prod_eq_one fun p hp => by dsimp only [a_fn]; rw [if_neg (by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2; omega)]
        rw [h1, h2, mul_one]
      rw [hPclean_sdiff, ← Finset.prod_union]
      · congr 1; ext p
        simp only [Finset.mem_union, Finset.mem_sdiff, Psm_clean, Finset.mem_filter]
        constructor
        · rintro (⟨hO, hnot⟩ | ⟨⟨hPc, hle⟩, hnotS⟩)
          · refine ⟨hO, fun hpS => hnot ⟨hS_sub hpS, (mem_oddPrimesLe_iff.mp hO).2.2⟩⟩
          · exact ⟨hsm_sub (Finset.mem_filter.mpr ⟨hPc, hle⟩), hnotS⟩
        · rintro ⟨hO, hnotS⟩
          by_cases hPc : p ∈ Pclean
          · exact Or.inr ⟨⟨hPc, (mem_oddPrimesLe_iff.mp hO).2.2⟩, hnotS⟩
          · exact Or.inl ⟨hO, fun h => hPc h.1⟩
      · rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [← hA_eq]; ring
  -- Step 3: Bijection between `S ∈ Pclean.powerset` and `d ∈ (qClean z₁ z₂).divisors` via `S ↦ ∏ p ∈ S, p`!
  have hPclean_prime : ∀ p ∈ Pclean, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hprod_primeFactors : ∀ S ⊆ Pclean, (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := hPclean_prime p (hS (Finset.mem_insert_self p s))
      have hs_sub : s ⊆ Pclean := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hPclean_prime q (hs_sub hq)).ne_zero
      rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_sub,
        Finset.singleton_union]
  have hqClean_ne : qClean z₁ z₂ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hPclean_prime p hp).ne_zero
  have hqClean_sqf : Squarefree (qClean z₁ z₂) := by
    unfold qClean
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq_r
    have hr_dvd : r ∣ ∏ p ∈ Pclean, p := dvd_trans (dvd_mul_left r r) hsq_r
    obtain ⟨p, hpP, hrp⟩ := nat_prime_dvd_finset_prod hr hr_dvd
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hPclean_prime p hpP)).mp hrp
    subst heq
    rw [← Finset.mul_prod_erase Pclean (fun x => x) hpP] at hsq_r
    have hd_er : r ∣ ∏ q ∈ Pclean.erase r, q := by
      rcases hsq_r with ⟨k, hk⟩
      have : r * (r * k) = r * ∏ q ∈ Pclean.erase r, q := by simpa [sq, mul_assoc] using hk.symm
      exact ⟨k, (mul_left_cancel₀ hr.ne_zero this).symm⟩
    obtain ⟨q, hq_er, hrq⟩ := nat_prime_dvd_finset_prod hr hd_er
    have hne : q ≠ r := (Finset.mem_erase.mp hq_er).1
    have hqp := hPclean_prime q (Finset.mem_erase.mp hq_er).2
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq).symm
  -- Split `S = ∅` (which gives `∏_{oddPrimesLe P₀} localF2NonJac`) from `S ≠ ∅` (which bijects with `d > 1`)!
  have hsplit_empty : ∑ S ∈ Pclean.powerset,
        (∏ p ∈ oddPrimesLe P₀ \ S, localF2NonJac P₀ z₁ z₂ p) *
          (∏ p ∈ S, (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)) =
      (∏ p ∈ oddPrimesLe P₀, localF2NonJac P₀ z₁ z₂ p) +
      ∑ S ∈ Pclean.powerset.filter (fun S => S.Nonempty),
        (∏ p ∈ oddPrimesLe P₀ \ S, localF2NonJac P₀ z₁ z₂ p) *
          (∏ p ∈ S, (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Pclean.powerset (fun S => S.Nonempty), add_comm]
    congr 1
    have hf : Pclean.powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩
    rw [hf, Finset.sum_singleton, Finset.sdiff_empty, Finset.prod_empty, mul_one]
  have hbij : ∑ S ∈ Pclean.powerset.filter (fun S => S.Nonempty),
        (∏ p ∈ oddPrimesLe P₀ \ S, localF2NonJac P₀ z₁ z₂ p) *
          (∏ p ∈ S, (1 - 1 / (p : ℝ)) * (jacobiSym (z₁.re * z₂.re) p : ℝ)) =
      ∑ d ∈ (qClean z₁ z₂).divisors.filter (fun d => 1 < d),
        (∏ p ∈ oddPrimesLe P₀ \ d.primeFactors, localF2NonJac P₀ z₁ z₂ p) *
          jacWeight d * (jacobiSym (z₁.re * z₂.re) d : ℝ) := by
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hSne⟩
      have hS_sub : S ⊆ Pclean := Finset.mem_powerset.mp hSp
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset S Pclean (fun x => x) hS_sub, hqClean_ne⟩, ?_⟩
      rcases hSne with ⟨p, hpS⟩
      have hpp := hPclean_prime p (hS_sub hpS)
      have h1 : p ≤ ∏ q ∈ S, q := by
        rw [← Finset.mul_prod_erase S (fun x => x) hpS]
        exact Nat.le_mul_of_pos_right p (Finset.prod_pos fun q hq => (hPclean_prime q (hS_sub (Finset.mem_erase.mp hq).2)).pos)
      exact lt_of_lt_of_le hpp.one_lt h1
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := hprod_primeFactors S₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      have h2 := hprod_primeFactors S₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
      rw [← h1, ← h2, heq]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdDiv, hd1⟩
      have hd_dvd : d ∣ qClean z₁ z₂ := (Nat.mem_divisors.mp hdDiv).1
      have hd_sqf : Squarefree d := hqClean_sqf.squarefree_of_dvd hd_dvd
      have hpf_sub : d.primeFactors ⊆ Pclean := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hd_p : p ∣ qClean z₁ z₂ := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_dvd
        obtain ⟨q, hqP, hpq⟩ := nat_prime_dvd_finset_prod hpp hd_p
        rwa [(Nat.prime_dvd_prime_iff_eq hpp (hPclean_prime q hqP)).mp hpq]
      have hpf_ne : d.primeFactors.Nonempty := by
        obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩⟩
      refine ⟨d.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hpf_sub, hpf_ne⟩, ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hd_sqf
    · intro S hS
      have hS_sub : S ⊆ Pclean := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hpf := hprod_primeFactors S hS_sub
      rw [hpf, Finset.prod_mul_distrib, mul_assoc]
      congr 1
      unfold jacWeight; rw [hpf]
      congr 1
      have hjac_prod : (jacobiSym (z₁.re * z₂.re) (∏ p ∈ S, p) : ℤ) =
          ∏ p ∈ S, jacobiSym (z₁.re * z₂.re) p := by
        clear hpf hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          have hs_sub : s ⊆ Pclean := Finset.Subset.trans (Finset.subset_insert p s) hS_sub
          have hpp := hPclean_prime p (hS_sub (Finset.mem_insert_self p s))
          haveI : NeZero p := ⟨hpp.ne_zero⟩
          haveI : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hPclean_prime q (hs_sub hq)).ne_zero⟩
          rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right, ih hs_sub]
      rw [hjac_prod]; push_cast; rfl
  rw [hS2_expand, hsplit_empty, hbij]
  unfold fullDensS0
  ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

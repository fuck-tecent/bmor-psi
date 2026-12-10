import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118Defs
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118MajorPlus
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118MajorMinus
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118MinorPlusB
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118MinorMinusB

/-!
# Shifted Type II block of Proposition 11.8 (`blk118TypeII_proof : Blk118TypeII`)

Combines the positive-shift (`b < 0`) and negative-shift (`b > 0`) Major and Minor Arc
subexponential bounds with Mellin separation (`qno`, `qks`) and dyadic box decomposition
of `T3` to establish `Blk118TypeII` with `k` depending only on `A`.
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a GoldbachMod8b
open GoldbachVaughanComp GoldbachMod8aComp

namespace TypeII

/-! ## Elementary bridges and counting helpers -/

lemma Rzf_eq_q25 (x n : ℕ) : Rzf (zcut x) n = q25 (q1n x) n := by
  unfold Rzf q25 q1n zcut
  have hiff : (∀ p ∈ n.primeFactors, Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10)) < (p : ℝ)) ↔
      (∀ p ∈ n.primeFactors, ⌊Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))⌋₊ < p) := by
    constructor <;> intro h p hp
    · exact (Nat.floor_lt (Real.exp_pos _).le).mpr (h p hp)
    · exact (Nat.floor_lt (Real.exp_pos _).le).mp (h p hp)
  by_cases hc : ∀ p ∈ n.primeFactors, ⌊Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))⌋₊ < p
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hc) h),
      ite_eq_left_iff.mpr (fun h => absurd hc h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hc),
      ite_eq_right_iff.mpr (fun h => absurd h hc)]

lemma coprime_of_q25_ne_zero {Z h n : ℕ} (hh1 : 1 ≤ h) (hhZ : h ≤ Z) (hn1 : 1 ≤ n) (hneq : q25 Z n ≠ 0) :
    Nat.Coprime n h ∧ ∀ p ∈ n.primeFactors, Z < p := by
  have hrough : ∀ p ∈ n.primeFactors, Z < p := by
    by_contra hnr
    apply hneq
    unfold q25
    exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
  refine ⟨?_, hrough⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n h)
  have hph : p ∣ h := dvd_trans hpg (Nat.gcd_dvd_right n h)
  have hn0 : n ≠ 0 := by omega
  have hlt : Z < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
  have hle : p ≤ h := Nat.le_of_dvd (by omega) hph
  omega

lemma sum_Ioc_dyadic (f : ℕ → ℂ) (U K : ℕ) :
    ∑ x ∈ Ioc U (U * 2 ^ (K + 1)), f x =
      ∑ i ∈ range (K + 1), ∑ x ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), f x := by
  induction K with
  | zero => simp [mul_comm]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : U ≤ U * 2 ^ (K + 1) := Nat.le_mul_of_pos_right U (by positivity)
    have h2 : U * 2 ^ (K + 1) ≤ U * 2 ^ (K + 1 + 1) :=
      Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Finset.sum_Ioc_consecutive f h1 h2,
      show 2 * (U * 2 ^ (K + 1)) = U * 2 ^ (K + 1 + 1) by ring]

lemma V_nonneg_le (lam : ℝ) (x r : ℕ) :
    0 ≤ (∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
        ArithmeticFunction.vonMangoldt l) ∧
    (∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
        ArithmeticFunction.vonMangoldt l) ≤ Real.log (r : ℝ) := by
  constructor
  · exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · rw [← ArithmeticFunction.vonMangoldt_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma card_spread (T : Finset ℕ) (D : ℕ) (h : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → b - a < D) :
    T.card ≤ D := by
  by_cases hT : T.Nonempty
  · set a0 := T.min' hT
    have hsub : T ⊆ Ico a0 (a0 + D) := by
      intro b hb
      have h1 : a0 ≤ b := Finset.min'_le T b hb
      have h2 := h a0 (Finset.min'_mem T hT) b hb h1
      rw [Finset.mem_Ico]; omega
    calc T.card ≤ (Ico a0 (a0 + D)).card := Finset.card_le_card hsub
      _ = D := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp

lemma pow_spread (X w : ℝ) (j1 j2 : ℕ) (h12 : j1 ≤ j2) (h1 : X ≤ (2 : ℝ) ^ j1)
    (h2 : (2 : ℝ) ^ j2 < w * X) (hw : 0 < w) : j2 - j1 < Nat.log 2 (Nat.ceil w) + 1 := by
  have hsplit : (2 : ℝ) ^ j2 = 2 ^ j1 * 2 ^ (j2 - j1) := by
    rw [← pow_add, Nat.add_sub_cancel' h12]
  have hpos : (0 : ℝ) < 2 ^ j1 := by positivity
  have h3 : (2 : ℝ) ^ (j2 - j1) < w := by
    have : (2 : ℝ) ^ j1 * 2 ^ (j2 - j1) < (2 : ℝ) ^ j1 * w := by rw [← hsplit]; nlinarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have h4 : (2 : ℝ) ^ (j2 - j1) < (Nat.ceil w : ℝ) := lt_of_lt_of_le h3 (Nat.le_ceil w)
  have h5 : 2 ^ (j2 - j1) < Nat.ceil w := by exact_mod_cast h4
  have h6 : Nat.ceil w < 2 ^ (Nat.log 2 (Nat.ceil w) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (h5.trans h6)

lemma q7f_of_half {Θ : ℝ} (hΘ : 1 / 2 ≤ Θ) : q7f Θ :=
  fun Q _ χ z hprim hre0 hre1 hL0 => (GoldbachSubexp.grh_half Q χ z hprim hre0 hre1 hL0).trans hΘ

/-! ## Pure box Cauchy-Schwarz reduction to `q68` (positive shift) and `q68_comp` (negative shift) -/

lemma pure_box_le_q68_plus {x h k M N K : ℕ} {J : Finset ℕ} {α β c : ℕ → ℂ}
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hJ1 : ∀ a ∈ jx x h k J, 1 ≤ a ∧ a < 2 ^ K)
    (hV : 0 < q27 x h k J)
    (hc : ∀ q, ‖c q‖ ≤ 1) :
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        α m * β n * (∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), c ((m * n + h) / a))‖ ≤
      q27 x h k J * ∑ j ∈ Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt (((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) *
          q68 x h k J M N α β j) := by
  let Qmax : ℤ → ℕ := fun j => ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1
  have hdecomp :
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        α m * β n * (∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n + h), c ((m * n + h) / a))) =
      ∑ j ∈ Icc (-1 : ℤ) (K : ℤ), ∑ q ∈ Icc 1 (Qmax j), c q * q8c x h k J M N α β j q := by
    have hrhs : ∀ j ∈ Icc (-1 : ℤ) (K : ℤ),
        (∑ q ∈ Icc 1 (Qmax j), c q * q8c x h k J M N α β j q) =
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          α m * β n * ∑ a ∈ jx x h k J,
            (if a ∣ m * n + h then (jv j a : ℂ) * c ((m * n + h) / a) else 0) := by
      intro j _
      unfold q8c
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ a ∈ jx x h k J, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ q ∈ Icc 1 (Qmax j),
            (if m * n + h = a * q then c q * ((jv j a : ℂ) * α m * β n) else 0)
      · apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _
        apply Finset.sum_congr rfl; intro q _
        split_ifs <;> simp
      · have hinner : ∀ a ∈ jx x h k J, ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N),
            (∑ q ∈ Icc 1 (Qmax j),
              if m * n + h = a * q then c q * ((jv j a : ℂ) * α m * β n) else 0) =
            α m * β n * (if a ∣ m * n + h then (jv j a : ℂ) * c ((m * n + h) / a) else 0) := by
          intro a ha m hm n hn
          have ha1 : 1 ≤ a := (hJ1 a ha).1
          rw [Finset.mem_Ioc] at hm hn
          have hmn1 : 1 ≤ m * n + h := by nlinarith
          have hmn_le : m * n + h ≤ 4 * M * N + h := by nlinarith
          by_cases hjv : jv j a = 0
          · simp [hjv]
          · have hq0v := q0v hjv
            by_cases hdv : a ∣ m * n + h
            · set q0 := (m * n + h) / a
              have hq0_mul : a * q0 = m * n + h := Nat.mul_div_cancel' hdv
              have hq0_ge1 : 1 ≤ q0 := by
                rcases Nat.eq_zero_or_pos q0 with h0 | hpos
                · rw [h0, mul_zero] at hq0_mul; omega
                · exact hpos
              have hq0_le : q0 ≤ Qmax j := by
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
                have hq0R : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j := by
                  rw [le_div_iff₀ h2pos]
                  have h1 : (q0 : ℝ) * (2 : ℝ) ^ j ≤ (q0 : ℝ) * (a : ℝ) :=
                    mul_le_mul_of_nonneg_left hq0v.2.1.le (Nat.cast_nonneg _)
                  have h2 : (q0 : ℝ) * (a : ℝ) = ((m * n + h : ℕ) : ℝ) := by
                    rw [mul_comm]; exact_mod_cast hq0_mul
                  have h3 : ((m * n + h : ℕ) : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) := by exact_mod_cast hmn_le
                  linarith
                have hfl : q0 ≤ ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ := Nat.le_floor hq0R
                dsimp only [Qmax]; omega
              have hq0_mem : q0 ∈ Icc 1 (Qmax j) := Finset.mem_Icc.mpr ⟨hq0_ge1, hq0_le⟩
              rw [Finset.sum_eq_single q0]
              · rw [ite_eq_left_iff.mpr (fun h' => absurd hq0_mul.symm h'),
                  ite_eq_left_iff.mpr (fun h' => absurd hdv h')]
                ring
              · intro q _ hqne
                refine ite_eq_right_iff.mpr (fun heq => absurd ?_ hqne)
                have : a * q = a * q0 := by rw [← heq, hq0_mul]
                exact Nat.eq_of_mul_eq_mul_left (by omega) this
              · intro hnot; exact absurd hq0_mem hnot
            · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hdv), mul_zero]
              apply Finset.sum_eq_zero
              intro q _
              exact ite_eq_right_iff.mpr (fun heq => absurd ⟨q, heq⟩ hdv)
        rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun m hm =>
          Finset.sum_congr rfl (fun n hn => hinner a ha m hm n hn)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hrhs]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hdv : a ∣ m * n + h
    · simp only [hdv, ite_true]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, qnj (hJ1 a ha).1 (hJ1 a ha).2,
        Complex.ofReal_one, one_mul]
    · simp [hdv]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcs : ‖∑ q ∈ Icc 1 (Qmax j), c q * q8c x h k J M N α β j q‖ ≤
      Real.sqrt (((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2) := by
    have h1 : ‖∑ q ∈ Icc 1 (Qmax j), c q * q8c x h k J M N α β j q‖ ≤
        ∑ q ∈ Icc 1 (Qmax j), (1 : ℝ) * ‖q8c x h k J M N α β j q‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hc q) (norm_nonneg _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (Qmax j)) (fun _ => (1 : ℝ))
      (fun q => ‖q8c x h k J M N α β j q‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      Nat.add_sub_cancel] at h2
    have hnn : 0 ≤ ∑ q ∈ Icc 1 (Qmax j), (1 : ℝ) * ‖q8c x h k J M N α β j q‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq : ∑ q ∈ Icc 1 (Qmax j), (1 : ℝ) * ‖q8c x h k J M N α β j q‖ ≤
        Real.sqrt (((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2) :=
      Real.le_sqrt_of_sq_le h2
    exact h1.trans hsq
  refine hcs.trans (le_of_eq ?_)
  unfold q68
  have hVpow : (q27 x h k J) ^ 2 * (q27 x h k J) ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hV]; norm_num
  have hsq : Real.sqrt (((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2) =
      Real.sqrt ((q27 x h k J) ^ 2 * (((Qmax j : ℕ) : ℝ) *
        ((q27 x h k J) ^ (-(2 : ℝ)) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2))) := by
    congr 1
    calc ((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2
        = 1 * (((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2) := by ring
      _ = ((q27 x h k J) ^ 2 * (q27 x h k J) ^ (-(2 : ℝ))) *
            (((Qmax j : ℕ) : ℝ) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2) := by rw [hVpow]
      _ = (q27 x h k J) ^ 2 * (((Qmax j : ℕ) : ℝ) *
            ((q27 x h k J) ^ (-(2 : ℝ)) * ∑ q ∈ Icc 1 (Qmax j), ‖q8c x h k J M N α β j q‖ ^ 2)) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hV.le]

lemma pure_box_le_q68_minus {x h k M N K : ℕ} {J : Finset ℕ} {α β c : ℕ → ℂ}
    (_hM : 1 ≤ M) (_hN : 1 ≤ N) (hhMN : h < M * N)
    (hJ1 : ∀ a ∈ jx x h k J, 1 ≤ a ∧ a < 2 ^ K)
    (hV : 0 < q27 x h k J)
    (hc : ∀ q, ‖c q‖ ≤ 1) :
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        α m * β n * (∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), c ((m * n - h) / a))‖ ≤
      q27 x h k J * ∑ j ∈ Icc (-1 : ℤ) (K : ℤ),
        Real.sqrt (((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) *
          q68_comp x h k J M N α β j) := by
  let Qmax : ℤ → ℕ := fun j => ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1
  let cZ : ℤ → ℂ := fun qz => if qz < 0 then c qz.natAbs else 0
  have hcZ : ∀ qz : ℤ, ‖cZ qz‖ ≤ 1 := fun qz => by
    dsimp only [cZ]; split_ifs
    · exact hc _
    · simp
  have hdecomp :
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        α m * β n * (∑ a ∈ (jx x h k J).filter (fun a => a ∣ m * n - h), c ((m * n - h) / a))) =
      ∑ j ∈ Icc (-1 : ℤ) (K : ℤ),
        ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), cZ qz * q8c_comp x h k J M N α β j qz := by
    have hrhs : ∀ j ∈ Icc (-1 : ℤ) (K : ℤ),
        (∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), cZ qz * q8c_comp x h k J M N α β j qz) =
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          α m * β n * ∑ a ∈ jx x h k J,
            (if a ∣ m * n - h then (jv j a : ℂ) * c ((m * n - h) / a) else 0) := by
      intro j _
      unfold q8c_comp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ a ∈ jx x h k J, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ),
            (if (h : ℤ) - ((m * n : ℕ) : ℤ) = (a : ℤ) * qz then cZ qz * ((jv j a : ℂ) * α m * β n) else 0)
      · apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _
        apply Finset.sum_congr rfl; intro qz _
        push_cast
        split_ifs <;> simp
      · have hinner : ∀ a ∈ jx x h k J, ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N),
            (∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ),
              if (h : ℤ) - ((m * n : ℕ) : ℤ) = (a : ℤ) * qz then cZ qz * ((jv j a : ℂ) * α m * β n) else 0) =
            α m * β n * (if a ∣ m * n - h then (jv j a : ℂ) * c ((m * n - h) / a) else 0) := by
          intro a ha m hm n hn
          have ha1 : 1 ≤ a := (hJ1 a ha).1
          rw [Finset.mem_Ioc] at hm hn
          have hmn_gt : h < m * n := lt_of_lt_of_le hhMN (Nat.mul_le_mul hm.1.le hn.1.le)
          have hmn_le : m * n - h ≤ 4 * M * N + h := by
            have : m * n ≤ 4 * M * N := by nlinarith
            omega
          by_cases hjv : jv j a = 0
          · simp [hjv]
          · have hq0v := q0v hjv
            by_cases hdv : a ∣ m * n - h
            · set q0 := (m * n - h) / a
              have hq0_mul : a * q0 = m * n - h := Nat.mul_div_cancel' hdv
              have hq0_ge1 : 1 ≤ q0 := by
                rcases Nat.eq_zero_or_pos q0 with h0 | hpos
                · rw [h0, mul_zero] at hq0_mul; omega
                · exact hpos
              have hq0_le : q0 ≤ Qmax j := by
                have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
                have hq0R : (q0 : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j := by
                  rw [le_div_iff₀ h2pos]
                  have h1 : (q0 : ℝ) * (2 : ℝ) ^ j ≤ (q0 : ℝ) * (a : ℝ) :=
                    mul_le_mul_of_nonneg_left hq0v.2.1.le (Nat.cast_nonneg _)
                  have h2 : (q0 : ℝ) * (a : ℝ) = ((m * n - h : ℕ) : ℝ) := by
                    rw [mul_comm]; exact_mod_cast hq0_mul
                  have h3 : ((m * n - h : ℕ) : ℝ) ≤ ((4 * M * N + h : ℕ) : ℝ) := by exact_mod_cast hmn_le
                  linarith
                have hfl : q0 ≤ ⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ := Nat.le_floor hq0R
                dsimp only [Qmax]; omega
              set qz0 : ℤ := -(q0 : ℤ)
              have hqz0_mem : qz0 ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ) := by
                rw [Finset.mem_Icc]; omega
              have hqz0_eq : (h : ℤ) - ((m * n : ℕ) : ℤ) = (a : ℤ) * qz0 := by
                have hcast : ((a * q0 : ℕ) : ℤ) = ((m * n - h : ℕ) : ℤ) := by exact_mod_cast hq0_mul
                rw [Nat.cast_sub hmn_gt.le] at hcast
                dsimp only [qz0]; push_cast at hcast ⊢; linarith
              have hcZ0 : cZ qz0 = c q0 := by
                dsimp only [cZ, qz0]
                rw [ite_eq_left_iff.mpr (fun h' => absurd (by omega : -(q0 : ℤ) < 0) h')]
                simp
              rw [Finset.sum_eq_single qz0]
              · rw [ite_eq_left_iff.mpr (fun h' => absurd hqz0_eq h'),
                  ite_eq_left_iff.mpr (fun h' => absurd hdv h'), hcZ0]
                ring
              · intro qz _ hqzne
                refine ite_eq_right_iff.mpr (fun heq => absurd ?_ hqzne)
                have h1 : (a : ℤ) * qz = (a : ℤ) * qz0 := by rw [← heq, hqz0_eq]
                exact mul_left_cancel₀ (by exact_mod_cast (show a ≠ 0 by omega)) h1
              · intro hnot; exact absurd hqz0_mem hnot
            · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hdv), mul_zero]
              apply Finset.sum_eq_zero
              intro qz _
              refine ite_eq_right_iff.mpr (fun heq => absurd ?_ hdv)
              have hneg : qz < 0 := by
                have hltZ : (h : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast hmn_gt
                have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
                nlinarith
              refine ⟨qz.natAbs, ?_⟩
              have hqz_cast : (qz.natAbs : ℤ) = -qz := Int.ofNat_natAbs_of_nonpos hneg.le
              have h1 : ((m * n - h : ℕ) : ℤ) = ((a * qz.natAbs : ℕ) : ℤ) := by
                rw [Nat.cast_sub hmn_gt.le, Nat.cast_mul a qz.natAbs, hqz_cast]; linarith
              exact_mod_cast h1
        rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun m hm =>
          Finset.sum_congr rfl (fun n hn => hinner a ha m hm n hn)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hrhs]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hdv : a ∣ m * n - h
    · simp only [hdv, ite_true]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, qnj (hJ1 a ha).1 (hJ1 a ha).2,
        Complex.ofReal_one, one_mul]
    · simp [hdv]
  rw [hdecomp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcard : (Icc (-(Qmax j : ℤ)) (Qmax j : ℤ)).card = 2 * Qmax j + 1 := by
    rw [Int.card_Icc]; omega
  have hcs : ‖∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), cZ qz * q8c_comp x h k J M N α β j qz‖ ≤
      Real.sqrt (((2 * Qmax j + 1 : ℕ) : ℝ) *
        ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2) := by
    have h1 : ‖∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), cZ qz * q8c_comp x h k J M N α β j qz‖ ≤
        ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), (1 : ℝ) * ‖q8c_comp x h k J M N α β j qz‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun qz _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcZ qz) (norm_nonneg _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Icc (-(Qmax j : ℤ)) (Qmax j : ℤ)) (fun _ => (1 : ℝ))
      (fun qz => ‖q8c_comp x h k J M N α β j qz‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h2
    exact h1.trans (Real.le_sqrt_of_sq_le h2)
  refine hcs.trans (le_of_eq ?_)
  unfold q68_comp
  have hVpow : (q27 x h k J) ^ 2 * (q27 x h k J) ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hV]; norm_num
  have hsq : Real.sqrt (((2 * Qmax j + 1 : ℕ) : ℝ) *
        ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2) =
      Real.sqrt ((q27 x h k J) ^ 2 * (((2 * Qmax j + 1 : ℕ) : ℝ) *
        ((q27 x h k J) ^ (-(2 : ℝ)) *
          ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2))) := by
    congr 1
    calc ((2 * Qmax j + 1 : ℕ) : ℝ) *
            ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2
        = 1 * (((2 * Qmax j + 1 : ℕ) : ℝ) *
            ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2) := by ring
      _ = ((q27 x h k J) ^ 2 * (q27 x h k J) ^ (-(2 : ℝ))) *
            (((2 * Qmax j + 1 : ℕ) : ℝ) *
            ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2) := by rw [hVpow]
      _ = (q27 x h k J) ^ 2 * (((2 * Qmax j + 1 : ℕ) : ℝ) *
            ((q27 x h k J) ^ (-(2 : ℝ)) *
            ∑ qz ∈ Icc (-(Qmax j : ℤ)) (Qmax j : ℤ), ‖q8c_comp x h k J M N α β j qz‖ ^ 2)) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hV.le]
  simp only [Qmax, Nat.cast_add, Nat.cast_one]

/-! ## Interval separation via `qks` and `qno` -/

lemma window_bound {u M N : ℕ} (hu : 16 ≤ u) (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α0 β : ℕ → ℂ} {W : ℕ → ℕ → ℂ} {Cα Cβ B_W T C_rm B_pure : ℝ}
    (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ) (hBW : 0 < B_W) (hT : 1 ≤ T) (hCrm : 0 < C_rm)
    (hBp : 0 ≤ B_pure)
    (hqks : ∀ {M' N' : ℕ}, 1 ≤ M' → 1 ≤ N' → ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
      ∀ {α' β' : ℕ → ℂ} {W' : ℕ → ℕ → ℂ} {Cα' Cβ' T' Bbox' : ℝ},
        0 ≤ Cα' → 0 ≤ Cβ' → 1 ≤ T' → 0 ≤ Bbox' →
        (∀ m ∈ Ioc M' (2 * M'), ‖α' m‖ ≤ Cα') →
        (∀ n ∈ Ioc N' (2 * N'), ‖β' n‖ ≤ Cβ') →
        (∀ m ∈ Ioc M' (2 * M'), ∀ n ∈ Ioc N' (2 * N'), ‖W' m n‖ ≤ 1) →
        (∀ ξ ∈ Set.Icc (-T') T', ‖∑ m ∈ Ioc M' (2 * M'), ∑ n ∈ Ioc N' (2 * N'),
          (α' m * (m : ℂ) ^ ((ξ : ℂ) * Complex.I)) * β' n * W' m n‖ ≤ Bbox') →
        ‖∑ m ∈ Ioc M' (2 * M'), ∑ n ∈ Ioc N' (2 * N'),
          (α' m * (m : ℂ) ^ (-(σ : ℂ))) * β' n * W' m n‖ ≤
          C_rm * Bbox' + C_rm * (M' : ℝ) * (N' : ℝ) * Cα' * Cβ' / T')
    (hα : ∀ m ∈ Ioc M (2 * M), ‖α0 m‖ ≤ Cα)
    (hβ : ∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ Cβ)
    (hW : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), ‖W m n‖ ≤ B_W)
    (hPure : ∀ (t ξ : ℝ), t ∈ Set.Icc (-T) T → ξ ∈ Set.Icc (-T) T →
      let s : ℂ := ((1 / Real.log (u : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I
      ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        (α0 m * (m : ℂ) ^ (((ξ - t : ℝ) : ℂ) * Complex.I)) * (β n * (n : ℂ) ^ (-s)) * W m n‖ ≤ B_pure) :
    ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if u < m * n ∧ m * n ≤ 2 * u then α0 m * β n * W m n else 0‖ ≤
      6 * (1 + Real.log (T * Real.log (u : ℝ))) *
        (C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * Cα * Cβ * B_W / T) +
      72 * (M : ℝ) * (N : ℝ) * Cα * Cβ * B_W * (u : ℝ) / T := by
  let W' : ℕ → ℕ → ℂ := fun m n => ((B_W : ℂ)⁻¹) * W m n
  have hW' : ∀ m ∈ Ioc M (2 * M), ∀ n ∈ Ioc N (2 * N), ‖W' m n‖ ≤ 1 := by
    intro m hm n hn
    dsimp only [W']
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBW]
    exact (inv_mul_le_iff₀ hBW).mpr (by rw [mul_one]; exact hW m hm n hn)
  have hlogu1 : 1 ≤ Real.log (u : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < u))]
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    have : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  set σ : ℝ := 1 / Real.log (u : ℝ)
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := by rw [div_le_one (by linarith)]; exact hlogu1
  set Bbox' : ℝ := C_rm * (B_pure / B_W) + C_rm * (M : ℝ) * (N : ℝ) * Cα * Cβ / T
  have hBbox'0 : 0 ≤ Bbox' := by positivity
  have hBox : ∀ t ∈ Set.Icc (-T) T,
      let s : ℂ := ((1 / Real.log (u : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I
      ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        (α0 m * (m : ℂ) ^ (-s)) * (β n * (n : ℂ) ^ (-s)) * W' m n‖ ≤ Bbox' := by
    intro t ht
    dsimp only
    set s : ℂ := ((σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let α_t : ℕ → ℂ := fun m => α0 m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)
    let β_s : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (-s)
    have hαt : ∀ m ∈ Ioc M (2 * M), ‖α_t m‖ ≤ Cα := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) (Finset.mem_Ioc.mp hm).1.le)
      dsimp only [α_t]
      rw [norm_mul, show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hmpos)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      exact hα m hm
    have hβs : ∀ n ∈ Ioc N (2 * N), ‖β_s n‖ ≤ Cβ := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      dsimp only [β_s]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
      have hre : (-s).re = -σ := by simp [s]
      rw [hre]
      have hpow : (n : ℝ) ^ (-σ) ≤ 1 := by
        have h1 : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        simpa using h1
      exact (mul_le_mul (hβ n hn) hpow (by positivity) hCβ).trans (by rw [mul_one])
    have heq_sum :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          (α0 m * (m : ℂ) ^ (-s)) * (β n * (n : ℂ) ^ (-s)) * W' m n) =
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          (α_t m * (m : ℂ) ^ (-(σ : ℂ))) * β_s n * W' m n := by
      apply Finset.sum_congr rfl; intro m hm
      have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Ioc.mp hm).1; omega)
      apply Finset.sum_congr rfl; intro n _
      dsimp only [α_t, β_s]
      have hcp : (m : ℂ) ^ (-s) = (m : ℂ) ^ (-(t : ℂ) * Complex.I) * (m : ℂ) ^ (-(σ : ℂ)) := by
        rw [← Complex.cpow_add _ _ hmne]
        congr 1; dsimp only [s]; ring
      rw [hcp]; ring
    rw [heq_sum]
    refine hqks hM hN hσ0 hσ1 hCα hCβ hT (by positivity : 0 ≤ B_pure / B_W) hαt hβs hW' ?_
    intro ξ hξ
    have heq2 :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          (α_t m * (m : ℂ) ^ ((ξ : ℂ) * Complex.I)) * β_s n * W' m n) =
        ((B_W : ℂ)⁻¹) * ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          (α0 m * (m : ℂ) ^ (((ξ - t : ℝ) : ℂ) * Complex.I)) * (β n * (n : ℂ) ^ (-s)) * W m n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Ioc.mp hm).1; omega)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      dsimp only [α_t, β_s, W']
      have hcp : (m : ℂ) ^ (-(t : ℂ) * Complex.I) * (m : ℂ) ^ ((ξ : ℂ) * Complex.I) =
          (m : ℂ) ^ (((ξ - t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ hmne]
        congr 1; push_cast; ring
      calc (α0 m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) * (m : ℂ) ^ ((ξ : ℂ) * Complex.I)) *
              (β n * (n : ℂ) ^ (-s)) * ((B_W : ℂ)⁻¹ * W m n)
          = (B_W : ℂ)⁻¹ * (α0 m * ((m : ℂ) ^ (-(t : ℂ) * Complex.I) * (m : ℂ) ^ ((ξ : ℂ) * Complex.I)) *
              (β n * (n : ℂ) ^ (-s)) * W m n) := by ring
        _ = _ := by rw [hcp]
    rw [heq2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBW,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hPure t ξ ht hξ) hBW.le
  have hno := qno hu hM hN hCα hCβ hT hBbox'0 hα hβ hW' hBox
  have hscale :
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if u < m * n ∧ m * n ≤ 2 * u then α0 m * β n * W m n else 0) =
      (B_W : ℂ) * ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        if u < m * n ∧ m * n ≤ 2 * u then α0 m * β n * W' m n else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    split_ifs
    · dsimp only [W']
      have hBWne : (B_W : ℂ) ≠ 0 := by exact_mod_cast hBW.ne'
      field_simp [hBWne]
    · simp
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBW]
  calc B_W * ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          if u < m * n ∧ m * n ≤ 2 * u then α0 m * β n * W' m n else 0‖
      ≤ B_W * (6 * (1 + Real.log (T * Real.log (u : ℝ))) * Bbox' +
          72 * (M : ℝ) * (N : ℝ) * Cα * Cβ * (u : ℝ) / T) :=
        mul_le_mul_of_nonneg_left hno hBW.le
    _ = 6 * (1 + Real.log (T * Real.log (u : ℝ))) *
          (C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * Cα * Cβ * B_W / T) +
        72 * (M : ℝ) * (N : ℝ) * Cα * Cβ * B_W * (u : ℝ) / T := by
        dsimp only [Bbox']
        field_simp [hBW.ne']

lemma Ioc_indicator_decomp {u0 x M N : ℕ} (hu0x : u0 ≤ x) (hMNx : M * N < x)
    (F : ℕ → ℕ → ℂ) :
    (M * N < u0 →
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if u0 < m * n ∧ m * n ≤ x then F m n else 0) =
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if u0 < m * n ∧ m * n ≤ 2 * u0 then F m n else 0) +
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if 2 * u0 < m * n ∧ m * n ≤ 4 * u0 then F m n else 0) -
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if x < m * n ∧ m * n ≤ 2 * x then F m n else 0) -
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if 2 * x < m * n ∧ m * n ≤ 4 * x then F m n else 0)) ∧
    (u0 ≤ M * N →
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if u0 < m * n ∧ m * n ≤ x then F m n else 0) =
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), F m n) -
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if x < m * n ∧ m * n ≤ 2 * x then F m n else 0) -
      (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N), if 2 * x < m * n ∧ m * n ≤ 4 * x then F m n else 0)) := by
  constructor
  · intro hlt
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro n hn
    rw [Finset.mem_Ioc] at hm hn
    have h4 : m * n ≤ 4 * u0 := by nlinarith
    have h4x : m * n ≤ 4 * x := by omega
    by_cases h1 : u0 < m * n <;> by_cases h2 : m * n ≤ x
    · have h3 : ¬ x < m * n := by omega
      have h5 : ¬ 2 * x < m * n := by omega
      by_cases h6 : m * n ≤ 2 * u0
      · have h7 : ¬ 2 * u0 < m * n := by omega
        simp [h1, h2, h3, h5, h6, h7]
      · have h7 : 2 * u0 < m * n := by omega
        simp [h1, h2, h3, h4, h5, h6, h7]
    · have h3 : x < m * n := by omega
      by_cases h6 : m * n ≤ 2 * u0 <;> by_cases h7 : m * n ≤ 2 * x
      · have h8 : ¬ 2 * u0 < m * n := by omega
        have h9 : ¬ 2 * x < m * n := by omega
        simp [h1, h2, h3, h6, h7, h8, h9]
      · have h8 : ¬ 2 * u0 < m * n := by omega
        have h9 : 2 * x < m * n := by omega
        simp [h1, h2, h3, h4x, h6, h7, h8, h9]
      · have h8 : 2 * u0 < m * n := by omega
        have h9 : ¬ 2 * x < m * n := by omega
        simp [h1, h2, h3, h4, h6, h7, h8, h9]
      · have h8 : 2 * u0 < m * n := by omega
        have h9 : 2 * x < m * n := by omega
        simp [h1, h2, h3, h4, h4x, h6, h7, h8, h9]
    · have h3 : ¬ 2 * u0 < m * n := by omega
      have h5 : ¬ x < m * n := by omega
      have h6 : ¬ 2 * x < m * n := by omega
      simp [h1, h3, h5, h6]
    · omega
  · intro hle
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m hm
    apply Finset.sum_congr rfl; intro n hn
    rw [Finset.mem_Ioc] at hm hn
    have hgt : u0 < m * n := lt_of_le_of_lt hle (Nat.mul_lt_mul'' hm.1 hn.1)
    have h4x : m * n ≤ 4 * x := by nlinarith
    by_cases h2 : m * n ≤ x
    · have h3 : ¬ x < m * n := by omega
      have h5 : ¬ 2 * x < m * n := by omega
      simp [hgt, h2, h3, h5]
    · have h3 : x < m * n := by omega
      by_cases h6 : m * n ≤ 2 * x
      · have h7 : ¬ 2 * x < m * n := by omega
        simp [hgt, h2, h3, h6, h7]
      · have h7 : 2 * x < m * n := by omega
        simp [hgt, h2, h3, h4x, h6, h7]

/-! ## Unified reduction from pure-box bound to `T3` bound -/

def Wshift (b : ℤ) (x h k : ℕ) (J : Finset ℕ) (lam : ℝ) (cs : ℕ → ℝ) (m n : ℕ) : ℂ :=
  ∑ a ∈ (jx x h k J).filter (fun a => a ∣ shiftNat b (m * n)),
    ((cLam lam x cs (shiftNat b (m * n) / a) : ℝ) : ℂ)

lemma norm_Wshift_le_pos {b : ℤ} {x h k M N : ℕ} {J : Finset ℕ} {lam : ℝ} {cs : ℕ → ℝ}
    (hh_eq : h = Int.natAbs b) (_hhx : h ≤ x) (hMNx : M * N ≤ x) (hhMN : h < M * N)
    (hcs : ∀ d, |cs d| ≤ 1) {m n : ℕ} (hm : m ∈ Ioc M (2 * M)) (hn : n ∈ Ioc N (2 * N)) :
    ‖Wshift b x h k J lam cs m n‖ ≤ (5 * x : ℝ) := by
  unfold Wshift
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ a ∈ (jx x h k J).filter (fun a => a ∣ shiftNat b (m * n)),
      ‖((cLam lam x cs (shiftNat b (m * n) / a) : ℝ) : ℂ)‖ ≤ 1 := by
    intro a _
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold cLam; split_ifs
    · exact hcs _
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.mem_Ioc] at hm hn
  have hmn_gt : h < m * n := lt_of_lt_of_le hhMN (Nat.mul_le_mul hm.1.le hn.1.le)
  have hsh_pos : 0 < shiftNat b (m * n) := by
    unfold shiftNat; omega
  have hsh_le : shiftNat b (m * n) ≤ 5 * x := by
    unfold shiftNat
    have hmn_le : m * n ≤ 4 * x := by nlinarith
    omega
  have hsub : (jx x h k J).filter (fun a => a ∣ shiftNat b (m * n)) ⊆ Icc 1 (5 * x) := by
    intro a ha
    have hdv := (Finset.mem_filter.mp ha).2
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos hdv hsh_pos
    have ha_le : a ≤ shiftNat b (m * n) := Nat.le_of_dvd hsh_pos hdv
    exact Finset.mem_Icc.mpr ⟨ha_pos, le_trans ha_le hsh_le⟩
  have hcard : ((jx x h k J).filter (fun a => a ∣ shiftNat b (m * n))).card ≤ 5 * x := by
    calc _ ≤ (Icc 1 (5 * x)).card := Finset.card_le_card hsub
      _ = 5 * x := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast hcard

set_option maxHeartbeats 1200000 in
lemma T3_of_pure_bound (A : ℝ) (hA : 0 < A) (k : ℕ) (hk : 1 ≤ k)
    (b : ℤ) (hb : b ≠ 0) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (lam : ℝ) (hlam : 0 < lam) (hlam8 : lam ≤ 1 / 8)
    (C_p : ℝ) (hCp : 0 < C_p) (x_p : ℕ)
    (hPure_box : ∀ (x M N : ℕ) (Jtilde : Finset ℕ) (β : ℕ → ℂ) (v0 : ℝ) (cs : ℕ → ℝ),
      x_p ≤ x → 1 ≤ M → 1 ≤ N →
      x ≤ max 4 (Nat.ceil (8 / η)) * (M * N) → M * N ≤ 2 * x →
      ((M * N : ℕ) : ℝ) ^ (min (1 / 40 : ℝ) (lam / 11)) ≤ (M : ℝ) →
      ((M * N : ℕ) : ℝ) ^ (min (1 / 40 : ℝ) (lam / 11)) ≤ (N : ℝ) →
      Jtilde ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      |v0| ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) →
      (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log ((M * N : ℕ) : ℝ)) ^ (2 : ℝ)) →
      (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime (Int.natAbs b) ∧ ∀ p ∈ n.primeFactors, q1n x < p) →
      (∀ d, |cs d| ≤ 1) →
      let α_pure : ℕ → ℂ := fun m =>
        (if m.Coprime (Int.natAbs b) then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
          q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
      ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        α_pure m * β n * Wshift b x (Int.natAbs b) k Jtilde lam cs m n‖ ≤
        C_p * ((M * N : ℕ) : ℝ) * (Real.log ((M * N : ℕ) : ℝ)) ^ (1 - (2 * max A 1 + 10) / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ J ∈ chains k (BOf x),
    ∀ cs : ℕ → ℝ, (∀ d, |cs d| ≤ 1) → (∀ d, cs d ≠ 0 → Nat.Coprime d (Int.natAbs b)) →
      ‖T3 lam η b x (AJ (lam0Of x) b J) cs‖ ≤ C * (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by
  set h := Int.natAbs b with hhdef
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  set C_eta : ℕ := max 4 (Nat.ceil (8 / η))
  have hCeta4 : 4 ≤ C_eta := le_max_left _ _
  set δ_box : ℝ := min (1 / 40 : ℝ) (lam / 11)
  set A_q : ℝ := 2 * max A 1 + 10
  obtain ⟨C_rm, hCrm, hqks⟩ := GoldbachMod8a.qks
  set D₀ : ℕ := Nat.log 2 (Nat.ceil (4 / η)) + 1
  -- Asymptotic thresholds for x
  have hev : ∀ᶠ x : ℕ in atTop,
      64 ≤ x ∧ h ≤ q1n x ∧
      (2 : ℝ) ≤ (x : ℝ) ^ (lam / 110) ∧
      2 * (C_eta : ℝ) * (4 * (h : ℝ) + 100) ≤ η * (x : ℝ) ∧
      2 * Real.log (C_eta : ℝ) ≤ Real.log (x : ℝ) ∧
      (2 : ℝ) * (C_eta : ℝ) ^ 5 ≤ (x : ℝ) ∧
      (x : ℝ) ^ (1 : ℝ) ≥ Real.log (x : ℝ) ^ (A + 10) ∧
      (1 + Real.log ((x : ℝ) ^ 4 * Real.log ((2 * x : ℕ) : ℝ))) ≤ 6 * Real.log (x : ℝ) := by
    have hlog_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hq1n_atTop : Tendsto (fun x : ℕ => Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp hlog_atTop)
    have e1 : ∀ᶠ x : ℕ in atTop, 64 ≤ x := eventually_ge_atTop 64
    have e2 : ∀ᶠ x : ℕ in atTop, h ≤ q1n x := by
      filter_upwards [hq1n_atTop.eventually (eventually_ge_atTop ((h : ℝ) + 1))] with x hx
      unfold q1n
      have : h ≤ ⌊Real.exp (Real.log (x : ℝ) ^ ((3 : ℝ) / 10))⌋₊ := Nat.le_floor (by linarith)
      exact this
    have e3 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (lam / 110) :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
    have e4 : ∀ᶠ x : ℕ in atTop, 2 * (C_eta : ℝ) * (4 * (h : ℝ) + 100) ≤ η * (x : ℝ) := by
      have ht : Tendsto (fun x : ℕ => η * (x : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hη
      exact ht.eventually (eventually_ge_atTop _)
    have e5 : ∀ᶠ x : ℕ in atTop, 2 * Real.log (C_eta : ℝ) ≤ Real.log (x : ℝ) :=
      hlog_atTop.eventually (eventually_ge_atTop _)
    have e6 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) * (C_eta : ℝ) ^ 5 ≤ (x : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
    have e7 : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ (A + 10) ≤ (x : ℝ) ^ (1 : ℝ) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 10) (by norm_num : (0 : ℝ) < 1)).bound one_pos
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (0 : ℝ)))] with x hx
      rcases hx with ⟨hx1, hx2⟩
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx2 _)] at hx1
      exact (le_abs_self _).trans hx1
    have e8 : ∀ᶠ x : ℕ in atTop,
        1 + Real.log ((x : ℝ) ^ 4 * Real.log ((2 * x : ℕ) : ℝ)) ≤ 6 * Real.log (x : ℝ) := by
      filter_upwards [hlog_atTop.eventually (eventually_ge_atTop (16 : ℝ)),
        eventually_ge_atTop 16] with x hL hx16
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hlog2 : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
      have hlog2x : Real.log ((2 * x : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hxpos.ne']; linarith
      have hlog2x_pos : 0 < Real.log ((2 * x : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * x))
      have hle_exp : Real.log ((2 * x : ℕ) : ℝ) ≤ (x : ℝ) := by
        have h2x_pos : (0 : ℝ) < ((2 * x : ℕ) : ℝ) := by positivity
        have hsq : Real.log ((2 * x : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((2 * x : ℕ) : ℝ)) := by
          rw [Real.log_sqrt h2x_pos.le]; ring
        have h1 : Real.log (Real.sqrt ((2 * x : ℕ) : ℝ)) ≤ Real.sqrt ((2 * x : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2x_pos)
        have h2 : Real.sqrt ((2 * x : ℕ) : ℝ) ≤ (x : ℝ) / 2 := by
          have hx16R : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
          rw [Real.sqrt_le_left (by positivity)]
          push_cast; nlinarith
        linarith
      have hmul : (x : ℝ) ^ 4 * Real.log ((2 * x : ℕ) : ℝ) ≤ (x : ℝ) ^ 5 := by
        calc (x : ℝ) ^ 4 * Real.log ((2 * x : ℕ) : ℝ) ≤ (x : ℝ) ^ 4 * (x : ℝ) :=
              mul_le_mul_of_nonneg_left hle_exp (by positivity)
          _ = (x : ℝ) ^ 5 := by ring
      have hlg : Real.log ((x : ℝ) ^ 4 * Real.log ((2 * x : ℕ) : ℝ)) ≤ 5 * Real.log (x : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hmul
        rw [Real.log_pow] at h1; simpa using h1
      linarith
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨x_ev, hx_ev⟩ := eventually_atTop.mp hev
  -- Combine constant
  set C_box : ℝ := (1 + 144 * C_rm) * (2 : ℝ) ^ (A_q / 2) * C_p + 1440 * C_rm + 28800
  set C_tot : ℝ := 3 * (D₀ : ℝ) * C_box + 1
  refine ⟨C_tot, by positivity, max x_p x_ev, ?_⟩
  intro x hx J hJ cs hcs _
  have hxp' : x_p ≤ x := le_trans (le_max_left _ _) hx
  have hxev' : x_ev ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx64, hh_q1n, hE2, hηx_big, hlogCeta, hCeta5, hlogApow, hlogT⟩ := hx_ev x hxev'
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  set L : ℝ := Real.log (x : ℝ)
  have hL4 : 4 ≤ L := by
    rw [Real.le_log_iff_exp_le hxpos]
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h64 : (64 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx64
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    -- wait: 3^4 = 81 > 64, use e < 2.72 so e^4 < 55 < 64!
    have he272 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
    have he4 : Real.exp 4 < 64 := by
      rw [h4]
      have h1 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he272.le 4
      norm_num at h1; linarith
    linarith
  have hLpos : 0 < L := by linarith
  have hhx : h ≤ x := by
    have hC4 : (4 : ℝ) ≤ (C_eta : ℝ) := by exact_mod_cast hCeta4
    have h1 : (h : ℝ) ≤ η * (x : ℝ) := by nlinarith
    have h2 : η * (x : ℝ) ≤ (x : ℝ) := by nlinarith
    exact_mod_cast (h1.trans h2)
  set Jtilde := chainToJtilde J
  have hJtilde : Jtilde ∈ (Finset.range (q6j x)).powersetCard (3 * k) := chainToJtilde_mem hk hJ
  have hAJ_eq : AJ (lam0Of x) b J = jx x h k Jtilde := AJ_eq_jx hJ
  set U : ℕ := Ucut lam x
  set K_box : ℕ := Nat.log 2 x
  set X_box : ℕ := U * 2 ^ (K_box + 1)
  have hU : (x : ℝ) ^ (lam / 11) ≤ (U : ℝ) := by
    have ha : (1 : ℝ) ≤ (x : ℝ) ^ (lam / 11) := Real.one_le_rpow hx1 (by positivity)
    have hsplit : (x : ℝ) ^ (lam / 10) = (x : ℝ) ^ (lam / 11) * (x : ℝ) ^ (lam / 110) := by
      rw [← Real.rpow_add hxpos]; ring_nf
    have hfl := Nat.sub_one_lt_floor ((x : ℝ) ^ (lam / 10))
    have : (x : ℝ) ^ (lam / 10) ≥ 2 * (x : ℝ) ^ (lam / 11) := by rw [hsplit]; nlinarith
    dsimp only [U]; unfold Ucut; linarith
  have hU1 : 1 ≤ U := by
    have : (1 : ℝ) ≤ (U : ℝ) := (Real.one_le_rpow hx1 (by positivity)).trans hU
    exact_mod_cast this
  have hxX : x < X_box := by
    have h1 : x < 2 ^ (K_box + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have h2 : 2 ^ (K_box + 1) ≤ X_box := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Rewrite T3 cleanly using `Rzf_eq_q25` and automatic coprimality `h ≤ q1n x`
  let Vr : ℕ → ℝ := fun r => ∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
    ArithmeticFunction.vonMangoldt l
  let α0 : ℕ → ℂ := fun m =>
    (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 (q1n x) m
  let β0 : ℕ → ℂ := fun r =>
    if r ≤ x then ((Vr r : ℝ) : ℂ) * q25 (q1n x) r else 0
  let good : ℕ → ℕ → ℂ := fun d r => α0 d * β0 r * Fv lam η b x (jx x h k Jtilde) cs (d * r)
  have hT3_eq : T3 lam η b x (AJ (lam0Of x) b J) cs =
      ∑ d ∈ Ioc U X_box, ∑ r ∈ Ioc U X_box, good d r := by
    rw [hAJ_eq]
    have hIcc : Icc (U + 1) x = Ioc U x := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have h1 : T3 lam η b x (jx x h k Jtilde) cs = ∑ d ∈ Ioc U x, ∑ r ∈ Ioc U x, good d r := by
      unfold T3
      rw [← hIcc]
      apply Finset.sum_congr rfl; intro d hd
      apply Finset.sum_congr rfl; intro r hr
      have hrx : r ≤ x := (Finset.mem_Icc.mp hr).2
      dsimp only [good, α0, β0, Vr]
      rw [ite_eq_left_iff.mpr (fun h' => absurd hrx h'), Rzf_eq_q25, Rzf_eq_q25]
      have hVcast : (∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
            ((ArithmeticFunction.vonMangoldt l : ℝ) : ℂ)) =
          ((∑ l ∈ r.divisors.filter (fun l : ℕ => (x : ℝ) ^ (lam / 10) < (l : ℝ)),
            ArithmeticFunction.vonMangoldt l : ℝ) : ℂ) := by push_cast; rfl
      rw [hVcast]
      by_cases hq25 : q25 (q1n x) d = 0
      · simp [hq25]
      · have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hdcop : d.Coprime h := (coprime_of_q25_ne_zero hh1 hh_q1n hd1 hq25).1
        rw [ite_eq_left_iff.mpr (fun h' => absurd hdcop h')]; ring
    rw [h1]
    have hsub : Ioc U x ⊆ Ioc U X_box := Finset.Ioc_subset_Ioc_right hxX.le
    calc (∑ d ∈ Ioc U x, ∑ r ∈ Ioc U x, good d r)
        = ∑ d ∈ Ioc U x, ∑ r ∈ Ioc U X_box, good d r := by
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_subset hsub; intro r hr hrn
          rw [Finset.mem_Ioc] at hr hrn
          have : ¬ r ≤ x := by omega
          simp [good, β0, this]
      _ = ∑ d ∈ Ioc U X_box, ∑ r ∈ Ioc U X_box, good d r := by
          apply Finset.sum_subset hsub; intro d hd hdn
          apply Finset.sum_eq_zero; intro r hr
          rw [Finset.mem_Ioc] at hd hdn hr
          have hgt : x < d * r := lt_of_lt_of_le (by omega : x < d) (Nat.le_mul_of_pos_right d (by omega))
          have hF0 : Fv lam η b x (jx x h k Jtilde) cs (d * r) = 0 := by
            unfold Fv
            refine ite_eq_right_iff.mpr (fun hc => ?_)
            have : (x : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hgt
            linarith [hc.2]
          simp [good, hF0]
  -- Dyadic decomposition
  let S : ℕ → ℕ → ℂ := fun i j =>
    ∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ r ∈ Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)), good d r
  have hdy : (∑ d ∈ Ioc U X_box, ∑ r ∈ Ioc U X_box, good d r) =
      ∑ i ∈ range (K_box + 1), ∑ j ∈ range (K_box + 1), S i j := by
    rw [show X_box = U * 2 ^ (K_box + 1) from rfl,
      sum_Ioc_dyadic (fun d => ∑ r ∈ Ioc U (U * 2 ^ (K_box + 1)), good d r) U K_box]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [S]
    calc (∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ r ∈ Ioc U (U * 2 ^ (K_box + 1)), good d r)
        = ∑ d ∈ Ioc (U * 2 ^ i) (2 * (U * 2 ^ i)), ∑ j ∈ range (K_box + 1),
            ∑ r ∈ Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)), good d r :=
          Finset.sum_congr rfl (fun d _ => sum_Ioc_dyadic (good d) U K_box)
      _ = _ := Finset.sum_comm
  -- Interval endpoint `u0 = ceil (η x) - 1`
  have hηx_ge18 : (18 : ℝ) ≤ η * (x : ℝ) := by
    have hC4 : (4 : ℝ) ≤ (C_eta : ℝ) := by exact_mod_cast hCeta4
    have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
    nlinarith
  set u0 : ℕ := Nat.ceil (η * (x : ℝ)) - 1
  have hu0_ge16 : 16 ≤ u0 := by
    have h1R : (18 : ℝ) ≤ (Nat.ceil (η * (x : ℝ)) : ℝ) := hηx_ge18.trans (Nat.le_ceil _)
    have h1 : 18 ≤ Nat.ceil (η * (x : ℝ)) := by exact_mod_cast h1R
    omega
  have hu0_le_x : u0 ≤ x := by
    have h1 : η * (x : ℝ) ≤ (x : ℝ) := by nlinarith
    have h2 : Nat.ceil (η * (x : ℝ)) ≤ x := Nat.ceil_le.mpr h1
    omega
  have hu0_iff : ∀ v : ℕ, (η * (x : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (x : ℝ)) ↔ (u0 < v ∧ v ≤ x) := by
    intro v
    have hceil1 : 1 ≤ Nat.ceil (η * (x : ℝ)) := by
      have : (1 : ℝ) ≤ (Nat.ceil (η * (x : ℝ)) : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
      exact_mod_cast this
    constructor
    · rintro ⟨h1, h2⟩
      have hv1 : Nat.ceil (η * (x : ℝ)) ≤ v := Nat.ceil_le.mpr h1
      have hv2 : v ≤ x := by exact_mod_cast h2
      exact ⟨by omega, hv2⟩
    · rintro ⟨h1, h2⟩
      have hv1 : Nat.ceil (η * (x : ℝ)) ≤ v := by omega
      exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hv1), by exact_mod_cast h2⟩
  -- Bound each dyadic block `S i j`
  let cond : ℕ → ℕ → Prop := fun i j =>
    η * (x : ℝ) / 4 ≤ ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) ∧
      ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) < (x : ℝ)
  set B_blk : ℝ := C_box * (x : ℝ) * L ^ (2 - A_q / 2)
  have hBblk0 : 0 ≤ B_blk := by positivity
  have hS_bd : ∀ i j, ‖S i j‖ ≤ if cond i j then B_blk else 0 := by
    intro i j
    by_cases hc : cond i j
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hc h')]
      set M := U * 2 ^ i
      set N := U * 2 ^ j
      have hM1 : 1 ≤ M := Nat.le_mul_of_pos_right U (by positivity) |>.trans' hU1
      have hN1 : 1 ≤ N := Nat.le_mul_of_pos_right U (by positivity) |>.trans' hU1
      have hMN_lt_x : M * N < x := by
        have : ((M * N : ℕ) : ℝ) < (x : ℝ) := by push_cast; exact hc.2
        exact_mod_cast this
      have hMN_le_2x : M * N ≤ 2 * x := by omega
      have hx_le_Ceta : x ≤ C_eta * (M * N) := by
        have h1 : (x : ℝ) ≤ (4 / η) * ((M * N : ℕ) : ℝ) := by
          have hlo : η * (x : ℝ) / 4 ≤ (M : ℝ) * (N : ℝ) := hc.1
          rw [Nat.cast_mul, div_mul_eq_mul_div, le_div_iff₀ hη]
          linarith [mul_comm (x : ℝ) η]
        have h2 : 4 / η ≤ (C_eta : ℝ) := by
          have : 4 / η ≤ 8 / η := by apply div_le_div_of_nonneg_right (by norm_num) hη.le
          exact this.trans ((Nat.le_ceil (8 / η)).trans (by exact_mod_cast (le_max_right 4 _)))
        have h3 : (x : ℝ) ≤ (C_eta : ℝ) * ((M * N : ℕ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        exact_mod_cast h3
      have hhMN : h < M * N := by
        have h1 : (h : ℝ) < η * (x : ℝ) / 4 := by
          have hC4 : (4 : ℝ) ≤ (C_eta : ℝ) := by exact_mod_cast hCeta4
          nlinarith
        have h2 : (h : ℝ) < ((M * N : ℕ) : ℝ) := by push_cast; linarith [hc.1]
        exact_mod_cast h2
      have hM_ge : ((M * N : ℕ) : ℝ) ^ δ_box ≤ (M : ℝ) := by
        have h1 : ((M * N : ℕ) : ℝ) ^ δ_box ≤ (x : ℝ) ^ δ_box :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMN_lt_x.le) (by positivity)
        have h2 : (x : ℝ) ^ δ_box ≤ (x : ℝ) ^ (lam / 11) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
        have h3 : (U : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right U (by positivity)
        exact h1.trans (h2.trans (hU.trans h3))
      have hN_ge : ((M * N : ℕ) : ℝ) ^ δ_box ≤ (N : ℝ) := by
        have h1 : ((M * N : ℕ) : ℝ) ^ δ_box ≤ (x : ℝ) ^ δ_box :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMN_lt_x.le) (by positivity)
        have h2 : (x : ℝ) ^ δ_box ≤ (x : ℝ) ^ (lam / 11) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _)
        have h3 : (U : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right U (by positivity)
        exact h1.trans (h2.trans (hU.trans h3))
      -- Compare L_box = log(M*N) with L = log x
      set L_box : ℝ := Real.log ((M * N : ℕ) : ℝ)
      have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM1 hN1
      have hLbox_lo : L / 2 ≤ L_box := by
        have hCpos : (0 : ℝ) < (C_eta : ℝ) := by exact_mod_cast (show 0 < C_eta by omega)
        have h1 : (x : ℝ) / (C_eta : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
          rw [div_le_iff₀ hCpos]; exact_mod_cast (hx_le_Ceta.trans_eq (mul_comm C_eta (M * N)))
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div hxpos.ne' hCpos.ne'] at h2
        linarith
      have hLbox_hi : L_box ≤ L := Real.log_le_log hMN_pos (by exact_mod_cast hMN_lt_x.le)
      have hLbox2 : 2 ≤ L_box := by linarith
      have hLbox_pos : 0 < L_box := by linarith
      -- Rewrite `S i j` as interval-restricted sum with `Wshift`
      have hS_eq : S i j =
          ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if u0 < m * n ∧ m * n ≤ x then
              α0 m * β0 n * Wshift b x h k Jtilde lam cs m n
            else 0 := by
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n _
        dsimp only [good]
        unfold Fv Wshift
        by_cases hI : u0 < m * n ∧ m * n ≤ x
        · have hI' := (hu0_iff (m * n)).mpr hI
          rw [ite_eq_left_iff.mpr (fun h' => absurd hI h'),
            ite_eq_left_iff.mpr (fun h' => absurd hI' h')]
          rw [Complex.ofReal_sum]
        · have hI' : ¬ (η * (x : ℝ) ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (x : ℝ)) :=
            fun h' => hI ((hu0_iff (m * n)).mp h')
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' hI),
            ite_eq_right_iff.mpr (fun h' => absurd h' hI'), mul_zero]
      rw [hS_eq]
      -- Verify norm/support bounds for α0, β0, Wshift
      have hα0_bd : ∀ m ∈ Ioc M (2 * M), ‖α0 m‖ ≤ 1 := by
        intro m _
        dsimp only [α0]
        rw [norm_mul, norm_mul]
        have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
        have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h3 : ‖q25 (q1n x) m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
        have h12 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        rw [mul_one] at h12
        exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
      have hβ0_bd : ∀ n ∈ Ioc N (2 * N), ‖β0 n‖ ≤ L_box ^ (2 : ℝ) := by
        intro n hn
        dsimp only [β0]
        split_ifs with hnx
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hv := V_nonneg_le lam x n
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hlog : Real.log (n : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnx)
          have hq : ‖q25 (q1n x) n‖ ≤ 1 := by unfold q25; split_ifs <;> simp
          rw [abs_of_nonneg hv.1]
          calc Vr n * ‖q25 (q1n x) n‖ ≤ L * 1 := mul_le_mul (hv.2.trans hlog) hq (norm_nonneg _) hLpos.le
            _ = L := by ring
            _ ≤ 2 * L_box := by linarith
            _ ≤ L_box ^ (2 : ℝ) := by
                have hsq : L_box ^ (2 : ℝ) = L_box * L_box := by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
                rw [hsq]
                nlinarith [hLbox2, hLbox_pos]
        · simp; positivity
      have hβ0_supp : ∀ n ∈ Ioc N (2 * N), β0 n ≠ 0 →
          n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p := by
        intro n hn hne
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        dsimp only [β0] at hne
        split_ifs at hne with hnx
        · have hqne : q25 (q1n x) n ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
          exact coprime_of_q25_ne_zero hh1 hh_q1n hn1 hqne
        · exact absurd rfl hne
      -- Pure bound for any twisted `α0`, `β_s`
      set T_mel : ℝ := (x : ℝ) ^ 4
      have hT_ge1 : 1 ≤ T_mel := one_le_pow₀ hx1
      set B_pure : ℝ := C_p * ((2 : ℝ) ^ (A_q / 2)) * (x : ℝ) * L ^ (1 - A_q / 2)
      have hBp_nn : 0 ≤ B_pure := by positivity
      have hPure_inst : ∀ (t ξ : ℝ) (σ : ℝ), 0 ≤ σ →
          t ∈ Set.Icc (-T_mel) T_mel → ξ ∈ Set.Icc (-T_mel) T_mel →
          let s : ℂ := ((σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
          ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            (α0 m * (m : ℂ) ^ (((ξ - t : ℝ) : ℂ) * Complex.I)) * (β0 n * (n : ℂ) ^ (-s)) *
              Wshift b x h k Jtilde lam cs m n‖ ≤ B_pure := by
        intro t ξ σ hσ0 ht hξ
        dsimp only
        set s : ℂ := ((σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
        have hv0 : |ξ - t| ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
          have h1 : |ξ - t| ≤ 2 * T_mel := by
            have ht' := abs_le.mpr ht
            have hξ' := abs_le.mpr hξ
            calc |ξ - t| ≤ |ξ| + |t| := abs_sub _ _
              _ ≤ T_mel + T_mel := by linarith
              _ = 2 * T_mel := by ring
          have h2 : 2 * T_mel ≤ ((M * N : ℕ) : ℝ) ^ (5 : ℝ) := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hxC : (x : ℝ) ≤ (C_eta : ℝ) * ((M * N : ℕ) : ℝ) := by exact_mod_cast hx_le_Ceta
            have hC5x : (2 : ℝ) * (C_eta : ℝ) ^ 5 ≤ (x : ℝ) := hCeta5
            have hx5 : 2 * (x : ℝ) ^ 4 * (C_eta : ℝ) ^ 5 ≤ (x : ℝ) ^ 5 := by
              calc 2 * (x : ℝ) ^ 4 * (C_eta : ℝ) ^ 5 = (2 * (C_eta : ℝ) ^ 5) * (x : ℝ) ^ 4 := by ring
                _ ≤ (x : ℝ) * (x : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hC5x (by positivity)
                _ = (x : ℝ) ^ 5 := by ring
            have hCpow : (x : ℝ) ^ 5 ≤ (C_eta : ℝ) ^ 5 * ((M * N : ℕ) : ℝ) ^ 5 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ hxpos.le hxC 5
            have hCpos : (0 : ℝ) < (C_eta : ℝ) ^ 5 := by positivity
            have hmul : (2 * T_mel) * (C_eta : ℝ) ^ 5 ≤ ((M * N : ℕ) : ℝ) ^ 5 * (C_eta : ℝ) ^ 5 := by
              dsimp only [T_mel]; linarith
            exact le_of_mul_le_mul_right hmul hCpos
          exact h1.trans h2
        have hβs_bd : ∀ n ∈ Ioc N (2 * N), ‖β0 n * (n : ℂ) ^ (-s)‖ ≤ L_box ^ (2 : ℝ) := by
          intro n hn
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n),
            show (-s).re = -σ by simp [s]]
          have hpow : (n : ℝ) ^ (-σ) ≤ 1 := by
            have h1 : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) (by linarith)
            simpa using h1
          exact (mul_le_mul (hβ0_bd n hn) hpow (by positivity) (by positivity)).trans (by rw [mul_one])
        have hβs_supp : ∀ n ∈ Ioc N (2 * N), β0 n * (n : ℂ) ^ (-s) ≠ 0 →
            n.Coprime h ∧ ∀ p ∈ n.primeFactors, q1n x < p :=
          fun n hn hne => hβ0_supp n hn (left_ne_zero_of_mul hne)
        have hraw := hPure_box x M N Jtilde (fun n => β0 n * (n : ℂ) ^ (-s)) (ξ - t) cs
          hxp' hM1 hN1 hx_le_Ceta hMN_le_2x hM_ge hN_ge hJtilde hv0 hβs_bd hβs_supp hcs
        refine hraw.trans ?_
        have hMNxR : ((M * N : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMN_lt_x.le
        have hLpow : L_box ^ (1 - A_q / 2) ≤ (2 : ℝ) ^ (A_q / 2) * L ^ (1 - A_q / 2) := by
          have hexp : 1 - A_q / 2 ≤ 0 := by dsimp only [A_q]; linarith [le_max_right A 1]
          have h1 : L_box ^ (1 - A_q / 2) ≤ (L / 2) ^ (1 - A_q / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLbox_lo hexp
          have h2 : (L / 2) ^ (1 - A_q / 2) = (2 : ℝ) ^ (A_q / 2 - 1) * L ^ (1 - A_q / 2) := by
            rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by positivity),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
              show -(1 - A_q / 2) = A_q / 2 - 1 by ring, mul_comm]
          have h3 : (2 : ℝ) ^ (A_q / 2 - 1) ≤ (2 : ℝ) ^ (A_q / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
        calc C_p * ((M * N : ℕ) : ℝ) * L_box ^ (1 - A_q / 2)
            ≤ C_p * (x : ℝ) * ((2 : ℝ) ^ (A_q / 2) * L ^ (1 - A_q / 2)) := by gcongr
          _ = B_pure := by dsimp only [B_pure]; ring
      -- Bound each single `qno` window for `u ∈ {u0, 2*u0, x, 2*x}`
      have hWin : ∀ u : ℕ, 16 ≤ u → u ≤ 2 * x →
          ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
            if u < m * n ∧ m * n ≤ 2 * u then
              α0 m * β0 n * Wshift b x h k Jtilde lam cs m n
            else 0‖ ≤
          36 * C_rm * L * B_pure + (360 * C_rm + 7200) * (x : ℝ) * L ^ (2 - A_q / 2) := by
        intro u hu16 hu2x
        have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
        have hw := window_bound hu16 hM1 hN1 zero_le_one (by positivity : 0 ≤ L_box ^ (2 : ℝ))
          (by positivity : 0 < (5 * x : ℝ)) hT_ge1 hCrm hBp_nn
          (fun {M' N'} hM' hN' {σ} hσ0 hσ1 {α' β' W' Cα' Cβ' T' Bbox'} hCα' hCβ' hT' hBb hα' hβ' hW' hBx =>
            hqks hM' hN' hσ0 hσ1 hCα' hCβ' hT' hBb hα' hβ' hW' hBx)
          hα0_bd hβ0_bd
          (fun m hm n hn => norm_Wshift_le_pos hhdef hhx hMN_lt_x.le hhMN hcs hm hn)
          (fun t ξ ht hξ => hPure_inst t ξ (1 / Real.log (u : ℝ)) (by positivity) ht hξ)
        have hlogT_u : 1 + Real.log (T_mel * Real.log (u : ℝ)) ≤ 6 * L := by
          have h1 : Real.log (u : ℝ) ≤ Real.log ((2 * x : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast hu2x)
          have h2 : Real.log (T_mel * Real.log (u : ℝ)) ≤ Real.log (T_mel * Real.log ((2 * x : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
          linarith
        have hLbox2_le : L_box ^ (2 : ℝ) ≤ L ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ hLbox_pos.le hLbox_hi 2
        have hMNxR : (M : ℝ) * (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hMN_lt_x.le
        have hL_pow_x : L ^ 3 / (x : ℝ) ≤ L ^ (2 - A_q / 2) := by
          have h1 : L ^ (A_q / 2 + 1) ≤ (x : ℝ) := by
            have hA_le : A_q / 2 + 1 ≤ A + 10 := by
              dsimp only [A_q]
              have : max A 1 ≤ A + 1 := max_le (by linarith) (by linarith)
              linarith
            have hstep : L ^ (A_q / 2 + 1) ≤ L ^ (A + 10) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hA_le
            have hxr : (x : ℝ) ^ (1 : ℝ) = (x : ℝ) := Real.rpow_one _
            exact hstep.trans (hlogApow.trans_eq hxr)
          rw [div_le_iff₀ hxpos]
          calc L ^ 3 = L ^ (2 - A_q / 2) * L ^ (A_q / 2 + 1) := by
                rw [← Real.rpow_add hLpos, show (2 - A_q / 2) + (A_q / 2 + 1) = ((3 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast]
            _ ≤ L ^ (2 - A_q / 2) * (x : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hT1 : C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) / T_mel ≤
            5 * C_rm * (x : ℝ) * L ^ 2 / (x : ℝ) ^ 2 := by
          have h1 : C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) ≤
              5 * C_rm * (x : ℝ) * (x : ℝ) * L ^ 2 := by
            have hMN_L : (M : ℝ) * (N : ℝ) * L_box ^ (2 : ℝ) ≤ (x : ℝ) * L ^ 2 :=
              mul_le_mul hMNxR hLbox2_le (by positivity) hxpos.le
            calc C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ))
                = (5 * C_rm * (x : ℝ)) * ((M : ℝ) * (N : ℝ) * L_box ^ (2 : ℝ)) := by ring
              _ ≤ (5 * C_rm * (x : ℝ)) * ((x : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_left hMN_L (by positivity)
              _ = 5 * C_rm * (x : ℝ) * (x : ℝ) * L ^ 2 := by ring
          calc C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) / T_mel
              ≤ (5 * C_rm * (x : ℝ) * (x : ℝ) * L ^ 2) / (x : ℝ) ^ 4 :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = 5 * C_rm * L ^ 2 / (x : ℝ) ^ 2 := by field_simp [hxpos.ne']
            _ ≤ 5 * C_rm * (x : ℝ) * L ^ 2 / (x : ℝ) ^ 2 := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                have hnn : 0 ≤ 5 * C_rm * L ^ 2 := by positivity
                nlinarith [hx1, hnn]
        have hT1' : 6 * (1 + Real.log (T_mel * Real.log (u : ℝ))) *
              (C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) / T_mel) ≤
            360 * C_rm * (x : ℝ) * L ^ (2 - A_q / 2) := by
          have hL3 : L ^ 3 / (x : ℝ) ^ 2 ≤ L ^ (2 - A_q / 2) := by
            have : L ^ 3 / (x : ℝ) ^ 2 ≤ L ^ 3 / (x : ℝ) := by
              apply div_le_div_of_nonneg_left (by positivity) hxpos
              nlinarith
            exact this.trans hL_pow_x
          calc _ ≤ (6 * (6 * L)) * (5 * C_rm * (x : ℝ) * L ^ 2 / (x : ℝ) ^ 2) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hlogT_u (by norm_num)) hT1 (by positivity) (by positivity)
            _ = 180 * C_rm * (x : ℝ) * (L ^ 3 / (x : ℝ) ^ 2) := by ring
            _ ≤ 180 * C_rm * (x : ℝ) * L ^ (2 - A_q / 2) := mul_le_mul_of_nonneg_left hL3 (by positivity)
            _ ≤ 360 * C_rm * (x : ℝ) * L ^ (2 - A_q / 2) := by
                have : 0 ≤ C_rm * (x : ℝ) * L ^ (2 - A_q / 2) := by positivity
                linarith
        have hT2 : 72 * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) * (u : ℝ) / T_mel ≤
            7200 * (x : ℝ) * L ^ (2 - A_q / 2) := by
          have huR : (u : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hu2x
          have hnum : 72 * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) * (u : ℝ) ≤
              720 * (x : ℝ) ^ 3 * L ^ 2 := by
            have h1 : (M : ℝ) * (N : ℝ) * L_box ^ (2 : ℝ) ≤ (x : ℝ) * L ^ 2 :=
              mul_le_mul hMNxR hLbox2_le (by positivity) hxpos.le
            have h2 : (M : ℝ) * (N : ℝ) * L_box ^ (2 : ℝ) * (u : ℝ) ≤ ((x : ℝ) * L ^ 2) * (2 * (x : ℝ)) :=
              mul_le_mul h1 huR (Nat.cast_nonneg _) (by positivity)
            nlinarith
          have hL2_le : L ^ 2 / (x : ℝ) ≤ L ^ (2 - A_q / 2) := by
            have : L ^ 2 / (x : ℝ) ≤ L ^ 3 / (x : ℝ) := by
              apply div_le_div_of_nonneg_right _ hxpos.le
              nlinarith
            exact this.trans hL_pow_x
          calc 72 * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) * (u : ℝ) / T_mel
              ≤ (720 * (x : ℝ) ^ 3 * L ^ 2) / (x : ℝ) ^ 4 := div_le_div_of_nonneg_right hnum (by positivity)
            _ = 720 * (L ^ 2 / (x : ℝ)) := by field_simp [hxpos.ne']
            _ ≤ 720 * L ^ (2 - A_q / 2) := mul_le_mul_of_nonneg_left hL2_le (by norm_num)
            _ ≤ 7200 * (x : ℝ) * L ^ (2 - A_q / 2) := by
                have : 0 ≤ L ^ (2 - A_q / 2) := by positivity
                nlinarith
        have hmain : 6 * (1 + Real.log (T_mel * Real.log (u : ℝ))) * (C_rm * B_pure) ≤
            36 * C_rm * L * B_pure := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogT_u (by norm_num : (0 : ℝ) ≤ 6))
            (by positivity : 0 ≤ C_rm * B_pure)
          linarith
        have hsplit : 6 * (1 + Real.log (T_mel * Real.log (u : ℝ))) *
              (C_rm * B_pure + C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) / T_mel) =
            6 * (1 + Real.log (T_mel * Real.log (u : ℝ))) * (C_rm * B_pure) +
            6 * (1 + Real.log (T_mel * Real.log (u : ℝ))) *
              (C_rm * (M : ℝ) * (N : ℝ) * 1 * L_box ^ (2 : ℝ) * (5 * (x : ℝ)) / T_mel) := by ring
        rw [hsplit] at hw
        linarith
      -- Bound pure sum (needed when u0 ≤ M * N)
      have hPure0 : ‖∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          α0 m * β0 n * Wshift b x h k Jtilde lam cs m n‖ ≤ B_pure := by
        have h0 := hPure_inst 0 0 0 le_rfl (by constructor <;> linarith) (by constructor <;> linarith)
        have heq :
            (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
              α0 m * β0 n * Wshift b x h k Jtilde lam cs m n) =
            ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
              (α0 m * (m : ℂ) ^ (((0 - 0 : ℝ) : ℂ) * Complex.I)) *
                (β0 n * (n : ℂ) ^ (-(((0 : ℝ) : ℂ) + (0 : ℂ) * Complex.I))) *
                Wshift b x h k Jtilde lam cs m n := by
          apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro n _
          simp
        rw [heq]; exact h0
      have hLBp : L * B_pure = C_p * (2 : ℝ) ^ (A_q / 2) * (x : ℝ) * L ^ (2 - A_q / 2) := by
        dsimp only [B_pure]
        have hpow : L * L ^ (1 - A_q / 2) = L ^ (2 - A_q / 2) := by
          rw [show L * L ^ (1 - A_q / 2) = L ^ (1 : ℝ) * L ^ (1 - A_q / 2) by rw [Real.rpow_one],
            ← Real.rpow_add hLpos]
          congr 1; ring
        calc L * (C_p * (2 : ℝ) ^ (A_q / 2) * (x : ℝ) * L ^ (1 - A_q / 2))
            = C_p * (2 : ℝ) ^ (A_q / 2) * (x : ℝ) * (L * L ^ (1 - A_q / 2)) := by ring
          _ = _ := by rw [hpow]
      have hBp_le : B_pure ≤ C_p * (2 : ℝ) ^ (A_q / 2) * (x : ℝ) * L ^ (2 - A_q / 2) := by
        rw [← hLBp]; nlinarith
      -- Apply `Ioc_indicator_decomp`
      have hdec := Ioc_indicator_decomp hu0_le_x hMN_lt_x
        (fun m n => α0 m * β0 n * Wshift b x h k Jtilde lam cs m n)
      have hW_u0 := hWin u0 hu0_ge16 (by omega)
      have hW_2u0 := hWin (2 * u0) (by omega) (by omega)
      have hW_x := hWin x (by omega) (by omega)
      have hW_2x := hWin (2 * x) (by omega) le_rfl
      rw [show 2 * (2 * u0) = 4 * u0 by ring] at hW_2u0
      rw [show 2 * (2 * x) = 4 * x by ring] at hW_2x
      by_cases hMN_lt_u0 : M * N < u0
      · rw [hdec.1 hMN_lt_u0]
        have htri : ∀ a1 a2 a3 a4 : ℂ, ‖a1 + a2 - a3 - a4‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ := fun a1 a2 a3 a4 => by
          calc ‖a1 + a2 - a3 - a4‖ ≤ ‖a1 + a2 - a3‖ + ‖a4‖ := norm_sub_le _ _
            _ ≤ ‖a1 + a2‖ + ‖a3‖ + ‖a4‖ := by linarith [norm_sub_le (a1 + a2) a3]
            _ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ := by linarith [norm_add_le a1 a2]
        refine (htri _ _ _ _).trans ?_
        have hsum : 4 * (36 * C_rm * L * B_pure + (360 * C_rm + 7200) * (x : ℝ) * L ^ (2 - A_q / 2)) ≤ B_blk := by
          dsimp only [B_blk, C_box]
          have h1 : 4 * (36 * C_rm * L * B_pure) = 144 * C_rm * (L * B_pure) := by ring
          rw [mul_add, h1, hLBp]
          have hpos : 0 ≤ (2 : ℝ) ^ (A_q / 2) * C_p * (x : ℝ) * L ^ (2 - A_q / 2) := by positivity
          linarith
        linarith
      · rw [hdec.2 (by omega)]
        have htri : ∀ a1 a2 a3 : ℂ, ‖a1 - a2 - a3‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ := fun a1 a2 a3 => by
          calc ‖a1 - a2 - a3‖ ≤ ‖a1 - a2‖ + ‖a3‖ := norm_sub_le _ _
            _ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ := by linarith [norm_sub_le a1 a2]
        refine (htri _ _ _).trans ?_
        have hsum : B_pure + 2 * (36 * C_rm * L * B_pure + (360 * C_rm + 7200) * (x : ℝ) * L ^ (2 - A_q / 2)) ≤ B_blk := by
          dsimp only [B_blk, C_box]
          have h1 : 2 * (36 * C_rm * L * B_pure) = 72 * C_rm * (L * B_pure) := by ring
          rw [mul_add, h1, hLBp]
          have hpos1 : 0 ≤ C_rm * (2 : ℝ) ^ (A_q / 2) * C_p * (x : ℝ) * L ^ (2 - A_q / 2) := by positivity
          have hpos2 : 0 ≤ (360 * C_rm + 7200) * (x : ℝ) * L ^ (2 - A_q / 2) := by positivity
          linarith
        linarith
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc), norm_le_zero_iff]
      apply Finset.sum_eq_zero; intro d hd
      apply Finset.sum_eq_zero; intro r hr
      have hF0 : Fv lam η b x (jx x h k Jtilde) cs (d * r) = 0 := by
        unfold Fv
        refine ite_eq_right_iff.mpr (fun hI => absurd ?_ hc)
        rw [Finset.mem_Ioc] at hd hr
        have hlt : (U * 2 ^ i) * (U * 2 ^ j) < d * r := Nat.mul_lt_mul'' hd.1 hr.1
        have hle : d * r ≤ 4 * ((U * 2 ^ i) * (U * 2 ^ j)) := by
          calc d * r ≤ 2 * (U * 2 ^ i) * (2 * (U * 2 ^ j)) := Nat.mul_le_mul hd.2 hr.2
            _ = 4 * ((U * 2 ^ i) * (U * 2 ^ j)) := by ring
        have hlt' : (((U * 2 ^ i) * (U * 2 ^ j) : ℕ) : ℝ) < ((d * r : ℕ) : ℝ) := by exact_mod_cast hlt
        have hle' : ((d * r : ℕ) : ℝ) ≤ 4 * (((U * 2 ^ i) * (U * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hle
        dsimp only [cond]; push_cast at hlt' hle' hI ⊢
        constructor <;> nlinarith
      simp [good, hF0]
  -- Count active dyadic boxes
  have hcount : ∀ i ∈ range (K_box + 1),
      (∑ j ∈ range (K_box + 1), if cond i j then B_blk else 0) ≤ (D₀ : ℝ) * B_blk := by
    intro i _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hBblk0
    have hcard : ((range (K_box + 1)).filter (fun j => cond i j)).card ≤ D₀ := by
      apply card_spread
      intro j1 hj1 j2 hj2 h12
      have c1 := (Finset.mem_filter.mp hj1).2
      have c2 := (Finset.mem_filter.mp hj2).2
      have hUpos : (0 : ℝ) < U := by exact_mod_cast hU1
      set cc : ℝ := (U : ℝ) ^ 2 * 2 ^ i with hcc
      have hccpos : 0 < cc := by positivity
      have hprod : ∀ j, ((U * 2 ^ i : ℕ) : ℝ) * ((U * 2 ^ j : ℕ) : ℝ) = cc * 2 ^ j := by
        intro j; rw [hcc]; push_cast; ring
      apply pow_spread (η * (x : ℝ) / (4 * cc)) (4 / η) j1 j2 h12
      · rw [div_le_iff₀ (by positivity)]
        have := c1.1; rw [hprod] at this
        calc η * (x : ℝ) ≤ 4 * (cc * 2 ^ j1) := by linarith
          _ = 2 ^ j1 * (4 * cc) := by ring
      · have h2 := c2.2; rw [hprod] at h2
        have : 4 / η * (η * (x : ℝ) / (4 * cc)) = (x : ℝ) / cc := by field_simp
        rw [this, lt_div_iff₀ hccpos]; linarith
      · positivity
    exact_mod_cast hcard
  have hKL : ((K_box : ℝ) + 1) ≤ 3 * L := by
    have h1 : 2 ^ K_box ≤ x := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ K_box ≤ x := by exact_mod_cast h1
    have h3 : (K_box : ℝ) * Real.log 2 ≤ L := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have h4 := Real.log_two_gt_d9
    have hK0 : (0 : ℝ) ≤ K_box := Nat.cast_nonneg _
    nlinarith
  have hLpow_fin : L * L ^ (2 - A_q / 2) ≤ L ^ (-A) := by
    rw [show L * L ^ (2 - A_q / 2) = L ^ (1 : ℝ) * L ^ (2 - A_q / 2) by rw [Real.rpow_one],
      ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    dsimp only [A_q]; linarith [le_max_left A 1]
  rw [hT3_eq, hdy]
  calc ‖∑ i ∈ range (K_box + 1), ∑ j ∈ range (K_box + 1), S i j‖
      ≤ ∑ i ∈ range (K_box + 1), ‖∑ j ∈ range (K_box + 1), S i j‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (K_box + 1), ∑ j ∈ range (K_box + 1), ‖S i j‖ :=
        Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ range (K_box + 1), ∑ j ∈ range (K_box + 1), (if cond i j then B_blk else 0) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hS_bd i j))
    _ ≤ ∑ i ∈ range (K_box + 1), ((D₀ : ℝ) * B_blk) := Finset.sum_le_sum hcount
    _ = ((K_box : ℝ) + 1) * ((D₀ : ℝ) * B_blk) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (3 * L) * ((D₀ : ℝ) * B_blk) := mul_le_mul_of_nonneg_right hKL (by positivity)
    _ = 3 * (D₀ : ℝ) * C_box * (x : ℝ) * (L * L ^ (2 - A_q / 2)) := by dsimp only [B_blk]; ring
    _ ≤ 3 * (D₀ : ℝ) * C_box * (x : ℝ) * L ^ (-A) := mul_le_mul_of_nonneg_left hLpow_fin (by positivity)
    _ ≤ C_tot * (x : ℝ) * L ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp only [C_tot]; nlinarith

end TypeII

/-! ## Proof of `Blk118TypeII` -/

set_option maxHeartbeats 1200000 in
theorem blk118TypeII_proof : Blk118TypeII := by
  intro A hA
  set A_q : ℝ := 2 * max A 1 + 10
  set k : ℕ := ⌈20 * (max A_q 0 + 4 * ((2 : ℝ) + 1) + 2 + 6)⌉₊ + 10
  have hk : 1 ≤ k := by omega
  refine ⟨k, hk, fun b hb η hη hη2 lam hlam hlam8 => ?_⟩
  set h := Int.natAbs b with hhdef
  have hh1 : 1 ≤ h := Int.natAbs_pos.mpr hb
  set C_eta : ℕ := max 4 (Nat.ceil (8 / η))
  have hCeta4 : 4 ≤ C_eta := le_max_left _ _
  set δ_box : ℝ := min (1 / 40 : ℝ) (lam / 11)
  have hδ_pos : 0 < δ_box := lt_min (by norm_num) (by positivity)
  have hδ_le : δ_box ≤ 1 / 40 := min_le_left _ _
  set Θ : ℝ := 1 - 20 * δ_box
  have hΘlo : 1 / 2 ≤ Θ := by dsimp only [Θ]; linarith
  have hΘhi : Θ < 1 := by dsimp only [Θ]; linarith
  have hq0z_eq : q0z Θ / 2 = δ_box := by unfold q0z; dsimp only [Θ]; ring
  have hGRH_Θ : q7f Θ := TypeII.q7f_of_half hΘlo
  obtain ⟨x_rec, _, hrec⟩ := GoldbachTypeI.q56 (by norm_num) (by norm_num) GoldbachSubexp.grh_half
  -- Common asymptotic helper for `h` small, `a < 2 ^ (Nat.log 2 x)`, and `L_box` vs `L`
  have hev_common : ∀ᶠ x : ℕ in atTop,
      64 ≤ x ∧ h ≤ x ∧ (h : ℝ) ≤ Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3)) ∧
      (h : ℝ) * (C_eta : ℝ) < (x : ℝ) ∧
      (k : ℝ) * Real.log (x : ℝ) ^ ((3 : ℝ) / 10) < Real.log (x : ℝ) / 2 ∧
      2 * Real.log (C_eta : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≥ 16 := by
    have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun x : ℕ => Real.exp (2 * Real.log (x : ℝ) ^ ((1 : ℝ) / 3))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlog).const_mul_atTop (by norm_num))
    have hratio : Tendsto (fun x : ℕ => (k : ℝ) * Real.log (x : ℝ) ^ (-(7 / 10 : ℝ))) atTop (nhds 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).comp hlog
      simpa using h1.const_mul (k : ℝ)
    filter_upwards [eventually_ge_atTop (max 64 (h + 1)),
      hexp.eventually (eventually_ge_atTop (h : ℝ)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((h : ℝ) * (C_eta : ℝ))),
      hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hlog.eventually (eventually_ge_atTop (max 16 (2 * Real.log (C_eta : ℝ))))] with x h1 h2 h3 h4 h5
    have hL16 : 16 ≤ Real.log (x : ℝ) := le_trans (le_max_left _ _) h5
    have hLpos : 0 < Real.log (x : ℝ) := by linarith
    have hk_lt : (k : ℝ) * Real.log (x : ℝ) ^ ((3 : ℝ) / 10) < Real.log (x : ℝ) / 2 := by
      have heq : Real.log (x : ℝ) ^ ((3 : ℝ) / 10) = Real.log (x : ℝ) ^ (-(7 / 10 : ℝ)) * Real.log (x : ℝ) := by
        rw [← Real.rpow_add_one hLpos.ne']; congr 1; norm_num
      rw [heq, ← mul_assoc]
      nlinarith
    exact ⟨le_trans (le_max_left _ _) h1, by have := le_trans (le_max_right _ _) h1; omega,
      h2, h3, hk_lt, le_trans (le_max_right _ _) h5, hL16⟩
  obtain ⟨x_com, hx_com⟩ := eventually_atTop.mp hev_common
  -- Common lemma bounding `a ∈ jx`, `q27`, and `Qmax`
  have hjx_props : ∀ x M N : ℕ, ∀ Jtilde : Finset ℕ,
      max x_rec x_com ≤ x → 1 ≤ M → 1 ≤ N →
      x ≤ C_eta * (M * N) → M * N ≤ 2 * x →
      Jtilde ∈ (Finset.range (q6j x)).powersetCard (3 * k) →
      h < M * N ∧
      (∀ a ∈ jx x h k Jtilde, 1 ≤ a ∧ a < 2 ^ (Nat.log 2 x)) ∧
      0 < q27 x h k Jtilde ∧ q27 x h k Jtilde ≤ (3 : ℝ) ^ k ∧
      (∀ j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
        ((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) ≤
          ((C_eta : ℝ) + 5) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
    intro x M N Jtilde hxx hM1 hN1 hxCeta hMN2x hJmem
    have hxrec : x_rec ≤ x := le_trans (le_max_left _ _) hxx
    have hxcom : x_com ≤ x := le_trans (le_max_right _ _) hxx
    obtain ⟨hx64, hhx, _, hhCeta, hk_lt, _, hL16⟩ := hx_com x hxcom
    have hLpos : 0 < Real.log (x : ℝ) := by linarith
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hhMN : h < M * N := by
      have h1 : (h : ℝ) * (C_eta : ℝ) < (C_eta : ℝ) * ((M * N : ℕ) : ℝ) :=
        lt_of_lt_of_le hhCeta (by exact_mod_cast hxCeta)
      have hCpos : (0 : ℝ) < (C_eta : ℝ) := by exact_mod_cast (show 0 < C_eta by omega)
      have h2 : (h : ℝ) < ((M * N : ℕ) : ℝ) := by nlinarith
      exact_mod_cast h2
    have hJsub : Jtilde ⊆ Finset.range (q6j x) := (Finset.mem_powersetCard.mp hJmem).1
    have hJcard : Jtilde.card = 3 * k := (Finset.mem_powersetCard.mp hJmem).2
    have hq0i_sub : q0i Jtilde k ⊆ Finset.range (q6j x) := (q5m hJcard).trans hJsub
    have hq0i_card : (q0i Jtilde k).card = k := qb3 hJcard
    have hhx2 : h ≤ x ^ 2 := by nlinarith
    have hrec_all : ∀ j' ∈ q0i Jtilde k,
        (1 / 8 : ℝ) ≤ ∑ p ∈ q02 x h j', (1 / (p : ℝ)) ∧
        ∑ p ∈ q02 x h j', (1 / (p : ℝ)) ≤ 3 :=
      fun j' hj' => hrec x h hxrec hh1 hhx2 j' (Finset.mem_range.mp (hq0i_sub hj'))
    have hV_pos : 0 < q27 x h k Jtilde := by
      unfold q27
      exact Finset.prod_pos fun j' hj' => lt_of_lt_of_le (by norm_num) (hrec_all j' hj').1
    have hV_le : q27 x h k Jtilde ≤ (3 : ℝ) ^ k := by
      unfold q27
      have hprod_le : ∀ s : Finset ℕ,
          (∀ j' ∈ s, (0 : ℝ) ≤ ∑ p ∈ q02 x h j', (1 / (p : ℝ)) ∧
            ∑ p ∈ q02 x h j', (1 / (p : ℝ)) ≤ 3) →
          ∏ j' ∈ s, ∑ p ∈ q02 x h j', (1 / (p : ℝ)) ≤ (3 : ℝ) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have ha_bd := hs a (Finset.mem_insert_self a s)
          have hs_bd := ih (fun j' hj' => hs j' (Finset.mem_insert_of_mem hj'))
          have hnn : 0 ≤ ∏ j' ∈ s, ∑ p ∈ q02 x h j', (1 / (p : ℝ)) :=
            Finset.prod_nonneg (fun j' hj' => (hs j' (Finset.mem_insert_of_mem hj')).1)
          exact mul_le_mul ha_bd.2 hs_bd hnn (by norm_num)
      exact (hprod_le (q0i Jtilde k) (fun j' hj' =>
        ⟨Finset.sum_nonneg fun _ _ => by positivity, (hrec_all j' hj').2⟩)).trans_eq (by rw [hq0i_card])
    have ha_bd : ∀ a ∈ jx x h k Jtilde, 1 ≤ a ∧ a < 2 ^ (Nat.log 2 x) := by
      have hp_le_zcut : ∀ j' < q6j x, ∀ p ∈ q02 x h j', (p : ℝ) ≤ zcut x := by
        intro j' hj' p hp
        have hpIoc := (Finset.mem_filter.mp hp).1
        have hhi : (p : ℝ) ≤ Real.exp (2 * q12 x j') :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hpIoc).2
        have hj1 : (j' + 1 : ℕ) ≤ q6j x := hj'
        have h2j1 : (2 : ℝ) ^ (j' + 1) ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by
          have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hfl : ((j' + 1 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log 2 := by
            have h1 : ((j' + 1 : ℕ) : ℝ) ≤ (q6j x : ℝ) := by exact_mod_cast hj1
            have hll : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
            exact h1.trans (Nat.floor_le (by positivity))
          have hmul : ((j' + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 / 10 : ℝ) * Real.log (Real.log (x : ℝ)) :=
            (le_div_iff₀ hl2).mp hfl
          calc (2 : ℝ) ^ (j' + 1) = (Real.exp (Real.log 2)) ^ (j' + 1) := by
                rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            _ = Real.exp (((j' + 1 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Real.log (x : ℝ))) := Real.exp_le_exp.mpr hmul
            _ = Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
        have h2q12 : 2 * q12 x j' ≤ Real.log (x : ℝ) ^ ((3 : ℝ) / 10) := by
          have heq : 2 * q12 x j' = (2 : ℝ) ^ (j' + 1) * Real.log (x : ℝ) ^ (1 / 10 : ℝ) := by
            unfold q12; rw [pow_succ']; ring
          rw [heq]
          calc (2 : ℝ) ^ (j' + 1) * Real.log (x : ℝ) ^ (1 / 10 : ℝ)
              ≤ Real.log (x : ℝ) ^ (1 / 10 : ℝ) * Real.log (x : ℝ) ^ (1 / 10 : ℝ) :=
                mul_le_mul_of_nonneg_right h2j1 (Real.rpow_nonneg hLpos.le _)
            _ = Real.log (x : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
            _ ≤ Real.log (x : ℝ) ^ ((3 : ℝ) / 10) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact hhi.trans (Real.exp_le_exp.mpr h2q12)
      have hq15_le : ∀ (Ls : List ℕ), (∀ j' ∈ Ls, j' < q6j x) →
          ∀ a ∈ q15 x h Ls, (a : ℝ) ≤ (zcut x) ^ Ls.length := by
        intro Ls
        induction Ls with
        | nil =>
          intro _ a ha; rw [q15, Finset.mem_singleton] at ha; subst ha; simp
        | cons j' rest ih =>
          intro hLs a ha
          rw [q15, Finset.mem_image] at ha
          obtain ⟨⟨p, b'⟩, hmem, rfl⟩ := ha
          rw [Finset.mem_product] at hmem
          have hp := hp_le_zcut j' (hLs j' List.mem_cons_self) p hmem.1
          have hb' := ih (fun u hu => hLs u (List.mem_cons_of_mem j' hu)) b' hmem.2
          simp only [Nat.cast_mul, List.length_cons, pow_succ']
          exact mul_le_mul hp hb' (Nat.cast_nonneg _) (Real.exp_pos _).le
      intro a ha
      set Ls := (q0i Jtilde k).sort (· ≤ ·)
      have hLnd : Ls.Nodup := Finset.sort_nodup _ _
      have hv := q1v (by omega : 1 ≤ x) hLnd a ha
      refine ⟨hv.1, ?_⟩
      have hLs_lt : ∀ j' ∈ Ls, j' < q6j x := fun j' hj' =>
        Finset.mem_range.mp (hq0i_sub ((Finset.mem_sort (· ≤ ·)).mp hj'))
      have ha_z : (a : ℝ) ≤ (zcut x) ^ k := by
        have hlen : Ls.length = k := by rw [Finset.length_sort, hq0i_card]
        simpa only [hlen] using hq15_le Ls hLs_lt a ha
      have hzk_lt : (zcut x) ^ k < (x : ℝ) / 2 := by
        have h1 : (zcut x) ^ k = Real.exp ((k : ℝ) * Real.log (x : ℝ) ^ ((3 : ℝ) / 10)) := by
          unfold zcut; rw [← Real.exp_nat_mul]
        have h2 : Real.exp (Real.log (x : ℝ) / 2) = Real.sqrt (x : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]; congr 1; ring
        have h3 : Real.sqrt (x : ℝ) < (x : ℝ) / 2 := by
          rw [Real.sqrt_lt' (by positivity)]
          have : (64 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx64
          nlinarith
        rw [h1]
        exact (Real.exp_lt_exp.mpr hk_lt).trans (by rw [h2]; exact h3)
      have hhalf_lt : (x : ℝ) / 2 < ((2 ^ (Nat.log 2 x) : ℕ) : ℝ) := by
        have hnat : x < 2 * 2 ^ (Nat.log 2 x) := by
          simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
        have hR : (x : ℝ) < 2 * ((2 ^ (Nat.log 2 x) : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact_mod_cast (ha_z.trans_lt (hzk_lt.trans hhalf_lt))
    refine ⟨hhMN, ha_bd, hV_pos, hV_le, ?_⟩
    intro j hj
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_le : (2 : ℝ) ^ j ≤ (x : ℝ) := by
      have hjle : j ≤ ((Nat.log 2 x : ℕ) : ℤ) := (Finset.mem_Icc.mp hj).2
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((Nat.log 2 x : ℕ) : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hjle
      rw [zpow_natCast] at h1
      have h2 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact h1.trans h2
    have hfl : ((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) ≤
        ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j)]
    have h1 : (1 : ℝ) ≤ (C_eta : ℝ) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      rw [one_le_div h2pos]
      exact h2j_le.trans (by exact_mod_cast hxCeta)
    have h2 : ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j ≤ 5 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      apply div_le_div_of_nonneg_right _ h2pos.le
      have h4MN : 4 * M * N = 4 * (M * N) := by ring
      have : 4 * M * N + h ≤ 5 * (M * N) := by omega
      exact_mod_cast this
    calc ((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ)
        ≤ ((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j + 1 := hfl
      _ ≤ 5 * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j + (C_eta : ℝ) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by
          linarith [h1, h2]
      _ = ((C_eta : ℝ) + 5) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j := by ring
  -- Split by sign of `b`
  by_cases hbneg : b < 0
  · -- Positive shift: `shiftNat b (m * n) = m * n + h`
    have hshift : ∀ n : ℕ, shiftNat b n = n + h := by
      intro n; unfold shiftNat; dsimp only [h]; omega
    obtain ⟨A0, hA0, x_min, _, hmin⟩ :=
      MinorPlus.qfy_plus_subexp hΘlo hΘhi hGRH_Θ 1 C_eta le_rfl hCeta4 zero_le_one (by norm_num : (0 : ℝ) ≤ 2) A_q
    obtain ⟨x_maj, _, hmaj⟩ :=
      Major.qfx_plus_subexp_inst k hk δ_box hδ_pos C_eta hCeta4 hA0 (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 5) A_q
    set C_p : ℝ := 8 * (3 : ℝ) ^ k * Real.sqrt (2 * ((C_eta : ℝ) + 5))
    refine TypeII.T3_of_pure_bound A hA k hk b hb η hη hη2 lam hlam hlam8 C_p (by positivity)
      (max (max x_rec x_com) (max x_min x_maj)) ?_
    intro x M N Jtilde β v0 cs hxx hM1 hN1 hxCeta hMN2x hMge hNge hJmem hv0 hβbd hβsupp hcs
    have hxx_rc : max x_rec x_com ≤ x := le_trans (le_max_left _ _) hxx
    have hxmin : x_min ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
    have hxmaj : x_maj ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
    obtain ⟨hx64, hhx, hh_sub, _, _, hlogCeta, hL16⟩ := hx_com x (le_trans (le_max_right _ _) hxx_rc)
    obtain ⟨hhMN, ha_bd, hV_pos, hV_le, hQmax_bd⟩ := hjx_props x M N Jtilde hxx_rc hM1 hN1 hxCeta hMN2x hJmem
    dsimp only
    rw [← hhdef]
    set α_pure : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
    have hW_eq : ∀ m n, TypeII.Wshift b x h k Jtilde lam cs m n =
        ∑ a ∈ (jx x h k Jtilde).filter (fun a => a ∣ m * n + h),
          ((cLam lam x cs ((m * n + h) / a) : ℝ) : ℂ) := by
      intro m n; unfold TypeII.Wshift; simp only [hshift]
    simp_rw [hW_eq]
    have hcs_bd := TypeII.pure_box_le_q68_plus (α := α_pure) (β := β)
      (c := fun q => ((cLam lam x cs q : ℝ) : ℂ))
      hM1 hN1 ha_bd hV_pos (fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold cLam
        split_ifs
        · exact hcs _
        · simp)
    refine hcs_bd.trans ?_
    set L_box := Real.log ((M * N : ℕ) : ℝ)
    have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM1 hN1
    have hLbox_lo : Real.log (x : ℝ) / 2 ≤ L_box := by
      have hCpos : (0 : ℝ) < (C_eta : ℝ) := by exact_mod_cast (show 0 < C_eta by omega)
      have h1 : (x : ℝ) / (C_eta : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
        rw [div_le_iff₀ hCpos]; exact_mod_cast (hxCeta.trans_eq (mul_comm C_eta (M * N)))
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) hCpos.ne'] at h2
      linarith
    have hLbox_pos : 0 < L_box := by linarith
    have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α_pure m‖ ≤ 1 := by
      intro m hm
      dsimp only [α_pure]
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
      have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h3 : ‖q25 (q1n x) m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
      have h12 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      rw [mul_one] at h12
      exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hα_supp : ∀ m ∈ Ioc M (2 * M), α_pure m ≠ 0 →
        m.Coprime h ∧ ∀ p ∈ m.primeFactors, q1n x < p := by
      intro m _ hne
      dsimp only [α_pure] at hne
      have hcop : m.Coprime h := by
        by_contra hc; apply hne; simp [hc]
      have hq : q25 (q1n x) m ≠ 0 := fun h0 => hne (by simp [h0])
      refine ⟨hcop, ?_⟩
      by_contra hnr
      apply hq; unfold q25; exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
    have hq68_bd : ∀ j : ℤ, q68 x h k Jtilde M N α_pure β j ≤
        2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L_box ^ (-A_q) := by
      intro j
      have hnn : 0 ≤ q68 x h k Jtilde M N α_pure β j := by
        unfold q68; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h_eq : q68 x h k Jtilde M N α_pure β j = ‖(q68 x h k Jtilde M N α_pure β j : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [h_eq, qe7 x h k Jtilde M N α_pure β j A0]
      have h1 := hmaj x h M N Jtilde β j v0 hxmaj hh1 hh_sub hM1 hN1 hxCeta hMN2x hMge hNge
        hJmem hv0 hβbd hβsupp
      have h2 := hmin x h M N Jtilde α_pure β j hxmin hh1 (by omega : h ≤ 1 * x) hM1 hN1 hxCeta hMN2x
        (by rwa [hq0z_eq]) (by rwa [hq0z_eq]) hJmem hα_bd hα_supp hβbd hβsupp
      exact (norm_add_le _ _).trans (by linarith)
    have hterm : ∀ j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
        Real.sqrt (((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) *
          q68 x h k Jtilde M N α_pure β j) ≤
        Real.sqrt (2 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)) := by
      intro j hj
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h1 := hQmax_bd j hj
      have h2 := hq68_bd j
      have hprod : ((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) *
            q68 x h k Jtilde M N α_pure β j ≤
          (2 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * (L_box ^ (-(A_q / 2))) ^ 2) := by
        have hqnn : 0 ≤ q68 x h k Jtilde M N α_pure β j := by
          unfold q68; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hsqL : (L_box ^ (-(A_q / 2))) ^ 2 = L_box ^ (-A_q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLbox_pos.le]; congr 1; push_cast; ring
        rw [hsqL]
        calc _ ≤ (((C_eta : ℝ) + 5) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j) *
              (2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L_box ^ (-A_q)) :=
              mul_le_mul h1 h2 hqnn (by positivity)
          _ = (2 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * L_box ^ (-A_q)) := by
              field_simp [h2pos.ne']
      calc _ ≤ Real.sqrt ((2 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * (L_box ^ (-(A_q / 2))) ^ 2)) :=
            Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (2 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq hMN_pos.le, Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (2 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)) := by ring
    have hcard_j : ((Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card : ℝ) ≤ 8 * L_box := by
      have hc : (Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card = Nat.log 2 x + 2 := by
        rw [Int.card_Icc]; omega
      have h1 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 := Real.log_two_gt_d9
      rw [hc]; push_cast; nlinarith
    have hpowL : L_box * L_box ^ (-(A_q / 2)) = L_box ^ (1 - A_q / 2) := by
      rw [show L_box * L_box ^ (-(A_q / 2)) = L_box ^ (1 : ℝ) * L_box ^ (-(A_q / 2)) by rw [Real.rpow_one],
        ← Real.rpow_add hLbox_pos, sub_eq_add_neg]
    calc q27 x h k Jtilde * ∑ j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
            Real.sqrt (((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) *
              q68 x h k Jtilde M N α_pure β j)
        ≤ (3 : ℝ) ^ k * ∑ _j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
            (Real.sqrt (2 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2))) := by
          apply mul_le_mul hV_le (Finset.sum_le_sum hterm)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ k * (((Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card : ℝ) *
            (Real.sqrt (2 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ k * ((8 * L_box) *
            (Real.sqrt (2 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)))) := by
          gcongr
      _ = C_p * ((M * N : ℕ) : ℝ) * (L_box * L_box ^ (-(A_q / 2))) := by dsimp only [C_p]; ring
      _ = C_p * ((M * N : ℕ) : ℝ) * L_box ^ (1 - A_q / 2) := by rw [hpowL]
  · -- Negative shift (`0 < b`): `shiftNat b (m * n) = m * n - h` once `h < M * N`
    have hbpos : 0 < b := by omega
    have hshift : ∀ n : ℕ, h < n → shiftNat b n = n - h := by
      intro n hn; unfold shiftNat; dsimp only [h]; omega
    obtain ⟨A0, hA0, x_min, _, hmin⟩ :=
      MinorMinus.qfy_comp_subexp hΘlo hΘhi hGRH_Θ 1 C_eta le_rfl hCeta4 zero_le_one (by norm_num : (0 : ℝ) ≤ 2) A_q
    obtain ⟨x_maj, _, hmaj⟩ :=
      Major.qfx_comp_subexp_inst k hk δ_box hδ_pos C_eta hCeta4 hA0 (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (0 : ℝ) ≤ 5) A_q
    set C_p : ℝ := 8 * (3 : ℝ) ^ k * Real.sqrt (6 * ((C_eta : ℝ) + 5))
    refine TypeII.T3_of_pure_bound A hA k hk b hb η hη hη2 lam hlam hlam8 C_p (by positivity)
      (max (max x_rec x_com) (max x_min x_maj)) ?_
    intro x M N Jtilde β v0 cs hxx hM1 hN1 hxCeta hMN2x hMge hNge hJmem hv0 hβbd hβsupp hcs
    have hxx_rc : max x_rec x_com ≤ x := le_trans (le_max_left _ _) hxx
    have hxmin : x_min ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
    have hxmaj : x_maj ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxx
    obtain ⟨hx64, hhx, hh_sub, _, _, hlogCeta, hL16⟩ := hx_com x (le_trans (le_max_right _ _) hxx_rc)
    obtain ⟨hhMN, ha_bd, hV_pos, hV_le, hQmax_bd⟩ := hjx_props x M N Jtilde hxx_rc hM1 hN1 hxCeta hMN2x hJmem
    dsimp only
    rw [← hhdef]
    set α_pure : ℕ → ℂ := fun m =>
      (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 (q1n x) m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
    have hsum_eq :
        (∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          α_pure m * β n * TypeII.Wshift b x h k Jtilde lam cs m n) =
        ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
          α_pure m * β n * ∑ a ∈ (jx x h k Jtilde).filter (fun a => a ∣ m * n - h),
            ((cLam lam x cs ((m * n - h) / a) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl; intro m hm
      apply Finset.sum_congr rfl; intro n hn
      rw [Finset.mem_Ioc] at hm hn
      have hgt : h < m * n := lt_of_lt_of_le hhMN (Nat.mul_le_mul hm.1.le hn.1.le)
      unfold TypeII.Wshift
      rw [hshift (m * n) hgt]
    rw [hsum_eq]
    have hcs_bd := TypeII.pure_box_le_q68_minus (α := α_pure) (β := β)
      (c := fun q => ((cLam lam x cs q : ℝ) : ℂ))
      hM1 hN1 hhMN ha_bd hV_pos (fun q => by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold cLam
        split_ifs
        · exact hcs _
        · simp)
    refine hcs_bd.trans ?_
    set L_box := Real.log ((M * N : ℕ) : ℝ)
    have hMN_pos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM1 hN1
    have hLbox_lo : Real.log (x : ℝ) / 2 ≤ L_box := by
      have hCpos : (0 : ℝ) < (C_eta : ℝ) := by exact_mod_cast (show 0 < C_eta by omega)
      have h1 : (x : ℝ) / (C_eta : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
        rw [div_le_iff₀ hCpos]; exact_mod_cast (hxCeta.trans_eq (mul_comm C_eta (M * N)))
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) hCpos.ne'] at h2
      linarith
    have hLbox_pos : 0 < L_box := by linarith
    have hα_bd : ∀ m ∈ Ioc M (2 * M), ‖α_pure m‖ ≤ 1 := by
      intro m hm
      dsimp only [α_pure]
      rw [norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast_cpow_of_pos (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      have h1 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
      have h2 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h3 : ‖q25 (q1n x) m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
      have h12 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      rw [mul_one] at h12
      exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hα_supp : ∀ m ∈ Ioc M (2 * M), α_pure m ≠ 0 →
        m.Coprime h ∧ ∀ p ∈ m.primeFactors, q1n x < p := by
      intro m _ hne
      dsimp only [α_pure] at hne
      have hcop : m.Coprime h := by
        by_contra hc; apply hne; simp [hc]
      have hq : q25 (q1n x) m ≠ 0 := fun h0 => hne (by simp [h0])
      refine ⟨hcop, ?_⟩
      by_contra hnr
      apply hq; unfold q25; exact ite_eq_right_iff.mpr (fun h' => absurd h' hnr)
    have hq68_bd : ∀ j : ℤ, q68_comp x h k Jtilde M N α_pure β j ≤
        2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L_box ^ (-A_q) := by
      intro j
      have hnn : 0 ≤ q68_comp x h k Jtilde M N α_pure β j := by
        unfold q68_comp; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h_eq : q68_comp x h k Jtilde M N α_pure β j =
          ‖(q68_comp x h k Jtilde M N α_pure β j : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [h_eq, qe7_comp x h k Jtilde M N α_pure β j A0]
      have h1 := hmaj x h M N Jtilde β j v0 hxmaj hh1 hh_sub hM1 hN1 hxCeta hMN2x hMge hNge
        hJmem hv0 hβbd hβsupp
      have h2 := hmin x h M N Jtilde α_pure β j hxmin hh1 (by omega : h ≤ 1 * x) hM1 hN1 hxCeta hMN2x
        (by rwa [hq0z_eq]) (by rwa [hq0z_eq]) hJmem hα_bd hα_supp hβbd hβsupp
      exact (norm_add_le _ _).trans (by linarith)
    have hterm : ∀ j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
        Real.sqrt (((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) *
          q68_comp x h k Jtilde M N α_pure β j) ≤
        Real.sqrt (6 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)) := by
      intro j hj
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h1 : ((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) ≤
          3 * (((C_eta : ℝ) + 5) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
        have h3 : ((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) ≤
            3 * ((⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact h3.trans (mul_le_mul_of_nonneg_left (hQmax_bd j hj) (by norm_num))
      have h2 := hq68_bd j
      have hprod : ((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) *
            q68_comp x h k Jtilde M N α_pure β j ≤
          (6 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * (L_box ^ (-(A_q / 2))) ^ 2) := by
        have hqnn : 0 ≤ q68_comp x h k Jtilde M N α_pure β j := by
          unfold q68_comp; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hsqL : (L_box ^ (-(A_q / 2))) ^ 2 = L_box ^ (-A_q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLbox_pos.le]; congr 1; push_cast; ring
        rw [hsqL]
        calc _ ≤ (3 * (((C_eta : ℝ) + 5) * ((M * N : ℕ) : ℝ) / (2 : ℝ) ^ j)) *
              (2 * ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L_box ^ (-A_q)) :=
              mul_le_mul h1 h2 hqnn (by positivity)
          _ = (6 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * L_box ^ (-A_q)) := by
              field_simp [h2pos.ne']; ring
      calc _ ≤ Real.sqrt ((6 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) ^ 2 * (L_box ^ (-(A_q / 2))) ^ 2)) :=
            Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (6 * ((C_eta : ℝ) + 5)) * (((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq hMN_pos.le, Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (6 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)) := by ring
    have hcard_j : ((Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card : ℝ) ≤ 8 * L_box := by
      have hc : (Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card = Nat.log 2 x + 2 := by
        rw [Int.card_Icc]; omega
      have h1 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 := Real.log_two_gt_d9
      rw [hc]; push_cast; nlinarith
    have hpowL : L_box * L_box ^ (-(A_q / 2)) = L_box ^ (1 - A_q / 2) := by
      rw [show L_box * L_box ^ (-(A_q / 2)) = L_box ^ (1 : ℝ) * L_box ^ (-(A_q / 2)) by rw [Real.rpow_one],
        ← Real.rpow_add hLbox_pos, sub_eq_add_neg]
    calc q27 x h k Jtilde * ∑ j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
            Real.sqrt (((2 * (⌊((4 * M * N + h : ℕ) : ℝ) / (2 : ℝ) ^ j⌋₊ + 1) + 1 : ℕ) : ℝ) *
              q68_comp x h k Jtilde M N α_pure β j)
        ≤ (3 : ℝ) ^ k * ∑ _j ∈ Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ),
            (Real.sqrt (6 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2))) := by
          apply mul_le_mul hV_le (Finset.sum_le_sum hterm)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ k * (((Icc (-1 : ℤ) ((Nat.log 2 x : ℕ) : ℤ)).card : ℝ) *
            (Real.sqrt (6 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 : ℝ) ^ k * ((8 * L_box) *
            (Real.sqrt (6 * ((C_eta : ℝ) + 5)) * ((M * N : ℕ) : ℝ) * L_box ^ (-(A_q / 2)))) := by
          gcongr
      _ = C_p * ((M * N : ℕ) : ℝ) * (L_box * L_box ^ (-(A_q / 2))) := by dsimp only [C_p]; ring
      _ = C_p * ((M * N : ℕ) : ℝ) * L_box ^ (1 - A_q / 2) := by rw [hpowL]

end

end KcSatheShift

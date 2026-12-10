import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.CompBase
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.WheelCert

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BP01 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
theorem oddComp_cases {q : ℕ} (h3 : 3 ≤ q) (h52 : q ≤ 52) (hodd : Odd q) (hnp : ¬Nat.Prime q) :
    IsOddComp q := by
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have hk25 : k ≤ 25 := by omega
  unfold IsOddComp
  interval_cases k
  all_goals first
    | (exfalso; exact hnp (by decide))
    | decide

noncomputable def residueRange (n q a : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => Nat.mod k q = Nat.mod a q

noncomputable def psiMod (n q a : ℕ) : ℝ :=
  ∑ k ∈ residueRange n q a, ArithmeticFunction.vonMangoldt k

theorem psiMod_mono {n m : ℕ} (q a : ℕ) (hm : n ≤ m) : psiMod n q a ≤ psiMod m q a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [residueRange, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg

abbrev AF := ArithmeticFunction ℝ

noncomputable section LogSplit
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n; simp [D, ArithmeticFunction.pmul_apply, sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n; by_cases hn : n = 1 <;> simp [D, ArithmeticFunction.pmul_apply, hn]

theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

noncomputable def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0

theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]

theorem above_one (f : AF) : above f 1 := by
  intro n hn; have h0 : n = 0 := by omega
  subst h0; simp

theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn; simp [D, ArithmeticFunction.pmul_apply, h _ hn]

noncomputable def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0, by simp⟩

noncomputable def largeFactors (f : AF) (B : ℕ) : AF := f - shortFactors f B

theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]

theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B + 1) * (B + 1)) :
    (D F * U) n = (D (shortFactors F B) * V) n + D (U * largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc _ = (D F * U - D Q) * (S * V) - D S * V := by change _ = _ * (shortFactors F B * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B + 1) := above_large F B
  have hQ : above Q (B + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B + 1) * (B + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]

noncomputable def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩

theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha, if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]

theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n; by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]

theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]

theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B + 1) * (B + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B) * V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) :=
    ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [at_one]; exact isUnit_one)
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq

noncomputable def atoms (B : ℕ) : AF := shortFactors (rough W9 ζ) B - 1

noncomputable def kSmallW9 : PLift (∀ k : Fin 29, k.val.Coprime W9 → k.val = 1) := ⟨by decide +kernel⟩

theorem min_rough_W9 {n : ℕ} (hn : 1 < n) (hc : n.Coprime W9) : 29 ≤ n := by
  by_contra! h
  have := kSmallW9.down ⟨n, h⟩ hc
  change n = 1 at this
  omega

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 29 := by
  intro n hn
  change (if n ≤ B then (if n.Coprime W9 then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime W9
  · have eq : n = 1 := kSmallW9.down ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]

theorem above_pow {A : AF} {c : ℕ} (ha : above A c) (k : ℕ) : above (A ^ k) (c ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha

theorem power_rule (A : AF) (k : ℕ) : D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]; ring

theorem coeff_deriv_pow (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  have h1 : (D (A ^ (k + 1))) n = Real.log n * (A ^ (k + 1)) n := by
    simp [D, ArithmeticFunction.pmul_apply, mul_comm]
  rw [h1] at h
  have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  field_simp [hpos]
  linarith only [h]

theorem short_expansion (B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough W9 ζ) B * V = 1) (n : ℕ) (hn : n ≤ XMAX) :
    (D (shortFactors (rough W9 ζ) B) * V) n =
      ∑ m ∈ range 7, (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (atoms B ^ (m + 1)) n := by
  let A := atoms B
  have hS : shortFactors (rough W9 ζ) B = 1 + A := by dsimp [A, atoms]; abel
  have hDA : D (shortFactors (rough W9 ζ) B) = D A := by
    rw [hS]
    ext k; simp [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.add_apply, ArithmeticFunction.one_apply]
    by_cases hk : k = 1 <;> simp [hk]
  let P : AF := ∑ m ∈ range 7, (-1 : AF) ^ m * (A ^ m)
  have hgeo : (1 + A) * P = 1 + A ^ 7 := by
    dsimp [P]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hdiff : V - P = -(A ^ 7 * V) := by
    have h1 : (1 + A) * (V - P) = -(A ^ 7) := by
      rw [mul_sub, ← hS, hV, hS, hgeo]; ring
    have h2 : (V - P) = V * ((1 + A) * (V - P)) := by
      rw [← mul_assoc, mul_comm V (1 + A), ← hS, hV, one_mul]
    rw [h2, h1]; ring
  have hzero : above (D A * (A ^ 7 * V)) (29 ^ 8) := by
    have hA := atoms_above B hB
    have h7 := above_pow hA 7
    have h8 : 29 * (29 ^ 7 * 1) = 29 ^ 8 := by ring
    rw [← h8]
    exact above_mul (above_D hA) (above_mul h7 (above_one V))
  have hlt : n < 29 ^ 8 := by unfold XMAX at hn; omega
  have hkill : (D A * V) n = (D A * P) n := by
    have hsub : (D A * V) n - (D A * P) n = (D A * (V - P)) n := by
      rw [mul_sub]; rfl
    have hneg : (D A * (V - P)) n = -((D A * (A ^ 7 * V)) n) := by
      rw [hdiff, show D A * -(A ^ 7 * V) = -(D A * (A ^ 7 * V)) by ring]; rfl
    rw [hneg, hzero n hlt, neg_zero] at hsub
    linarith
  rw [hDA, hkill]
  have neg_one_pow_mul : ∀ (m : ℕ) (f : AF), ((-1 : AF) ^ m * f) n = (-1 : ℝ) ^ m * f n := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, mul_assoc, show (-1 : AF) * f = -f by ring]
      have hnegf : ((-1 : AF) ^ m * -f) n = -(((-1 : AF) ^ m * f) n) := by
        rw [show (-1 : AF) ^ m * -f = -((-1 : AF) ^ m * f) by ring]; rfl
      rw [hnegf, ih]; ring
  have hsum : (D A * P) n = ∑ m ∈ range 7, (-1 : ℝ) ^ m * (D A * A ^ m) n := by
    have hP : D A * P = ∑ m ∈ range 7, (-1 : AF) ^ m * (D A * A ^ m) := by
      dsimp [P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hP]
    have eval_sum : ∀ S : Finset ℕ, ∀ f : ℕ → AF, (∑ m ∈ S, f m) n = ∑ m ∈ S, (f m) n := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha, ih]
    rw [eval_sum]
    refine Finset.sum_congr rfl fun m _ => neg_one_pow_mul m (D A * A ^ m)
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_deriv_pow A n m]; ring

theorem log_xhi_le : Real.log (XMAX : ℝ) ≤ 26 := by
  have h1 : (XMAX : ℝ) ≤ (2 : ℝ) ^ 37 := by norm_num [XMAX]
  have h2 := Real.log_le_log (by norm_num [XMAX] : (0 : ℝ) < (XMAX : ℝ)) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : (XMAX : ℝ) = 100200000000 := by norm_num [XMAX]
  rw [h3]
  linarith [Real.log_two_lt_d9]

theorem nonrough_vonMangoldt_bounds (n q a : ℕ) (hn : n ≤ XMAX) :
    0 ≤ (∑ k ∈ (residueRange n q a).filter (fun k => ¬k.Coprime W9), ArithmeticFunction.vonMangoldt k) ∧
      (∑ k ∈ (residueRange n q a).filter (fun k => ¬k.Coprime W9), ArithmeticFunction.vonMangoldt k) ≤ 250 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  · have hle_all : ∑ k ∈ (residueRange n q a).filter (fun k => ¬k.Coprime W9), ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ (Finset.range (XMAX + 1)).filter (fun k => ¬k.Coprime W9), ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_filter, residueRange, Finset.mem_range] at hk ⊢
        exact ⟨by omega, hk.2⟩
      · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    refine hle_all.trans ?_
    have hcov : ∀ k ∈ (Finset.range (XMAX + 1)).filter (fun k => ¬k.Coprime W9),
        ArithmeticFunction.vonMangoldt k ≤
          ∑ p ∈ w9Primes.toFinset, if ∃ e ∈ Finset.Icc 1 36, k = p ^ e then Real.log (p : ℝ) else 0 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      by_cases hpp : IsPrimePow k
      · obtain ⟨p, e, hp_r, he, hpe⟩ := hpp
        have hp : p.Prime := Nat.prime_iff.mpr hp_r
        subst hpe
        have hp_w9 : p ∈ w9Primes.toFinset := by
          have hdvd : p ∣ W9 := by
            by_contra hnd
            have hcop : p.Coprime W9 := hp.coprime_iff_not_dvd.mpr hnd
            exact hk.2 (hcop.pow_left e)
          have hple : p ≤ 23 := by
            rw [show W9 = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) by decide] at hdvd
            simp only [hp.dvd_mul] at hdvd
            rcases hdvd with h | h | h | h | h | h | h | h | h <;>
              exact (Nat.le_of_dvd (by decide) h).trans (by decide)
          have hmem : ∀ d < 24, d.Prime → d ∈ w9Primes := by decide +kernel
          exact List.mem_toFinset.mpr (hmem p (by omega) hp)
        have he36 : e ≤ 36 := by
          by_contra! h37
          have h2 : 2 ^ 37 ≤ p ^ e :=
            (Nat.pow_le_pow_left hp.two_le 37).trans (Nat.pow_le_pow_right hp.pos h37)
          have hbig : XMAX < 2 ^ 37 := by decide
          omega
        have hv : ArithmeticFunction.vonMangoldt (p ^ e) = Real.log (p : ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_apply_pow he.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
        rw [hv]
        refine Finset.single_le_sum (f := fun q => if ∃ m ∈ Finset.Icc 1 36, p ^ e = q ^ m then Real.log (q : ℝ) else 0)
          (fun q hq => by
            split_ifs
            · exact Real.log_nonneg (by
                have hq2 : ∀ r ∈ w9Primes, 1 ≤ r := by decide
                exact_mod_cast hq2 q (List.mem_toFinset.mp hq))
            · exact le_rfl) hp_w9 |>.trans_eq' ?_
        rw [ite_eq_left ⟨e, Finset.mem_Icc.mpr ⟨he, he36⟩, rfl⟩]
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
        exact Finset.sum_nonneg fun q hq => by
          split_ifs
          · exact Real.log_nonneg (by
              have hq2 : ∀ r ∈ w9Primes, 1 ≤ r := by decide
              exact_mod_cast hq2 q (List.mem_toFinset.mp hq))
          · exact le_rfl
    have hsum1 := Finset.sum_le_sum hcov
    rw [Finset.sum_comm] at hsum1
    refine hsum1.trans ?_
    have heach : ∀ p ∈ w9Primes.toFinset,
        (∑ k ∈ (Finset.range (XMAX + 1)).filter (fun k => ¬k.Coprime W9),
          if ∃ e ∈ Finset.Icc 1 36, k = p ^ e then Real.log (p : ℝ) else 0) ≤ 26 := by
      intro p hp
      have hp_prime : p.Prime := by
        have : ∀ r ∈ w9Primes, r.Prime := by decide
        exact this p (List.mem_toFinset.mp hp)
      let S := (Finset.Icc 1 36).filter (fun e => p ^ e ≤ XMAX)
      have hcard_le : (∑ k ∈ (Finset.range (XMAX + 1)).filter (fun k => ¬k.Coprime W9),
          if ∃ e ∈ Finset.Icc 1 36, k = p ^ e then Real.log (p : ℝ) else 0) ≤
          ∑ e ∈ S, Real.log (p : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le))
        exact_mod_cast Finset.card_le_card_of_injOn (fun k => Nat.log p k)
          (fun k hk => by
            have hk1 := (Finset.mem_filter.mp hk).1
            have hk2 := (Finset.mem_filter.mp hk).2
            have hk_lt : k < XMAX + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
            obtain ⟨e, he, rfl⟩ := hk2
            dsimp only
            rw [Nat.log_pow hp_prime.one_lt]
            exact Finset.mem_filter.mpr ⟨he, by omega⟩)
          (fun k1 hk1 k2 hk2 hlog => by
            obtain ⟨e1, _, rfl⟩ := (Finset.mem_filter.mp hk1).2
            obtain ⟨e2, _, rfl⟩ := (Finset.mem_filter.mp hk2).2
            dsimp only at hlog
            rw [Nat.log_pow hp_prime.one_lt, Nat.log_pow hp_prime.one_lt] at hlog
            rw [hlog])
      refine hcard_le.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hS : S.card = 0
      · rw [hS]; norm_num
      · have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
        let emax := S.max' hne
        have hmem := S.max'_mem hne
        have hple : p ^ emax ≤ XMAX := (Finset.mem_filter.mp hmem).2
        have hcard_emax : S.card ≤ emax := by
          have hsubS : S ⊆ Finset.Icc 1 emax := fun e he =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1, S.le_max' e he⟩
          exact (Finset.card_le_card hsubS).trans (by simp)
        have hlogp : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
        calc (S.card : ℝ) * Real.log (p : ℝ)
            ≤ (emax : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_emax) hlogp
          _ = Real.log (((p ^ emax : ℕ) : ℝ)) := by rw [Nat.cast_pow, Real.log_pow]
          _ ≤ Real.log (XMAX : ℝ) := Real.log_le_log (by exact_mod_cast Nat.pow_pos hp_prime.pos) (by exact_mod_cast hple)
          _ ≤ 26 := log_xhi_le
    have hsum2 := Finset.sum_le_sum heach
    have hcard9 : w9Primes.toFinset.card = 9 := by decide
    rw [Finset.sum_const, hcard9, nsmul_eq_mul] at hsum2
    norm_num at hsum2
    linarith

end LogSplit
namespace MicroGrid
noncomputable abbrev hStep : ℝ := 1 / 2048

noncomputable abbrev hLo : ℝ := hStep - hStep ^ 4 / 16

theorem anchor_single_step (t : ℕ) (ht : Q ≤ t) :
    (t : ℝ) * Real.exp hLo ≤ nextAnchor t ∧ (nextAnchor t : ℝ) ≤ (t : ℝ) * Real.exp hStep := by
  have upper : (1 : ℝ) + 25171969 / 51539607552 ≤ Real.exp hStep := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (show 0 ≤ hStep by norm_num) 4)
    norm_num [hStep, Finset.sum_range_succ, Nat.factorial]
  have low : Real.exp hLo ≤ 1 + 25171969 / 51539607552 - 1 / (Q : ℝ) := by
    refine (Real.exp_bound' (n := 4) (show 0 ≤ hLo by norm_num [hLo, hStep])
      (show hLo ≤ 1 by norm_num [hLo, hStep]) (by decide)).trans ?_
    norm_num [hLo, hStep, Q, Finset.sum_range_succ, Nat.factorial]
  let d := t * 25171969 / 51539607552
  have lt : (t : ℝ) * 25171969 < 51539607552 * ((d : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (t * 25171969) (by decide : 0 < 51539607552))
  have le : (d : ℝ) * 51539607552 ≤ (t : ℝ) * 25171969 := by
    exact_mod_cast (Nat.div_mul_le_self (t * 25171969) 51539607552)
  have tQ : ((2 : ℝ) ^ 80) ≤ t := by exact_mod_cast ht
  have low' := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg t)
  rw [show (Q : ℝ) = (2 : ℝ) ^ 80 by norm_num [Q]] at low'
  change _ ≤ ((t + d : ℕ) : ℝ) ∧ ((t + d : ℕ) : ℝ) ≤ _
  push_cast
  have unit : 1 ≤ (t : ℝ) / 2 ^ 80 := (le_div_iff₀ (by norm_num)).2 (by simpa using tQ)
  have flo : (t : ℝ) * (25171969 / 51539607552) - 1 ≤ d := by linarith only [lt]
  constructor
  · refine low'.trans ?_
    rw [show (t : ℝ) * (1 + 25171969 / 51539607552 - 1 / 2 ^ 80) =
      t + ((t : ℝ) * (25171969 / 51539607552) - 1) + (1 - (t : ℝ) / 2 ^ 80) by ring]
    linarith only [flo, unit]
  · linarith only [le, mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg t)]

theorem anchor_ge_Q (j : ℕ) : Q ≤ anchor j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (Nat.le_add_right ..)

theorem anchor_interval (b : ℕ) :
    (Q : ℝ) * Real.exp ((b : ℝ) * (1 / 2048 - (1 / 2048) ^ 4 / 16)) ≤ anchor b ∧
      (anchor b : ℝ) ≤ (Q : ℝ) * Real.exp ((b : ℝ) / 2048) := by
  have h : ∀ j : ℕ, (Q : ℝ) * Real.exp ((j : ℝ) * hLo) ≤ anchor j ∧
      (anchor j : ℝ) ≤ (Q : ℝ) * Real.exp ((j : ℝ) * hStep) := by
    intro j
    induction j with
    | zero => simp [anchor]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, Real.exp_add, Real.exp_add,
        ← mul_assoc, ← mul_assoc]
      have st := anchor_single_step _ (anchor_ge_Q j)
      exact ⟨(mul_le_mul_of_nonneg_right ih.1 (Real.exp_pos _).le).trans st.1,
        st.2.trans (mul_le_mul_of_nonneg_right ih.2 (Real.exp_pos _).le)⟩
  simpa only [hStep, hLo, mul_one_div] using h b

noncomputable def poly (r : ℝ) : ℝ := 1 + r + r ^ 2 / 2

theorem local_bounds {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2048) :
    Real.exp (r - (1 / 2048 : ℝ) ^ 3 / 4) ≤ poly r ∧ poly r ≤ Real.exp r := by
  have r1 : r ≤ 1 := by linarith
  have r2 : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr r1)]
  have r0 := pow_nonneg hr 3
  have h0 : 0 ≤ r - r ^ 3 / 4 := by nlinarith only [r2, hr, hr']
  have hv : r - r ^ 3 / 4 ≤ r := by linarith
  constructor
  · have he : r - (1 / 2048 : ℝ) ^ 3 / 4 ≤ r - r ^ 3 / 4 := by
      linarith only [pow_le_pow_left₀ hr hr' 3]
    refine (Real.exp_le_exp.mpr he).trans ?_
    have e := Real.exp_bound' (n := 3) h0 (hv.trans r1) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    dsimp [poly]
    linarith only [e, r0, pow_le_pow_left₀ h0 hv 2, pow_le_pow_left₀ h0 hv 3]
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg hr 3)
    norm_num [poly, Finset.sum_range_succ, Nat.factorial]

noncomputable def edgeVal (b s : ℕ) : ℝ :=
  ((anchor b / 2 ^ 49 : ℕ) : ℝ) / 2 ^ 31 * poly ((s : ℝ) / 524288)

theorem edgeVal_eq (b s : ℕ) :
    edgeVal b s = ((((anchor b / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2) : ℕ) : ℝ)) / (2 : ℝ) ^ 70 := by
  push_cast; dsimp [edgeVal, poly]; ring

theorem edgeVal_bounds (b s : ℕ) (hb : b ≤ 59000) (hs : s ≤ 256) :
    Real.exp (((b : ℝ) * 256 + s) / 524288 - 1 / 2684354560) ≤ edgeVal b s + 1 / 2 ^ 30 ∧
      edgeVal b s ≤ Real.exp (((b : ℝ) * 256 + s) / 524288) := by
  let a := anchor b
  let z := ((a / 2 ^ 49 : ℕ) : ℝ) / 2 ^ 31
  let r := (s : ℝ) / 524288
  have hsR : (s : ℝ) ≤ 256 := by exact_mod_cast hs
  have hbR : (b : ℝ) ≤ 59000 := by exact_mod_cast hb
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hR : r ≤ 1 / 2048 := by dsimp [r]; linarith only [hsR]
  have floorhi : ((a / 2 ^ 49 : ℕ) : ℝ) * (2 : ℝ) ^ 49 ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a (2 ^ 49)
  have floorlo : (a : ℝ) < (2 : ℝ) ^ 49 * (((a / 2 ^ 49 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ a (by decide : 0 < (2 : ℕ) ^ 49))
  have anch := anchor_interval b
  change (Q : ℝ) * _ ≤ (a : ℝ) ∧ (a : ℝ) ≤ (Q : ℝ) * _ at anch
  rw [show (Q : ℝ) = (2 : ℝ) ^ 80 by norm_num [Q]] at anch
  have al : Real.exp ((b : ℝ) * (1 / 2048 - (1 / 2048) ^ 4 / 16)) ≤ z + 1 / 2 ^ 31 := by
    dsimp [z]; linarith only [anch.1, floorlo]
  have ah : z ≤ Real.exp ((b : ℝ) / 2048) := by dsimp [z]; linarith only [anch.2, floorhi]
  have pol := local_bounds hr hR
  have p0 : 0 ≤ poly r := (Real.exp_pos _).le.trans pol.1
  have p2 : poly r ≤ 2 := by
    have hsq := pow_le_pow_left₀ hr hR 2; dsimp [poly]; linarith only [hR, hsq]
  change _ ≤ z * poly r + _ ∧ z * poly r ≤ _
  have expadd : ((b : ℝ) * 256 + s) / 524288 = (b : ℝ) / 2048 + r := by dsimp [r]; ring
  rw [expadd]
  constructor
  · have lt : (b : ℝ) / 2048 + r - 1 / 2684354560 ≤
        (b : ℝ) * (1 / 2048 - (1 / 2048) ^ 4 / 16) + (r - (1 / 2048) ^ 3 / 4) := by linarith only [hbR]
    refine (Real.exp_le_exp.mpr lt).trans ?_
    rw [Real.exp_add]
    have hprod := mul_le_mul al pol.1 (Real.exp_pos _).le (by dsimp [z]; positivity)
    linarith only [hprod, p2]
  · rw [Real.exp_add]
    exact mul_le_mul ah pol.2 p0 (Real.exp_pos _).le

set_option maxRecDepth 4096 in
theorem log_above_edge (b s n : ℕ) (hb : b ≤ 59000) (hs : s ≤ 256)
    (hn : 29 ≤ n) (lo : edge b s < n) :
    ((b : ℝ) * 256 + s - 1 / 4096) / 524288 ≤ Real.log n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nn : (29 : ℝ) ≤ n := by exact_mod_cast hn
  have lo' : (anchor b / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2) < n * 2 ^ 70 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 70)).mp lo
  have hv : edgeVal b s < (n : ℝ) := by
    rw [edgeVal_eq, div_lt_iff₀ (by norm_num)]; exact_mod_cast lo'
  have err := Real.add_one_le_exp ((1 : ℝ) / 2 ^ 34)
  have adj : (n : ℝ) + 1 / 2 ^ 30 ≤ Real.exp (Real.log n + 1 / 2 ^ 34) := by
    rw [Real.exp_add, Real.exp_log hpos]
    linarith only [nn, mul_le_mul_of_nonneg_left err hpos.le]
  have hl := Real.exp_le_exp.mp ((edgeVal_bounds b s hb hs).1.trans (le_trans (add_le_add_left hv.le _) adj))
  linarith only [hl]

set_option maxRecDepth 4096 in
theorem log_below_edge (b s n : ℕ) (hb : b ≤ 59000) (hs : s ≤ 256)
    (hn : 0 < n) (hi : n ≤ edge b s) :
    Real.log n ≤ ((b : ℝ) * 256 + s) / 524288 := by
  apply (Real.log_le_iff_le_exp (show (0 : ℝ) < n by exact_mod_cast hn)).2
  refine le_trans ?_ (edgeVal_bounds b s hb hs).2
  rw [edgeVal_eq, le_div_iff₀ (by norm_num)]
  exact_mod_cast (Nat.le_div_iff_mul_le (Nat.two_pow_pos 70)).mp hi

set_option maxRecDepth 4096 in
theorem edge_range (b s : ℕ) :
    (edge b s : ℝ) ≤ edgeVal b s ∧ edgeVal b s < (edge b s : ℝ) + 1 := by
  rw [edgeVal_eq]
  constructor
  · apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast Nat.div_mul_le_self ((anchor b / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2)) (2 ^ 70)
  · apply (div_lt_iff₀ (by norm_num)).2
    rw [mul_comm ((edge b s : ℝ) + 1)]
    exact_mod_cast Nat.lt_mul_div_succ ((anchor b / 2 ^ 49) * (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2))
      (Nat.two_pow_pos 70)

set_option maxRecDepth 4096 in
theorem node0_log_bounds (j : ℕ) (hj : j ≤ 15000000) (hn : 7000000000 ≤ node0 j) :
    ((j : ℝ) + 1 / 2 - 1 / 512) / 524288 ≤ Real.log (node0 j) ∧
      Real.log (node0 j) ≤ ((j : ℝ) + 1 / 2 + 1 / 512) / 524288 := by
  let b := j / 256
  let s := Nat.mod j 256
  let e := edge b s
  let x := node0 j
  let h : ℝ := 1 / 1048576
  let y : ℝ := (j : ℝ) / 524288
  have jb : (b : ℝ) * 256 + s = j := by exact_mod_cast Nat.div_add_mod' j 256
  have cap : b ≤ 59000 := by dsimp [b]; omega
  have capS : s ≤ 256 := (Nat.mod_lt j (by decide : 0 < 256)).le
  have bounds := edgeVal_bounds b s cap capS
  rw [jb] at bounds
  have n0 : (7000000000 : ℝ) ≤ x := by exact_mod_cast hn
  have xpos : (0 : ℝ) < x := by linarith
  have eu : (x : ℝ) * 1048576 ≤ (e : ℝ) * 1048577 := by
    exact_mod_cast Nat.div_mul_le_self (e * 1048577) 1048576
  have el : (e : ℝ) * 1048577 < 1048576 * ((x : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (e * 1048577) (by decide : 0 < 1048576)
  have edgeR := edge_range b s
  change (e : ℝ) ≤ edgeVal b s ∧ edgeVal b s < (e : ℝ) + 1 at edgeR
  have hpos : 0 ≤ 1 + h := by norm_num [h]
  have exph : Real.exp (h - h ^ 2) ≤ 1 + h := by
    refine (Real.exp_bound' (n := 2) (show 0 ≤ h - h ^ 2 by norm_num [h])
      (show h - h ^ 2 ≤ 1 by norm_num [h]) (by decide)).trans ?_
    norm_num [h, Finset.sum_range_succ, Nat.factorial]
  have upper : (x : ℝ) ≤ Real.exp (y + h) := by
    rw [Real.exp_add]
    have h1 : (x : ℝ) ≤ (e : ℝ) * (1 + h) := by dsimp [h]; linarith only [eu]
    have h2 := edgeR.1.trans bounds.2
    have hs : 1 + h ≤ Real.exp h := by linarith only [Real.add_one_le_exp h]
    exact h1.trans (mul_le_mul h2 hs hpos (Real.exp_pos _).le)
  have lower : Real.exp (y - 1 / 2684354560 + (h - h ^ 2)) ≤ Real.exp (Real.log x + 1 / 2 ^ 30) := by
    rw [Real.exp_add, Real.exp_add (Real.log _), Real.exp_log xpos]
    have vpos : 0 ≤ edgeVal b s := (Nat.cast_nonneg _).trans edgeR.1
    have ep := mul_le_mul bounds.1 exph (Real.exp_pos _).le (by linarith : 0 ≤ edgeVal b s + 1 / 2 ^ 30)
    have growth := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 : ℝ) / 2 ^ 30)) xpos.le
    dsimp [h, y] at ep ⊢
    linarith only [ep, edgeR.2, el, n0, growth]
  have lo := Real.exp_le_exp.mp lower
  have hi := (Real.log_le_iff_le_exp xpos).2 upper
  dsimp [h, y] at lo hi
  change _ ≤ Real.log x ∧ Real.log x ≤ _
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

noncomputable def kEdgeLast : PLift (BCUT ≤ rawEdge last0) := ⟨by
  have hb := (edgeVal_bounds 36811 143 (by decide) (by decide)).1
  have hr := (edge_range 36811 143).2
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have hq : (1.2758319 : ℝ) ≤ Real.exp (4871969 / 20000000 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp1 : ((2.7182818283 : ℝ) ^ 17) ≤ Real.exp 17 := by
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 17
  have hp2 : ((1.2758319 : ℝ) ^ 4) ≤ Real.exp (4 * (4871969 / 20000000 : ℝ)) := by
    rw [show (4 : ℝ) * (4871969 / 20000000 : ℝ) = (4 : ℕ) * (4871969 / 20000000 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hq 4
  have hexp : (64000002 : ℝ) ≤ Real.exp (((36811 : ℝ) * 256 + 143) / 524288 - 1 / 2684354560) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show (17 : ℝ) + 4 * (4871969 / 20000000) ≤ ((36811 : ℝ) * 256 + 143) / 524288 - 1 / 2684354560 by norm_num))
    rw [Real.exp_add]
    have hm := mul_le_mul hp1 hp2 (by positivity) (Real.exp_pos _).le
    linarith [hm, show (64000002 : ℝ) ≤ (2.7182818283 : ℝ) ^ 17 * (1.2758319 : ℝ) ^ 4 by norm_num]
  have hreal : (BCUT : ℝ) < (edge 36811 143 : ℝ) + 1 := by
    change (64000000 : ℝ) < (edge 36811 143 : ℝ) + 1
    linarith
  have hnat : BCUT < edge 36811 143 + 1 := by exact_mod_cast hreal
  change BCUT ≤ edge 36811 143
  omega⟩

noncomputable def kEdgeFirstLo : PLift (rawEdge (first0 - 1) < 29) := ⟨by
  have hb := (edgeVal_bounds 6896 56 (by decide) (by decide)).2
  have hr := (edge_range 6896 56).1
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hq : Real.exp (24071 / 262144 : ℝ) ≤ (1.0961718 : ℝ) := by
    refine (Real.exp_bound' (n := 5) (by norm_num) (by norm_num) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp1 : Real.exp 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 3
  have hp2 : Real.exp (4 * (24071 / 262144 : ℝ)) ≤ (1.0961718 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) * (24071 / 262144 : ℝ) = (4 : ℕ) * (24071 / 262144 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hq 4
  have hexp : Real.exp (((6896 : ℝ) * 256 + 56) / 524288) < 29 := by
    rw [show ((6896 : ℝ) * 256 + 56) / 524288 = (3 : ℝ) + 4 * (24071 / 262144) by norm_num, Real.exp_add]
    exact (mul_le_mul hp1 hp2 (Real.exp_pos _).le (by positivity)).trans_lt (by norm_num)
  have hreal : (edge 6896 56 : ℝ) < (29 : ℝ) := lt_of_le_of_lt (hr.trans hb) hexp
  change edge 6896 56 < 29
  exact_mod_cast hreal⟩

theorem reaches0 {m : ℕ} (hm : m ≤ BCUT) : ∃ j, m ≤ endpoint0 j :=
  ⟨last0, by unfold endpoint0; exact le_min hm (hm.trans kEdgeLast.down)⟩

noncomputable def bin0 (m : ℕ) : ℕ :=
  if h : m ≤ BCUT then Nat.find (reaches0 h) else last0

theorem bin0_within {m : ℕ} (hm : m ≤ BCUT) : m ≤ endpoint0 (bin0 m) := by
  simpa only [bin0, dif_pos hm] using Nat.find_spec (reaches0 hm)

theorem bin0_minimal {m j : ℕ} (hm : m ≤ BCUT) (h : m ≤ endpoint0 j) : bin0 m ≤ j := by
  simpa only [bin0, dif_pos hm] using Nat.find_min' (reaches0 hm) h

theorem bin0_le_last0 {m : ℕ} (hm : m ≤ BCUT) : bin0 m ≤ last0 :=
  bin0_minimal hm (by unfold endpoint0; exact le_min hm (hm.trans kEdgeLast.down))

theorem pos_index (j : ℕ) :
    ((j / 256 : ℕ) : ℝ) * 256 + ((Nat.mod j 256 + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
  have h : j / 256 * 256 + Nat.mod j 256 = j := Nat.div_add_mod' j 256
  exact_mod_cast (show j / 256 * 256 + (Nat.mod j 256 + 1) = j + 1 by omega)

theorem endpoint0_upper {j m : ℕ} (hj : j / 256 ≤ 59000) (hm : 0 < m) (h : m ≤ endpoint0 j) :
    Real.log m ≤ ((j : ℝ) + 1) / 524288 := by
  have hp : m ≤ rawEdge j := h.trans (min_le_right ..)
  have hmod : Nat.mod j 256 < 256 := Nat.mod_lt j (by decide)
  have he := log_below_edge _ _ _ hj (by omega) hm hp
  rwa [pos_index j] at he

theorem endpoint0_lower {j m : ℕ} (hj : j / 256 ≤ 59000) (hm : 29 ≤ m) (ht : m ≤ BCUT) (h : endpoint0 j < m) :
    ((j : ℝ) + 1 - 1 / 4096) / 524288 ≤ Real.log m := by
  have hp : rawEdge j < m := by unfold endpoint0 at h; omega
  have hmod : Nat.mod j 256 < 256 := Nat.mod_lt j (by decide)
  have he := log_above_edge _ _ _ hj (by omega) hm hp
  rwa [pos_index j] at he

theorem bin0_ge_first0 {m : ℕ} (hl : 29 ≤ m) (ht : m ≤ BCUT) : first0 ≤ bin0 m := by
  by_contra! h
  have hlog_m := endpoint0_upper (show bin0 m / 256 ≤ 59000 by unfold first0 at h; omega) (by omega) (bin0_within ht)
  have hlog_29 := endpoint0_lower (j := first0 - 1) (by decide) (m := 29) (by decide) (by decide)
    (by unfold endpoint0; exact lt_of_le_of_lt (min_le_right ..) kEdgeFirstLo.down)
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 29) (show (29 : ℝ) ≤ m by exact_mod_cast hl)
  have hstrict : ((bin0 m : ℝ) + 1) ≤ ((first0 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show bin0 m + 1 ≤ first0 - 1 by
      by_cases heq : bin0 m = first0 - 1
      · exfalso
        have hw := bin0_within ht
        rw [heq] at hw
        have := le_trans hw (min_le_right ..)
        have := kEdgeFirstLo.down
        omega
      · omega)
  norm_num [first0] at hlog_29 hstrict
  linarith only [hlog_m, hlog_29, hmono, hstrict]

theorem bin0_bounds {m : ℕ} (hl : 29 ≤ m) (ht : m ≤ BCUT) :
    ((bin0 m : ℝ) - 1 / 4096) / 524288 ≤ Real.log m ∧
      Real.log m ≤ ((bin0 m : ℝ) + 1) / 524288 := by
  have hge := bin0_ge_first0 hl ht
  have hle := bin0_le_last0 ht
  have hp : 0 < bin0 m := by unfold first0 at hge; omega
  have hprev : endpoint0 (bin0 m - 1) < m := by
    by_contra! h
    have := bin0_minimal ht h
    omega
  have lo := endpoint0_lower (j := bin0 m - 1) (by unfold last0 at hle; omega) hl ht hprev
  have hcast : ((bin0 m - 1 : ℕ) : ℝ) + 1 = (bin0 m : ℝ) := by
    exact_mod_cast (show bin0 m - 1 + 1 = bin0 m by omega)
  rw [hcast] at lo
  exact ⟨lo, endpoint0_upper (by unfold last0 at hle; omega) (by omega) (bin0_within ht)⟩

noncomputable def binQ (sh m : ℕ) : ℕ := bin0 m >>> sh

theorem binQ_bounds {sh m : ℕ} (hsh : sh ≤ 3) (hl : 29 ≤ m) (ht : m ≤ BCUT) :
    ((binQ sh m : ℝ) - 1 / 4096) / (Mq sh : ℝ) ≤ Real.log m ∧
      Real.log m ≤ ((binQ sh m : ℝ) + 1) / (Mq sh : ℝ) := by
  have hb := bin0_bounds hl ht
  have hpow : (2 : ℕ) ^ sh ∣ 524288 := by
    interval_cases sh <;> decide
  have hMq : (Mq sh : ℝ) * (2 : ℝ) ^ sh = 524288 := by
    unfold Mq M0
    rw [Nat.shiftRight_eq_div_pow]
    exact_mod_cast Nat.div_mul_cancel hpow
  have hMq_pos : (0 : ℝ) < (Mq sh : ℝ) := by
    have : 0 < Mq sh := by unfold Mq M0; interval_cases sh <;> decide
    exact_mod_cast this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ sh := by exact_mod_cast Nat.one_le_pow sh 2 (by decide)
  have hdiv1 : binQ sh m * 2 ^ sh ≤ bin0 m := by
    unfold binQ; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
  have hdiv2 : bin0 m + 1 ≤ (binQ sh m + 1) * 2 ^ sh := by
    unfold binQ; rw [Nat.shiftRight_eq_div_pow]
    have := Nat.lt_mul_div_succ (bin0 m) (Nat.two_pow_pos sh)
    rw [Nat.mul_comm] at this
    omega
  have hr1 : (binQ sh m : ℝ) * (2 : ℝ) ^ sh ≤ (bin0 m : ℝ) := by exact_mod_cast hdiv1
  have hr2 : (bin0 m : ℝ) + 1 ≤ ((binQ sh m : ℝ) + 1) * (2 : ℝ) ^ sh := by exact_mod_cast hdiv2
  constructor
  · rw [div_le_iff₀ hMq_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 524288)).mp hb.1
    rw [← hMq] at h1
    nlinarith only [h1, hr1, h2pos, h2ge1]
  · rw [le_div_iff₀ hMq_pos]
    have h2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 524288)).mp hb.2
    rw [← hMq] at h2
    nlinarith only [h2, hr2, h2pos]

theorem nodeQ_log_bounds {sh j : ℕ} (hsh : sh ≤ 3) (hj : j <<< sh ≤ 15000000)
    (hn : 7000000000 ≤ nodeQ sh j) :
    ((j : ℝ) + 1 / 32) / (Mq sh : ℝ) ≤ Real.log (nodeQ sh j) ∧
      Real.log (nodeQ sh j) ≤ ((j : ℝ) + 3 / 4) / (Mq sh : ℝ) := by
  have hb := node0_log_bounds (j <<< sh) hj hn
  have hpow : (2 : ℕ) ^ sh ∣ 524288 := by interval_cases sh <;> decide
  have hMq : (Mq sh : ℝ) * (2 : ℝ) ^ sh = 524288 := by
    unfold Mq M0; rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_cancel hpow
  have hMq_pos : (0 : ℝ) < (Mq sh : ℝ) := by
    have : 0 < Mq sh := by unfold Mq M0; interval_cases sh <;> decide
    exact_mod_cast this
  have h2le : (2 : ℝ) ^ sh ≤ 8 := by exact_mod_cast (by interval_cases sh <;> decide : 2 ^ sh ≤ 8)
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ sh := by exact_mod_cast Nat.one_le_pow sh 2 (by decide)
  have hjsh : ((j <<< sh : ℕ) : ℝ) = (j : ℝ) * (2 : ℝ) ^ sh := by
    rw [Nat.shiftLeft_eq]; push_cast; rfl
  rw [hjsh] at hb
  change _ ≤ Real.log (node0 (j <<< sh)) ∧ Real.log (node0 (j <<< sh)) ≤ _
  constructor
  · rw [div_le_iff₀ hMq_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 524288)).mp hb.1
    rw [← hMq] at h1
    nlinarith only [h1, h2le, h2ge]
  · rw [le_div_iff₀ hMq_pos]
    have h2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 524288)).mp hb.2
    rw [← hMq] at h2
    nlinarith only [h2, h2le, h2ge]

end MicroGrid
noncomputable section ShortTransfer
open Finset MicroGrid
abbrev Atom (B : ℕ) := {a : Fin (B + 1) // 1 < a.val ∧ a.val.Coprime W9}

noncomputable def aval {B : ℕ} (a : Atom B) : ℕ := a.val.val

theorem aval_pos {B : ℕ} (a : Atom B) : 0 < aval a := Nat.zero_lt_one.trans a.prop.1

theorem aval_ge29 {B : ℕ} (a : Atom B) : 29 ≤ aval a := min_rough_W9 a.prop.1 a.prop.2

theorem aval_le {B : ℕ} (a : Atom B) : aval a ≤ B := Nat.lt_succ_iff.mp a.val.isLt

abbrev Tuple (B k : ℕ) := Fin k → Atom B

noncomputable def tprod {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, aval (t i)

noncomputable def tindex {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (aval (t i))

noncomputable def point (m : ℕ+) : AF :=
  ⟨fun n => if (m : ℕ) = n then 1 else 0, by simp [m.property.ne']⟩

theorem point_mul (m n : ℕ+) : point (m * n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m : ℕ) * n = x then (1 : ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m : ℕ) = p.1 then 1 else 0) * (if (n : ℕ) = p.2 then 1 else 0)
  by_cases h : (m : ℕ) * n = x
  · subst x
    have hm : ((m : ℕ), (n : ℕ)) ∈ ((m : ℕ) * n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u, v⟩ _ hne
      by_cases hu : (m : ℕ) = u
      · have hv : (n : ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]; symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    have hprod : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m : ℕ) = u
    · have hv : (n : ℕ) ≠ v := fun hv => h (by simpa [hu, hv] using hprod)
      simp [hv]
    · simp [hu]

noncomputable def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul

noncomputable def atomPos {B : ℕ} (a : Atom B) : ℕ+ := ⟨aval a, aval_pos a⟩

theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, ArithmeticFunction.add_apply, ih]

theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) :
    atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime W9 then (ArithmeticFunction.zeta : AF) n else 0 else 0) - (1 : AF) n =
    ∑ a : Atom B, if aval a = n then (1 : ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime W9
  · let a : Atom B := ⟨⟨n, by omega⟩, hn.1, hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a, aval, hn.2.1, hn.2.2, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb; apply if_neg; intro he; exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n = 0
      · simp [h0]
      by_cases h1 : n = 1
      · simp [h1, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _; apply if_neg; rintro rfl
      exact hn ⟨a.prop.1, aval_le a, a.prop.2⟩

theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if tprod t = n then (1 : ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← map_prod]
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1 : ℝ) else 0) = _
  rw [map_prod]; rfl

theorem weighted_power_as_tuples (B k x q a : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ residueRange x q a, Real.log n * (atoms B ^ k) n) =
      ∑ t : Tuple B k, if tprod t ≤ x ∧ Nat.mod (tprod t) q = Nat.mod a q then Real.log (tprod t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [residueRange, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

noncomputable def countQ (q B : ℕ) (bin : ℕ → ℕ) (k a i : ℕ) : ℕ :=
  ∑ t : Tuple B k, if tindex bin t = i ∧ Nat.mod (tprod t) q = Nat.mod a q then 1 else 0

theorem weighted_countsQ (q B : ℕ) (bin : ℕ → ℕ) (k a : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (countQ q B bin k a i : ℝ) =
      ∑ t : Tuple B k, if tindex bin t ∈ S ∧ Nat.mod (tprod t) q = Nat.mod a q then w (tindex bin t) else 0 := by
  classical
  simp_rw [countQ, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : Nat.mod (tprod t) q = Nat.mod a q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

noncomputable def lowWeightQ (sh k i : ℕ) : ℝ := ((i : ℝ) - (k : ℝ) / 4096) / (Mq sh : ℝ)

noncomputable def highWeightQ (sh k i : ℕ) : ℝ := ((i : ℝ) + (k : ℝ)) / (Mq sh : ℝ)

theorem tuple_log_bounds {sh k : ℕ} (hsh : sh ≤ 3) (t : Tuple BCUT k) :
    lowWeightQ sh k (tindex (binQ sh) t) ≤ Real.log (tprod t) ∧
      Real.log (tprod t) ≤ highWeightQ sh k (tindex (binQ sh) t) := by
  have hlog : Real.log (tprod t) = ∑ i, Real.log (aval (t i)) := by
    simp only [tprod, Nat.cast_prod]
    rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (aval_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s := univ) (fun i _ => (binQ_bounds hsh (aval_ge29 (t i)) (aval_le (t i))).1)
  have hi := Finset.sum_le_sum (s := univ) (fun i _ => (binQ_bounds hsh (aval_ge29 (t i)) (aval_le (t i))).2)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeightQ, highWeightQ, tindex, Nat.cast_sum, div_eq_mul_inv]
  constructor <;> linarith

theorem weighted_power_boundsQ {q sh k a x j : ℕ} (hsh : sh ≤ 3) (hx : 0 < x) (hk : k ≤ 7)
    (lo : ((j : ℝ) + 1 / 32) / (Mq sh : ℝ) ≤ Real.log x)
    (hi : Real.log x ≤ ((j : ℝ) + 3 / 4) / (Mq sh : ℝ)) :
    let mass := ∑ n ∈ residueRange x q a, Real.log n * (atoms BCUT ^ k) n
    (∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j),
        lowWeightQ sh k i * (countQ q BCUT (binQ sh) k a i : ℝ)) ≤ mass ∧
      mass ≤ ∑ i ∈ range (j + 1), highWeightQ sh k i * (countQ q BCUT (binQ sh) k a i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples BCUT k x q a (by decide), weighted_countsQ, weighted_countsQ]
  have hMq_pos : (0 : ℝ) < (Mq sh : ℝ) := by
    have : 0 < Mq sh := by unfold Mq M0; interval_cases sh <;> decide
    exact_mod_cast this
  have transfer (t : Tuple BCUT k) :
      (tindex (binQ sh) t + k ≤ j → tprod t ≤ x) ∧ (tprod t ≤ x → tindex (binQ sh) t ≤ j) := by
    have hh := tuple_log_bounds hsh t
    have hp : (0 : ℝ) < tprod t := by exact_mod_cast Finset.prod_pos (fun i _ => aval_pos (t i))
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (tindex (binQ sh) t : ℝ) + k ≤ j := by exact_mod_cast H
      have h1 : highWeightQ sh k (tindex (binQ sh) t) ≤ ((j : ℝ) + 1 / 32) / (Mq sh : ℝ) := by
        unfold highWeightQ; exact div_le_div_of_nonneg_right (by linarith) hMq_pos.le
      exact_mod_cast (Real.log_le_log_iff hp hx').1 (hh.2.trans (h1.trans lo))
    · intro H
      have HL := Real.log_le_log hp (show (tprod t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j : ℝ) + 1 ≤ tindex (binQ sh) t := by exact_mod_cast (show j + 1 ≤ tindex (binQ sh) t by omega)
      have hkr : (k : ℝ) ≤ 7 := by exact_mod_cast hk
      have h1 : ((j : ℝ) + 3 / 4) / (Mq sh : ℝ) < lowWeightQ sh k (tindex (binQ sh) t) := by
        unfold lowWeightQ; exact div_lt_div_of_pos_right (by linarith) hMq_pos
      linarith only [hh.1, HL, hi, h1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : tindex (binQ sh) t + k ≤ j ∧ Nat.mod (tprod t) q = Nat.mod a q
    · rw [ite_eq_left ⟨⟨by omega, H.1⟩, H.2⟩, ite_eq_left ⟨(transfer t).1 H.1, H.2⟩]
      exact (tuple_log_bounds hsh t).1
    · rw [ite_eq_right (fun h => H ⟨h.1.2, h.2⟩)]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast Finset.prod_pos (fun i _ => aval_pos (t i)))
      · exact le_rfl
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (tuple_log_bounds hsh t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeightQ; positivity
    · rfl

end ShortTransfer
noncomputable section LongAbel
open Finset
noncomputable def wheelCountQ (w q a : ℕ) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun m => m.Coprime w ∧ Nat.mod m q = Nat.mod a q).card

theorem wheelCountQ_succ (w q a m : ℕ) :
    wheelCountQ w q a (m + 1) = wheelCountQ w q a m +
      if (m + 1).Coprime w ∧ Nat.mod (m + 1) q = Nat.mod a q then 1 else 0 := by
  unfold wheelCountQ
  have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hI, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp only [mem_filter, mem_Icc]; omega)]
  · rfl

theorem sum_by_parts_log (f : ℕ → ℕ) (B Y : ℕ) (hBY : B < Y) :
    (∑ m ∈ Ioc B Y, ((f m - f (m - 1) : ℤ) : ℝ) * Real.log (m : ℝ)) =
      (f Y : ℝ) * Real.log (Y : ℝ) - (f B : ℝ) * Real.log (B : ℝ) -
        ∑ m ∈ Ico B Y, (f m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
  induction Y, hBY using Nat.le_induction with
  | base =>
    have h1 : Ioc B (B + 1) = {B + 1} := by ext k; simp only [mem_Ioc, mem_singleton]; omega
    have h2 : Ico B (B + 1) = {B} := by ext k; simp only [mem_Ico, mem_singleton]; omega
    rw [h1, h2, sum_singleton, sum_singleton]
    simp only [Nat.add_sub_cancel]; push_cast; ring
  | succ k hk ih =>
    have h1 : Ioc B (k + 1) = insert (k + 1) (Ioc B k) := by
      ext m; simp only [mem_Ioc, mem_insert]; omega
    have h2 : Ico B (k + 1) = insert k (Ico B k) := by
      ext m; simp only [mem_Ico, mem_insert]; omega
    rw [h1, sum_insert (by simp only [mem_Ioc]; omega), ih,
        h2, sum_insert (by simp only [mem_Ico]; omega)]
    simp only [Nat.add_sub_cancel]; push_cast; ring

theorem sum_Ioc_diff (f : ℕ → ℕ) (B Y : ℕ) (hBY : B < Y) :
    ∑ m ∈ Ioc B Y, ((f m - f (m - 1) : ℤ) : ℝ) = (f Y : ℝ) - (f B : ℝ) := by
  induction Y, hBY using Nat.le_induction with
  | base =>
    have h1 : Ioc B (B + 1) = {B + 1} := by ext k; simp only [mem_Ioc, mem_singleton]; omega
    rw [h1, sum_singleton]; simp only [Nat.add_sub_cancel]; push_cast; ring
  | succ k hk ih =>
    have h1 : Ioc B (k + 1) = insert (k + 1) (Ioc B k) := by ext m; simp only [mem_Ioc, mem_insert]; omega
    rw [h1, sum_insert (by simp only [mem_Ioc]; omega), ih]; simp only [Nat.add_sub_cancel]; push_cast; ring

theorem sum_Ico_log_diff (B Y : ℕ) (hBY : B ≤ Y) :
    ∑ m ∈ Ico B Y, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) = Real.log (Y : ℝ) - Real.log (B : ℝ) := by
  induction Y, hBY using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hI : Ico B (k + 1) = insert k (Ico B k) := by ext m; simp only [mem_Ico, mem_insert]; omega
    rw [hI, sum_insert (by simp only [mem_Ico]; omega), ih]; ring

theorem log_step_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
      Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, ← Real.log_div hm1.ne' hm0.ne']
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
    rw [Real.log_div hm0.ne' hm1.ne'] at h
    have heq : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp [hm1.ne']; ring
    rw [heq] at h
    rw [Real.log_div hm1.ne' hm0.ne']
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
    have heq : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp [hm0.ne']; ring
    linarith

theorem sum_inv_succ_le_log {B Y : ℕ} (hB : 1 ≤ B) (hBY : B ≤ Y) :
    (∑ m ∈ Ico B Y, (1 : ℝ) / ((m : ℝ) + 1)) ≤ Real.log (Y : ℝ) - Real.log (B : ℝ) := by
  calc ∑ m ∈ Ico B Y, (1 : ℝ) / ((m : ℝ) + 1)
      ≤ ∑ m ∈ Ico B Y, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) :=
        Finset.sum_le_sum fun m hm => (log_step_bounds (le_trans hB (mem_Ico.mp hm).1)).1
    _ = Real.log (Y : ℝ) - Real.log (B : ℝ) := by
        induction Y, hBY using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hI : Ico B (k + 1) = insert k (Ico B k) := by ext m; simp only [mem_Ico, mem_insert]; omega
          rw [hI, sum_insert (by simp only [mem_Ico]; omega), ih]; ring

theorem discrete_abel_log_mul {w q a d B Y : ℕ} {ρ E : ℝ}
    (hB : 1 ≤ B) (hBY : B < Y) (hd : 1 ≤ d) (hρ : 0 ≤ ρ) (hE : 0 ≤ E)
    (hcnt : ∀ m : ℕ, |(wheelCountQ w q a m : ℝ) - ρ * (m : ℝ)| ≤ E) :
    |(∑ m ∈ (Ioc B Y).filter (fun m => m.Coprime w ∧ Nat.mod m q = Nat.mod a q),
        Real.log ((d * m : ℕ) : ℝ)) -
      (ρ * (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) + ρ * (B : ℝ) -
        (wheelCountQ w q a B : ℝ) * Real.log ((d * B : ℕ) : ℝ))| ≤
      E * (Real.log ((d * Y : ℕ) : ℝ) + Real.log (Y : ℝ) - Real.log (B : ℝ)) +
        ρ * (Real.log (Y : ℝ) - Real.log (B : ℝ)) := by
  let f : ℕ → ℕ := wheelCountQ w q a
  have hsum_eq :
      (∑ m ∈ (Ioc B Y).filter (fun m => m.Coprime w ∧ Nat.mod m q = Nat.mod a q),
        Real.log ((d * m : ℕ) : ℝ)) =
      ((f Y : ℝ) - (f B : ℝ)) * Real.log (d : ℝ) +
        ∑ m ∈ Ioc B Y, ((f m - f (m - 1) : ℤ) : ℝ) * Real.log (m : ℝ) := by
    have hsplit : ∀ m ∈ Ioc B Y,
        (if m.Coprime w ∧ Nat.mod m q = Nat.mod a q then Real.log ((d * m : ℕ) : ℝ) else 0) =
        ((f m - f (m - 1) : ℤ) : ℝ) * Real.log (d : ℝ) +
          ((f m - f (m - 1) : ℤ) : ℝ) * Real.log (m : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hB (mem_Ioc.mp hm).1.le
      have hsucc := wheelCountQ_succ w q a (m - 1)
      rw [Nat.sub_add_cancel hm1] at hsucc
      have hdiff : ((f m - f (m - 1) : ℤ) : ℝ) =
          if m.Coprime w ∧ Nat.mod m q = Nat.mod a q then (1 : ℝ) else 0 := by
        dsimp [f]; rw [hsucc]; split_ifs <;> push_cast <;> ring
      rw [hdiff]
      split_ifs
      · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0)) (by exact_mod_cast (by omega : m ≠ 0))]; ring
      · ring
    rw [Finset.sum_filter, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_Ioc_diff f B Y hBY]
  rw [hsum_eq, sum_by_parts_log f B Y hBY]
  have hlogdY : Real.log ((d * Y : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (Y : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0)) (by exact_mod_cast (by omega : Y ≠ 0))]
  have hlogdB : Real.log ((d * B : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (B : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : d ≠ 0)) (by exact_mod_cast (by omega : B ≠ 0))]
  -- Split ∑_{m ∈ Ico B Y} f m * Δlog m into main ρ*m*Δlog m and error e_m*Δlog m
  have hsplit_int :
      (∑ m ∈ Ico B Y, (f m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) =
      (∑ m ∈ Ico B Y, ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) +
      (∑ m ∈ Ico B Y, ((f m : ℝ) - ρ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  -- Main integral bounds: ρ*(Y - B) - ρ*(log Y - log B) ≤ ∑ ρ*m*Δlog m ≤ ρ*(Y - B)
  have hmain_hi :
      (∑ m ∈ Ico B Y, ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) ≤
      ρ * ((Y : ℝ) - (B : ℝ)) := by
    calc ∑ m ∈ Ico B Y, ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
        ≤ ∑ m ∈ Ico B Y, ρ := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := le_trans hB (mem_Ico.mp hm).1
          have h1 := (log_step_bounds hm1).2
          have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have h2 : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
            calc (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
                ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hm0.le
              _ = 1 := mul_one_div_cancel hm0.ne'
          rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2 hρ).trans_eq (mul_one ρ)
      _ = ρ * ((Y : ℝ) - (B : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hBY.le]; ring
  have hmain_lo :
      ρ * ((Y : ℝ) - (B : ℝ)) - ρ * (Real.log (Y : ℝ) - Real.log (B : ℝ)) ≤
      (∑ m ∈ Ico B Y, ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) := by
    have hterm : ∀ m ∈ Ico B Y,
        ρ - ρ * (1 / ((m : ℝ) + 1)) ≤ ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans hB (mem_Ico.mp hm).1
      have h1 := (log_step_bounds hm1).1
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1p : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have h2 : 1 - 1 / ((m : ℝ) + 1) ≤ (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
        have heq : 1 - 1 / ((m : ℝ) + 1) = (m : ℝ) * (1 / ((m : ℝ) + 1)) := by field_simp [hm1p.ne']; ring
        rw [heq]; exact mul_le_mul_of_nonneg_left h1 hm0.le
      calc ρ - ρ * (1 / ((m : ℝ) + 1)) = ρ * (1 - 1 / ((m : ℝ) + 1)) := by ring
        _ ≤ ρ * ((m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) := mul_le_mul_of_nonneg_left h2 hρ
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub hBY.le, ← Finset.mul_sum] at hsum
    have hinv := sum_inv_succ_le_log hB hBY.le
    have hmul := mul_le_mul_of_nonneg_left hinv hρ
    linarith only [hsum, hmul]
  -- Error integral bound: |∑ e_m * Δlog m| ≤ E * (log Y - log B)
  have herr_int :
      |∑ m ∈ Ico B Y, ((f m : ℝ) - ρ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))| ≤
      E * (Real.log (Y : ℝ) - Real.log (B : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc ∑ m ∈ Ico B Y, |((f m : ℝ) - ρ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))|
        ≤ ∑ m ∈ Ico B Y, E * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := le_trans hB (mem_Ico.mp hm).1
          have hpos : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) :=
            le_trans (by positivity) (log_step_bounds hm1).1
          rw [abs_mul, abs_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_right (hcnt m) hpos
      _ = E * (Real.log (Y : ℝ) - Real.log (B : ℝ)) := by
          rw [← Finset.mul_sum, sum_Ico_log_diff B Y hBY.le]
  -- Boundary error |(f Y - ρ Y) * log(d Y)| ≤ E * log(d Y)
  have hdY_ge1 : (1 : ℝ) ≤ ((d * Y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd (by omega : 0 < Y)
  have hlogdY_nn : 0 ≤ Real.log ((d * Y : ℕ) : ℝ) := Real.log_nonneg hdY_ge1
  have hbdY : |((f Y : ℝ) - ρ * (Y : ℝ)) * Real.log ((d * Y : ℕ) : ℝ)| ≤ E * Real.log ((d * Y : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlogdY_nn]
    exact mul_le_mul_of_nonneg_right (hcnt Y) hlogdY_nn
  obtain ⟨hi1, hi2⟩ := abs_le.mp herr_int
  obtain ⟨hb1, hb2⟩ := abs_le.mp hbdY
  have halg :
      (((f Y : ℝ) - (f B : ℝ)) * Real.log (d : ℝ) +
        ((f Y : ℝ) * Real.log (Y : ℝ) - (f B : ℝ) * Real.log (B : ℝ) -
          ∑ m ∈ Ico B Y, (f m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)))) -
      (ρ * (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) + ρ * (B : ℝ) - (f B : ℝ) * Real.log ((d * B : ℕ) : ℝ)) =
      ((f Y : ℝ) - ρ * (Y : ℝ)) * Real.log ((d * Y : ℕ) : ℝ) +
        (ρ * ((Y : ℝ) - (B : ℝ)) - ∑ m ∈ Ico B Y, ρ * (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) -
        ∑ m ∈ Ico B Y, ((f m : ℝ) - ρ * (m : ℝ)) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
    rw [hsplit_int, hlogdY, hlogdB]; ring
  rw [halg]
  have hlog_nn : 0 ≤ Real.log (Y : ℝ) - Real.log (B : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hB) (by exact_mod_cast hBY.le))
  have hρl_nn : 0 ≤ ρ * (Real.log (Y : ℝ) - Real.log (B : ℝ)) := mul_nonneg hρ hlog_nn
  exact abs_le.mpr ⟨by linarith only [hb1, hi2, hmain_hi, hρl_nn],
    by linarith only [hb2, hi1, hmain_lo]⟩

theorem muW9_eq {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 1565) :
    muW9 d = if d.Coprime W9 then ArithmeticFunction.moebius d else 0 := by
  by_cases hc : d.Coprime W9
  · have hg : Nat.gcd d W9 = 1 := hc
    simp only [muW9, hg, ne_eq, not_true_eq_false, ↓reduceIte, hc]
    by_cases h1 : d = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have h29 : 29 ≤ d := min_rough_W9 (by omega) hc
      by_cases hp : d.Prime
      · have hnot29 : ¬(Nat.mod d 29 = 0 ∧ d ≠ 29) := by
          rintro ⟨hm, hne⟩
          have hdvd : 29 ∣ d := Nat.dvd_of_mod_eq_zero hm
          exact hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd).symm
        have hnot31 : ¬(Nat.mod d 31 = 0 ∧ d ≠ 31) := by
          rintro ⟨hm, hne⟩
          have hdvd : 31 ∣ d := Nat.dvd_of_mod_eq_zero hm
          exact hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd).symm
        have hnot37 : ¬(Nat.mod d 37 = 0 ∧ d ≠ 37) := by
          rintro ⟨hm, hne⟩
          have hdvd : 37 ∣ d := Nat.dvd_of_mod_eq_zero hm
          exact hne ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hdvd).symm
        have hnsq : ¬(Nat.mod d 841 = 0 ∨ Nat.mod d 961 = 0 ∨ Nat.mod d 1369 = 0) := by
          rintro (h | h | h)
          · have : 29 ∣ d := dvd_trans (by decide : 29 ∣ 841) (Nat.dvd_of_mod_eq_zero h)
            have heq := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp this).symm
            subst heq; norm_num at h
          · have : 31 ∣ d := dvd_trans (by decide : 31 ∣ 961) (Nat.dvd_of_mod_eq_zero h)
            have heq := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp this).symm
            subst heq; norm_num at h
          · have : 37 ∣ d := dvd_trans (by decide : 37 ∣ 1369) (Nat.dvd_of_mod_eq_zero h)
            have heq := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp this).symm
            subst heq; norm_num at h
        rw [ArithmeticFunction.moebius_apply_prime hp]
        simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        split_ifs with hs hc2
        · exfalso; rcases hs with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact hnsq (by tauto)
        · exfalso; rcases hc2 with (h | h) | h
          · exact hnot29 h
          · exact hnot31 h
          · exact hnot37 h
        · rfl
      · -- d is composite, W9-rough, <= 1565 -> minFac d ∈ {29, 31, 37}
        let p := d.minFac
        have hpp : p.Prime := Nat.minFac_prime h1
        have hpdvd : p ∣ d := Nat.minFac_dvd d
        have hpsq : p ^ 2 ≤ d := Nat.minFac_sq_le_self (by omega) hp
        have hp29 : 29 ≤ p := min_rough_W9 hpp.one_lt (Nat.Coprime.of_dvd_left hpdvd hc)
        have hp37 : p ≤ 39 := by nlinarith only [hpsq, hd]
        have hp_cases : p = 29 ∨ p = 31 ∨ p = 37 := by
          have : ∀ x : Fin 40, 29 ≤ x.val → x.val.Prime → x.val = 29 ∨ x.val = 31 ∨ x.val = 37 := by decide
          exact this ⟨p, by omega⟩ hp29 hpp
        obtain ⟨q, hqeq⟩ := hpdvd
        have hqcop : q.Coprime W9 := Nat.Coprime.of_dvd_left ⟨p, by rw [mul_comm]; exact hqeq⟩ hc
        have hqgt1 : 1 < q := by
          have hq0 : q ≠ 0 := by rintro rfl; simp at hqeq; omega
          by_contra! hle
          have hq1 : q = 1 := by omega
          rw [hq1, mul_one] at hqeq
          exact hp (hqeq ▸ hpp)
        have hq29 : 29 ≤ q := min_rough_W9 hqgt1 hqcop
        have hq_prime : q.Prime := by
          by_contra hqnp
          have hqmf := min_rough_W9 (Nat.minFac_prime (by omega : q ≠ 1)).one_lt
            (Nat.Coprime.of_dvd_left (Nat.minFac_dvd q) hqcop)
          have hqsq : 29 ^ 2 ≤ q := (Nat.pow_le_pow_left hqmf 2).trans (Nat.minFac_sq_le_self (by omega) hqnp)
          have hbad : 29 * 29 ^ 2 ≤ d := hqeq ▸ Nat.mul_le_mul hp29 hqsq
          norm_num at hbad; omega
        by_cases hpq : p = q
        · subst hpq
          have hnsq : ¬Squarefree d := by
            intro hsf; exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hpp) (by rw [hqeq])
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          have hcond : (Nat.mod d 29 = 0 ∧ Nat.mod d 841 = 0 ∨ Nat.mod d 31 = 0 ∧ Nat.mod d 961 = 0) ∨
              Nat.mod d 37 = 0 ∧ Nat.mod d 1369 = 0 := by
            rcases hp_cases with h | h | h <;> rw [h] at hqeq <;> rw [hqeq] <;> decide
          simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          rw [ite_eq_left hcond]; simp [hc]
        · have hcop_pq : p.Coprime q := (Nat.coprime_primes hpp hq_prime).2 hpq
          have hmu : ArithmeticFunction.moebius d = 1 := by
            rw [hqeq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq,
                ArithmeticFunction.moebius_apply_prime hpp, ArithmeticFunction.moebius_apply_prime hq_prime]
            norm_num
          rw [hmu]
          have hsf : Squarefree d := by
            rw [hqeq]; exact (Nat.squarefree_mul hcop_pq).mpr ⟨hpp.squarefree, hq_prime.squarefree⟩
          have hnd : ∀ r : ℕ, r.Prime → ¬(r * r ∣ d) := Nat.squarefree_iff_prime_squarefree.mp hsf
          have hnc : ¬((Nat.mod d 29 = 0 ∧ Nat.mod d 841 = 0 ∨ Nat.mod d 31 = 0 ∧ Nat.mod d 961 = 0) ∨
              Nat.mod d 37 = 0 ∧ Nat.mod d 1369 = 0) := by
            rintro ((⟨_, hm⟩ | ⟨_, hm⟩) | ⟨_, hm⟩)
            · exact hnd 29 (by decide) (Nat.dvd_of_mod_eq_zero hm)
            · exact hnd 31 (by decide) (Nat.dvd_of_mod_eq_zero hm)
            · exact hnd 37 (by decide) (Nat.dvd_of_mod_eq_zero hm)
          have hcmp : (Nat.mod d 29 = 0 ∧ ¬d = 29 ∨ Nat.mod d 31 = 0 ∧ ¬d = 31) ∨
              Nat.mod d 37 = 0 ∧ ¬d = 37 := by
            rcases hp_cases with h | h | h <;> rw [h] at hqeq <;> rw [hqeq]
            · left; left; exact ⟨Nat.mod_eq_zero_of_dvd (dvd_mul_right 29 q), by nlinarith only [hq29]⟩
            · left; right; exact ⟨Nat.mod_eq_zero_of_dvd (dvd_mul_right 31 q), by nlinarith only [hq29]⟩
            · right; exact ⟨Nat.mod_eq_zero_of_dvd (dvd_mul_right 37 q), by nlinarith only [hq29]⟩
          simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          rw [ite_eq_right hnc, ite_eq_left hcmp]; simp [hc]
  · have hg : Nat.gcd d W9 ≠ 1 := hc
    simp [muW9, hg, hc]

end LongAbel
namespace PackedWord
open Finset
noncomputable def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i

noncomputable def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i

theorem word_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    word b n f = word b n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (hf : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    unfold word
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : word b n f < b ^ n := ih (fun i hi => hf i (by omega))
    have h2 : f n ≤ b - 1 := by have := hf n (by omega); omega
    have h3 : f n * b ^ n ≤ (b - 1) * b ^ n := Nat.mul_le_mul_right _ h2
    have h4 : b ^ n + (b - 1) * b ^ n = b ^ n * b := by
      cases b with
      | zero => omega
      | succ b => simp [Nat.add_mul]; ring
    change word b n f + f n * b ^ n < b ^ n * b
    omega

theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp [word, add_mul, Finset.sum_add_distrib]

theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  exact word_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

theorem word_scale (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f * s = word b n (fun i => f i * s) := by
  simp [word, Finset.sum_mul, mul_right_comm]

theorem word_mul_left (b n s : ℕ) (f : ℕ → ℕ) :
    s * word b n f = word b n (fun i => s * f i) := by
  simp [word, Finset.mul_sum, mul_assoc]

theorem word_left (b n s : ℕ) (f : ℕ → ℕ) :
    word b n f <<< s = word b n (fun i => f i <<< s) := by
  simp only [Nat.shiftLeft_eq, word_scale]

theorem word_split_pw (b n k : ℕ) (hk : k ≤ n) (f : ℕ → ℕ) :
    word b n f = word b k f + b ^ k * word b (n - k) (fun j => f (k + j)) := by
  have hnk : n = k + (n - k) := by omega
  conv_lhs => rw [hnk]
  unfold word
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]; ring

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  have hsp := word_split_pw (2 ^ w) n i hi.le f
  have hlow : word (2 ^ w) i f < (2 ^ w) ^ i :=
    word_bound (2 ^ w) i f (Nat.two_pow_pos w) (fun j hj => hf j (by omega))
  have hpos : 0 < (2 ^ w) ^ i := pow_pos (Nat.two_pow_pos w) i
  have hdiv : word (2 ^ w) n f / (2 ^ w) ^ i = word (2 ^ w) (n - i) (fun j => f (i + j)) := by
    rw [hsp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hsp1 : word (2 ^ w) (n - i) (fun j => f (i + j)) =
      f i + 2 ^ w * word (2 ^ w) (n - i - 1) (fun j => f (i + 1 + j)) := by
    rw [word_split_pw (2 ^ w) (n - i) 1 (by omega) (fun j => f (i + j))]
    congr 1
    · simp [word]
    · simp only [pow_one]
      congr 1
      exact word_congr fun j _ => by rw [Nat.add_assoc]
  unfold lane
  rw [Nat.shiftRight_eq_div_pow, pow_mul, hdiv, hsp1, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hf i hi)]

theorem word_testBit {w n i j : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word w n f hf hi)
  unfold lane at h
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight] at h
  exact h

theorem high_word {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (high : w * n ≤ t) : (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f (Nat.two_pow_pos w) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) high))

theorem word_and {w n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ w := fun i hi => Nat.and_lt_two_pow _ (hg i hi)
  by_cases hw : w = 0
  · subst hw; simp only [pow_zero] at hf hg hfg ⊢
    have h0 : ∀ h : ℕ → ℕ, (∀ i < n, h i < 1) → word 1 n h = 0 := fun h hh =>
      Finset.sum_eq_zero fun i hi => by have := hh i (mem_range.mp hi); simp [show h i = 0 by omega]
    rw [h0 f hf, h0 g hg, h0 _ hfg]; rfl
  · apply Nat.eq_of_testBit_eq; intro t
    have hq : t = w * (t / w) + t % w := (Nat.div_add_mod t w).symm
    have hr : t % w < w := Nat.mod_lt t (by omega)
    rw [hq, Nat.testBit_and]
    by_cases hi : t / w < n
    · rw [word_testBit hf hi hr, word_testBit hg hi hr, word_testBit hfg hi hr, Nat.testBit_and]
    · have hge : n ≤ t / w := by omega
      have hbig : w * n ≤ w * (t / w) + t % w :=
        le_trans (Nat.mul_le_mul_left w hge) (Nat.le_add_right _ _)
      rw [high_word f hf hbig, high_word g hg hbig, high_word _ hfg hbig]; rfl

theorem word_or {w n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ||| word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ||| g i) := by
  have hfg : ∀ i < n, (f i ||| g i) < 2 ^ w := fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)
  by_cases hw : w = 0
  · subst hw; simp only [pow_zero] at hf hg hfg ⊢
    have h0 : ∀ h : ℕ → ℕ, (∀ i < n, h i < 1) → word 1 n h = 0 := fun h hh =>
      Finset.sum_eq_zero fun i hi => by have := hh i (mem_range.mp hi); simp [show h i = 0 by omega]
    rw [h0 f hf, h0 g hg, h0 _ hfg]; rfl
  · apply Nat.eq_of_testBit_eq; intro t
    have hq : t = w * (t / w) + t % w := (Nat.div_add_mod t w).symm
    have hr : t % w < w := Nat.mod_lt t (by omega)
    rw [hq, Nat.testBit_or]
    by_cases hi : t / w < n
    · rw [word_testBit hf hi hr, word_testBit hg hi hr, word_testBit hfg hi hr, Nat.testBit_or]
    · have hge : n ≤ t / w := by omega
      have hbig : w * n ≤ w * (t / w) + t % w :=
        le_trans (Nat.mul_le_mul_left w hge) (Nat.le_add_right _ _)
      rw [high_word f hf hbig, high_word g hg hbig, high_word _ hfg hbig]; rfl

theorem word_xor {w n : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f ^^^ word (2 ^ w) n g = word (2 ^ w) n (fun i => f i ^^^ g i) := by
  have hfg : ∀ i < n, (f i ^^^ g i) < 2 ^ w := fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)
  by_cases hw : w = 0
  · subst hw; simp only [pow_zero] at hf hg hfg ⊢
    have h0 : ∀ h : ℕ → ℕ, (∀ i < n, h i < 1) → word 1 n h = 0 := fun h hh =>
      Finset.sum_eq_zero fun i hi => by have := hh i (mem_range.mp hi); simp [show h i = 0 by omega]
    rw [h0 f hf, h0 g hg, h0 _ hfg]; rfl
  · apply Nat.eq_of_testBit_eq; intro t
    have hq : t = w * (t / w) + t % w := (Nat.div_add_mod t w).symm
    have hr : t % w < w := Nat.mod_lt t (by omega)
    rw [hq, Nat.testBit_xor]
    by_cases hi : t / w < n
    · rw [word_testBit hf hi hr, word_testBit hg hi hr, word_testBit hfg hi hr, Nat.testBit_xor]
    · have hge : n ≤ t / w := by omega
      have hbig : w * n ≤ w * (t / w) + t % w :=
        le_trans (Nat.mul_le_mul_left w hge) (Nat.le_add_right _ _)
      rw [high_word f hf hbig, high_word g hg hbig, high_word _ hfg hbig]; rfl

theorem word_shift_mask {w n s k : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hsk : k + s ≤ w) :
    (word (2 ^ w) n f >>> s) &&& word (2 ^ w) n (fun _ => 2 ^ k - 1) =
      word (2 ^ w) n (fun i => (f i >>> s) % (2 ^ k)) := by
  have hm : ∀ i < n, 2 ^ k - 1 < 2 ^ w := fun _ _ => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ w)
    have := Nat.two_pow_pos k; omega
  have hr : ∀ i < n, (f i >>> s) % (2 ^ k) < 2 ^ w := fun _ _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases hw : w = 0
  · subst hw
    have hk0 : k = 0 := by omega
    subst hk0; simp [word, Nat.mod_one]
  · apply Nat.eq_of_testBit_eq; intro t
    have hq : t = w * (t / w) + t % w := (Nat.div_add_mod t w).symm
    have hrem : t % w < w := Nat.mod_lt t (by omega)
    rw [hq, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : t / w < n
    · rw [word_testBit hm hi hrem, word_testBit hr hi hrem, Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow]
      by_cases hlt : t % w < k
      · have hsrem : s + t % w < w := by omega
        rw [show s + (w * (t / w) + t % w) = w * (t / w) + (s + t % w) by ring,
          word_testBit hf hi hsrem, decide_eq_true hlt, Bool.and_true, Bool.true_and,
          Nat.testBit_shiftRight]
      · simp [hlt]
    · have hge : n ≤ t / w := by omega
      have hbig : w * n ≤ w * (t / w) + t % w :=
        le_trans (Nat.mul_le_mul_left w hge) (Nat.le_add_right _ _)
      rw [high_word _ hm hbig, high_word _ hr hbig, Bool.and_false]

theorem prefix_identity (f : ℕ → ℕ) (n b : ℕ) (hb : 1 ≤ b) :
    word b n (fun i => total f (i + 1)) * (b - 1) + word b n f = total f n * b ^ n := by
  have rad : b - 1 + 1 = b := by omega
  induction n with
  | zero => simp [word, total]
  | succ n ih =>
    have step (v : ℕ → ℕ) : word b (n + 1) v = word b n v + v n * b ^ n :=
      Finset.sum_range_succ ..
    have ts : total f (n + 1) = total f n + f n := Finset.sum_range_succ ..
    rw [step, step, ts, pow_succ]
    calc
      _ = (word b n (fun i => total f (i + 1)) * (b - 1) + word b n f) +
        ((total f n + f n) * (b - 1) + f n) * b ^ n := by ring
      _ = (total f n + f n) * b ^ n * (b - 1 + 1) := by rw [ih]; ring
      _ = _ := by rw [rad, mul_assoc]

theorem prefixes (f : ℕ → ℕ) (n b : ℕ) (hb : 1 < b) :
    (total f n * b ^ n - word b n f) / (b - 1) = word b n (fun i => total f (i + 1)) := by
  rw [← prefix_identity f n b hb.le, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem ones (n b : ℕ) (hb : 1 < b) :
    (b ^ n - 1) / (b - 1) = word b n (fun _ => 1) := by
  have eq : word b n (fun _ => 1) * (b - 1) + 1 = b ^ n := by
    have rad : b - 1 + 1 = b := by omega
    induction n with
    | zero => simp [word]
    | succ n ih =>
      have next : word b (n + 1) (fun _ => 1) = word b n (fun _ => 1) + b ^ n := by
        simp [word, Finset.sum_range_succ]
      rw [next, pow_succ]
      calc
        _ = (word b n (fun _ => 1) * (b - 1) + 1) + b ^ n * (b - 1) := by ring
        _ = b ^ n * (b - 1 + 1) := by rw [ih]; ring
        _ = _ := by rw [rad]
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

theorem indices (n b : ℕ) (hb : 1 < b) :
    ((n * b ^ n - (b ^ n - 1) / (b - 1)) / (b - 1)) - (b ^ n - 1) / (b - 1) = word b n id := by
  rw [ones n b hb]
  have sum1 (i : ℕ) : total (fun _ => 1) i = i := by simp [total]
  have pre := prefixes (fun _ => 1) n b hb
  simp only [sum1] at pre
  rw [pre]
  apply Nat.sub_eq_of_eq_add
  simp only [word, id_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem word_mod (f : ℕ → ℕ) (n b : ℕ) (hb : 1 < b) :
    word b n f % (b - 1) = total f n % (b - 1) := by
  change word b n f ≡ total f n [MOD b - 1]
  have h : (1 : ℕ) ≡ b [MOD b - 1] := (Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl
  induction n with
  | zero => simp [word, total, Nat.ModEq]
  | succ n ih =>
    change (∑ i ∈ range (n + 1), f i * b ^ i) ≡ (∑ i ∈ range (n + 1), f i) [MOD b - 1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add (by simpa using (Nat.ModEq.refl (f n)).mul (h.symm.pow n))

theorem all_le (k n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ k)
    (hg : ∀ i < n, g i < 2 ^ k) :
    let b := 2 ^ (k + 1)
    let guard := word b n (fun _ => 2 ^ k)
    ((guard + word b n g - word b n f) &&& guard) = guard → ∀ i < n, f i ≤ g i := by
  intro b guard checks i hi
  let diff := fun j => 2 ^ k + g j - f j
  have hpos : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
  have gd : ∀ j < n, (2 : ℕ) ^ k < 2 ^ (k + 1) := fun _ _ => by rw [pow_succ]; omega
  have val : ∀ j < n, diff j < 2 ^ (k + 1) := fun j hj => by
    dsimp [diff]; rw [pow_succ]; have := hg j hj; omega
  have identify : guard + word b n g - word b n f = word b n diff := by
    apply Nat.sub_eq_of_eq_add
    change word b n (fun _ => 2 ^ k) + _ = _
    rw [word_add, word_add]
    exact word_congr fun j hj => by
      have := hf j hj; dsimp [diff]; omega
  have keep := congrArg (fun z : ℕ => z.testBit ((k + 1) * i + k)) checks
  rw [identify] at keep
  change ((word (2 ^ (k + 1)) n diff &&& word (2 ^ (k + 1)) n (fun _ => 2 ^ k)).testBit _) =
    (word (2 ^ (k + 1)) n (fun _ => 2 ^ k)).testBit _ at keep
  rw [Nat.testBit_and, word_testBit val hi (by omega), word_testBit gd hi (by omega)] at keep
  have one : ((2 : ℕ) ^ k).testBit k = true := by simp
  rw [one] at keep
  have found : (diff i).testBit k = true := by simpa using keep
  have bound := Nat.ge_two_pow_of_testBit found
  have hfi := hf i hi
  dsimp [diff] at bound
  omega

theorem repK_lt {k per seed : ℕ} (h : seed < 2 ^ per) :
    repK k per seed < 2 ^ (per * 2 ^ k) := by
  induction k with
  | zero => simpa [repK] using h
  | succ k ih =>
    simp only [repK]
    have hsh : repK k per seed <<< (per * 2 ^ k) < 2 ^ (per * 2 ^ (k + 1)) := by
      rw [Nat.shiftLeft_eq, show per * 2 ^ (k + 1) = per * 2 ^ k + per * 2 ^ k by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
    have hle : per * 2 ^ k ≤ per * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left per (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right (by decide) hle)) hsh

theorem repK_testBit {k per seed i : ℕ} (h : seed < 2 ^ per) (hi : i < per * 2 ^ k) :
    (repK k per seed).testBit i = seed.testBit (i % per) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    rw [repK, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    simp only [repK, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlo : i < per * 2 ^ k
    · have hge : ¬(per * 2 ^ k ≤ i) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      exact ih hlo
    · have hge : per * 2 ^ k ≤ i := by omega
      have hhi : (repK k per seed).testBit i = false :=
        Nat.testBit_lt_two_pow ((repK_lt h).trans_le (Nat.pow_le_pow_right (by decide) hge))
      have h2 : per * 2 ^ (k + 1) = per * 2 ^ k + per * 2 ^ k := by ring
      have hsub : i - per * 2 ^ k < per * 2 ^ k := by omega
      rw [hhi, Bool.false_or, decide_eq_true hge, Bool.true_and, ih hsub]
      congr 1
      have hmod : (i - per * 2 ^ k + per * 2 ^ k) % per = (i - per * 2 ^ k) % per :=
        Nat.add_mul_mod_self_left _ _ _
      rw [Nat.sub_add_cancel hge] at hmod
      exact hmod.symm

theorem mark64_spec {p r k P i j : ℕ} (hp : 0 < p) (hr : r < p)
    (cover : P ≤ p * 2 ^ k) (hi : i < P) (hj : j < 64) :
    (mark64 p r k).testBit (64 * i + j) = true ↔ i % p = r ∧ j = 0 := by
  have hseed : (1 : ℕ) <<< (64 * r) < 2 ^ (64 * p) := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hilt : 64 * i + j < 64 * p * 2 ^ k := by nlinarith
  rw [mark64, repK_testBit hseed hilt, Nat.one_shiftLeft, Nat.testBit_two_pow]
  have hmod : (64 * i + j) % (64 * p) = 64 * (i % p) + j := by
    have hdiv := Nat.div_add_mod i p
    have heq : 64 * i + j = (64 * (i % p) + j) + (64 * p) * (i / p) := by
      have := congrArg (fun x => 64 * x) hdiv
      nlinarith
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := Nat.mod_lt i hp; omega
  rw [hmod, decide_eq_true_eq]
  omega

theorem trim_bit (v bits t : ℕ) :
    (trim v bits).testBit t = (decide (t < bits) && v.testBit t) := by
  rw [trim, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_comm]

end PackedWord
end EvenEightA524

namespace EvenEightA524
namespace WheelCert
open Finset PackedWord
noncomputable def ErrorBound (w q : ℕ) (density err : ℝ) : Prop :=
  ∀ a : ℕ, a < q → a.Coprime q → ∀ t : ℝ, 0 ≤ t →
    |(wheelCountQ w q a ⌊t⌋₊ : ℝ) - density * t| ≤ err

theorem exists_mod_inv {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    ∃ inv < q, inv.Coprime q ∧ (p * inv) % q = 1 % q := by
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have := Nat.gcd_eq_gcd_ab p q
    rw [hpq.gcd_eq_one] at this; exact_mod_cast this
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  let invZ : ℤ := Nat.gcdA p q % (q : ℤ)
  have hinv_nn : 0 ≤ invZ := Int.emod_nonneg _ (ne_of_gt hqZ)
  have hinv_lt : invZ < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  let inv : ℕ := invZ.toNat
  have hinv_cast : (inv : ℤ) = invZ := Int.toNat_of_nonneg hinv_nn
  have hinv_ltN : inv < q := by exact_mod_cast (hinv_cast ▸ hinv_lt)
  have hmodZ : ((p * inv : ℕ) : ℤ) % (q : ℤ) = (1 : ℤ) % (q : ℤ) := by
    push_cast
    rw [hinv_cast]
    dsimp [invZ]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have heq : (p : ℤ) * Nat.gcdA p q = 1 + (q : ℤ) * (-Nat.gcdB p q) := by linarith
    rw [heq, Int.add_mul_emod_self_left]
  have hmodN : (p * inv) % q = 1 % q := by
    have : ((p * inv % q : ℕ) : ℤ) = ((1 % q : ℕ) : ℤ) := by
      simpa [Int.natCast_emod] using hmodZ
    exact_mod_cast this
  have hcop : inv.Coprime q := by
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1q] at hmodN
      have hcop_prod : (p * inv).Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmodN]; simp
      exact hcop_prod.coprime_mul_left
  exact ⟨inv, hinv_ltN, hcop, hmodN⟩

theorem wheelCountQ_split {w p q a : ℕ} (hq : 0 < q) (hp : p.Prime) (hc : p.Coprime w)
    (hpq : p.Coprime q) (ha : a < q) (haq : a.Coprime q) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b < q, b.Coprime q ∧
      wheelCountQ w q a ⌊t⌋₊ =
        wheelCountQ (w * p) q a ⌊t⌋₊ + wheelCountQ w q b ⌊t / (p : ℝ)⌋₊ := by
  obtain ⟨inv, _, hinv_cop, hpinv⟩ := exists_mod_inv hq hpq
  let b := (a * inv) % q
  have hb_lt : b < q := Nat.mod_lt _ hq
  have hb_cop : b.Coprime q := by
    have h1 : (a * inv).Coprime q := haq.mul_left hinv_cop
    rw [Nat.coprime_iff_gcd_eq_one] at h1 ⊢
    dsimp [b]
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact h1
  have hmul_iff : ∀ m : ℕ, (p * m) % q = a ↔ m % q = b := by
    intro m
    constructor
    · intro h
      have h1 : (inv * (p * m)) % q = (inv * a) % q := by
        rw [Nat.mul_mod, h]
        conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt ha]
      have h2 : (inv * (p * m)) % q = m % q := by
        rw [show inv * (p * m) = (p * inv) * m by ring, Nat.mul_mod, hpinv, ← Nat.mul_mod, one_mul]
      rw [← h2, h1, mul_comm]
    · intro h
      have h1 : (p * m) % q = (p * b) % q := by
        rw [Nat.mul_mod, h]
        conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hb_lt]
      have h2 : (p * b) % q = a % q := by
        dsimp [b]
        rw [Nat.mul_mod_mod, show p * (a * inv) = (p * inv) * a by ring, Nat.mul_mod, hpinv,
          ← Nat.mul_mod, one_mul]
      rw [h1, h2, Nat.mod_eq_of_lt ha]
  have hfl : ⌊t / (p : ℝ)⌋₊ = ⌊t⌋₊ / p := by
    have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [Nat.floor_eq_iff (div_nonneg ht hpp.le)]
    constructor
    · rw [le_div_iff₀ hpp]
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊t⌋₊ p) (Nat.floor_le ht)
    · rw [div_lt_iff₀ hpp]
      have hlt := Nat.lt_floor_add_one t
      have hdiv : ⌊t⌋₊ + 1 ≤ (⌊t⌋₊ / p + 1) * p := by
        have := Nat.lt_mul_div_succ ⌊t⌋₊ hp.pos; rw [mul_comm] at this; omega
      exact lt_of_lt_of_le hlt (by exact_mod_cast hdiv)
  refine ⟨b, hb_lt, hb_cop, ?_⟩
  rw [hfl]
  unfold wheelCountQ
  change ((Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a % q)).card =
    ((Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime (w * p) ∧ n % q = a % q)).card +
    ((Icc 1 (⌊t⌋₊ / p)).filter (fun n => n.Coprime w ∧ n % q = b % q)).card
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb_lt]
  have hkept : ((Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)).filter (fun n => ¬p ∣ n) =
      (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime (w * p) ∧ n % q = a) := by
    ext n; simp only [mem_filter, mem_Icc, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have hrem : ((Icc 1 (⌊t⌋₊ / p)).filter (fun m => m.Coprime w ∧ m % q = b)).card =
      (((Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)).filter (fun n => p ∣ n)).card := by
    apply Finset.card_bij (fun m _ => p * m)
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      have hpm : p * m ≤ ⌊t⌋₊ := by
        have := Nat.mul_le_mul_left p hm.1.2
        exact this.trans (Nat.mul_div_le ⌊t⌋₊ p)
      exact ⟨⟨⟨by nlinarith [hp.two_le, hm.1.1], hpm⟩, hc.mul_left hm.2.1, (hmul_iff m).mpr hm.2.2⟩,
        dvd_mul_right p m⟩
    · intro m1 _ m2 _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨hn1, hn2⟩, hcw, hnq⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      have hm1 : 1 ≤ m := by
        by_contra! hm0; have : m = 0 := by omega
        subst this; simp at hn1
      have hm2 : m ≤ ⌊t⌋₊ / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hn2)
      exact ⟨⟨hm1, hm2⟩, hcw.coprime_mul_left, (hmul_iff m).mp hnq⟩
  rw [← hkept, hrem, add_comm]
  exact (Finset.card_filter_add_card_filter_not (fun n => p ∣ n)).symm

theorem lift {w p q : ℕ} {density err : ℝ} (hq : 0 < q) (hp : p.Prime)
    (hc : p.Coprime w) (hpq : p.Coprime q) (bound : ErrorBound w q density err) :
    ErrorBound (w * p) q (density * (1 - 1 / (p : ℝ))) (2 * err) := by
  intro a ha haq t ht
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨b, hb_lt, hb_cop, hsplit⟩ := wheelCountQ_split hq hp hc hpq ha haq t ht
  have lhs := abs_le.mp (bound a ha haq t ht)
  have rhs := abs_le.mp (bound b hb_lt hb_cop (t / p) (div_nonneg ht pp.le))
  have eq : (wheelCountQ w q a ⌊t⌋₊ : ℝ) =
      (wheelCountQ (w * p) q a ⌊t⌋₊ : ℝ) +
      (wheelCountQ w q b ⌊t / (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hsplit
  have den : density * (1 - 1 / (p : ℝ)) * t = density * t - density * (t / p) := by ring
  rw [den]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩

noncomputable def hit (w q a i : ℕ) : ℕ := if i % q = a ∧ i.Coprime w then 1 else 0

noncomputable def before (w q a n : ℕ) : ℕ := ∑ i ∈ range n, hit w q a i

theorem before_periodic {w q P : ℕ} (hPq : q ∣ P) (hPw : w ∣ P) (a n : ℕ) :
    before w q a (P + n) = before w q a P + before w q a n := by
  have eq (j : ℕ) : hit w q a (P + j) = hit w q a j := by
    obtain ⟨kq, hqP⟩ := hPq
    obtain ⟨kw, hwP⟩ := hPw
    have mc : (P + j) % q = j % q := by
      rw [hqP, Nat.add_comm, Nat.add_mul_mod_self_left]
    have gc : (P + j).Coprime w ↔ j.Coprime w := by
      rw [hwP, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.add_comm, Nat.gcd_comm _ w, Nat.mul_comm w kw, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
    simp only [hit, mc, gc]
  unfold before
  rw [Finset.sum_range_add]
  simp only [eq]

theorem before_cycles {w q P : ℕ} (hPq : q ∣ P) (hPw : w ∣ P) (a k r : ℕ) :
    before w q a (k * P + r) = k * before w q a P + before w q a r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * P + r = P + (k * P + r) by ring, before_periodic hPq hPw, ih]; ring

theorem count_eq_before {w q a : ℕ} (hw : 1 < w) (ha : a < q) (m : ℕ) :
    wheelCountQ w q a m = before w q a (m + 1) := by
  unfold wheelCountQ before
  change ((Icc 1 m).filter (fun n => n.Coprime w ∧ n % q = a % q)).card = _
  rw [Nat.mod_eq_of_lt ha]
  have eq : (Icc 1 m).filter (fun n => n.Coprime w ∧ n % q = a) =
      (range (m + 1)).filter (fun n => n % q = a ∧ n.Coprime w) := by
    ext n; simp only [mem_filter, mem_Icc, mem_range]
    by_cases hn : n = 0
    · subst n
      have h0 : ¬(0 : ℕ).Coprime w := by simp [Nat.coprime_zero_left]; omega
      simp [h0]
    · constructor
      · rintro ⟨⟨_, h⟩, c, r⟩; exact ⟨by omega, r, c⟩
      · rintro ⟨h, r, c⟩; exact ⟨⟨by omega, by omega⟩, c, r⟩
  rw [eq, Finset.card_filter]; rfl

theorem real_bound_of_fits {w q P slope E a : ℕ} (hw : 1 < w) (ha : a < q)
    (hPq : q ∣ P) (hPw : w ∣ P) (hP : 0 < P)
    (top : before w q a P = slope)
    (fit : ∀ i < P, fits P slope E i (before w q a (i + 1))) (t : ℝ) (ht : 0 ≤ t) :
    |(wheelCountQ w q a ⌊t⌋₊ : ℝ) - ((slope : ℝ) / (P : ℝ)) * t| ≤ (E : ℝ) / (P : ℝ) := by
  let m := ⌊t⌋₊
  let k := m / P
  let r := m % P
  have hm : k * P + r = m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt m hP
  have ff := fit r hr
  have he : before w q a (m + 1) = k * slope + before w q a (r + 1) := by
    rw [← hm, Nat.add_assoc, before_cycles hPq hPw, top]
  have bounds : P * before w q a (m + 1) ≤ slope * m + E ∧ slope * (m + 1) ≤ P * before w q a (m + 1) + E := by
    rw [he, ← hm]
    constructor <;> nlinarith only [ff.1, ff.2]
  have b1 : (P : ℝ) * (before w q a (m + 1) : ℝ) ≤ (slope : ℝ) * (m : ℝ) + (E : ℝ) := by exact_mod_cast bounds.1
  have b2 : (slope : ℝ) * ((m : ℝ) + 1) ≤ (P : ℝ) * (before w q a (m + 1) : ℝ) + (E : ℝ) := by exact_mod_cast bounds.2
  have tm : (m : ℝ) ≤ t := Nat.floor_le ht
  have mt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  rw [count_eq_before hw ha]
  apply abs_le.mpr
  constructor
  · rw [show -((E : ℝ) / (P : ℝ)) = -(E : ℝ) / (P : ℝ) by ring,
      show (before w q a (m + 1) : ℝ) - (slope : ℝ) / (P : ℝ) * t =
        ((P : ℝ) * (before w q a (m + 1) : ℝ) - (slope : ℝ) * t) / (P : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith only [b2, mt, (Nat.cast_nonneg slope : (0 : ℝ) ≤ slope)]) hPpos.le
  · rw [show (before w q a (m + 1) : ℝ) - (slope : ℝ) / (P : ℝ) * t =
        ((P : ℝ) * (before w q a (m + 1) : ℝ) - (slope : ℝ) * t) / (P : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith only [b1, tm, (Nat.cast_nonneg slope : (0 : ℝ) ≤ slope)]) hPpos.le

theorem cover_div_log2 {P p : ℕ} (hP : 0 < P) (hp : p ∣ P) :
    P ≤ p * 2 ^ ((P / p).log2 + 1) := by
  have hlt : P / p < 2 ^ ((P / p).log2 + 1) := by
    by_cases h0 : P / p = 0
    · simp [h0]
    · exact (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
  have heq : p * (P / p) = P := Nat.mul_div_cancel' hp
  calc P = p * (P / p) := heq.symm
    _ ≤ p * 2 ^ ((P / p).log2 + 1) := Nat.mul_le_mul_left p hlt.le

theorem badPrime_spec {P p i j : ℕ} (hP : 0 < P) (hp0 : 0 < p) (hp : p ∣ P)
    (hi : i < P) (hj : j < 64) :
    (badPrime P p).testBit (64 * i + j) = true ↔ i % p = 0 ∧ j = 0 :=
  mark64_spec hp0 hp0 (cover_div_log2 hP hp) hi hj

theorem coprime_prime_iff (i p : ℕ) (hp : p.Prime) :
    i.Coprime p ↔ i % p ≠ 0 := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]

theorem badW5_spec {P i j : ℕ} (hP : 0 < P) (h2310 : 2310 ∣ P)
    (hi : i < P) (hj : j < 64) :
    (badW5 P).testBit (64 * i + j) = true ↔ ¬i.Coprime 2310 ∧ j = 0 := by
  have h2 : 2 ∣ P := dvd_trans (by decide) h2310
  have h3 : 3 ∣ P := dvd_trans (by decide) h2310
  have h5 : 5 ∣ P := dvd_trans (by decide) h2310
  have h7 : 7 ∣ P := dvd_trans (by decide) h2310
  have h11 : 11 ∣ P := dvd_trans (by decide) h2310
  have hcop : i.Coprime 2310 ↔
      i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 ∧ i % 7 ≠ 0 ∧ i % 11 ≠ 0 := by
    rw [show (2310 : ℕ) = 2 * (3 * (5 * (7 * 11))) by decide]
    simp only [Nat.coprime_mul_iff_right, coprime_prime_iff i 2 (by decide),
      coprime_prime_iff i 3 (by decide), coprime_prime_iff i 5 (by decide),
      coprime_prime_iff i 7 (by decide), coprime_prime_iff i 11 (by decide)]
  simp only [badW5, Nat.testBit_or, Bool.or_eq_true,
    badPrime_spec hP (by decide) h2 hi hj, badPrime_spec hP (by decide) h3 hi hj,
    badPrime_spec hP (by decide) h5 hi hj, badPrime_spec hP (by decide) h7 hi hj,
    badPrime_spec hP (by decide) h11 hi hj, hcop]
  tauto

theorem badW6_spec {P i j : ℕ} (hP : 0 < P) (h30030 : 30030 ∣ P)
    (hi : i < P) (hj : j < 64) :
    (badW6 P).testBit (64 * i + j) = true ↔ ¬i.Coprime 30030 ∧ j = 0 := by
  have h2310 : 2310 ∣ P := dvd_trans (by decide) h30030
  have h13 : 13 ∣ P := dvd_trans (by decide) h30030
  have hcop : i.Coprime 30030 ↔ i.Coprime 2310 ∧ i % 13 ≠ 0 := by
    rw [show (30030 : ℕ) = 2310 * 13 by decide, Nat.coprime_mul_iff_right,
      coprime_prime_iff i 13 (by decide)]
  simp only [badW6, Nat.testBit_or, Bool.or_eq_true,
    badW5_spec hP h2310 hi hj, badPrime_spec hP (by decide) h13 hi hj, hcop]
  tauto

theorem badW7_spec {P i j : ℕ} (hP : 0 < P) (h510510 : 510510 ∣ P)
    (hi : i < P) (hj : j < 64) :
    (badW7 P).testBit (64 * i + j) = true ↔ ¬i.Coprime 510510 ∧ j = 0 := by
  have h30030 : 30030 ∣ P := dvd_trans (by decide) h510510
  have h17 : 17 ∣ P := dvd_trans (by decide) h510510
  have hcop : i.Coprime 510510 ↔ i.Coprime 30030 ∧ i % 17 ≠ 0 := by
    rw [show (510510 : ℕ) = 30030 * 17 by decide, Nat.coprime_mul_iff_right,
      coprime_prime_iff i 17 (by decide)]
  simp only [badW7, Nat.testBit_or, Bool.or_eq_true,
    badW6_spec hP h30030 hi hj, badPrime_spec hP (by decide) h17 hi hj, hcop]
  tauto

theorem mask64_word {w q P badM a : ℕ} (hq : 0 < q) (hP : 0 < P) (hPq : q ∣ P)
    (ha : a < q)
    (hbad : ∀ i < P, ∀ j < 64, badM.testBit (64 * i + j) = true ↔ ¬i.Coprime w ∧ j = 0) :
    mask64 q P badM a = word (2 ^ 64) P (hit w q a) := by
  have hv : ∀ i < P, hit w q a i < 2 ^ 64 := fun i _ => by unfold hit; split <;> decide
  have del (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ ¬y = true := by
    cases x <;> cases y <;> decide
  apply Nat.eq_of_testBit_eq; intro t
  by_cases small : t < 64 * P
  · let i := t / 64
    let j := t % 64
    have hi : i < P := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [mul_comm] using small)
    have hj : j < 64 := Nat.mod_lt _ (by decide)
    have eq : 64 * i + j = t := Nat.div_add_mod t 64
    rw [← eq]
    apply Bool.eq_iff_iff.mpr
    rw [word_testBit hv hi hj]
    simp only [mask64, trim_bit, show 64 * i + j < 64 * P by omega, decide_true, Bool.true_and,
      Nat.testBit_xor, Nat.testBit_and, del,
      mark64_spec hq ha (cover_div_log2 hP hPq) hi hj, hbad i hi j hj]
    by_cases e : i % q = a ∧ i.Coprime w
    · rw [hit, ite_eq_left e, Nat.testBit_one_eq_true_iff_self_eq_zero]; tauto
    · rw [hit, ite_eq_right e, Nat.zero_testBit]; tauto
  · simp only [mask64, trim_bit, small, decide_false, Bool.false_and]
    exact (high_word (hit w q a) hv (Nat.le_of_not_gt small)).symm

theorem certLoop_spec (q P slope E badM n : ℕ)
    (h : certLoop q P slope E badM n = true) :
    ∀ a < n, a.Coprime q →
      let b : ℕ := 2 ^ 64
      let topP : ℕ := (1 : ℕ) <<< (64 * P)
      let unitW : ℕ := (topP - 1) / (b - 1)
      let idxW : ℕ := (P * topP - unitW) / (b - 1) - unitW
      let grd : ℕ := unitW * 2 ^ 63
      let m := mask64 q P badM a
      let cnt := (slope * topP - m) / (b - 1)
      m % (b - 1) = slope ∧
      ((grd + (slope * idxW + E * unitW) - P * cnt) &&& grd) = grd ∧
      ((grd + (P * cnt + E * unitW) - slope * (idxW + unitW)) &&& grd) = grd := by
  induction n with
  | zero => intro a ha; omega
  | succ k ih =>
    unfold certLoop at h
    rw [certLoop.go.eq_def] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro a ha haq
    by_cases hak : a < k
    · exact ih h.2 a hak haq
    · have haeq : a = k := by omega
      subst haeq
      have hgcd : (Nat.gcd a q == 1) = true := beq_iff_eq.mpr haq
      have h1 := h.1
      rw [hgcd] at h1
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem certRange_spec (q P slope E badM lo cnt : ℕ)
    (h : certRange q P slope E badM lo cnt = true) :
    ∀ a, lo ≤ a → a < lo + cnt → a.Coprime q →
      let b : ℕ := 2 ^ 64
      let topP : ℕ := (1 : ℕ) <<< (64 * P)
      let unitW : ℕ := (topP - 1) / (b - 1)
      let idxW : ℕ := (P * topP - unitW) / (b - 1) - unitW
      let grd : ℕ := unitW * 2 ^ 63
      let m := mask64 q P badM a
      let cntv := (slope * topP - m) / (b - 1)
      m % (b - 1) = slope ∧
      ((grd + (slope * idxW + E * unitW) - P * cntv) &&& grd) = grd ∧
      ((grd + (P * cntv + E * unitW) - slope * (idxW + unitW)) &&& grd) = grd := by
  induction cnt generalizing lo with
  | zero => intro a h1 h2; omega
  | succ k ih =>
    unfold certRange at h
    rw [certRange.go.eq_def] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro a hlo hhi haq
    by_cases heq : a = lo
    · subst heq
      have hgcd : (Nat.gcd a q == 1) = true := beq_iff_eq.mpr haq
      have h1 := h.1
      rw [hgcd] at h1
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    · exact ih (lo + 1) h.2 a (by omega) (by omega) haq

set_option maxHeartbeats 800000 in
theorem errorBound_of_certSpec {w q P slope E badM : ℕ}
    (hq : 0 < q) (hw : 1 < w) (hP : 0 < P) (hPq : q ∣ P) (hPw : w ∣ P)
    (hP_cap : P < 2 ^ 23) (hS_cap : slope < 2 ^ 20) (hE_cap : E < 2 ^ 25)
    (hbad : ∀ i < P, ∀ j < 64, badM.testBit (64 * i + j) = true ↔ ¬i.Coprime w ∧ j = 0)
    (hspec : ∀ a < q, a.Coprime q →
      let b : ℕ := 2 ^ 64
      let topP : ℕ := (1 : ℕ) <<< (64 * P)
      let unitW : ℕ := (topP - 1) / (b - 1)
      let idxW : ℕ := (P * topP - unitW) / (b - 1) - unitW
      let grd : ℕ := unitW * 2 ^ 63
      let m := mask64 q P badM a
      let cnt := (slope * topP - m) / (b - 1)
      m % (b - 1) = slope ∧
      ((grd + (slope * idxW + E * unitW) - P * cnt) &&& grd) = grd ∧
      ((grd + (P * cnt + E * unitW) - slope * (idxW + unitW)) &&& grd) = grd) :
    ErrorBound w q ((slope : ℝ) / (P : ℝ)) ((E : ℝ) / (P : ℝ)) := by
  intro a ha haq t ht
  obtain ⟨hs, hl, hr⟩ := hspec a ha haq
  let b : ℕ := 2 ^ 64
  have htop : (1 : ℕ) <<< (64 * P) = b ^ P := by rw [Nat.one_shiftLeft, pow_mul]
  have hm : mask64 q P badM a = word b P (hit w q a) := mask64_word hq hP hPq ha hbad
  have htot_le : ∀ n, before w q a n ≤ n := fun n => by
    calc before w q a n ≤ ∑ _i ∈ range n, 1 :=
          Finset.sum_le_sum fun i _ => by unfold hit; split <;> decide
      _ = n := by simp
  have hmod := word_mod (hit w q a) P b (by decide)
  change word b P (hit w q a) % (b - 1) = before w q a P % (b - 1) at hmod
  rw [← hm, hs, Nat.mod_eq_of_lt (lt_of_le_of_lt (htot_le P) (by dsimp [b]; omega))] at hmod
  have hu : ((1 : ℕ) <<< (64 * P) - 1) / (b - 1) = word b P (fun _ => 1) := by
    rw [htop, ones P b (by decide)]
  have hiw : (P * ((1 : ℕ) <<< (64 * P)) - ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) / (b - 1) -
      ((1 : ℕ) <<< (64 * P) - 1) / (b - 1) = word b P id := by
    rw [htop, indices P b (by decide)]
  have hcnt : (slope * ((1 : ℕ) <<< (64 * P)) - mask64 q P badM a) / (b - 1) =
      word b P (fun i => before w q a (i + 1)) := by
    rw [hmod, hm, htop]
    exact prefixes (hit w q a) P b (by decide)
  have hgrd : (((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) * 2 ^ 63 = word b P (fun _ => 2 ^ 63) := by
    rw [hu, word_scale]; simp
  have hwf : P * ((slope * ((1 : ℕ) <<< (64 * P)) - mask64 q P badM a) / (b - 1)) =
      word b P (fun j => P * before w q a (j + 1)) := by rw [hcnt, word_mul_left]
  have hwg : slope * ((P * ((1 : ℕ) <<< (64 * P)) - ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) / (b - 1) -
      ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) + E * (((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) =
      word b P (fun j => slope * id j + E * 1) := by
    rw [hiw, hu, word_mul_left, word_mul_left, word_add]
  have hwf' : slope * (((P * ((1 : ℕ) <<< (64 * P)) - ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) / (b - 1) -
      ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) + ((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) =
      word b P (fun j => slope * (id j + 1)) := by
    rw [hiw, hu, word_add, word_mul_left]
  have hwg' : P * ((slope * ((1 : ℕ) <<< (64 * P)) - mask64 q P badM a) / (b - 1)) +
      E * (((1 : ℕ) <<< (64 * P) - 1) / (b - 1)) =
      word b P (fun j => P * before w q a (j + 1) + E * 1) := by
    rw [hwf, hu, word_mul_left, word_add]
  change ((_ + _ - _) &&& _) = _ at hl
  change ((_ + _ - _) &&& _) = _ at hr
  rw [hgrd, hwf, hwg] at hl
  rw [hgrd, hwf', hwg'] at hr
  have hba : ∀ j < P, before w q a (j + 1) ≤ P := fun j hj => (htot_le (j + 1)).trans (by omega)
  have vb1 : ∀ j < P, P * before w q a (j + 1) < 2 ^ 63 := fun j hj =>
    lt_of_le_of_lt (Nat.mul_le_mul_left P (hba j hj)) (lt_of_lt_of_le (Nat.mul_lt_mul'' hP_cap hP_cap) (by decide))
  have vb2 : ∀ j < P, slope * id j + E * 1 < 2 ^ 63 := fun j hj => by
    have h1 : slope * j < 2 ^ 20 * 2 ^ 23 := Nat.mul_lt_mul'' hS_cap (hj.trans hP_cap)
    change slope * j + E * 1 < 2 ^ 63; omega
  have vb3 : ∀ j < P, slope * (id j + 1) < 2 ^ 63 := fun j hj => by
    have h1 : slope * (j + 1) < 2 ^ 20 * 2 ^ 23 := Nat.mul_lt_mul_of_lt_of_le' hS_cap (Nat.succ_le_of_lt (hj.trans hP_cap)) (Nat.succ_pos j)
    change slope * (j + 1) < 2 ^ 63; omega
  have vb4 : ∀ j < P, P * before w q a (j + 1) + E * 1 < 2 ^ 63 := fun j hj => by
    have h1 : P * before w q a (j + 1) < 2 ^ 23 * 2 ^ 23 := lt_of_le_of_lt (Nat.mul_le_mul_left P (hba j hj)) (Nat.mul_lt_mul'' hP_cap hP_cap)
    omega
  have hlow := all_le 63 P _ _ vb1 vb2 hl
  have hhigh := all_le 63 P _ _ vb3 vb4 hr
  refine real_bound_of_fits hw ha hPq hPw hP hmod.symm ?_ t ht
  intro i hi
  exact ⟨by simpa using hlow i hi, by simpa using hhigh i hi⟩

theorem errorBound_of_certAll {w q P slope E badM : ℕ}
    (hq : 0 < q) (hw : 1 < w) (hP : 0 < P) (hPq : q ∣ P) (hPw : w ∣ P)
    (hP_cap : P < 2 ^ 23) (hS_cap : slope < 2 ^ 20) (hE_cap : E < 2 ^ 25)
    (hbad : ∀ i < P, ∀ j < 64, badM.testBit (64 * i + j) = true ↔ ¬i.Coprime w ∧ j = 0)
    (hcert : certAll q P slope E badM = true) :
    ErrorBound w q ((slope : ℝ) / (P : ℝ)) ((E : ℝ) / (P : ℝ)) :=
  errorBound_of_certSpec hq hw hP hPq hPw hP_cap hS_cap hE_cap hbad
    (certLoop_spec q P slope E badM q hcert)

theorem lift_W6_to_W9 {q : ℕ} {d e : ℝ} (hq : 0 < q)
    (h17 : Nat.Coprime 17 q) (h19 : Nat.Coprime 19 q) (h23 : Nat.Coprime 23 q)
    (hb : ErrorBound 30030 q d e) :
    ErrorBound W9 q (d * (1 - 1 / (17 : ℝ)) * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ))) (8 * e) := by
  have c1 := lift (p := 17) hq (by decide) (by decide) h17 hb
  have c2 := lift (p := 19) hq (by decide) (by decide) h19 c1
  have c3 := lift (p := 23) hq (by decide) (by decide) h23 c2
  have hw : 30030 * 17 * 19 * 23 = W9 := by decide
  rw [hw] at c3
  intro a ha haq t ht
  have h := c3 a ha haq t ht
  exact le_trans (by convert h using 2 <;> norm_num) (by linarith)

theorem lift_W7_to_W9 {q : ℕ} {d e : ℝ} (hq : 0 < q)
    (h19 : Nat.Coprime 19 q) (h23 : Nat.Coprime 23 q)
    (hb : ErrorBound 510510 q d e) :
    ErrorBound W9 q (d * (1 - 1 / (19 : ℝ)) * (1 - 1 / (23 : ℝ))) (4 * e) := by
  have c1 := lift (p := 19) hq (by decide) (by decide) h19 hb
  have c2 := lift (p := 23) hq (by decide) (by decide) h23 c1
  have hw : 510510 * 19 * 23 = W9 := by decide
  rw [hw] at c2
  intro a ha haq t ht
  have h := c2 a ha haq t ht
  exact le_trans (by convert h using 2 <;> norm_num) (by linarith)

noncomputable def rhoQ (q : ℕ) : ℝ := (110592 : ℝ) / (676039 * (q.totient : ℝ))






theorem kCertSpec_9 : ∀ a < 9, a.Coprime 9 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 1531530)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (1531530 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 9 1531530 (badW7 1531530) a
    let cnt := (46080 * topP - m) / (b - 1)
    m % (b - 1) = 46080 ∧
    ((grd + (46080 * idxW + 9865980 * unitW) - 1531530 * cnt) &&& grd) = grd ∧
    ((grd + (1531530 * cnt + 9865980 * unitW) - 46080 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 2
  · exact certRange_spec 9 1531530 46080 9865980 (badW7 1531530) 0 2 kCert9_0.down a (by omega) h0 haq
  by_cases h1 : a < 4
  · exact certRange_spec 9 1531530 46080 9865980 (badW7 1531530) 2 2 kCert9_1.down a (by omega) h1 haq
  by_cases h2 : a < 6
  · exact certRange_spec 9 1531530 46080 9865980 (badW7 1531530) 4 2 kCert9_2.down a (by omega) h2 haq
  by_cases h3 : a < 8
  · exact certRange_spec 9 1531530 46080 9865980 (badW7 1531530) 6 2 kCert9_3.down a (by omega) h3 haq
  exact certRange_spec 9 1531530 46080 9865980 (badW7 1531530) 8 1 kCert9_4.down a (by omega) (by omega) haq





theorem kCertSpec_15 : ∀ a < 15, a.Coprime 15 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 15 510510 (badW7 510510) a
    let cnt := (11520 * topP - m) / (b - 1)
    m % (b - 1) = 11520 ∧
    ((grd + (11520 * idxW + 1743990 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 1743990 * unitW) - 11520 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 15 510510 11520 1743990 (badW7 510510) 0 4 kCert15_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 15 510510 11520 1743990 (badW7 510510) 4 4 kCert15_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 15 510510 11520 1743990 (badW7 510510) 8 4 kCert15_2.down a (by omega) h2 haq
  exact certRange_spec 15 510510 11520 1743990 (badW7 510510) 12 3 kCert15_3.down a (by omega) (by omega) haq







theorem kCertSpec_21 : ∀ a < 21, a.Coprime 21 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 21 510510 (badW7 510510) a
    let cnt := (7680 * topP - m) / (b - 1)
    m % (b - 1) = 7680 ∧
    ((grd + (7680 * idxW + 2146290 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 2146290 * unitW) - 7680 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 0 4 kCert21_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 4 4 kCert21_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 8 4 kCert21_2.down a (by omega) h2 haq
  by_cases h3 : a < 16
  · exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 12 4 kCert21_3.down a (by omega) h3 haq
  by_cases h4 : a < 20
  · exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 16 4 kCert21_4.down a (by omega) h4 haq
  exact certRange_spec 21 510510 7680 2146290 (badW7 510510) 20 1 kCert21_5.down a (by omega) (by omega) haq






theorem kCertSpec_25 : ∀ a < 25, a.Coprime 25 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 2552550)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (2552550 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 25 2552550 (badW7 2552550) a
    let cnt := (23040 * topP - m) / (b - 1)
    m % (b - 1) = 23040 ∧
    ((grd + (23040 * idxW + 19387710 * unitW) - 2552550 * cnt) &&& grd) = grd ∧
    ((grd + (2552550 * cnt + 19387710 * unitW) - 23040 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 5
  · exact certRange_spec 25 2552550 23040 19387710 (badW7 2552550) 0 5 kCert25_0.down a (by omega) h0 haq
  by_cases h1 : a < 10
  · exact certRange_spec 25 2552550 23040 19387710 (badW7 2552550) 5 5 kCert25_1.down a (by omega) h1 haq
  by_cases h2 : a < 15
  · exact certRange_spec 25 2552550 23040 19387710 (badW7 2552550) 10 5 kCert25_2.down a (by omega) h2 haq
  by_cases h3 : a < 20
  · exact certRange_spec 25 2552550 23040 19387710 (badW7 2552550) 15 5 kCert25_3.down a (by omega) h3 haq
  exact certRange_spec 25 2552550 23040 19387710 (badW7 2552550) 20 5 kCert25_4.down a (by omega) (by omega) haq







theorem kCertSpec_27 : ∀ a < 27, a.Coprime 27 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 4594590)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (4594590 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 27 4594590 (badW7 4594590) a
    let cnt := (46080 * topP - m) / (b - 1)
    m % (b - 1) = 46080 ∧
    ((grd + (46080 * idxW + 31129470 * unitW) - 4594590 * cnt) &&& grd) = grd ∧
    ((grd + (4594590 * cnt + 31129470 * unitW) - 46080 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 5
  · exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 0 5 kCert27_0.down a (by omega) h0 haq
  by_cases h1 : a < 10
  · exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 5 5 kCert27_1.down a (by omega) h1 haq
  by_cases h2 : a < 15
  · exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 10 5 kCert27_2.down a (by omega) h2 haq
  by_cases h3 : a < 20
  · exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 15 5 kCert27_3.down a (by omega) h3 haq
  by_cases h4 : a < 25
  · exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 20 5 kCert27_4.down a (by omega) h4 haq
  exact certRange_spec 27 4594590 46080 31129470 (badW7 4594590) 25 2 kCert27_5.down a (by omega) (by omega) haq










theorem kCertSpec_33 : ∀ a < 33, a.Coprime 33 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 33 510510 (badW7 510510) a
    let cnt := (4608 * topP - m) / (b - 1)
    m % (b - 1) = 4608 ∧
    ((grd + (4608 * idxW + 2302878 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 2302878 * unitW) - 4608 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 0 4 kCert33_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 4 4 kCert33_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 8 4 kCert33_2.down a (by omega) h2 haq
  by_cases h3 : a < 16
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 12 4 kCert33_3.down a (by omega) h3 haq
  by_cases h4 : a < 20
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 16 4 kCert33_4.down a (by omega) h4 haq
  by_cases h5 : a < 24
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 20 4 kCert33_5.down a (by omega) h5 haq
  by_cases h6 : a < 28
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 24 4 kCert33_6.down a (by omega) h6 haq
  by_cases h7 : a < 32
  · exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 28 4 kCert33_7.down a (by omega) h7 haq
  exact certRange_spec 33 510510 4608 2302878 (badW7 510510) 32 1 kCert33_8.down a (by omega) (by omega) haq










theorem kCertSpec_35 : ∀ a < 35, a.Coprime 35 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 35 510510 (badW7 510510) a
    let cnt := (3840 * topP - m) / (b - 1)
    m % (b - 1) = 3840 ∧
    ((grd + (3840 * idxW + 1867890 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 1867890 * unitW) - 3840 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 0 4 kCert35_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 4 4 kCert35_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 8 4 kCert35_2.down a (by omega) h2 haq
  by_cases h3 : a < 16
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 12 4 kCert35_3.down a (by omega) h3 haq
  by_cases h4 : a < 20
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 16 4 kCert35_4.down a (by omega) h4 haq
  by_cases h5 : a < 24
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 20 4 kCert35_5.down a (by omega) h5 haq
  by_cases h6 : a < 28
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 24 4 kCert35_6.down a (by omega) h6 haq
  by_cases h7 : a < 32
  · exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 28 4 kCert35_7.down a (by omega) h7 haq
  exact certRange_spec 35 510510 3840 1867890 (badW7 510510) 32 3 kCert35_8.down a (by omega) (by omega) haq











theorem kCertSpec_39 : ∀ a < 39, a.Coprime 39 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 39 510510 (badW7 510510) a
    let cnt := (3840 * topP - m) / (b - 1)
    m % (b - 1) = 3840 ∧
    ((grd + (3840 * idxW + 2198550 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 2198550 * unitW) - 3840 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 0 4 kCert39_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 4 4 kCert39_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 8 4 kCert39_2.down a (by omega) h2 haq
  by_cases h3 : a < 16
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 12 4 kCert39_3.down a (by omega) h3 haq
  by_cases h4 : a < 20
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 16 4 kCert39_4.down a (by omega) h4 haq
  by_cases h5 : a < 24
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 20 4 kCert39_5.down a (by omega) h5 haq
  by_cases h6 : a < 28
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 24 4 kCert39_6.down a (by omega) h6 haq
  by_cases h7 : a < 32
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 28 4 kCert39_7.down a (by omega) h7 haq
  by_cases h8 : a < 36
  · exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 32 4 kCert39_8.down a (by omega) h8 haq
  exact certRange_spec 39 510510 3840 2198550 (badW7 510510) 36 3 kCert39_9.down a (by omega) (by omega) haq






theorem kCertSpec_45 : ∀ a < 45, a.Coprime 45 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 1531530)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (1531530 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 45 1531530 (badW7 1531530) a
    let cnt := (11520 * topP - m) / (b - 1)
    m % (b - 1) = 11520 ∧
    ((grd + (11520 * idxW + 8295030 * unitW) - 1531530 * cnt) &&& grd) = grd ∧
    ((grd + (1531530 * cnt + 8295030 * unitW) - 11520 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 9
  · exact certRange_spec 45 1531530 11520 8295030 (badW7 1531530) 0 9 kCert45_0.down a (by omega) h0 haq
  by_cases h1 : a < 18
  · exact certRange_spec 45 1531530 11520 8295030 (badW7 1531530) 9 9 kCert45_1.down a (by omega) h1 haq
  by_cases h2 : a < 27
  · exact certRange_spec 45 1531530 11520 8295030 (badW7 1531530) 18 9 kCert45_2.down a (by omega) h2 haq
  by_cases h3 : a < 36
  · exact certRange_spec 45 1531530 11520 8295030 (badW7 1531530) 27 9 kCert45_3.down a (by omega) h3 haq
  exact certRange_spec 45 1531530 11520 8295030 (badW7 1531530) 36 9 kCert45_4.down a (by omega) (by omega) haq















theorem kCertSpec_51 : ∀ a < 51, a.Coprime 51 →
    let b : ℕ := 2 ^ 64
    let topP : ℕ := (1 : ℕ) <<< (64 * 510510)
    let unitW : ℕ := (topP - 1) / (b - 1)
    let idxW : ℕ := (510510 * topP - unitW) / (b - 1) - unitW
    let grd : ℕ := unitW * 2 ^ 63
    let m := mask64 51 510510 (badW7 510510) a
    let cnt := (2880 * topP - m) / (b - 1)
    m % (b - 1) = 2880 ∧
    ((grd + (2880 * idxW + 2483370 * unitW) - 510510 * cnt) &&& grd) = grd ∧
    ((grd + (510510 * cnt + 2483370 * unitW) - 2880 * (idxW + unitW)) &&& grd) = grd := by
  intro a ha haq
  by_cases h0 : a < 4
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 0 4 kCert51_0.down a (by omega) h0 haq
  by_cases h1 : a < 8
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 4 4 kCert51_1.down a (by omega) h1 haq
  by_cases h2 : a < 12
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 8 4 kCert51_2.down a (by omega) h2 haq
  by_cases h3 : a < 16
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 12 4 kCert51_3.down a (by omega) h3 haq
  by_cases h4 : a < 20
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 16 4 kCert51_4.down a (by omega) h4 haq
  by_cases h5 : a < 24
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 20 4 kCert51_5.down a (by omega) h5 haq
  by_cases h6 : a < 28
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 24 4 kCert51_6.down a (by omega) h6 haq
  by_cases h7 : a < 32
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 28 4 kCert51_7.down a (by omega) h7 haq
  by_cases h8 : a < 36
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 32 4 kCert51_8.down a (by omega) h8 haq
  by_cases h9 : a < 40
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 36 4 kCert51_9.down a (by omega) h9 haq
  by_cases h10 : a < 44
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 40 4 kCert51_10.down a (by omega) h10 haq
  by_cases h11 : a < 48
  · exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 44 4 kCert51_11.down a (by omega) h11 haq
  exact certRange_spec 51 510510 2880 2483370 (badW7 510510) 48 3 kCert51_12.down a (by omega) (by omega) haq

theorem wheel_W9_9 : ErrorBound W9 9 (rhoQ 9) (258 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_9
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (9 : ℕ).totient = 6 := by decide
  have hd : ((46080 : ℕ) : ℝ) / ((1531530 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 9 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_15 : ErrorBound W9 15 (rhoQ 15) (137 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_15
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (15 : ℕ).totient = 8 := by decide
  have hd : ((11520 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 15 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_21 : ErrorBound W9 21 (rhoQ 21) (169 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_21
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (21 : ℕ).totient = 12 := by decide
  have hd : ((7680 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 21 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_25 : ErrorBound W9 25 (rhoQ 25) (304 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_25
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (25 : ℕ).totient = 20 := by decide
  have hd : ((23040 : ℕ) : ℝ) / ((2552550 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 25 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_27 : ErrorBound W9 27 (rhoQ 27) (272 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_27
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (27 : ℕ).totient = 18 := by decide
  have hd : ((46080 : ℕ) : ℝ) / ((4594590 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 27 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_33 : ErrorBound W9 33 (rhoQ 33) (181 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_33
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (33 : ℕ).totient = 20 := by decide
  have hd : ((4608 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 33 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_35 : ErrorBound W9 35 (rhoQ 35) (147 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_35
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (35 : ℕ).totient = 24 := by decide
  have hd : ((3840 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 35 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_39 : ErrorBound W9 39 (rhoQ 39) (173 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_39
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (39 : ℕ).totient = 24 := by decide
  have hd : ((3840 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 39 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_45 : ErrorBound W9 45 (rhoQ 45) (217 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_45
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (45 : ℕ).totient = 24 := by decide
  have hd : ((11520 : ℕ) : ℝ) / ((1531530 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 45 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_49 : ErrorBound W9 49 (rhoQ 49) (356 / 10) := by
  have hb := errorBound_of_certAll (w := 30030) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW6_spec (by decide) (by decide) hi hj) kCert49.down
  have hl := lift_W6_to_W9 (by decide) (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (49 : ℕ).totient = 42 := by decide
  have hd : ((960 : ℕ) : ℝ) / ((210210 : ℕ) : ℝ) * (1 - 1 / 17) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 49 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

theorem wheel_W9_51 : ErrorBound W9 51 (rhoQ 51) (195 / 10) := by
  have hb := errorBound_of_certSpec (w := 510510) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun i hi j hj => badW7_spec (by decide) (by decide) hi hj) kCertSpec_51
  have hl := lift_W7_to_W9 (by decide) (by decide) (by decide) hb
  intro a ha haq t ht
  have h := hl a ha haq t ht
  have hphi : (51 : ℕ).totient = 32 := by decide
  have hd : ((2880 : ℕ) : ℝ) / ((510510 : ℕ) : ℝ) * (1 - 1 / 19) * (1 - 1 / 23) = rhoQ 51 := by
    unfold rhoQ; rw [hphi]; norm_num
  rw [hd] at h
  exact h.trans (by norm_num)

end WheelCert
end EvenEightA524

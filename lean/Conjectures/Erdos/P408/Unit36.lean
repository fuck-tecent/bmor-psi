import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit34
import Conjectures.Erdos.P408.Unit35
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Erdos408.OneSided.RootResidue
open Finset
theorem mem_Ico_ceil {α β: ℝ} {n: ℕ}: n ∈ Ico ⌈α⌉₊ ⌈β⌉₊ ↔ α ≤ n ∧ (n: ℝ) < β := by
  rw [mem_Ico, Nat.ceil_le, Nat.lt_ceil]
theorem natCeil_lt_add_one {z: ℝ} (hz: -1 < z): (⌈z⌉₊ : ℝ) < z + 1 := by
  rcases le_total 0 z with h | h
  · exact Nat.ceil_lt_add_one h
  · rw [Nat.ceil_eq_zero.2 h, Nat.cast_zero]
    linarith
noncomputable def prog (α β : ℝ) (q r : ℕ) : Finset ℕ :=
  (Ico ⌈(α - r) / q⌉₊ ⌈(β - r) / q⌉₊).image fun j => r + q * j
theorem mem_prog {α β: ℝ} {q r c: ℕ} (hq: 0 < q) (hr: r < q) :
    c ∈ prog α β q r ↔ c % q = r ∧ α ≤ c ∧ (c : ℝ) < β := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [prog, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_Ico_ceil.1 hj
    rw [div_le_iff₀ hq'] at h₁
    rw [lt_div_iff₀ hq'] at h₂
    refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr], ?_, ?_⟩ <;> push_cast <;>
      linarith
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨c / q, mem_Ico_ceil.2 ⟨?_, ?_⟩, ?_⟩
    · have hc : (c : ℝ) = r + q * (c / q : ℕ) := by
        exact_mod_cast (h₁ ▸ Nat.mod_add_div c q).symm
      rw [div_le_iff₀ hq']
      linarith
    · have hc : (c : ℝ) = r + q * (c / q : ℕ) := by
        exact_mod_cast (h₁ ▸ Nat.mod_add_div c q).symm
      rw [lt_div_iff₀ hq']
      linarith
    · rw [← h₁, Nat.mod_add_div]
theorem abs_card_prog_sub_le {α β: ℝ} {q r: ℕ} (hq: 0 < q) (hr: r < q) (hα: 0 ≤ α)
    (hαβ : α ≤ β) : |(#(prog α β q r) : ℝ) - (β - α) / q| ≤ 1 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  set x := (α - r) / q
  set y := (β - r) / q
  have hx : -1 < x := by
    rw [lt_div_iff₀ hq']
    have : (r : ℝ) < q := by exact_mod_cast hr
    linarith
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hq'.le
  have hyx : (β - α) / q = y - x := by simp only [x, y]; ring
  have hcard : #(prog α β q r) = ⌈y⌉₊ - ⌈x⌉₊ := by
    rw [prog, card_image_of_injective _ fun i j hij => by simpa [hq.ne'] using hij, Nat.card_Ico]
  rw [hcard, Nat.cast_sub (Nat.ceil_mono hxy), hyx, abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.le_ceil y
  have h₃ := natCeil_lt_add_one hx
  have h₄ := natCeil_lt_add_one (hx.trans_le hxy)
  constructor <;> linarith
theorem abs_card_modEq_dvd_sub_le {α β: ℝ} (hα: 0 ≤ α) (hαβ: α ≤ β) {S l: ℕ} (hS: 0 < S)
    (hl : 0 < l) (hlS : l.Coprime S) (w : ℕ) :
    |(#{x ∈ Ico ⌈α⌉₊ ⌈β⌉₊ | x ≡ w [MOD S] ∧ l ∣ x} : ℝ) - (β - α) / (S * l : ℕ)| ≤ 1 := by
  have hq : 0 < S * l := Nat.mul_pos hS hl
  set z := (Nat.chineseRemainder hlS.symm w 0 : ℕ)
  have hz := (Nat.chineseRemainder hlS.symm w 0).2
  have hset : ({x ∈ Ico ⌈α⌉₊ ⌈β⌉₊ | x ≡ w [MOD S] ∧ l ∣ x} : Finset ℕ) =
      prog α β (S * l) (z % (S * l)) := by
    ext x
    rw [mem_filter, mem_Ico_ceil, mem_prog hq (Nat.mod_lt _ hq)]
    have hiff : (x ≡ w [MOD S] ∧ l ∣ x) ↔ x ≡ z [MOD S * l] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hlS.symm, ← Nat.modEq_zero_iff_dvd]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans hz.1.symm, h₂.trans hz.2.symm⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨h₁.trans hz.1, h₂.trans hz.2⟩
    rw [hiff]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩⟩
  rw [hset]
  exact abs_card_prog_sub_le hq (Nat.mod_lt _ hq) hα hαβ
theorem sum_divisors_moebius (n: ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  push_cast at h
  exact h
theorem coprime_indicator_eq {u: ℕ} (hu: u ≠ 0) (c: ℕ) :
    (if c.Coprime u then (1 : ℝ) else 0) =
      ∑ l ∈ u.divisors with l ∣ c, (ArithmeticFunction.moebius l : ℝ) := by
  have hdiv : (Nat.gcd c u).divisors = {l ∈ u.divisors | l ∣ c} := by
    ext l
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff, hu, and_false, not_false_eq_true, and_true]
    tauto
  rw [← hdiv, sum_divisors_moebius]
noncomputable def eulerFactor (S u : ℕ) : ℝ :=
  ∑ l ∈ u.divisors with l.Coprime S, (ArithmeticFunction.moebius l : ℝ) / l
theorem abs_eulerFactor_le (S u: ℕ): |eulerFactor S u| ≤ u.divisors.card := by
  calc |eulerFactor S u| ≤ ∑ l ∈ u.divisors with l.Coprime S,
        |(ArithmeticFunction.moebius l : ℝ) / l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ u.divisors with l.Coprime S, (1 : ℝ) := sum_le_sum fun l hl => ?_
    _ ≤ u.divisors.card := ?_
  · have hl1 : (1 : ℝ) ≤ l := by
      exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.1 hl).1
    rw [abs_div, Nat.abs_cast]
    have : |(ArithmeticFunction.moebius l : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact (div_le_div_of_nonneg_right this (by linarith)).trans
      ((div_le_one (by linarith)).2 hl1)
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_filter_le _ _
theorem abs_card_coprime_sub_le {α β: ℝ} (hα: 0 ≤ α) (hαβ: α ≤ β) {S u: ℕ} (hS: 0 < S)
    (hu : 0 < u) {w : ℕ} (hw : w.Coprime (Nat.gcd u S)) :
    |(#{c ∈ Ico ⌈α⌉₊ ⌈β⌉₊ | c ≡ w [MOD S] ∧ c.Coprime u} : ℝ) -
        (β - α) / S * eulerFactor S u| ≤ u.divisors.card := by
  set I := Ico ⌈α⌉₊ ⌈β⌉₊
  set N : ℕ → ℝ := fun l => #{x ∈ I | x ≡ w [MOD S] ∧ l ∣ x}
  have hinv : (#{c ∈ I | c ≡ w [MOD S] ∧ c.Coprime u} : ℝ) =
      ∑ l ∈ u.divisors, (ArithmeticFunction.moebius l : ℝ) * N l := by
    rw [← filter_filter, card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, coprime_indicator_eq hu.ne']
    rw [sum_comm' (t' := u.divisors) (s' := fun l => {x ∈ I | x ≡ w [MOD S] ∧ l ∣ x})]
    · refine sum_congr rfl fun l _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro x l
      simp only [mem_filter]
      tauto
  have hzero : ∀ l ∈ u.divisors, ¬ l.Coprime S → N l = 0 := by
    intro l hl hlS
    obtain ⟨p, hp, hpl, hpS⟩ := Nat.Prime.not_coprime_iff_dvd.1 hlS
    simp only [N, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hxw, hlx⟩
    have hpu : p ∣ Nat.gcd u S := Nat.dvd_gcd (hpl.trans (Nat.dvd_of_mem_divisors hl)) hpS
    have hpw : p ∣ w := by
      have := (Nat.ModEq.of_dvd hpS hxw).symm
      exact (Nat.modEq_zero_iff_dvd.1 (this.trans
        (Nat.modEq_zero_iff_dvd.2 (hpl.trans hlx))))
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hpw hpu
      rwa [hw.gcd_eq_one] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hrestrict : ∑ l ∈ u.divisors, (ArithmeticFunction.moebius l : ℝ) * N l =
      ∑ l ∈ u.divisors with l.Coprime S, (ArithmeticFunction.moebius l : ℝ) * N l := by
    rw [sum_filter]
    refine sum_congr rfl fun l hl => ?_
    by_cases hlS : l.Coprime S
    · rw [ite_eq_left_iff.2 fun h => absurd hlS h]
    · rw [ite_eq_right_iff.2 fun h => absurd h hlS, hzero l hl hlS, mul_zero]
  have hmain : (β - α) / S * eulerFactor S u = ∑ l ∈ u.divisors with l.Coprime S,
      (ArithmeticFunction.moebius l : ℝ) * ((β - α) / (S * l : ℕ)) := by
    rw [eulerFactor, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    push_cast
    ring
  rw [hinv, hrestrict, hmain, ← sum_sub_distrib]
  calc |∑ l ∈ u.divisors with l.Coprime S, ((ArithmeticFunction.moebius l : ℝ) * N l -
        (ArithmeticFunction.moebius l : ℝ) * ((β - α) / (S * l : ℕ)))|
      ≤ ∑ l ∈ u.divisors with l.Coprime S, (1 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
        have hl0 : 0 < l := Nat.pos_of_mem_divisors (mem_filter.1 hl).1
        rw [← mul_sub, abs_mul]
        have h₁ : |(ArithmeticFunction.moebius l : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h₂ := abs_card_modEq_dvd_sub_le hα hαβ hS hl0 (mem_filter.1 hl).2 w
        calc |(ArithmeticFunction.moebius l : ℝ)| * |N l - (β - α) / (S * l : ℕ)|
            ≤ 1 * 1 := mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ ≤ u.divisors.card := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _
noncomputable def densityTerm (S l : ℕ) : ℝ :=
  if l.Coprime S then (ArithmeticFunction.moebius l : ℝ) / l ^ 2 else 0
noncomputable def coprimeDensity (S : ℕ) : ℝ := ∑' l : ℕ, densityTerm S l
theorem abs_densityTerm_le (S l: ℕ): |densityTerm S l| ≤ ((l: ℝ) ^ 2)⁻¹ := by
  unfold densityTerm
  split_ifs
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2), div_eq_mul_inv]
    have : |(ArithmeticFunction.moebius l : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact (mul_le_of_le_one_left (by positivity) this)
  · rw [abs_zero]
    positivity
theorem summable_densityTerm (S: ℕ): Summable (densityTerm S) :=
  Summable.of_norm_bounded (Real.summable_nat_pow_inv.2 one_lt_two) fun l => by
    rw [Real.norm_eq_abs]; exact abs_densityTerm_le S l
theorem abs_coprimeDensity_sub_le (S: ℕ) {K: ℕ} (hK: 0 < K) :
    |coprimeDensity S - ∑ l ∈ range K, densityTerm S l| ≤ 2 / K := by
  set g : ℕ → ℝ := fun i => (((i + K : ℕ) : ℝ) ^ 2)⁻¹
  have hg0 : ∀ i, 0 ≤ g i := fun i => by positivity
  have hpart : ∀ n, ∑ i ∈ range n, g i ≤ 2 / K := by
    intro n
    have h := sum_Ioo_inv_sq_le (α := ℝ) (K - 1) (K + n)
    rw [Nat.cast_sub hK, Nat.cast_one, sub_add_cancel] at h
    refine le_trans (le_of_eq ?_) h
    have hI : Ioo (K - 1) (K + n) = Ico K (K + n) := by ext; simp only [mem_Ioo, mem_Ico]; omega
    rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun i _ => by simp only [g]; push_cast; ring
  have hgs : Summable g := summable_of_sum_range_le hg0 hpart
  have htail : Summable fun i => densityTerm S (i + K) :=
    (summable_nat_add_iff K).2 (summable_densityTerm S)
  rw [coprimeDensity, ← (summable_densityTerm S).sum_add_tsum_nat_add K, add_sub_cancel_left]
  calc |∑' i, densityTerm S (i + K)| ≤ ∑' i, |densityTerm S (i + K)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail.norm
    _ ≤ ∑' i, g i := by
        refine htail.abs.tsum_le_tsum (fun i => ?_) hgs
        have := abs_densityTerm_le S (i + K)
        simpa only [g] using this
    _ ≤ 2 / K := Real.tsum_le_of_sum_range_le hg0 hpart
theorem abs_sum_eulerFactor_sub_le {α β: ℝ} (hα: 1 ≤ α) (hαβ: α ≤ β) {S: ℕ} (hS: 0 < S)
    (w : ℕ) :
    |∑ u ∈ Ico ⌈α⌉₊ ⌈β⌉₊ with u ≡ w [MOD S], eulerFactor S u -
        (β - α) / S * coprimeDensity S| ≤ 3 + Real.log (β + 1) := by
  set I := Ico ⌈α⌉₊ ⌈β⌉₊
  set N := ⌈β⌉₊
  set L := ({l ∈ Icc 1 N | l.Coprime S} : Finset ℕ)
  set C : ℕ → ℝ := fun l => #{x ∈ I | x ≡ w [MOD S] ∧ l ∣ x}
  have hβ : 1 ≤ β := hα.trans hαβ
  have hN : (N : ℝ) < β + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  have hswap : ∑ u ∈ I with u ≡ w [MOD S], eulerFactor S u =
      ∑ l ∈ L, (ArithmeticFunction.moebius l : ℝ) / l * C l := by
    have hu : ∀ u ∈ ({u ∈ I | u ≡ w [MOD S]} : Finset ℕ), eulerFactor S u =
        ∑ l ∈ L, if l ∣ u then (ArithmeticFunction.moebius l : ℝ) / l else 0 := by
      intro u hu
      have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun h => by
        have := (mem_Ico_ceil.1 (mem_filter.1 hu).1).1
        rw [h, Nat.cast_zero] at this
        linarith
      have huN : u < N := (mem_Ico.1 (mem_filter.1 hu).1).2
      rw [eulerFactor, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, Nat.mem_divisors, mem_Icc, L]
      constructor
      · rintro ⟨⟨hlu, -⟩, hlS⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hlu hu1, (Nat.le_of_dvd hu1 hlu).trans huN.le⟩, hlS⟩, hlu⟩
      · rintro ⟨⟨-, hlS⟩, hlu⟩
        exact ⟨⟨hlu, by omega⟩, hlS⟩
    rw [sum_congr rfl hu, sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_filter]
  have hpartial : ∑ l ∈ L, (ArithmeticFunction.moebius l : ℝ) / l * ((β - α) / (S * l : ℕ)) =
      (β - α) / S * ∑ l ∈ range (N + 1), densityTerm S l := by
    have hL : ∑ l ∈ range (N + 1), densityTerm S l = ∑ l ∈ L, densityTerm S l := by
      refine (sum_subset (fun l hl => ?_) fun l _ hl => ?_).symm
      · have := mem_Icc.1 (mem_filter.1 hl).1
        exact mem_range.2 (by omega)
      · unfold densityTerm
        split_ifs with hlS
        · have hl0 : l = 0 := by
            by_contra h0
            exact hl (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero h0,
              by have := mem_range.1 ‹l ∈ range (N + 1)›; omega⟩, hlS⟩)
          simp [hl0]
        · rfl
    rw [hL, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [densityTerm, ite_eq_left_iff.2 fun h => absurd (mem_filter.1 hl).2 h]
    push_cast
    ring
  have hcount : |∑ l ∈ L, (ArithmeticFunction.moebius l : ℝ) / l *
      (C l - (β - α) / (S * l : ℕ))| ≤ 1 + Real.log (β + 1) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ L, |(ArithmeticFunction.moebius l : ℝ) / l * (C l - (β - α) / (S * l : ℕ))|
        ≤ ∑ l ∈ L, (l : ℝ)⁻¹ := by
          refine sum_le_sum fun l hl => ?_
          have hl1 := (mem_Icc.1 (mem_filter.1 hl).1).1
          have h₁ : |(ArithmeticFunction.moebius l : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have h₂ := abs_card_modEq_dvd_sub_le (by linarith) hαβ hS hl1 (mem_filter.1 hl).2 w
          rw [abs_mul, abs_div, Nat.abs_cast, div_eq_mul_inv]
          calc |(ArithmeticFunction.moebius l : ℝ)| * (l : ℝ)⁻¹ * |C l - (β - α) / (S * l : ℕ)|
              ≤ 1 * (l : ℝ)⁻¹ * 1 := by gcongr
            _ = (l : ℝ)⁻¹ := by ring
      _ ≤ ∑ l ∈ Icc 1 N, (l : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 1 + Real.log N := sum_Icc_inv_le N
      _ ≤ 1 + Real.log (β + 1) := by
          have : (0 : ℝ) < N := by exact_mod_cast hN1
          gcongr
  have htail : |(β - α) / S * (∑ l ∈ range (N + 1), densityTerm S l - coprimeDensity S)| ≤ 2 := by
    have h := abs_coprimeDensity_sub_le S (Nat.succ_pos N)
    rw [abs_sub_comm] at h
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hβN : β - α ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil β]
    rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    calc (β - α) / S * |∑ l ∈ range (N + 1), densityTerm S l - coprimeDensity S|
        ≤ ((N + 1 : ℕ) : ℝ) * (2 / ((N + 1 : ℕ) : ℝ)) := by
          gcongr
          exact (div_le_self (by linarith) hS1).trans hβN
      _ = 2 := by field_simp
  rw [hswap]
  have hsplit : ∑ l ∈ L, (ArithmeticFunction.moebius l : ℝ) / l * C l -
      (β - α) / S * coprimeDensity S =
      ∑ l ∈ L, (ArithmeticFunction.moebius l : ℝ) / l * (C l - (β - α) / (S * l : ℕ)) +
        (β - α) / S * (∑ l ∈ range (N + 1), densityTerm S l - coprimeDensity S) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [hpartial]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith
end Erdos408.OneSided.RootResidue
end

section
namespace Erdos408.OneSided
open Finset
noncomputable def primitiveDensity : ℝ := ∑' l : ℕ, (ArithmeticFunction.moebius l : ℝ) / l ^ 2
def rootC (u v: ℕ): ℕ := (-(v: ZMod u)⁻¹: ZMod u).val
def rootD (u v: ℕ): ℕ := (1 + v * rootC u v) / u
noncomputable def rootCount (U V a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (S : ℕ)
    (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S)) : ℕ :=
  ((Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊).filter fun P =>
    Nat.Coprime P.1 P.2 ∧ (P.1 : ℝ) < b₁ * U ∧ (P.2 : ℝ) < b₂ * V ∧
      a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃ ∧
      !![(P.1 : ZMod S), (rootC P.1 P.2 : ZMod S); (P.2 : ZMod S), (rootD P.1 P.2 : ZMod S)] =
        g₀).card
namespace RootResidue
theorem rootC_lt {u: ℕ} (hu: 0 < u) (v: ℕ): rootC u v < u := by
  have : NeZero u := ⟨hu.ne'⟩
  exact ZMod.val_lt _
theorem dvd_rootC_mul_add_one {u v: ℕ} (hu: 0 < u) (huv: u.Coprime v) :
    u ∣ rootC u v * v + 1 := by
  have : NeZero u := ⟨hu.ne'⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [rootC, ZMod.natCast_zmod_val, neg_mul, mul_comm, ZMod.coe_mul_inv_eq_one v huv.symm,
    neg_add_cancel]
theorem rootC_eq_of_dvd {u v c: ℕ} (hc: c < u) (h: u ∣ c * v + 1) :
    u.Coprime v ∧ rootC u v = c := by
  have : NeZero u := ⟨(c.zero_le.trans_lt hc).ne'⟩
  have h' : (c : ZMod u) * v = -1 := by
    rw [← ZMod.natCast_eq_zero_iff] at h
    push_cast at h
    linear_combination h
  have hunit : (v : ZMod u) * (-(c : ZMod u)) = 1 := by linear_combination -h'
  refine ⟨((ZMod.isUnit_iff_coprime v u).1 (Units.mkOfMulEqOne _ _ hunit).isUnit).symm, ?_⟩
  rw [rootC, ZMod.inv_eq_of_mul_eq_one _ _ _ hunit, neg_neg, ZMod.val_natCast,
    Nat.mod_eq_of_lt hc]
theorem mul_rootD {u v: ℕ} (hu: 0 < u) (huv: u.Coprime v) :
    u * rootD u v = 1 + v * rootC u v := by
  rw [rootD, Nat.mul_div_cancel']
  rw [add_comm, mul_comm]
  exact dvd_rootC_mul_add_one hu huv
theorem matrix_eq_iff {R: Type*} (a b c d: R) (g: Matrix (Fin 2) (Fin 2) R) :
    !![a, b; c, d] = g ↔ a = g 0 0 ∧ b = g 0 1 ∧ c = g 1 0 ∧ d = g 1 1 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  tauto
theorem gcd_facts {S: ℕ} (hS: Squarefree S) (u: ℕ) :
    Nat.gcd u S * (S / Nat.gcd u S) = S ∧ (Nat.gcd u S).Coprime (S / Nat.gcd u S) ∧
      u.Coprime (S / Nat.gcd u S) := by
  have h₁ : Nat.gcd u S * (S / Nat.gcd u S) = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right u S)
  have h₂ : (Nat.gcd u S).Coprime (S / Nat.gcd u S) :=
    Nat.coprime_of_squarefree_mul (by rw [h₁]; exact hS)
  refine ⟨h₁, h₂, ?_⟩
  refine Nat.coprime_of_dvd' fun p hp hpu hpS₂ => ?_
  have hpS : p ∣ S := hpS₂.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u S))
  have := Nat.dvd_gcd (Nat.dvd_gcd hpu hpS) hpS₂
  rwa [h₂.gcd_eq_one] at this
theorem fixedU_modEq_iff {S u u₀ c₀ v₀ d₀ c v: ℕ} (hS: Squarefree S) (hu: 0 < u)
    (huu₀ : u ≡ u₀ [MOD S]) (hdet : u₀ * d₀ ≡ c₀ * v₀ + 1 [MOD S]) (hc : c < u) :
    (c * v + 1 ≡ u * d₀ [MOD u * Nat.gcd u S] ∧ c ≡ c₀ [MOD Nat.gcd u S] ∧
        c ≡ c₀ [MOD S / Nat.gcd u S] ∧ v ≡ v₀ [MOD S / Nat.gcd u S]) ↔
      (u.Coprime v ∧ rootC u v = c ∧ v ≡ v₀ [MOD S] ∧ c ≡ c₀ [MOD S] ∧
        rootD u v ≡ d₀ [MOD S]) := by
  obtain ⟨hS₁₂, hcop, huS₂⟩ := gcd_facts hS u
  set S₁ := Nat.gcd u S
  set S₂ := S / S₁
  have hS₁u : S₁ ∣ u := Nat.gcd_dvd_left u S
  have hS₁S : S₁ ∣ S := Nat.gcd_dvd_right u S
  have hS₂S : S₂ ∣ S := Nat.div_dvd_of_dvd hS₁S
  have hcrt : ∀ {a b : ℕ}, a ≡ b [MOD S₁] → a ≡ b [MOD S₂] → a ≡ b [MOD S] := fun h₁ h₂ => by
    rw [← hS₁₂]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h₁, h₂⟩
  have hu₀ : u₀ ≡ 0 [MOD S₁] :=
    (huu₀.of_dvd hS₁S).symm.trans (Nat.modEq_zero_iff_dvd.2 hS₁u)
  have hcv₀ : c₀ * v₀ + 1 ≡ 0 [MOD S₁] := by
    have := (hdet.of_dvd hS₁S).symm.trans (hu₀.mul_right d₀)
    rwa [zero_mul] at this
  have hc₀ : Nat.gcd S₁ c₀ = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    have h₁ : Nat.gcd S₁ c₀ ∣ c₀ * v₀ + 1 :=
      (Nat.gcd_dvd_left _ _).trans (Nat.modEq_zero_iff_dvd.1 hcv₀)
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_right v₀)).1 h₁
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hdvd : u ∣ c * v + 1 := by
      have := h₁.of_mul_right S₁
      exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right u d₀))))
    obtain ⟨huv, hroot⟩ := rootC_eq_of_dvd hc hdvd
    have hcS := hcrt h₂ h₃
    refine ⟨huv, hroot, hcrt ?_ h₄, hcS, ?_⟩
    ·
      have hcv : c * v + 1 ≡ 0 [MOD S₁] :=
        (h₁.of_mul_left u).trans (Nat.modEq_zero_iff_dvd.2 (hS₁u.mul_right d₀))
      have : c₀ * v + 1 ≡ c₀ * v₀ + 1 [MOD S₁] :=
        ((h₂.symm.mul_right v).add_right 1).trans (hcv.trans hcv₀.symm)
      exact Nat.ModEq.cancel_left_of_coprime hc₀ (Nat.ModEq.add_right_cancel' 1 this)
    ·
      have hud := mul_rootD hu huv
      rw [hroot, add_comm, mul_comm v] at hud
      have hS₂ : c * v + 1 ≡ u * d₀ [MOD S₂] :=
        ((((h₃.mul_right v).trans (h₄.mul_left c₀)).add_right 1).trans
          (hdet.symm.of_dvd hS₂S)).trans ((huu₀.symm.of_dvd hS₂S).mul_right d₀)
      have hmod : u * rootD u v ≡ u * d₀ [MOD u * S] := by
        rw [hud, ← hS₁₂, ← mul_assoc]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_left huS₂ hcop)).1 ⟨h₁, hS₂⟩
      exact Nat.ModEq.mul_left_cancel' hu.ne' hmod
  · rintro ⟨huv, hroot, hv, hcS, hd⟩
    have hud := mul_rootD hu huv
    rw [hroot, add_comm, mul_comm v] at hud
    have hmod : c * v + 1 ≡ u * d₀ [MOD u * S] := hud ▸ hd.mul_left' u
    exact ⟨hmod.of_dvd (Nat.mul_dvd_mul_left u hS₁S), hcS.of_dvd hS₁S, hcS.of_dvd hS₂S,
      hv.of_dvd hS₂S⟩
theorem natCast_eq_iff_modEq {S: ℕ} [NeZero S] (x: ℕ) (z: ZMod S) :
    (x : ZMod S) = z ↔ x ≡ z.val [MOD S] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
theorem det_modEq {S: ℕ} [NeZero S] {g₀: Matrix (Fin 2) (Fin 2) (ZMod S)} (hg: g₀.det = 1) :
    (g₀ 0 0).val * (g₀ 1 1).val ≡ (g₀ 0 1).val * (g₀ 1 0).val + 1 [MOD S] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  rw [Matrix.det_fin_two] at hg
  linear_combination hg
noncomputable def fibreCount (S : ℕ) (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S))
    (α β a₃ b₃ : ℝ) (u : ℕ) : ℕ :=
  #{v ∈ Ico ⌈α⌉₊ ⌈β⌉₊ | u.Coprime v ∧ a₃ ≤ (rootC u v : ℝ) / u ∧ (rootC u v : ℝ) / u < b₃ ∧
    !![(u : ZMod S), (rootC u v : ZMod S); (v : ZMod S), (rootD u v : ZMod S)] = g₀}
noncomputable def fibreSet (S u : ℕ) (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S))
    [NeZero (u * Nat.gcd u S)] : Finset (ZMod (u * Nat.gcd u S) × ZMod (u * Nat.gcd u S)) :=
  hyperbola (u * Nat.gcd u S) ((u : ZMod (u * Nat.gcd u S)) * ((g₀ 1 1).val : ZMod _) - 1)
    u ((g₀ 0 1).val : ZMod _)
theorem mem_fibreSet_iff {S u: ℕ} (hu: 0 < u) (g₀: Matrix (Fin 2) (Fin 2) (ZMod S))
    [NeZero (u * Nat.gcd u S)] (c v : ℕ) :
    ((c : ZMod (u * Nat.gcd u S)), (v : ZMod (u * Nat.gcd u S))) ∈ fibreSet S u g₀ ↔
      c * v + 1 ≡ u * (g₀ 1 1).val [MOD u * Nat.gcd u S] ∧
        c ≡ (g₀ 0 1).val [MOD Nat.gcd u S] := by
  rw [fibreSet, hyperbola, mem_filter]
  simp only [mem_univ, true_and]
  refine and_congr ?_ ?_
  · rw [eq_sub_iff_add_eq, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  · rw [← Nat.ModEq.mul_left_cancel_iff' hu.ne', ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
theorem fibreCount_eq_card {S u: ℕ} [NeZero S] (hS: Squarefree S)
    {g₀ : Matrix (Fin 2) (Fin 2) (ZMod S)} (hg : g₀.det = 1) (hu : 0 < u)
    (hu₀ : (u : ZMod S) = g₀ 0 0) {α β a₃ b₃ : ℝ} (hb₃ : b₃ ≤ 1)
    [NeZero (u * Nat.gcd u S)] :
    fibreCount S g₀ α β a₃ b₃ u =
      #{p ∈ prog (a₃ * u) (b₃ * u) (S / Nat.gcd u S) ((g₀ 0 1).val % (S / Nat.gcd u S)) ×ˢ
          prog α β (S / Nat.gcd u S) ((g₀ 1 0).val % (S / Nat.gcd u S)) |
        ((p.1 : ZMod (u * Nat.gcd u S)), (p.2 : ZMod (u * Nat.gcd u S))) ∈ fibreSet S u g₀} := by
  set S₂ := S / Nat.gcd u S
  have hS₂ : 0 < S₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos S) (Nat.gcd_dvd_right u S))
    (Nat.gcd_pos_of_pos_left S hu)
  have hu' : (0 : ℝ) < u := Nat.cast_pos.2 hu
  have hdet := det_modEq hg
  have huu₀ : u ≡ (g₀ 0 0).val [MOD S] := (natCast_eq_iff_modEq _ _).1 hu₀
  have key := fun c v (hc : c < u) => fixedU_modEq_iff (v := v) hS hu huu₀ hdet hc
  have hmemA : ∀ c, c ∈ prog (a₃ * u) (b₃ * u) S₂ ((g₀ 0 1).val % S₂) ↔
      c ≡ (g₀ 0 1).val [MOD S₂] ∧ a₃ ≤ (c : ℝ) / u ∧ (c : ℝ) / u < b₃ := fun c => by
    rw [mem_prog hS₂ (Nat.mod_lt _ hS₂), le_div_iff₀ hu', div_lt_iff₀ hu']
    rfl
  have hmemB : ∀ v, v ∈ prog α β S₂ ((g₀ 1 0).val % S₂) ↔
      v ≡ (g₀ 1 0).val [MOD S₂] ∧ v ∈ Ico ⌈α⌉₊ ⌈β⌉₊ := fun v => by
    rw [mem_prog hS₂ (Nat.mod_lt _ hS₂), mem_Ico_ceil]
    rfl
  have hmat : ∀ v, !![(u : ZMod S), (rootC u v : ZMod S); (v : ZMod S), (rootD u v : ZMod S)] =
      g₀ ↔ rootC u v ≡ (g₀ 0 1).val [MOD S] ∧ v ≡ (g₀ 1 0).val [MOD S] ∧
        rootD u v ≡ (g₀ 1 1).val [MOD S] := fun v => by
    simp only [matrix_eq_iff, natCast_eq_iff_modEq]
    exact ⟨fun h => h.2, fun h => ⟨huu₀, h⟩⟩
  have hback : ∀ p ∈ ({p ∈ prog (a₃ * u) (b₃ * u) S₂ ((g₀ 0 1).val % S₂) ×ˢ
      prog α β S₂ ((g₀ 1 0).val % S₂) | ((p.1 : ZMod (u * Nat.gcd u S)),
        (p.2 : ZMod (u * Nat.gcd u S))) ∈ fibreSet S u g₀} : Finset (ℕ × ℕ)),
      rootC u p.2 = p.1 ∧ p.2 ∈ ({v ∈ Ico ⌈α⌉₊ ⌈β⌉₊ | u.Coprime v ∧
        a₃ ≤ (rootC u v : ℝ) / u ∧ (rootC u v : ℝ) / u < b₃ ∧
        !![(u : ZMod S), (rootC u v : ZMod S); (v : ZMod S), (rootD u v : ZMod S)] = g₀} :
          Finset ℕ) := by
    rintro ⟨c, v⟩ hp
    obtain ⟨hp, hG⟩ := mem_filter.1 hp
    obtain ⟨hc, hv⟩ := mem_product.1 hp
    obtain ⟨hc₂, hc₁, hc₃⟩ := (hmemA c).1 hc
    obtain ⟨hv₂, hv⟩ := (hmemB v).1 hv
    obtain ⟨h₁, h₂⟩ := (mem_fibreSet_iff hu g₀ c v).1 hG
    have hcu : c < u := by
      have h := (div_lt_iff₀ hu').1 hc₃
      have : (c : ℝ) < u := by nlinarith
      exact_mod_cast this
    obtain ⟨huv, hroot, hvS, hcS, hd⟩ := (key c v hcu).1 ⟨h₁, h₂, hc₂, hv₂⟩
    refine ⟨hroot, mem_filter.2 ⟨hv, huv, ?_, ?_, (hmat v).2 ⟨hroot ▸ hcS, hvS, hd⟩⟩⟩
    · rw [hroot]; exact hc₁
    · rw [hroot]; exact hc₃
  refine card_nbij' (fun v => (rootC u v, v)) Prod.snd (fun v hv => ?_)
    (fun p hp => (hback p hp).2) (fun v _ => rfl) (fun p hp => ?_)
  · obtain ⟨hv, huv, hc₁, hc₃, hM⟩ := mem_filter.1 hv
    obtain ⟨hcS, hvS, hd⟩ := (hmat v).1 hM
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (key (rootC u v) v (rootC_lt hu v)).2 ⟨huv, rfl, hvS, hcS, hd⟩
    refine mem_filter.2 ⟨mem_product.2 ⟨(hmemA _).2 ⟨h₃, hc₁, hc₃⟩, (hmemB v).2 ⟨h₄, hv⟩⟩,
      (mem_fibreSet_iff hu g₀ _ v).2 ⟨h₁, h₂⟩⟩
  · exact Prod.ext (hback p hp).1 rfl
theorem isUnit_mul_sub_one {S u: ℕ} [NeZero (u * Nat.gcd u S)] (d: ZMod (u * Nat.gcd u S)) :
    IsUnit ((u : ZMod (u * Nat.gcd u S)) * d - 1) := by
  have hsq : (u : ZMod (u * Nat.gcd u S)) * u = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_left u (Nat.gcd_dvd_left u S)
  refine (Units.mkOfMulEqOne _ (-((u : ZMod (u * Nat.gcd u S)) * d + 1)) ?_).isUnit
  linear_combination (-(d * d)) * hsq
theorem card_filter_mul_eq {n: ℕ} [NeZero n] {a: ZMod n} (ha: IsUnit a) (x: ZMod n) :
    #{y : ZMod n | x * y = a} = if IsUnit x then 1 else 0 := by
  split_ifs with hx
  · rw [card_eq_one]
    refine ⟨(hx.unit⁻¹ : (ZMod n)ˣ) * a, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro rfl
      rw [← mul_assoc, hx.val_inv_mul, one_mul]
    · rintro rfl
      rw [← mul_assoc, hx.mul_val_inv, one_mul]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hxy
    exact hx (isUnit_of_mul_isUnit_left (hxy ▸ ha))
theorem card_fibreSet_column_eq {S u: ℕ} [NeZero S] (hS: Squarefree S)
    (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S)) (hu : 0 < u) (a₃ b₃ : ℝ)
    [NeZero (u * Nat.gcd u S)] :
    #{p ∈ prog (a₃ * u) (b₃ * u) (S / Nat.gcd u S) ((g₀ 0 1).val % (S / Nat.gcd u S)) ×ˢ
        (univ : Finset (ZMod (u * Nat.gcd u S))) |
        ((p.1 : ZMod (u * Nat.gcd u S)), p.2) ∈ fibreSet S u g₀} =
      #{c ∈ Ico ⌈a₃ * u⌉₊ ⌈b₃ * u⌉₊ | c ≡ (g₀ 0 1).val [MOD S] ∧ c.Coprime u} := by
  obtain ⟨hS₁₂, hcop, -⟩ := gcd_facts hS u
  set S₂ := S / Nat.gcd u S
  have hS₂ : 0 < S₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos S) (Nat.gcd_dvd_right u S))
    (Nat.gcd_pos_of_pos_left S hu)
  have ha := isUnit_mul_sub_one (S := S) (u := u) ((g₀ 1 1).val : ZMod _)
  rw [card_filter, sum_product]
  simp only [← card_filter]
  have hcol : ∀ c : ℕ, #{y : ZMod (u * Nat.gcd u S) | ((c : ZMod _), y) ∈ fibreSet S u g₀} =
      if c.Coprime u ∧ c ≡ (g₀ 0 1).val [MOD Nat.gcd u S] then 1 else 0 := by
    intro c
    have hP : (u : ZMod (u * Nat.gcd u S)) * (c : ZMod (u * Nat.gcd u S)) =
        u * ((g₀ 0 1).val : ZMod (u * Nat.gcd u S)) ↔
        c ≡ (g₀ 0 1).val [MOD Nat.gcd u S] := by
      rw [← Nat.ModEq.mul_left_cancel_iff' hu.ne', ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rfl
    have hunit : IsUnit (c : ZMod (u * Nat.gcd u S)) ↔ c.Coprime u := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
      exact ⟨fun h => h.1, fun h => ⟨h, h.coprime_dvd_right (Nat.gcd_dvd_left u S)⟩⟩
    simp only [fibreSet, hyperbola, mem_filter, mem_univ, true_and]
    rw [← filter_filter]
    by_cases hc : (u : ZMod (u * Nat.gcd u S)) * (c : ZMod (u * Nat.gcd u S)) =
        u * ((g₀ 0 1).val : ZMod (u * Nat.gcd u S))
    · rw [filter_true_of_mem fun _ _ => hc, card_filter_mul_eq ha]
      simp only [hunit, hP.1 hc, and_true]
    · rw [filter_false_of_mem fun _ _ => hc, card_empty]
      rw [ite_eq_right_iff.2 fun h => absurd (hP.2 h.2) hc]
  simp only [hcol]
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext c
  have hcrt : ∀ a b : ℕ, a ≡ b [MOD S] ↔ a ≡ b [MOD Nat.gcd u S] ∧ a ≡ b [MOD S₂] :=
    fun a b => by rw [Nat.modEq_and_modEq_iff_modEq_mul hcop, hS₁₂]
  rw [mem_filter, mem_filter, mem_prog hS₂ (Nat.mod_lt _ hS₂), mem_Ico_ceil, hcrt]
  change (c ≡ (g₀ 0 1).val [MOD S₂] ∧ _) ∧ _ ↔ _
  tauto
theorem coprime_entry_gcd {S u: ℕ} [NeZero S] {g₀: Matrix (Fin 2) (Fin 2) (ZMod S)}
    (hg : g₀.det = 1) (hu₀ : (u : ZMod S) = g₀ 0 0) : (g₀ 0 1).val.Coprime (Nat.gcd u S) := by
  have hS₁S : Nat.gcd u S ∣ S := Nat.gcd_dvd_right u S
  have h₀ : (g₀ 0 0).val ≡ 0 [MOD Nat.gcd u S] :=
    (((natCast_eq_iff_modEq _ _).1 hu₀).of_dvd hS₁S).symm.trans
      (Nat.modEq_zero_iff_dvd.2 (Nat.gcd_dvd_left u S))
  have hcv : (g₀ 0 1).val * (g₀ 1 0).val + 1 ≡ 0 [MOD Nat.gcd u S] := by
    have := ((det_modEq hg).of_dvd hS₁S).symm.trans (h₀.mul_right _)
    rwa [zero_mul] at this
  refine Nat.coprime_comm.1 (Nat.eq_one_of_dvd_one ?_)
  have h₁ : Nat.gcd (Nat.gcd u S) (g₀ 0 1).val ∣ (g₀ 0 1).val * (g₀ 1 0).val + 1 :=
    (Nat.gcd_dvd_left _ _).trans (Nat.modEq_zero_iff_dvd.1 hcv)
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).mul_right _)).1 h₁
theorem rpow_mul_card_divisors_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * m.divisors.card * (2 + Real.log m) ^ 2 ≤
        K * (m : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨D, hD⟩ := card_divisors_le_rpow (ε := 1 / 100) (by norm_num)
  have hD0 : 0 ≤ D := by
    have := hD 1 le_rfl
    simp only [Nat.divisors_one, card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
    linarith
  refine ⟨D * 102 ^ 2, by positivity, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set e := (m : ℝ) ^ (1 / 100 : ℝ)
  have he1 : 1 ≤ e := Real.one_le_rpow hm1 (by norm_num)
  have hlog : 2 + Real.log m ≤ 102 * e := by
    have := Real.log_le_rpow_div hm0.le (ε := 1 / 100) (by norm_num)
    have h' : (m : ℝ) ^ (1 / 100 : ℝ) / (1 / 100) = 100 * e := by simp only [e]; ring
    rw [h'] at this
    linarith
  have hlog0 : 0 ≤ 2 + Real.log m := by linarith [Real.log_nonneg hm1]
  calc (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * m.divisors.card * (2 + Real.log m) ^ 2
      ≤ (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * (D * e) * (102 * e) ^ 2 := by
        gcongr
        exact hD m hm
    _ = D * 102 ^ 2 * ((m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * e * e * e) := by ring
    _ = D * 102 ^ 2 * (m : ℝ) ^ (79 / 100 : ℝ) := by
        simp only [e, ← Real.rpow_add hm0]
        norm_num
    _ ≤ D * 102 ^ 2 * (m : ℝ) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
          (by positivity)
theorem abs_fibreCount_sub_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : ℕ) [NeZero S], Squarefree S →
      ∀ g₀ : Matrix (Fin 2) (Fin 2) (ZMod S), g₀.det = 1 →
      ∀ u : ℕ, 0 < u → (u : ZMod S) = g₀ 0 0 →
      ∀ α β a₃ b₃ : ℝ, 0 ≤ α → α ≤ β → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        |(fibreCount S g₀ α β a₃ b₃ u : ℝ) - (β - α) * (b₃ - a₃) * eulerFactor S u / S ^ 2| ≤
          K * ((u * S : ℝ) ^ (4 / 5 : ℝ) + (β - α + 1) * u.divisors.card / u +
            u.divisors.card) := by
  obtain ⟨C, hC0, hC⟩ := norm_pairSum_hyperbola_le
  obtain ⟨K₁, hK₁0, hK₁⟩ := rpow_mul_card_divisors_le
  refine ⟨C * K₁ + 1, by positivity, fun S _ hS g₀ hg u hu hu₀ α β a₃ b₃ hα hαβ ha₃ hab₃ hb₃ =>
    ?_⟩
  obtain ⟨hS₁₂, hcop, huS₂⟩ := gcd_facts hS u
  have hS₁ : 0 < Nat.gcd u S := Nat.gcd_pos_of_pos_left S hu
  have : NeZero (u * Nat.gcd u S) := ⟨(Nat.mul_pos hu hS₁).ne'⟩
  set S₁ := Nat.gcd u S
  set S₂ := S / S₁
  set m := u * S₁
  set r := (g₀ 0 1).val % S₂
  set r' := (g₀ 1 0).val % S₂
  have hS₂ : 0 < S₂ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos S) (Nat.gcd_dvd_right u S)) hS₁
  have hu' : (0 : ℝ) < u := Nat.cast_pos.2 hu
  have hm : (u : ℝ) ≤ m := by
    simp only [m]; push_cast; nlinarith [(show (1 : ℝ) ≤ S₁ by exact_mod_cast hS₁)]
  have hq : IsUnit (S₂ : ZMod m) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.mul_right huS₂.symm hcop.symm)
  have hAu : #(prog (a₃ * u) (b₃ * u) S₂ r) ≤ u := by
    refine (card_le_card fun c hc => ?_).trans (card_range u).le
    obtain ⟨-, -, hc₃⟩ := (mem_prog hS₂ (Nat.mod_lt _ hS₂)).1 hc
    have : (c : ℝ) < u := by nlinarith
    exact mem_range.2 (by exact_mod_cast this)
  have hA : ⌈(b₃ * u - r) / S₂⌉₊ - ⌈(a₃ * u - r) / S₂⌉₊ ≤ m := by
    have : #(prog (a₃ * u) (b₃ * u) S₂ r) = ⌈(b₃ * u - r) / S₂⌉₊ - ⌈(a₃ * u - r) / S₂⌉₊ := by
      rw [prog, card_image_of_injective _ fun i j hij => by simpa [hS₂.ne'] using hij,
        Nat.card_Ico]
    rw [← this]
    exact hAu.trans (Nat.le_mul_of_pos_right u hS₁)
  have hX : ∀ h k : ZMod m, k ≠ 0 → ‖pairSum (fibreSet S u g₀) h k‖ ≤
      C * (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * Nat.gcd k.val m := fun h k _ =>
    hC m _ _ _ (isUnit_mul_sub_one _) h k
  have hbox : |(#{p ∈ prog (a₃ * u) (b₃ * u) S₂ r ×ˢ prog α β S₂ r' |
        ((p.1 : ZMod m), (p.2 : ZMod m)) ∈ fibreSet S u g₀} : ℝ) -
      (#(prog α β S₂ r') : ℝ) / m * #{p ∈ prog (a₃ * u) (b₃ * u) S₂ r ×ˢ (univ : Finset (ZMod m)) |
        ((p.1 : ZMod m), p.2) ∈ fibreSet S u g₀}| ≤
      C * (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * m.divisors.card * (2 + Real.log m) ^ 2 :=
    abs_card_filter_mem_prog_sub_le _ hq hq r r' _ _ _ _ hA (by positivity) hX
  rw [← fibreCount_eq_card hS hg hu hu₀ hb₃, card_fibreSet_column_eq hS g₀ hu] at hbox
  set X := (fibreCount S g₀ α β a₃ b₃ u : ℝ)
  set Bc := (#(prog α β S₂ r') : ℝ)
  set Mc := (#{c ∈ Ico ⌈a₃ * u⌉₊ ⌈b₃ * u⌉₊ | c ≡ (g₀ 0 1).val [MOD S] ∧ c.Coprime u} : ℝ)
  set E := eulerFactor S u
  set T := (u.divisors.card : ℝ)
  set Y := (b₃ * u - a₃ * u) / S * E
  set Z := (β - α) / S₂
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast NeZero.one_le
  have hS₂1 : (1 : ℝ) ≤ S₂ := by exact_mod_cast hS₂
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hbox' : |X - Bc / m * Mc| ≤ C * K₁ * (u * S : ℝ) ^ (4 / 5 : ℝ) := by
    refine hbox.trans ?_
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
    have hS₁S : (S₁ : ℝ) ≤ S := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos S) (Nat.gcd_dvd_right u S)
    have hmS : (m : ℝ) ≤ u * S := by
      simp only [m]; push_cast
      exact mul_le_mul_of_nonneg_left hS₁S hu'.le
    calc C * (m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * m.divisors.card * (2 + Real.log m) ^ 2
        = C * ((m : ℝ) ^ (3 / 4 + 1 / 100 : ℝ) * m.divisors.card * (2 + Real.log m) ^ 2) := by
          ring
      _ ≤ C * (K₁ * (m : ℝ) ^ (4 / 5 : ℝ)) := mul_le_mul_of_nonneg_left (hK₁ m hm1) hC0
      _ ≤ C * (K₁ * (u * S : ℝ) ^ (4 / 5 : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hB : |Bc - Z| ≤ 1 := abs_card_prog_sub_le hS₂ (Nat.mod_lt _ hS₂) hα hαβ
  have hM : |Mc - Y| ≤ T := abs_card_coprime_sub_le (by positivity) (by nlinarith)
    (NeZero.pos S) hu (coprime_entry_gcd hg hu₀)
  have hE : |E| ≤ T := abs_eulerFactor_le S u
  have hmain : (β - α) * (b₃ - a₃) * E / S ^ 2 = Z / m * Y := by
    have hS₁₂' : (S : ℝ) = S₁ * S₂ := by exact_mod_cast hS₁₂.symm
    have hS₁0 : (0 : ℝ) < S₁ := by exact_mod_cast hS₁
    simp only [Z, Y, m]
    rw [hS₁₂']
    push_cast
    field_simp
  have hsplit : X - Z / m * Y = (X - Bc / m * Mc) + Bc / m * (Mc - Y) + (Bc - Z) / m * Y := by
    ring
  have hBc : Bc ≤ β - α + 1 := by
    have h₁ : Z ≤ β - α := div_le_self (by linarith) hS₂1
    linarith [(abs_le.1 hB).2]
  have hm0 : (0 : ℝ) < m := hu'.trans_le hm
  have h₂ : |Bc / m * (Mc - Y)| ≤ (β - α + 1) * T / u := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Bc / m), mul_div_assoc]
    calc Bc / m * |Mc - Y| ≤ (β - α + 1) / u * T := by
          gcongr
      _ = (β - α + 1) * (T / u) := by ring
  have hY : |Y| ≤ u * T := by
    simp only [Y]
    rw [abs_mul, abs_div, abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ b₃ * u - a₃ * u),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ S)]
    calc (b₃ * u - a₃ * u) / S * |E| ≤ (u : ℝ) / 1 * T := by
          gcongr
          · nlinarith
      _ = u * T := by ring
  have h₃ : |(Bc - Z) / m * Y| ≤ T := by
    rw [abs_mul, abs_div, abs_of_pos hm0]
    calc |Bc - Z| / m * |Y| ≤ 1 / u * (u * T) := by gcongr
      _ = T := by field_simp
  rw [hmain, hsplit]
  have hrpow : 0 ≤ (u * S : ℝ) ^ (4 / 5 : ℝ) := by positivity
  have hterm : 0 ≤ (β - α + 1) * T / u := by
    have : 0 ≤ β - α + 1 := by linarith
    positivity
  calc |(X - Bc / m * Mc) + Bc / m * (Mc - Y) + (Bc - Z) / m * Y|
      ≤ |X - Bc / m * Mc| + |Bc / m * (Mc - Y)| + |(Bc - Z) / m * Y| := abs_add_three _ _ _
    _ ≤ C * K₁ * (u * S : ℝ) ^ (4 / 5 : ℝ) + (β - α + 1) * T / u + T := by
        linarith
    _ ≤ (C * K₁ + 1) * ((u * S : ℝ) ^ (4 / 5 : ℝ) + (β - α + 1) * T / u + T) := by
        nlinarith [mul_nonneg (mul_nonneg hC0 hK₁0) hterm, mul_nonneg (mul_nonneg hC0 hK₁0) hT0]
theorem mem_Icc_and_lt_iff {x y: ℝ} (hy: 0 ≤ y) (n: ℕ) :
    (n ∈ Icc ⌈x⌉₊ ⌊y⌋₊ ∧ (n : ℝ) < y) ↔ n ∈ Ico ⌈x⌉₊ ⌈y⌉₊ := by
  rw [mem_Icc, mem_Ico, Nat.le_floor_iff hy, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨h₁, -⟩, h₂⟩
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁, h₂.le⟩, h₂⟩
theorem rootCount_eq_sum_fibreCount {U V a₁ b₁ a₂ b₂ a₃ b₃: ℝ} (hU: 0 ≤ b₁ * U)
    (hV : 0 ≤ b₂ * V) (S : ℕ) (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S)) :
    rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ = ∑ u ∈ (Ico ⌈a₁ * U⌉₊ ⌈b₁ * U⌉₊ : Finset ℕ) with
      ((u : ℕ) : ZMod S) = g₀ 0 0, fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u := by
  have hbox : rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ =
      #{P ∈ Ico ⌈a₁ * U⌉₊ ⌈b₁ * U⌉₊ ×ˢ Ico ⌈a₂ * V⌉₊ ⌈b₂ * V⌉₊ | P.1.Coprime P.2 ∧
        a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃ ∧
        !![(P.1 : ZMod S), (rootC P.1 P.2 : ZMod S); (P.2 : ZMod S), (rootD P.1 P.2 : ZMod S)] =
          g₀} := by
    rw [rootCount]
    congr 1
    ext ⟨u, v⟩
    simp only [mem_filter, mem_product, ← mem_Icc_and_lt_iff hU, ← mem_Icc_and_lt_iff hV]
    tauto
  rw [hbox, card_filter, sum_product, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [fibreCount, card_filter]
  split_ifs with hu
  · rfl
  · refine sum_eq_zero fun v _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨-, -, -, hM⟩
    exact absurd ((matrix_eq_iff _ _ _ _ _).1 hM).1 hu
theorem rpow_le_self_of_one_le {x p: ℝ} (hx: 1 ≤ x) (hp: p ≤ 1): x ^ p ≤ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx hp
theorem three_add_log_le {U: ℝ} (hU: 1 ≤ U): 3 + Real.log (17 * U) ≤ 25 * U ^ (4 / 5: ℝ) := by
  have hw : 1 ≤ U ^ (4 / 5 : ℝ) := Real.one_le_rpow hU (by norm_num)
  have h := Real.log_le_rpow_div (x := 17 * U) (by positivity) (ε := 4 / 5) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h
  have h17 : (17 : ℝ) ^ (4 / 5 : ℝ) ≤ 17 := rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have : (17 : ℝ) ^ (4 / 5 : ℝ) * U ^ (4 / 5 : ℝ) / (4 / 5) ≤ 22 * U ^ (4 / 5 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  linarith
theorem abs_rootCount_sub_coprimeDensity_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V : ℝ, 2 ≤ U → U ≤ V → ∀ (S : ℕ) [NeZero S], Squarefree S →
      ∀ g₀ : Matrix (Fin 2) (Fin 2) (ZMod S), g₀.det = 1 → ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ,
      1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        |(rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
            U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * coprimeDensity S / S ^ 3| ≤
          C * U ^ (4 / 5 : ℝ) * V * S ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := abs_fibreCount_sub_le
  obtain ⟨D, hD⟩ := card_divisors_le_rpow (ε := 1 / 100) (by norm_num)
  have hD0 : 0 ≤ D := by
    have := hD 1 le_rfl
    simp only [Nat.divisors_one, card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
    linarith
  refine ⟨256 * K + 4096 * K * D + 256 * K * D + 400, by positivity, fun U V hU hUV S _ hS g₀ hg
    a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ => ?_⟩
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hb₁U16 : b₁ * U ≤ 16 * U := mul_le_mul_of_nonneg_right hb₁ hU0.le
  have ha₁U : U ≤ a₁ * U := le_mul_of_one_le_left hU0.le ha₁
  have hab₁U : a₁ * U ≤ b₁ * U := mul_le_mul_of_nonneg_right hab₁ hU0.le
  have hb₂V16 : b₂ * V ≤ 16 * V := mul_le_mul_of_nonneg_right hb₂ hV0
  have ha₂V : V ≤ a₂ * V := le_mul_of_one_le_left hV0 ha₂
  have hab₂V : a₂ * V ≤ b₂ * V := mul_le_mul_of_nonneg_right hab₂ hV0
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast NeZero.one_le
  set w := U ^ (4 / 5 : ℝ)
  set e := U ^ (1 / 100 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow hU1 (by norm_num)
  have hew : e ≤ w := Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
  have he1 : 1 ≤ e := Real.one_le_rpow hU1 (by norm_num)
  set Us := ({u ∈ (Ico ⌈a₁ * U⌉₊ ⌈b₁ * U⌉₊ : Finset ℕ) | ((u : ℕ) : ZMod S) = g₀ 0 0} :
    Finset ℕ)
  set m : ℕ → ℝ := fun u => (b₂ * V - a₂ * V) * (b₃ - a₃) * eulerFactor S u / S ^ 2
  set B := K * (16 * w * S + 256 * D * V * e / U + 16 * D * e)
  have hfib : ∀ u ∈ Us, |(fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℝ) - m u| ≤ B := by
    intro u hu
    obtain ⟨hu, hu₀⟩ := mem_filter.1 hu
    obtain ⟨hu₁, hu₂⟩ := mem_Ico_ceil.1 hu
    have hUu : U ≤ u := ha₁U.trans hu₁
    have hu16 : (u : ℝ) ≤ 16 * U := hu₂.le.trans hb₁U16
    have hu0 : 0 < u := by exact_mod_cast hU0.trans_le hUu
    have h := hK S hS g₀ hg u hu0 hu₀ (a₂ * V) (b₂ * V) a₃ b₃ (by linarith) hab₂V ha₃
      hab₃ hb₃
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have hτ : (u.divisors.card : ℝ) ≤ 16 * D * e := by
      refine (hD u hu0).trans ?_
      calc D * (u : ℝ) ^ (1 / 100 : ℝ) ≤ D * (16 * U) ^ (1 / 100 : ℝ) := by gcongr
        _ = D * ((16 : ℝ) ^ (1 / 100 : ℝ) * e) := by rw [Real.mul_rpow (by norm_num) hU0.le]
        _ ≤ D * (16 * e) := by
            gcongr
            exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
        _ = 16 * D * e := by ring
    have hτ0 : (0 : ℝ) ≤ u.divisors.card := Nat.cast_nonneg _
    have h₁ : (u * S : ℝ) ^ (4 / 5 : ℝ) ≤ 16 * w * S := by
      calc (u * S : ℝ) ^ (4 / 5 : ℝ) ≤ (16 * U * S) ^ (4 / 5 : ℝ) := by gcongr
        _ = (16 : ℝ) ^ (4 / 5 : ℝ) * w * (S : ℝ) ^ (4 / 5 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) hU0.le]
        _ ≤ 16 * w * S := by
            gcongr
            · exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
            · exact rpow_le_self_of_one_le hS1 (by norm_num)
    have h₂ : (b₂ * V - a₂ * V + 1) * u.divisors.card / u ≤ 256 * D * V * e / U := by
      have hlen : b₂ * V - a₂ * V + 1 ≤ 16 * V := by linarith
      calc (b₂ * V - a₂ * V + 1) * u.divisors.card / u ≤ 16 * V * (16 * D * e) / U := by
            gcongr
        _ = 256 * D * V * e / U := by ring
    linarith
  have hUs : Us = ({u ∈ (Ico ⌈a₁ * U⌉₊ ⌈b₁ * U⌉₊ : Finset ℕ) | u ≡ (g₀ 0 0).val [MOD S]} :
      Finset ℕ) := filter_congr fun u _ => natCast_eq_iff_modEq u _
  have hEul := abs_sum_eulerFactor_sub_le (α := a₁ * U) (β := b₁ * U) (by linarith)
    hab₁U (NeZero.pos S) (g₀ 0 0).val
  rw [← hUs] at hEul
  have hlog : 3 + Real.log (b₁ * U + 1) ≤ 25 * w := by
    refine le_trans ?_ (three_add_log_le hU1)
    have := Real.log_le_log (by linarith : 0 < b₁ * U + 1) (by linarith : b₁ * U + 1 ≤ 17 * U)
    linarith
  have hmsum : ∑ u ∈ Us, m u =
      (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 * ∑ u ∈ Us, eulerFactor S u := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by simp only [m]; ring
  have hmain : U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * coprimeDensity S / S ^ 3 =
      (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 * ((b₁ * U - a₁ * U) / S * coprimeDensity S) := by
    field_simp
  have hcoef0 : 0 ≤ (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 := by
    have : 0 ≤ b₂ * V - a₂ * V := by linarith
    have : 0 ≤ b₃ - a₃ := by linarith
    positivity
  have hcoef : (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 ≤ 15 * V := by
    have h₀ : 0 ≤ b₂ * V - a₂ * V := by linarith
    have h₁ : (b₂ * V - a₂ * V) * (b₃ - a₃) ≤ 15 * V * 1 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    rw [mul_one] at h₁
    exact (div_le_self (by positivity) (one_le_pow₀ hS1)).trans h₁
  have hcard : (#Us : ℝ) ≤ 16 * U := by
    have h₁ : (#Us : ℝ) ≤ ⌈b₁ * U⌉₊ - ⌈a₁ * U⌉₊ := by
      rw [← Nat.cast_sub (Nat.ceil_mono hab₁U), ← Nat.card_Ico]
      exact_mod_cast card_filter_le _ _
    have h₂ := Nat.ceil_lt_add_one (show 0 ≤ b₁ * U by linarith)
    have h₃ := Nat.le_ceil (a₁ * U)
    linarith
  have hb₁U : 0 ≤ b₁ * U := by linarith
  have hb₂V : 0 ≤ b₂ * V := by linarith
  rw [rootCount_eq_sum_fibreCount hb₁U hb₂V, hmain, Nat.cast_sum]
  have hsplit : ∑ u ∈ Us, ((fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℕ) : ℝ) -
      (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 * ((b₁ * U - a₁ * U) / S * coprimeDensity S) =
      ∑ u ∈ Us, ((fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℝ) - m u) +
        (b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 *
          (∑ u ∈ Us, eulerFactor S u - (b₁ * U - a₁ * U) / S * coprimeDensity S) := by
    rw [sum_sub_distrib, hmsum]
    ring
  rw [hsplit]
  have hE₁ : |∑ u ∈ Us, ((fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℝ) - m u)| ≤ 16 * U * B :=
    calc _ ≤ ∑ u ∈ Us, |(fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℝ) - m u| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Us, B := sum_le_sum hfib
      _ = #Us * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 16 * U * B := by
          have : 0 ≤ B := by positivity
          gcongr
  have hE₂ : |(b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 *
      (∑ u ∈ Us, eulerFactor S u - (b₁ * U - a₁ * U) / S * coprimeDensity S)| ≤
        15 * V * (25 * w) := by
    rw [abs_mul, abs_of_nonneg hcoef0]
    exact mul_le_mul hcoef (hEul.trans hlog) (abs_nonneg _) (by positivity)
  have hS2 : (S : ℝ) ≤ S ^ 2 := le_self_pow₀ hS1 two_ne_zero
  have hwV : 0 ≤ w * V := by positivity
  have hb₁ : 16 * U * B ≤ (256 * K + 4096 * K * D + 256 * K * D) * w * V * S ^ 2 := by
    have h₁ : 16 * U * B = K * (256 * U * w * S + 4096 * D * V * e + 256 * D * U * e) := by
      simp only [B]
      field_simp
      ring
    rw [h₁]
    have h₂ : U * w * S ≤ w * V * S ^ 2 := by
      calc U * w * S ≤ V * w * S ^ 2 := by gcongr
        _ = w * V * S ^ 2 := by ring
    have h₃ : V * e ≤ w * V * S ^ 2 := by
      calc V * e ≤ V * w * 1 := by rw [mul_one]; gcongr
        _ ≤ V * w * S ^ 2 := by gcongr; exact one_le_pow₀ hS1
        _ = w * V * S ^ 2 := by ring
    have h₄ : U * e ≤ w * V * S ^ 2 := by
      calc U * e ≤ V * w * 1 := by rw [mul_one]; gcongr
        _ ≤ V * w * S ^ 2 := by gcongr; exact one_le_pow₀ hS1
        _ = w * V * S ^ 2 := by ring
    have hKD : 0 ≤ K * D := mul_nonneg hK0 hD0
    have P₂ := mul_le_mul_of_nonneg_left h₂ hK0
    have P₃ := mul_le_mul_of_nonneg_left h₃ hKD
    have P₄ := mul_le_mul_of_nonneg_left h₄ hKD
    have e₁ : K * (256 * U * w * S + 4096 * D * V * e + 256 * D * U * e) =
        256 * (K * (U * w * S)) + 4096 * (K * D * (V * e)) + 256 * (K * D * (U * e)) := by ring
    have e₂ : (256 * K + 4096 * K * D + 256 * K * D) * w * V * S ^ 2 =
        256 * (K * (w * V * S ^ 2)) + 4096 * (K * D * (w * V * S ^ 2)) +
          256 * (K * D * (w * V * S ^ 2)) := by ring
    rw [e₁, e₂]
    linarith
  have hb₂ : 15 * V * (25 * w) ≤ 400 * w * V * S ^ 2 := by
    have : w * V ≤ w * V * S ^ 2 := le_mul_of_one_le_right hwV (one_le_pow₀ hS1)
    linarith
  calc _ ≤ |∑ u ∈ Us, ((fibreCount S g₀ (a₂ * V) (b₂ * V) a₃ b₃ u : ℝ) - m u)| +
        |(b₂ * V - a₂ * V) * (b₃ - a₃) / S ^ 2 *
          (∑ u ∈ Us, eulerFactor S u - (b₁ * U - a₁ * U) / S * coprimeDensity S)| :=
        abs_add_le _ _
    _ ≤ _ := by linarith
theorem det_root_matrix {S u v: ℕ} (hu: 0 < u) (huv: u.Coprime v) :
    (!![(u : ZMod S), (rootC u v : ZMod S); (v : ZMod S), (rootD u v : ZMod S)]).det = 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod S)) (mul_rootD hu huv)
  push_cast at h
  rw [Matrix.det_fin_two_of]
  linear_combination h
theorem sum_rootCount_eq {U V a₁ b₁ a₂ b₂ a₃ b₃: ℝ} (ha₁: 0 < a₁ * U) (S: ℕ) [NeZero S]
    (g₁ : Matrix (Fin 2) (Fin 2) (ZMod 1)) :
    ∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ = rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ 1 g₁ := by
  set box := Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊
  set M : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod S) := fun P =>
    !![(P.1 : ZMod S), (rootC P.1 P.2 : ZMod S); (P.2 : ZMod S), (rootD P.1 P.2 : ZMod S)]
  set f : ℕ × ℕ → Matrix.SpecialLinearGroup (Fin 2) (ZMod S) := fun P =>
    if h : (M P).det = 1 then ⟨M P, h⟩ else 1
  set Q : ℕ × ℕ → Prop := fun P => P.1.Coprime P.2 ∧ (P.1 : ℝ) < b₁ * U ∧ (P.2 : ℝ) < b₂ * V ∧
    a₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < b₃
  have hdet : ∀ P ∈ box, Q P → (M P).det = 1 := by
    intro P hP hQ
    have h₁ : ⌈a₁ * U⌉₊ ≤ P.1 := (mem_Icc.1 (mem_product.1 hP).1).1
    have h₂ : 0 < ⌈a₁ * U⌉₊ := Nat.ceil_pos.2 ha₁
    exact det_root_matrix (h₂.trans_le h₁) hQ.1
  have h₁ : rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ 1 g₁ = #{P ∈ box | Q P} := by
    rw [rootCount]
    congr 1
    refine filter_congr fun P _ => ?_
    simp only [Q, Subsingleton.elim _ g₁, and_true]
  rw [h₁, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun g₀ _ => ?_
  rw [rootCount, filter_filter]
  congr 1
  refine filter_congr fun P hP => ?_
  simp only [Q]
  constructor
  · rintro ⟨huv, h₁, h₂, h₃, h₄, hM⟩
    refine ⟨⟨huv, h₁, h₂, h₃, h₄⟩, ?_⟩
    have hd := hdet P hP ⟨huv, h₁, h₂, h₃, h₄⟩
    simp only [f, hd, ↓reduceDIte]
    exact Subtype.ext hM
  · rintro ⟨⟨huv, h₁, h₂, h₃, h₄⟩, hf⟩
    have hd := hdet P hP ⟨huv, h₁, h₂, h₃, h₄⟩
    simp only [f, hd, ↓reduceDIte] at hf
    exact ⟨huv, h₁, h₂, h₃, h₄, congrArg Subtype.val hf⟩
theorem eq_zero_of_abs_mul_le {a K: ℝ} (h: ∀ N: ℕ, 2 ≤ N → |a| * N ≤ K): a = 0 := by
  by_contra ha
  have ha' : 0 < |a| := abs_pos.2 ha
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (K / |a|))
  have h₁ := h N (by exact_mod_cast (le_max_left _ _).trans hN.le)
  have h₂ : K / |a| < N := (le_max_right _ _).trans_lt hN
  rw [div_lt_iff₀ ha'] at h₂
  linarith
theorem coprimeDensity_div_eq (S: ℕ) [NeZero S] (hS: Squarefree S) :
    coprimeDensity S / (S : ℝ) ^ 3 =
      primitiveDensity / Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) := by
  obtain ⟨C, hC0, hC⟩ := abs_rootCount_sub_coprimeDensity_le
  set n := (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast NeZero.one_le
  have hσ₁ : coprimeDensity 1 = primitiveDensity := by
    simp [coprimeDensity, densityTerm, primitiveDensity]
  have hzero : n * (coprimeDensity S / (S : ℝ) ^ 3) - coprimeDensity 1 = 0 := by
    refine eq_zero_of_abs_mul_le (K := C * (n * S ^ 2 + 1)) fun N hN => ?_
    set U := (N : ℝ) ^ 5
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hU2 : 2 ≤ U := by
      calc (2 : ℝ) ≤ N := hN2
        _ ≤ (N : ℝ) ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
    have hUw : U ^ (4 / 5 : ℝ) * U = (N : ℝ) ^ 9 := by
      simp only [U]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      ring
    have hcount := sum_rootCount_eq (U := U) (V := U) (a₁ := 1) (b₁ := 2) (a₂ := 1) (b₂ := 2)
      (a₃ := 0) (b₃ := 1) (by linarith) S (1 : Matrix (Fin 2) (Fin 2) (ZMod 1))
    have h₁ := hC U U hU2 le_rfl 1 squarefree_one 1 Matrix.det_one 1 2 1 2 0 1 le_rfl
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
    have hg : ∀ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        |(rootCount U U 1 2 1 2 0 1 S g₀ : ℝ) - U * U * coprimeDensity S / S ^ 3| ≤
          C * U ^ (4 / 5 : ℝ) * U * S ^ 2 := fun g₀ => by
      have := hC U U hU2 le_rfl S hS g₀ g₀.2 1 2 1 2 0 1 le_rfl (by norm_num) (by norm_num)
        le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
      norm_num at this ⊢
      exact this
    norm_num at h₁
    have hsum : |(∑ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
        (rootCount U U 1 2 1 2 0 1 S g₀ : ℝ)) - n * (U * U * coprimeDensity S / S ^ 3)| ≤
          n * (C * U ^ (4 / 5 : ℝ) * U * S ^ 2) := by
      have : n * (U * U * coprimeDensity S / S ^ 3) = ∑ _g₀ : Matrix.SpecialLinearGroup (Fin 2)
          (ZMod S), U * U * coprimeDensity S / S ^ 3 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [this, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun g₀ _ => hg g₀).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [← Nat.cast_sum, hcount] at hsum
    set a := n * (coprimeDensity S / (S : ℝ) ^ 3) - coprimeDensity 1
    set R := (rootCount U U 1 2 1 2 0 1 1 1 : ℝ)
    have hUU : U * U = (N : ℝ) ^ 9 * N := by simp only [U]; ring
    have hN0 : (0 : ℝ) < (N : ℝ) ^ 9 := by positivity
    have key : |a| * (U * U) ≤ C * (n * S ^ 2 + 1) * (U ^ (4 / 5 : ℝ) * U) := by
      have e : a * (U * U) = (R - U * U * coprimeDensity 1) -
          (R - n * (U * U * coprimeDensity S / S ^ 3)) := by
        simp only [a]
        ring
      rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ U * U), ← abs_mul, e]
      refine (abs_sub _ _).trans ?_
      have : C * (n * S ^ 2 + 1) * (U ^ (4 / 5 : ℝ) * U) =
          C * U ^ (4 / 5 : ℝ) * U + n * (C * U ^ (4 / 5 : ℝ) * U * S ^ 2) := by ring
      rw [this]
      exact add_le_add h₁ hsum
    rw [hUw, hUU] at key
    have : |a| * N * (N : ℝ) ^ 9 ≤ C * (n * S ^ 2 + 1) * (N : ℝ) ^ 9 := by
      calc |a| * N * (N : ℝ) ^ 9 = |a| * ((N : ℝ) ^ 9 * N) := by ring
        _ ≤ _ := key
    exact le_of_mul_le_mul_right this hN0
  have := hzero
  rw [hσ₁, sub_eq_zero] at this
  field_simp
  rw [← this]
  field_simp
theorem abs_rootCount_sub_le_of_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U V : ℝ, 2 ≤ U → U ≤ V → ∀ (S : ℕ) [NeZero S], Squarefree S →
      ∀ (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
      1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        |(rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
            primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
              Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S))| ≤
          C * U ^ (4 / 5 : ℝ) * V * S ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := abs_rootCount_sub_coprimeDensity_le
  refine ⟨C, hC0, fun U V hU hUV S _ hS g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃
    hb₃ => ?_⟩
  have h := hC U V hU hUV S hS g₀ g₀.2 a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
  have hmain : U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * coprimeDensity S / (S : ℝ) ^ 3 =
      primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
        Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) := by
    rw [mul_div_assoc, coprimeDensity_div_eq S hS]
    ring
  rwa [hmain] at h
theorem abs_primitiveDensity_le: |primitiveDensity| ≤ 2 := by
  have h := abs_coprimeDensity_sub_le 1 one_pos
  simp only [range_one, sum_singleton, densityTerm, Nat.cast_zero, ArithmeticFunction.map_zero,
    Int.cast_zero, zero_div, ite_self, sub_zero, Nat.cast_one, div_one] at h
  have hσ : coprimeDensity 1 = primitiveDensity := by
    simp [coprimeDensity, densityTerm, primitiveDensity]
  rwa [hσ] at h
theorem rootC_rootD_swap {u v: ℕ} (hu: 0 < u) (hv: 2 ≤ v) (huv: u.Coprime v) :
    rootD u v ≤ v ∧ rootC v u = v - rootD u v ∧ rootD v u = u - rootC u v := by
  have hud := mul_rootD hu huv
  have hc := rootC_lt hu v
  set c := rootC u v
  set d := rootD u v
  have hdv : d < v := by
    by_contra h
    push Not at h
    have h₁ : u * v ≤ u * d := Nat.mul_le_mul_left u h
    have h₂ : v * c ≤ v * (u - 1) := Nat.mul_le_mul_left v (by omega)
    have h₃ : v * (u - 1) + v = u * v := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hu, mul_comm]
    omega
  have hkey : (v - d) * u + 1 = v * (u - c) := by
    zify [hdv.le, hc.le]
    have : ((u * d : ℕ) : ℤ) = ((1 + v * c : ℕ) : ℤ) := by rw [hud]
    push_cast at this
    linear_combination -this
  obtain ⟨-, hroot⟩ := rootC_eq_of_dvd (Nat.sub_lt (by omega) (by
    by_contra h; push Not at h
    have : d = 0 := by omega
    rw [this, mul_zero] at hud; omega)) ⟨u - c, hkey⟩
  refine ⟨hdv.le, hroot, ?_⟩
  have h₁ := mul_rootD (by omega) huv.symm
  rw [hroot, mul_comm u, add_comm, hkey] at h₁
  exact Nat.eq_of_mul_eq_mul_left (by omega) h₁
def swapSL {S: ℕ} (g: Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod S) :=
  ⟨!![(g : Matrix (Fin 2) (Fin 2) (ZMod S)) 1 0, g 1 0 - g 1 1; g 0 0, g 0 0 - g 0 1], by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩
theorem matrix_swap_iff {S u v: ℕ} (hu: 0 < u) (hv: 2 ≤ v) (huv: u.Coprime v)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    !![(v : ZMod S), (rootC v u : ZMod S); (u : ZMod S), (rootD v u : ZMod S)] = swapSL g ↔
      !![(u : ZMod S), (rootC u v : ZMod S); (v : ZMod S), (rootD u v : ZMod S)] = g := by
  obtain ⟨hdv, hc', hd'⟩ := rootC_rootD_swap hu hv huv
  have hc : rootC u v ≤ u := (rootC_lt hu v).le
  rw [matrix_eq_iff, matrix_eq_iff, hc', hd', Nat.cast_sub hdv, Nat.cast_sub hc]
  simp only [swapSL, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₃, by linear_combination h₃ - h₄, h₁, by linear_combination h₁ - h₂⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₃, by rw [h₃, h₄], h₁, by rw [h₁, h₂]⟩
theorem rootC_swap_div {u v: ℕ} (hu: 0 < u) (hv: 2 ≤ v) (huv: u.Coprime v) :
    (rootC v u : ℝ) / v = 1 - (rootC u v : ℝ) / u - 1 / (u * v) := by
  obtain ⟨hdv, hc', -⟩ := rootC_rootD_swap hu hv huv
  have hud := congrArg (fun n : ℕ => (n : ℝ)) (mul_rootD hu huv)
  push_cast at hud
  have hu' : (0 : ℝ) < u := Nat.cast_pos.2 hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  rw [hc', Nat.cast_sub hdv]
  field_simp
  linear_combination (-1 : ℝ) * hud
theorem bounds_of_mem_box {U V a₁ b₁ a₂ b₂: ℝ} (hU: 0 < U) (hV: 2 ≤ V) (ha₁: 1 ≤ a₁)
    (ha₂ : 1 ≤ a₂) {P : ℕ × ℕ} (hP : P ∈ Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊) :
    U ≤ P.1 ∧ 0 < P.1 ∧ V ≤ P.2 ∧ 2 ≤ P.2 := by
  obtain ⟨h₁, h₂⟩ := mem_product.1 hP
  have hu : U ≤ P.1 := (le_mul_of_one_le_left hU.le ha₁).trans
    (Nat.ceil_le.1 (mem_Icc.1 h₁).1)
  have hv : V ≤ P.2 := (le_mul_of_one_le_left (by linarith) ha₂).trans
    (Nat.ceil_le.1 (mem_Icc.1 h₂).1)
  refine ⟨hu, by exact_mod_cast hU.trans_le hu, hv, by exact_mod_cast hV.trans hv⟩
theorem rootCount_le_swap {U V a₁ b₁ a₂ b₂ a₃ b₃: ℝ} (hU: 0 < U) (hV: 2 ≤ V) (ha₁: 1 ≤ a₁)
    (ha₂ : 1 ≤ a₂) (S : ℕ) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ ≤
      rootCount V U a₂ b₂ a₁ b₁ (max 0 (1 - b₃ - 1 / (U * V))) (1 - a₃) S (swapSL g₀) := by
  refine card_le_card_of_injOn Prod.swap (fun P hP => ?_) Prod.swap_injective.injOn
  obtain ⟨hP, huv, hu, hv, h₁, h₂, hM⟩ := mem_filter.1 hP
  obtain ⟨hUu, hu0, hVv, hv2⟩ := bounds_of_mem_box hU hV ha₁ ha₂ hP
  have hswap := rootC_swap_div hu0 hv2 huv
  have huv' : U * V ≤ P.1 * P.2 := mul_le_mul hUu hVv (by linarith) (Nat.cast_nonneg _)
  have hinv : 1 / ((P.1 : ℝ) * P.2) ≤ 1 / (U * V) :=
    one_div_le_one_div_of_le (by positivity) huv'
  have hinv0 : 0 < 1 / ((P.1 : ℝ) * P.2) := by
    have : (0 : ℝ) < P.2 := by exact_mod_cast (by omega : 0 < P.2)
    have : (0 : ℝ) < P.1 := by exact_mod_cast hu0
    positivity
  refine mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 hP).2, (mem_product.1 hP).1⟩, huv.symm, hv,
    hu, ?_, ?_, (matrix_swap_iff hu0 hv2 huv g₀).2 hM⟩
  · refine max_le (by positivity) ?_
    change 1 - b₃ - 1 / (U * V) ≤ (rootC P.2 P.1 : ℝ) / P.2
    rw [hswap]
    linarith
  · change (rootC P.2 P.1 : ℝ) / P.2 < 1 - a₃
    rw [hswap]
    linarith
theorem swap_le_rootCount {U V a₁ b₁ a₂ b₂ a₃ b₃: ℝ} (hU: 0 < U) (hV: 2 ≤ V)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (S : ℕ) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) :
    rootCount V U a₂ b₂ a₁ b₁ (1 - b₃) (max (1 - b₃) (1 - a₃ - 1 / (U * V))) S (swapSL g₀) ≤
      rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ := by
  refine card_le_card_of_injOn Prod.swap (fun P hP => ?_) Prod.swap_injective.injOn
  obtain ⟨hP, hvu, hv, hu, h₁, h₂, hM⟩ := mem_filter.1 hP
  have hP' : P.swap ∈ Icc ⌈a₁ * U⌉₊ ⌊b₁ * U⌋₊ ×ˢ Icc ⌈a₂ * V⌉₊ ⌊b₂ * V⌋₊ :=
    mem_product.2 ⟨(mem_product.1 hP).2, (mem_product.1 hP).1⟩
  obtain ⟨hUu, hu0, hVv, hv2⟩ := bounds_of_mem_box hU hV ha₁ ha₂ hP'
  have huv : P.2.Coprime P.1 := hvu.symm
  have hswap := rootC_swap_div hu0 hv2 huv
  simp only [Prod.fst_swap, Prod.snd_swap] at hUu hu0 hVv hv2 hswap
  have huv' : U * V ≤ P.2 * P.1 := mul_le_mul hUu hVv (by linarith) (Nat.cast_nonneg _)
  have hinv : 1 / ((P.2 : ℝ) * P.1) ≤ 1 / (U * V) :=
    one_div_le_one_div_of_le (by positivity) huv'
  have hinv0 : 0 < 1 / ((P.2 : ℝ) * P.1) := by
    have : (0 : ℝ) < P.1 := by exact_mod_cast (by omega : 0 < P.1)
    have : (0 : ℝ) < P.2 := by exact_mod_cast hu0
    positivity
  change 1 - b₃ ≤ (rootC P.1 P.2 : ℝ) / P.1 at h₁
  change (rootC P.1 P.2 : ℝ) / P.1 < max (1 - b₃) (1 - a₃ - 1 / (U * V)) at h₂
  rw [hswap] at h₁ h₂
  have h₂' : 1 - (rootC P.2 P.1 : ℝ) / P.2 - 1 / (P.2 * P.1) < 1 - a₃ - 1 / (U * V) := by
    rcases lt_max_iff.1 h₂ with h | h
    · linarith
    · exact h
  refine mem_filter.2 ⟨hP', huv, hu, hv, ?_, ?_, (matrix_swap_iff hu0 hv2 huv g₀).1 hM⟩
  · change a₃ ≤ (rootC P.2 P.1 : ℝ) / P.2
    linarith
  · change (rootC P.2 P.1 : ℝ) / P.2 < b₃
    linarith
theorem abs_main_sub_le {c₂ n U V Δ₁ Δ₂ x y: ℝ} (hc: |c₂| ≤ 2) (hn: 1 ≤ n) (hU: 0 < U)
    (hV : 0 < V) (h₁ : 0 ≤ Δ₁) (h₁' : Δ₁ ≤ 15) (h₂ : 0 ≤ Δ₂) (h₂' : Δ₂ ≤ 1)
    (hxy : |x - y| ≤ 1 / (U * V)) :
    |c₂ * V * U * Δ₂ * Δ₁ * x / n - c₂ * U * V * Δ₁ * Δ₂ * y / n| ≤ 30 := by
  have hUV : 0 < U * V := mul_pos hU hV
  have h₃ : |U * V * (x - y)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hUV]
    calc U * V * |x - y| ≤ U * V * (1 / (U * V)) := by gcongr
      _ = 1 := by field_simp
  rw [show c₂ * V * U * Δ₂ * Δ₁ * x / n - c₂ * U * V * Δ₁ * Δ₂ * y / n =
      c₂ * Δ₁ * Δ₂ * (U * V * (x - y)) / n by ring, abs_div, abs_of_pos (by linarith : 0 < n),
    abs_mul, abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
  calc |c₂| * Δ₁ * Δ₂ * |U * V * (x - y)| / n ≤ |c₂| * Δ₁ * Δ₂ * |U * V * (x - y)| :=
        div_le_self (by positivity) hn
    _ ≤ 2 * 15 * 1 * 1 := by gcongr
    _ = 30 := by norm_num
theorem rpow_four_fifths {x: ℝ} (hx: 0 < x): x ^ (4 / 5: ℝ) = x * x ^ (-(1 / 5: ℝ)) := by
  rw [← Real.rpow_one_add' hx.le (by norm_num)]
  norm_num
end RootResidue
theorem abs_rootCount_sub_le: ∃ C₀: ℝ, ∀ (U V: ℝ), 2 ≤ U → 2 ≤ V →
    ∀ (S : ℕ) [NeZero S], Squarefree S →
    ∀ (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
      1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 2 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
      |(rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) -
          primitiveDensity * U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
            Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S))| ≤
        C₀ * U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := RootResidue.abs_rootCount_sub_le_of_le
  refine ⟨C + 30, fun U V hU hV S _ hS g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃
    hab₃ hb₃ => ?_⟩
  set n := (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)
  have hn : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  rcases le_total U V with hUV | hVU
  ·
    have h := hC U V hU hUV S hS g₀ a₁ b₁ a₂ b₂ a₃ b₃ ha₁ hab₁ hb₁ ha₂ hab₂ (by linarith) ha₃
      hab₃ hb₃
    rw [min_eq_left hUV]
    refine h.trans (le_of_eq_of_le (by rw [RootResidue.rpow_four_fifths hU0]) ?_)
    have : 0 ≤ U * V * (S : ℝ) ^ 2 * U ^ (-(1 / 5 : ℝ)) := by positivity
    nlinarith
  ·
    set δ := 1 / (U * V)
    have hδ : 0 < δ := by positivity
    have hout := hC V U hV hVU S hS (RootResidue.swapSL g₀) a₂ b₂ a₁ b₁ (max 0 (1 - b₃ - δ))
      (1 - a₃) ha₂ hab₂ (by linarith) ha₁ hab₁ hb₁ (le_max_left _ _)
      (max_le (by linarith) (by linarith)) (by linarith)
    have hin := hC V U hV hVU S hS (RootResidue.swapSL g₀) a₂ b₂ a₁ b₁ (1 - b₃)
      (max (1 - b₃) (1 - a₃ - δ)) ha₂ hab₂ (by linarith) ha₁ hab₁ hb₁ (by linarith)
      (le_max_left _ _) (max_le (by linarith) (by linarith))
    have hle := RootResidue.rootCount_le_swap (a₃ := a₃) (b₃ := b₃) (b₁ := b₁) (b₂ := b₂) hU0 hV
      ha₁ ha₂ S g₀
    have hge := RootResidue.swap_le_rootCount (a₃ := a₃) (b₃ := b₃) (b₁ := b₁) (b₂ := b₂) hU0 hV
      ha₁ ha₂ S g₀
    have hJout : |((1 - a₃) - max 0 (1 - b₃ - δ)) - (b₃ - a₃)| ≤ δ := by
      rcases le_total 0 (1 - b₃ - δ) with h | h
      · rw [max_eq_right h, abs_le]; constructor <;> linarith
      · rw [max_eq_left h, abs_le]; constructor <;> linarith
    have hJin : |(max (1 - b₃) (1 - a₃ - δ) - (1 - b₃)) - (b₃ - a₃)| ≤ δ := by
      rcases le_total (1 - b₃) (1 - a₃ - δ) with h | h
      · rw [max_eq_right h, abs_le]; constructor <;> linarith
      · rw [max_eq_left h, abs_le]; constructor <;> linarith
    have hmout := RootResidue.abs_main_sub_le RootResidue.abs_primitiveDensity_le hn hU0 hV0
      (by linarith : 0 ≤ b₁ - a₁) (by linarith) (by linarith : 0 ≤ b₂ - a₂) (by linarith) hJout
    have hmin := RootResidue.abs_main_sub_le RootResidue.abs_primitiveDensity_le hn hU0 hV0
      (by linarith : 0 ≤ b₁ - a₁) (by linarith) (by linarith : 0 ≤ b₂ - a₂) (by linarith) hJin
    have hle' : (rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ : ℝ) ≤
        rootCount V U a₂ b₂ a₁ b₁ (max 0 (1 - b₃ - δ)) (1 - a₃) S (RootResidue.swapSL g₀) := by
      exact_mod_cast hle
    have hge' : (rootCount V U a₂ b₂ a₁ b₁ (1 - b₃) (max (1 - b₃) (1 - a₃ - δ)) S
        (RootResidue.swapSL g₀) : ℝ) ≤ rootCount U V a₁ b₁ a₂ b₂ a₃ b₃ S g₀ := by
      exact_mod_cast hge
    rw [min_eq_right hVU]
    have hE : C * V ^ (4 / 5 : ℝ) * U * (S : ℝ) ^ 2 + 30 ≤
        (C + 30) * U * V * (S : ℝ) ^ 2 * V ^ (-(1 / 5 : ℝ)) := by
      have hw : 1 ≤ V ^ (4 / 5 : ℝ) * U := by
        have : 1 ≤ V ^ (4 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      have e : (C + 30) * U * V * (S : ℝ) ^ 2 * V ^ (-(1 / 5 : ℝ)) =
          (C + 30) * (V ^ (4 / 5 : ℝ) * U) * (S : ℝ) ^ 2 := by
        rw [RootResidue.rpow_four_fifths hV0]; ring
      rw [e]
      have : 0 ≤ C * (V ^ (4 / 5 : ℝ) * U) * (S : ℝ) ^ 2 := by positivity
      nlinarith
    rw [abs_le] at hout hin hmout hmin ⊢
    constructor <;> nlinarith
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
open scoped Matrix
variable {ι: Type*} [Fintype ι]
noncomputable def sqNorm (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2
theorem sqNorm_nonneg (v: ι → ℂ): 0 ≤ sqNorm v :=
  sum_nonneg fun _ _ => sq_nonneg _
theorem star_dotProduct_self (v: ι → ℂ): star v ⬝ᵥ v = (sqNorm v: ℂ) := by
  simp only [dotProduct, sqNorm, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun i _ => Complex.conj_mul' (v i)
theorem norm_star_dotProduct_sq_le (u v: ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ sqNorm u * sqNorm v := by
  have h : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
theorem star_dotProduct_mulVec (M: Matrix ι ι ℂ) (u v: ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
theorem sqNorm_sum_smul_le {κ: Type*} (T: Finset κ) (c: κ → ℂ) (v: κ → ι → ℂ) :
    sqNorm (∑ P ∈ T, c P • v P) ≤ (∑ P ∈ T, ‖c P‖ ^ 2) * ∑ P ∈ T, sqNorm (v P) := by
  unfold sqNorm
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : ‖(∑ P ∈ T, c P • v P) i‖ ≤ ∑ P ∈ T, ‖c P‖ * ‖v P i‖ := by
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun P _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
noncomputable def halfPow [DecidableEq ι] (A : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k + 1 => (if Even k then Aᴴ else A) * halfPow A k
variable [DecidableEq ι]
theorem halfPow_add_two (A: Matrix ι ι ℂ) (k: ℕ) :
    halfPow A (k + 2) = (if Even k then Aᴴ else A)ᴴ * halfPow A (k + 1) := by
  rw [halfPow]
  congr 1
  by_cases hk : Even k
  · rw [ite_eq_right_iff.2 fun h => absurd h (Nat.even_add_one.not.2 (not_not.2 hk)),
      ite_eq_left_iff.2 fun h => absurd hk h, Matrix.conjTranspose_conjTranspose]
  · rw [ite_eq_left_iff.2 fun h => absurd (Nat.even_add_one.2 hk) h,
      ite_eq_right_iff.2 fun h => absurd h hk]
theorem halfPow_two_mul (A: Matrix ι ι ℂ) (r: ℕ) :
    halfPow A (2 * r) = (A * Aᴴ) ^ r ∧ halfPow A (2 * r + 1) = Aᴴ * (A * Aᴴ) ^ r := by
  induction r with
  | zero => simp [halfPow]
  | succ r ih =>
    have h₁ : halfPow A (2 * (r + 1)) = (A * Aᴴ) ^ (r + 1) := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, halfPow, ih.2,
        ite_eq_right_iff.2 fun h => absurd h (by simp [parity_simps]),
        pow_succ', Matrix.mul_assoc]
    refine ⟨h₁, ?_⟩
    rw [halfPow, h₁, ite_eq_left_iff.2 fun h => absurd (by simp [parity_simps]) h]
theorem conjTranspose_halfPow_mul_halfPow (A: Matrix ι ι ℂ) (R: ℕ) :
    (halfPow A R)ᴴ * halfPow A R = (A * Aᴴ) ^ R := by
  have hB : (A * Aᴴ)ᴴ = A * Aᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' R
  · rw [(halfPow_two_mul A r).1, Matrix.conjTranspose_pow, hB, ← pow_add, two_mul]
  · rw [(halfPow_two_mul A r).2, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hB,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc A,
      ← pow_succ', ← pow_add]
    ring_nf
theorem pow_le_of_logConvex {m: ℕ → ℝ} (hm: ∀ k, 0 ≤ m k)
    (hlog : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2)) (R : ℕ) :
    m 1 ^ (R + 1) ≤ m 0 ^ R * m (R + 1) := by
  have hratio : ∀ k, m 1 * m (k + 1) ≤ m 0 * m (k + 2) := by
    intro k
    induction k with
    | zero => simpa [sq] using hlog 0
    | succ k ih =>
      rcases (hm (k + 2)).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact mul_nonneg (hm 0) (hm _)
      · have h₁ := hlog (k + 1)
        have h₂ := mul_le_mul_of_nonneg_right ih (hm (k + 3))
        refine le_of_mul_le_mul_right ?_ h
        nlinarith [hm 1]
  induction R with
  | zero => simp
  | succ R ih =>
    calc m 1 ^ (R + 2) = m 1 ^ (R + 1) * m 1 := pow_succ _ _
      _ ≤ m 0 ^ R * m (R + 1) * m 1 := mul_le_mul_of_nonneg_right ih (hm 1)
      _ = m 0 ^ R * (m 1 * m (R + 1)) := by ring
      _ ≤ m 0 ^ R * (m 0 * m (R + 2)) :=
          mul_le_mul_of_nonneg_left (hratio R) (pow_nonneg (hm 0) _)
      _ = m 0 ^ (R + 1) * m (R + 2) := by ring
theorem sum_sqNorm_pow_le {κ: Type*} (A: Matrix ι ι ℂ) (T: Finset κ) (v: κ → ι → ℂ)
    (R : ℕ) :
    (∑ c ∈ T, sqNorm (Aᴴ *ᵥ v c)) ^ (R + 1) ≤
      (∑ c ∈ T, sqNorm (v c)) ^ R * ∑ c ∈ T, sqNorm (halfPow A (R + 1) *ᵥ v c) := by
  set m : ℕ → ℝ := fun k => ∑ c ∈ T, sqNorm (halfPow A k *ᵥ v c) with hm
  have hm0 : ∀ k, 0 ≤ m k := fun k => sum_nonneg fun c _ => sqNorm_nonneg _
  have hlog : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2) := by
    intro k
    set M := if Even k then Aᴴ else A
    have hterm : ∀ c, sqNorm (halfPow A (k + 1) *ᵥ v c) ≤
        √(sqNorm (halfPow A k *ᵥ v c)) * √(sqNorm (halfPow A (k + 2) *ᵥ v c)) := by
      intro c
      rw [← Real.sqrt_mul (sqNorm_nonneg _)]
      refine Real.le_sqrt_of_sq_le ?_
      have heq : star (halfPow A k *ᵥ v c) ⬝ᵥ (halfPow A (k + 2) *ᵥ v c) =
          (sqNorm (halfPow A (k + 1) *ᵥ v c) : ℂ) := by
        rw [halfPow_add_two, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec,
          Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, ← halfPow,
          star_dotProduct_self]
      have := norm_star_dotProduct_sq_le (halfPow A k *ᵥ v c) (halfPow A (k + 2) *ᵥ v c)
      rwa [heq, Complex.norm_real, Real.norm_of_nonneg (sqNorm_nonneg _)] at this
    have hsum : m (k + 1) ≤ √(m k) * √(m (k + 2)) :=
      (sum_le_sum fun c _ => hterm c).trans
        (Real.sum_sqrt_mul_sqrt_le T (fun c => sqNorm_nonneg _) fun c => sqNorm_nonneg _)
    calc m (k + 1) ^ 2 ≤ (√(m k) * √(m (k + 2))) ^ 2 :=
          pow_le_pow_left₀ (hm0 _) hsum 2
      _ = m k * m (k + 2) := by
          rw [mul_pow, Real.sq_sqrt (hm0 _), Real.sq_sqrt (hm0 _)]
  have h := pow_le_of_logConvex hm0 hlog R
  have h0 : m 0 = ∑ c ∈ T, sqNorm (v c) := by simp [hm, halfPow]
  have h1 : m 1 = ∑ c ∈ T, sqNorm (Aᴴ *ᵥ v c) := by simp [hm, halfPow]
  rwa [h0, h1] at h
variable {β: Type*} [DecidableEq β]
omit [DecidableEq ι] in
theorem sum_ite_conjTranspose_mul (W: Matrix ι ι ℂ) (π: ι → β) :
    ∑ s, ∑ s', (if π s = π s' then (Wᴴ * W) s s' else 0) =
      ((∑ P ∈ univ.image π, sqNorm (W *ᵥ fun s => if π s = P then 1 else 0) : ℝ) : ℂ) := by
  have key : ∀ P, (sqNorm (W *ᵥ fun s => if π s = P then 1 else 0) : ℂ) =
      ∑ s, ∑ s', if π s = P then (if π s' = P then (Wᴴ * W) s s' else 0) else 0 := by
    intro P
    have h := star_dotProduct_mulVec Wᴴ (fun s => if π s = P then 1 else 0)
      (W *ᵥ fun s => if π s = P then 1 else 0)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec] at h
    rw [← star_dotProduct_self, ← h]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    split_ifs <;> simp
  push_cast
  simp_rw [key]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s' _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_image_of_mem π (mem_univ s))]
  by_cases h : π s = π s'
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]
theorem norm_pow_le_of_cells (A: Matrix ι ι ℂ) (π: ι → β) (cell: β → ℤ) (f: ι → ℂ)
    {w N : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (R : ℕ)
    (hA : ∀ s s', A s s' ≠ 0 → |cell (π s) - cell (π s')| ≤ w)
    (hf : ∀ s s', π s = π s' → f s = f s')
    (hN : ∀ j, ((univ.image π).filter fun P => cell P = j).card ≤ N)
    (hfσ : ∀ s, ‖f s‖ ^ 2 ≤ σ) :
    ‖star f ⬝ᵥ (A *ᵥ f)‖ ^ (2 * (R + 1)) ≤
      (2 * w + 1) ^ (R + 1) * sqNorm f ^ (2 * R + 1) * (N * σ) *
        ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
  set Js := univ.image fun s => cell (π s) with hJs
  set Ps := univ.image π with hPs
  set fj : ℤ → ι → ℂ := fun j s => if cell (π s) = j then f s else 0 with hfj
  set gj : ℤ → ι → ℂ := fun j s => if |cell (π s) - j| ≤ w then f s else 0 with hgj
  set W := halfPow A (R + 1) with hW
  set u : β → ι → ℂ := fun P s => if π s = P then 1 else 0 with hu
  have hsplit : star f ⬝ᵥ (A *ᵥ f) = ∑ j ∈ Js, star (fj j) ⬝ᵥ (A *ᵥ gj j) := by
    have hloc : ∀ s, (A *ᵥ gj (cell (π s))) s = (A *ᵥ f) s := by
      intro s
      simp only [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun s' _ => ?_
      by_cases h : A s s' = 0
      · rw [h, zero_mul, zero_mul]
      · have h' : |cell (π s') - cell (π s)| ≤ w := by
          rw [abs_sub_comm]
          exact hA s s' h
        simp only [hgj]
        rw [ite_eq_left h']
    simp only [dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [hfj, Pi.star_apply, apply_ite star, star_zero, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ s)), hloc]
  have hcs : ‖star f ⬝ᵥ (A *ᵥ f)‖ ^ 2 ≤
      (∑ j ∈ Js, sqNorm (Aᴴ *ᵥ fj j)) * ∑ j ∈ Js, sqNorm (gj j) := by
    have h₁ : ∀ j, ‖star (fj j) ⬝ᵥ (A *ᵥ gj j)‖ ≤
        √(sqNorm (Aᴴ *ᵥ fj j)) * √(sqNorm (gj j)) := by
      intro j
      rw [star_dotProduct_mulVec, ← Real.sqrt_mul (sqNorm_nonneg _)]
      exact Real.le_sqrt_of_sq_le (norm_star_dotProduct_sq_le _ _)
    have h₂ := (norm_sum_le _ _).trans ((sum_le_sum fun j _ => h₁ j).trans
      (Real.sum_sqrt_mul_sqrt_le Js (fun j => sqNorm_nonneg _) fun j => sqNorm_nonneg _))
    rw [hsplit]
    calc _ ≤ (√(∑ j ∈ Js, sqNorm (Aᴴ *ᵥ fj j)) * √(∑ j ∈ Js, sqNorm (gj j))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sqNorm_nonneg _),
            Real.sq_sqrt (sum_nonneg fun _ _ => sqNorm_nonneg _)]
  have hoverlap : ∑ j ∈ Js, sqNorm (gj j) ≤ (2 * w + 1) * sqNorm f := by
    simp only [sqNorm, hgj]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    simp_rw [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : Js.filter (fun j => |cell (π s) - j| ≤ w) ⊆
        Icc (cell (π s) - w) (cell (π s) + w) := by
      intro j hj
      have := abs_le.1 (mem_filter.1 hj).2
      rw [mem_Icc]
      constructor <;> linarith
    have hcard := card_le_card hsub
    rw [Int.card_Icc, show cell (π s) + w + 1 - (cell (π s) - w) = ((2 * w + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast] at hcard
    exact_mod_cast hcard
  have hpart : ∑ j ∈ Js, sqNorm (fj j) = sqNorm f := by
    simp only [sqNorm, hfj]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ s))]
  set F : β → ℂ := fun P => if h : ∃ s, π s = P then f h.choose else 0 with hF
  have hFπ : ∀ s, F (π s) = f s := by
    intro s
    have h : ∃ s', π s' = π s := ⟨s, rfl⟩
    rw [hF]
    dsimp only
    rw [dite_eq_left h]
    exact hf _ _ h.choose_spec
  have hcomp : ∀ j, sqNorm (W *ᵥ fj j) ≤
      (N * σ) * ∑ P ∈ Ps.filter (fun P => cell P = j), sqNorm (W *ᵥ u P) := by
    intro j
    have hfj' : fj j = ∑ P ∈ Ps.filter (fun P => cell P = j), F P • u P := by
      funext s
      simp only [hfj, hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [sum_ite_eq]
      by_cases h : cell (π s) = j
      · rw [ite_eq_left h, ite_eq_left (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), h⟩),
          hFπ]
      · rw [ite_eq_right h, ite_eq_right
          (show π s ∉ Ps.filter (fun P => cell P = j) from fun hm => h (mem_filter.1 hm).2)]
    rw [hfj', Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    refine (sqNorm_sum_smul_le _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sqNorm_nonneg _))
    have hle : ∀ P ∈ Ps.filter (fun P => cell P = j), ‖F P‖ ^ 2 ≤ σ := by
      intro P hP
      obtain ⟨s, -, rfl⟩ := mem_image.1 (mem_filter.1 hP).1
      rw [hFπ]
      exact hfσ s
    calc _ ≤ (Ps.filter (fun P => cell P = j)).card • σ := sum_le_card_nsmul _ _ _ hle
      _ ≤ N * σ := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN j) hσ
  have hmom : ∑ j ∈ Js, ∑ P ∈ Ps.filter (fun P => cell P = j), sqNorm (W *ᵥ u P) =
      ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
    rw [sum_fiberwise_of_maps_to fun P hP => ?_, ← conjTranspose_halfPow_mul_halfPow,
      sum_ite_conjTranspose_mul, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ => sqNorm_nonneg _)]
    obtain ⟨s, -, rfl⟩ := mem_image.1 hP
    exact mem_image_of_mem _ (mem_univ s)
  have hhold := sum_sqNorm_pow_le A Js fj R
  rw [hpart] at hhold
  have hW' : ∑ j ∈ Js, sqNorm (W *ᵥ fj j) ≤ (N * σ) *
      ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
    rw [← hmom, mul_sum]
    exact sum_le_sum fun j _ => hcomp j
  have hNσ : 0 ≤ (N : ℝ) * σ := mul_nonneg (Nat.cast_nonneg _) hσ
  calc ‖star f ⬝ᵥ (A *ᵥ f)‖ ^ (2 * (R + 1))
      = (‖star f ⬝ᵥ (A *ᵥ f)‖ ^ 2) ^ (R + 1) := by rw [pow_mul]
    _ ≤ ((∑ j ∈ Js, sqNorm (Aᴴ *ᵥ fj j)) * ∑ j ∈ Js, sqNorm (gj j)) ^ (R + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs _
    _ = (∑ j ∈ Js, sqNorm (Aᴴ *ᵥ fj j)) ^ (R + 1) * (∑ j ∈ Js, sqNorm (gj j)) ^ (R + 1) :=
        mul_pow _ _ _
    _ ≤ (sqNorm f ^ R * ((N * σ) *
          ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖)) *
          ((2 * w + 1) * sqNorm f) ^ (R + 1) := by
        refine mul_le_mul (hhold.trans (mul_le_mul_of_nonneg_left hW'
          (pow_nonneg (sqNorm_nonneg _) _))) (pow_le_pow_left₀
            (sum_nonneg fun _ _ => sqNorm_nonneg _) hoverlap _)
          (pow_nonneg (sum_nonneg fun _ _ => sqNorm_nonneg _) _) ?_
        exact mul_nonneg (pow_nonneg (sqNorm_nonneg _) _)
          (mul_nonneg hNσ (norm_nonneg _))
    _ = _ := by
        rw [mul_pow, show 2 * R + 1 = R + (R + 1) by ring, pow_add]
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ} {x: ℝ} {d: Data K} {Y d₀: ℝ}
theorem state_props (s: State x d Y d₀) :
    s.1.1 ∈ positions d Y d₀ ∧ (∀ i h, s.1.2 i h ∈ band x (d.a i)) ∧
      (∀ i, Function.Injective (s.1.2 i)) ∧ ∀ i h, s.1.2 i h ∣ s.1.1.1 := by
  have hs : s.1 ∈ states x d Y d₀ := s.2
  unfold states lists at hs
  rw [mem_filter, mem_product, mem_filter, Fintype.mem_piFinset] at hs
  exact ⟨hs.1.1, fun i h => Fintype.mem_piFinset.1 (hs.1.2.1 i) h, hs.1.2.2, hs.2⟩
theorem label_injective {J: ℕ} {p: Lists K J}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hband : ∀ i h, p i h ∈ band x (d.a i)) (hinj : ∀ i, Function.Injective (p i)) :
    Function.Injective fun ih : Fin K × Fin (J + 1) => p ih.1 ih.2 := by
  rintro ⟨i, h⟩ ⟨i', h'⟩ heq
  simp only at heq
  have hi : i = i' := by
    by_contra hne
    exact disjoint_left.1 (hdisj i i' hne) (hband i h) (heq ▸ hband i' h')
  subst hi
  rw [hinj i heq]
theorem listProd_dvd_of_dvd {J: ℕ} {p: Lists K J} {n: ℕ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hband : ∀ i h, p i h ∈ band x (d.a i)) (hinj : ∀ i, Function.Injective (p i))
    (hdvd : ∀ i h, p i h ∣ n) : listProd p ∣ n := by
  have hg := label_injective hdisj hband hinj
  have himg : ∏ v ∈ univ.image fun ih : Fin K × Fin (J + 1) => p ih.1 ih.2, v =
      ∏ ih : Fin K × Fin (J + 1), p ih.1 ih.2 :=
    prod_image fun a _ b _ h => hg h
  unfold listProd
  rw [← Fintype.prod_prod_type' (fun i h => p i h), ← himg]
  refine prod_primes_dvd _ (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨⟨i, h⟩, -, rfl⟩ := mem_image.1 ha
    exact (TypeII.band_prime (hband i h)).prime
  · obtain ⟨⟨i, h⟩, -, rfl⟩ := mem_image.1 ha
    exact hdvd i h
theorem listProd_dvd (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (s : State x d Y d₀) : listProd s.1.2 ∣ s.1.1.1 := by
  obtain ⟨-, hband, hinj, hdvd⟩ := state_props s
  exact listProd_dvd_of_dvd hdisj hband hinj hdvd
theorem listProd_eq_of_alpha_ne_zero {C CX alo ahi g: ℝ} (hd: Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ p ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m)
    (hHm : 0 < d.Hm) {s s' : State x d Y d₀} (hpos : s.1.1 = s'.1.1)
    (hα : d.α (s.1.1.1 / listProd s.1.2) ≠ 0) : listProd s'.1.2 = listProd s.1.2 := by
  obtain ⟨-, hband, hinj, -⟩ := state_props s
  obtain ⟨-, hband', hinj', hdvd'⟩ := state_props s'
  set G := listProd s.1.2 with hG
  set m := s.1.1.1 / G
  obtain ⟨hm₁, -, hmr, -⟩ := hd.α_supp m hα
  have hm₀ : m ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hm₁
    linarith
  have hP : s.1.1.1 = G * m := (Nat.mul_div_cancel' (listProd_dvd hdisj s)).symm
  have hsub : ∀ i, univ.image (s'.1.2 i) ⊆ univ.image (s.1.2 i) := by
    intro i v hv
    obtain ⟨h, -, rfl⟩ := mem_image.1 hv
    have hpr := (TypeII.band_prime (hband' i h)).prime
    have hdvdG : s'.1.2 i h ∣ G := by
      have h₁ : s'.1.2 i h ∣ G * m := by rw [← hP, hpos]; exact hdvd' i h
      exact (hpr.dvd_or_dvd h₁).resolve_right (hrough i _ (hband' i h) m hm₀ hmr)
    obtain ⟨i', -, hi'⟩ := hpr.exists_mem_finset_dvd hdvdG
    obtain ⟨h', -, hh'⟩ := hpr.exists_mem_finset_dvd hi'
    have heq := (Nat.prime_dvd_prime_iff_eq (TypeII.band_prime (hband' i h))
      (TypeII.band_prime (hband i' h'))).1 hh'
    have hii : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hdisj i' i hne) (hband i' h') (heq ▸ hband' i h)
    subst hii
    exact mem_image.2 ⟨h', mem_univ _, heq.symm⟩
  have himage : ∀ i, univ.image (s'.1.2 i) = univ.image (s.1.2 i) := by
    intro i
    refine eq_of_subset_of_card_le (hsub i) ?_
    rw [card_image_of_injective _ (hinj i), card_image_of_injective _ (hinj' i)]
  unfold listProd
  refine prod_congr rfl fun i _ => ?_
  have h₁ : ∏ v ∈ univ.image (s'.1.2 i), v = ∏ h, s'.1.2 i h :=
    prod_image fun a _ b _ h => hinj' i h
  have h₂ : ∏ v ∈ univ.image (s.1.2 i), v = ∏ h, s.1.2 i h :=
    prod_image fun a _ b _ h => hinj i h
  rw [← h₁, ← h₂, himage i]
theorem endVec_eq_of_pos_eq {C CX alo ahi g: ℝ} (hd: Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hrough : ∀ i, ∀ p ∈ band x (d.a i), ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m)
    (hHm : 0 < d.Hm) {s s' : State x d Y d₀} (hpos : s.1.1 = s'.1.1) :
    endVec x d Y d₀ s = endVec x d Y d₀ s' := by
  unfold endVec
  by_cases hα : d.α (s.1.1.1 / listProd s.1.2) = 0
  · by_cases hα' : d.α (s'.1.1.1 / listProd s'.1.2) = 0
    · rw [hα, hα', star_zero, zero_mul, zero_mul]
    · rw [listProd_eq_of_alpha_ne_zero hd hdisj hrough hHm hpos.symm hα', hpos]
  · rw [listProd_eq_of_alpha_ne_zero hd hdisj hrough hHm hpos hα, hpos]
theorem norm_endVec_sq_le {C CX alo ahi g: ℝ} (hd: Admissible C CX alo ahi g x d)
    (hL : 0 < Real.log x) (s : State x d Y d₀) :
    ‖endVec x d Y d₀ s‖ ^ 2 ≤ Real.log x ^ (4 * C) := by
  have hα : ∀ m, ‖d.α m‖ ≤ Real.log x ^ C := by
    intro m
    by_cases h : d.α m = 0
    · rw [h, norm_zero]
      positivity
    · exact (hd.α_supp m h).2.2.2
  have hβ : ∀ n, ‖d.β n‖ ≤ Real.log x ^ C := by
    intro n
    by_cases h : d.β n = 0
    · rw [h, norm_zero]
      positivity
    · exact (hd.β_supp n h).2.2.2
  unfold endVec
  rw [norm_mul, norm_star]
  calc (‖d.α (s.1.1.1 / listProd s.1.2)‖ * ‖d.β s.1.1.2‖) ^ 2
      ≤ (Real.log x ^ C * Real.log x ^ C) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)) 2
    _ = Real.log x ^ (4 * C) := by
        rw [← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        congr 1
        push_cast
        ring
theorem bandMass_nonneg (x: ℝ) (d: Data K): 0 ≤ d.bandMass x :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
theorem stateMass_nonneg (x: ℝ) (d: Data K): 0 ≤ stateMass x d :=
  pow_nonneg (inv_nonneg.2 (bandMass_nonneg x d)) _
theorem stateMass_mul_sum_inv_listProd_le (x: ℝ) (d: Data K) :
    stateMass x d * ∑ p ∈ lists x d (padCount x), ((listProd p : ℕ) : ℝ)⁻¹ ≤ 1 := by
  set J := padCount x
  have hsum : ∑ p ∈ lists x d J, ((listProd p : ℕ) : ℝ)⁻¹ ≤ d.bandMass x ^ (J + 1) := by
    calc ∑ p ∈ lists x d J, ((listProd p : ℕ) : ℝ)⁻¹
        ≤ ∑ p ∈ Fintype.piFinset (fun i => Fintype.piFinset fun _ : Fin (J + 1) =>
            band x (d.a i)), ∏ i, ∏ h, ((p i h : ℕ) : ℝ)⁻¹ := by
          refine (sum_congr rfl fun p _ => ?_).trans_le
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity)
          unfold listProd
          push_cast
          simp_rw [prod_inv_distrib]
      _ = ∏ i, ∑ q ∈ Fintype.piFinset (fun _ : Fin (J + 1) => band x (d.a i)),
            ∏ h, ((q h : ℕ) : ℝ)⁻¹ :=
          (prod_univ_sum (fun i => Fintype.piFinset fun _ : Fin (J + 1) => band x (d.a i))
            fun _ q => ∏ h, ((q h : ℕ) : ℝ)⁻¹).symm
      _ = ∏ i, ∏ _h : Fin (J + 1), ∑ r ∈ band x (d.a i), ((r : ℕ) : ℝ)⁻¹ :=
          prod_congr rfl fun i _ =>
            (prod_univ_sum (fun _ : Fin (J + 1) => band x (d.a i))
              fun _ r => ((r : ℕ) : ℝ)⁻¹).symm
      _ = d.bandMass x ^ (J + 1) := by
          unfold Data.bandMass harmonicMass
          rw [← prod_pow]
          simp [one_div]
  calc stateMass x d * ∑ p ∈ lists x d J, ((listProd p : ℕ) : ℝ)⁻¹
      ≤ (d.bandMass x)⁻¹ ^ (J + 1) * d.bandMass x ^ (J + 1) :=
        mul_le_mul_of_nonneg_left hsum (stateMass_nonneg x d)
    _ = ((d.bandMass x)⁻¹ * d.bandMass x) ^ (J + 1) := (mul_pow _ _ _).symm
    _ ≤ 1 := by
        rcases eq_or_ne (d.bandMass x) 0 with h | h
        · rw [h, inv_zero, zero_mul, zero_pow (Nat.succ_ne_zero _)]
          exact zero_le_one
        · rw [inv_mul_cancel₀ h, one_pow]
theorem card_Icc_ceil_floor_le {a b: ℝ} (ha: 0 ≤ a) (hab: a ≤ b) :
    ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  have h := Nat.card_Icc ⌈a⌉₊ ⌊b⌋₊
  rcases (show (Icc ⌈a⌉₊ ⌊b⌋₊).card + ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 ∨ (Icc ⌈a⌉₊ ⌊b⌋₊).card = 0 by omega)
    with h₁ | h₁
  · have h₂ : ((Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) + ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 := by exact_mod_cast h₁
    linarith [Nat.le_ceil a, Nat.floor_le (ha.trans hab)]
  · rw [h₁, Nat.cast_zero]
    linarith
theorem stateMass_mul_sqNorm_endVec_le {C CX alo ahi g: ℝ}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hHm : 1 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hd₀Y : 0 < d₀ * Y) {σ : ℝ} (hσ : 0 ≤ σ)
    (hfσ : ∀ s, ‖endVec x d Y d₀ s‖ ^ 2 ≤ σ) :
    stateMass x d * sqNorm (endVec x d Y d₀) ≤ 64 * σ * (d₀ * Y * d.Hm * d.Hn) := by
  set U := d₀ * Y * d.Hm with hU
  have hU₀ : 0 < U := mul_pos hd₀Y (by linarith)
  set e : (ℕ × ℕ) × Lists K (padCount x) → ℝ :=
    fun s => if d.α (s.1.1 / listProd s.2) ≠ 0 then σ else 0 with he
  have he₀ : ∀ s, 0 ≤ e s := fun s => by
    simp only [he]
    split_ifs
    · exact hσ
    · exact le_rfl
  have h₁ : sqNorm (endVec x d Y d₀) ≤ ∑ s ∈ states x d Y d₀, e s := by
    unfold sqNorm
    rw [← sum_coe_sort (states x d Y d₀) e]
    refine sum_le_sum fun s _ => ?_
    by_cases hα : d.α (s.1.1.1 / listProd s.1.2) = 0
    · have h₀ : endVec x d Y d₀ s = 0 := by
        unfold endVec
        rw [hα, star_zero, zero_mul]
      rw [h₀, norm_zero, zero_pow two_ne_zero]
      exact he₀ _
    · simp only [he]
      rw [ite_eq_left hα]
      exact hfσ s
  have h₂ : ∀ p ∈ lists x d (padCount x), ∑ P ∈ positions d Y d₀,
      (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0) ≤
        64 * σ * (U * d.Hn) * ((listProd p : ℕ) : ℝ)⁻¹ := by
    intro p hp
    unfold lists at hp
    rw [mem_filter, Fintype.mem_piFinset] at hp
    have hband : ∀ i h, p i h ∈ band x (d.a i) := fun i h => Fintype.mem_piFinset.1 (hp.1 i) h
    set G := listProd p with hG
    have hG₀ : 0 < G := prod_pos fun i _ => prod_pos fun h _ =>
      (TypeII.band_prime (hband i h)).pos
    have hG₀' : (0 : ℝ) < G := Nat.cast_pos.2 hG₀
    set A₁ := (Icc ⌈U⌉₊ ⌊16 * U⌋₊).filter fun n => G ∣ n ∧ d.α (n / G) ≠ 0 with hA₁
    set A₂ := Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊ with hA₂
    have hcount : ∑ P ∈ positions d Y d₀, (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0) ≤
        σ * ((A₁.card : ℝ) * A₂.card) := by
      calc ∑ P ∈ positions d Y d₀, (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0)
          ≤ ∑ P ∈ positions d Y d₀, (if P ∈ A₁ ×ˢ A₂ then σ else 0) := by
            refine sum_le_sum fun P hP => ?_
            unfold positions at hP
            rw [mem_filter, mem_product] at hP
            by_cases hQ : ∀ i h, p i h ∣ P.1
            · rw [ite_eq_left hQ]
              simp only [he]
              by_cases hα : d.α (P.1 / G) = 0
              · rw [ite_eq_right (not_not.2 hα)]
                split_ifs
                · exact hσ
                · exact le_rfl
              · rw [ite_eq_left hα, ite_eq_left]
                rw [mem_product, hA₁, mem_filter]
                exact ⟨⟨hP.1.1, listProd_dvd_of_dvd hdisj hband hp.2 hQ, hα⟩, hP.1.2⟩
            · rw [ite_eq_right hQ]
              split_ifs
              · exact hσ
              · exact le_rfl
        _ = σ * ((positions d Y d₀ ∩ A₁ ×ˢ A₂).card : ℝ) := by
            rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ σ * ((A₁.card : ℝ) * A₂.card) := by
            refine mul_le_mul_of_nonneg_left ?_ hσ
            rw [← Nat.cast_mul, ← card_product]
            exact_mod_cast card_le_card inter_subset_right
    have hA₂card : (A₂.card : ℝ) ≤ 2 * d.Hn := by
      have := card_Icc_ceil_floor_le (by linarith : 0 ≤ d.Hn) (by linarith : d.Hn ≤ 2 * d.Hn)
      linarith
    have hA₁card : (A₁.card : ℝ) * G ≤ 32 * U := by
      rcases A₁.eq_empty_or_nonempty with h | ⟨n₀, hn₀⟩
      · rw [h, card_empty, Nat.cast_zero, zero_mul]
        positivity
      have hmaps : ∀ n ∈ A₁, n / G ∈ Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊ := by
        intro n hn
        obtain ⟨h₁, h₂, -, -⟩ := hd.α_supp _ (mem_filter.1 hn).2.2
        rw [mem_Icc]
        exact ⟨Nat.ceil_le.2 h₁, Nat.le_floor h₂⟩
      have hinj : Set.InjOn (· / G) A₁ := by
        intro n hn n' hn' h
        simp only at h
        rw [← Nat.div_mul_cancel (mem_filter.1 hn).2.1,
          ← Nat.div_mul_cancel (mem_filter.1 hn').2.1, h]
      have hcard : (A₁.card : ℝ) ≤ (Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊).card := by
        exact_mod_cast card_le_card_of_injOn _ (fun n hn => hmaps n hn) hinj
      have hIcc := card_Icc_ceil_floor_le (by linarith : 0 ≤ d.Hm) (by linarith : d.Hm ≤ 2 * d.Hm)
      have hGHm : (G : ℝ) * d.Hm ≤ 16 * U := by
        obtain ⟨hn₀I, hn₀G, hn₀α⟩ := mem_filter.1 hn₀
        obtain ⟨h₁, -, -, -⟩ := hd.α_supp _ hn₀α
        have hn₀16 : (n₀ : ℝ) ≤ 16 * U :=
          (Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 hn₀I).2
        have hn₀eq : (n₀ : ℝ) = G * (n₀ / G : ℕ) := by
          exact_mod_cast (Nat.mul_div_cancel' hn₀G).symm
        nlinarith
      nlinarith
    calc ∑ P ∈ positions d Y d₀, (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0)
        ≤ σ * ((A₁.card : ℝ) * A₂.card) := hcount
      _ ≤ σ * ((32 * U * (G : ℝ)⁻¹) * (2 * d.Hn)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hA₂card (Nat.cast_nonneg _)
            (by positivity)) hσ
          rw [← div_eq_mul_inv, le_div_iff₀ hG₀']
          exact hA₁card
      _ = 64 * σ * (U * d.Hn) * ((listProd p : ℕ) : ℝ)⁻¹ := by ring
  have h₃ : ∑ s ∈ states x d Y d₀, e s ≤
      64 * σ * (U * d.Hn) * ∑ p ∈ lists x d (padCount x), ((listProd p : ℕ) : ℝ)⁻¹ := by
    unfold states
    rw [sum_filter, sum_product_right, mul_sum]
    exact sum_le_sum h₂
  calc stateMass x d * sqNorm (endVec x d Y d₀)
      ≤ stateMass x d * (64 * σ * (U * d.Hn) *
          ∑ p ∈ lists x d (padCount x), ((listProd p : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (h₁.trans h₃) (stateMass_nonneg x d)
    _ = 64 * σ * (U * d.Hn) *
          (stateMass x d * ∑ p ∈ lists x d (padCount x), ((listProd p : ℕ) : ℝ)⁻¹) := by ring
    _ ≤ 64 * σ * (U * d.Hn) * 1 :=
        mul_le_mul_of_nonneg_left (stateMass_mul_sum_inv_listProd_le x d) (by positivity)
    _ = 64 * σ * (d₀ * Y * d.Hm * d.Hn) := by rw [hU]; ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
theorem card_filter_specialLinearGroup_le {R: Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {l m x y : R} (h : x * l + y * m = 1) :
    (univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) R => l * g 0 0 + m * g 0 1 = 0).card ≤
      Fintype.card R ^ 2 := by
  set f : Matrix.SpecialLinearGroup (Fin 2) R → R × R :=
    fun g => (x * g 0 1 - y * g 0 0, x * g 1 1 - y * g 1 0)
  have hinj : Set.InjOn f
      (univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) R => l * g 0 0 + m * g 0 1 = 0) := by
    intro g hg g' hg' hf
    have hl : l * g 0 0 + m * g 0 1 = 0 := (mem_filter.1 hg).2
    have hl' : l * g' 0 0 + m * g' 0 1 = 0 := (mem_filter.1 hg').2
    have hs : x * g 0 1 - y * g 0 0 = x * g' 0 1 - y * g' 0 0 := congrArg Prod.fst hf
    have hs' : x * g 1 1 - y * g 1 0 = x * g' 1 1 - y * g' 1 0 := congrArg Prod.snd hf
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    have hdet' : g' 0 0 * g' 1 1 - g' 0 1 * g' 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g'.2
    have hu : g 0 0 = g' 0 0 := by
      linear_combination (g' 0 0 - g 0 0) * h + x * hl - x * hl' - m * hs
    have hc : g 0 1 = g' 0 1 := by
      linear_combination (g' 0 1 - g 0 1) * h + y * hl - y * hl' + l * hs
    have hS : (x * g 0 1 - y * g 0 0) * (m * g 1 1 + l * g 1 0) = -1 := by
      linear_combination (-(g 1 1 * g 0 0) + g 1 0 * g 0 1) * h +
        (g 1 1 * x - g 1 0 * y) * hl - hdet
    have hS' : (x * g 0 1 - y * g 0 0) * (m * g' 1 1 + l * g' 1 0) = -1 := by
      rw [hu, hc]
      linear_combination (-(g' 1 1 * g' 0 0) + g' 1 0 * g' 0 1) * h +
        (g' 1 1 * x - g' 1 0 * y) * hl' - hdet'
    have hT : m * (g 1 1 - g' 1 1) + l * (g 1 0 - g' 1 0) = 0 := by
      linear_combination -(m * g 1 1 + l * g 1 0) * (hS - hS') +
        (m * (g 1 1 - g' 1 1) + l * (g 1 0 - g' 1 0)) * hS
    have hv : g 1 0 = g' 1 0 := by
      linear_combination -(g 1 0 - g' 1 0) * h + x * hT - m * hs'
    have hd : g 1 1 = g' 1 1 := by
      linear_combination -(g 1 1 - g' 1 1) * h + y * hT + l * hs'
    ext i j
    fin_cases i <;> fin_cases j
    · exact hu
    · exact hc
    · exact hv
    · exact hd
  calc (univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) R =>
        l * g 0 0 + m * g 0 1 = 0).card
      ≤ (univ : Finset (R × R)).card :=
        card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) hinj
    _ = Fintype.card R ^ 2 := by rw [card_univ, Fintype.card_prod, sq]
noncomputable def rootBox (U V : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc ⌈U⌉₊ ⌊16 * U⌋₊) ×ˢ (Icc ⌈V⌉₊ ⌊2 * V⌋₊)).filter fun P => Nat.Coprime P.1 P.2
theorem positions_eq_rootBox {K: ℕ} (d: Data K) (Y d₀: ℝ) :
    positions d Y d₀ = rootBox (d₀ * Y * d.Hm) d.Hn :=
  rfl
theorem rootRatio_eq (P: ℕ × ℕ): rootRatio P = (rootC P.1 P.2: ℝ) / P.1 :=
  rfl
theorem rootRatio_nonneg (P: ℕ × ℕ): 0 ≤ rootRatio P := by
  rw [rootRatio_eq]
  positivity
theorem rootRatio_lt_one {P: ℕ × ℕ} (hP: 0 < P.1): rootRatio P < 1 := by
  rw [rootRatio_eq, div_lt_one (by exact_mod_cast hP)]
  exact_mod_cast RootResidue.rootC_lt hP P.2
theorem abs_coprimeDensity_le (S: ℕ): |RootResidue.coprimeDensity S| ≤ 2 := by
  have h := RootResidue.abs_coprimeDensity_sub_le S one_pos
  simpa [RootResidue.densityTerm] using h
theorem mem_rootBox_bounds {U V: ℝ} (hU: 0 ≤ U) (hV: 0 ≤ V) {P: ℕ × ℕ}
    (hP : P ∈ rootBox U V) :
    U ≤ P.1 ∧ (P.1 : ℝ) ≤ 16 * U ∧ V ≤ P.2 ∧ (P.2 : ℝ) ≤ 2 * V ∧ Nat.Coprime P.1 P.2 := by
  unfold rootBox at hP
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hP
  exact ⟨Nat.ceil_le.1 hP.1.1.1, (Nat.le_floor_iff (by positivity)).1 hP.1.1.2,
    Nat.ceil_le.1 hP.1.2.1, (Nat.le_floor_iff (by positivity)).1 hP.1.2.2, hP.2⟩
theorem card_rootBox_face_le {U V: ℝ} (hU: 0 ≤ U) (hV: 0 ≤ V) :
    (#{P ∈ rootBox U V | ¬ ((P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V)} : ℝ) ≤
      16 * U + V + 2 := by
  have hsub : {P ∈ rootBox U V | ¬ ((P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V)} ⊆
      ({⌊16 * U⌋₊} ×ˢ Icc ⌈V⌉₊ ⌊2 * V⌋₊) ∪ (Icc ⌈U⌉₊ ⌊16 * U⌋₊ ×ˢ {⌊2 * V⌋₊}) := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hbox, hface⟩ := hP
    have hmem := (mem_filter.1 hbox).1
    rw [mem_product, mem_Icc, mem_Icc] at hmem
    rw [not_and_or, not_lt, not_lt] at hface
    rw [mem_union, mem_product, mem_product, mem_singleton, mem_singleton, mem_Icc, mem_Icc]
    rcases hface with h | h
    · refine Or.inl ⟨le_antisymm hmem.1.2 (Nat.floor_le_of_le h), hmem.2⟩
    · refine Or.inr ⟨hmem.1, le_antisymm hmem.2.2 (Nat.floor_le_of_le h)⟩
  have hu := card_Icc_ceil_floor_le hU (by linarith : U ≤ 16 * U)
  have hv := card_Icc_ceil_floor_le hV (by linarith : V ≤ 2 * V)
  calc (#{P ∈ rootBox U V | ¬ ((P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V)} : ℝ)
      ≤ ((({⌊16 * U⌋₊} ×ˢ Icc ⌈V⌉₊ ⌊2 * V⌋₊) ∪
          (Icc ⌈U⌉₊ ⌊16 * U⌋₊ ×ˢ {⌊2 * V⌋₊})).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((Icc ⌈V⌉₊ ⌊2 * V⌋₊).card : ℝ) + (Icc ⌈U⌉₊ ⌊16 * U⌋₊).card := by
        have := card_union_le ({⌊16 * U⌋₊} ×ˢ Icc ⌈V⌉₊ ⌊2 * V⌋₊)
          (Icc ⌈U⌉₊ ⌊16 * U⌋₊ ×ˢ {⌊2 * V⌋₊})
        rw [card_product, card_product, card_singleton, card_singleton, one_mul,
          mul_one] at this
        exact_mod_cast this
    _ ≤ 16 * U + V + 2 := by linarith
theorem exists_card_rootBox_lt_le: ∃ C₀: ℝ, 0 ≤ C₀ ∧ ∀ U V: ℝ, 2 ≤ U → 2 ≤ V →
    ∀ (S : ℕ) [NeZero S], Squarefree S → ∀ l m x y : ZMod S, x * l + y * m = 1 →
    ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      (#{P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
          rootRatio P < β} : ℝ) ≤
        30 * U * V * (β - α) / S + C₀ * U * V * (S : ℝ) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) +
          (16 * U + V + 2) := by
  obtain ⟨C, hC⟩ := abs_rootCount_sub_le
  refine ⟨max C 0, le_max_right _ _, fun U V hU hV S _ hS l m x y hxy α β hα hαβ hβ => ?_⟩
  set Γ := univ.filter fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) =>
    l * g 0 0 + m * g 0 1 = 0
  set E := C * U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ))
  set n := (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast NeZero.one_le
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  have hm0 : 0 ≤ min U V ^ (-(1 / 5 : ℝ)) := by positivity
  set M : ℕ × ℕ → Matrix (Fin 2) (Fin 2) (ZMod S) := fun P =>
    !![(P.1 : ZMod S), (rootC P.1 P.2 : ZMod S); (P.2 : ZMod S), (rootD P.1 P.2 : ZMod S)]
  set g : ℕ × ℕ → Matrix.SpecialLinearGroup (Fin 2) (ZMod S) := fun P =>
    if h : (M P).det = 1 then ⟨M P, h⟩ else 1
  set F := {P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
    rootRatio P < β}
  set R : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) → Finset (ℕ × ℕ) := fun g₀ =>
    (Icc ⌈1 * U⌉₊ ⌊16 * U⌋₊ ×ˢ Icc ⌈1 * V⌉₊ ⌊2 * V⌋₊).filter fun P =>
      Nat.Coprime P.1 P.2 ∧ (P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V ∧
        α ≤ (rootC P.1 P.2 : ℝ) / P.1 ∧ (rootC P.1 P.2 : ℝ) / P.1 < β ∧
        !![(P.1 : ZMod S), (rootC P.1 P.2 : ZMod S); (P.2 : ZMod S), (rootD P.1 P.2 : ZMod S)] =
          (g₀ : Matrix (Fin 2) (Fin 2) (ZMod S))
  have hR : ∀ g₀, (R g₀).card = rootCount U V 1 16 1 2 α β S g₀ := fun g₀ => rfl
  have hsub : F ⊆ Γ.biUnion R ∪
      {P ∈ rootBox U V | ¬ ((P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V)} := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hbox, hcong, hα', hβ'⟩ := hP
    by_cases hface : (P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V
    · refine mem_union_left _ ?_
      have hmem := (mem_filter.1 hbox).1
      have hcop := (mem_filter.1 hbox).2
      have hP1 : 0 < P.1 := (Nat.ceil_pos.2 hU0).trans_le (mem_Icc.1 (mem_product.1 hmem).1).1
      have hdet : (M P).det = 1 := RootResidue.det_root_matrix hP1 hcop
      have hg : (g P : Matrix (Fin 2) (Fin 2) (ZMod S)) = M P := by
        simp only [g, hdet, ↓reduceDIte]
      refine mem_biUnion.2 ⟨g P, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hg]
        simpa [M] using hcong
      · refine mem_filter.2 ⟨by simpa only [one_mul] using hmem, hcop, hface.1, hface.2, hα',
          hβ', ?_⟩
        rw [hg]
    · exact mem_union_right _ (mem_filter.2 ⟨hbox, hface⟩)
  have hcount : ∀ g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
      (rootCount U V 1 16 1 2 α β S g₀ : ℝ) ≤
        30 * U * V * (β - α) / (S : ℝ) ^ 3 + max C 0 * U * V * (S : ℝ) ^ 2 *
          min U V ^ (-(1 / 5 : ℝ)) := by
    intro g₀
    have h := hC U V hU hV S hS g₀ 1 16 1 2 α β le_rfl (by norm_num) le_rfl le_rfl
      (by norm_num) le_rfl hα hαβ hβ
    have hdens := RootResidue.coprimeDensity_div_eq S hS
    have hmain : |primitiveDensity * U * V * (16 - 1) * (2 - 1) * (β - α) / n| ≤
        30 * U * V * (β - α) / (S : ℝ) ^ 3 := by
      have he : primitiveDensity * U * V * (16 - 1) * (2 - 1) * (β - α) / n =
          primitiveDensity / n * (15 * U * V * (β - α)) := by ring
      have hβα : 0 ≤ β - α := by linarith
      rw [he, ← hdens, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (S : ℝ) ^ 3),
        abs_of_nonneg (by positivity : 0 ≤ 15 * U * V * (β - α))]
      have hσ := abs_coprimeDensity_le S
      calc |RootResidue.coprimeDensity S| / (S : ℝ) ^ 3 * (15 * U * V * (β - α))
          ≤ 2 / (S : ℝ) ^ 3 * (15 * U * V * (β - α)) := by
            gcongr
        _ = 30 * U * V * (β - α) / (S : ℝ) ^ 3 := by ring
    have hE : E ≤ max C 0 * U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ)) := by
      have : 0 ≤ U * V * (S : ℝ) ^ 2 * min U V ^ (-(1 / 5 : ℝ)) := by positivity
      simp only [E]
      nlinarith [le_max_left C 0]
    rw [abs_le] at h
    have := (abs_le.1 hmain).2
    linarith [h.2]
  have hΓ : (Γ.card : ℝ) ≤ (S : ℝ) ^ 2 := by
    have := card_filter_specialLinearGroup_le hxy
    rw [ZMod.card] at this
    exact_mod_cast this
  have hface := card_rootBox_face_le hU0.le hV0.le
  calc (F.card : ℝ)
      ≤ ((Γ.biUnion R).card : ℝ) +
          #{P ∈ rootBox U V | ¬ ((P.1 : ℝ) < 16 * U ∧ (P.2 : ℝ) < 2 * V)} := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ ∑ g₀ ∈ Γ, (30 * U * V * (β - α) / (S : ℝ) ^ 3 + max C 0 * U * V * (S : ℝ) ^ 2 *
          min U V ^ (-(1 / 5 : ℝ))) + (16 * U + V + 2) := by
        gcongr
        calc ((Γ.biUnion R).card : ℝ) ≤ ∑ g₀ ∈ Γ, ((R g₀).card : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ ≤ _ := sum_le_sum fun g₀ _ => by rw [hR]; exact hcount g₀
    _ = Γ.card * (30 * U * V * (β - α) / (S : ℝ) ^ 3 + max C 0 * U * V * (S : ℝ) ^ 2 *
          min U V ^ (-(1 / 5 : ℝ))) + (16 * U + V + 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (S : ℝ) ^ 2 * (30 * U * V * (β - α) / (S : ℝ) ^ 3 + max C 0 * U * V * (S : ℝ) ^ 2 *
          min U V ^ (-(1 / 5 : ℝ))) + (16 * U + V + 2) := by
        gcongr
    _ = 30 * U * V * (β - α) / S + max C 0 * U * V * (S : ℝ) ^ 4 *
          min U V ^ (-(1 / 5 : ℝ)) + (16 * U + V + 2) := by
        field_simp
theorem exists_card_rootBox_le: ∃ C₀: ℝ, 0 ≤ C₀ ∧ ∀ U V: ℝ, 2 ≤ U → 2 ≤ V →
    ∀ (S : ℕ) [NeZero S], Squarefree S → ∀ l m x y : ZMod S, x * l + y * m = 1 →
    ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      (#{P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
          rootRatio P ≤ β} : ℝ) ≤
        30 * U * V * (β - α) / S + C₀ * U * V * (S : ℝ) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) +
          (16 * U + V + 2) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_card_rootBox_lt_le
  refine ⟨C₀, hC₀, fun U V hU hV S _ hS l m x y hxy α β hα hαβ hβ => ?_⟩
  have hU0 : 0 < U := by linarith
  have hS0 : (0 : ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε * S / (30 * U * V)
  have hδ : 0 < δ := by positivity
  set β' := min (β + δ) 1
  have hβ' : β ≤ β' := le_min (by linarith) hβ
  have hsub : {P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
      rootRatio P ≤ β} ⊆ {P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧
        α ≤ rootRatio P ∧ rootRatio P < β'} := by
    intro P hP
    rw [mem_filter] at hP ⊢
    obtain ⟨hbox, hcong, h₁, h₂⟩ := hP
    have hP1 : 0 < P.1 := by
      have := (mem_rootBox_bounds hU0.le (by linarith) hbox).1
      exact_mod_cast hU0.trans_le this
    exact ⟨hbox, hcong, h₁, lt_min (by linarith) (rootRatio_lt_one hP1)⟩
  have hδε : 30 * U * V * δ / S = ε := by
    simp only [δ]
    field_simp
  calc (#{P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
        rootRatio P ≤ β} : ℝ)
      ≤ #{P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧ α ≤ rootRatio P ∧
          rootRatio P < β'} := by exact_mod_cast card_le_card hsub
    _ ≤ 30 * U * V * (β' - α) / S + C₀ * U * V * (S : ℝ) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) +
          (16 * U + V + 2) :=
        h U V hU hV S hS l m x y hxy α β' hα (hαβ.trans hβ') (min_le_right _ _)
    _ ≤ 30 * U * V * (β + δ - α) / S + C₀ * U * V * (S : ℝ) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) +
          (16 * U + V + 2) := by
        gcongr
        exact min_le_left _ _
    _ = 30 * U * V * (β - α) / S + C₀ * U * V * (S : ℝ) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) +
          (16 * U + V + 2) + 30 * U * V * δ / S := by ring
    _ = _ := by rw [hδε]
theorem exists_unimodular_of_dvd {G a: ℕ} (hGa: Nat.Coprime G a) {z: ℤ}
    (hz : IsCoprime z (a : ℤ)) (z₁ : ℤ) :
    ∃ l m x y : ZMod (G * a), x * l + y * m = 1 ∧ ∀ u c : ℕ, (G : ℤ) ∣ u →
      (a : ℤ) ∣ z * c + z₁ * u → l * u + m * c = 0 := by
  obtain ⟨e, f, hef⟩ := Nat.isCoprime_iff_coprime.2 hGa
  obtain ⟨z', w, hzw⟩ := hz
  have hGa0 : (G : ZMod (G * a)) * (a : ZMod (G * a)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have h₁ : (e : ZMod (G * a)) * G + f * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (G * a)) hef
    push_cast at this
    exact this
  have h₂ : (z' : ZMod (G * a)) * z + w * a = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (G * a)) hzw
    push_cast at this
    exact this
  refine ⟨f * a + z₁ * e * G, z * e * G, f * a, z' * e * G, ?_, fun u c hu hc => ?_⟩
  · linear_combination (e * G + f * a + 1 : ZMod (G * a)) * h₁ +
      (z₁ * e * f - 2 * e * f - w * e ^ 2 * G : ZMod (G * a)) * hGa0 +
      (e ^ 2 * G ^ 2 : ZMod (G * a)) * h₂
  · obtain ⟨t, ht⟩ := hu
    obtain ⟨t', ht'⟩ := hc
    have hu' : (u : ZMod (G * a)) = G * t := by
      have := congrArg (Int.cast : ℤ → ZMod (G * a)) ht
      push_cast at this
      exact this
    have hc' : (z : ZMod (G * a)) * c + z₁ * u = a * t' := by
      have := congrArg (Int.cast : ℤ → ZMod (G * a)) ht'
      push_cast at this
      exact this
    linear_combination (f * a : ZMod (G * a)) * hu' + (e * G : ZMod (G * a)) * hc' +
      (f * t + e * t' : ZMod (G * a)) * hGa0
theorem floor_mul_mem {z: ℤ} {r: ℝ} (hr: 0 ≤ r) :
    ⌊(z : ℝ) * r⌋ ∈ ({(⌊(z.natAbs : ℝ) * r⌋₊ : ℤ), -(⌊(z.natAbs : ℝ) * r⌋₊ : ℤ),
      -(⌊(z.natAbs : ℝ) * r⌋₊ : ℤ) - 1} : Finset ℤ) := by
  have habs : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hj : (⌊(z.natAbs : ℝ) * r⌋₊ : ℤ) = ⌊(z.natAbs : ℝ) * r⌋ :=
    Int.natCast_floor_eq_floor (by positivity)
  rw [hj, habs, mem_insert, mem_insert, mem_singleton]
  rcases le_total 0 z with hz | hz
  · left
    rw [abs_of_nonneg (by exact_mod_cast hz)]
  · right
    rw [abs_of_nonpos (by exact_mod_cast hz), neg_mul, Int.floor_neg, neg_neg]
    have h₁ := Int.floor_le_ceil ((z : ℝ) * r)
    have h₂ := Int.ceil_le_floor_add_one ((z : ℝ) * r)
    omega
theorem exists_card_cong_le: ∃ C₀: ℝ, 0 ≤ C₀ ∧ ∀ U V: ℝ, 2 ≤ U → 2 ≤ V →
    ∀ G a : ℕ, Squarefree (G * a) → ∀ z : ℤ, z ≠ 0 → IsCoprime z (a : ℤ) → ∀ k : ℤ,
    ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      (#{P ∈ rootBox U V | (G : ℤ) ∣ P.1 ∧
          (a : ℤ) ∣ z * rootC P.1 P.2 + (k - ⌊(z : ℝ) * rootRatio P⌋) * P.1 ∧
          α ≤ rootRatio P ∧ rootRatio P ≤ β} : ℝ) ≤
        90 * U * V * (β - α) / ((G : ℝ) * a) + 3 * |(z : ℝ)| *
          (C₀ * U * V * ((G : ℝ) * a) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) + (16 * U + V + 2)) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_card_rootBox_le
  refine ⟨C₀, hC₀, fun U V hU hV G a hS z hz hza k α β hα hαβ hβ => ?_⟩
  have : NeZero (G * a) := ⟨hS.ne_zero⟩
  have hGa : Nat.Coprime G a := (Nat.squarefree_mul_iff.1 hS).1
  have hU0 : 0 < U := by linarith
  set N := z.natAbs
  have hN : 0 < N := Int.natAbs_pos.2 hz
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNz : (N : ℝ) = |(z : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  set E := C₀ * U * V * ((G : ℝ) * a) ^ 4 * min U V ^ (-(1 / 5 : ℝ)) + (16 * U + V + 2)
  set f : ℕ → ℝ := fun j => max α (min β ((j : ℝ) / N))
  have hf0 : ∀ j, 0 ≤ f j := fun j => hα.trans (le_max_left _ _)
  have hf1 : ∀ j, f j ≤ 1 := fun j => max_le (hαβ.trans hβ) ((min_le_left _ _).trans hβ)
  have hmono : ∀ j, f j ≤ f (j + 1) := by
    intro j
    refine max_le_max le_rfl (min_le_min le_rfl ?_)
    gcongr
    linarith
  set piece : ℤ → ℕ → Finset (ℕ × ℕ) := fun n j =>
    {P ∈ rootBox U V | (G : ℤ) ∣ P.1 ∧ (a : ℤ) ∣ z * rootC P.1 P.2 + (k - n) * P.1 ∧
      f j ≤ rootRatio P ∧ rootRatio P ≤ f (j + 1)}
  have hpiece : ∀ n j, ((piece n j).card : ℝ) ≤
      30 * U * V * (f (j + 1) - f j) / ((G : ℝ) * a) + E := by
    intro n j
    obtain ⟨l, m, x, y, hxy, hcong⟩ := exists_unimodular_of_dvd hGa hza (k - n)
    have hsub : piece n j ⊆ {P ∈ rootBox U V | l * P.1 + m * rootC P.1 P.2 = 0 ∧
        f j ≤ rootRatio P ∧ rootRatio P ≤ f (j + 1)} := by
      intro P hP
      rw [mem_filter] at hP ⊢
      obtain ⟨hbox, hG, ha, h₁, h₂⟩ := hP
      refine ⟨hbox, hcong _ _ hG ?_, h₁, h₂⟩
      rwa [show z * (rootC P.1 P.2 : ℤ) + (k - n) * (P.1 : ℤ) =
        z * (rootC P.1 P.2 : ℕ) + (k - n) * (P.1 : ℕ) by rfl] at ha
    have := h U V hU hV (G * a) hS l m x y hxy (f j) (f (j + 1)) (hf0 j) (hmono j) (hf1 _)
    rw [Nat.cast_mul] at this
    exact (Nat.cast_le.2 (card_le_card hsub)).trans (this.trans_eq (by simp only [E]; ring))
  have hsub : {P ∈ rootBox U V | (G : ℤ) ∣ P.1 ∧
      (a : ℤ) ∣ z * rootC P.1 P.2 + (k - ⌊(z : ℝ) * rootRatio P⌋) * P.1 ∧
      α ≤ rootRatio P ∧ rootRatio P ≤ β} ⊆
        (range N).biUnion fun j =>
          ({(j : ℤ), -(j : ℤ), -(j : ℤ) - 1} : Finset ℤ).biUnion fun n => piece n j := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hbox, hG, ha, h₁, h₂⟩ := hP
    have hP1 : 0 < P.1 := by
      have := (mem_rootBox_bounds hU0.le (by linarith) hbox).1
      exact_mod_cast hU0.trans_le this
    set r := rootRatio P
    have hr0 : 0 ≤ r := rootRatio_nonneg P
    have hr1 : r < 1 := rootRatio_lt_one hP1
    set j := ⌊(N : ℝ) * r⌋₊
    have hjle : (j : ℝ) ≤ N * r := Nat.floor_le (by positivity)
    have hjlt : (N : ℝ) * r < j + 1 := Nat.lt_floor_add_one _
    have hjN : j < N := by
      have : (j : ℝ) < N := by nlinarith
      exact_mod_cast this
    refine mem_biUnion.2 ⟨j, mem_range.2 hjN, mem_biUnion.2 ⟨_, floor_mul_mem hr0, ?_⟩⟩
    refine mem_filter.2 ⟨hbox, hG, ha, ?_, ?_⟩
    · refine max_le h₁ ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ hN0]
      linarith
    · refine le_max_of_le_right (le_min h₂ ?_)
      rw [le_div_iff₀ hN0]
      push_cast
      linarith
  have htel : ∑ j ∈ range N, (f (j + 1) - f j) = β - α := by
    rw [sum_range_sub (f := f)]
    simp only [f, Nat.cast_zero, zero_div, div_self hN0.ne']
    rw [min_eq_left hβ, max_eq_right hαβ, min_eq_right (hα.trans hαβ), max_eq_left hα]
  have hE : 0 ≤ E := by positivity
  have hGa0 : (0 : ℝ) < (G : ℝ) * a := by
    have : (0 : ℝ) < ((G * a : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS.ne_zero
    exact_mod_cast this
  calc (#{P ∈ rootBox U V | (G : ℤ) ∣ P.1 ∧
        (a : ℤ) ∣ z * rootC P.1 P.2 + (k - ⌊(z : ℝ) * rootRatio P⌋) * P.1 ∧
        α ≤ rootRatio P ∧ rootRatio P ≤ β} : ℝ)
      ≤ ∑ j ∈ range N, ∑ n ∈ ({(j : ℤ), -(j : ℤ), -(j : ℤ) - 1} : Finset ℤ),
          ((piece n j).card : ℝ) := by
        refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        push_cast
        exact sum_le_sum fun j _ => by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ range N, 3 * (30 * U * V * (f (j + 1) - f j) / ((G : ℝ) * a) + E) := by
        refine sum_le_sum fun j _ => ?_
        have h3 : (({(j : ℤ), -(j : ℤ), -(j : ℤ) - 1} : Finset ℤ).card : ℝ) ≤ 3 := by
          exact_mod_cast card_le_three
        have hnn : 0 ≤ 30 * U * V * (f (j + 1) - f j) / ((G : ℝ) * a) + E := by
          have := hmono j
          have : 0 ≤ f (j + 1) - f j := by linarith
          positivity
        calc ∑ n ∈ ({(j : ℤ), -(j : ℤ), -(j : ℤ) - 1} : Finset ℤ), ((piece n j).card : ℝ)
            ≤ ∑ _n ∈ ({(j : ℤ), -(j : ℤ), -(j : ℤ) - 1} : Finset ℤ),
                (30 * U * V * (f (j + 1) - f j) / ((G : ℝ) * a) + E) :=
              sum_le_sum fun n _ => hpiece n j
          _ ≤ _ := by
              rw [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right h3 hnn
    _ = 90 * U * V / ((G : ℝ) * a) * ∑ j ∈ range N, (f (j + 1) - f j) + 3 * N * E := by
        have hj : ∀ j, 3 * (30 * U * V * (f (j + 1) - f j) / ((G : ℝ) * a) + E) =
            90 * U * V / ((G : ℝ) * a) * (f (j + 1) - f j) + 3 * E := fun j => by ring
        rw [sum_congr rfl fun j _ => hj j, sum_add_distrib, ← mul_sum, sum_const, card_range,
          nsmul_eq_mul]
        ring
    _ = _ := by
        rw [htel, hNz]
        ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
def IntervalBound (T: Finset (ℕ × ℕ)) (Φ: ℕ × ℕ → Prop) [DecidablePred Φ] (A E: ℝ) :
    Prop :=
  ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
    (#{P ∈ T | Φ P ∧ α ≤ rootRatio P ∧ rootRatio P ≤ β} : ℝ) ≤ A * (β - α) + E
theorem card_circleDist_le {T: Finset (ℕ × ℕ)} (hT: ∀ P ∈ T, 0 < P.1)
    {Φ : ℕ × ℕ → Prop} [DecidablePred Φ] {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hI : IntervalBound T Φ A E) {n : ℤ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (#{P ∈ T | Φ P ∧ circleDist (n * rootRatio P) ≤ δ} : ℝ) ≤
      6 * A * δ + (2 * |(n : ℝ)| + 1) * E := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  set w := δ / |(n : ℝ)|
  have hw : 0 ≤ w := by positivity
  set lo : ℤ → ℝ := fun k => max 0 ((k : ℝ) / n - w)
  set hi : ℤ → ℝ := fun k => min 1 ((k : ℝ) / n + w)
  have hsub : {P ∈ T | Φ P ∧ circleDist (n * rootRatio P) ≤ δ} ⊆
      (Icc (-|n|) |n|).biUnion fun k => {P ∈ T | Φ P ∧ lo k ≤ rootRatio P ∧
        rootRatio P ≤ hi k} := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hPT, hΦ, hr⟩ := hP
    set r := rootRatio P
    have hr0 : 0 ≤ r := rootRatio_nonneg P
    have hr1 : r < 1 := rootRatio_lt_one (hT P hPT)
    unfold circleDist at hr
    have hk := abs_sub_round ((n : ℝ) * r)
    have hnr : |(n : ℝ) * r| ≤ |(n : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact mul_le_of_le_one_right (abs_nonneg _) hr1.le
    have hkn : |round ((n : ℝ) * r)| ≤ |n| := by
      have : ((|round ((n : ℝ) * r)| : ℤ) : ℝ) < |n| + 1 := by
        push_cast
        have := abs_sub_abs_le_abs_sub ((round ((n : ℝ) * r) : ℤ) : ℝ) ((n : ℝ) * r)
        rw [abs_sub_comm ((round ((n : ℝ) * r) : ℤ) : ℝ)] at this
        linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    refine mem_biUnion.2 ⟨round ((n : ℝ) * r), mem_Icc.2 (abs_le.1 hkn), ?_⟩
    have hdist : |r - (round ((n : ℝ) * r) : ℝ) / n| ≤ w := by
      rw [show r - (round ((n : ℝ) * r) : ℝ) / n = ((n : ℝ) * r - round ((n : ℝ) * r)) / n by
        field_simp, abs_div]
      exact div_le_div_of_nonneg_right hr (abs_nonneg _)
    rw [abs_le] at hdist
    exact mem_filter.2 ⟨hPT, hΦ, max_le hr0 (by linarith), le_min hr1.le (by linarith)⟩
  have hk : ∀ k, (#{P ∈ T | Φ P ∧ lo k ≤ rootRatio P ∧ rootRatio P ≤ hi k} : ℝ) ≤
      A * (2 * w) + E := by
    intro k
    by_cases hlh : lo k ≤ hi k
    · refine (hI (lo k) (hi k) (le_max_left _ _) hlh (min_le_left _ _)).trans ?_
      have : hi k - lo k ≤ 2 * w := by
        have := min_le_right 1 ((k : ℝ) / n + w)
        have := le_max_right 0 ((k : ℝ) / n - w)
        linarith
      gcongr
    · have hempty : {P ∈ T | Φ P ∧ lo k ≤ rootRatio P ∧ rootRatio P ≤ hi k} = ∅ :=
        filter_false_of_mem fun P _ h => hlh (h.2.1.trans h.2.2)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  have hcard : ((Icc (-|n|) |n|).card : ℝ) = 2 * |(n : ℝ)| + 1 := by
    have h : ((Icc (-|n|) |n|).card : ℤ) = 2 * |n| + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith [abs_nonneg n])]
      ring
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    exact this
  calc (#{P ∈ T | Φ P ∧ circleDist (n * rootRatio P) ≤ δ} : ℝ)
      ≤ ∑ k ∈ Icc (-|n|) |n|,
          (#{P ∈ T | Φ P ∧ lo k ≤ rootRatio P ∧ rootRatio P ≤ hi k} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ Icc (-|n|) |n|, (A * (2 * w) + E) := sum_le_sum fun k _ => hk k
    _ = (2 * |(n : ℝ)| + 1) * (A * (2 * w)) + (2 * |(n : ℝ)| + 1) * E := by
        rw [sum_const, nsmul_eq_mul, hcard]
        ring
    _ ≤ 6 * A * δ + (2 * |(n : ℝ)| + 1) * E := by
        have h3 : (2 * |(n : ℝ)| + 1) * (2 * w) ≤ 6 * δ := by
          simp only [w]
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.

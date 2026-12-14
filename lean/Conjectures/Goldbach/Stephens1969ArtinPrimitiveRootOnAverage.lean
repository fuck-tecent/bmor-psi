import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.SharpMultiplicativeLargeSieve

/-!
# Stephens (1969): Artin's primitive root conjecture on average

For a prime `p` and a base `a`, the indicator of `orderOf a = p - 1` is expanded over the
divisors `d` of `p - 1` and then over the Dirichlet characters mod `p`. The trivial character
gives the main term `φ(p - 1) / (p - 1)` for each base prime to `p`. The other characters are
primitive. Their contribution is bounded with Hölder's inequality and with
`Conjectures.Goldbach.SharpMultiplicativeLargeSieve` applied to the `r`-th power of the
character sum over `a ≤ Y`.

The sum of `log p · φ(p - 1) / (p - 1)` over `p ≤ X` is written as a sum over `k ∣ p - 1` of
`μ k / k`. The primes in the progressions `1 mod k` are counted with
`Conjectures.Goldbach.GrhProgressionError` (under the hypothesis supplied by `Main`). This
gives the limit `C_Artin = ∑ μ k / (k φ k)`. A comparison of `log p` with `log X` then gives the
stated average. The bounds `1 / 24 ≤ C_Artin ≤ log 2` come from the same prime sums.
-/

open Finset

namespace Stephens1969

theorem sum_moebius_divisors (k : ℕ) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f k)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  exact h

/-- Fourier coefficient of the indicator of the solutions of `b ^ e = 1`. -/
noncomputable def cK (p e : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) : ℂ :=
  (∑ b ∈ univ.filter (fun b : ZMod p => b ^ e = 1), χ b⁻¹) / ((p : ℂ) - 1)

/-- Weight of a character in the expansion of the primitive root indicator. -/
noncomputable def wt (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) : ℝ :=
  ∑ d ∈ (p - 1).divisors, ‖cK p ((p - 1) / d) χ‖

noncomputable def wt' (p : ℕ) (χ : DirichletCharacter ℂ p) : ℝ :=
  if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; wt p χ

theorem wt'_eq {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) : wt' p χ = wt p χ := by
  simp [wt', NeZero.ne p]

theorem wt'_nonneg {p : ℕ} (χ : DirichletCharacter ℂ p) : 0 ≤ wt' p χ := by
  unfold wt'
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _

noncomputable def nontriv (p : ℕ) : Finset (DirichletCharacter ℂ p) :=
  haveI := Classical.decEq (DirichletCharacter ℂ p); univ.erase 1

theorem mem_nontriv {p : ℕ} {χ : DirichletCharacter ℂ p} : χ ∈ nontriv p ↔ χ ≠ 1 := by
  simp [nontriv]

theorem sum_univ_split {p : ℕ} (f : DirichletCharacter ℂ p → ℂ) :
    ∑ χ, f χ = f 1 + ∑ χ ∈ nontriv p, f χ := by
  classical
  unfold nontriv
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm

noncomputable def charSum (p Y : ℕ) (χ : DirichletCharacter ℂ p) : ℂ :=
  ∑ a ∈ Icc 1 Y, χ (a : ZMod p)

noncomputable def cnt (Y r n : ℕ) : ℕ :=
  #((Fintype.piFinset fun _ : Fin r => Icc 1 Y).filter fun f => ∏ i, f i = n)

noncomputable def Hsum (Y : ℕ) : ℝ := ∑ a ∈ Icc 1 Y, (1 : ℝ) / a

theorem div_ne_zero_of_mem {p d : ℕ} (hd : d ∈ (p - 1).divisors) : (p - 1) / d ≠ 0 :=
  (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'

section PrimitiveRoot

variable {p : ℕ} [hp : Fact p.Prime]

theorem orderOf_zero_ne : orderOf (0 : ZMod p) ≠ p - 1 := by
  have h2 := hp.out.two_le
  rw [orderOf_eq_zero_iff'.mpr (fun n hn h => by rw [zero_pow hn.ne'] at h; exact zero_ne_one h)]
  omega

theorem order_indicator (u : ZMod p) :
    (if orderOf u = p - 1 then (1 : ℝ) else 0) =
      ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℝ) *
        (if u ^ ((p - 1) / d) = 1 then 1 else 0) := by
  have h2 := hp.out.two_le
  by_cases hu : u = 0
  · subst hu
    rw [ite_eq_right orderOf_zero_ne]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdpos : 0 < (p - 1) / d :=
      Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    rw [zero_pow hdpos.ne', ite_eq_right zero_ne_one, mul_zero]
  · obtain ⟨k, hk⟩ := ZMod.orderOf_dvd_card_sub_one hu
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hopos : 0 < orderOf u := Nat.pos_of_ne_zero (by intro h; rw [h] at hk; omega)
    have key : ∀ d ∈ (p - 1).divisors, (u ^ ((p - 1) / d) = 1 ↔ d ∣ k) := by
      intro d hd
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd), hk,
        mul_comm d]
      exact Nat.mul_dvd_mul_iff_left hopos
    have hterm : ∀ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℝ) *
        (if u ^ ((p - 1) / d) = 1 then 1 else 0) =
        if d ∣ k then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      intro d hd
      by_cases h : d ∣ k
      · rw [ite_eq_left ((key d hd).mpr h), ite_eq_left h, mul_one]
      · rw [ite_eq_right (mt (key d hd).mp h), ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfil : (p - 1).divisors.filter (· ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, hk0⟩
      · rintro ⟨h, -⟩; exact ⟨⟨h.trans (Dvd.intro_left _ hk.symm), by omega⟩, h⟩
    rw [hfil, sum_moebius_divisors k]
    by_cases h1 : k = 1
    · subst h1
      rw [ite_eq_left (by rw [hk, mul_one]), ite_eq_left rfl]
    · rw [ite_eq_right h1, ite_eq_right]
      intro h
      apply h1
      have : orderOf u * k = orderOf u * 1 := by rw [← hk, mul_one, h]
      exact Nat.eq_of_mul_eq_mul_left hopos this

theorem p_sub_one_pos : (0 : ℝ) < (p : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  linarith

theorem p_sub_one_ne : ((p : ℂ) - 1) ≠ 0 := by
  have h := (p_sub_one_pos (p := p)).ne'
  intro h'
  apply h
  have : (((p : ℝ) - 1 : ℝ) : ℂ) = 0 := by push_cast; exact h'
  exact_mod_cast this

theorem pow_indicator (e : ℕ) (he : e ≠ 0) (u : ZMod p) :
    (if u ^ e = 1 then (1 : ℂ) else 0) = ∑ χ : DirichletCharacter ℂ p, cK p e χ * χ u := by
  have hsub := (p_sub_one_ne (p := p))
  have hstep : ∀ b ∈ univ.filter (fun b : ZMod p => b ^ e = 1),
      ∑ χ : DirichletCharacter ℂ p, χ b⁻¹ * χ u = if b = u then ((p : ℂ) - 1) else 0 := by
    intro b hb
    have hbu : IsUnit b := IsUnit.of_pow_eq_one (Finset.mem_filter.mp hb).2 he
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu u, Nat.totient_prime hp.out,
      Nat.cast_sub hp.out.one_le, Nat.cast_one]
  simp only [cK, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp [hsub]

theorem cK_real (e : ℕ) (he : e ≠ 0) (χ : DirichletCharacter ℂ p) :
    ∃ t : ℝ, 0 ≤ t ∧ cK p e χ = t := by
  have hpos := p_sub_one_pos (p := p)
  simp only [cK]
  set K := univ.filter (fun b : ZMod p => b ^ e = 1) with hKdef
  by_cases hχ : ∀ b ∈ K, χ b = 1
  · refine ⟨(K.card : ℝ) / ((p : ℝ) - 1), div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    have hs : ∑ b ∈ K, χ b⁻¹ = K.card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun b hb => hχ _ ?_
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [inv_pow, hb, inv_one]
    rw [hs]
    push_cast
    ring
  · push Not at hχ
    obtain ⟨g, hgK, hg⟩ := hχ
    refine ⟨0, le_rfl, ?_⟩
    have hgK' : g ^ e = 1 := by simpa [K] using hgK
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow he] at hgK'
      exact zero_ne_one hgK'
    have hs : ∑ b ∈ K, χ b⁻¹ = ∑ b ∈ K, χ g⁻¹ * χ b⁻¹ := by
      refine Finset.sum_nbij' (fun b => g⁻¹ * b) (fun b => g * b) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [mul_pow, inv_pow, hgK', hb, inv_one, one_mul]
      · intro b hb
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [mul_pow, hgK', hb, one_mul]
      · intro b _
        exact mul_inv_cancel_left₀ hg0 b
      · intro b _
        exact inv_mul_cancel_left₀ hg0 b
      · intro b _
        rw [← map_mul, mul_inv, inv_inv, inv_mul_cancel_left₀ hg0]
    have hg' : χ g⁻¹ ≠ 1 := by
      intro h
      apply hg
      have := map_mul χ g g⁻¹
      rw [mul_inv_cancel₀ hg0, map_one, h, mul_one] at this
      exact this.symm
    have hs0 : ∑ b ∈ K, χ b⁻¹ = 0 := by
      rw [← Finset.mul_sum] at hs
      have : (1 - χ g⁻¹) * ∑ b ∈ K, χ b⁻¹ = 0 := by rw [sub_mul, one_mul, ← hs, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h).symm hg'
      · exact h
    rw [hs0, zero_div, Complex.ofReal_zero]

theorem cK_norm_le (e : ℕ) (he : e ≠ 0) (χ : DirichletCharacter ℂ p) :
    ‖cK p e χ‖ ≤ (e : ℝ) / ((p : ℝ) - 1) := by
  have hpos := p_sub_one_pos (p := p)
  simp only [cK]
  rw [norm_div]
  have hden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hden]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hsub : univ.filter (fun b : ZMod p => b ^ e = 1) ⊆
      (Polynomial.nthRoots e (1 : ZMod p)).toFinset := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero he)]
    exact hb
  have hcard : (univ.filter (fun b : ZMod p => b ^ e = 1)).card ≤ e :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e 1))
  calc ‖∑ b ∈ univ.filter (fun b : ZMod p => b ^ e = 1), χ b⁻¹‖
      ≤ ∑ b ∈ univ.filter (fun b : ZMod p => b ^ e = 1), ‖χ b⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ univ.filter (fun b : ZMod p => b ^ e = 1), (1 : ℝ) :=
        Finset.sum_le_sum fun b _ => DirichletCharacter.norm_le_one χ _
    _ = (univ.filter (fun b : ZMod p => b ^ e = 1)).card := by simp
    _ ≤ e := by exact_mod_cast hcard

theorem sum_norm_cK (e : ℕ) (he : e ≠ 0) :
    ∑ χ : DirichletCharacter ℂ p, ‖cK p e χ‖ = 1 := by
  have h1 := pow_indicator (p := p) e he 1
  simp only [one_pow, ↓reduceIte, map_one, mul_one] at h1
  choose t ht0 ht using fun χ => cK_real (p := p) e he χ
  have h3 : ∑ χ, ‖cK p e χ‖ = ∑ χ, t χ := Finset.sum_congr rfl fun χ _ => by
    rw [ht χ, Complex.norm_real, Real.norm_of_nonneg (ht0 χ)]
  rw [h3]
  have h2 : ((∑ χ, t χ : ℝ) : ℂ) = 1 := by
    calc ((∑ χ, t χ : ℝ) : ℂ) = ∑ χ : DirichletCharacter ℂ p, cK p e χ := by
          push_cast; exact Finset.sum_congr rfl fun χ _ => (ht χ).symm
      _ = 1 := h1.symm
  exact_mod_cast h2


theorem wt_le (χ : DirichletCharacter ℂ p) : wt p χ ≤ 1 + Real.log ((p - 1 : ℕ) : ℝ) := by
  have hpos := p_sub_one_pos (p := p)
  calc wt p χ ≤ ∑ d ∈ (p - 1).divisors, (1 : ℝ) / d := by
        refine Finset.sum_le_sum fun d hd => ?_
        refine (cK_norm_le _ (div_ne_zero_of_mem hd) χ).trans (le_of_eq ?_)
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, Nat.cast_sub hp.out.one_le,
          Nat.cast_one]
        field_simp
    _ ≤ ∑ d ∈ Icc 1 (p - 1), (1 : ℝ) / d := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun d _ _ => by positivity)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    _ = (harmonic (p - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log ((p - 1 : ℕ) : ℝ) := harmonic_le_one_add_log _

theorem sum_wt : ∑ χ : DirichletCharacter ℂ p, wt p χ = ((p - 1).divisors.card : ℝ) := by
  simp only [wt]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_congr rfl fun d hd => sum_norm_cK _ (div_ne_zero_of_mem hd)

theorem count_eq (Y : ℕ) :
    ((#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℕ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ p, (∑ d ∈ (p - 1).divisors,
        (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ) * charSum p Y χ := by
  rw [Finset.card_filter]
  push_cast
  have hterm : ∀ a ∈ Icc 1 Y, (if orderOf (a : ZMod p) = p - 1 then (1 : ℂ) else 0) =
      ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ χ : DirichletCharacter ℂ p, cK p ((p - 1) / d) χ * χ (a : ZMod p) := by
    intro a _
    have h := order_indicator (p := p) ((a : ℕ) : ZMod p)
    calc (if orderOf ((a : ℕ) : ZMod p) = p - 1 then (1 : ℂ) else 0)
        = (((if orderOf ((a : ℕ) : ZMod p) = p - 1 then (1 : ℝ) else 0 : ℝ)) : ℂ) := by
          split_ifs <;> simp
      _ = ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℂ) *
          (if ((a : ℕ) : ZMod p) ^ ((p - 1) / d) = 1 then (1 : ℂ) else 0) := by
          rw [h]
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
      _ = _ := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [pow_indicator _ (div_ne_zero_of_mem hd)]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ a ∈ Icc 1 Y, ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ χ : DirichletCharacter ℂ p, cK p ((p - 1) / d) χ * χ ((a : ℕ) : ZMod p)
      = ∑ a ∈ Icc 1 Y, ∑ d ∈ (p - 1).divisors, ∑ χ : DirichletCharacter ℂ p,
          (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ * χ ((a : ℕ) : ZMod p) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ d ∈ (p - 1).divisors, ∑ a ∈ Icc 1 Y, ∑ χ : DirichletCharacter ℂ p,
          (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ * χ ((a : ℕ) : ZMod p) :=
        Finset.sum_comm
    _ = ∑ d ∈ (p - 1).divisors, ∑ χ : DirichletCharacter ℂ p, ∑ a ∈ Icc 1 Y,
          (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ * χ ((a : ℕ) : ZMod p) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ χ : DirichletCharacter ℂ p, ∑ d ∈ (p - 1).divisors, ∑ a ∈ Icc 1 Y,
          (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ * χ ((a : ℕ) : ZMod p) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_mul]
        simp only [charSum, Finset.mul_sum]

theorem card_primitive :
    #(univ.filter (fun u : ZMod p => orderOf u = p - 1)) = Nat.totient (p - 1) := by
  rw [← IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (by rw [ZMod.card_units])]
  symm
  refine Finset.card_bij (fun v _ => (v : ZMod p)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [orderOf_units]; exact hv
  · intro v _ w _ h; exact Units.ext h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hfin : IsOfFinOrder u := by
      rw [← orderOf_pos_iff]; have := hp.out.two_le; omega
    refine ⟨hfin.isUnit.unit, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← orderOf_units, IsUnit.unit_spec]; exact hu

theorem main_coeff :
    ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) 1 =
      (((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
  have hK : ∀ d ∈ (p - 1).divisors, cK p ((p - 1) / d) 1 =
      (((#(univ.filter (fun b : ZMod p => b ^ ((p - 1) / d) = 1)) : ℝ) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
    intro d hd
    simp only [cK]
    have hone : ∀ b ∈ univ.filter (fun b : ZMod p => b ^ ((p - 1) / d) = 1),
        (1 : DirichletCharacter ℂ p) b⁻¹ = 1 := by
      intro b hb
      have hb' : b ^ ((p - 1) / d) = 1 := (Finset.mem_filter.mp hb).2
      have hb'' : (b⁻¹) ^ ((p - 1) / d) = 1 := by rw [inv_pow, hb', inv_one]
      exact MulChar.one_apply (IsUnit.of_pow_eq_one hb'' (div_ne_zero_of_mem hd))
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hu : ∀ u : ZMod p, ((if orderOf u = p - 1 then 1 else 0 : ℕ) : ℝ) =
      ∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((if u ^ ((p - 1) / d) = 1 then 1 else 0 : ℕ) : ℝ) := by
    intro u
    have := order_indicator u
    push_cast
    exact this
  have hcount : ((Nat.totient (p - 1) : ℕ) : ℝ) = ∑ d ∈ (p - 1).divisors,
      (ArithmeticFunction.moebius d : ℝ) *
        (#(univ.filter (fun b : ZMod p => b ^ ((p - 1) / d) = 1)) : ℝ) := by
    rw [← card_primitive, Finset.card_filter, Nat.cast_sum,
      Finset.sum_congr rfl (fun u _ => hu u), Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun d hd => by rw [hK d hd]), hcount]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem charSum_one (Y : ℕ) :
    charSum p Y 1 = ((#{a ∈ Icc 1 Y | ¬ p ∣ a} : ℕ) : ℂ) := by
  simp only [charSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p ∣ a
  · have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr h
    rw [h0, MulChar.map_zero, ite_eq_right (not_not.mpr h), Nat.cast_zero]
  · have hu : IsUnit (a : ZMod p) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      exact h ((ZMod.natCast_eq_zero_iff a p).mp h0)
    rw [MulChar.one_apply hu, ite_eq_left h, Nat.cast_one]

theorem count_close (Y : ℕ) :
    |(#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ) -
        (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) * Y|
      ≤ ∑ χ ∈ nontriv p, wt p χ * ‖charSum p Y χ‖ +
        #{a ∈ Icc 1 Y | p ∣ a} := by
  have hpos := p_sub_one_pos (p := p)
  set w : ℝ := (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) with hw
  have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hpos.le
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one hpos]
    have := Nat.totient_le (p - 1)
    have h' : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
    rw [← h']; exact_mod_cast this
  set N : ℝ := (#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)
  set S1 : ℝ := (#{a ∈ Icc 1 Y | ¬ p ∣ a} : ℝ)
  set D1 : ℝ := (#{a ∈ Icc 1 Y | p ∣ a} : ℝ)
  have hsplit : S1 + D1 = Y := by
    have := Finset.card_filter_add_card_filter_not (s := Icc 1 Y) (fun a => p ∣ a)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    simp only [S1, D1]
    exact_mod_cast (by omega : #{a ∈ Icc 1 Y | ¬ p ∣ a} + #{a ∈ Icc 1 Y | p ∣ a} = Y)
  have herr : |N - w * S1| ≤ ∑ χ ∈ nontriv p,
      wt p χ * ‖charSum p Y χ‖ := by
    have h := count_eq (p := p) Y
    rw [sum_univ_split, main_coeff, charSum_one] at h
    have hc : ((N - w * S1 : ℝ) : ℂ) = ∑ χ ∈ nontriv p,
        (∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℂ) * cK p ((p - 1) / d) χ) *
          charSum p Y χ := by
      simp only [N, w, S1]
      push_cast at h ⊢
      linear_combination h
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖cK p ((p - 1) / d) χ‖
        ≤ 1 * ‖cK p ((p - 1) / d) χ‖ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
      _ = ‖cK p ((p - 1) / d) χ‖ := one_mul _
  have hD : |w * S1 - w * Y| ≤ D1 := by
    rw [← hsplit, ← mul_sub, abs_mul, abs_of_nonneg hw0, show S1 - (S1 + D1) = -D1 by ring,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    calc w * D1 ≤ 1 * D1 := mul_le_mul_of_nonneg_right hw1 (Nat.cast_nonneg _)
      _ = D1 := one_mul _
  calc |N - w * Y| = |(N - w * S1) + (w * S1 - w * Y)| := by ring_nf
    _ ≤ |N - w * S1| + |w * S1 - w * Y| := abs_add_le _ _
    _ ≤ _ := add_le_add herr hD

end PrimitiveRoot

theorem prod_mem_Ico {Y r : ℕ} {f : Fin r → ℕ}
    (hf : f ∈ Fintype.piFinset fun _ : Fin r => Icc 1 Y) : ∏ i, f i ∈ Ico 1 (1 + Y ^ r) := by
  rw [Fintype.mem_piFinset] at hf
  rw [Finset.mem_Ico]
  have h1 : 0 < ∏ i, f i := Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (hf i)).1
  have h2 : ∏ i, f i ≤ ∏ _i : Fin r, Y :=
    Finset.prod_le_prod fun i _ => (Finset.mem_Icc.mp (hf i)).2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem pow_charSum {p : ℕ} (χ : DirichletCharacter ℂ p) (Y r : ℕ) :
    charSum p Y χ ^ r = ∑ n ∈ Ico 1 (1 + Y ^ r), (cnt Y r n : ℂ) * χ (n : ZMod p) := by
  have h1 : charSum p Y χ ^ r = ∏ _i : Fin r, ∑ a ∈ Icc 1 Y, χ (a : ZMod p) := by
    simp [charSum]
  rw [h1, Finset.prod_univ_sum]
  have h2 : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 Y),
      ∏ i, χ ((f i : ℕ) : ZMod p) = χ ((∏ i, f i : ℕ) : ZMod p) := by
    intro f _
    rw [Nat.cast_prod, map_prod]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_fiberwise_of_maps_to (fun f hf => prod_mem_Ico hf)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2]), Finset.sum_const,
    nsmul_eq_mul]
  rfl

theorem euclid_split : ∀ (n : ℕ) (b : Fin n → ℕ) (a : ℕ), a ∣ ∏ j, b j →
    ∃ e : Fin n → ℕ, (∀ j, e j ∣ b j) ∧ ∏ j, e j = a := by
  intro n
  induction n with
  | zero =>
    intro b a h
    refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h ⊢
    exact (Nat.dvd_one.mp h).symm
  | succ n ih =>
    intro b a h
    rw [Fin.prod_univ_succ] at h
    obtain ⟨a1, a2, h1, h2, rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨e, he, hprod⟩ := ih (fun j => b j.succ) a2 h2
    refine ⟨Fin.cons a1 e, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using h1
      · simpa using he j
    · rw [Fin.prod_univ_succ]; simp [hprod]

theorem matrix_split : ∀ (m n : ℕ) (a : Fin m → ℕ) (b : Fin n → ℕ), (∀ i, 0 < a i) →
    ∏ i, a i = ∏ j, b j →
    ∃ D : Fin m → Fin n → ℕ, (∀ i, ∏ j, D i j = a i) ∧ (∀ j, ∏ i, D i j = b j) := by
  intro m
  induction m with
  | zero =>
    intro n a b _ h
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun j => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h ⊢
    have : b j ∣ ∏ j, b j := Finset.dvd_prod_of_mem b (Finset.mem_univ j)
    rw [← h] at this
    exact (Nat.dvd_one.mp this).symm
  | succ m ih =>
    intro n a b ha h
    rw [Fin.prod_univ_succ] at h
    obtain ⟨e, he, hprod⟩ := euclid_split n b (a 0) ⟨_, h.symm⟩
    have hrest : ∏ i : Fin m, a i.succ = ∏ j, b j / e j := by
      have hb : ∏ j, b j = a 0 * ∏ j, b j / e j := by
        rw [← hprod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => (Nat.mul_div_cancel' (he j)).symm
      exact Nat.eq_of_mul_eq_mul_left (ha 0) (h.trans hb)
    obtain ⟨D, hD1, hD2⟩ := ih n (fun i => a i.succ) (fun j => b j / e j) (fun i => ha _) hrest
    refine ⟨(Fin.cons e D : Fin (m + 1) → Fin n → ℕ), fun i => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hprod
      · simpa using hD1 i
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hD2 j]
      exact Nat.mul_div_cancel' (he j)

theorem rows_card (Y r : ℕ) :
    (#((Fintype.piFinset fun _ : Fin r => Icc 1 Y).filter fun f => ∏ i, f i ≤ Y) : ℝ) ≤
      Y * Hsum Y ^ r := by
  rw [Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 Y),
      ((if ∏ i, f i ≤ Y then 1 else 0 : ℕ) : ℝ) ≤ (Y : ℝ) * ∏ i, (1 : ℝ) / f i := by
    intro f hf
    have hpos : ∀ i, (0 : ℝ) < f i := fun i => by
      have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1
      exact_mod_cast this
    have hprod : (0 : ℝ) < ∏ i, (f i : ℝ) := Finset.prod_pos fun i _ => hpos i
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← mul_div_assoc, mul_one]
    split_ifs with h
    · rw [Nat.cast_one, le_div_iff₀ hprod, one_mul]
      exact_mod_cast h
    · rw [Nat.cast_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  have hps := Finset.prod_univ_sum (fun _ : Fin r => Icc 1 Y) (fun _ a => (1 : ℝ) / a)
  rw [← Finset.mul_sum, ← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem energy (Y r : ℕ) :
    ∑ n ∈ Ico 1 (1 + Y ^ r), ((cnt Y r n : ℝ)) ^ 2 ≤ ((Y : ℝ) * Hsum Y ^ r) ^ r := by
  set P := Fintype.piFinset fun _ : Fin r => Icc 1 Y with hP
  set R := P.filter fun f => ∏ i, f i ≤ Y with hR
  set T := (P ×ˢ P).filter fun x => ∏ i, x.1 i = ∏ i, x.2 i with hT
  have h1 : ∑ n ∈ Ico 1 (1 + Y ^ r), cnt Y r n ^ 2 = #T := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => ∏ i, x.1 i) (t := Ico 1 (1 + Y ^ r))]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, cnt, ← Finset.card_product]
      congr 1
      ext ⟨f, g⟩
      simp only [T, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hf, hn⟩, hg, hn'⟩; exact ⟨⟨⟨hf, hg⟩, hn.trans hn'.symm⟩, hn⟩
      · rintro ⟨⟨⟨hf, hg⟩, hfg⟩, hn⟩; exact ⟨⟨hf, hn⟩, hg, hfg.symm.trans hn⟩
    · intro x hx
      exact prod_mem_Ico (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  have h2 : #T ≤ #R ^ r := by
    have hs := Finset.card_le_card_of_surjOn (s := Fintype.piFinset fun _ : Fin r => R) (t := T)
      (fun D => ((fun i => ∏ j, D i j), (fun j => ∏ i, D i j))) ?_
    · simpa [Fintype.card_piFinset] using hs
    · intro x hx
      obtain ⟨f, g⟩ := x
      simp only [T, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx
      obtain ⟨⟨hf, hg⟩, hfg⟩ := hx
      have hf' := Fintype.mem_piFinset.mp hf
      have hfpos : ∀ i, 0 < f i := fun i => (Finset.mem_Icc.mp (hf' i)).1
      obtain ⟨D, hD1, hD2⟩ := matrix_split r r f g hfpos hfg
      refine ⟨D, ?_, ?_⟩
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        simp only [R, P, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j => ?_, by rw [hD1 i]; exact (Finset.mem_Icc.mp (hf' i)).2⟩
        have hdvd : D i j ∣ f i := hD1 i ▸ Finset.dvd_prod_of_mem (D i) (Finset.mem_univ j)
        have hle := Nat.le_of_dvd (hfpos i) hdvd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (hfpos i),
          hle.trans (Finset.mem_Icc.mp (hf' i)).2⟩
      · simp only [Prod.mk.injEq]
        exact ⟨funext hD1, funext hD2⟩
  have h3 : ∑ n ∈ Ico 1 (1 + Y ^ r), ((cnt Y r n : ℝ)) ^ 2 ≤ (#R : ℝ) ^ r := by
    have : (∑ n ∈ Ico 1 (1 + Y ^ r), cnt Y r n ^ 2 : ℕ) ≤ #R ^ r := h1 ▸ h2
    exact_mod_cast this
  exact h3.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (rows_card Y r) r)


def primesIn (X : ℕ) : Finset ℕ := (Icc 2 X).filter Nat.Prime

theorem mem_primesIn {X p : ℕ} : p ∈ primesIn X ↔ (2 ≤ p ∧ p ≤ X) ∧ p.Prime := by
  simp [primesIn]

theorem harm_le (n : ℕ) : ∑ d ∈ Icc 1 n, (1 : ℝ) / d ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

theorem isPrimitive_of_ne_one {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ (DirichletCharacter.conductor_dvd_level χ) with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h) hχ
  · exact h

theorem sieve_bound (X Y r : ℕ) :
    ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
      ‖charSum p Y χ‖ ^ (2 * r) ≤
    (((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) * ∑ n ∈ Ico 1 (1 + Y ^ r), ((cnt Y r n : ℝ)) ^ 2 := by
  classical
  have LS := Conjectures.Goldbach.SharpMultiplicativeLargeSieve 1 (Y ^ r) X
    (fun n => (cnt Y r n : ℂ))
  have hR : ∑ n ∈ Ico 1 (1 + Y ^ r), ‖(cnt Y r n : ℂ)‖ ^ 2 =
      ∑ n ∈ Ico 1 (1 + Y ^ r), ((cnt Y r n : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun n _ => by rw [Complex.norm_natCast]
  rw [hR] at LS
  refine le_trans ?_ LS
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := primesIn X) ?_ ?_)
  · refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesIn.mp hp).2
    have h1 : (1 : ℝ) ≤ (p : ℝ) / (Nat.totient p : ℝ) := by
      rw [Nat.totient_prime hpp]
      have h2 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have := hpp.two_le
        exact_mod_cast (by omega : 0 < p - 1)
      rw [one_le_div h2]
      exact_mod_cast Nat.sub_le p 1
    have hF : ∀ χ ∈ nontriv p, ‖charSum p Y χ‖ ^ (2 * r) =
        ‖∑ n ∈ Ico 1 (1 + Y ^ r), (cnt Y r n : ℂ) * χ (n : ZMod p)‖ ^ 2 := by
      intro χ _
      rw [← pow_charSum, norm_pow, ← pow_mul]
      ring_nf
    rw [Finset.sum_congr rfl hF]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity) h1)
    intro χ hχ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, isPrimitive_of_ne_one hpp χ (mem_nontriv.mp hχ)⟩
  · intro p hp
    have := (mem_primesIn.mp hp).1
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  · intro q _ _
    positivity

theorem sum_card_divisors (X : ℕ) :
    ∑ m ∈ Icc 1 X, (#m.divisors : ℝ) ≤ X * (1 + Real.log X) := by
  have h1 : ∀ m ∈ Icc 1 X, #m.divisors = #{d ∈ Icc 1 X | d ∣ m} := by
    intro m hm
    have hm := Finset.mem_Icc.mp hm
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hm.2⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  have h2 : ∑ m ∈ Icc 1 X, #m.divisors = ∑ d ∈ Icc 1 X, X / d := by
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.card_filter, ← Nat.Ioc_filter_dvd_card_eq_div]
    congr 1
  have h3 : (∑ m ∈ Icc 1 X, (#m.divisors : ℝ)) = ((∑ d ∈ Icc 1 X, X / d : ℕ) : ℝ) := by
    rw [← h2]; push_cast; rfl
  rw [h3, Nat.cast_sum]
  calc ∑ d ∈ Icc 1 X, ((X / d : ℕ) : ℝ) ≤ ∑ d ∈ Icc 1 X, (X : ℝ) / d :=
        Finset.sum_le_sum fun d _ => Nat.cast_div_le
    _ = X * ∑ d ∈ Icc 1 X, (1 : ℝ) / d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
    _ ≤ X * (1 + Real.log X) := mul_le_mul_of_nonneg_left (harm_le X) (Nat.cast_nonneg _)

theorem sum_divisors_primes (X : ℕ) :
    ∑ p ∈ primesIn X, (#(p - 1).divisors : ℝ) ≤ ∑ m ∈ Icc 1 X, (#m.divisors : ℝ) := by
  have himg := Finset.sum_image (s := primesIn X) (g := fun p => p - 1)
    (f := fun m => (#m.divisors : ℝ)) (fun a ha b hb h => by
      have h1 := (mem_primesIn.mp ha).1
      have h2 := (mem_primesIn.mp hb).1
      simp only at h
      omega)
  rw [← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro m hm
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
  have := (mem_primesIn.mp hp).1
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem global_err (X Y r : ℕ) (hr : 1 ≤ r) :
    ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
        wt' p χ * ‖charSum p Y χ‖ ≤
      ((X : ℝ) * (1 + Real.log X)) ^ (1 - ((2 * r : ℕ) : ℝ)⁻¹) *
      ((1 + Real.log X) * ((((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) *
        ((Y : ℝ) * Hsum Y ^ r) ^ r)) ^ ((2 * r : ℕ) : ℝ)⁻¹ := by
  have hq : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
  have hlogX : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  set I := (primesIn X).sigma fun p => nontriv p with hI
  have hs := Finset.sum_sigma (primesIn X) (fun p => nontriv p)
    (fun x => wt' x.1 x.2 * ‖charSum x.1 Y x.2‖)
  simp only at hs
  rw [← hs]
  have H := Real.inner_le_weight_mul_Lp_of_nonneg I hq (fun x => wt' x.1 x.2)
    (fun x => ‖charSum x.1 Y x.2‖) (fun x => wt'_nonneg _) (fun x => norm_nonneg _)
  refine H.trans ?_
  have hW : ∑ x ∈ I, wt' x.1 x.2 ≤ X * (1 + Real.log X) := by
    rw [hI, Finset.sum_sigma]
    refine le_trans ?_ ((sum_divisors_primes X).trans (sum_card_divisors X))
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesIn.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    calc ∑ χ ∈ nontriv p, wt' p χ
        ≤ ∑ χ : DirichletCharacter ℂ p, wt' p χ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => wt'_nonneg _)
      _ = ∑ χ : DirichletCharacter ℂ p, wt p χ := Finset.sum_congr rfl fun χ _ => wt'_eq χ
      _ = _ := sum_wt
  have hS : ∑ x ∈ I, wt' x.1 x.2 * ‖charSum x.1 Y x.2‖ ^ ((2 * r : ℕ) : ℝ) ≤
      (1 + Real.log X) * ((((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) * ((Y : ℝ) * Hsum Y ^ r) ^ r) := by
    rw [hI, Finset.sum_sigma]
    calc ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
          wt' p χ * ‖charSum p Y χ‖ ^ ((2 * r : ℕ) : ℝ)
        ≤ ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
          (1 + Real.log X) * ‖charSum p Y χ‖ ^ (2 * r) := by
          refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun χ _ => ?_
          have hp' := mem_primesIn.mp hp
          have : Fact p.Prime := ⟨hp'.2⟩
          rw [Real.rpow_natCast, wt'_eq]
          refine mul_le_mul_of_nonneg_right ((wt_le χ).trans ?_) (by positivity)
          have h1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
          have h2 : ((p - 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast (by omega : p - 1 ≤ X)
          linarith [Real.log_le_log h1 h2]
      _ = (1 + Real.log X) * ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
          ‖charSum p Y χ‖ ^ (2 * r) := by
          simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((sieve_bound X Y r).trans
          (mul_le_mul_of_nonneg_left (energy Y r) (by positivity))) (by positivity)
  have hexp : 0 ≤ 1 - ((2 * r : ℕ) : ℝ)⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hq
  refine mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => wt'_nonneg _) hW hexp)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
      mul_nonneg (wt'_nonneg _) (by positivity)) hS (by positivity))
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (wt'_nonneg _) (by positivity)) _)
    (Real.rpow_nonneg (by positivity) _)

/-! ## Primes in progressions under GRH -/

noncomputable def thetaAP (X k : ℕ) : ℝ :=
  ∑ p ∈ (primesIn X).filter (fun p => k ∣ p - 1), Real.log p

theorem nonprime_vonMangoldt (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ (range (X + 1)).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m ≤
      2 * Real.sqrt X * Real.log X := by
  have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (X : ℝ)) (by exact_mod_cast hX)
  have hψ : Chebyshev.psi X = ∑ m ∈ Ioc 0 X, ArithmeticFunction.vonMangoldt m := by
    simp only [Chebyshev.psi, Nat.floor_natCast]
  have hθ : Chebyshev.theta X =
      ∑ m ∈ (Ioc 0 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt m := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    exact Finset.sum_congr rfl fun m hm =>
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (Ioc 0 X) Nat.Prime
    (fun m => ArithmeticFunction.vonMangoldt m)
  have hrange : (range (X + 1)).filter (fun m => ¬ m.Prime) =
      insert 0 ((Ioc 0 X).filter (fun m => ¬ m.Prime)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos m with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, by omega⟩, h2⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h; exact ⟨by omega, Nat.not_prime_zero⟩
      · exact ⟨by omega, h3⟩
  rw [hrange, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [abs_le] at h
  linarith [h.2]

theorem thetaAP_bound : ∃ C : ℝ, 0 < C ∧ ∀ X k : ℕ, 2 ≤ X → 1 ≤ k →
    |thetaAP X k - (X : ℝ) / (Nat.totient k : ℝ)| ≤
      C * Real.sqrt X * Real.log (2 * k * X) ^ 2 + 2 * Real.sqrt X * Real.log X := by
  obtain ⟨C, hC, hG⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C, hC, fun X k hX hk => ?_⟩
  have h := hG k 1 X hk (Nat.coprime_one_left k) hX
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((range (X + 1)).filter (fun m => m % k = 1 % k)) Nat.Prime
    (fun m => ArithmeticFunction.vonMangoldt m)
  have hset : ((range (X + 1)).filter (fun m => m % k = 1 % k)).filter Nat.Prime =
      (primesIn X).filter (fun p => k ∣ p - 1) := by
    ext m
    simp only [primesIn, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm, hmod⟩, hpr⟩
      refine ⟨⟨⟨hpr.two_le, by omega⟩, hpr⟩, ?_⟩
      exact (Nat.modEq_iff_dvd' hpr.one_le).mp hmod.symm
    · rintro ⟨⟨⟨h2, hmX⟩, hpr⟩, hdvd⟩
      exact ⟨⟨by omega, ((Nat.modEq_iff_dvd' hpr.one_le).mpr hdvd).symm⟩, hpr⟩
  have hθ : ∑ m ∈ ((range (X + 1)).filter (fun m => m % k = 1 % k)).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt m = thetaAP X k := by
    rw [hset, thetaAP]
    exact Finset.sum_congr rfl fun m hm => ArithmeticFunction.vonMangoldt_apply_prime
      (mem_primesIn.mp (Finset.mem_filter.mp hm).1).2
  have hnp0 : 0 ≤ ∑ m ∈ ((range (X + 1)).filter (fun m => m % k = 1 % k)).filter
      (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m :=
    Finset.sum_nonneg fun m _ => ArithmeticFunction.vonMangoldt_nonneg
  have hnp1 : ∑ m ∈ ((range (X + 1)).filter (fun m => m % k = 1 % k)).filter
      (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m ≤ 2 * Real.sqrt X * Real.log X := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun m _ _ => ArithmeticFunction.vonMangoldt_nonneg)) (nonprime_vonMangoldt X (by omega))
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1.1, hm.2⟩
  rw [hθ] at hsplit
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

noncomputable def thetaW (h : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors, h k

theorem machinery (C : ℝ) (hC : 0 < C) (hθ : ∀ X k : ℕ, 2 ≤ X → 1 ≤ k →
      |thetaAP X k - (X : ℝ) / (Nat.totient k : ℝ)| ≤
        C * Real.sqrt X * Real.log (2 * k * X) ^ 2 + 2 * Real.sqrt X * Real.log X)
    (h : ℕ → ℝ) (hh : ∀ k, 1 ≤ k → |h k| ≤ 1 / k) (X K : ℕ) (hX : 2 ≤ X) (hK : 1 ≤ K) :
    |thetaW h X - X * ∑ k ∈ Icc 1 K, h k / Nat.totient k| ≤
      Real.log X * (X * (1 + Real.log X)) / K +
        (1 + Real.log K) * (C * Real.sqrt X * Real.log (2 * K * X) ^ 2 +
          2 * Real.sqrt X * Real.log X) := by
  have hlogX : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hT : thetaW h X =
      ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (· ≤ K), h k +
      ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k := by
    rw [thetaW, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  have hswap : ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (· ≤ K), h k =
      ∑ k ∈ Icc 1 K, h k * thetaAP X k := by
    simp only [Finset.mul_sum, thetaAP]
    rw [Finset.sum_comm' (t' := Icc 1 K) (s' := fun k => (primesIn X).filter (fun p => k ∣ p - 1))]
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
    · intro p k
      simp only [primesIn, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨h2, hX'⟩, hpr⟩, ⟨hdvd, hne⟩, hkK⟩
        exact ⟨⟨⟨⟨h2, hX'⟩, hpr⟩, hdvd⟩, Nat.pos_of_dvd_of_pos hdvd (by omega), hkK⟩
      · rintro ⟨⟨⟨⟨h2, hX'⟩, hpr⟩, hdvd⟩, hk1, hkK⟩
        exact ⟨⟨⟨h2, hX'⟩, hpr⟩, ⟨hdvd, by omega⟩, hkK⟩
  set B := C * Real.sqrt X * Real.log (2 * K * X) ^ 2 + 2 * Real.sqrt X * Real.log X with hB
  have hB0 : 0 ≤ B := by positivity
  have hT1 : |∑ k ∈ Icc 1 K, h k * thetaAP X k - X * ∑ k ∈ Icc 1 K, h k / Nat.totient k| ≤
      (1 + Real.log K) * B := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Icc 1 K,
        |h k * thetaAP X k - X * (h k / Nat.totient k)| ≤ (1 / k) * B := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkK := (Finset.mem_Icc.mp hk).2
      rw [show h k * thetaAP X k - X * (h k / Nat.totient k) =
        h k * (thetaAP X k - X / Nat.totient k) by ring, abs_mul]
      refine mul_le_mul (hh k hk1) ((hθ X k hX hk1).trans ?_) (abs_nonneg _) (by positivity)
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkKR : (k : ℝ) ≤ K := by exact_mod_cast hkK
      have h1 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
      have hlog : Real.log (2 * k * X) ≤ Real.log (2 * K * X) :=
        Real.log_le_log (by linarith) (by nlinarith)
      have h0 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg h1
      have hsq : Real.log (2 * k * X) ^ 2 ≤ Real.log (2 * K * X) ^ 2 := pow_le_pow_left₀ h0 hlog 2
      have hC' : 0 ≤ C * Real.sqrt X := by positivity
      rw [hB]
      linarith [mul_le_mul_of_nonneg_left hsq hC']
    calc |∑ k ∈ Icc 1 K, (h k * thetaAP X k - X * (h k / Nat.totient k))|
        ≤ ∑ k ∈ Icc 1 K, |h k * thetaAP X k - X * (h k / Nat.totient k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 K, (1 / k) * B := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Icc 1 K, (1 : ℝ) / k) * B := by rw [Finset.sum_mul]
      _ ≤ (1 + Real.log K) * B := mul_le_mul_of_nonneg_right (harm_le K) hB0
  have hT2 : |∑ p ∈ primesIn X, Real.log p *
      ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k| ≤
      Real.log X * (X * (1 + Real.log X)) / K := by
    calc _ ≤ ∑ p ∈ primesIn X, |Real.log p *
            ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ primesIn X, Real.log X * ((#(p - 1).divisors : ℝ) / K) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := mem_primesIn.mp hp
          rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
          refine mul_le_mul (Real.log_le_log (by exact_mod_cast hp'.2.pos)
            (by exact_mod_cast hp'.1.2)) ?_ (abs_nonneg _) hlogX
          calc |∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k|
              ≤ ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), |h k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), (1 : ℝ) / K := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk' := Finset.mem_filter.mp hk
                have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk'.1
                refine (hh k hk1).trans ?_
                apply one_div_le_one_div_of_le hKpos
                exact_mod_cast (by omega : K ≤ k)
            _ ≤ ∑ k ∈ (p - 1).divisors, (1 : ℝ) / K :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ = (#(p - 1).divisors : ℝ) / K := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = Real.log X / K * ∑ p ∈ primesIn X, (#(p - 1).divisors : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.log X / K * (X * (1 + Real.log X)) :=
          mul_le_mul_of_nonneg_left ((sum_divisors_primes X).trans (sum_card_divisors X))
            (by positivity)
      _ = _ := by ring
  rw [hT, hswap]
  have := abs_add_le (∑ k ∈ Icc 1 K, h k * thetaAP X k - X * ∑ k ∈ Icc 1 K, h k / Nat.totient k)
    (∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k)
  rw [show ∑ k ∈ Icc 1 K, h k * thetaAP X k +
      ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k -
      X * ∑ k ∈ Icc 1 K, h k / Nat.totient k =
      (∑ k ∈ Icc 1 K, h k * thetaAP X k - X * ∑ k ∈ Icc 1 K, h k / Nat.totient k) +
      ∑ p ∈ primesIn X, Real.log p * ∑ k ∈ (p - 1).divisors.filter (fun k => ¬ k ≤ K), h k by
    ring]
  linarith

/-! ## The weights `φ(m)/m` -/

noncomputable def invFun : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

theorem invFun_apply (n : ℕ) : invFun n = (n : ℝ)⁻¹ := rfl

theorem invFun_mult : invFun.IsMultiplicative := by
  refine ⟨by simp [invFun_apply], fun {m n} _ => ?_⟩
  simp only [invFun_apply, Nat.cast_mul, mul_inv]

theorem totient_div_eq_prod (m : ℕ) (hm : m ≠ 0) :
    (Nat.totient m : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h2 := Nat.totient_eq_mul_prod_factors m
  have h2' : (Nat.totient m : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h2
    push_cast at this
    exact this
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [h2', mul_div_cancel_left₀ _ hm']

theorem sum_moebius_div (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d = (Nat.totient m : ℝ) / m := by
  have h1 := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub invFun invFun_mult hm
  simp only [invFun_apply] at h1
  rw [totient_div_eq_prod m hm, h1]
  exact Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]

theorem prod_one_sub_ge (s : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hxa0 := h0 a (Finset.mem_insert_self a s)
    have hxa1 := h1 a (Finset.mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hxa1), mul_nonneg hxa0 hS]

theorem totient_ratio_ge (m : ℕ) (hm : m ≠ 0) :
    1 - ∑ q ∈ m.primeFactors, (1 : ℝ) / q ≤ (Nat.totient m : ℝ) / m := by
  rw [totient_div_eq_prod m hm]
  simp only [one_div]
  refine prod_one_sub_ge _ _ (fun q _ => by positivity) (fun q hq => ?_)
  have := (Nat.prime_of_mem_primeFactors hq).one_le
  exact inv_le_one_of_one_le₀ (by exact_mod_cast this)

theorem totient_ratio_le_half (m : ℕ) (hm : m ≠ 0) (h2 : 2 ∣ m) :
    (Nat.totient m : ℝ) / m ≤ 1 / 2 := by
  rw [totient_div_eq_prod m hm]
  have h2m : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hm⟩
  rw [← Finset.mul_prod_erase _ _ h2m]
  have hrest : ∏ p ∈ m.primeFactors.erase 2, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast this)
      linarith
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hrest0 : 0 ≤ ∏ p ∈ m.primeFactors.erase 2, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast this)
    linarith
  norm_num
  nlinarith

theorem totient_ratio_le_one (m : ℕ) : (Nat.totient m : ℝ) / m ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [div_le_one (by exact_mod_cast hm)]
  exact_mod_cast Nat.totient_le m

/-! ## Two arithmetic weights -/

noncomputable def h1 (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ) / k

noncomputable def h2 (k : ℕ) : ℝ := if k = 1 then 1 else if k.Prime then -1 / (k : ℝ) else 0

theorem h1_bound (k : ℕ) (hk : 1 ≤ k) : |h1 k| ≤ 1 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [h1, abs_div, abs_of_pos hkR]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
    hkR.le

theorem h2_bound (k : ℕ) (hk : 1 ≤ k) : |h2 k| ≤ 1 / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold h2
  split_ifs with ha hb
  · subst ha; simp
  · rw [abs_div, abs_neg, abs_one, abs_of_pos hkR]
  · simp only [abs_zero]; positivity

theorem h1_sum (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ m.divisors, h1 k = (Nat.totient m : ℝ) / m := sum_moebius_div m hm

theorem h2_sum (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ m.divisors, h2 k = 1 - ∑ q ∈ m.primeFactors, (1 : ℝ) / q := by
  have hsplit : ∀ k, h2 k = (if k = 1 then 1 else 0) + (if k.Prime then -1 / (k : ℝ) else 0) := by
    intro k
    unfold h2
    by_cases ha : k = 1
    · subst ha; simp [Nat.not_prime_one]
    · simp [ha]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' _ 1, ite_eq_left (Nat.one_mem_divisors.mpr hm), ← Finset.sum_filter]
  have hpf : m.divisors.filter Nat.Prime = m.primeFactors := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    tauto
  rw [hpf, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun q _ => by ring)

theorem w_ge (m : ℕ) (hm : m ≠ 0) : ∑ k ∈ m.divisors, h2 k ≤ ∑ k ∈ m.divisors, h1 k := by
  rw [h2_sum m hm, h1_sum m hm]
  exact totient_ratio_ge m hm

/-! ## The Artin constant -/

noncomputable def gA (k : ℕ) : ℝ := h1 k / Nat.totient k

noncomputable def CA : ℝ := ∑' k, gA k

theorem two_totient_sq (n : ℕ) (hn : 0 < n) : n ≤ 2 * Nat.totient n ^ 2 := by
  have h1 := Nat.totient_mul_prod_primeFactors n
  set R := ∏ p ∈ n.primeFactors, p with hRdef
  set Q := ∏ p ∈ n.primeFactors, (p - 1) with hQdef
  have hR : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hRn : R ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hRQ : R ≤ 2 * Q ^ 2 := by
    have hle : ∏ p ∈ n.primeFactors, p ≤
        ∏ p ∈ n.primeFactors, ((if p = 2 then 2 else 1) * (p - 1) ^ 2) := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      split_ifs with h2
      · subst h2; norm_num
      · have := hpp.two_le
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have hq : 2 ≤ q := by omega
        simp only [Nat.add_sub_cancel, one_mul]
        nlinarith
    calc R ≤ _ := hle
      _ = (∏ p ∈ n.primeFactors, (if p = 2 then 2 else 1)) * Q ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ ≤ 2 * Q ^ 2 := by
          apply Nat.mul_le_mul_right
          rw [Finset.prod_ite_eq']
          split_ifs <;> norm_num
  have key : n * n * R ≤ 2 * Nat.totient n ^ 2 * R * R := by
    calc n * n * R ≤ n * n * (2 * Q ^ 2) := Nat.mul_le_mul_left _ hRQ
      _ = 2 * (n * Q) ^ 2 := by ring
      _ = 2 * (Nat.totient n * R) ^ 2 := by rw [h1]
      _ = 2 * Nat.totient n ^ 2 * R * R := by ring
  have key2 : n * n ≤ 2 * Nat.totient n ^ 2 * R := Nat.le_of_mul_le_mul_right key hR
  have key3 : n * n ≤ 2 * Nat.totient n ^ 2 * n := key2.trans (Nat.mul_le_mul_left _ hRn)
  exact Nat.le_of_mul_le_mul_right key3 hn

theorem gA_bound (k : ℕ) : |gA k| ≤ 2 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [gA, h1]
  have hφ : 0 < Nat.totient k := Nat.totient_pos.mpr hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hφR : (0 : ℝ) < Nat.totient k := by exact_mod_cast hφ
  have hsq : Real.sqrt k ≤ 2 * Nat.totient k := by
    have h2 := two_totient_sq k hk
    have h3 : (k : ℝ) ≤ (2 * (Nat.totient k : ℝ)) ^ 2 := by
      have : (k : ℝ) ≤ 2 * (Nat.totient k : ℝ) ^ 2 := by exact_mod_cast h2
      nlinarith
    calc Real.sqrt k ≤ Real.sqrt ((2 * (Nat.totient k : ℝ)) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * Nat.totient k := Real.sqrt_sq (by positivity)
  have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkR, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
  have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [gA, h1, abs_div, abs_div, abs_of_pos hkR, abs_of_pos hφR, div_div]
  calc |(ArithmeticFunction.moebius k : ℝ)| / (k * Nat.totient k)
      ≤ 1 / (k * Nat.totient k) := div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 2 * (k * Real.sqrt k)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hsq hkR.le]

theorem gA_summable : Summable gA := by
  refine Summable.of_norm_bounded ((Real.summable_nat_rpow_inv.mpr
    (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2) fun k => ?_
  rw [Real.norm_eq_abs]
  exact gA_bound k

theorem tendsto_partial_CA :
    Filter.Tendsto (fun K : ℕ => ∑ k ∈ Icc 1 K, gA k) Filter.atTop (nhds CA) := by
  have h := gA_summable.hasSum.tendsto_sum_nat
  have heq : ∀ K : ℕ, ∑ k ∈ range (K + 1), gA k = ∑ k ∈ Icc 1 K, gA k := by
    intro K
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), show gA 0 = 0 by simp [gA, h1],
      zero_add]
    rfl
  have h' := h.comp (Filter.tendsto_add_atTop_nat 1)
  refine h'.congr fun K => ?_
  simp only [Function.comp]
  exact heq K

/-! ## Counting helpers -/

theorem swap_count (X Y : ℕ) :
    ∑ a ∈ Icc 1 Y, (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ) =
      ∑ p ∈ primesIn X, (#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, primesIn]
  conv_lhs => rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp]
    exact Finset.sum_congr rfl fun a _ => by simp [hp]
  · rw [ite_eq_right hp]
    simp [hp]

theorem sum_div_count (X Y : ℕ) :
    ∑ p ∈ primesIn X, (#{a ∈ Icc 1 Y | p ∣ a} : ℝ) ≤ (Y : ℝ) * Y := by
  have h : ∑ p ∈ primesIn X, #{a ∈ Icc 1 Y | p ∣ a} ≤ Y * Y := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ a ∈ Icc 1 Y, ∑ p ∈ primesIn X, (if p ∣ a then 1 else 0)
        ≤ ∑ a ∈ Icc 1 Y, Y := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' := Finset.mem_Icc.mp ha
          rw [← Finset.card_filter]
          calc #{p ∈ primesIn X | p ∣ a} ≤ #a.divisors := Finset.card_le_card (fun p hp => by
                  rw [Nat.mem_divisors]; exact ⟨(Finset.mem_filter.mp hp).2, by omega⟩)
            _ ≤ a := Nat.card_divisors_le_self a
            _ ≤ Y := ha'.2
      _ = Y * Y := by simp
  exact_mod_cast h

noncomputable def Pw (X : ℕ) : ℝ := ∑ p ∈ primesIn X, (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)

theorem assembly (X Y : ℕ) :
    |∑ p ∈ primesIn X, (#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ) - Y * Pw X| ≤
      ∑ p ∈ primesIn X, ∑ χ ∈ nontriv p,
        wt' p χ * ‖charSum p Y χ‖ + (Y : ℝ) * Y := by
  rw [Pw, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (sum_div_count X Y))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have : Fact p.Prime := ⟨(mem_primesIn.mp hp).2⟩
  have hc := count_close (p := p) Y
  rw [show (Y : ℝ) * ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) =
    (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) * Y by ring]
  refine hc.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun χ _ => by rw [wt'_eq]

theorem thetaW_h1 (X : ℕ) :
    thetaW h1 X = ∑ p ∈ primesIn X, Real.log p * ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := mem_primesIn.mp hp
  rw [h1_sum (p - 1) (by omega), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

open Filter Topology

/-! ## The main parameter estimate -/

theorem key_bound (X : ℕ) (L ℓ u v : ℝ) (Y r : ℕ) (hL : L = Real.log X) (hℓdef : ℓ = Real.log L)
    (hu : u = Real.sqrt (L * ℓ)) (hvdef : v = Real.sqrt (L / ℓ))
    (hY : Y = ⌊Real.exp (4 * u)⌋₊) (hr : r = ⌊v / 2⌋₊) (hℓ : 2 ≤ ℓ) (hv : 256 * ℓ ≤ L) :
    1 ≤ r ∧ 1 ≤ Y ∧ (Y : ℝ) ≤ X / L ^ 2 ∧
    ((X : ℝ) * (1 + L)) ^ (1 - ((2 * r : ℕ) : ℝ)⁻¹) *
      ((1 + L) * ((((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) * ((Y : ℝ) * Hsum Y ^ r) ^ r)) ^
        ((2 * r : ℕ) : ℝ)⁻¹ ≤ (Y : ℝ) * X / L ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 0 < L := by linarith
  have hX0 : (0 : ℝ) < X := by
    by_contra h
    push Not at h
    have : Real.log X ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith
  have hXexp : Real.exp L = X := by rw [hL, Real.exp_log hX0]
  have hLe : Real.exp ℓ = L := by rw [hℓdef, Real.exp_log hL0]
  have huv : u = v * ℓ := by
    have hsplit : L * ℓ = (L / ℓ) * ℓ ^ 2 := by
      rw [div_mul_eq_mul_div, eq_div_iff hℓ0.ne']; ring
    rw [hu, hvdef, hsplit, Real.sqrt_mul (div_nonneg hL0.le hℓ0.le), Real.sqrt_sq hℓ0.le]
  have hLuv : L = u * v := by
    rw [hu, hvdef, ← Real.sqrt_mul (by positivity)]
    rw [show L * ℓ * (L / ℓ) = L * L by field_simp, Real.sqrt_mul_self hL0.le]
  have hv16 : 16 ≤ v := by
    rw [hvdef, Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hℓ0]
    linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hr1 : (r : ℝ) ≤ v / 2 := by rw [hr]; exact Nat.floor_le (by positivity)
  have hr2 : v / 2 - 1 < r := by
    rw [hr]
    have := Nat.lt_floor_add_one (v / 2)
    linarith
  have hr7 : (7 : ℝ) ≤ r := by linarith
  have hrpos : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
  have hu32 : 32 ≤ u := by
    rw [huv]
    have := mul_le_mul hv16 hℓ (by norm_num) (by linarith : (0 : ℝ) ≤ v)
    linarith
  have hE2 : 2 ≤ Real.exp (4 * u) := by
    linarith [Real.add_one_le_exp (4 * u)]
  have hY1 : (Y : ℝ) ≤ Real.exp (4 * u) := by rw [hY]; exact Nat.floor_le (Real.exp_pos _).le
  have hY2 : Real.exp (4 * u) - 1 < Y := by rw [hY]; exact Nat.sub_one_lt_floor _
  have hYhalf : Real.exp (4 * u) / 2 ≤ Y := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith [Real.exp_pos (4 * u)]
  have hYge1 : 1 ≤ Y := by
    have : (0 : ℝ) < Y := hYpos
    exact_mod_cast this
  have hlogY1 : 4 * u - Real.log 2 ≤ Real.log Y := by
    have := Real.log_le_log (by positivity) hYhalf
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    exact this
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH1 : 1 ≤ Hsum Y := by
    have : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ a ∈ Icc 1 Y, (1 : ℝ) / a :=
      Finset.single_le_sum (f := fun a : ℕ => (1 : ℝ) / a) (fun a _ => by positivity)
        (Finset.mem_Icc.mpr ⟨le_rfl, hYge1⟩)
    simpa [Hsum] using this
  have hH2 : Hsum Y ≤ 1 + Real.log Y := harm_le Y
  have hlogY2 : Real.log Y ≤ 4 * u := by
    have := Real.log_le_log hYpos hY1
    rwa [Real.log_exp] at this
  have huL : u ≤ L := by
    rw [hu]
    calc Real.sqrt (L * ℓ) ≤ Real.sqrt (L * L) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hL0.le)
      _ = L := Real.sqrt_mul_self hL0.le
  have hL5 : 5 ≤ L := by linarith
  have hL2 : 5 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL5 hL0.le
  have hlogH : Real.log (Hsum Y) ≤ 2 * ℓ := by
    have h1 : Hsum Y ≤ L ^ 2 := by linarith
    calc Real.log (Hsum Y) ≤ Real.log (L ^ 2) := Real.log_le_log (by linarith) h1
      _ = 2 * ℓ := by rw [Real.log_pow, hℓdef]; push_cast; ring
  have hlogH0 : 0 ≤ Real.log (Hsum Y) := Real.log_nonneg hH1
  have hl1 : Real.log (1 + L) ≤ ℓ + 1 := by
    have h1 : 1 + L ≤ Real.exp 1 * L := by
      have := Real.add_one_le_exp 1
      have h2 : 2 * L ≤ Real.exp 1 * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith
    calc Real.log (1 + L) ≤ Real.log (Real.exp 1 * L) := Real.log_le_log (by linarith) h1
      _ = ℓ + 1 := by rw [Real.log_mul (Real.exp_pos 1).ne' hL0.ne', Real.log_exp, hℓdef]; ring
  have hYr : ((Y ^ r : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
    push_cast
    calc (Y : ℝ) ^ r ≤ Real.exp (4 * u) ^ r := pow_le_pow_left₀ hYpos.le hY1 r
      _ = Real.exp (r * (4 * u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * L) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hr1 hu0])
      _ = (X : ℝ) ^ 2 := by rw [show 2 * L = L + L by ring, Real.exp_add, hXexp]; ring
  have hYX : (Y : ℝ) ≤ X / L ^ 2 := by
    have h1 : 4 * u ≤ L - 2 * ℓ := by
      have := mul_le_mul_of_nonneg_left hv16 hu0
      linarith
    have h2 : (X : ℝ) / L ^ 2 = Real.exp (L - 2 * ℓ) := by
      rw [Real.exp_sub, hXexp, show 2 * ℓ = ℓ + ℓ by ring, Real.exp_add, hLe]; ring
    rw [h2]
    exact hY1.trans (Real.exp_le_exp.mpr h1)
  refine ⟨hrpos, hYge1, hYX, ?_⟩
  -- the logarithmic comparison
  set t : ℝ := ((2 * r : ℕ) : ℝ)⁻¹ with htdef
  have hrR : (0 : ℝ) < r := by linarith
  have ht : t * (2 * r) = 1 := by rw [htdef]; push_cast; field_simp
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hA : 0 < (X : ℝ) * (1 + L) := by positivity
  set Bf := (1 + L) * ((((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) * ((Y : ℝ) * Hsum Y ^ r) ^ r) with hBf
  have hHpos : 0 < Hsum Y := by linarith
  have hBf0 : 0 < Bf := by rw [hBf]; positivity
  have hT0 : 0 < (Y : ℝ) * X / L ^ 2 := by positivity
  refine (Real.log_le_log_iff (by positivity) hT0).mp ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hA, Real.log_rpow hBf0]
  have hlogA : Real.log ((X : ℝ) * (1 + L)) = L + Real.log (1 + L) := by
    rw [Real.log_mul hX0.ne' (by positivity), hL]
  have hlogBf : Real.log Bf ≤ Real.log (1 + L) + (Real.log 2 + 2 * L) +
      r * (Real.log Y + r * Real.log (Hsum Y)) := by
    have h1 : Real.log (((Y ^ r : ℕ) : ℝ) + (X : ℝ) ^ 2) ≤ Real.log 2 + 2 * L := by
      calc _ ≤ Real.log (2 * (X : ℝ) ^ 2) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + 2 * L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hL]; push_cast; ring
    rw [hBf, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hYpos.ne' (by positivity), Real.log_pow]
    linarith
  have hlogT : Real.log ((Y : ℝ) * X / L ^ 2) = Real.log Y + L - 2 * ℓ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hYpos.ne' hX0.ne',
      Real.log_pow, ← hL, ← hℓdef]
    push_cast
    ring
  rw [hlogA, hlogT]
  have hv25 : v ≤ 5 / 2 * r := by linarith
  have hA1 : L ≤ 5 / 2 * u * r := by
    rw [hLuv]; linarith [mul_le_mul_of_nonneg_left hv25 hu0]
  have hA2 : (r : ℝ) ^ 2 * Real.log (Hsum Y) ≤ r * u := by
    have h1 : (r : ℝ) * Real.log (Hsum Y) ≤ v / 2 * (2 * ℓ) :=
      mul_le_mul hr1 hlogH hlogH0 (by positivity)
    have h2 : (r : ℝ) * (r * Real.log (Hsum Y)) ≤ r * (v / 2 * (2 * ℓ)) :=
      mul_le_mul_of_nonneg_left h1 hrR.le
    rw [huv]
    linarith
  have hA3 : 2 * r * Real.log (1 + L) ≤ 2 * r * (ℓ + 1) :=
    mul_le_mul_of_nonneg_left hl1 (by positivity)
  have hA5 : (r : ℝ) * (4 * u - 1) ≤ r * Real.log Y :=
    mul_le_mul_of_nonneg_left (by linarith) hrR.le
  have hA6 : (r : ℝ) * (7 / 2 * u + 6 * ℓ + 3) ≤ r * (4 * u - 1) := by
    have : 7 / 2 * u + 6 * ℓ + 3 ≤ 4 * u - 1 := by
      have := mul_le_mul_of_nonneg_right hv16 hℓ0.le
      rw [huv]; linarith
    exact mul_le_mul_of_nonneg_left this hrR.le
  have key : L + 2 * r * Real.log (1 + L) + Real.log 2 + (r : ℝ) ^ 2 * Real.log (Hsum Y) +
      4 * r * ℓ ≤ r * Real.log Y := by
    linarith
  have h1 : t * Real.log Bf ≤ t * (Real.log (1 + L) + (Real.log 2 + 2 * L) +
      r * (Real.log Y + r * Real.log (Hsum Y))) := mul_le_mul_of_nonneg_left hlogBf ht0
  have h2 : (1 - t) * (L + Real.log (1 + L)) + t * (Real.log (1 + L) + (Real.log 2 + 2 * L) +
      r * (Real.log Y + r * Real.log (Hsum Y))) = (Real.log Y + L - 2 * ℓ) -
      t * (r * Real.log Y - L - 4 * r * ℓ - 2 * r * Real.log (1 + L) - Real.log 2 -
        (r : ℝ) ^ 2 * Real.log (Hsum Y)) := by
    linear_combination (Real.log Y - 2 * ℓ - Real.log (1 + L)) * ht
  have h3 : 0 ≤ t * (r * Real.log Y - L - 4 * r * ℓ - 2 * r * Real.log (1 + L) - Real.log 2 -
      (r : ℝ) ^ 2 * Real.log (Hsum Y)) := mul_nonneg ht0 (by linarith)
  linarith

/-! ## Asymptotic helpers -/

theorem tendsto_log_nat : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_params :
    ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (Real.log X) ∧ 256 * Real.log (Real.log X) ≤ Real.log X := by
  have h1 : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (Real.log X) :=
    (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop 2
  have h2 := (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 256))
  have h3 : ∀ᶠ X : ℕ in atTop, ‖Real.log (Real.log X)‖ ≤ 1 / 256 * ‖Real.log X‖ :=
    tendsto_log_nat.eventually h2
  have h4 : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log X := tendsto_log_nat.eventually_ge_atTop 1
  filter_upwards [h1, h3, h4] with X hX1 hX3 hX4
  refine ⟨hX1, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    at hX3
  linarith

theorem tendsto_cube_div_sqrt :
    Tendsto (fun X : ℕ => Real.log X ^ 3 / Real.sqrt X) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h' := h.comp tendsto_natCast_atTop_atTop
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  simp only [Function.comp]
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The total error in the prime sum machinery, with `K = √X`. -/
noncomputable def errM (C : ℝ) (X : ℕ) : ℝ :=
  Real.log X * (X * (1 + Real.log X)) / Nat.sqrt X +
    (1 + Real.log (Nat.sqrt X)) * (C * Real.sqrt X * Real.log (2 * Nat.sqrt X * X) ^ 2 +
      2 * Real.sqrt X * Real.log X)

theorem errM_small (C : ℝ) (hC : 0 < C) : Tendsto (fun X : ℕ => errM C X / X) atTop (𝓝 0) := by
  have hmain := (tendsto_cube_div_sqrt.const_mul (18 * C + 8))
  rw [mul_zero] at hmain
  refine squeeze_zero' ?_ ?_ hmain
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have : 0 ≤ errM C X := by
      unfold errM
      have : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
      have : (0 : ℝ) ≤ Real.log (Nat.sqrt X) := Real.log_natCast_nonneg _
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 16] with X hX
    have hXR : (16 : ℝ) ≤ X := by exact_mod_cast hX
    have hX0 : (0 : ℝ) < X := by linarith
    set L := Real.log X with hLdef
    have hL1 : 1 ≤ L := by
      rw [hLdef, Real.le_log_iff_exp_le hX0]
      have := Real.exp_one_lt_d9
      linarith
    set K := Nat.sqrt X with hKdef
    have hK1 : 1 ≤ K := Nat.le_sqrt.mpr (by omega)
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
    have hs4 : 4 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by norm_num) hX0.le]; linarith
    have hKs : Real.sqrt X / 2 ≤ K := by
      have h1 : X < (K + 1) * (K + 1) := Nat.lt_succ_sqrt X
      have h2 : (X : ℝ) < ((K : ℝ) + 1) ^ 2 := by exact_mod_cast (by nlinarith : X < (K + 1) ^ 2)
      have h3 : Real.sqrt X < K + 1 := by
        rw [Real.sqrt_lt' (by positivity)]; exact h2
      linarith
    have hKX : (K : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
    have hlogK : Real.log K ≤ L := Real.log_le_log (by linarith) hKX
    have hlog2KX : Real.log (2 * K * X) ≤ 3 * L := by
      have hb : 2 * (X : ℝ) ≤ X * X := mul_le_mul_of_nonneg_right (by linarith) hX0.le
      have ha : 2 * (K : ℝ) ≤ X * X := by linarith
      have h1 : 2 * (K : ℝ) * X ≤ (X : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right ha hX0.le
        linarith [show (X : ℝ) ^ 3 = X * X * X by ring]
      calc Real.log (2 * K * X) ≤ Real.log ((X : ℝ) ^ 3) := Real.log_le_log (by positivity) h1
        _ = 3 * L := by rw [Real.log_pow]; push_cast; ring
    have hlog2KX0 : 0 ≤ Real.log (2 * K * X) := Real.log_nonneg (by
      have := mul_le_mul hKR hXR (by norm_num) (by linarith)
      linarith)
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have hXs : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
    unfold errM
    rw [← hLdef, ← hKdef]
    have t1 : L * (X * (1 + L)) / K / X ≤ 4 * L ^ 3 / Real.sqrt X := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsX]
      have : L * (X * (1 + L)) * Real.sqrt X ≤ 4 * L ^ 3 * (K * X) := by
        have h1 : 1 + L ≤ 2 * L := by linarith
        have h2 : L * (1 + L) ≤ 2 * L ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ L)
          linarith
        have h3 : Real.sqrt X ≤ 2 * K := by linarith
        have h4 : L * (1 + L) * Real.sqrt X ≤ 2 * L ^ 2 * (2 * K) :=
          mul_le_mul h2 h3 hsX.le (by positivity)
        have h5 := mul_le_mul_of_nonneg_right h4 hX0.le
        have h6 : 4 * L ^ 2 * (K * X) ≤ 4 * L ^ 3 * (K * X) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    have t2 : (1 + Real.log K) * (C * Real.sqrt X * Real.log (2 * K * X) ^ 2 +
        2 * Real.sqrt X * L) / X ≤ (18 * C + 4) * L ^ 3 / Real.sqrt X := by
      rw [div_le_div_iff₀ hX0 hsX]
      have hsq : Real.log (2 * K * X) ^ 2 ≤ 9 * L ^ 2 := by
        have := pow_le_pow_left₀ hlog2KX0 hlog2KX 2
        linarith [show (3 * L) ^ 2 = 9 * L ^ 2 by ring]
      have h1 : 1 + Real.log K ≤ 2 * L := by linarith
      have h2 : C * Real.sqrt X * Real.log (2 * K * X) ^ 2 + 2 * Real.sqrt X * L ≤
          Real.sqrt X * (9 * C * L ^ 2 + 2 * L) := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C * Real.sqrt X)
        linarith
      have h3 : (1 + Real.log K) * (C * Real.sqrt X * Real.log (2 * K * X) ^ 2 +
          2 * Real.sqrt X * L) ≤ 2 * L * (Real.sqrt X * (9 * C * L ^ 2 + 2 * L)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : 2 * L * (Real.sqrt X * (9 * C * L ^ 2 + 2 * L)) ≤
          Real.sqrt X * ((18 * C + 4) * L ^ 3) := by
        have := mul_le_mul_of_nonneg_left hL23 (by positivity : 0 ≤ 4 * Real.sqrt X)
        linarith
      have h5 := mul_le_mul_of_nonneg_right (h3.trans h4) hsX.le
      have hXs' : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
      linarith [show Real.sqrt X * ((18 * C + 4) * L ^ 3) * Real.sqrt X =
        (18 * C + 4) * L ^ 3 * X by linear_combination ((18 * C + 4) * L ^ 3) * hXs']
    rw [add_div]
    have : (18 * C + 8) * (L ^ 3 / Real.sqrt X) = 4 * L ^ 3 / Real.sqrt X +
        (18 * C + 4) * L ^ 3 / Real.sqrt X := by ring
    rw [this]
    exact add_le_add t1 t2

theorem tendsto_sqrt_nat : Tendsto (fun X : ℕ => Nat.sqrt X) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun _ hX => Nat.le_sqrt.mpr hX⟩

/-! ## The prime sums -/

theorem theta1_tendsto : Tendsto (fun X : ℕ => thetaW h1 X / X) atTop (𝓝 CA) := by
  obtain ⟨C, hC, hθ⟩ := thetaAP_bound
  have hF := tendsto_partial_CA.comp tendsto_sqrt_nat
  have hE := errM_small C hC
  have hsum := hF.add hE
  rw [add_zero] at hsum
  have hsub := hF.sub hE
  rw [sub_zero] at hsub
  have hb : ∀ᶠ X : ℕ in atTop, |thetaW h1 X / X - ∑ k ∈ Icc 1 (Nat.sqrt X), gA k| ≤
      errM C X / X := by
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hm := machinery C hC hθ h1 h1_bound X (Nat.sqrt X) hX (Nat.le_sqrt.mpr (by omega))
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have heq : ∑ k ∈ Icc 1 (Nat.sqrt X), h1 k / Nat.totient k =
        ∑ k ∈ Icc 1 (Nat.sqrt X), gA k := rfl
    rw [heq] at hm
    rw [show thetaW h1 X / X - ∑ k ∈ Icc 1 (Nat.sqrt X), gA k =
      (thetaW h1 X - X * ∑ k ∈ Icc 1 (Nat.sqrt X), gA k) / X by
        rw [sub_div, mul_div_cancel_left₀ _ hX0.ne'], abs_div, abs_of_pos hX0]
    exact div_le_div_of_nonneg_right hm hX0.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hsum ?_ ?_
  · filter_upwards [hb] with X hX
    simp only [Function.comp]
    linarith [(abs_le.mp hX).1]
  · filter_upwards [hb] with X hX
    simp only [Function.comp]
    linarith [(abs_le.mp hX).2]


/-! ## Bounds for the Artin constant -/

theorem sum_log_primes_le (X : ℕ) : ∑ p ∈ primesIn X, Real.log p ≤ Real.log 4 * X := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) X)
  rw [Chebyshev.theta, Nat.floor_natCast] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · intro p hp
    have := mem_primesIn.mp hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, this.1.2⟩, this.2⟩
  · intro p _ _
    exact Real.log_natCast_nonneg p

theorem weight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem weight_le_one {p : ℕ} (hp : 2 ≤ p) : (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
  have := totient_ratio_le_one (p - 1)
  rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this

theorem weight_le_half {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  have h1 := hp.two_le
  have := totient_ratio_le_half (p - 1) (by omega) ⟨k, by omega⟩
  rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this

theorem thetaW_h1_le (X : ℕ) : thetaW h1 X ≤ Real.log 4 * X / 2 + 1 := by
  rw [thetaW_h1]
  have hterm : ∀ p ∈ primesIn X, Real.log p * ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) ≤
      Real.log p / 2 + (if p = 2 then 1 else 0) := by
    intro p hp
    have hp' := mem_primesIn.mp hp
    have hlog := Real.log_natCast_nonneg p
    by_cases h2 : p = 2
    · subst h2
      rw [ite_eq_left rfl]
      have hl := Real.log_two_lt_d9
      have hw := weight_le_one (le_refl 2)
      have := mul_le_mul_of_nonneg_left hw hlog
      push_cast at this ⊢
      linarith
    · rw [ite_eq_right h2]
      have := mul_le_mul_of_nonneg_left (weight_le_half hp'.2 h2) hlog
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq']
  have h1 := sum_log_primes_le X
  have h2 : (if 2 ∈ primesIn X then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith

theorem CA_le_log_two : CA ≤ Real.log 2 := by
  have hR : Tendsto (fun X : ℕ => Real.log 2 + 1 / (X : ℝ)) atTop (𝓝 (Real.log 2 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hR
  refine le_of_tendsto_of_tendsto theta1_tendsto hR ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have h := thetaW_h1_le X
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [div_le_iff₀ hX0, add_mul, one_div_mul_cancel hX0.ne']
  rw [h4] at h
  linarith

theorem CA_lt_one : CA < 1 := by
  have := Real.log_two_lt_d9
  linarith [CA_le_log_two]

theorem prime_recip_sum (K : ℕ) :
    ∑ k ∈ Icc 1 (K + 4), (if k.Prime then 1 / ((k : ℝ) * ((k : ℝ) - 1)) else 0) ≤
      11 / 12 - 1 / ((K : ℝ) + 4) := by
  induction K with
  | zero =>
    rw [show (Icc 1 (0 + 4) : Finset ℕ) = {1, 2, 3, 4} by decide]
    norm_num [Finset.sum_insert]
  | succ K ih =>
    rw [show K + 1 + 4 = (K + 4) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have hK : (0 : ℝ) < (K : ℝ) + 4 := by positivity
    have hK5 : (0 : ℝ) < (K : ℝ) + 5 := by positivity
    have hc : ((K + 4 + 1 : ℕ) : ℝ) = (K : ℝ) + 5 := by push_cast; ring
    have hc1 : (K : ℝ) + 5 - 1 = (K : ℝ) + 4 := by ring
    have hc2 : ((K + 1 : ℕ) : ℝ) + 4 = (K : ℝ) + 5 := by push_cast; ring
    rw [hc, hc1, hc2]
    have he : 1 / ((K : ℝ) + 4) - 1 / ((K : ℝ) + 5) = 1 / (((K : ℝ) + 5) * ((K : ℝ) + 4)) := by
      rw [div_sub_div _ _ hK.ne' hK5.ne']
      congr 1 <;> ring
    have hterm : (if (K + 4 + 1).Prime then 1 / (((K : ℝ) + 5) * ((K : ℝ) + 4)) else 0) ≤
        1 / ((K : ℝ) + 4) - 1 / ((K : ℝ) + 5) := by
      rw [he]
      split_ifs
      · exact le_rfl
      · positivity
    linarith

theorem h2_partial_ge (K : ℕ) (hK : 1 ≤ K) :
    1 / 12 ≤ ∑ k ∈ Icc 1 K, h2 k / Nat.totient k := by
  have hsplit : ∀ k ∈ Icc 1 K, h2 k / Nat.totient k = (if k = 1 then 1 else 0) -
      (if k.Prime then 1 / ((k : ℝ) * ((k : ℝ) - 1)) else 0) := by
    intro k hk
    unfold h2
    by_cases h1 : k = 1
    · subst h1
      simp
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases hp : k.Prime
      · rw [ite_eq_left hp, ite_eq_left hp, Nat.totient_prime hp,
          Nat.cast_sub hp.one_le, Nat.cast_one, div_div]
        ring
      · rw [ite_eq_right hp, ite_eq_right hp]
        simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)]
  have hmono : ∑ k ∈ Icc 1 K, (if k.Prime then 1 / ((k : ℝ) * ((k : ℝ) - 1)) else 0) ≤
      ∑ k ∈ Icc 1 (K + 4), (if k.Prime then 1 / ((k : ℝ) * ((k : ℝ) - 1)) else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
    intro k hk _
    split_ifs with hp
    · have : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
      have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      positivity
    · exact le_rfl
  have hb := prime_recip_sum K
  have : 0 < 1 / ((K : ℝ) + 4) := by positivity
  linarith

theorem thetaW_mono (X : ℕ) : thetaW h2 X ≤ thetaW h1 X := by
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' := mem_primesIn.mp hp
  exact mul_le_mul_of_nonneg_left (w_ge (p - 1) (by omega)) (Real.log_natCast_nonneg p)

theorem CA_pos : 0 < CA := by
  obtain ⟨C, hC, hθ⟩ := thetaAP_bound
  have hE := errM_small C hC
  have hsmall : ∀ᶠ X : ℕ in atTop, errM C X / X ≤ 1 / 24 :=
    hE.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))
  have hlow : (1 : ℝ) / 24 ≤ CA := by
    refine ge_of_tendsto theta1_tendsto ?_
    filter_upwards [hsmall, eventually_ge_atTop 2] with X hs hX
    have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hm := machinery C hC hθ h2 h2_bound X (Nat.sqrt X) hX (Nat.le_sqrt.mpr (by omega))
    have hp := h2_partial_ge (Nat.sqrt X) (Nat.le_sqrt.mpr (by omega))
    have hm' : X * ∑ k ∈ Icc 1 (Nat.sqrt X), h2 k / Nat.totient k - errM C X ≤ thetaW h2 X := by
      have := (abs_le.mp hm).1
      unfold errM
      linarith
    have hmono := thetaW_mono X
    rw [le_div_iff₀ hX0]
    have hs' : errM C X ≤ 1 / 24 * X := by rwa [div_le_iff₀ hX0] at hs
    have := mul_le_mul_of_nonneg_left hp hX0.le
    nlinarith
  linarith

/-! ## Comparison of the weighted prime sums -/

theorem gap_bound (X : ℕ) (T : ℝ) (hT0 : 0 < T) (hlogT : 0 < Real.log T) (hTX : T ≤ X) :
    ∑ p ∈ primesIn X, (Real.log X - Real.log p) ≤
      T * Real.log X + (Real.log X - Real.log T) * (Real.log 4 * X / Real.log T) := by
  have hX0 : (0 : ℝ) < X := hT0.trans_le hTX
  have hL0 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hLT : Real.log T ≤ Real.log X := Real.log_le_log hT0 hTX
  rw [← Finset.sum_filter_add_sum_filter_not (primesIn X) (fun p : ℕ => (p : ℝ) ≤ T)]
  refine add_le_add ?_ ?_
  · have hcard : (#((primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T)) : ℝ) ≤ T := by
      have hsub : (primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        have := mem_primesIn.mp hp1
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hp2⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      calc (#((primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T)) : ℝ) ≤ (⌊T⌋₊ : ℝ) := by
            exact_mod_cast this
        _ ≤ T := Nat.floor_le hT0.le
    calc ∑ p ∈ (primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T), (Real.log X - Real.log p)
        ≤ ∑ p ∈ (primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T), Real.log X := by
          refine Finset.sum_le_sum fun p _ => ?_
          linarith [Real.log_natCast_nonneg p]
      _ = (#((primesIn X).filter (fun p : ℕ => (p : ℝ) ≤ T)) : ℝ) * Real.log X := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * Real.log X := mul_le_mul_of_nonneg_right hcard hL0
  · set s := (primesIn X).filter (fun p : ℕ => ¬ (p : ℝ) ≤ T) with hs
    have hcard : (#s : ℝ) * Real.log T ≤ Real.log 4 * X := by
      calc (#s : ℝ) * Real.log T = ∑ p ∈ s, Real.log T := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ s, Real.log p := by
            refine Finset.sum_le_sum fun p hp => ?_
            have := (Finset.mem_filter.mp hp).2
            exact Real.log_le_log hT0 (by linarith)
        _ ≤ ∑ p ∈ primesIn X, Real.log p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun p _ _ => Real.log_natCast_nonneg p)
        _ ≤ Real.log 4 * X := sum_log_primes_le X
    have hcard' : (#s : ℝ) ≤ Real.log 4 * X / Real.log T := by
      rw [le_div_iff₀ hlogT]
      exact hcard
    calc ∑ p ∈ s, (Real.log X - Real.log p) ≤ ∑ p ∈ s, (Real.log X - Real.log T) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have := (Finset.mem_filter.mp hp).2
          have : Real.log T ≤ Real.log p := Real.log_le_log hT0 (by linarith)
          linarith
      _ = (Real.log X - Real.log T) * (#s : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (Real.log X - Real.log T) * (Real.log 4 * X / Real.log T) :=
          mul_le_mul_of_nonneg_left hcard' (by linarith)

theorem weighted_gap (X : ℕ) :
    |Pw X * Real.log X - thetaW h1 X| ≤ ∑ p ∈ primesIn X, (Real.log X - Real.log p) := by
  rw [thetaW_h1, Pw, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp' := mem_primesIn.mp hp
  have hw0 := weight_nonneg hp'.1.1
  have hw1 := weight_le_one hp'.1.1
  have hlogp : Real.log p ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.1.2)
  rw [show (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) * Real.log X -
      Real.log p * ((Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1)) =
      (Nat.totient (p - 1) : ℝ) / ((p : ℝ) - 1) * (Real.log X - Real.log p) by ring,
    abs_of_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hlogp))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hlogp) hw1

/-! ## Assembly -/

theorem F_close : ∀ᶠ X : ℕ in atTop,
    1 ≤ ⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊ ∧
    |(∑ a ∈ Icc 1 ⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊,
        (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)) /
      ((⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊ : ℝ) *
        ((X : ℝ) / Real.log (X : ℝ))) - thetaW h1 X / X| ≤
      3 / Real.log X + 4 * Real.log 4 * (Real.log (Real.log X) / Real.log X) := by
  filter_upwards [eventually_params, eventually_ge_atTop 2] with X hX hX2
  obtain ⟨hℓ, hv⟩ := hX
  obtain ⟨hr1, hY1, hYX, hE⟩ := key_bound X (Real.log X) (Real.log (Real.log X))
    (Real.sqrt (Real.log X * Real.log (Real.log X))) (Real.sqrt (Real.log X / Real.log (Real.log X)))
    _ _ rfl rfl rfl rfl rfl rfl hℓ hv
  set L := Real.log (X : ℝ) with hL
  set ℓ := Real.log L with hℓdef
  set Y := ⌊Real.exp (4 * Real.sqrt (L * ℓ))⌋₊ with hYdef
  set r := ⌊Real.sqrt (L / ℓ) / 2⌋₊ with hrdef
  refine ⟨hY1, ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hden : 0 < (Y : ℝ) * ((X : ℝ) / L) := by positivity
  -- Step 1: the character-sum error.
  have hS : |∑ p ∈ primesIn X, (#{a ∈ Icc 1 Y | orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ) -
      Y * Pw X| ≤ 2 * Y * X / L ^ 2 := by
    have hA := assembly X Y
    have hG := global_err X Y r hr1
    have hYY : (Y : ℝ) * Y ≤ Y * (X / L ^ 2) := mul_le_mul_of_nonneg_left hYX hYpos.le
    calc _ ≤ _ := hA
      _ ≤ (Y : ℝ) * X / L ^ 2 + Y * (X / L ^ 2) := add_le_add (hG.trans hE) hYY
      _ = 2 * Y * X / L ^ 2 := by ring
  have hF : |(∑ a ∈ Icc 1 Y, (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)) /
      ((Y : ℝ) * ((X : ℝ) / L)) - Pw X * L / X| ≤ 2 / L := by
    rw [swap_count, show Pw X * L / X = Y * Pw X / ((Y : ℝ) * ((X : ℝ) / L)) by
      rw [mul_div_mul_left _ _ hYpos.ne', div_div_eq_mul_div], ← sub_div, abs_div,
      abs_of_pos hden]
    calc _ ≤ 2 * Y * X / L ^ 2 / ((Y : ℝ) * ((X : ℝ) / L)) :=
          div_le_div_of_nonneg_right hS hden.le
      _ = 2 / L := by field_simp
  -- Step 2: from the weighted count to the logarithmic weight.
  have hT0 : 0 < (X : ℝ) / L ^ 2 := by positivity
  have hlogT : Real.log ((X : ℝ) / L ^ 2) = L - 2 * ℓ := by
    rw [Real.log_div hXpos.ne' (pow_ne_zero 2 hLpos.ne'), Real.log_pow]
    push_cast
    ring
  have hLℓ : 0 < L - 2 * ℓ := by linarith
  have hTX : (X : ℝ) / L ^ 2 ≤ X := by
    refine div_le_self hXpos.le ?_
    have : (1 : ℝ) ≤ L := by linarith
    nlinarith
  have hgap := gap_bound X (X / L ^ 2) hT0 (by rw [hlogT]; exact hLℓ) hTX
  rw [hlogT] at hgap
  have hW := weighted_gap X
  have hPW : |Pw X * L / X - thetaW h1 X / X| ≤ 1 / L + 4 * Real.log 4 * (ℓ / L) := by
    rw [← sub_div, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have e1 : (X : ℝ) / L ^ 2 * L = 1 / L * X := by field_simp
    have e2 : Real.log 4 * X / (L - 2 * ℓ) ≤ Real.log 4 * X / (L / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e3 : (L - (L - 2 * ℓ)) * (Real.log 4 * X / (L / 2)) = 4 * Real.log 4 * (ℓ / L) * X := by
      field_simp
      ring
    have e4 : (L - (L - 2 * ℓ)) * (Real.log 4 * X / (L - 2 * ℓ)) ≤
        (L - (L - 2 * ℓ)) * (Real.log 4 * X / (L / 2)) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    calc |Pw X * L - thetaW h1 X| ≤ _ := hW
      _ ≤ _ := hgap
      _ ≤ 1 / L * X + 4 * Real.log 4 * (ℓ / L) * X := by rw [e1, ← e3]; linarith
      _ = (1 / L + 4 * Real.log 4 * (ℓ / L)) * X := by ring
  calc _ ≤ |(∑ a ∈ Icc 1 Y, (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)) /
      ((Y : ℝ) * ((X : ℝ) / L)) - Pw X * L / X| + |Pw X * L / X - thetaW h1 X / X| :=
        abs_sub_le _ _ _
    _ ≤ 2 / L + (1 / L + 4 * Real.log 4 * (ℓ / L)) := add_le_add hF hPW
    _ = 3 / L + 4 * Real.log 4 * (ℓ / L) := by ring

theorem final_eventually (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    1 ≤ ⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊ ∧
    |(∑ a ∈ Icc 1 ⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊,
        (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)) /
      ((⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊ : ℝ) *
        ((X : ℝ) / Real.log (X : ℝ))) - CA| ≤ ε := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hT1 : ∀ᶠ X : ℕ in atTop, thetaW h1 X / X ∈ Metric.closedBall CA (ε / 2) :=
    theta1_tendsto.eventually (Metric.closedBall_mem_nhds CA (by linarith))
  have hT2 : ∀ᶠ X : ℕ in atTop, 12 / ε ≤ Real.log X := tendsto_log_nat.eventually_ge_atTop _
  have hδ : 0 < ε / (16 * Real.log 4) := by positivity
  have h3' := Real.isLittleO_log_id_atTop.bound hδ
  have hT3 : ∀ᶠ X : ℕ in atTop,
      ‖Real.log (Real.log X)‖ ≤ ε / (16 * Real.log 4) * ‖Real.log X‖ :=
    tendsto_log_nat.eventually h3'
  filter_upwards [F_close, hT1, hT2, hT3, eventually_params] with X hF hX1 hX2 hX3 hp
  refine ⟨hF.1, ?_⟩
  obtain ⟨hℓ, hv⟩ := hp
  have hLpos : 0 < Real.log X := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg hLpos.le] at hX3
  rw [Metric.mem_closedBall, Real.dist_eq] at hX1
  have hA : 3 / Real.log X ≤ ε / 4 := by
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hε] at hX2
    linarith
  have hB : 4 * Real.log 4 * (Real.log (Real.log X) / Real.log X) ≤ ε / 4 := by
    have : Real.log (Real.log X) / Real.log X ≤ ε / (16 * Real.log 4) := by
      rw [div_le_iff₀ hLpos]
      exact hX3
    calc 4 * Real.log 4 * (Real.log (Real.log X) / Real.log X) ≤
        4 * Real.log 4 * (ε / (16 * Real.log 4)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 4 := by field_simp; ring
  have htri := abs_sub_le ((∑ a ∈ Icc 1 ⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) *
      Real.log (Real.log (X : ℝ))))⌋₊,
        (#{p ∈ Icc 2 X | p.Prime ∧ orderOf ((a : ℕ) : ZMod p) = p - 1} : ℝ)) /
      ((⌊Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))⌋₊ : ℝ) *
        ((X : ℝ) / Real.log (X : ℝ)))) (thetaW h1 X / X) CA
  linarith [hF.2]

end Stephens1969

theorem Conjectures.Goldbach.Stephens1969ArtinPrimitiveRootOnAverage :
letI := Classical.propDecidable;
∃ C_Artin : ℝ, 0 < C_Artin ∧ C_Artin < 1 ∧
  ∀ ε : ℝ, ε > 0 → ∃ X₀ : ℕ, X₀ ≥ 16 ∧ ∀ X : ℕ, X ≥ X₀ →
    let Y : ℕ := Nat.floor (Real.exp (4 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))))
    Y ≥ 1 ∧
    |((∑ a ∈ Finset.Icc 1 Y,
        (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ orderOf (a : ZMod p) = p - 1)).card : ℝ))
      / ((Y : ℝ) * ((X : ℝ) / Real.log (X : ℝ)))) - C_Artin| ≤ ε := by
  refine ⟨Stephens1969.CA, Stephens1969.CA_pos, Stephens1969.CA_lt_one, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Stephens1969.final_eventually ε hε)
  refine ⟨max N 16, le_max_right _ _, fun X hX => ?_⟩
  have h := hN X (le_trans (le_max_left _ _) hX)
  convert h

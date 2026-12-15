import Conjectures.EmberEdisonNumberTheory.OeisA298826MatrixCrt.Matrix
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
SPDX-License-Identifier: Apache-2.0
The A298826 matrix as a Dirichlet convolution.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

namespace Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution

open Finset

/-- The weight `w(g) = g` when `g ∣ 2`, and `0` otherwise.  On positive arguments this is
`w(1) = 1`, `w(2) = 2`, and `w(g) = 0` for every other `g`. -/
def twinWeight (g : ℕ) : ℤ :=
  if g ∣ 2 then (g : ℤ) else 0

/-- The arithmetic function
`G(m) = ∑_{ef=m} μ(e) μ(f) w(gcd(e,f))`.

Here `1 ∗ 1 ∗ G` in the number-theoretic symbols of the source note is represented by
`ArithmeticFunction.zeta * ArithmeticFunction.zeta * G`, since Mathlib's `1` is the Dirichlet
identity rather than the constant-one arithmetic function. -/
def G : ArithmeticFunction ℤ :=
  ⟨fun m => ∑ factor ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius factor.1 *
        ArithmeticFunction.moebius factor.2 *
        twinWeight (factor.1.gcd factor.2), by simp⟩

@[simp]
theorem G_apply (m : ℕ) :
    G m = ∑ factor ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius factor.1 *
        ArithmeticFunction.moebius factor.2 *
        twinWeight (factor.1.gcd factor.2) :=
  rfl

private theorem div_eq_of_mul_eq {d q n : ℕ} (hd : 0 < d) (h : d * q = n) :
    n / d = q := by
  refine mul_left_cancel₀ hd.ne' ?_
  exact (Nat.mul_div_cancel' ⟨q, h.symm⟩).trans h.symm

/-- General finite reindexing used below.  The left side chooses `d ∣ n`, then `e ∣ d`, then
`f ∣ n / d`.  The right side chooses the four factors in the order
`a.1 * b.1 * c.1 * c.2 = n`; the bijection is
`(a, b, c) ↦ (a.1 * c.1, c.1, c.2)`.

The statement also holds for `n = 0`, because both outer finite sets are empty. -/
theorem sum_divisors_eq_sum_antidiagonal {α : Type*} [AddCommMonoid α]
    (n : ℕ) (term : ℕ → ℕ → α) :
    (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors, term e f) =
      ∑ a ∈ n.divisorsAntidiagonal,
        ∑ b ∈ a.2.divisorsAntidiagonal,
          ∑ c ∈ b.2.divisorsAntidiagonal, term c.1 c.2 := by
  simp only [Finset.sum_sigma']
  symm
  apply Finset.sum_nbij (fun factor =>
    ⟨factor.1.1 * factor.2.2.1, ⟨factor.2.2.1, factor.2.2.2⟩⟩)
  · rintro ⟨a, ⟨b, c⟩⟩ h
    rcases Finset.mem_sigma.mp h with ⟨ha, hbc⟩
    rcases Finset.mem_sigma.mp hbc with ⟨hb, hc⟩
    rcases Nat.mem_divisorsAntidiagonal.mp ha with ⟨ha_eq, hn_ne⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hb with ⟨hb_eq, _ha_ne⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hc with ⟨hc_eq, _hb_ne⟩
    have ha_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal ha
    have hb_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal hb
    have hc_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal hc
    have ha1_pos : 0 < a.1 := Nat.pos_of_ne_zero ha_ne.1
    have hc1_pos : 0 < c.1 := Nat.pos_of_ne_zero hc_ne.1
    have hfactor : (a.1 * c.1) * (b.1 * c.2) = n := by
      calc
        (a.1 * c.1) * (b.1 * c.2)
            = a.1 * (b.1 * (c.1 * c.2)) := by ring
        _ = a.1 * (b.1 * b.2) := by rw [hc_eq]
        _ = a.1 * a.2 := by rw [hb_eq]
        _ = n := ha_eq
    have hquot : n / (a.1 * c.1) = b.1 * c.2 :=
      div_eq_of_mul_eq (Nat.mul_pos ha1_pos hc1_pos) hfactor
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨⟨b.1 * c.2, hfactor.symm⟩, hn_ne⟩
    · exact Nat.mem_divisors.mpr
        ⟨⟨a.1, by ring⟩, (Nat.mul_pos ha1_pos hc1_pos).ne'⟩
    · refine Nat.mem_divisors.mpr ⟨⟨b.1, ?_⟩, ?_⟩
      · rw [hquot]
        ring
      · rw [hquot]
        exact mul_ne_zero hb_ne.1 hc_ne.2
  · simp only [Set.InjOn, Finset.mem_coe]
    rintro ⟨a, ⟨b, c⟩⟩ hx ⟨a', ⟨b', c'⟩⟩ hy hmap
    rcases Finset.mem_sigma.mp hx with ⟨ha, hbc⟩
    rcases Finset.mem_sigma.mp hbc with ⟨hb, hc⟩
    rcases Finset.mem_sigma.mp hy with ⟨ha', hb'c'⟩
    rcases Finset.mem_sigma.mp hb'c' with ⟨hb', hc'⟩
    rcases Nat.mem_divisorsAntidiagonal.mp ha with ⟨ha_eq, _hn_ne⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hb with ⟨hb_eq, _ha_ne⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hc with ⟨hc_eq, _hb_ne⟩
    rcases Nat.mem_divisorsAntidiagonal.mp ha' with ⟨ha_eq', _hn_ne'⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hb' with ⟨hb_eq', _ha_ne'⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hc' with ⟨hc_eq', _hb_ne'⟩
    have ha_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal ha
    have ha'_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal ha'
    have hc_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal hc
    have hc'_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal hc'
    have hc1_pos : 0 < c.1 := Nat.pos_of_ne_zero hc_ne.1
    have hc1'_pos : 0 < c'.1 := Nat.pos_of_ne_zero hc'_ne.1
    have hc2_pos : 0 < c.2 := Nat.pos_of_ne_zero hc_ne.2
    have hc2'_pos : 0 < c'.2 := Nat.pos_of_ne_zero hc'_ne.2
    have hc1 : c.1 = c'.1 := congrArg (fun factor => factor.2.1) hmap
    have hc2 : c.2 = c'.2 := congrArg (fun factor => factor.2.2) hmap
    have hd : a.1 * c.1 = a'.1 * c'.1 := congrArg (fun factor => factor.1) hmap
    have hfactor : (a.1 * c.1) * (b.1 * c.2) = n := by
      calc
        (a.1 * c.1) * (b.1 * c.2)
            = a.1 * (b.1 * (c.1 * c.2)) := by ring
        _ = a.1 * (b.1 * b.2) := by rw [hc_eq]
        _ = a.1 * a.2 := by rw [hb_eq]
        _ = n := ha_eq
    have hfactor' : (a'.1 * c'.1) * (b'.1 * c'.2) = n := by
      calc
        (a'.1 * c'.1) * (b'.1 * c'.2)
            = a'.1 * (b'.1 * (c'.1 * c'.2)) := by ring
        _ = a'.1 * (b'.1 * b'.2) := by rw [hc_eq']
        _ = a'.1 * a'.2 := by rw [hb_eq']
        _ = n := ha_eq'
    have hquot : n / (a.1 * c.1) = b.1 * c.2 :=
      div_eq_of_mul_eq (Nat.mul_pos (Nat.pos_of_ne_zero ha_ne.1) hc1_pos) hfactor
    have hquot' : n / (a'.1 * c'.1) = b'.1 * c'.2 :=
      div_eq_of_mul_eq (Nat.mul_pos (Nat.pos_of_ne_zero ha'_ne.1) hc1'_pos) hfactor'
    have ha1 : a.1 = a'.1 := by
      calc
        a.1 = (a.1 * c.1) / c.1 :=
          (div_eq_of_mul_eq hc1_pos (by ring)).symm
        _ = (a'.1 * c'.1) / c'.1 := by rw [hd, hc1]
        _ = a'.1 := div_eq_of_mul_eq hc1'_pos (by ring)
    have hb1 : b.1 = b'.1 := by
      calc
        b.1 = (b.1 * c.2) / c.2 :=
          (div_eq_of_mul_eq hc2_pos (by ring)).symm
        _ = (n / (a.1 * c.1)) / c.2 := by rw [hquot]
        _ = (n / (a'.1 * c'.1)) / c'.2 := by rw [hd, hc2]
        _ = (b'.1 * c'.2) / c'.2 := by rw [hquot']
        _ = b'.1 := div_eq_of_mul_eq hc2'_pos (by ring)
    have hb2 : b.2 = b'.2 := by
      rw [← hc_eq, ← hc_eq', hc1, hc2]
    have ha2 : a.2 = a'.2 := by
      rw [← hb_eq, ← hb_eq', hb1, hb2]
    have ha_eq_prod : a = a' := Prod.ext ha1 ha2
    have hb_eq_prod : b = b' := Prod.ext hb1 hb2
    have hc_eq_prod : c = c' := Prod.ext hc1 hc2
    cases ha_eq_prod
    cases hb_eq_prod
    cases hc_eq_prod
    rfl
  · simp only [Set.SurjOn, Set.subset_def, Finset.mem_coe]
    rintro ⟨d, ⟨e, f⟩⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hd, hef⟩
    rcases Finset.mem_sigma.mp hef with ⟨he, hf⟩
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hn_ne : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have hfd : f ∣ n / d := (Nat.mem_divisors.mp hf).1
    have he_ne : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    have hf_ne : f ≠ 0 := (Nat.pos_of_mem_divisors hf).ne'
    have hue : d / e * e = d := Nat.div_mul_cancel hed
    have hvf : (n / d) / f * f = n / d := Nat.div_mul_cancel hfd
    have hdnq : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hnq_ne : n / d ≠ 0 := by
      intro hzero
      apply hn_ne
      rw [← hdnq, hzero, mul_zero]
    have hv_ne : (n / d) / f ≠ 0 := by
      intro hzero
      apply hnq_ne
      rw [← hvf, hzero, zero_mul]
    have ha_eq : (d / e) * (e * f * ((n / d) / f)) = n := by
      calc
        (d / e) * (e * f * ((n / d) / f))
            = ((d / e) * e) * (f * ((n / d) / f)) := by ring
        _ = d * (f * ((n / d) / f)) := by rw [hue]
        _ = d * (((n / d) / f) * f) := by ring
        _ = d * (n / d) := by rw [hvf]
        _ = n := hdnq
    have hb_eq : ((n / d) / f) * (e * f) = e * f * ((n / d) / f) := by ring
    have ha2_ne : e * f * ((n / d) / f) ≠ 0 :=
      mul_ne_zero (mul_ne_zero he_ne hf_ne) hv_ne
    have hb2_ne : e * f ≠ 0 := mul_ne_zero he_ne hf_ne
    refine ⟨⟨(d / e, e * f * ((n / d) / f)),
      ⟨((n / d) / f, e * f), (e, f)⟩⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨ha_eq, hn_ne⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨hb_eq, ha2_ne⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hb2_ne⟩
    · simp only [hue]
  · rintro ⟨a, ⟨b, c⟩⟩ _
    rfl

private theorem zeta_mul_zeta_mul_G_apply (n : ℕ) :
    (ArithmeticFunction.zeta * (ArithmeticFunction.zeta * G)) n =
      ∑ a ∈ n.divisorsAntidiagonal,
        ∑ b ∈ a.2.divisorsAntidiagonal,
          ∑ c ∈ b.2.divisorsAntidiagonal,
            ArithmeticFunction.moebius c.1 *
              ArithmeticFunction.moebius c.2 *
              twinWeight (c.1.gcd c.2) := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1_pos : 0 < a.1 :=
    Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal ha)
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne ha1_pos.ne', Int.natCast_one, one_mul, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb1_pos : 0 < b.1 :=
    Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hb)
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hb1_pos.ne', Int.natCast_one, one_mul]
  rfl

/-- For every positive `n`, including `n = 1`, the double-divisor expression on the right of
`a298826_matrix_crt` is the coefficient at `n` of `1 ∗ 1 ∗ G` in the number-theoretic symbols
of the source note. -/
theorem double_divisor_sum_eq_dirichlet_convolution (n : ℕ) (_hn : 0 < n) :
    (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
      (ArithmeticFunction.moebius e : ℤ) *
        (ArithmeticFunction.moebius f : ℤ) *
        (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0)) =
    (ArithmeticFunction.zeta * ArithmeticFunction.zeta * G) n := by
  have hassoc :
      ArithmeticFunction.zeta * ArithmeticFunction.zeta * G =
        ArithmeticFunction.zeta * (ArithmeticFunction.zeta * G) :=
    mul_assoc _ _ _
  rw [hassoc, zeta_mul_zeta_mul_G_apply]
  exact sum_divisors_eq_sum_antidiagonal n
    (fun e f => ArithmeticFunction.moebius e * ArithmeticFunction.moebius f *
      twinWeight (e.gcd f))

/-- The archived matrix identity with its double-divisor right side written as the Dirichlet
convolution `1 ∗ 1 ∗ G` in the symbols of the source note. -/
theorem a298826_matrix_crt_convolution (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ))) =
    (n : ℤ) * (ArithmeticFunction.zeta * ArithmeticFunction.zeta * G) n := by
  calc
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        (ArithmeticFunction.moebius e : ℤ) * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        (ArithmeticFunction.moebius f : ℤ) * (f : ℤ)))
      = (n : ℤ) * ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ f ∈ (n / d).divisors,
          (ArithmeticFunction.moebius e : ℤ) *
            (ArithmeticFunction.moebius f : ℤ) *
            (if e.gcd f ∣ 2 then ((e.gcd f : ℕ) : ℤ) else 0) :=
        a298826_matrix_crt n hn
    _ = (n : ℤ) * (ArithmeticFunction.zeta * ArithmeticFunction.zeta * G) n :=
        congrArg (fun value : ℤ => (n : ℤ) * value)
          (double_divisor_sum_eq_dirichlet_convolution n hn)

end Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Conjectures.Cuts.SingularTail12Aux

noncomputable def cd (d N : ℕ) : ℂ :=
  ∑ a ∈ Finset.range d, if Nat.Coprime a d then
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0

noncomputable def Bd (d e N : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
    ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) * cd d N /
    ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))

private theorem cd_two_one : cd 2 1 = -1 := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) * Complex.I := by ring
  simp [cd, Finset.sum_range_succ, hexp]

theorem norm_two (e : ℕ) : ‖Bd 2 e 1‖ = 1 := by
  have hμ := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  rcases Nat.prime_two.eq_one_or_self_of_dvd (Nat.gcd 2 e) (Nat.gcd_dvd_left 2 e) with h | h <;>
    norm_num [Bd, h, cd_two_one, hμ, Nat.totient_two]

theorem harmonic_unbounded (C : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ C < ∑ e ∈ Finset.Icc 1 m, 1 / (e : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp C)
  refine ⟨n + 2, by omega, ?_⟩
  have hle : (n : ℝ) ≤ ((n + 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ n + 2 + 1 by omega)
  have hlog := Real.log_lt_log (Real.exp_pos C) (hn.trans_le hle)
  rw [Real.log_exp] at hlog
  have h := hlog.trans_le (log_add_one_le_harmonic (n + 2))
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

theorem tail_ge_one {f : ℕ → ℝ} (hs : Summable f) (hpos : ∀ d, 0 ≤ f d)
    (h2 : f 2 = 1) : 1 ≤ ∑' d : ℕ, if (1 : ℝ) < (d : ℝ) then f d else 0 := by
  let g (d : ℕ) : ℝ := if (1 : ℝ) < (d : ℝ) then f d else 0
  have hg : Summable g := by
    apply hs.summable_of_eq_zero_or_self
    intro d
    dsimp [g]
    split <;> simp
  have hnon (d : ℕ) : 0 ≤ g d := by
    dsimp [g]
    split <;> first | exact hpos d | exact le_rfl
  have h := hg.le_tsum 2 (fun d _ => hnon d)
  have hg2 : g 2 = 1 := by norm_num [g, h2]
  rwa [hg2] at h

end Conjectures.Cuts.SingularTail12Aux

theorem Conjectures.Cuts.Refute44a6beceb1f786ae57591908 : ¬ (by
  classical
  exact
    let cd : ℕ → ℕ → ℂ := fun d N => ∑ a ∈ Finset.range d, if Nat.Coprime a d then Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * N : ℕ) : ℂ) / (d : ℂ)) else 0
    let Bd : ℕ → ℕ → ℕ → ℂ := fun d e N => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) * cd d N / ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))
    let Sbe : ℕ → ℕ → ℝ := fun e N => if Nat.Coprime e N ∧ Even (N * e) then ∏' p : ℕ, if Nat.Prime p then (if (p : ℕ) ∣ N * e then (p:ℝ) / ((p:ℝ) - 1) else 1 - 1 / ((p:ℝ) - 1)^2) else 1 else 0
    ∃ C : ℝ, 0 < C ∧ ∀ (N e : ℕ) (Q Y : ℝ), 1 ≤ N → 1 ≤ e → 1 ≤ Q → 2 ≤ Y →
      (∀ d : ℕ, 1 ≤ d → ‖Bd d e N‖ ≤ 1) ∧
      Summable (fun d : ℕ => ‖Bd d e N‖) ∧
      (∑' d : ℕ, Bd d e N) = (Sbe e N : ℂ) ∧
      (∑ e' ∈ Finset.Icc 1 (Nat.floor Y), (1 / (e':ℝ)) * (∑' d : ℕ, if Q < (d:ℝ) then ‖Bd d e' N‖ else 0)) ≤ C * Q^(-(1/2:ℝ)) * (Real.log Y)^(5 * N.primeFactors.card)) := by
  classical
  rintro ⟨C, _, h⟩
  obtain ⟨m, hm, hlarge⟩ := Conjectures.Cuts.SingularTail12Aux.harmonic_unbounded C
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let tail (e : ℕ) := ∑' d : ℕ, if (1 : ℝ) < (d : ℝ) then ‖Conjectures.Cuts.SingularTail12Aux.Bd d e 1‖ else 0
  have htail (e : ℕ) (he : 1 ≤ e) : 1 ≤ tail e := by
    have hs : Summable (fun d : ℕ => ‖Conjectures.Cuts.SingularTail12Aux.Bd d e 1‖) :=
      (h 1 e 1 2 (by norm_num) he (by norm_num) (by norm_num)).2.1
    exact Conjectures.Cuts.SingularTail12Aux.tail_ge_one hs (fun _ => norm_nonneg _) (Conjectures.Cuts.SingularTail12Aux.norm_two e)
  have hlower : (∑ e ∈ Finset.Icc 1 m, 1 / (e : ℝ)) ≤
      ∑ e ∈ Finset.Icc 1 m, (1 / (e : ℝ)) * tail e := by
    apply Finset.sum_le_sum
    intro e he
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (htail e (Finset.mem_Icc.mp he).1)
        (by positivity : (0 : ℝ) ≤ 1 / (e : ℝ))
  have hupper : (∑ e ∈ Finset.Icc 1 m, (1 / (e : ℝ)) * tail e) ≤ C := by
    have hu := (h 1 1 1 (m : ℝ) (by norm_num) (by norm_num) (by norm_num) hm').2.2.2
    simpa only [Nat.floor_natCast, Real.one_rpow, Nat.primeFactors_one, Finset.card_empty,
      mul_zero, pow_zero, mul_one, tail, Conjectures.Cuts.SingularTail12Aux.Bd, Conjectures.Cuts.SingularTail12Aux.cd] using hu
  exact (not_lt_of_ge (hlower.trans hupper)) hlarge

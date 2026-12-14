import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuBiwaveDefs
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave

/-!
Adapted from Goldbach-Proofs, ChowlaTypicalLiouvilleCancellation.lean
(hermitian_major_bound and mod_qH_cauchy_schwarz, Apache-2.0).
The two multiplicative waves have distinct frequencies. We group the common
residue as in the Hermitian case and apply the residue estimate to both waves.
-/

open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

private def bandSum {ι : Type*} (S : Finset ι) (f : ι → ℕ) (F : ι → ℂ) (Q r : ℕ) :=
  ∑ i ∈ S, if (f i) % Q = r then F i else 0

private theorem row_coeff {h q r : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (hr : r < h)
    (w : ℕ → ℂ) (b : ℕ) (z : ℂ) :
    (∑ c ∈ range q, w c * (if b % (q * h) = r + c * h then z else 0)) =
      if b % h = r then w ((b / h) % q) * z else 0 := by
  by_cases hb : b % h = r
  · have he : b % (q * h) = r + ((b / h) % q) * h := by
      rw [mul_comm q h, Nat.mod_mul, hb, mul_comm h]
    rw [ite_eq_left hb, sum_eq_single ((b / h) % q)]
    · rw [ite_eq_left he]
    · intro c _ hc
      have hne : b % (q * h) ≠ r + c * h := by
        intro hx
        exact hc (Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel (hx.symm.trans he)))
      rw [ite_eq_right hne, mul_zero]
    · exact fun hm => False.elim (hm (mem_range.mpr (Nat.mod_lt _ hq)))
  · rw [ite_eq_right hb]
    refine sum_eq_zero fun c _ => ?_
    have hne : b % (q * h) ≠ r + c * h := by
      intro hx
      apply hb
      have hm := congrArg (· % h) hx
      rwa [Nat.mod_mul_left_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr] at hm
    rw [ite_eq_right hne, mul_zero]

private theorem row_sum {ι : Type*} {h q r : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (hr : r ∈ range h)
    (w : ℕ → ℂ) (S : Finset ι) (f : ι → ℕ) (F : ι → ℂ) :
    (∑ c ∈ range q, w c * bandSum S f F (q * h) (r + c * h)) =
      ∑ i ∈ S, if f i % h = r then w ((f i / h) % q) * F i else 0 := by
  simp only [bandSum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => row_coeff hh hq (mem_range.mp hr) w (f i) (F i)

private def rowJoin {ι : Type*} (q h : ℕ) (w : ℕ → ℂ) (S : Finset ι)
    (f : ι → ℕ) (F : ι → ℂ) (r : ℕ) :=
  ∑ c ∈ range q, w c * bandSum S f F (q * h) (r + c * h)

private theorem rows_pair {ι : Type*} {q h : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q)
    (w : ℕ → ℂ) (S : Finset ι) (f : ι → ℕ) (F G : ι → ℂ) :
    (∑ i ∈ S, ∑ j ∈ S, if f i % h = f j % h then
      (w ((f i / h) % q) * F i) * star (w ((f j / h) % q) * G j) else 0) =
      ∑ r ∈ range h, rowJoin q h w S f F r * star (rowJoin q h w S f G r) := by
  let g (A : ι → ℂ) (r : ℕ) (i : ι) :=
    if f i % h = r then w ((f i / h) % q) * A i else 0
  have e (r : ℕ) (hr : r ∈ range h) (A : ι → ℂ) :
      rowJoin q h w S f A r = ∑ i ∈ S, g A r i :=
    row_sum hh hq hr w S f A
  symm
  trans ∑ r ∈ range h, (∑ i ∈ S, g F r i) * star (∑ j ∈ S, g G r j)
  · exact sum_congr rfl fun r hr => by rw [e r hr F, e r hr G]
  simp only [star_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (f i % h)]
  · by_cases hmod : f i % h = f j % h
    · simp [g, hmod]
    · simp [g, hmod, Ne.symm hmod]
  · intro r _ hr
    simp [g, hr.symm]
  · exact fun hm => False.elim (hm (mem_range.mpr (Nat.mod_lt _ hh)))

private theorem rows_norm {h : ℕ} (L R : ℕ → ℂ) {X Y : ℝ}
    (hl : (∑ r ∈ range h, ‖L r‖ ^ 2) ≤ X)
    (hr : (∑ r ∈ range h, ‖R r‖ ^ 2) ≤ Y) :
    ‖∑ r ∈ range h, L r * star (R r)‖ ≤ X + Y := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add hl hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul, norm_star]
  nlinarith only [sq_nonneg (‖L r‖ - ‖R r‖), sq_nonneg ‖L r‖, sq_nonneg ‖R r‖]

private theorem rows_bound {ι : Type*} {q h : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q)
    (w : ℕ → ℂ) (S : Finset ι) (f : ι → ℕ) (F G : ι → ℂ)
    (hw : ∀ c < q, ‖w c‖ ≤ 1) :
    ‖∑ i ∈ S, ∑ j ∈ S, if f i % h = f j % h then
      (w ((f i / h) % q) * F i) * star (w ((f j / h) % q) * G j) else 0‖ ≤
      (q : ℝ) * ((∑ r ∈ range (q * h), ‖bandSum S f F (q * h) r‖ ^ 2) +
        (∑ r ∈ range (q * h), ‖bandSum S f G (q * h) r‖ ^ 2)) := by
  have hcs := mod_qH_cauchy_schwarz hq hh w hw
  rw [rows_pair hh hq, mul_add]
  exact rows_norm (rowJoin q h w S f F) (rowJoin q h w S f G)
    (hcs (bandSum S f F (q * h))) (hcs (bandSum S f G (q * h)))

private abbrev Triple := ℕ × ℕ × ℕ

private def triples {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (M N : ℕ) :
    Finset Triple := prodSet P ×ˢ Ioc M (2 * M) ×ˢ Ioc N (2 * N)

private def prod3 (x : Triple) := x.1 * x.2.1 * x.2.2

private def amp (h Z : ℕ) (j : ℤ) (q j_arc : ℕ) (ω t : ℝ) (β : ℕ → ℂ)
    (x : Triple) : ℂ :=
  let b := x.1
  let m := x.2.1
  let n := x.2.2
  (GoldbachVaughan.jv j b : ℂ) *
    GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
    ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
    β n * ((b : ℂ) * (m : ℂ) * (n : ℂ)) ^ ((t : ℂ) * Complex.I)

private def weight (q j_arc c : ℕ) : ℂ :=
  GoldbachVaughan.eC (-(j_arc : ℝ) / (q : ℝ) * (c : ℝ))

private theorem weight_bound (q j_arc c : ℕ) : ‖weight q j_arc c‖ ≤ 1 := by
  unfold weight GoldbachVaughan.eC
  rw [Complex.norm_exp]
  simp

private theorem amp_energy {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h M N Z q : ℕ) (j : ℤ) (j_arc : ℕ) (ω t : ℝ) (β : ℕ → ℂ) :
    (∑ r ∈ range (q * h),
      ‖bandSum (triples P M N) prod3 (amp h Z j q j_arc ω t β) (q * h) r‖ ^ 2) =
    Pwr P h (q * h) M N Z j q (j_arc : ℤ) ω t β := by
  simp only [bandSum, triples, prod3, amp, sum_product, Pwr, G, Int.cast_natCast]
  rfl

private theorem amp_pair {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h Z q : ℕ) (j : ℤ) (j_arc : ℕ) (ω t u : ℝ) (β : ℕ → ℂ) (x y : Triple) :
    cTerm P h Z j β y.1 x.1 x.2.1 x.2.2 y.2.1 y.2.2 *
        ph h j q j_arc ω t u y.1 x.1 x.2.1 x.2.2 y.2.1 y.2.2 =
      if prod3 x % h = prod3 y % h then
        (weight q j_arc ((prod3 x / h) % q) * amp h Z j q j_arc ω t β x) *
          star (weight q j_arc ((prod3 y / h) % q) * amp h Z j q j_arc ω (t - u) β y)
      else 0 := by
  unfold ph prod3
  split
  · simp only [cTerm, weight, amp, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · rw [mul_zero]

private theorem reorder {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (M N : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N), f a b m n r s) =
    ∑ x ∈ triples P M N, ∑ y ∈ triples P M N,
      f y.1 x.1 x.2.1 x.2.2 y.2.1 y.2.2 := by
  simp only [triples, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_comm

/-- The two wave factors are controlled by the sum of their residue energies. -/
theorem biwave_bound {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z q : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (j : ℤ) (j_arc : ℕ)
    (ω t u : ℝ) (β : ℕ → ℂ) :
    ‖∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
      ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
      cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s‖ ≤
    (q : ℝ) * (Pwr P h (q * h) M N Z j q (j_arc : ℤ) ω t β +
      Pwr P h (q * h) M N Z j q (j_arc : ℤ) ω (t - u) β) := by
  rw [reorder P M N (fun a b m n r s =>
    cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s)]
  simp only [amp_pair]
  have hb := rows_bound hh hq (weight q j_arc) (triples P M N) prod3
    (amp h Z j q j_arc ω t β) (amp h Z j q j_arc ω (t - u) β)
    (fun c _ => weight_bound q j_arc c)
  rwa [amp_energy, amp_energy] at hb

end CU.MA
end

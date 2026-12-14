import Conjectures.Goldbach.Anon03Double.BiwaveDefs
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWave
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.Anon03Double.ResidueRaw
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWtInt
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueInt

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
ChowlaLiouvilleUniformShifts.CuBiwave,
ChowlaLiouvilleUniformShifts.CuResidueKernel,
ChowlaLiouvilleUniformShifts.CuResidueSum,
ChowlaLiouvilleUniformShifts.CuResidueBound,
ChowlaLiouvilleUniformShifts.CuResidue.

For the positive translate we reverse the two frequencies of the pool variable.
The kernel acting on the difference of products keeps its original sign.
-/

section
open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace ADouble.MA
open CU.MA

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
    GoldbachVaughan.eC ((-(j_arc : ℝ) / (q : ℝ) + -ω / (2 : ℝ) ^ j) * (b : ℝ)) *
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
    Pwr P h (q * h) M N Z j q (-(j_arc : ℤ)) (-ω) t β := by
  simp only [bandSum, triples, prod3, amp, sum_product, Pwr, G, Int.cast_neg, Int.cast_natCast]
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
    (q : ℝ) * (Pwr P h (q * h) M N Z j q (-(j_arc : ℤ)) (-ω) t β +
      Pwr P h (q * h) M N Z j q (-(j_arc : ℤ)) (-ω) (t - u) β) := by
  rw [reorder P M N (fun a b m n r s =>
    cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s)]
  simp only [amp_pair]
  have hb := rows_bound hh hq (weight q j_arc) (triples P M N) prod3
    (amp h Z j q j_arc ω t β) (amp h Z j q j_arc ω (t - u) β)
    (fun c _ => weight_bound q j_arc c)
  rwa [amp_energy, amp_energy] at hb

end ADouble.MA
end
end

section
open Finset MeasureTheory Complex
open scoped BigOperators Classical

noncomputable section
namespace ADouble.MA
open CU.MA

def residueKernel (D R ω t u : ℝ) : ℂ :=
  GoldbachSubexp.G2D_hat GoldbachMod8a.q5e R ω t u *
    ((D : ℂ) ^ (-(u : ℂ) * Complex.I))

theorem residueKernel_continuous {D R : ℝ} (hD : 0 < D) (hR : 1 ≤ R) (ω : ℝ) :
    Continuous (fun p : ℝ × ℝ => residueKernel D R ω p.2 p.1) := by
  have hH := GoldbachSubexp.H2D_hat_continuous
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx) hR ω
  have hlin : Continuous (fun p : ℝ × ℝ => (p.2 / (2 * Real.pi * R), p.1 / (2 * Real.pi))) :=
    (continuous_snd.div_const _).prodMk (continuous_fst.div_const _)
  have hpow : Continuous (fun p : ℝ × ℝ => (D : ℂ) ^ (-(p.1 : ℂ) * Complex.I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hD.ne' : (D : ℂ) ≠ 0)]
    fun_prop
  exact (continuous_const.mul (hH.comp hlin)).mul hpow

theorem residueKernel_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ {D R : ℝ}, 0 < D → 1 ≤ R → ∀ ω t u : ℝ,
      ‖residueKernel D R ω t u‖ ≤
        C * (1 / R) * (1 + |ω|)^4 * w R t * w 1 u := by
  obtain ⟨C, hC, hdec⟩ := GoldbachSubexp.G2D_hat_decay
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx)
  refine ⟨C, hC, fun {D R} hD hR ω t u => ?_⟩
  unfold residueKernel w
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simpa only [Complex.mul_I_re, neg_im, ofReal_im, neg_zero, Real.rpow_zero, mul_one]
    using (show ‖GoldbachSubexp.G2D_hat GoldbachMod8a.q5e R ω t u‖ *
        D ^ (-(u : ℂ) * Complex.I).re ≤
      C * (1 / R) * (1 + |ω|)^4 * (1 + |t| / (2 * Real.pi * R)) ^ (-(2:ℝ)) *
        (1 + |u| / (2 * Real.pi)) ^ (-(2:ℝ)) from by
      simpa [Complex.mul_I_re] using hdec hR ω t u)

private lemma product_bounds {M N b m n : ℕ} {j : ℤ}
    (hb : GoldbachVaughan.jv j b ≠ 0) (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N)) :
    let D := (2:ℝ)^j * ((M:ℝ)*N)
    D ≤ ((b*m*n:ℕ):ℝ) ∧ ((b*m*n:ℕ):ℝ) ≤ 16 * D := by
  intro D
  have h := GoldbachVaughan.q0v hb
  have hm₁ : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).1.le
  have hm₂ : (m:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).2
  have hn₁ : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1.le
  have hn₂ : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
  dsimp only [D]
  push_cast
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul h.2.1.le hm₁ (by positivity) (by positivity)) hn₁
      (by positivity) (by positivity)
  · calc (b:ℝ) * m * n ≤ (4*(2:ℝ)^j) * (2*M) * (2*N) :=
          mul_le_mul (mul_le_mul h.2.2.le hm₂ (by positivity) (by positivity)) hn₂
            (by positivity) (by positivity)
      _ = _ := by ring

lemma residue_products {k : ℕ} {P : GoldbachQuasiRh.PrimePoolData k}
    {h Z : ℕ} {j : ℤ} {β : ℕ → ℂ} {a b m n r s : ℕ}
    (hc : cTerm P h Z j β a b m n r s ≠ 0) :
    GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 := by
  constructor <;> intro hz <;> apply hc <;> simp [cTerm, hz]

set_option maxHeartbeats 800000 in
theorem residue_separate {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (j : ℤ) {R : ℝ} (hR_eq : R = (M:ℝ) * N / h) (hR : 1 ≤ R)
    (β : ℕ → ℂ) (q j_arc : ℕ) (ω : ℝ) (a b : ℕ) {m n r s : ℕ}
    (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N))
    (hr : r ∈ Ioc M (2*M)) (hs : s ∈ Ioc N (2*N)) :
    cTerm P h Z j β a b m n r s * residueRaw h ((2:ℝ)^j) q j_arc ω a b m n r s =
      ∫ u : ℝ, ∫ t : ℝ, residueKernel ((2:ℝ)^j * ((M:ℝ)*N)) R ω t u *
        (cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s) := by
  by_cases hc : cTerm P h Z j β a b m n r s = 0
  · simp [hc]
  obtain ⟨ha,hb⟩ := residue_products hc
  obtain ⟨h1l, h1u⟩ := product_bounds hb hm hn
  obtain ⟨h2l, h2u⟩ := product_bounds ha hr hs
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hden : (2:ℝ)^j * ((M:ℝ)*N) / R = (h:ℝ) * (2:ℝ)^j := by
    rw [hR_eq]; field_simp
  have hsep := GoldbachSubexp.G2D_hat_separation
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx)
    (ω := ω) hR (by positivity) (by positivity) h1l h1u h2l h2u
  have hsub : ((b*m*n:ℕ):ℝ) - ((a*r*s:ℕ):ℝ) =
      (((b*m*n:ℤ) - (a*r*s:ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hden, hsub, ← mul_div_assoc, ← div_mul_eq_mul_div, neg_div] at hsep
  change GoldbachMod8a.q5e _ * GoldbachVaughan.eC _ = _ at hsep
  by_cases he : (b * m * n) % h = (a * r * s) % h
  · simp only [residueRaw, ph, he, ↓reduceIte]
    rw [hsep, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast, ← star_wave (a*r*s) t u]
    simp only [Nat.cast_mul, residueKernel]
    ring
  · simp [residueRaw, ph, he]

end ADouble.MA
end
end

section
open Finset MeasureTheory Complex
open scoped BigOperators Classical
noncomputable section
namespace ADouble.MA
open CU.MA

private theorem norm_wave_le (a b c : ℕ) (t : ℝ) :
    ‖((a:ℂ) * b * c) ^ ((t:ℂ) * Complex.I)‖ ≤ 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [Complex.natCast_arg]
  simp

theorem ph_norm (h : ℕ) (j : ℤ) (q j_arc : ℕ) (ω t u : ℝ) (a b m n r s : ℕ) :
    ‖ph h j q j_arc ω t u a b m n r s‖ ≤ 1 := by
  have he (x : ℝ) : ‖GoldbachVaughan.eC x‖ = 1 := by
    unfold GoldbachVaughan.eC
    rw [Complex.norm_exp]
    simp
  unfold ph
  split
  · simp only [norm_mul, norm_star, he, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_wave_le a r s (t-u))).trans
      (norm_wave_le b m n t)
  · simp

theorem cTerm_ph_continuous {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h Z : ℕ) (j : ℤ) (q j_arc : ℕ) (ω : ℝ) (β : ℕ → ℂ) (a b : ℕ)
    {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    Continuous (fun p : ℝ × ℝ =>
      cTerm P h Z j β a b m n r s * ph h j q j_arc ω p.2 p.1 a b m n r s) := by
  by_cases hc : cTerm P h Z j β a b m n r s = 0
  · simp only [hc,zero_mul]
    exact continuous_const
  have ha : GoldbachVaughan.jv j a ≠ 0 := by intro he; exact hc (by simp [cTerm,he])
  have hb : GoldbachVaughan.jv j b ≠ 0 := by intro he; exact hc (by simp [cTerm,he])
  have hap : 0 < a := Nat.cast_pos.mp ((by positivity : 0 < (2:ℝ)^j).trans (GoldbachVaughan.q0v ha).2.1)
  have hbp : 0 < b := Nat.cast_pos.mp ((by positivity : 0 < (2:ℝ)^j).trans (GoldbachVaughan.q0v hb).2.1)
  unfold ph
  split
  · simp_rw [Complex.cpow_def_of_ne_zero (show (b:ℂ)*m*n ≠ 0 from mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hbp.ne') (Nat.cast_ne_zero.mpr hm.ne')) (Nat.cast_ne_zero.mpr hn.ne')),
      Complex.cpow_def_of_ne_zero (show (a:ℂ)*r*s ≠ 0 from mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hap.ne') (Nat.cast_ne_zero.mpr hr.ne')) (Nat.cast_ne_zero.mpr hs.ne'))]
    fun_prop
  · exact continuous_const

private lemma slice_continuous (G : ℝ → ℝ → ℂ)
    (hc : Continuous (Function.uncurry G)) (u : ℝ) : Continuous (G u) := by
  have hf : Continuous (fun t : ℝ => (u, t)) := continuous_const.prodMk continuous_id
  have h := hc.comp hf
  exact h

/- Common majorant for the finite sum in the order of integration used in
   Goldbach-Proofs, MoebiusShiftedPrimesSubexpShift.lean, q72_char_mellin_bound. -/
set_option maxHeartbeats 800000 in
private lemma sum_integral_pair {ι : Type} (S : Finset ι) (F : ι → ℝ → ℝ → ℂ)
    (B : ι → ℝ) (hF : ∀ i ∈ S, Continuous (fun x : ℝ × ℝ => F i x.2 x.1) ∧
      ∀ t u : ℝ, ‖F i t u‖ ≤ B i)
    {D R : ℝ} (hD : 0 < D) (hR : 1 ≤ R) (ω : ℝ) :
    (∑ i ∈ S, ∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * F i t u) =
      ∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * ∑ i ∈ S, F i t u := by
  obtain ⟨C, _, hdec⟩ := residueKernel_decay
  let A (i : ι) := C * (1 / R) * (1 + |ω|)^4 * B i
  let K (i : ι) (u t : ℝ) := residueKernel D R ω t u * F i t u
  have hKcont : ∀ i ∈ S, Continuous (Function.uncurry (K i)) :=
    fun i hi => (residueKernel_continuous hD hR ω).mul (hF i hi).1
  have hKbd : ∀ i ∈ S, ∀ u t : ℝ, ‖K i u t‖ ≤ (A i * w 1 u) * w R t := by
    intro i hi u t
    dsimp only [K, A]
    rw [norm_mul]
    calc _ ≤ C * (1/R) * (1 + |ω|)^4 * w R t * w 1 u * B i :=
            mul_le_mul (hdec hD hR ω t u) ((hF i hi).2 t u) (norm_nonneg _)
              ((norm_nonneg _).trans (hdec hD hR ω t u))
        _ = _ := by ring
  have hi_t : ∀ i ∈ S, ∀ u : ℝ, Integrable (K i u) volume := by
    intro i hi u
    have hc := slice_continuous (K i) (hKcont i hi) u
    exact ((w_integrable hR).const_mul (A i * w 1 u)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (hKbd i hi u))
  have hi_u : ∀ i ∈ S, Integrable (fun u : ℝ => ∫ t : ℝ, K i u t) volume := by
    intro i hi
    refine (((w_integrable le_rfl).const_mul (A i)).mul_const (∫ t : ℝ, w R t)).mono'
      (hKcont i hi).aestronglyMeasurable.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun u => ?_
    calc ‖∫ t : ℝ, K i u t‖ ≤ ∫ t : ℝ, A i * w 1 u * w R t :=
            norm_integral_le_of_norm_le ((w_integrable hR).const_mul _)
              (Filter.Eventually.of_forall (hKbd i hi u))
        _ = _ := MeasureTheory.integral_const_mul _ _
  rw [← integral_finsetSum S hi_u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_finsetSum S (f := fun i => K i u) (fun i hi => hi_t i hi u)]
  simp only [K, Finset.mul_sum]

abbrev ResidueIndex := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def residueBox (A : Finset ℕ) (M N : ℕ) : Finset ResidueIndex :=
  A ×ˢ (A ×ˢ (Ioc M (2*M) ×ˢ (Ioc N (2*N) ×ˢ (Ioc M (2*M) ×ˢ Ioc N (2*N)))))

def sampleResidue (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (x : ResidueIndex) : ℂ :=
  f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

set_option maxHeartbeats 800000 in
theorem residue_box_separate {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (j : ℤ) {R : ℝ} (hR_eq : R = (M:ℝ) * N / h) (hR : 1 ≤ R)
    (β : ℕ → ℂ) (q j_arc : ℕ) (ω : ℝ) (A : Finset ℕ) :
    (∑ x ∈ residueBox A M N, sampleResidue (cTerm P h Z j β) x *
      sampleResidue (residueRaw h ((2:ℝ)^j) q j_arc ω) x) =
    ∫ u : ℝ, ∫ t : ℝ, residueKernel ((2:ℝ)^j * ((M:ℝ)*N)) R ω t u *
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        ∑ r ∈ Ioc M (2*M), ∑ s ∈ Ioc N (2*N),
          cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s) := by
  let F := fun (x : ResidueIndex) (t u : ℝ) =>
    sampleResidue (cTerm P h Z j β) x * sampleResidue (ph h j q j_arc ω t u) x
  have hD : 0 < (2:ℝ)^j * ((M:ℝ)*N) := by
    have : 0 < M := hM
    have : 0 < N := hN
    positivity
  have hcomm := sum_integral_pair (residueBox A M N) F
    (fun x => ‖sampleResidue (cTerm P h Z j β) x‖)
    (by
      rintro ⟨a,b,m,n,r,s⟩ hx
      simp only [residueBox, mem_product] at hx
      obtain ⟨_, _, hm, hn, hr, hs⟩ := hx
      constructor
      · exact cTerm_ph_continuous P h Z j q j_arc ω β a b
          (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
          (Nat.zero_lt_of_lt (mem_Ioc.mp hr).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1)
      · intro t u
        dsimp only [F, sampleResidue]
        exact (norm_mul _ _).trans_le
          (mul_le_of_le_one_right (norm_nonneg _) (ph_norm h j q j_arc ω t u a b m n r s)))
    hD hR ω
  refine Eq.trans ?_ (hcomm.trans ?_)
  · refine sum_congr rfl ?_
    rintro ⟨a,b,m,n,r,s⟩ hx
    simp only [residueBox, mem_product] at hx
    obtain ⟨_, _, hm, hn, hr, hs⟩ := hx
    exact residue_separate P hh hM hN j hR_eq hR β q j_arc ω a b hm hn hr hs
  · simp only [residueBox, Finset.sum_product, F, sampleResidue]

end ADouble.MA
end
end

section
open Finset MeasureTheory Complex
open scoped BigOperators Classical

noncomputable section
namespace ADouble.MA
open CU.MA

theorem residue_integral_bound {D R C B : ℝ} {q : ℕ}
    (hR : 1 ≤ R) (hC : 0 < C) (ω : ℝ)
    (hdec : ∀ t u : ℝ, ‖residueKernel D R ω t u‖ ≤
        C * (1 / R) * (1 + |ω|)^4 * w R t * w 1 u)
    (F : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ)
    (hF : ∀ t u : ℝ, ‖F t u‖ ≤ (q : ℝ) * p t u)
    (hi : (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u * p t u) volume) ∧
      Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u * p t u) volume)
    (hp : (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * p t u) ≤ B) :
    ‖∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * F t u‖ ≤
      C * (1 / R) * (1 + |ω|)^4 * q * B := by
  have hRp : 0 < R := by linarith
  let A := C * (1 / R) * (1 + |ω|)^4 * q
  have hA : 0 ≤ A := by unfold A; positivity
  have ht : ∀ u : ℝ, ‖∫ t : ℝ, residueKernel D R ω t u * F t u‖ ≤
      A * ∫ t : ℝ, w R t * w 1 u * p t u := by
    intro u
    rw [← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi.1 u).const_mul A)
      (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [A]
    rw [norm_mul]
    calc _ ≤ C * (1/R) * (1 + |ω|)^4 * w R t * w 1 u * ((q:ℝ) * p t u) :=
            mul_le_mul (hdec t u) (hF t u) (norm_nonneg _)
              ((norm_nonneg _).trans (hdec t u))
        _ = _ := by ring
  calc _ ≤ ∫ u : ℝ, A * ∫ t : ℝ, w R t * w 1 u * p t u :=
            norm_integral_le_of_norm_le (hi.2.const_mul A) (Filter.Eventually.of_forall ht)
      _ ≤ _ := by
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hp hA

private theorem arc_sum_bound {C T B R : ℝ} (hC : 0 < C)
    (hT : 1 ≤ T) (hB : 0 ≤ B) (hR : 1 ≤ R) (F : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q ∈ Icc 1 ⌊T⌋₊, ∀ j ∈ (range q).filter (fun j => j.Coprime q),
      ∀ ω ∈ Set.Icc (-2*T) (2*T), ‖F q j ω‖ ≤ C * (1/R) * (1 + |ω|)^4 * q * B) :
    ‖∑ q ∈ Icc 1 ⌊T⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
      ∫ ω in Set.Icc (-2*T) (2*T), F q j ω‖ ≤ (324*C) * T^8 * B / R := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  let K := C * (1/R) * (3*T)^4 * T * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf := Nat.floor_le hT0.le
  have hvol : volume.real (Set.Icc (-2*T) (2*T)) = 4*T := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hinner : ∀ q ∈ Icc 1 ⌊T⌋₊,
      ‖∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2*T) (2*T), F q j ω‖ ≤ T * (K * (4*T)) := by
    intro q hq
    have hqT : (q:ℝ) ≤ T :=
      (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hf
    let J := (range q).filter (fun j => j.Coprime q)
    have hJ : (J.card:ℝ) ≤ T := by
      have h : J.card ≤ q := (card_filter_le _ _).trans_eq (card_range _)
      exact (Nat.cast_le.mpr h).trans hqT
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ J, K * (4*T) := by
            refine sum_le_sum (fun j hj => ?_)
            rw [← hvol]
            refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
            intro ω hω
            have h1ω : 1 + |ω| ≤ 3*T := by
              have hh : |ω| ≤ 2*T := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
              linarith
            refine (hF q hq j hj ω hω).trans ?_
            dsimp only [K]
            gcongr
        _ = (J.card:ℝ) * (K * (4*T)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
  have hcards : ((Icc 1 ⌊T⌋₊).card : ℝ) ≤ T := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hf
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q ∈ Icc 1 ⌊T⌋₊, T * (K * (4*T)) := sum_le_sum hinner
      _ = ((Icc 1 ⌊T⌋₊).card:ℝ) * (T * (K * (4*T))) := by simp
      _ ≤ T * (T * (K * (4*T))) := mul_le_mul_of_nonneg_right hcards (by positivity)
      _ = _ := by dsimp [K]; ring

set_option maxHeartbeats 800000 in
theorem residue_arcs {C R B V : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hV : 0 < V) (S : Finset ResidueIndex) (c : ResidueIndex → ℂ)
    {h : ℕ} (hh : 1 ≤ h) {A0 L Y : ℝ} (hT : 1 ≤ L^A0) (hY : 0 < Y)
    (hd : ∀ K : ℤ, (∫ φ in GoldbachVaughan.q4r A0 L Y, GoldbachVaughan.eC (φ * (K : ℝ))) =
      (Y : ℂ)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊,
          ∑ j ∈ (range q).filter (fun j => j.Coprime q),
            ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
              GoldbachVaughan.eC (((j : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ)))
    (hb : ∀ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∀ j ∈ (range q).filter (fun j => j.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        ‖∑ x ∈ S, c x * sampleResidue (residueRaw h Y q j ω) x‖ ≤
          C * (1/R) * (1 + |ω|)^4 * q * B) :
    ‖((V ^ (-2 : ℝ) : ℝ) : ℂ) * ∑ x ∈ S, c x * sampleResidue (fun a b m n r s =>
      GoldbachMod8a.q5f h A0 L Y ((b*m*n:ℤ) - (a*r*s:ℤ)) a b) x‖ ≤
      V ^ (-2 : ℝ) * Y⁻¹ * (324*C) * (L^A0)^8 * B / R := by
  let g := fun (q j : ℕ) (x : ResidueIndex) (ω : ℝ) =>
    c x * sampleResidue (residueRaw h Y q j ω) x
  have heq : ∀ x ∈ S, c x * sampleResidue (fun a b m n r s =>
      GoldbachMod8a.q5f h A0 L Y ((b*m*n:ℤ) - (a*r*s:ℤ)) a b) x =
      (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), g q j x ω := by
    intro x _
    dsimp only [g, sampleResidue]
    rw [residue_q5f hh hY hd, mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul]
  let F := fun (q j : ℕ) (ω : ℝ) => ∑ x ∈ S, g q j x ω
  have hsum :
      (∑ x ∈ S, ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), g q j x ω) =
      ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), F q j ω := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    symm
    refine integral_finsetSum S (f := g q j) ?_
    intro x _
    have hc : Continuous (g q j x) :=
      (continuous_const (y := c x)).mul (residueRaw_continuous h Y q j x.1 x.2.1
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    exact hc.integrableOn_Icc
  rw [sum_congr rfl heq, ← Finset.mul_sum, hsum, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ V ^ (-2:ℝ)),
    Real.norm_of_nonneg hY.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (arc_sum_bound hC hT hB hR F hb) (by positivity : 0 ≤ Y⁻¹))
    (by positivity : 0 ≤ V ^ (-2:ℝ))).trans_eq ?_
  ring

end ADouble.MA
end
end

section
open Finset MeasureTheory ChowlaMajor
open scoped BigOperators Classical

noncomputable section
namespace ADouble.MA
open CU.MA

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def majSum {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h M N Z : ℕ)
    (j : ℤ) (A0 L_maj : ℝ) (β : ℕ → ℂ) : ℂ :=
  (((∏ i : Fin k, P.V i) ^ (-2 : ℝ) : ℝ) : ℂ) *
    ∑ a ∈ prodSet P, ∑ b ∈ prodSet P,
      ∑ m ∈ Ioc M (2 * M), ∑ n ∈ Ioc N (2 * N),
        ∑ r ∈ Ioc M (2 * M), ∑ s ∈ Ioc N (2 * N),
          (GoldbachVaughan.jv j a : ℂ) * (GoldbachVaughan.jv j b : ℂ) *
          ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
          star ((if r.Coprime h then (1 : ℂ) else 0) * ((moebius r : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z r) *
          β n * star (β s) *
          GoldbachMod8a.q5f h A0 L_maj ((2 : ℝ) ^ j)
            ((b * m * n : ℤ) - (a * r * s : ℤ)) (a : ℤ) (b : ℤ)

theorem hermitian_major_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) {h M N Z : ℕ},
      1 ≤ h → 1 ≤ M → 1 ≤ N → ∀ (j : ℤ) {A0 L_maj R : ℝ},
      1 ≤ L_maj ^ A0 → 8 * (L_maj ^ A0) ^ 3 < (2 : ℝ) ^ j →
      R = (M : ℝ) * N / h → 1 ≤ R → ∀ (β : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊, ∀ j_arc ∈ (range q).filter (fun a => a.Coprime q),
       ∀ ω ∈ Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
       (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u *
         (Pwr P h (q*h) M N Z j q (-(j_arc : ℤ)) (-ω) t β + Pwr P h (q*h) M N Z j q (-(j_arc : ℤ)) (-ω) (t-u) β)) ≤ B) →
      ‖majSum P h M N Z j A0 L_maj β‖ ≤
        (∏ i : Fin k, P.V i) ^ (-2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ * C * (L_maj ^ A0)^8 * B / R := by
  obtain ⟨C, hC, hdec⟩ := residueKernel_decay
  refine ⟨324*C, by positivity, ?_⟩
  intro k P h M N Z hh hM hN j A0 L_maj R hLA0 hY hReq hR β B hB hb
  have hV : 0 < ∏ i : Fin k, P.V i := Finset.prod_pos fun i _ => P.V_pos i
  have hYpos : 0 < (2 : ℝ)^j := by positivity
  have hD : 0 < (2:ℝ)^j * ((M:ℝ)*N) :=
    mul_pos hYpos (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hN))
  have hbox : ∀ q ∈ Icc 1 ⌊L_maj ^ A0⌋₊,
      ∀ j_arc ∈ (range q).filter (fun j_arc => j_arc.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L_maj ^ A0) (2 * L_maj ^ A0),
        ‖∑ x ∈ residueBox (prodSet P) M N, sampleResidue (cTerm P h Z j β) x *
          sampleResidue (residueRaw h ((2:ℝ)^j) q j_arc ω) x‖ ≤
              C * (1/R) * (1 + |ω|)^4 * q * B := by
    intro q hq j_arc hj ω hω
    rw [residue_box_separate P hh hM hN j hReq hR β q j_arc ω (prodSet P)]
    exact residue_integral_bound hR hC ω (hdec hD hR ω)
      (fun t u =>
        ∑ a ∈ prodSet P, ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
          ∑ r ∈ Ioc M (2*M), ∑ s ∈ Ioc N (2*N),
            cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s)
      (fun t u => Pwr P h (q*h) M N Z j q (-(j_arc : ℤ)) (-ω) t β +
                  Pwr P h (q*h) M N Z j q (-(j_arc : ℤ)) (-ω) (t-u) β)
      (fun t u => biwave_bound P hh (mem_Icc.mp hq).1 j j_arc ω t u β)
      (residue_integrable P h (q*h) M N Z j q (-(j_arc : ℤ)) (-ω) β hR)
      (hb q hq j_arc hj ω hω)
  have hsum := residue_arcs hC hR hB hV (residueBox (prodSet P) M N)
    (sampleResidue (cTerm P h Z j β)) hh hLA0 hYpos (qdl_local hLA0 hY) hbox
  simpa only [residueBox, sampleResidue, Finset.sum_product, cTerm, majSum] using hsum

end ADouble.MA
end
end

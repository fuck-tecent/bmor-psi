import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums

/-!
# Off-Diagonal Main Term Evaluation for Montgomery (1970)

Evaluates the truncated singular-series off-diagonal sum
`2 * ∑_{q ∈ (Q₁, Q]} ∑_{1 ≤ k ≤ N/q} (N + 1 - q * k) * truncSing D (q * k)`
and shows exact cancellation against `N^2 * ∑_{q ∈ (Q₁, Q]} 1 / φ(q)` up to
`O(Q * N * (1 + log(N/Q)) + Q₁ * N * (1 + log(N/Q₁)) + N * (N/Q₁) * (D + 1) + N^2 * (1 + log Q₁) / Q₁)`.
-/

namespace Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
noncomputable section

open Finset
open scoped BigOperators Classical ComplexConjugate
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

def truncSing (D h : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, (GoldbachMajorArc.coefficient d h).re

lemma ram_one_norm_le_one (d : ℕ) (hd : 1 ≤ d) : ‖GoldbachMajorArc.ram d 1‖ ≤ 1 := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.ram_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ j =>
      rw [GoldbachMajorArc.ram_primePower p j 1 hp]
      have h1 : ¬ p ^ (j + 1) ∣ 1 := by
        intro h
        have := Nat.dvd_one.mp h
        have hgt : 1 < p ^ (j + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero j)
        omega
      rw [ite_eq_right h1]
      cases j with
      | zero => simp
      | succ m =>
        have h2 : ¬ p ^ (m + 1) ∣ 1 := by
          intro h
          have := Nat.dvd_one.mp h
          have hgt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
          omega
        simp [h2]
  | coprime u v hu hv huv iu iv =>
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) huv, norm_mul]
    exact (mul_le_mul (iu (by omega)) (iv (by omega)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma ram_norm_le_totient (d h : ℕ) : ‖GoldbachMajorArc.ram d h‖ ≤ (d.totient : ℝ) := by
  unfold GoldbachMajorArc.ram
  refine (norm_sum_le _ _).trans ?_
  have hterm (a : ℕ) : ‖GoldbachMajorArc.phase ((h : ℝ) * (a : ℝ) / (d : ℝ))‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  simp_rw [hterm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.range d).filter (fun a => a.Coprime d)).card = d.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ => Nat.coprime_comm
  exact_mod_cast hcard.le

lemma coefficient_re_of_dvd {d h : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ h) :
    (GoldbachMajorArc.coefficient d h).re = sqfreeWeight d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.coefficient_one, sqfreeWeight_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        rw [pow_one, GoldbachMajorArc.coefficient_prime hp h, Complex.ofReal_re]
        rw [GoldbachMajorArc.localCoefficient, ite_eq_left (by simpa using hdvd)]
        rw [sqfreeWeight, ite_eq_left hp.squarefree, Nat.totient_prime hp,
          Nat.cast_sub hp.one_le, Nat.cast_one]
      | succ m =>
        have hnsq : ¬ Squarefree (p ^ (m + 2)) := by
          intro hsq
          have h2 : p * p ∣ p ^ (m + 2) := by
            rw [← sq]
            exact pow_dvd_pow p (by omega)
          exact hp.not_isUnit (hsq p h2)
        have hzero : GoldbachMajorArc.coefficient (p ^ (m + 2)) h = 0 :=
          GoldbachMajorArc.coefficient_higher_power hp m h
        rw [show m + 1 + 1 = m + 2 by omega, hzero, Complex.zero_re, sqfreeWeight, ite_eq_right hnsq]
  | coprime u v hu hv huv iu iv =>
    have hu1 : 0 < u := by omega
    have hv1 : 0 < v := by omega
    rw [GoldbachMajorArc.coefficient_mul hu1 hv1 huv, Complex.mul_re,
      GoldbachMajorArc.coefficient_im_zero h hu1, GoldbachMajorArc.coefficient_im_zero h hv1,
      mul_zero, sub_zero, iu (by omega) ((dvd_mul_right u v).trans hdvd),
      iv (by omega) ((dvd_mul_left v u).trans hdvd), sqfreeWeight_mul huv]

private lemma ram_periodic (d k q : ℕ) (hd : 0 < d) :
    GoldbachMajorArc.ram d ((q + d) * k) = GoldbachMajorArc.ram d (q * k) := by
  unfold GoldbachMajorArc.ram GoldbachMajorArc.phase
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have harg : ((((q + d) * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) =
      (((q * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) + ((k * a : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [harg]
  have hexp : (((2 * Real.pi * ((((q * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) + ((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * (((q * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I) +
      ((k * a : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma sum_ram_period_zero {d k : ℕ} (hd : 0 < d) (hndvd : ¬ d ∣ k) :
    ∑ r ∈ Finset.range d, GoldbachMajorArc.ram d (r * k) = 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  unfold GoldbachMajorArc.ram
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hcop : a.Coprime d := (Finset.mem_filter.mp ha).2
  have hndvd' : ¬ d ∣ a * k := fun h => hndvd (hcop.symm.dvd_of_dvd_mul_left h)
  have hne : ((a * k : ℕ) : ZMod d) ≠ 0 :=
    fun hz => hndvd' ((ZMod.natCast_eq_zero_iff (a * k) d).mp hz)
  have hrew : ∑ r ∈ Finset.range d, GoldbachMajorArc.phase (((r * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) =
      ∑ x : ZMod d, ZMod.stdAddChar (((a * k : ℕ) : ZMod d) * x) := by
    refine Finset.sum_bij (fun r _ => (r : ZMod d)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] using congrArg ZMod.val h
    · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro r _
      have hcast : (((a * k : ℕ) : ZMod d) * (r : ZMod d)) = (((a * k * r : ℕ) : ℤ) : ZMod d) := by
        push_cast; rfl
      rw [hcast, ZMod.stdAddChar_coe]
      unfold GoldbachMajorArc.phase
      congr 1
      push_cast
      ring
  rw [hrew]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d hne)

private lemma norm_sum_ram_range_le {d k : ℕ} (hd : 0 < d) (hndvd : ¬ d ∣ k) (M : ℕ) :
    ‖∑ q ∈ Finset.range M, GoldbachMajorArc.ram d (q * k)‖ ≤ (d : ℝ) * (d.totient : ℝ) := by
  have hred : ∀ t r : ℕ,
      ∑ q ∈ Finset.range (t * d + r), GoldbachMajorArc.ram d (q * k) =
        ∑ q ∈ Finset.range r, GoldbachMajorArc.ram d (q * k) := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * d + r = (t * d + r) + d by ring, Finset.sum_range_add]
      have hper : ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((t * d + r + i) * k) =
          ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d (i * k) := by
        have hshift (s : ℕ) :
            ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + i) * k) =
              ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d (i * k) := by
          induction s with
          | zero => simp
          | succ s ihs =>
            have hstep : ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + 1 + i) * k) =
                ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + i) * k) := by
              have h1 := Finset.sum_range_succ' (fun i => GoldbachMajorArc.ram d ((s + i) * k)) d
              have h2 := Finset.sum_range_succ (fun i => GoldbachMajorArc.ram d ((s + i) * k)) d
              have hlast : GoldbachMajorArc.ram d ((s + d) * k) = GoldbachMajorArc.ram d (s * k) :=
                ram_periodic d k s hd
              have hcongr : ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + 1 + i) * k) =
                  ∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + (i + 1)) * k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [show s + 1 + i = s + (i + 1) by omega]
              rw [hcongr]
              have h0 : GoldbachMajorArc.ram d ((s + 0) * k) = GoldbachMajorArc.ram d (s * k) := by simp
              rw [h0] at h1
              rw [hlast] at h2
              have h12 : (∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + (i + 1)) * k)) +
                  GoldbachMajorArc.ram d (s * k) =
                  (∑ i ∈ Finset.range d, GoldbachMajorArc.ram d ((s + i) * k)) +
                  GoldbachMajorArc.ram d (s * k) := by
                rw [← h1, ← h2]
              exact add_right_cancel h12
            rw [hstep, ihs]
        exact hshift (t * d + r)
      rw [hper, sum_ram_period_zero hd hndvd, add_zero, ih]
  have hdiv : M = (M / d) * d + (M % d) := by
    rw [mul_comm]; exact (Nat.div_add_mod M d).symm
  rw [hdiv, hred]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ Finset.range (M % d), ‖GoldbachMajorArc.ram d (q * k)‖
      ≤ ∑ _q ∈ Finset.range (M % d), (d.totient : ℝ) :=
        Finset.sum_le_sum fun q _ => ram_norm_le_totient d (q * k)
    _ = ((M % d : ℕ) : ℝ) * (d.totient : ℝ) := by simp
    _ ≤ (d : ℝ) * (d.totient : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt M hd).le) (Nat.cast_nonneg _)

private lemma norm_sum_Ioc_abel {a b : ℕ} (w : ℕ → ℝ) (z : ℕ → ℂ) (M B : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hw_nonneg : ∀ q ∈ Finset.Ioc a b, 0 ≤ w q)
    (hw_anti : ∀ q ∈ Finset.Ico (a + 1) b, w (q + 1) ≤ w q)
    (hw_top : ∀ q ∈ Finset.Ioc a b, w q ≤ B)
    (hz : ∀ m : ℕ, ‖∑ q ∈ Finset.Ioc a m, z q‖ ≤ M) :
    ‖∑ q ∈ Finset.Ioc a b, (w q : ℂ) * z q‖ ≤ B * M := by
  by_cases hab : a < b
  · let P : ℕ → ℂ := fun m => ∑ q ∈ Finset.Ioc a m, z q
    have hP0 : P a = 0 := by simp [P]
    have hPdiff (q : ℕ) (hq : q ∈ Finset.Ioc a b) : z q = P q - P (q - 1) := by
      have haq : a < q := (Finset.mem_Ioc.mp hq).1
      have hset : Finset.Ioc a q = insert q (Finset.Ioc a (q - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : q ∉ Finset.Ioc a (q - 1) := by simp; omega
      dsimp [P]
      rw [hset, Finset.sum_insert hnot]
      ring
    have hab_eq : ∑ q ∈ Finset.Ioc a b, (w q : ℂ) * z q =
        (w b : ℂ) * P b + ∑ q ∈ Finset.Ico (a + 1) b, ((w q - w (q + 1) : ℝ) : ℂ) * P q := by
      have hrew : ∑ q ∈ Finset.Ioc a b, (w q : ℂ) * z q =
          ∑ q ∈ Finset.Ioc a b, (w q : ℂ) * (P q - P (q - 1)) :=
        Finset.sum_congr rfl fun q hq => by rw [hPdiff q hq]
      rw [hrew]
      clear hrew hPdiff hw_nonneg hw_anti hw_top hz
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases heq : a = b
        · subst heq
          have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have h2 : Finset.Ico (a + 1) (a + 1) = ∅ := Finset.Ico_self _
          rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
          simp [hP0]
        · have hab' : a < b := by omega
          have h1 : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have h2 : Finset.Ico (a + 1) (b + 1) = insert b (Finset.Ico (a + 1) b) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), ih hab']
          simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
          ring
    rw [hab_eq]
    have hnorm : ‖(w b : ℂ) * P b +
        ∑ q ∈ Finset.Ico (a + 1) b, ((w q - w (q + 1) : ℝ) : ℂ) * P q‖ ≤
        (w b + ∑ q ∈ Finset.Ico (a + 1) b, (w q - w (q + 1))) * M := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(w b : ℂ) * P b‖ ≤ w b * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hw_nonneg b (Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩))]
        exact mul_le_mul_of_nonneg_left (hz b) (hw_nonneg b (Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩))
      have h2 : ‖∑ q ∈ Finset.Ico (a + 1) b, ((w q - w (q + 1) : ℝ) : ℂ) * P q‖ ≤
          (∑ q ∈ Finset.Ico (a + 1) b, (w q - w (q + 1))) * M := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        have hdiff0 : 0 ≤ w q - w (q + 1) := sub_nonneg.mpr (hw_anti q hq)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff0]
        exact mul_le_mul_of_nonneg_left (hz q) hdiff0
      linarith
    have htel : w b + ∑ q ∈ Finset.Ico (a + 1) b, (w q - w (q + 1)) = w (a + 1) := by
      have hbi : ∑ q ∈ Finset.Ico (a + 1) b, (w q - w (q + 1)) =
          ∑ i ∈ Finset.range (b - (a + 1)), (w (a + 1 + i) - w (a + 1 + i + 1)) := by
        refine Finset.sum_nbij' (fun q => q - (a + 1)) (fun i => a + 1 + i) ?_ ?_ ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_Ico, Finset.mem_range] at hq ⊢; omega
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro q hq; simp only [Finset.mem_Ico] at hq; omega
        · intro i _; omega
        · intro q hq
          simp only [Finset.mem_Ico] at hq
          have heq : a + 1 + (q - (a + 1)) = q := by omega
          rw [heq]
      rw [hbi]
      have hsum := Finset.sum_range_sub' (fun i : ℕ => w (a + 1 + i)) (b - (a + 1))
      have hlen : a + 1 + (b - (a + 1)) = b := by omega
      have hcongr : ∑ i ∈ Finset.range (b - (a + 1)), (w (a + 1 + i) - w (a + 1 + i + 1)) =
          ∑ i ∈ Finset.range (b - (a + 1)), (w (a + 1 + i) - w (a + 1 + (i + 1))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : a + 1 + i + 1 = a + 1 + (i + 1) := by omega
        rw [hidx]
      rw [hcongr, hsum, hlen]
      simp
    rw [htel] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (hw_top (a + 1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self a, hab⟩)) hM)
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    exact mul_nonneg hB hM

private lemma nondiv_inner_bound (N Q₁ Qk k d : ℕ) (hd : 1 ≤ d) (hndvd : ¬ d ∣ k)
    (_hQk : Qk ≤ N / k) (_hk : 1 ≤ k) :
    |∑ q ∈ Finset.Ioc Q₁ Qk,
        ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re| ≤
      2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) := by
  have hre : (∑ q ∈ Finset.Ioc Q₁ Qk,
      ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re) =
      (∑ q ∈ Finset.Ioc Q₁ Qk,
        (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.coefficient d (q * k)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => by simp
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hfactor : ∑ q ∈ Finset.Ioc Q₁ Qk,
        (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.coefficient d (q * k) =
      (GoldbachMajorArc.ram d 1 / (d.totient : ℂ)) ^ 2 *
        ∑ q ∈ Finset.Ioc Q₁ Qk,
          (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * conj (GoldbachMajorArc.ram d (q * k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold GoldbachMajorArc.coefficient
    ring
  rw [hfactor, norm_mul]
  have hcoef : ‖(GoldbachMajorArc.ram d 1 / (d.totient : ℂ)) ^ 2‖ ≤ 1 / (d.totient : ℝ) ^ 2 := by
    rw [norm_pow, norm_div, Complex.norm_natCast, div_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (ram_one_norm_le_one d hd) 2
    rw [one_pow] at h1
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hconj : ‖∑ q ∈ Finset.Ioc Q₁ Qk,
        (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * conj (GoldbachMajorArc.ram d (q * k))‖ =
      ‖∑ q ∈ Finset.Ioc Q₁ Qk,
        (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.ram d (q * k)‖ := by
    have h1 : conj (∑ q ∈ Finset.Ioc Q₁ Qk,
          (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.ram d (q * k)) =
        ∑ q ∈ Finset.Ioc Q₁ Qk,
          (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * conj (GoldbachMajorArc.ram d (q * k)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [map_mul, Complex.conj_ofReal]
    rw [← h1, Complex.norm_conj]
  rw [hconj]
  have hP (m : ℕ) : ‖∑ q ∈ Finset.Ioc Q₁ m, GoldbachMajorArc.ram d (q * k)‖ ≤
      2 * (d : ℝ) * (d.totient : ℝ) := by
    by_cases hm : Q₁ ≤ m
    · have hsplit : Finset.range (Q₁ + 1) ∪ Finset.Ioc Q₁ m = Finset.range (m + 1) := by
        ext q; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.range (Q₁ + 1)) (Finset.Ioc Q₁ m) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ioc.mp h2).1; omega
      have hsub : ∑ q ∈ Finset.Ioc Q₁ m, GoldbachMajorArc.ram d (q * k) =
          (∑ q ∈ Finset.range (m + 1), GoldbachMajorArc.ram d (q * k)) -
            (∑ q ∈ Finset.range (Q₁ + 1), GoldbachMajorArc.ram d (q * k)) := by
        rw [← hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_sum_ram_range_le hd hndvd (m + 1)
      have h2 := norm_sum_ram_range_le hd hndvd (Q₁ + 1)
      linarith
    · have hemp : Finset.Ioc Q₁ m = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
  have habel : ‖∑ q ∈ Finset.Ioc Q₁ Qk,
        (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.ram d (q * k)‖ ≤
      ((N : ℝ) + 1) * (2 * (d : ℝ) * (d.totient : ℝ)) := by
    by_cases hQ : Q₁ < Qk
    · exact norm_sum_Ioc_abel (fun q => ((N + 1 - q * k : ℕ) : ℝ))
        (fun q => GoldbachMajorArc.ram d (q * k))
        (2 * (d : ℝ) * (d.totient : ℝ)) ((N : ℝ) + 1)
        (by positivity) (by positivity)
        (fun _ _ => Nat.cast_nonneg _)
        (fun q _ => by exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_right k (Nat.le_succ q)) (N + 1))
        (fun q _ => by exact_mod_cast Nat.sub_le (N + 1) (q * k))
        hP
    · have hemp : Finset.Ioc Q₁ Qk = ∅ := Finset.Ioc_eq_empty hQ
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  calc ‖(GoldbachMajorArc.ram d 1 / (d.totient : ℂ)) ^ 2‖ *
        ‖∑ q ∈ Finset.Ioc Q₁ Qk, (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.ram d (q * k)‖
      ≤ (1 / (d.totient : ℝ) ^ 2) * (((N : ℝ) + 1) * (2 * (d : ℝ) * (d.totient : ℝ))) :=
        mul_le_mul hcoef habel (norm_nonneg _) (by positivity)
    _ = 2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) := by field_simp

private lemma swap_q_k (N Q₁ Q : ℕ) (hQ₁ : 1 ≤ Q₁) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), f q k =
      ∑ k ∈ Finset.Icc 1 (N / Q₁), ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), f q k := by
  calc ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), f q k
      = ∑ p ∈ (Finset.Ioc Q₁ Q).sigma (fun q => Finset.Icc 1 (N / q)), f p.1 p.2 :=
        (Finset.sum_sigma (Finset.Ioc Q₁ Q) (fun q => Finset.Icc 1 (N / q)) (fun p => f p.1 p.2)).symm
    _ = ∑ p ∈ (Finset.Icc 1 (N / Q₁)).sigma (fun k => Finset.Ioc Q₁ (min Q (N / k))), f p.2 p.1 := by
        refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨q, k⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hQ₁q, hqQ⟩, ⟨hk1, hkN⟩⟩ := hp
          have hq1 : 0 < q := by omega
          have hqk : q * k ≤ N := by
            have := (Nat.le_div_iff_mul_le hq1).mp hkN
            rwa [mul_comm] at this
          have hkQ₁ : k ≤ N / Q₁ := (Nat.le_div_iff_mul_le hQ₁).mpr (by nlinarith)
          have hqNk : q ≤ N / k := (Nat.le_div_iff_mul_le hk1).mpr hqk
          exact ⟨⟨hk1, hkQ₁⟩, hQ₁q, le_min hqQ hqNk⟩
        · rintro ⟨k, q⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hk1, _⟩, ⟨hQ₁q, hqmin⟩⟩ := hp
          have hqQ : q ≤ Q := (le_min_iff.mp hqmin).1
          have hqNk : q ≤ N / k := (le_min_iff.mp hqmin).2
          have hqk : q * k ≤ N := (Nat.le_div_iff_mul_le hk1).mp hqNk
          have hkNq : k ≤ N / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rwa [mul_comm])
          exact ⟨⟨hQ₁q, hqQ⟩, hk1, hkNq⟩
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; rfl
    _ = ∑ k ∈ Finset.Icc 1 (N / Q₁), ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), f q k :=
        Finset.sum_sigma (Finset.Icc 1 (N / Q₁)) (fun k => Finset.Ioc Q₁ (min Q (N / k))) (fun p => f p.2 p.1)

private lemma inner_linear_sum (N a b k : ℕ) (hab : a ≤ b) (hb : b * k ≤ N) :
    2 * (∑ q ∈ Finset.Ioc a b, ((N + 1 - q * k : ℕ) : ℝ)) =
      2 * ((b : ℝ) - (a : ℝ)) * ((N : ℝ) + 1) -
        (k : ℝ) * ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) := by
  have hcast : ∑ q ∈ Finset.Ioc a b, ((N + 1 - q * k : ℕ) : ℝ) =
      ∑ q ∈ Finset.Ioc a b, ((N : ℝ) + 1 - (k : ℝ) * (q : ℝ)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqb : q ≤ b := (Finset.mem_Ioc.mp hq).2
    have hqk : q * k ≤ N + 1 := (Nat.mul_le_mul_right k hqb).trans (hb.trans (Nat.le_succ N))
    rw [Nat.cast_sub hqk, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    ring
  rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hIoc_sum : ∑ q ∈ Finset.Ioc a b, (q : ℝ) =
      ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) / 2 := by
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
      ext q; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have h := Finset.sum_union hdisj (f := fun q : ℕ => (q : ℝ))
    rw [hunion, sum_Icc_nat_real b, sum_Icc_nat_real a] at h
    linarith
  rw [hIoc_sum, Nat.cast_sub hab]
  ring

private lemma quad_prefix_approx (N u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
    let K := N / u
    |(2 * (N : ℝ) * (u : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) / (k.totient : ℝ)) -
      (u : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 / (k.totient : ℝ))) -
      (3 / 2 : ℝ) * c0 N * (N : ℝ) ^ 2| ≤
      62 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by
  intro K
  have hK1 : 1 ≤ K := Nat.div_pos huN hu
  have hKN : K ≤ N := Nat.div_le_self N u
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (hu.trans huN)
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKle : (K : ℝ) ≤ (N : ℝ) / (u : ℝ) := Nat.cast_div_le
  have hlogK : Real.log (K : ℝ) ≤ Real.log ((N : ℝ) / (u : ℝ)) := Real.log_le_log hK0 hKle
  have hlogNu : 0 ≤ Real.log ((N : ℝ) / (u : ℝ)) :=
    Real.log_nonneg ((one_le_div hu0).mpr (by exact_mod_cast huN))
  have h1 := sum_ratio_totient_asymp K N hK1 hKN
  have h2 := sum_sq_div_totient_asymp K N hK1 hKN
  set S₁ := ∑ k ∈ Finset.Icc 1 K, (k : ℝ) / (k.totient : ℝ)
  set S₂ := ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 / (k.totient : ℝ)
  have hpart1 : |2 * (N : ℝ) * (u : ℝ) * (S₁ - c0 N * (K : ℝ))| ≤
      40 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * (N : ℝ) * (u : ℝ) * |S₁ - c0 N * (K : ℝ)|
        ≤ 2 * (N : ℝ) * (u : ℝ) * (20 * (1 + Real.log (K : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * (N : ℝ) * (u : ℝ) * (20 * (1 + Real.log ((N : ℝ) / (u : ℝ)))) := by
          have : 1 + Real.log (K : ℝ) ≤ 1 + Real.log ((N : ℝ) / (u : ℝ)) := by linarith
          nlinarith [mul_nonneg hN0.le hu0.le]
      _ = 40 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by ring
  have hpart2 : |(u : ℝ) ^ 2 * (S₂ - (1 / 2) * c0 N * (K : ℝ) ^ 2)| ≤
      16 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have huK : (u : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show u * K ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self N u)
    calc (u : ℝ) ^ 2 * |S₂ - (1 / 2) * c0 N * (K : ℝ) ^ 2|
        ≤ (u : ℝ) ^ 2 * (16 * (K : ℝ) * (1 + Real.log (K : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 16 * (u : ℝ) * ((u : ℝ) * (K : ℝ)) * (1 + Real.log (K : ℝ)) := by ring
      _ ≤ 16 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by
          have hlogK0 : 0 ≤ 1 + Real.log (K : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast hK1 : (1 : ℝ) ≤ (K : ℝ))
            linarith
          have h1' : 16 * (u : ℝ) * ((u : ℝ) * (K : ℝ)) ≤ 16 * (u : ℝ) * (N : ℝ) := by
            nlinarith [hu0.le]
          exact mul_le_mul h1' (by linarith) hlogK0 (by positivity)
  have hpart3 : |c0 N * (2 * (N : ℝ) * ((u : ℝ) * (K : ℝ)) -
        (1 / 2) * ((u : ℝ) * (K : ℝ)) ^ 2 - (3 / 2) * (N : ℝ) ^ 2)| ≤
      6 * (u : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (u : ℝ))) := by
    set r : ℝ := (N : ℝ) - (u : ℝ) * (K : ℝ)
    have hr0 : 0 ≤ r := by
      dsimp [r]
      have : (u : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show u * K ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self N u)
      linarith
    have hru : r ≤ (u : ℝ) := by
      dsimp [r]
      have hdiv := Nat.div_add_mod N u
      have hmod : N % u < u := Nat.mod_lt N hu
      have hcast : (u : ℝ) * (K : ℝ) + ((N % u : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hdiv
      have hmod' : ((N % u : ℕ) : ℝ) < (u : ℝ) := by exact_mod_cast hmod
      linarith
    have hpol : 2 * (N : ℝ) * ((u : ℝ) * (K : ℝ)) - (1 / 2) * ((u : ℝ) * (K : ℝ)) ^ 2 -
        (3 / 2) * (N : ℝ) ^ 2 = -((N : ℝ) * r + (1 / 2) * r ^ 2) := by
      dsimp [r]; ring
    rw [hpol, abs_mul, abs_of_nonneg (c0_nonneg N), abs_neg,
      abs_of_nonneg (by positivity)]
    have huN' : (u : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
    have hbound : (N : ℝ) * r + (1 / 2) * r ^ 2 ≤ (3 / 2) * (u : ℝ) * (N : ℝ) := by
      nlinarith [sq_nonneg r]
    have hmul := mul_le_mul (c0_le_four N) hbound (by positivity) (by norm_num)
    nlinarith [mul_nonneg hu0.le hN0.le]
  have hident : (2 * (N : ℝ) * (u : ℝ) * S₁ - (u : ℝ) ^ 2 * S₂) - (3 / 2 : ℝ) * c0 N * (N : ℝ) ^ 2 =
      2 * (N : ℝ) * (u : ℝ) * (S₁ - c0 N * (K : ℝ)) -
      (u : ℝ) ^ 2 * (S₂ - (1 / 2) * c0 N * (K : ℝ) ^ 2) +
      c0 N * (2 * (N : ℝ) * ((u : ℝ) * (K : ℝ)) -
        (1 / 2) * ((u : ℝ) * (K : ℝ)) ^ 2 - (3 / 2) * (N : ℝ) ^ 2) := by
    ring
  rw [hident]
  have htr1 := abs_add_le
    (2 * (N : ℝ) * (u : ℝ) * (S₁ - c0 N * (K : ℝ)) -
      (u : ℝ) ^ 2 * (S₂ - (1 / 2) * c0 N * (K : ℝ) ^ 2))
    (c0 N * (2 * (N : ℝ) * ((u : ℝ) * (K : ℝ)) -
      (1 / 2) * ((u : ℝ) * (K : ℝ)) ^ 2 - (3 / 2) * (N : ℝ) ^ 2))
  have htr2 := abs_sub
    (2 * (N : ℝ) * (u : ℝ) * (S₁ - c0 N * (K : ℝ)))
    ((u : ℝ) ^ 2 * (S₂ - (1 / 2) * c0 N * (K : ℝ) ^ 2))
  linarith

theorem offDiag_mainTerm_approx
    (N Q₁ Q D : ℕ) (hQ₁ : 1 ≤ Q₁) (hQ₁Q : Q₁ < Q) (hQN : Q ≤ N)
    (hD : N / Q₁ ≤ D) :
    |2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) -
      (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))| ≤
      2000 * ((Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
              (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) +
              (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1) +
              (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ)) := by
  let K₀ := N / Q₁
  let K₁ := N / Q
  have hQ₁N : Q₁ ≤ N := hQ₁Q.le.trans hQN
  have hQ1 : 1 ≤ Q := by omega
  have hN1 : 1 ≤ N := by omega
  have hK₁1 : 1 ≤ K₁ := Nat.div_pos hQN hQ1
  have hK₁K₀ : K₁ ≤ K₀ := Nat.div_le_div_left hQ₁Q.le hQ₁
  have hK₀N : K₀ ≤ N := Nat.div_le_self N Q₁
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ₁0 : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
  have hlogQ : 0 ≤ Real.log ((N : ℝ) / (Q : ℝ)) :=
    Real.log_nonneg ((one_le_div hQ0).mpr (by exact_mod_cast hQN))
  have hlogQ₁ : 0 ≤ Real.log ((N : ℝ) / (Q₁ : ℝ)) :=
    Real.log_nonneg ((one_le_div hQ₁0).mpr (by exact_mod_cast hQ₁N))
  have hswap := swap_q_k N Q₁ Q hQ₁
    (fun q k => ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k))
  let Mdiv : ℝ := 2 * ∑ k ∈ Finset.Icc 1 K₀,
      ((k : ℝ) / (k.totient : ℝ)) *
        ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), ((N + 1 - q * k : ℕ) : ℝ)
  let Mnondiv : ℝ := 2 * ∑ k ∈ Finset.Icc 1 K₀,
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
        ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
          ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re
  have hsplit_trunc :
      2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) = Mdiv + Mnondiv := by
    rw [hswap]
    dsimp [Mdiv, Mnondiv]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK₀ : k ≤ K₀ := (Finset.mem_Icc.mp hk).2
    have hinner : ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k) =
        ∑ d ∈ Finset.Icc 1 D, ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
          ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re := by
      simp_rw [truncSing, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hinner, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D) (fun d => d ∣ k)]
    congr 1
    have hdvd_eq : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ k),
          ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
            ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re =
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ k), sqfreeWeight d) *
          ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), ((N + 1 - q * k : ℕ) : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdk : d ∣ k := (Finset.mem_filter.mp hd).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coefficient_re_of_dvd hd1 (dvd_mul_of_dvd_right hdk q), mul_comm]
    rw [hdvd_eq]
    congr 1
    have hset : (Finset.Icc 1 D).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdk⟩; exact ⟨hdk, by omega⟩
      · rintro ⟨hdk, _⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk hk1
        have hdkle : d ≤ k := Nat.le_of_dvd hk1 hdk
        exact ⟨⟨hd1, (hdkle.trans hkK₀).trans hD⟩, hdk⟩
    rw [hset, sum_divisors_sqfreeWeight k hk1]
  have hMnondiv : |Mnondiv| ≤ 32 * (N : ℝ) * (K₀ : ℝ) * (D : ℝ) := by
    dsimp [Mnondiv]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |∑ k ∈ Finset.Icc 1 K₀,
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
          ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
            ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re| ≤
        ∑ k ∈ Finset.Icc 1 K₀,
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
            2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hndvd : ¬ d ∣ k := (Finset.mem_filter.mp hd).2
      exact nondiv_inner_bound N Q₁ (min Q (N / k)) k d hd1 hndvd (min_le_right _ _)
        (Finset.mem_Icc.mp hk).1
    have h2 : ∑ k ∈ Finset.Icc 1 K₀,
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
            2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) ≤
        8 * ((N : ℝ) + 1) * (K₀ : ℝ) * (D : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 K₀,
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
              2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ)
          ≤ ∑ _k ∈ Finset.Icc 1 K₀,
              ∑ d ∈ Finset.Icc 1 D, (2 * ((N : ℝ) + 1)) * ((d : ℝ) / (d.totient : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)).trans_eq ?_
            refine Finset.sum_congr rfl fun d _ => by ring
        _ = (K₀ : ℝ) * ((2 * ((N : ℝ) + 1)) * ∑ d ∈ Finset.Icc 1 D, (d : ℝ) / (d.totient : ℝ)) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
        _ ≤ (K₀ : ℝ) * ((2 * ((N : ℝ) + 1)) * (4 * (D : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_ratio_totient_le D) (by positivity))
              (Nat.cast_nonneg _)
        _ = 8 * ((N : ℝ) + 1) * (K₀ : ℝ) * (D : ℝ) := by ring
    have hN2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hKD : 0 ≤ (K₀ : ℝ) * (D : ℝ) := by positivity
    nlinarith [h1.trans h2]
  -- Evaluate Mdiv by splitting k ∈ Icc 1 K₁ and k ∈ Ioc K₁ K₀
  let AQ : ℝ := 2 * (N : ℝ) * (Q : ℝ) * (∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) / (k.totient : ℝ)) -
      (Q : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) ^ 2 / (k.totient : ℝ))
  let AQ₁ : ℝ := 2 * (N : ℝ) * (Q₁ : ℝ) * (∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) / (k.totient : ℝ)) -
      (Q₁ : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) ^ 2 / (k.totient : ℝ))
  let BK : ℝ := (N : ℝ) ^ 2 * (∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ))
  have hMdiv_approx : |Mdiv - (AQ - AQ₁ + BK)| ≤ 28 * (N : ℝ) * (K₀ : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 K₁) (Finset.Ioc K₁ K₀) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 K₁ ∪ Finset.Ioc K₁ K₀ = Finset.Icc 1 K₀ := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsplit_k : Mdiv =
        (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
          (2 * ∑ q ∈ Finset.Ioc Q₁ Q, ((N + 1 - q * k : ℕ) : ℝ))) +
        (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
          (2 * ∑ q ∈ Finset.Ioc Q₁ (N / k), ((N + 1 - q * k : ℕ) : ℝ))) := by
      dsimp [Mdiv]
      rw [← hunion, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkK₁ : k ≤ N / Q := (Finset.mem_Icc.mp hk).2
        have hQk : Q * k ≤ N := by
          have := (Nat.le_div_iff_mul_le hQ1).mp hkK₁; rwa [mul_comm] at this
        have hmin : min Q (N / k) = Q := min_eq_left ((Nat.le_div_iff_mul_le hk1).mpr hQk)
        rw [hmin]; ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkgt : N / Q < k := (Finset.mem_Ioc.mp hk).1
        have hlt : N / k < Q := by
          by_contra hle
          push Not at hle
          have hQk : Q * k ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hle
          have hkK₁ : k ≤ N / Q := (Nat.le_div_iff_mul_le hQ1).mpr (by rwa [mul_comm])
          omega
        rw [min_eq_right hlt.le]; ring
    have hmain_split : AQ - AQ₁ + BK =
        (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
          ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))) +
        (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
          ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))) := by
      dsimp [AQ, AQ₁, BK]
      have hAQ₁_split :
          2 * (N : ℝ) * (Q₁ : ℝ) * (∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) / (k.totient : ℝ)) -
          (Q₁ : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) ^ 2 / (k.totient : ℝ)) =
          (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) +
          (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) := by
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
        have hpart (S : Finset ℕ) :
            2 * (N : ℝ) * (Q₁ : ℝ) * (∑ k ∈ S, (k : ℝ) / (k.totient : ℝ)) -
            (Q₁ : ℝ) ^ 2 * (∑ k ∈ S, (k : ℝ) ^ 2 / (k.totient : ℝ)) =
            ∑ k ∈ S, ((k : ℝ) / (k.totient : ℝ)) *
              (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [← hpart (Finset.Icc 1 K₁), ← hpart (Finset.Ioc K₁ K₀)]
        ring
      have hAQ_eq :
          2 * (N : ℝ) * (Q : ℝ) * (∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) / (k.totient : ℝ)) -
          (Q : ℝ) ^ 2 * (∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) ^ 2 / (k.totient : ℝ)) =
          ∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hBK_eq :
          (N : ℝ) ^ 2 * (∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) =
          ∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) * ((N : ℝ) ^ 2 / (k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hk).1; omega : k ≠ 0)
        field_simp
      rw [hAQ₁_split, hAQ_eq, hBK_eq]
      have h1 : (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2)) -
          (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) =
          ∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
              (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) * ((N : ℝ) ^ 2 / (k : ℝ))) -
          (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) =
          ∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [hsplit_k, hmain_split]
    have hdiff1 : |∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
          (2 * ∑ q ∈ Finset.Ioc Q₁ Q, ((N + 1 - q * k : ℕ) : ℝ)) -
        ∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
          ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))| ≤
        3 * (N : ℝ) * ∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) / (k.totient : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK₁ : k ≤ N / Q := (Finset.mem_Icc.mp hk).2
      have hQk : Q * k ≤ N := by
        have := (Nat.le_div_iff_mul_le hQ1).mp hkK₁; rwa [mul_comm] at this
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), inner_linear_sum N Q₁ Q k hQ₁Q.le hQk]
      have hrem : 2 * ((Q : ℝ) - (Q₁ : ℝ)) * ((N : ℝ) + 1) -
          (k : ℝ) * ((Q : ℝ) * ((Q : ℝ) + 1) - (Q₁ : ℝ) * ((Q₁ : ℝ) + 1)) -
          ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
            (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) =
          (2 - (k : ℝ)) * ((Q : ℝ) - (Q₁ : ℝ)) := by ring
      rw [hrem]
      have hqdiff : 0 ≤ (Q : ℝ) - (Q₁ : ℝ) := by
        have : (Q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ₁Q.le
        linarith
      have hqdiff_le : (Q : ℝ) - (Q₁ : ℝ) ≤ (Q : ℝ) := by linarith
      have hQkR : (Q : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQk
      have hQNR : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
      have habs : |(2 - (k : ℝ)) * ((Q : ℝ) - (Q₁ : ℝ))| ≤ 3 * (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg hqdiff]
        have h2k : |2 - (k : ℝ)| ≤ 2 + (k : ℝ) := by
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
        calc |2 - (k : ℝ)| * ((Q : ℝ) - (Q₁ : ℝ))
            ≤ (2 + (k : ℝ)) * (Q : ℝ) := mul_le_mul h2k hqdiff_le hqdiff (by positivity)
          _ = 2 * (Q : ℝ) + (Q : ℝ) * (k : ℝ) := by ring
          _ ≤ 3 * (N : ℝ) := by linarith
      calc ((k : ℝ) / (k.totient : ℝ)) * |(2 - (k : ℝ)) * ((Q : ℝ) - (Q₁ : ℝ))|
          ≤ ((k : ℝ) / (k.totient : ℝ)) * (3 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 3 * (N : ℝ) * ((k : ℝ) / (k.totient : ℝ)) := by ring
    have hdiff2 : |∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
          (2 * ∑ q ∈ Finset.Ioc Q₁ (N / k), ((N + 1 - q * k : ℕ) : ℝ)) -
        ∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
          ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))| ≤
        7 * (N : ℝ) * ∑ k ∈ Finset.Ioc K₁ K₀, (k : ℝ) / (k.totient : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
      have hkK₀ : k ≤ N / Q₁ := (Finset.mem_Ioc.mp hk).2
      have hQ₁k : Q₁ * k ≤ N := by
        have := (Nat.le_div_iff_mul_le hQ₁).mp hkK₀; rwa [mul_comm] at this
      have hQ₁le : Q₁ ≤ N / k := (Nat.le_div_iff_mul_le hk1).mpr hQ₁k
      have hMk : (N / k) * k ≤ N := Nat.div_mul_le_self N k
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity),
        inner_linear_sum N Q₁ (N / k) k hQ₁le hMk]
      set M := N / k
      set r := N % k
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hNdiv : (k : ℝ) * (M : ℝ) + (r : ℝ) = (N : ℝ) := by
        exact_mod_cast Nat.div_add_mod N k
      have hrlt : (r : ℝ) < (k : ℝ) := by exact_mod_cast Nat.mod_lt N hk1
      have hrem : 2 * ((M : ℝ) - (Q₁ : ℝ)) * ((N : ℝ) + 1) -
          (k : ℝ) * ((M : ℝ) * ((M : ℝ) + 1) - (Q₁ : ℝ) * ((Q₁ : ℝ) + 1)) -
          ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)) =
          (2 - (k : ℝ)) * (M : ℝ) - (r : ℝ) ^ 2 / (k : ℝ) - (2 - (k : ℝ)) * (Q₁ : ℝ) := by
        have hNsq : (N : ℝ) ^ 2 / (k : ℝ) =
            (k : ℝ) * (M : ℝ) ^ 2 + 2 * (r : ℝ) * (M : ℝ) + (r : ℝ) ^ 2 / (k : ℝ) := by
          rw [← hNdiv]; field_simp; ring
        rw [hNsq, ← hNdiv]
        ring
      rw [hrem]
      have hMkR : (k : ℝ) * (M : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hQ₁kR : (k : ℝ) * (Q₁ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show k * Q₁ ≤ N by rw [mul_comm]; exact hQ₁k)
      have hMR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N k
      have hQ₁R : (Q₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQ₁N
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hkK₀.trans hK₀N)
      have ha1 : |(2 - (k : ℝ)) * (M : ℝ)| ≤ 3 * (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (a := (M : ℝ)) (Nat.cast_nonneg M)]
        have h2k : |2 - (k : ℝ)| ≤ 2 + (k : ℝ) := by rw [abs_le]; constructor <;> linarith
        calc |2 - (k : ℝ)| * (M : ℝ) ≤ (2 + (k : ℝ)) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right h2k (Nat.cast_nonneg M)
          _ = 2 * (M : ℝ) + (k : ℝ) * (M : ℝ) := by ring
          _ ≤ 3 * (N : ℝ) := by linarith
      have ha2 : |(r : ℝ) ^ 2 / (k : ℝ)| ≤ (N : ℝ) := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hk0]
        nlinarith only [hrlt, hkN, Nat.cast_nonneg (α := ℝ) r]
      have ha3 : |(2 - (k : ℝ)) * (Q₁ : ℝ)| ≤ 3 * (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (a := (Q₁ : ℝ)) (Nat.cast_nonneg Q₁)]
        have h2k : |2 - (k : ℝ)| ≤ 2 + (k : ℝ) := by rw [abs_le]; constructor <;> linarith
        calc |2 - (k : ℝ)| * (Q₁ : ℝ) ≤ (2 + (k : ℝ)) * (Q₁ : ℝ) :=
              mul_le_mul_of_nonneg_right h2k (Nat.cast_nonneg Q₁)
          _ = 2 * (Q₁ : ℝ) + (k : ℝ) * (Q₁ : ℝ) := by ring
          _ ≤ 3 * (N : ℝ) := by linarith
      have htot : |(2 - (k : ℝ)) * (M : ℝ) - (r : ℝ) ^ 2 / (k : ℝ) - (2 - (k : ℝ)) * (Q₁ : ℝ)| ≤
          7 * (N : ℝ) := by
        have htr1 := abs_sub ((2 - (k : ℝ)) * (M : ℝ) - (r : ℝ) ^ 2 / (k : ℝ)) ((2 - (k : ℝ)) * (Q₁ : ℝ))
        have htr2 := abs_sub ((2 - (k : ℝ)) * (M : ℝ)) ((r : ℝ) ^ 2 / (k : ℝ))
        linarith
      calc ((k : ℝ) / (k.totient : ℝ)) *
            |(2 - (k : ℝ)) * (M : ℝ) - (r : ℝ) ^ 2 / (k : ℝ) - (2 - (k : ℝ)) * (Q₁ : ℝ)|
          ≤ ((k : ℝ) / (k.totient : ℝ)) * (7 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = 7 * (N : ℝ) * ((k : ℝ) / (k.totient : ℝ)) := by ring
    have hcomb :
        ((∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * ∑ q ∈ Finset.Ioc Q₁ Q, ((N + 1 - q * k : ℕ) : ℝ))) +
          (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * ∑ q ∈ Finset.Ioc Q₁ (N / k), ((N + 1 - q * k : ℕ) : ℝ)))) -
        ((∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
              (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))) +
          (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2)))) =
        (∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * ∑ q ∈ Finset.Ioc Q₁ Q, ((N + 1 - q * k : ℕ) : ℝ)) -
          ∑ k ∈ Finset.Icc 1 K₁, ((k : ℝ) / (k.totient : ℝ)) *
            ((2 * (N : ℝ) * (Q : ℝ) - (k : ℝ) * (Q : ℝ) ^ 2) -
              (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))) +
        (∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            (2 * ∑ q ∈ Finset.Ioc Q₁ (N / k), ((N + 1 - q * k : ℕ) : ℝ)) -
          ∑ k ∈ Finset.Ioc K₁ K₀, ((k : ℝ) / (k.totient : ℝ)) *
            ((N : ℝ) ^ 2 / (k : ℝ) - (2 * (N : ℝ) * (Q₁ : ℝ) - (k : ℝ) * (Q₁ : ℝ) ^ 2))) := by ring
    rw [hcomb]
    refine (abs_add_le _ _).trans ?_
    have hsum_K₀ : (∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) / (k.totient : ℝ)) +
        (∑ k ∈ Finset.Ioc K₁ K₀, (k : ℝ) / (k.totient : ℝ)) =
        ∑ k ∈ Finset.Icc 1 K₀, (k : ℝ) / (k.totient : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hle4 := sum_ratio_totient_le K₀
    have hnn1 : 0 ≤ ∑ k ∈ Finset.Icc 1 K₁, (k : ℝ) / (k.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith only [hdiff1, hdiff2, hsum_K₀, hle4, hnn1, hN0]
  -- Compare AQ and AQ₁
  have hAQ := quad_prefix_approx N Q hQ1 hQN
  have hAQ₁ := quad_prefix_approx N Q₁ hQ₁ hQ₁N
  have hA_diff : |AQ - AQ₁| ≤
      62 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
      62 * (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) := by
    have hsub : AQ - AQ₁ = (AQ - (3 / 2 : ℝ) * c0 N * (N : ℝ) ^ 2) -
        (AQ₁ - (3 / 2 : ℝ) * c0 N * (N : ℝ) ^ 2) := by ring
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add hAQ hAQ₁)
  -- Compare BK and N^2 * ∑_{Q₁ < q ≤ Q} 1 / φ(q)
  have hBK_diff : |BK - (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))| ≤
      216 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
      100 * (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) := by
    dsimp [BK]
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hK_as := sum_inv_totient_range_asymp K₁ K₀ N hK₁1 hK₁K₀ hK₀N
    have hQ_as := sum_inv_totient_range_asymp Q₁ Q N hQ₁ hQ₁Q.le hQN
    have hlog_err (u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
        |Real.log ((N : ℝ) / (u : ℝ)) - Real.log ((N / u : ℕ) : ℝ)| ≤ 2 * (u : ℝ) / (N : ℝ) := by
      have hu0' : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have hKu : 1 ≤ N / u := Nat.div_pos huN hu
      have hKu0 : (0 : ℝ) < ((N / u : ℕ) : ℝ) := by exact_mod_cast hKu
      have hle : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / (u : ℝ) := Nat.cast_div_le
      have hge : (N : ℝ) / (u : ℝ) ≤ ((N / u : ℕ) : ℝ) + 1 := by
        have hdiv := Nat.div_add_mod N u
        have hmod : N % u < u := Nat.mod_lt N hu
        have hcast : (u : ℝ) * ((N / u : ℕ) : ℝ) + ((N % u : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast hdiv
        have hmod' : ((N % u : ℕ) : ℝ) < (u : ℝ) := by exact_mod_cast hmod
        rw [div_le_iff₀ hu0']; linarith only [hcast, hmod']
      have h1 : |Real.log ((N : ℝ) / (u : ℝ)) - Real.log ((N / u : ℕ) : ℝ)| ≤
          1 / ((N / u : ℕ) : ℝ) := by
        rw [← Real.log_div (div_pos hN0 hu0').ne' hKu0.ne',
          abs_of_nonneg (Real.log_nonneg ((one_le_div hKu0).mpr hle))]
        refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hN0 hu0') hKu0)).trans ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hKu0]
        have hmul_eq : (1 / ((N / u : ℕ) : ℝ) + 1) * ((N / u : ℕ) : ℝ) = ((N / u : ℕ) : ℝ) + 1 := by
          field_simp; ring
        linarith only [hmul_eq, hge]
      refine h1.trans ?_
      rw [div_le_div_iff₀ hKu0 hN0]
      have h1' : (1 : ℝ) ≤ ((N / u : ℕ) : ℝ) := by exact_mod_cast hKu
      have hge' := (div_le_iff₀ hu0').mp hge
      nlinarith only [h1', hge', hu0']
    have hlog_cmp : |Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))| ≤
        4 * (Q : ℝ) / (N : ℝ) := by
      have hK₁0 : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁1
      have hK₀0 : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (hK₁1.trans hK₁K₀)
      have hident : Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ)) =
          (Real.log ((N : ℝ) / (Q : ℝ)) - Real.log (K₁ : ℝ)) -
          (Real.log ((N : ℝ) / (Q₁ : ℝ)) - Real.log (K₀ : ℝ)) := by
        rw [Real.log_div hK₀0.ne' hK₁0.ne', Real.log_div hQ0.ne' hQ₁0.ne',
          Real.log_div hN0.ne' hQ0.ne', Real.log_div hN0.ne' hQ₁0.ne']
        ring
      rw [hident]
      refine (abs_sub _ _).trans ?_
      have e1 := hlog_err Q hQ1 hQN
      have e2 := hlog_err Q₁ hQ₁ hQ₁N
      have hQle : (Q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ₁Q.le
      have hQdiv : 2 * (Q₁ : ℝ) / (N : ℝ) ≤ 2 * (Q : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN0.le
      have h4 : 2 * (Q : ℝ) / (N : ℝ) + 2 * (Q : ℝ) / (N : ℝ) = 4 * (Q : ℝ) / (N : ℝ) := by ring
      linarith
    have hK₁_inv : (N : ℝ) ^ 2 * (100 * (1 + Real.log (K₁ : ℝ)) / (K₁ : ℝ)) ≤
        200 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by
      have hK₁0 : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK₁1
      have hlogK₁ : Real.log (K₁ : ℝ) ≤ Real.log ((N : ℝ) / (Q : ℝ)) :=
        Real.log_le_log hK₁0 Nat.cast_div_le
      have hlogK₁0 : 0 ≤ 1 + Real.log (K₁ : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hK₁1 : (1 : ℝ) ≤ (K₁ : ℝ)); linarith
      have hK₁_ge : (N : ℝ) / (Q : ℝ) ≤ 2 * (K₁ : ℝ) := by
        have hdiv := Nat.div_add_mod N Q
        have hmod : N % Q < Q := Nat.mod_lt N hQ1
        have hcast : (Q : ℝ) * (K₁ : ℝ) + ((N % Q : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
        have hmod' : ((N % Q : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast hmod
        have h1' : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁1
        rw [div_le_iff₀ hQ0]; nlinarith only [hcast, hmod', h1', hQ0]
      have hinv : (N : ℝ) / (K₁ : ℝ) ≤ 2 * (Q : ℝ) := by
        rw [div_le_iff₀ hK₁0]
        have h' := (div_le_iff₀ hQ0).mp hK₁_ge
        linarith only [h']
      calc (N : ℝ) ^ 2 * (100 * (1 + Real.log (K₁ : ℝ)) / (K₁ : ℝ))
          = 100 * (N : ℝ) * ((N : ℝ) / (K₁ : ℝ)) * (1 + Real.log (K₁ : ℝ)) := by ring
        _ ≤ 100 * (N : ℝ) * (2 * (Q : ℝ)) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) :=
            mul_le_mul (by nlinarith only [hinv, hN0]) (by linarith only [hlogK₁]) hlogK₁0 (by positivity)
        _ = 200 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by ring
    have hc0_log : (N : ℝ) ^ 2 * (c0 N * |Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))|) ≤
        16 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by
      have h1 : c0 N * |Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))| ≤
          4 * (4 * (Q : ℝ) / (N : ℝ)) :=
        mul_le_mul (c0_le_four N) hlog_cmp (abs_nonneg _) (by norm_num)
      calc (N : ℝ) ^ 2 * (c0 N * |Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))|)
          ≤ (N : ℝ) ^ 2 * (4 * (4 * (Q : ℝ) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 16 * (Q : ℝ) * (N : ℝ) := by field_simp; ring
        _ ≤ 16 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by
            nlinarith only [mul_nonneg hQ0.le hN0.le, hlogQ]
    have htri : |(∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) -
          (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))| ≤
        100 * (1 + Real.log (K₁ : ℝ)) / (K₁ : ℝ) +
        c0 N * |Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))| +
        100 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) := by
      have hid : (∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) -
            (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) =
          ((∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) - c0 N * Real.log ((K₀ : ℝ) / (K₁ : ℝ))) +
          c0 N * (Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))) -
          ((∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) - c0 N * Real.log ((Q : ℝ) / (Q₁ : ℝ))) := by
        ring
      rw [hid]
      have t1 := abs_sub
        (((∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) - c0 N * Real.log ((K₀ : ℝ) / (K₁ : ℝ))) +
          c0 N * (Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))))
        ((∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) - c0 N * Real.log ((Q : ℝ) / (Q₁ : ℝ)))
      have t2 := abs_add_le
        ((∑ k ∈ Finset.Ioc K₁ K₀, (1 : ℝ) / (k.totient : ℝ)) - c0 N * Real.log ((K₀ : ℝ) / (K₁ : ℝ)))
        (c0 N * (Real.log ((K₀ : ℝ) / (K₁ : ℝ)) - Real.log ((Q : ℝ) / (Q₁ : ℝ))))
      rw [abs_mul, abs_of_nonneg (c0_nonneg N)] at t2
      linarith
    have hmul := mul_le_mul_of_nonneg_left htri (sq_nonneg (N : ℝ))
    have hring : (N : ℝ) ^ 2 * (100 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ)) =
        100 * (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) := by ring
    linarith
  -- Final assembly
  rw [hsplit_trunc]
  have hid_all : Mdiv + Mnondiv - (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) =
      (Mdiv - (AQ - AQ₁ + BK)) + Mnondiv + (AQ - AQ₁) +
      (BK - (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) := by ring
  rw [hid_all]
  have ht1 := abs_add_le ((Mdiv - (AQ - AQ₁ + BK)) + Mnondiv + (AQ - AQ₁))
    (BK - (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)))
  have ht2 := abs_add_le ((Mdiv - (AQ - AQ₁ + BK)) + Mnondiv) (AQ - AQ₁)
  have ht3 := abs_add_le (Mdiv - (AQ - AQ₁ + BK)) Mnondiv
  have hlogQ₁_pos : 0 ≤ Real.log (Q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hQ₁)
  have htA : 0 ≤ (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by positivity
  have htB : 0 ≤ (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) := by positivity
  have htC : 0 ≤ (N : ℝ) * (K₀ : ℝ) := by positivity
  have htD : 0 ≤ (N : ℝ) * (K₀ : ℝ) * (D : ℝ) := by positivity
  have htE : 0 ≤ (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) := by positivity
  have hCD : 28 * (N : ℝ) * (K₀ : ℝ) + 32 * (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ≤
      2000 * ((N : ℝ) * (K₀ : ℝ) * ((D : ℝ) + 1)) := by nlinarith only [htC, htD]
  have h100 : 100 * (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) =
      100 * ((N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ)) := by ring
  change _ ≤ 2000 * ((Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
      (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) +
      (N : ℝ) * (K₀ : ℝ) * ((D : ℝ) + 1) +
      (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ))
  linarith only [ht1, ht2, ht3, hMdiv_approx, hMnondiv, hA_diff, hBK_diff, hCD, h100, htA, htB, htE]

end
end Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

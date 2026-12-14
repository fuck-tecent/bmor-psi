import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.MainTerm

/-!
Off-diagonal divisor reduction and refined prime sum asymptotics for Hooley (1975).
-/

namespace Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
noncomputable section

open Finset Filter
open scoped BigOperators Classical ComplexConjugate Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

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
  have hexp :
      (((2 * Real.pi *
          ((((q * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) + ((k * a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) =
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
  have hrew :
      ∑ r ∈ Finset.range d, GoldbachMajorArc.phase (((r * k : ℕ) : ℝ) * (a : ℝ) / (d : ℝ)) =
        ∑ x : ZMod d, ZMod.stdAddChar (((a * k : ℕ) : ZMod d) * x) := by
    refine Finset.sum_bij (fun r _ => (r : ZMod d)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ h
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] using congrArg ZMod.val h
    · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro r _
      have hcast :
          (((a * k : ℕ) : ZMod d) * (r : ZMod d)) = (((a * k * r : ℕ) : ℤ) : ZMod d) := by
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
              have h0 : GoldbachMajorArc.ram d ((s + 0) * k) = GoldbachMajorArc.ram d (s * k) := by
                simp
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

private lemma nondiv_inner_bound (N Q₁ Qk k d : ℕ) (hd : 1 ≤ d) (hndvd : ¬ d ∣ k) :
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
        (fun q _ => by
          exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_right k (Nat.le_succ q)) (N + 1))
        (fun q _ => by exact_mod_cast Nat.sub_le (N + 1) (q * k))
        hP
    · have hemp : Finset.Ioc Q₁ Qk = ∅ := Finset.Ioc_eq_empty hQ
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  calc ‖(GoldbachMajorArc.ram d 1 / (d.totient : ℂ)) ^ 2‖ *
        ‖∑ q ∈ Finset.Ioc Q₁ Qk,
          (((N + 1 - q * k : ℕ) : ℝ) : ℂ) * GoldbachMajorArc.ram d (q * k)‖
      ≤ (1 / (d.totient : ℝ) ^ 2) * (((N : ℝ) + 1) * (2 * (d : ℝ) * (d.totient : ℝ))) :=
        mul_le_mul hcoef habel (norm_nonneg _) (by positivity)
    _ = 2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) := by field_simp

private lemma swap_q_k (N Q₁ Q : ℕ) (hQ₁ : 1 ≤ Q₁) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), f q k =
      ∑ k ∈ Finset.Icc 1 (N / Q₁), ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), f q k := by
  calc ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), f q k
      = ∑ p ∈ (Finset.Ioc Q₁ Q).sigma (fun q => Finset.Icc 1 (N / q)), f p.1 p.2 :=
        (Finset.sum_sigma (Finset.Ioc Q₁ Q) (fun q => Finset.Icc 1 (N / q))
          (fun p => f p.1 p.2)).symm
    _ = ∑ p ∈ (Finset.Icc 1 (N / Q₁)).sigma (fun k => Finset.Ioc Q₁ (min Q (N / k))),
          f p.2 p.1 := by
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
          have hkNq : k ≤ N / q :=
            (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rwa [mul_comm])
          exact ⟨⟨hQ₁q, hqQ⟩, hk1, hkNq⟩
        · intro _ _; rfl
        · intro _ _; rfl
        · intro _ _; rfl
    _ = ∑ k ∈ Finset.Icc 1 (N / Q₁), ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), f q k :=
        Finset.sum_sigma (Finset.Icc 1 (N / Q₁))
          (fun k => Finset.Ioc Q₁ (min Q (N / k))) (fun p => f p.2 p.1)

theorem offDiag_truncSing_Mdiv_bound (N Q₁ Q D : ℕ) (hQ₁ : 1 ≤ Q₁) (hQ₁Q : Q₁ < Q)
    (hQN : Q ≤ N) (hD : N / Q₁ ≤ D) :
    |2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) -
     2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((k : ℝ) / (k.totient : ℝ)) * ((N + 1 - q * k : ℕ) : ℝ))| ≤
      32 * (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * (D : ℝ) := by
  let K₀ := N / Q₁
  have hN1 : 1 ≤ N := by omega
  have hswap1 := swap_q_k N Q₁ Q hQ₁
    (fun q k => ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k))
  have hswap2 := swap_q_k N Q₁ Q hQ₁
    (fun q k => ((k : ℝ) / (k.totient : ℝ)) * ((N + 1 - q * k : ℕ) : ℝ))
  let Mdiv : ℝ := 2 * ∑ k ∈ Finset.Icc 1 K₀,
      ((k : ℝ) / (k.totient : ℝ)) *
        ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)), ((N + 1 - q * k : ℕ) : ℝ)
  let Mnondiv : ℝ := 2 * ∑ k ∈ Finset.Icc 1 K₀,
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
        ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
          ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re
  have hMdiv_eq :
      2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((k : ℝ) / (k.totient : ℝ)) * ((N + 1 - q * k : ℕ) : ℝ)) = Mdiv := by
    rw [hswap2]
    dsimp [Mdiv, K₀]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have hsplit_trunc :
      2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) = Mdiv + Mnondiv := by
    rw [hswap1]
    dsimp [Mdiv, Mnondiv, K₀]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK₀ : k ≤ N / Q₁ := (Finset.mem_Icc.mp hk).2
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
  rw [hsplit_trunc, hMdiv_eq, add_sub_cancel_left]
  dsimp [Mnondiv]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |∑ k ∈ Finset.Icc 1 K₀,
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
        ∑ q ∈ Finset.Ioc Q₁ (min Q (N / k)),
          ((N + 1 - q * k : ℕ) : ℝ) * (GoldbachMajorArc.coefficient d (q * k)).re| ≤
      ∑ k ∈ Finset.Icc 1 K₀,
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => ¬ d ∣ k),
          2 * ((N : ℝ) + 1) * (d : ℝ) / (d.totient : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hndvd : ¬ d ∣ k := (Finset.mem_filter.mp hd).2
    exact nondiv_inner_bound N Q₁ (min Q (N / k)) k d hd1 hndvd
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
      _ = (K₀ : ℝ) *
            ((2 * ((N : ℝ) + 1)) * ∑ d ∈ Finset.Icc 1 D, (d : ℝ) / (d.totient : ℝ)) := by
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

private lemma sum_primeWeight_eq_theta (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, GoldbachMajorArc.primeWeight k = Chebyshev.theta (m : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]
  have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
    intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => rfl
  · intro k hk hnot
    simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
    have hk0 : k = 0 := by omega
    subst hk0; simp

private lemma classMass_one_zero_eq (N : ℕ) :
    GoldbachMajorArc.classMass (N + 1) 1 0 =
      ∑ k ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight k := by
  rw [sum_primeWeight_eq_theta N]
  unfold GoldbachMajorArc.classMass
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
    Finset.sum_filter, Finset.sum_filter]
  simp only [Nat.mod_one, ite_true]
  rfl

private lemma tendsto_sqrt_mul_log_pow_div (k : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ k / (N : ℝ)) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  simp only [Function.comp_def, Real.rpow_natCast]
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0.le
  rw [div_eq_div_iff (Real.sqrt_pos.mpr hN0).ne' hN0.ne']
  calc (Real.log (N : ℝ)) ^ k * (N : ℝ)
      = (Real.log (N : ℝ)) ^ k * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsq]
    _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ k * Real.sqrt (N : ℝ) := by ring

theorem theta_refined (B : ℕ) (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 10 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n) - (N : ℝ)| ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨M, hM, x₀, _, hPNT⟩ := GoldbachMajorArc.prime_progression_error
    (B : ℝ) 1 (by exact_mod_cast (by omega : 0 < B)) (by norm_num)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      10 ≤ N ∧ x₀ ≤ (N : ℝ) ∧ 2 ≤ Real.log (N : ℝ) ∧
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) / (N : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (10 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x₀,
      hlog_inf.eventually_ge_atTop 2,
      (tendsto_sqrt_mul_log_pow_div (B + 1)).eventually_le_const
        (by norm_num : (0 : ℝ) < 1 / 2)] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  refine ⟨M + 1, by positivity, max N₀ 10, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hN10, hxN, hlog2, hsq⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hPNT_1 := hPNT N 1 0 hxN (by omega)
    (by simp only [Nat.cast_one, Real.rpow_one]; linarith) (by omega) (by simp)
  rw [classMass_one_zero_eq N, Nat.totient_one, Nat.cast_one, div_one,
    Real.log_one, mul_zero, add_zero] at hPNT_1
  have hterm1 : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(B : ℝ)) =
      M * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    rw [Real.rpow_neg hlog0.le, Real.rpow_natCast, div_eq_mul_inv]
  have hterm2 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have hmul : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (B + 1) ≤ (1 / 2) * (N : ℝ) :=
      (div_le_iff₀ hN0).mp hsq
    rw [le_div_iff₀ (pow_pos hlog0 B)]
    have hpow : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ B =
        2 * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (B + 1)) := by
      rw [pow_succ]; ring
    linarith
  have hsum : M * (N : ℝ) / (Real.log (N : ℝ)) ^ B + (N : ℝ) / (Real.log (N : ℝ)) ^ B =
      (M + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  linarith [hPNT_1, hterm1, hterm2, hsum]

theorem sum_primeWeight_sq_refined (B : ℕ) (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 10 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2) -
          ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨C₁, hC₁, N₁, hN₁10, hTheta⟩ := theta_refined (B + 1) (by omega)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ N : ℕ in atTop,
      N₁ * N₁ ≤ N ∧ 6 ≤ Real.log (N : ℝ) ∧
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (N₁ * N₁),
      hlog_inf.eventually_ge_atTop 6,
      (tendsto_sqrt_mul_log_pow_div B).eventually_le_const (by norm_num : (0 : ℝ) < 1)] with
      N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  refine ⟨C₁ + C₁ * (3 : ℝ) ^ B + 7, by positivity, max N₀ 10, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hN_sq, hlog6, hsq_bd⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN10 : 10 ≤ N := (le_max_right N₀ 10).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hN_ge_N₁ : N₁ ≤ N := by nlinarith
  let M : ℕ := Nat.sqrt N
  have hM_ge_N₁ : N₁ ≤ M := by
    have h1 : Nat.sqrt (N₁ * N₁) ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hN_sq
    rwa [Nat.sqrt_eq N₁] at h1
  have hM10 : 10 ≤ M := hN₁10.trans hM_ge_N₁
  have hM_sq_le : M * M ≤ N := Nat.sqrt_le N
  have hM_lt_N : M < N := by nlinarith
  have hN_lt_succ_sq : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
  have hN_le_4M2 : N ≤ 4 * M * M := by nlinarith
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (M : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : ((M * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_sq_le
      push_cast at this
      linarith [sq (M : ℝ)]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg M)] at h2
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hlogM_ge : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    have hN_le_r : (N : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ ((4 * M * M : ℕ) : ℝ) := by exact_mod_cast hN_le_4M2
      push_cast at this
      linarith [sq (M : ℝ)]
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (4 * (M : ℝ) ^ 2) := Real.log_le_log hN0 hN_le_r
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hM0.ne'), Real.log_pow] at hlog_le
    norm_num at hlog_le
    linarith
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    have hmul : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) := by
      have := (div_le_iff₀ hN0).mp hsq_bd
      linarith
    exact (le_div_iff₀ (pow_pos hlog0 B)).mpr hmul
  -- Rewrite sum of primeWeight^2 using Abel summation
  let θ : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, GoldbachMajorArc.primeWeight k
  have hrew : ∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold GoldbachMajorArc.primeWeight
    split_ifs <;> ring
  have hdiff (n : ℕ) (hn : 1 ≤ n) : θ n - θ (n - 1) = GoldbachMajorArc.primeWeight n := by
    have hset : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    dsimp [θ]; rw [hset, Finset.sum_insert hnot]; ring
  have habel : ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) =
      θ N * Real.log (N : ℝ) -
        ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Ioc 0 N, (θ n - θ (n - 1)) * Real.log (n : ℝ) := by
      have hset : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
      rw [hset]
      exact Finset.sum_congr rfl fun n hn => by rw [hdiff n (Finset.mem_Ioc.mp hn).1]
    rw [h1, sum_by_parts_Ioc 0 N θ (fun n => Real.log (n : ℝ)), ite_eq_left (by omega : 0 < N)]
    have hθ0 : θ 0 = 0 := by simp [θ]
    rw [hθ0, zero_mul, sub_zero]
    have hneg : ∑ d ∈ Finset.Ico 1 N, θ d * (Real.log (d : ℝ) - Real.log ((d + 1 : ℕ) : ℝ)) =
        -(∑ d ∈ Finset.Ico 1 N, θ d * (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Nat.zero_add, hneg]; ring
  -- Split the Abel tail at M = Nat.sqrt N
  have hdisj : Disjoint (Finset.Ico 1 M) (Finset.Ico M N) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
  have hunion : Finset.Ico 1 M ∪ Finset.Ico M N = Finset.Ico 1 N := by
    ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  let T₁ : ℝ := ∑ n ∈ Finset.Ico 1 M, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
  let T₂ : ℝ := ∑ n ∈ Finset.Ico M N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
  have hT_split :
      ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) = T₁ + T₂ := by
    rw [← hunion, Finset.sum_union hdisj]
  -- Helper log step bounds
  have hlog_step_le (n : ℕ) (hn : 1 ≤ n) :
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_div (by positivity) hn0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    push_cast; field_simp; ring
  have hlog_step_ge (n : ℕ) (hn : 1 ≤ n) :
      1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
    rw [Real.log_div hn0.ne' hn1.ne'] at h1
    have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith
  -- Piece A: boundary term |(θ N - N) * log N|
  have hA : |(θ N - (N : ℝ)) * Real.log (N : ℝ)| ≤
      C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    rw [abs_mul, abs_of_nonneg hlog0.le]
    have h1 := hTheta N hN_ge_N₁
    calc |θ N - (N : ℝ)| * Real.log (N : ℝ)
        ≤ (C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ (B + 1)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog0.le
      _ = C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          rw [pow_succ]; field_simp
  -- Piece B: initial segment |T₁| <= 2 * sqrt N
  have hT₁_nn : 0 ≤ T₁ := by
    refine Finset.sum_nonneg fun n hn => mul_nonneg ?_ ?_
    · dsimp [θ]; rw [sum_primeWeight_eq_theta n]; exact Chebyshev.theta_nonneg _
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      exact sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
  have hT₁_le : |T₁| ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [abs_of_nonneg hT₁_nn]
    calc T₁ ≤ ∑ _n ∈ Finset.Ico 1 M, (2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hθn : θ n ≤ 2 * (n : ℝ) := by
            dsimp [θ]; rw [sum_primeWeight_eq_theta n]
            exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)).trans
              (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg n))
          have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
          calc θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
              ≤ (2 * (n : ℝ)) * (1 / (n : ℝ)) :=
                mul_le_mul hθn (hlog_step_le n hn1) hlog_nn (by positivity)
            _ = 2 := by field_simp
      _ = 2 * ((M - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ 2 * (M : ℝ) := by
          have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          linarith
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  -- Piece C: decompose T₂ - N
  let S_log : ℝ := ∑ n ∈ Finset.Ico M N,
      ((n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1)
  let S_err : ℝ := ∑ n ∈ Finset.Ico M N,
      (θ n - (n : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
  have hT₂_decomp : T₂ - (N : ℝ) = -(M : ℝ) + S_log + S_err := by
    have hsum_eq : T₂ = (∑ _n ∈ Finset.Ico M N, (1 : ℝ)) + S_log + S_err := by
      dsimp [T₂, S_log, S_err]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hcard : ∑ _n ∈ Finset.Ico M N, (1 : ℝ) = (N : ℝ) - (M : ℝ) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hM_lt_N.le]
    rw [hsum_eq, hcard]; ring
  have hS_log : |S_log| ≤ 4 * Real.sqrt (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico M N, |(n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1|
        ≤ ∑ _n ∈ Finset.Ico M N, (1 : ℝ) / (M : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hMn : M ≤ n := (Finset.mem_Ico.mp hn).1
          have hn1 : 1 ≤ n := by omega
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hup : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
            calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
                ≤ (n : ℝ) * (1 / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hlog_step_le n hn1) hn0.le
              _ = 1 := by field_simp
          have hlo : 1 - 1 / (n : ℝ) ≤
              (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left (hlog_step_ge n hn1) hn0.le
            have h2 : (n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            have h3 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
              one_div_le_one_div_of_le hn0 (by exact_mod_cast Nat.le_succ n)
            linarith
          have habs : |(n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) - 1| ≤
              1 / (n : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          exact habs.trans (one_div_le_one_div_of_le hM0 (by exact_mod_cast hMn))
      _ = ((N - M : ℕ) : ℝ) * ((1 : ℝ) / (M : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((1 : ℝ) / (M : ℝ)) := by
          have : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N M
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ 4 * (M : ℝ) := by
          have hN_le_r : (N : ℝ) ≤ 4 * (M : ℝ) * (M : ℝ) := by
            exact_mod_cast hN_le_4M2
          rw [mul_one_div, div_le_iff₀ hM0]
          linarith
      _ ≤ 4 * Real.sqrt (N : ℝ) := by linarith
  have hS_err : |S_err| ≤ C₁ * (3 : ℝ) ^ B * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico M N,
          |(θ n - (n : ℝ)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))|
        ≤ ∑ _n ∈ Finset.Ico M N, C₁ * (3 : ℝ) ^ B / (Real.log (N : ℝ)) ^ B := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hMn : M ≤ n := (Finset.mem_Ico.mp hn).1
          have hn1 : 1 ≤ n := by omega
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
          have hlogn_ge : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
            hlogM_ge.trans (Real.log_le_log hM0 (by exact_mod_cast hMn))
          have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
          have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
          have hpow_ge : ((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
            have h1 : ((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ B :=
              pow_le_pow_left₀ (by positivity) hlogn_ge B
            have h2 : (Real.log (n : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
              rw [pow_succ]
              exact le_mul_of_one_le_right (pow_nonneg hlogn_pos.le B) hlogn_ge1
            exact h1.trans h2
          rw [abs_mul, abs_of_nonneg hlog_nn]
          calc |θ n - (n : ℝ)| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
              ≤ (C₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ (B + 1)) * (1 / (n : ℝ)) :=
                mul_le_mul (hTheta n (hM_ge_N₁.trans hMn)) (hlog_step_le n hn1) hlog_nn
                  (by positivity)
            _ = C₁ / (Real.log (n : ℝ)) ^ (B + 1) := by field_simp
            _ ≤ C₁ / (((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ B) :=
                div_le_div_of_nonneg_left hC₁.le (by positivity) hpow_ge
            _ = C₁ * (3 : ℝ) ^ B / (Real.log (N : ℝ)) ^ B := by
                rw [mul_pow, one_div, inv_pow]
                field_simp
      _ = ((N - M : ℕ) : ℝ) * (C₁ * (3 : ℝ) ^ B / (Real.log (N : ℝ)) ^ B) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C₁ * (3 : ℝ) ^ B / (Real.log (N : ℝ)) ^ B) := by
          have : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N M
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = C₁ * (3 : ℝ) ^ B * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  -- Combine all bounds
  rw [hrew, habel, hT_split]
  have hid :
      θ N * Real.log (N : ℝ) - (T₁ + T₂) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) =
        (θ N - (N : ℝ)) * Real.log (N : ℝ) - T₁ - (-(M : ℝ) + S_log + S_err) := by
    linarith [hT₂_decomp]
  rw [hid]
  have htri1 := abs_sub ((θ N - (N : ℝ)) * Real.log (N : ℝ) - T₁) (-(M : ℝ) + S_log + S_err)
  have htri2 := abs_sub ((θ N - (N : ℝ)) * Real.log (N : ℝ)) T₁
  have htri3 := abs_add_le (-(M : ℝ) + S_log) S_err
  have htri4 := abs_add_le (-(M : ℝ)) S_log
  rw [abs_neg, abs_of_nonneg hM0.le] at htri4
  have hfinal :
      C₁ * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
        C₁ * (3 : ℝ) ^ B * (N : ℝ) / (Real.log (N : ℝ)) ^ B +
        7 * ((N : ℝ) / (Real.log (N : ℝ)) ^ B) =
      (C₁ + C₁ * (3 : ℝ) ^ B + 7) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  linarith [htri1, htri2, htri3, htri4, hA, hT₁_le, hM_le_sqrt, hS_log, hS_err, hsqrt_le, hfinal]

end
end Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux

import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp.Part1
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Defs
import Conjectures.Goldbach.KcTargetThm18SupIntervals.WeightedMajor
import Conjectures.Goldbach.KcTargetThm18SupIntervals.WeightedMinor

/-!
Weighted Proposition 10.3(i) (`KcThm18.prop103_i_weighted`) for
`Conjectures.Goldbach.KcTargetThm18SupIntervals`.
Combines `WeightedMajor.prop33_sharp_weighted` and `WeightedMinor.prop34_sharp_unif`
at `etaW w (2 ^ j)` for nonnegative `[0, 1]` weights `w`, then decomposes arbitrary
complex weights `‖w a‖ ≤ 1` into four nonnegative parts.
-/

namespace KcThm18

open Finset Complex Filter KcThm16 BilinearSharpAux
open scoped BigOperators Classical

noncomputable section

/-- Weighted bump `etaW w Y t` evaluating to `w a * bump0 (a / Y)` at `t = a / Y`. -/
def etaW (w : ℕ → ℝ) (Y : ℕ) (t : ℝ) : ℝ :=
  if h : ∃ a : ℕ, (a : ℝ) / (Y : ℝ) = t then
    w (Classical.choose h) * KcThm16.bump0 t
  else 0

lemma etaW_bounds (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (Y : ℕ) (t : ℝ) :
    0 ≤ etaW w Y t ∧ etaW w Y t ≤ 1 := by
  unfold etaW
  split_ifs with h
  · have hb := isBump_bump0.2.2 t
    have hwa := hw (Classical.choose h)
    exact ⟨mul_nonneg hwa.1 hb.1, by nlinarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma etaW_eval (w : ℕ → ℝ) {Y : ℕ} (hY : 1 ≤ Y) (a : ℕ) :
    etaW w Y ((a : ℝ) / (Y : ℝ)) = w a * KcThm16.bump0 ((a : ℝ) / (Y : ℝ)) := by
  have hY0 : (Y : ℝ) ≠ 0 := by positivity
  have hex : ∃ b : ℕ, (b : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := ⟨a, rfl⟩
  unfold etaW
  simp only [hex, ↓reduceDIte]
  have hch : ((Classical.choose hex : ℕ) : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := Classical.choose_spec hex
  have heq : Classical.choose hex = a := Nat.cast_inj.mp ((div_left_inj₀ hY0).mp hch)
  rw [heq]

private lemma inner_gextW_eq (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ) (u : ℤ)
    (huN : u ≤ (N : ℤ)) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      if 0 < u then
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w a : ℂ) * c (u.toNat / a)
      else 0 := by
  set AN := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  have h1 : ∀ j ∈ Finset.range J,
      ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AN, (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
        ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j _
    rw [Finset.sum_comm]
    have hq : ∀ a ∈ KcThm16.AY N k lam (2 ^ j),
        ∑ q ∈ Finset.Icc 1 N,
          (if u = (a : ℤ) * (q : ℤ) then
            c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
          ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a ha
      have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      rw [etaW_eval w Nat.one_le_two_pow a]
      by_cases hcond : 0 < u ∧ a ∣ u.toNat
      · obtain ⟨hu0, hd⟩ := hcond
        have huNat1 : 1 ≤ u.toNat := by omega
        have hq1 : 1 ≤ u.toNat / a := Nat.div_pos (Nat.le_of_dvd huNat1 hd) (by omega)
        have hqN : u.toNat / a ≤ N := (Nat.div_le_self _ _).trans (by omega)
        have hqmem : u.toNat / a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq1, hqN⟩
        have heq : u = (a : ℤ) * ((u.toNat / a : ℕ) : ℤ) := by
          have := Nat.mul_div_cancel' hd
          omega
        rw [Finset.sum_eq_single (u.toNat / a)]
        · rw [ite_eq_left heq, ite_eq_left ⟨hu0, hd⟩]
          push_cast; ring
        · intro q _ hqne
          refine ite_eq_right fun h => hqne ?_
          have h1' : (a : ℤ) * (q : ℤ) = (a : ℤ) * ((u.toNat / a : ℕ) : ℤ) := h.symm.trans heq
          have haZ : (a : ℤ) ≠ 0 := by omega
          exact_mod_cast mul_left_cancel₀ haZ h1'
        · intro hnot; exact False.elim (hnot hqmem)
      · rw [ite_eq_right hcond, zero_mul]
        refine Finset.sum_eq_zero fun q hq => ite_eq_right fun huq => hcond ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hu0 : 0 < u := by
          have : (1 : ℤ) ≤ (a : ℤ) * (q : ℤ) := by nlinarith
          omega
        have hu_nat : u.toNat = a * q := by omega
        exact ⟨hu0, ⟨q, hu_nat⟩⟩
    rw [Finset.sum_congr rfl hq]
    set g := fun a : ℕ => (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
      ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hg
    have hl : ∑ a ∈ KcThm16.AY N k lam (2 ^ j), g a = ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have hInA : KcThm16.InA N k lam a := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hnot : ¬ a ≤ N := fun haN =>
        hna (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩⟩)
      have hcond : ¬ (0 < u ∧ a ∣ u.toNat) := by
        rintro ⟨hu0, hd⟩
        have huNat1 : 0 < u.toNat := by omega
        have huNatN : u.toNat ≤ N := by omega
        exact hnot (le_trans (Nat.le_of_dvd huNat1 hd) huNatN)
      simp [hg, hcond]
    have hr : ∑ a ∈ AN, g a = ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun a ha hna => ?_
      have hInA : KcThm16.InA N k lam a := (Finset.mem_filter.mp ha).2
      have hnot : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun h =>
        hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩, ha⟩)
      have hb : KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
        apply isBump_bump0.2.1
        have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rcases not_and_or.mp hnot with h | h
        · left; rw [div_le_one hY]; exact_mod_cast (Nat.lt_of_not_le h).le
        · right; rw [le_div_iff₀ hY]; exact_mod_cast (Nat.lt_of_not_le h).le
      simp only [hg, hb, Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ a ∈ AN, ∑ j ∈ Finset.range J,
      (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
        ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) =
      if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0 := by
    intro a ha
    rw [← Finset.mul_sum]
    have hm := Finset.mem_filter.mp ha
    have hb := hA a (Finset.mem_Icc.mp hm.1).1 (Finset.mem_Icc.mp hm.1).2 hm.2
    have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
    have : ∑ j ∈ Finset.range J, ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
    rw [this, mul_one]
  rw [Finset.sum_congr rfl h2]
  by_cases hu : 0 < u
  · simp only [hu, true_and, ite_true]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [AN, Finset.mem_filter, and_assoc]
  · simp [hu]

private lemma gextW_decomp_real (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ)
    (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂,
        α m * β n * GextW N k lam (fun a => (w a : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
          c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) := by
  set F := fun (j q a m n : ℕ) =>
    (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
      c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) =
      ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [KcThm16.SYZ, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hRHS : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, (α m * β n) *
        (if 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) then
          ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧
            a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            (w a : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / a)
        else 0) := by
    simp only [e1]
    have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n := by
      intro j
      have : ∀ q, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
          ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n := by
        intro q
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    simp only [e2]
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have huN : (N : ℤ) - (m : ℤ) * (n : ℤ) ≤ (N : ℤ) := by
      have : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by positivity
      linarith
    have hin := inner_gextW_eq N k lam w J ((N : ℤ) - (m : ℤ) * (n : ℤ)) huN c hA
    have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n =
        (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
          (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
            c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
          (α m * β n) := by
      simp only [Finset.sum_mul, hF]
    rw [e3, hin, mul_comm]
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold GextW
  split_ifs <;> ring

private lemma GextW_decomp_four (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℂ) (c : ℕ → ℂ) (u : ℤ) :
    let w1 : ℕ → ℝ := fun a => max (w a).re 0
    let w2 : ℕ → ℝ := fun a => max (-(w a).re) 0
    let w3 : ℕ → ℝ := fun a => max (w a).im 0
    let w4 : ℕ → ℝ := fun a => max (-(w a).im) 0
    GextW N k lam w c u =
      GextW N k lam (fun a => (w1 a : ℂ)) c u -
      GextW N k lam (fun a => (w2 a : ℂ)) c u +
      Complex.I * GextW N k lam (fun a => (w3 a : ℂ)) c u -
      Complex.I * GextW N k lam (fun a => (w4 a : ℂ)) c u := by
  intro w1 w2 w3 w4
  unfold GextW
  split_ifs with hu
  · have hpt : ∀ a : ℕ, w a = (w1 a : ℂ) - (w2 a : ℂ) + Complex.I * (w3 a : ℂ) - Complex.I * (w4 a : ℂ) := by
      intro a
      apply Complex.ext
      · simp only [w1, w2, w3, w4, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, sub_zero, add_zero]
        by_cases h : 0 ≤ (w a).re
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · simp only [w1, w2, w3, w4, Complex.sub_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, one_mul, sub_zero]
        by_cases h : 0 ≤ (w a).im
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hsum : ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          w a * c (u.toNat / a) =
        (∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w1 a : ℂ) * c (u.toNat / a)) -
        (∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w2 a : ℂ) * c (u.toNat / a)) +
        Complex.I * (∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w3 a : ℂ) * c (u.toNat / a)) -
        Complex.I * (∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w4 a : ℂ) * c (u.toNat / a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hpt a]; ring
    rw [hsum]; ring
  · ring

set_option maxHeartbeats 1200000 in
private theorem prop103_i_weighted_nonneg (hGRH : KcThm16.GRHHyp)
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ A₀ A₁ B₀ K : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧ 0 < K ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
          ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
            ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
              CondMAll N A₀ A₁ M₁ α →
              ∀ w : ℕ → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextW N k lam (fun x => (w x : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, hA₀, hγA₀, B₁, h34b⟩ := prop34_sharp_unif θ₂ ζ ι ϱ hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
    C E γ₀ hC hE hFpos hγ₀ k hk hk1 hk2 cutoff0 isCutoff_cutoff0
  obtain ⟨A₁, hA₁, h33a⟩ := prop33_sharp_weighted θ₂ ζ C E A₀ γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1
    hC hE hA₀ hγ₀ hk
  set B₀ : ℝ := max (max 2 (6 * (A₁ + 4))) B₁ with hB₀def
  have hB₀2 : 2 ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀6 : 6 * (A₁ + 4) ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀A : A₁ + 2 ≤ B₀ := by linarith
  have hB₀B : B₁ ≤ B₀ := le_max_right _ _
  obtain ⟨C3, hC3, N3, h33c⟩ := h33a B₀ hB₀2 hB₀A δ hδ hδ'
  obtain ⟨C4, hC4, N4, h34c⟩ := h34b B₀ hB₀2 hB₀B δ hδ hδ'
  obtain ⟨NP, hNP⟩ := hypP_of_grh hGRH A₀ A₁ θ₂ hA₀ hA₁ hθ₂'
  set Lthresh : ℝ := max (Real.exp 20) ((8 * (k : ℝ)) ^ 2 + 4) with hLthdef
  set N_big : ℕ := max 16 ⌈Real.exp Lthresh⌉₊ with hNbigdef
  refine ⟨A₀, A₁, B₀, (30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1,
    hA₀, hA₁, hB₀2, hγA₀, by positivity, max (max N3 N4) (max NP N_big),
    le_trans (le_max_left 16 _) (le_trans (le_max_right NP _) (le_max_right _ _)), ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w hw c hc
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNP' : NP ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hN)
  have hNexp : ⌈Real.exp Lthresh⌉₊ ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hN)
  have : NeZero N := ⟨by omega⟩
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLge : Lthresh ≤ L := by
    have h1 : Real.exp Lthresh ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNexp)
    rw [hLdef, ← Real.log_exp Lthresh]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hLexp20 : Real.exp 20 ≤ L := le_trans (le_max_left _ _) hLge
  have hLk : (8 * (k : ℝ)) ^ 2 + 4 ≤ L := le_trans (le_max_right _ _) hLge
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hLexp20
  have hL1 : 1 ≤ L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hfl := MinRed.family_large hfam hB₀2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVlow : ((1 : ℝ) / 30) ^ k ≤ Vmass N k lam := hVi.2.1
  have hVpos : 0 < Vmass N k lam := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖(1 / (Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  have hP : KcThm16.HypP N A₀ A₁ (lam 1) := by
    have hlam1_ge : 6 * (A₁ + 4) * Real.log (Real.log (N : ℝ)) ≤ lam 1 :=
      (mul_le_mul_of_nonneg_right hB₀6 hLL0).trans hfam.1
    have hlam1_le : lam 1 ≤ (Real.log (N : ℝ)) ^ θ₂ :=
      (MinRed.lam_one_le hfam (by linarith) (by omega) k hk le_rfl).trans hfam.2.1
    exact hNP N hNP' (by omega) (lam 1) hlam1_ge hlam1_le
  set J : ℕ := Nat.log 2 N + 1 with hJdef
  have hA : ∀ a', 1 ≤ a' → a' ≤ N → InA N k lam a' → 2 ≤ a' ∧ a' ≤ 2 ^ J := by
    intro a' ha1 haN hInA
    refine ⟨?_, le_trans haN (hJdef ▸ (Nat.lt_pow_succ_log_self (by norm_num) N).le)⟩
    by_contra hlt
    have ha'1 : a' = 1 := by omega
    have := hInA.2.1
    rw [ha'1, Nat.primeFactors_one, Finset.card_empty] at this
    omega
  rw [gextW_decomp_real N k lam w J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c hA]
  set S_scales := (Finset.range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty) with hSdef
  have hsum_act : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) =
      ∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hne : ¬ (AY N k lam (2 ^ j)).Nonempty := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [SYZ_empty _ _ _ _ _ _ _ _ _ _ hne, mul_zero]
  rw [hsum_act]
  set M_sc : ℝ := Real.sqrt (C3 + C4) * (N : ℝ) * L ^ (-E / 2) * varsigma N c with hMscdef
  have hvs0 : 0 ≤ varsigma N c := varsigma_nonneg (by omega) c hc
  have hMsc0 : 0 ≤ M_sc := by rw [hMscdef]; positivity
  have hper : ∀ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
      c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤ M_sc := by
    intro j hj
    have hne : (AY N k lam (2 ^ j)).Nonempty := (Finset.mem_filter.mp hj).2
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hηj : ∀ u, 0 ≤ etaW w (2 ^ j) u ∧ etaW w (2 ^ j) u ≤ 1 := etaW_bounds w hw (2 ^ j)
    have hQ3 := h33c N hN3 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP (2 ^ j) hY1 hne
      (etaW w (2 ^ j)) hηj
    have hQ4 := h34c N hN4 (etaW w (2 ^ j)) hηj lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
    set Q := QpmY N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY N k lam (etaW w (2 ^ j)) cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
      have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
      have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
        simpa using norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      have heq : (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
          C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
          C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by ring
      linarith
    have hQlb := div_Y_ge_sqrt_N hfam (by linarith) hθ₂' hN16 hLk hY1 hne
    have hCS := cauchy_scale_varsigma N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c
      hc (2 ^ j) hY1 hQlb
    have hLE : L ^ (-E) = (L ^ (-E / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hsq : ‖∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ^ 2 ≤
        M_sc ^ 2 := by
      refine hCS.trans ?_
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hCC : 0 ≤ C3 + C4 := by linarith
      have hXle : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := hran.2.2.2.1
      calc ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (varsigma N c) ^ 2 * Q
          ≤ ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (varsigma N c) ^ 2 *
              ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * (N : ℝ) * L ^ (-E) * (varsigma N c) ^ 2 := by
            field_simp
        _ ≤ (C3 + C4) * (N : ℝ) * (N : ℝ) * L ^ (-E) * (varsigma N c) ^ 2 := by
            gcongr
        _ = M_sc ^ 2 := by
            rw [hMscdef, hLE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCC]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hMsc0 two_ne_zero).mp hsq
  have hS_le : (S_scales.card : ℝ) ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 :=
    active_scales_card_le hfam (by linarith) (by omega) J
  have hsum_bd : ‖∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
      c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc := by
    calc _ ≤ ∑ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
            c q * SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_scales, M_sc := Finset.sum_le_sum hper
      _ = (S_scales.card : ℝ) * M_sc := by simp
      _ ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc :=
          mul_le_mul_of_nonneg_right hS_le hMsc0
  rw [norm_mul]
  calc ‖(1 / (Vmass N k lam : ℂ))‖ * ‖∑ j ∈ S_scales, _‖
      ≤ (30 : ℝ) ^ k * (((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc) :=
        mul_le_mul hinvV hsum_bd (norm_nonneg _) (by positivity)
    _ = ((30 : ℝ) ^ k * Real.sqrt (C3 + C4)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c := by rw [hMscdef]; ring
    _ ≤ ((30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c := by
        have hΛnn : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
          have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
            le_trans (MinRed.lam_one_pos hfam (by linarith) (by omega)).le
              (MinRed.lam_one_le hfam (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hfac : 0 ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * varsigma N c := by positivity
        nlinarith

/-- **Weighted Proposition 10.3(i)** for arbitrary bounded complex multiplier weights `‖w a‖ ≤ 1`. -/
theorem prop103_i_weighted : Prop103iWeightedStmt := by
  intro hGRH θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2 hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  obtain ⟨A₀, A₁, B₀, K, hA₀, hA₁, hB₀, hγA₀, hK, N₀, hN₀, hnn⟩ :=
    prop103_i_weighted_nonneg hGRH θ₂ ζ ι ϱ δ C E γ₀ k
      hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2 hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  refine ⟨A₀, A₁, B₀, 4 * K, hA₀, hA₁, hB₀, hγA₀, by positivity, N₀, hN₀, ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w hw c hc
  let w1 : ℕ → ℝ := fun x => max (w x).re 0
  let w2 : ℕ → ℝ := fun x => max (-(w x).re) 0
  let w3 : ℕ → ℝ := fun x => max (w x).im 0
  let w4 : ℕ → ℝ := fun x => max (-(w x).im) 0
  have hw1 : ∀ x, 0 ≤ w1 x ∧ w1 x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((Complex.re_le_norm (w x)).trans (hw x)) zero_le_one⟩
  have hw2 : ∀ x, 0 ≤ w2 x ∧ w2 x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((neg_le_of_neg_le ((abs_le.mp (Complex.abs_re_le_norm (w x))).1.trans_eq (by ring))).trans (hw x)) zero_le_one⟩
  have hw3 : ∀ x, 0 ≤ w3 x ∧ w3 x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((Complex.im_le_norm (w x)).trans (hw x)) zero_le_one⟩
  have hw4 : ∀ x, 0 ≤ w4 x ∧ w4 x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((neg_le_of_neg_le ((abs_le.mp (Complex.abs_im_le_norm (w x))).1.trans_eq (by ring))).trans (hw x)) zero_le_one⟩
  have h1 := hnn N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w1 hw1 c hc
  have h2 := hnn N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w2 hw2 c hc
  have h3 := hnn N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w3 hw3 c hc
  have h4 := hnn N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM w4 hw4 c hc
  set S : (ℕ → ℂ) → ℂ := fun w' =>
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
      α m * β n * GextW N k lam w' c ((N : ℤ) - (m : ℤ) * (n : ℤ))
  have hdecomp : S w = S (fun x => (w1 x : ℂ)) - S (fun x => (w2 x : ℂ)) +
      Complex.I * S (fun x => (w3 x : ℂ)) - Complex.I * S (fun x => (w4 x : ℂ)) := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [GextW_decomp_four N k lam w c ((N : ℤ) - (m : ℤ) * (n : ℤ))]
    ring
  change ‖S w‖ ≤ _
  rw [hdecomp]
  have htri1 := norm_sub_le (S (fun x => (w1 x : ℂ)) - S (fun x => (w2 x : ℂ)) +
      Complex.I * S (fun x => (w3 x : ℂ))) (Complex.I * S (fun x => (w4 x : ℂ)))
  have htri2 := norm_add_le (S (fun x => (w1 x : ℂ)) - S (fun x => (w2 x : ℂ)))
      (Complex.I * S (fun x => (w3 x : ℂ)))
  have htri3 := norm_sub_le (S (fun x => (w1 x : ℂ))) (S (fun x => (w2 x : ℂ)))
  have hI3 : ‖Complex.I * S (fun x => (w3 x : ℂ))‖ = ‖S (fun x => (w3 x : ℂ))‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have hI4 : ‖Complex.I * S (fun x => (w4 x : ℂ))‖ = ‖S (fun x => (w4 x : ℂ))‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  linarith [htri1, htri2, htri3, hI3, hI4, h1, h2, h3, h4]

end

end KcThm18

import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp.Part1
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83Single
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.MinorRedUnif
import Conjectures.Goldbach.KcTargetThm18ExceptionalSet.MajorUnif

/-!
# Weighted Sharp Bilinear Estimates with Per-Multiplier Intervals (`BilinearWeighted`)

Assembles `KcThm18.prop33_sharp_unif` and `KcThm18.prop34_sharp_unif` into:
1. `prop103_i_real_weighted`: Proposition 10.3(i) with arbitrary `[0, 1]`-valued multiplier weights
   `w : ℕ → ℝ` (uniform in `w`, via `etaW w (2^j)`).
2. `prop103_i_complex`: Proposition 10.3(i) with arbitrary complex multiplier weights `h : ℕ → ℂ`
   satisfying `‖h a‖ ≤ 1` (4-part Re±/Im± split).
3. `prop103_ii_per_a_interval`: Proposition 10.3(ii) with signed multiplier weights `s : ℕ → ℝ`
   (`|s a| ≤ 1`) and per-multiplier intervals `[u₁ a, u₂ a] ⊂ [1, N - 1]`, using the continuous
   uniform Perron envelope `perronEnv L t = (max (π / L) |t|)⁻¹` and elementary coprime-residue
   counting for the near-endpoint truncation error.
-/

noncomputable section

namespace KcThm18

open Finset Complex MeasureTheory Filter KcThm16 KcThm16.BilinearSharpAux
open scoped BigOperators Classical

/-! ### Section 1: Weighted `GextH`, `etaW`, and dyadic regrouping -/

/-- Extended multiplier-weighted cofactor sum with complex multiplier weight `h : ℕ → ℂ`. -/
def GextH (N k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
        h a * c (u.toNat / a)
  else 0

/-- Per-multiplier interval-restricted weighted cofactor sum. -/
def GextInt (N k : ℕ) (lam : ℕ → ℝ) (s : ℕ → ℝ) (u₁ u₂ : ℕ → ℕ) (c : ℕ → ℂ) (v : ℕ) : ℂ :=
  if v < N then
    (1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - v)),
        if u₁ a ≤ v ∧ v ≤ u₂ a then ((s a : ℝ) : ℂ) * c ((N - v) / a) else 0
  else 0

/-- Pointwise `[0, 1]`-valued bump encoding `w a * bump0 (a / Y)` at `u = a / Y`. -/
def etaW (w : ℕ → ℝ) (Y : ℕ) (u : ℝ) : ℝ :=
  if h : ∃ a : ℕ, (a : ℝ) / (Y : ℝ) = u then
    w (Classical.choose h) * KcThm16.bump0 u
  else 0

lemma etaW_bounds {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (Y : ℕ) (u : ℝ) :
    0 ≤ etaW w Y u ∧ etaW w Y u ≤ 1 := by
  unfold etaW
  split_ifs with h
  · have hb := isBump_bump0.2.2 u
    have hwa := hw (Classical.choose h)
    refine ⟨mul_nonneg hwa.1 hb.1, ?_⟩
    calc w (Classical.choose h) * KcThm16.bump0 u ≤ 1 * 1 :=
          mul_le_mul hwa.2 hb.2 hb.1 zero_le_one
      _ = 1 := one_mul 1
  · exact ⟨le_rfl, zero_le_one⟩

lemma etaW_eval (w : ℕ → ℝ) {Y : ℕ} (hY : 1 ≤ Y) (a : ℕ) :
    etaW w Y ((a : ℝ) / (Y : ℝ)) = w a * KcThm16.bump0 ((a : ℝ) / (Y : ℝ)) := by
  unfold etaW
  have hex : ∃ a' : ℕ, (a' : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := ⟨a, rfl⟩
  rw [dite_eq_left hex]
  have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
  have hspec := Classical.choose_spec hex
  have heqR : ((Classical.choose hex : ℕ) : ℝ) = (a : ℝ) :=
    (div_left_inj₀ hY0).mp hspec
  have heq : Classical.choose hex = a := by exact_mod_cast heqR
  rw [heq]

private lemma inner_gextH_eq (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ) (u : ℤ)
    (huN : u ≤ (N : ℤ)) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      if 0 < u then
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          ((w a : ℝ) : ℂ) * c (u.toNat / a)
      else 0 := by
  set AN := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hAN
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AN, (if 0 < u ∧ a ∣ u.toNat then ((w a : ℝ) : ℂ) * c (u.toNat / a) else 0) *
        ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    have h2j1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hq : ∀ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ q ∈ Finset.Icc 1 N,
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if 0 < u ∧ a ∣ u.toNat then ((w a : ℝ) : ℂ) * c (u.toNat / a) else 0) *
          ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a ha
      have ha1 : 1 ≤ a := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        omega
      rw [sum_q_ite_int N u a ha1 huN
        (fun q => c q * ((etaW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)),
        etaW_eval w h2j1 a, Complex.ofReal_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hq]
    set g := fun a : ℕ => (if 0 < u ∧ a ∣ u.toNat then ((w a : ℝ) : ℂ) * c (u.toNat / a) else 0) *
      ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hg
    have hl : ∑ a ∈ KcThm16.AY N k lam (2 ^ j), g a =
        ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have hInA : KcThm16.InA N k lam a := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        omega
      have hnot : ¬ a ≤ N := fun haN =>
        hna (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩⟩)
      have hcond : ¬ (0 < u ∧ a ∣ u.toNat) := by
        rintro ⟨hu0, hd⟩
        exact hnot (le_trans (Nat.le_of_dvd (by omega) hd) (by omega))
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
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ AN, ∑ j ∈ Finset.range J,
      (if 0 < u ∧ a ∣ u.toNat then ((w a : ℝ) : ℂ) * c (u.toNat / a) else 0) *
        ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) =
      if 0 < u ∧ a ∣ u.toNat then ((w a : ℝ) : ℂ) * c (u.toNat / a) else 0 := by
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

private theorem gextH_decomp (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ) (I₁ I₂ : Finset ℕ)
    (α β c : ℕ → ℂ) (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GextH N k lam (fun a => (w a : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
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
            ((w a : ℝ) : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / a)
        else 0) := by
    simp only [e1]
    have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n := by
      intro j
      have : ∀ q, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
          ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n := by
        intro q; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      simp only [this]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    simp only [e2]
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have huN : (N : ℤ) - (m : ℤ) * (n : ℤ) ≤ (N : ℤ) := by
      have : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by positivity
      linarith
    have hin := inner_gextH_eq N k lam w J ((N : ℤ) - (m : ℤ) * (n : ℤ)) huN c hA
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
  unfold GextH
  split_ifs <;> ring

/-! ### Section 2: Weighted Proposition 10.3(i) (real `[0, 1]` and complex `‖h‖ ≤ 1`) -/

set_option maxHeartbeats 1200000 in
/-- Uniform-in-weight Proposition 10.3(i) for arbitrary `[0, 1]`-valued multiplier weights `w`. -/
theorem prop103_i_real_weighted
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
              GoldbachCor110.CondMFull N A₀ A₁ M₁ α → KcThm16.HypP N A₀ A₁ (lam 1) →
              ∀ w : ℕ → ℝ, (∀ a', 0 ≤ w a' ∧ w a' ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextH N k lam (fun a' => (w a' : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, hA₀, hγA₀, B₁, h34b⟩ := prop34_sharp_unif θ₂ ζ ι ϱ hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
    C E γ₀ hC hE hFpos hγ₀ k hk hk1 hk2 KcThm16.cutoff0 isCutoff_cutoff0
  obtain ⟨A₁, hA₁, h33a⟩ := prop33_sharp_unif θ₂ ζ hθ₂ hθ₂' hθ₂ζ hζ1
    C E A₀ γ₀ hC hE hA₀ hγ₀ KcThm16.cutoff0 isCutoff_cutoff0
  set B₀ : ℝ := max (max 2 (A₁ + 2)) B₁ with hB₀def
  have hB₀2 : 2 ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀A : A₁ + 2 ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀B : B₁ ≤ B₀ := le_max_right _ _
  obtain ⟨C3, hC3, N3, h33c⟩ := h33a k hk B₀ hB₀2 hB₀A δ hδ hδ'
  obtain ⟨C4, hC4, N4, h34c⟩ := h34b B₀ hB₀2 hB₀B δ hδ hδ'
  set Lthresh : ℝ := max (Real.exp 20) ((8 * (k : ℝ)) ^ 2 + 4) with hLthdef
  set N_big : ℕ := max 16 ⌈Real.exp Lthresh⌉₊ with hNbigdef
  refine ⟨A₀, A₁, B₀, (30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1,
    hA₀, hA₁, hB₀2, hγA₀, by positivity, max (max N3 N4) N_big,
    le_trans (le_max_left 16 _) (le_max_right _ _), ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w hw c hc
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNexp : ⌈Real.exp Lthresh⌉₊ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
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
  have hfl := MinRed.family_large hfam hB₀2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVlow : ((1 : ℝ) / 30) ^ k ≤ KcThm16.Vmass N k lam := hVi.2.1
  have hVpos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  set J : ℕ := Nat.log 2 N + 1 with hJdef
  have hA : ∀ a', 1 ≤ a' → a' ≤ N → KcThm16.InA N k lam a' → 2 ≤ a' ∧ a' ≤ 2 ^ J := by
    intro a' ha1 haN hInA
    refine ⟨?_, le_trans haN (hJdef ▸ (Nat.lt_pow_succ_log_self (by norm_num) N).le)⟩
    by_contra hlt
    have ha'1 : a' = 1 := by omega
    have := hInA.2.1
    rw [ha'1, Nat.primeFactors_one, Finset.card_empty] at this
    omega
  rw [gextH_decomp N k lam w J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c hA]
  set S_scales := (Finset.range J).filter (fun j => (KcThm16.AY N k lam (2 ^ j)).Nonempty) with hSdef
  have hsum_act : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) =
      ∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hne : ¬ (KcThm16.AY N k lam (2 ^ j)).Nonempty := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [SYZ_empty _ _ _ _ _ _ _ _ _ _ hne, mul_zero]
  rw [hsum_act]
  set M_sc : ℝ := Real.sqrt (C3 + C4) * (N : ℝ) * L ^ (-E / 2) * KcThm16.varsigma N c with hMscdef
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hMsc0 : 0 ≤ M_sc := by rw [hMscdef]; positivity
  have hper : ∀ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
      c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      M_sc := by
    intro j hj
    have hne : (KcThm16.AY N k lam (2 ^ j)).Nonempty := (Finset.mem_filter.mp hj).2
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hη01 : ∀ u, 0 ≤ etaW w (2 ^ j) u ∧ etaW w (2 ^ j) u ≤ 1 := etaW_bounds hw (2 ^ j)
    have hQ3 := h33c N hN3 (etaW w (2 ^ j)) hη01 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP (2 ^ j) hY1 hne
    have hQ4 := h34c N hN4 (etaW w (2 ^ j)) hη01 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
    set Q := KcThm16.QpmY N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := KcThm16.QmajY N k lam (etaW w (2 ^ j)) KcThm16.cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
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
        c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ^ 2 ≤
        M_sc ^ 2 := by
      refine hCS.trans ?_
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hCC : 0 ≤ C3 + C4 := by linarith
      have hXle : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := hran.2.2.2.1
      calc ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (KcThm16.varsigma N c) ^ 2 * Q
          ≤ ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (KcThm16.varsigma N c) ^ 2 *
              ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * (N : ℝ) * L ^ (-E) * (KcThm16.varsigma N c) ^ 2 := by
            field_simp
        _ ≤ (C3 + C4) * (N : ℝ) * (N : ℝ) * L ^ (-E) * (KcThm16.varsigma N c) ^ 2 := by
            gcongr
        _ = M_sc ^ 2 := by
            rw [hMscdef, hLE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCC]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hMsc0 two_ne_zero).mp hsq
  have hS_le : (S_scales.card : ℝ) ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 :=
    active_scales_card_le hfam (by linarith) (by omega) J
  have hsum_bd : ‖∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
      c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc := by
    calc _ ≤ ∑ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
            c q * KcThm16.SYZ N k lam (etaW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_scales, M_sc := Finset.sum_le_sum hper
      _ = (S_scales.card : ℝ) * M_sc := by simp
      _ ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc :=
          mul_le_mul_of_nonneg_right hS_le hMsc0
  rw [norm_mul]
  calc ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ * ‖∑ j ∈ S_scales, _‖
      ≤ (30 : ℝ) ^ k * (((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc) :=
        mul_le_mul hinvV hsum_bd (norm_nonneg _) (by positivity)
    _ = ((30 : ℝ) ^ k * Real.sqrt (C3 + C4)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c := by rw [hMscdef]; ring
    _ ≤ ((30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c := by
        have hΛnn : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
          have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
            le_trans (MinRed.lam_one_pos hfam (by linarith) (by omega)).le
              (MinRed.lam_one_le hfam (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hfac : 0 ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * KcThm16.varsigma N c := by positivity
        nlinarith

set_option maxHeartbeats 800000 in
/-- Uniform-in-weight Proposition 10.3(i) for arbitrary complex weights `h : ℕ → ℂ` with `‖h a‖ ≤ 1`. -/
theorem prop103_i_complex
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
              GoldbachCor110.CondMFull N A₀ A₁ M₁ α → KcThm16.HypP N A₀ A₁ (lam 1) →
              ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextH N k lam h c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, hγA₀, hK₁, N₀, hN₀16, hreal⟩ :=
    prop103_i_real_weighted θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  refine ⟨A₀, A₁, B₀, 4 * K₁, hA₀, hA₁, hB₀2, hγA₀, by positivity, N₀, hN₀16, ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP h hh c hc
  let w₁ : ℕ → ℝ := fun a' => max 0 (h a').re
  let w₂ : ℕ → ℝ := fun a' => max 0 (-(h a').re)
  let w₃ : ℕ → ℝ := fun a' => max 0 (h a').im
  let w₄ : ℕ → ℝ := fun a' => max 0 (-(h a').im)
  have hw1 : ∀ a', 0 ≤ w₁ a' ∧ w₁ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.re_le_norm (h a')).trans (hh a'))⟩
  have hw2 : ∀ a', 0 ≤ w₂ a' ∧ w₂ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one (by
      have := (Complex.abs_re_le_norm (h a')).trans (hh a')
      exact (neg_le_abs _).trans this)⟩
  have hw3 : ∀ a', 0 ≤ w₃ a' ∧ w₃ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.im_le_norm (h a')).trans (hh a'))⟩
  have hw4 : ∀ a', 0 ≤ w₄ a' ∧ w₄ a' ≤ 1 := fun a' =>
    ⟨le_max_left _ _, max_le zero_le_one (by
      have := (Complex.abs_im_le_norm (h a')).trans (hh a')
      exact (neg_le_abs _).trans this)⟩
  have hpt : ∀ a', h a' =
      ((w₁ a' : ℝ) : ℂ) - ((w₂ a' : ℝ) : ℂ) +
        Complex.I * ((w₃ a' : ℝ) : ℂ) - Complex.I * ((w₄ a' : ℝ) : ℂ) := by
    intro a'
    have hre : w₁ a' - w₂ a' = (h a').re := by
      dsimp only [w₁, w₂]; rcases le_total 0 (h a').re with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    have him : w₃ a' - w₄ a' = (h a').im := by
      dsimp only [w₃, w₄]; rcases le_total 0 (h a').im with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    apply Complex.ext
    · simp [hre]
    · simp [him]
  have hGsplit : ∀ u : ℤ, GextH N k lam h c u =
      GextH N k lam (fun a' => (w₁ a' : ℂ)) c u -
      GextH N k lam (fun a' => (w₂ a' : ℂ)) c u +
      Complex.I * GextH N k lam (fun a' => (w₃ a' : ℂ)) c u -
      Complex.I * GextH N k lam (fun a' => (w₄ a' : ℂ)) c u := by
    intro u
    unfold GextH
    split_ifs with hu
    · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [hpt a']; ring
    · ring
  set S := fun w : ℕ → ℝ => ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
    α m * β n * GextH N k lam (fun a' => (w a' : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ))
  have hS_eq : ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GextH N k lam h c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      S w₁ - S w₂ + Complex.I * S w₃ - Complex.I * S w₄ := by
    dsimp only [S]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hGsplit]; ring
  rw [hS_eq]
  have b1 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w₁ hw1 c hc
  have b2 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w₂ hw2 c hc
  have b3 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w₃ hw3 c hc
  have b4 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w₄ hw4 c hc
  calc ‖S w₁ - S w₂ + Complex.I * S w₃ - Complex.I * S w₄‖
      ≤ ‖S w₁ - S w₂ + Complex.I * S w₃‖ + ‖Complex.I * S w₄‖ := norm_sub_le _ _
    _ ≤ (‖S w₁ - S w₂‖ + ‖Complex.I * S w₃‖) + ‖Complex.I * S w₄‖ := by
        linarith [norm_add_le (S w₁ - S w₂) (Complex.I * S w₃)]
    _ ≤ ((‖S w₁‖ + ‖S w₂‖) + ‖S w₃‖) + ‖S w₄‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
        linarith [norm_sub_le (S w₁) (S w₂)]
    _ ≤ _ := by linarith

/-! ### Section 3: Continuous uniform Perron envelope & coprime-residue near-endpoint bound -/

/-- Continuous strictly positive envelope dominating `‖perronKernel (u₁ - 1/2) (u₂ + 1/2) t‖`
for every `1 ≤ u₁ ≤ u₂ < N` simultaneously. -/
def perronEnv (L t : ℝ) : ℝ := (max (Real.pi / L) |t|)⁻¹

lemma perronEnv_pos {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 < perronEnv L t := by
  unfold perronEnv
  exact inv_pos.mpr (lt_of_lt_of_le (div_pos Real.pi_pos hL) (le_max_left _ _))

lemma continuous_perronEnv {L : ℝ} (hL : 0 < L) : Continuous (perronEnv L) := by
  unfold perronEnv
  refine Continuous.inv₀ (continuous_const.max continuous_abs) fun t => ?_
  exact (lt_of_lt_of_le (div_pos Real.pi_pos hL) (le_max_left _ _)).ne'

lemma norm_perronKernel_le_perronEnv {N u₁ u₂ : ℕ} (hN : 3 ≤ N) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (hu₂ : u₂ < N) (t : ℝ) :
    ‖KcThm16Perron.perronKernel ((u₁ : ℝ) - 1 / 2) ((u₂ : ℝ) + 1 / 2) t‖ ≤
      perronEnv (Real.log (N : ℝ)) t := by
  set L := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 < L := MinRed.one_lt_log_of_three_le hN
  have hL0 : 0 < L := by linarith
  set α_p : ℝ := (u₁ : ℝ) - 1 / 2 with hα_def
  set β_p : ℝ := (u₂ : ℝ) + 1 / 2 with hβ_def
  have hαp : 0 < α_p := by
    have : (1 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast hu₁
    rw [hα_def]; linarith
  have hαβ : α_p ≤ β_p := by
    have : (u₁ : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast hu12
    rw [hα_def, hβ_def]; linarith
  have hβp : 0 < β_p := lt_of_lt_of_le hαp hαβ
  unfold perronEnv
  by_cases ht : |t| ≤ Real.pi / L
  · rw [max_eq_left ht, inv_div]
    refine (KcThm16Perron.norm_perronKernel_le_const hαp hαβ t).trans ?_
    rw [← Real.log_div hβp.ne' hαp.ne']
    have hratio : β_p / α_p ≤ 2 * (N : ℝ) := by
      have hden : (1 / 2 : ℝ) ≤ α_p := by
        have : (1 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast hu₁
        rw [hα_def]; linarith
      have hnum : β_p ≤ (N : ℝ) := by
        have : ((u₂ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ + 1 ≤ N by omega)
        push_cast at this; rw [hβ_def]; linarith
      calc β_p / α_p ≤ (N : ℝ) / (1 / 2) := div_le_div₀ hNpos.le hnum (by norm_num) hden
        _ = 2 * (N : ℝ) := by ring
    have hlog_ba : Real.log (β_p / α_p) ≤ 2 * L := by
      calc Real.log (β_p / α_p) ≤ Real.log (2 * (N : ℝ)) :=
            Real.log_le_log (div_pos hβp hαp) hratio
        _ = Real.log 2 + L := Real.log_mul (by norm_num) hNpos.ne'
        _ ≤ 2 * L := by linarith [Real.log_two_lt_d9]
    calc Real.log (β_p / α_p) / (2 * Real.pi) ≤ (2 * L) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hlog_ba (by positivity)
      _ = L / Real.pi := by field_simp
  · push Not at ht
    rw [max_eq_right ht.le]
    have htne : t ≠ 0 := by
      intro h0; rw [h0, abs_zero] at ht
      linarith [div_pos Real.pi_pos hL0]
    simpa only [one_div] using KcThm16Perron.norm_perronKernel_le_inv hαp hαβ htne

lemma integral_perronEnv_le {L T : ℝ} (hL : 4 ≤ L) (hT : 4 ≤ T) :
    ∫ t in (-T)..T, perronEnv L t ≤ 2 + 2 * Real.log T + 2 * Real.log L := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  set ε : ℝ := Real.pi / L with hεdef
  have hε0 : 0 < ε := div_pos Real.pi_pos hL0
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one hL0]; linarith
  have hεT : ε ≤ T := hε1.trans (by linarith)
  have hI : ∀ a b : ℝ, IntervalIntegrable (perronEnv L) volume a b :=
    fun a b => (continuous_perronEnv hL0).intervalIntegrable a b
  have hmid : ∫ t in (-ε)..ε, perronEnv L t ≤ 2 := by
    have hle : ∀ t : ℝ, perronEnv L t ≤ L / Real.pi := fun t => by
      calc perronEnv L t = (max ε |t|)⁻¹ := rfl
        _ ≤ ε⁻¹ := inv_anti₀ hε0 (le_max_left _ _)
        _ = L / Real.pi := by rw [hεdef, inv_div]
    have h := intervalIntegral.integral_mono_on (by linarith : -ε ≤ ε) (hI _ _)
      (intervalIntegrable_const (c := L / Real.pi)) (fun t _ => hle t)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans_eq ?_
    rw [hεdef]; field_simp; ring
  have hright : ∫ t in ε..T, perronEnv L t ≤ Real.log T + Real.log L := by
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε T := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun x hx => ?_)
      rw [Set.uIcc_of_le hεT] at hx; linarith [hx.1]
    have h := intervalIntegral.integral_mono_on hεT (hI _ _) hinv fun t ht => by
      have htp : 0 < t := lt_of_lt_of_le hε0 ht.1
      calc perronEnv L t = (max ε |t|)⁻¹ := rfl
        _ ≤ |t|⁻¹ := inv_anti₀ (abs_pos.mpr htp.ne') (le_max_right _ _)
        _ = t⁻¹ := by rw [abs_of_pos htp]
    rw [integral_inv_of_pos hε0 hT0] at h
    have hlog : Real.log (T / ε) ≤ Real.log T + Real.log L := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hle : T / ε ≤ T * L := by
        calc T / ε = T * L / Real.pi := by rw [hεdef]; field_simp
          _ ≤ T * L / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hpi1
          _ = T * L := div_one _
      calc Real.log (T / ε) ≤ Real.log (T * L) := Real.log_le_log (div_pos hT0 hε0) hle
        _ = Real.log T + Real.log L := Real.log_mul hT0.ne' hL0.ne'
    exact h.trans hlog
  have hleft : ∫ t in (-T)..(-ε), perronEnv L t ≤ Real.log T + Real.log L := by
    have hinv : IntervalIntegrable (fun t : ℝ => -t⁻¹) volume (-T) (-ε) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id fun x hx => ?_))
      rw [Set.uIcc_of_le (by linarith)] at hx; linarith [hx.2]
    have h := intervalIntegral.integral_mono_on (by linarith) (hI _ _) hinv fun t ht => by
      have htn : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
      calc perronEnv L t = (max ε |t|)⁻¹ := rfl
        _ ≤ |t|⁻¹ := inv_anti₀ (abs_pos.mpr htn.ne) (le_max_right _ _)
        _ = -t⁻¹ := by rw [abs_of_neg htn, inv_neg]
    have h0 : (0 : ℝ) ∉ Set.uIcc (-T) (-ε) := by
      rw [Set.uIcc_of_le (by linarith)]; intro h0; linarith [h0.2]
    rw [intervalIntegral.integral_neg, integral_inv h0,
      show (-ε) / (-T) = ε / T by field_simp, ← Real.log_inv, inv_div] at h
    have hlog : Real.log (T / ε) ≤ Real.log T + Real.log L := by
      have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hle : T / ε ≤ T * L := by
        calc T / ε = T * L / Real.pi := by rw [hεdef]; field_simp
          _ ≤ T * L / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hpi1
          _ = T * L := div_one _
      calc Real.log (T / ε) ≤ Real.log (T * L) := Real.log_le_log (div_pos hT0 hε0) hle
        _ = Real.log T + Real.log L := Real.log_mul hT0.ne' hL0.ne'
    exact h.trans hlog
  have hsum : ∫ t in (-T)..T, perronEnv L t =
      (∫ t in (-T)..(-ε), perronEnv L t) + (∫ t in (-ε)..ε, perronEnv L t) +
      ∫ t in ε..T, perronEnv L t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  linarith

/-- Elementary bound on pairs `(m, n) ∈ (M₁, 2M₁] × (M₂, 2M₂]` coprime to `a` with `m * n < N`,
`a ∣ (N - m * n)`, and `|log(m * n / u)| < ε`: fixing the smaller variable (`≤ √N`), the other
lies in a single residue class mod `a` in an interval of length `≤ 3 u ε / m`. -/
private lemma near_coprime_pairs_le {N M₁ M₂ a : ℕ} {u ε : ℝ}
    (ha : 1 ≤ a) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hMN : M₁ * M₂ ≤ N)
    (hu : 0 < u) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    let P := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
      (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
        a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)
    (P.card : ℝ) ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by
  dsimp only
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hexp_lo : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hexp_hi : Real.exp ε ≤ 1 + 2 * ε := by
    rw [show Real.exp ε = (Real.exp (-ε))⁻¹ by rw [Real.exp_neg, inv_inv]]
    have h1me : 0 < 1 - ε := by linarith
    exact (inv_anti₀ h1me hexp_lo).trans ((inv_le_iff_one_le_mul₀' h1me).mpr (by nlinarith))
  have hlog_bounds : ∀ v : ℕ, 1 ≤ v → |Real.log ((v : ℝ) / u)| < ε →
      u * (1 - ε) ≤ (v : ℝ) ∧ (v : ℝ) ≤ u * (1 + 2 * ε) := by
    intro v hv hlog
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have habs := abs_lt.mp hlog
    have h1 : Real.exp (-ε) < (v : ℝ) / u := by
      rw [← Real.exp_log (div_pos hvpos hu)]; exact Real.exp_lt_exp.mpr habs.1
    have h2 : (v : ℝ) / u < Real.exp ε := by
      rw [← Real.exp_log (div_pos hvpos hu)]; exact Real.exp_lt_exp.mpr habs.2
    exact ⟨by have := (lt_div_iff₀ hu).mp h1; nlinarith,
           by have := (div_lt_iff₀ hu).mp h2; nlinarith⟩
  -- Helper: given fixed outer factor x > X with Coprime x a, count inner y with x * y < N,
  -- a ∣ (N - x * y), |log(x * y / u)| < ε.
  have hslice : ∀ (X Y : ℕ), 1 ≤ X → ∀ x : ℕ, X < x → Nat.Coprime x a →
      (((Finset.Ioc Y (2 * Y)).filter (fun y => x * y < N ∧ a ∣ (N - x * y) ∧
        |Real.log (((x * y : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        3 * u * ε / ((X : ℝ) * (a : ℝ)) + 1 := by
    intro X Y hX x hx hcop
    set S := (Finset.Ioc Y (2 * Y)).filter (fun y => x * y < N ∧ a ∣ (N - x * y) ∧
      |Real.log (((x * y : ℕ) : ℝ) / u)| < ε)
    by_cases hne : S.Nonempty
    · let y₀ := S.min' hne
      have hy₀_mem := S.min'_mem hne
      have hy₀_p := (Finset.mem_filter.mp hy₀_mem).2
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hX_le_x : (X : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.le
      set K : ℕ := ⌊3 * u * ε / ((X : ℝ) * (a : ℝ))⌋₊
      have hcard_le : S.card ≤ (Finset.range (K + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun y => (y - y₀) / a) ?_ ?_
        · intro y hy
          have hy_p := (Finset.mem_filter.mp hy).2
          have hy_ge : y₀ ≤ y := S.min'_le y hy
          have hxy₀1 : 1 ≤ x * y₀ := by
            have hy₀I := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy₀_mem).1).1
            exact Nat.mul_pos (by omega) (by omega)
          have hxy1 : 1 ≤ x * y := by
            have hyI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1
            exact Nat.mul_pos (by omega) (by omega)
          have hb0 := hlog_bounds (x * y₀) hxy₀1 hy₀_p.2.2
          have hb1 := hlog_bounds (x * y) hxy1 hy_p.2.2
          have hdiffR : (x : ℝ) * ((y - y₀ : ℕ) : ℝ) ≤ 3 * u * ε := by
            rw [Nat.cast_sub hy_ge]
            have h1 : ((x * y : ℕ) : ℝ) = (x : ℝ) * (y : ℝ) := Nat.cast_mul x y
            have h2 : ((x * y₀ : ℕ) : ℝ) = (x : ℝ) * (y₀ : ℝ) := Nat.cast_mul x y₀
            nlinarith
          have hqR : (((y - y₀) / a : ℕ) : ℝ) ≤ 3 * u * ε / ((X : ℝ) * (a : ℝ)) := by
            have h1 : (((y - y₀) / a : ℕ) : ℝ) ≤ ((y - y₀ : ℕ) : ℝ) / (a : ℝ) := Nat.cast_div_le
            have h2 : ((y - y₀ : ℕ) : ℝ) ≤ 3 * u * ε / (X : ℝ) := by
              rw [le_div_iff₀ hXpos]
              have hnn : 0 ≤ ((y - y₀ : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
            calc (((y - y₀) / a : ℕ) : ℝ) ≤ ((y - y₀ : ℕ) : ℝ) / (a : ℝ) := h1
              _ ≤ (3 * u * ε / (X : ℝ)) / (a : ℝ) := div_le_div_of_nonneg_right h2 ha0.le
              _ = 3 * u * ε / ((X : ℝ) * (a : ℝ)) := div_div _ _ _
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqR))
        · intro y₁ hy₁ y₂ hy₂ heq
          have hy₁_p := (Finset.mem_filter.mp hy₁).2
          have hy₂_p := (Finset.mem_filter.mp hy₂).2
          have hy₁_ge : y₀ ≤ y₁ := S.min'_le y₁ hy₁
          have hy₂_ge : y₀ ≤ y₂ := S.min'_le y₂ hy₂
          have hdvd_fn : ∀ y, y₀ ≤ y → x * y < N → a ∣ (N - x * y) → a ∣ (y - y₀) := by
            intro y hle hlt hdvd
            have hadd : N - x * y₀ = (N - x * y) + x * (y - y₀) := by
              rw [Nat.mul_sub_left_distrib]
              have : x * y₀ ≤ x * y := Nat.mul_le_mul_left x hle
              omega
            have hdmul : a ∣ x * (y - y₀) := by
              have hsub : x * (y - y₀) = (N - x * y₀) - (N - x * y) := by omega
              rw [hsub]
              exact Nat.dvd_sub hy₀_p.2.1 hdvd
            exact (hcop.symm).dvd_of_dvd_mul_left hdmul
          have hd1 : a ∣ (y₁ - y₀) := hdvd_fn y₁ hy₁_ge hy₁_p.1 hy₁_p.2.1
          have hd2 : a ∣ (y₂ - y₀) := hdvd_fn y₂ hy₂_ge hy₂_p.1 hy₂_p.2.1
          have hsub_eq : y₁ - y₀ = y₂ - y₀ := by
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          omega
      rw [Finset.card_range] at hcard_le
      have hcardR : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
      have hK_le : (K : ℝ) ≤ 3 * u * ε / ((X : ℝ) * (a : ℝ)) := Nat.floor_le (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Split into M₁ ≤ M₂ (fix m) and M₂ < M₁ (fix n)
  rcases le_or_gt M₁ M₂ with h12 | h21
  · have hM₁_sqrt : (M₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : M₁ * M₁ ≤ N := (Nat.mul_le_mul_left M₁ h12).trans hMN
      have : ((M₁ * M₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
      push_cast at this; linarith
    have hcard_eq : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        ∑ m ∈ (Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a),
          (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => m * n < N ∧ a ∣ (N - m * n) ∧
            |Real.log (((m * n : ℕ) : ℝ) / u)| < ε)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show _ ≤ _ by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hc : Nat.Coprime m a
        · rw [ite_eq_left hc]
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [ite_eq_right hc]
          refine le_of_eq (Finset.sum_eq_zero fun n _ => ?_)
          rw [ite_eq_right (fun h => hc h.1)])
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
    have hfilt_card : (((Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a)).card : ℝ) ≤ (M₁ : ℝ) := by
      have h1 : ((Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a)).card ≤
          (Finset.Ioc M₁ (2 * M₁)).card := Finset.card_filter_le _ _
      rw [Nat.card_Ioc, show 2 * M₁ - M₁ = M₁ by omega] at h1
      exact_mod_cast h1
    calc _ ≤ ∑ m ∈ (Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a),
            (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) :=
          hcard_eq.trans (Finset.sum_le_sum fun m hm =>
            hslice M₁ M₂ hM₁ m (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
              (Finset.mem_filter.mp hm).2)
      _ = (((Finset.Ioc M₁ (2 * M₁)).filter (fun m => Nat.Coprime m a)).card : ℝ) *
            (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₁ : ℝ) * (3 * u * ε / ((M₁ : ℝ) * (a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hfilt_card (by positivity)
      _ = 3 * u * ε / (a : ℝ) + (M₁ : ℝ) := by field_simp [hM₁_pos.ne', ha0.ne']
      _ ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by linarith
  · have hM₂_sqrt : (M₂ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      have hsq : M₂ * M₂ ≤ N := (Nat.mul_le_mul_right M₂ h21.le).trans hMN
      have : ((M₂ * M₂ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
      push_cast at this; linarith
    have hcard_eq : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / u)| < ε)).card : ℝ) ≤
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a),
          (((Finset.Ioc M₁ (2 * M₁)).filter (fun m => n * m < N ∧ a ∣ (N - n * m) ∧
            |Real.log (((n * m : ℕ) : ℝ) / u)| < ε)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show _ ≤ _ by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hc : Nat.Coprime n a
        · rw [ite_eq_left hc]
          refine Finset.sum_le_sum fun m _ => ?_
          have hcomm : m * n = n * m := Nat.mul_comm m n
          rw [hcomm]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [ite_eq_right hc]
          refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
          rw [ite_eq_right (fun h => hc h.2.1)])
    have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
    have hfilt_card : (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a)).card : ℝ) ≤ (M₂ : ℝ) := by
      have h1 : ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a)).card ≤
          (Finset.Ioc M₂ (2 * M₂)).card := Finset.card_filter_le _ _
      rw [Nat.card_Ioc, show 2 * M₂ - M₂ = M₂ by omega] at h1
      exact_mod_cast h1
    calc _ ≤ ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a),
            (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) :=
          hcard_eq.trans (Finset.sum_le_sum fun n hn =>
            hslice M₂ M₁ hM₂ n (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
              (Finset.mem_filter.mp hn).2)
      _ = (((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n a)).card : ℝ) *
            (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M₂ : ℝ) * (3 * u * ε / ((M₂ : ℝ) * (a : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hfilt_card (by positivity)
      _ = 3 * u * ε / (a : ℝ) + (M₂ : ℝ) := by field_simp [hM₂_pos.ne', ha0.ne']
      _ ≤ 3 * u * ε / (a : ℝ) + Real.sqrt (N : ℝ) := by linarith

/-! ### Section 4: Per-multiplier Perron truncation error & Proposition 10.3(ii) -/

set_option maxHeartbeats 1200000 in
/-- Per-multiplier Perron truncation error combining the divisor-moment far bound with the
coprime-residue near-endpoint bound. -/
private theorem perron_error_per_a_le {N k M₁ M₂ : ℕ} {lam : ℕ → ℝ} {C T K_int : ℝ}
    {α₀ β c : ℕ → ℂ} {s : ℕ → ℝ} {u₁ u₂ : ℕ → ℕ}
    (hN : 16 ≤ N) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hMN : M₁ * M₂ ≤ N)
    (hT4 : 4 ≤ T)
    (hVpos : 0 < KcThm16.Vmass N k lam)
    (hinvV : (KcThm16.Vmass N k lam)⁻¹ ≤ (30 : ℝ) ^ k)
    (hsum_inv : ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), (1 : ℝ) / (a : ℝ) =
      KcThm16.Vmass N k lam)
    (hα : ∀ m, ‖α₀ m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ (Real.log (N : ℝ)) ^ C)
    (hc : ∀ q, ‖c q‖ ≤ 1) (hs : ∀ a, |s a| ≤ 1)
    (hu : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), 1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N)
    (hcop_α : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), ∀ m, α₀ m ≠ 0 → Nat.Coprime m a)
    (hcop_β : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), ∀ n, β n ≠ 0 → Nat.Coprime n a)
    (hKint : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
      ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤ K_int)
    (hKint0 : 0 ≤ K_int) :
    let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
    let Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
      KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
        ((v : ℝ) : ℂ) ^ (I * (t : ℂ))
    ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0‖ ≤
      (Real.log (N : ℝ)) ^ C *
        (6 * (K_int + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2) +
          2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) +
          8 * (30 : ℝ) ^ k * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 * T ^ (-(1 : ℝ) / 2)) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hFam_def
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (I * (t : ℂ)) with hIy_def
  set L : ℝ := Real.log (N : ℝ) with hL_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ L := by
    have h16 : Real.exp 1 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hNpos).mpr h16
  have hL0 : 0 < L := by linarith
  have hLC0 : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le C
  have hT0 : 0 < T := by linarith
  set ε : ℝ := T ^ (-(1 : ℝ) / 2) with hε_def
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hT0 _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hε_def, ← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hT4 (by norm_num)
  set Δ : ℕ → ℕ → ℝ := fun a v =>
    ‖Iy a v - (if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0)‖ with hΔ_def
  let nearP : ℕ → ℕ → Prop := fun a v =>
    |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| < ε ∨
    |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| < ε
  -- Pointwise bounds on Δ
  have hΔ_any : ∀ a ∈ Fam, ∀ v : ℕ, 1 ≤ v → Δ a v ≤ K_int + 1 := by
    intro a ha v hv
    have hIy : ‖Iy a v‖ ≤ K_int := by
      have h1 : ‖Iy a v‖ ≤ ∫ t in (-T)..T,
          ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
            ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have h2 : (fun t : ℝ => ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
            ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖) =
          fun t : ℝ => ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ := by
        ext t; rw [norm_mul, Complex.ofReal_natCast, norm_cpow_It (by omega) t, mul_one]
      rw [h2] at h1
      exact h1.trans (hKint a ha)
    have hind : ‖(if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have hΔ_far : ∀ a ∈ Fam, ∀ v : ℕ, 1 ≤ v → ¬ nearP a v → Δ a v ≤ ε := by
    intro a ha v hv hnot
    obtain ⟨hu1, hu12, _⟩ := hu a ha
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
      linarith
    have hnot1 : ε ≤ |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| :=
      not_lt.mp fun h => hnot (Or.inl h)
    have hnot2 : ε ≤ |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| :=
      not_lt.mp fun h => hnot (Or.inr h)
    have hP := KcThm16Perron.perron_truncated_indicator hαp hαβ hvpos
      natCast_half_ne natCast_add_half_ne hT0
    have hiff : ((u₁ a : ℝ) - 1 / 2 < (v : ℝ) ∧ (v : ℝ) < (u₂ a : ℝ) + 1 / 2) ↔
        (u₁ a ≤ v ∧ v ≤ u₂ a) := by
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hc; have : (v : ℝ) + 1 ≤ u₁ a := by exact_mod_cast (show v + 1 ≤ u₁ a by omega)
          linarith
        · by_contra hc; have : (u₂ a : ℝ) + 1 ≤ v := by exact_mod_cast (show u₂ a + 1 ≤ v by omega)
          linarith
      · rintro ⟨h1, h2⟩
        have e1 : (u₁ a : ℝ) ≤ v := by exact_mod_cast h1
        have e2 : (v : ℝ) ≤ u₂ a := by exact_mod_cast h2
        constructor <;> linarith
    have hind : (if (u₁ a : ℝ) - 1 / 2 < (v : ℝ) ∧ (v : ℝ) < (u₂ a : ℝ) + 1 / 2 then (1 : ℂ) else 0) =
        (if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0) := by simp only [hiff]
    rw [hind] at hP
    have hTε : T * ε = ε⁻¹ := by
      calc T * ε = T ^ (1 : ℝ) * T ^ (-(1 : ℝ) / 2) := by rw [hε_def, Real.rpow_one]
        _ = T ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (-(-(1 : ℝ) / 2)) := by norm_num
        _ = ε⁻¹ := by rw [hε_def, Real.rpow_neg hT0.le]
    have hb1 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))|) ≤ ε / Real.pi := by
      calc _ ≤ 1 / (Real.pi * T * ε) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hnot1 (by positivity))
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have hb2 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))|) ≤ ε / Real.pi := by
      calc _ ≤ 1 / (Real.pi * T * ε) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hnot2 (by positivity))
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have h2pi : 2 * (ε / Real.pi) ≤ ε := by
      rw [show 2 * (ε / Real.pi) = ε * (2 / Real.pi) by ring]
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      nlinarith
    exact hP.trans (by linarith)
  -- Triangle inequality over (m, n, a) splitting into Near and Far
  set Pbox := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
    (fun p => p.1 * p.2 < N ∧ α₀ p.1 ≠ 0 ∧ β p.2 ≠ 0)
  have hnorm_split :
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0‖ ≤
      L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
        ((∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2)) +
         (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2))) := by
    have hVnorm : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ = (KcThm16.Vmass N k lam)⁻¹ := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hVpos.le]
    have hprod_eq : ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (if m * n < N then
          α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a) *
                (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
        else 0) =
      ∑ p ∈ Pbox,
        α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
          ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
            ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) *
              (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_product']
      rw [show (∑ p ∈ Pbox,
        α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
          ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
            ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) *
              (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))) =
        ∑ p ∈ (Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂)),
          if p.1 * p.2 < N ∧ α₀ p.1 ≠ 0 ∧ β p.2 ≠ 0 then
            α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
              ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
                ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) *
                  (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))
          else 0 from Finset.sum_filter _ _]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 * p.2 < N
      · by_cases hα0 : α₀ p.1 = 0
        · simp [hlt, hα0]
        · by_cases hβ0 : β p.2 = 0
          · simp [hlt, hβ0]
          · simp [hlt, hα0, hβ0]
      · simp [hlt]
    rw [hprod_eq]
    calc ‖∑ p ∈ Pbox, _‖
        ≤ ∑ p ∈ Pbox, ‖α₀ p.1 * β p.2 * (1 / (KcThm16.Vmass N k lam : ℂ)) *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
              ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ Pbox, L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_mul, norm_mul, hVnorm]
          have hcoef : ‖α₀ p.1‖ * ‖β p.2‖ ≤ L ^ C := by
            have := hα p.1; have := hβ p.2; nlinarith [norm_nonneg (β p.2)]
          have hinner : ‖∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)),
              ((s a : ℝ) : ℂ) * c ((N - p.1 * p.2) / a) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
              ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hsc : |s a| * ‖c ((N - p.1 * p.2) / a)‖ ≤ 1 := by
              calc |s a| * ‖c ((N - p.1 * p.2) / a)‖ ≤ 1 * 1 :=
                    mul_le_mul (hs a) (hc _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_of_le_one_left (norm_nonneg _) hsc
          have h1 : ‖α₀ p.1‖ * ‖β p.2‖ * (KcThm16.Vmass N k lam)⁻¹ ≤
              L ^ C * (KcThm16.Vmass N k lam)⁻¹ :=
            mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hVpos.le)
          exact mul_le_mul h1 hinner (norm_nonneg _) (by positivity)
      _ = L ^ C * (KcThm16.Vmass N k lam)⁻¹ *
            ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2)), Δ a (p.1 * p.2) := by
          rw [← Finset.mul_sum]
      _ = _ := by
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hsp := (Finset.sum_filter_add_sum_filter_not
            (Fam.filter (fun a => a ∣ (N - p.1 * p.2))) (fun a => nearP a (p.1 * p.2))
            (fun a => Δ a (p.1 * p.2))).symm
          have h1 : (Fam.filter (fun a => a ∣ (N - p.1 * p.2))).filter (fun a => nearP a (p.1 * p.2)) =
              Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) := by
            ext a; simp only [Finset.mem_filter]; tauto
          have h2 : (Fam.filter (fun a => a ∣ (N - p.1 * p.2))).filter (fun a => ¬ nearP a (p.1 * p.2)) =
              Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)) := by
            ext a; simp only [Finset.mem_filter]; tauto
          rw [h1, h2] at hsp
          exact hsp
  -- Bound 1: Near sum via near_coprime_pairs_le
  have hNear_le : (KcThm16.Vmass N k lam)⁻¹ *
      (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
        Δ a (p.1 * p.2)) ≤
      6 * (K_int + 1) * (N : ℝ) * ε +
        2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) := by
    have hstep1 : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
          Δ a (p.1 * p.2) ≤
        (K_int + 1) * ∑ a ∈ Fam,
          ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) := by
      have h1 : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            Δ a (p.1 * p.2) ≤
          ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)),
            (K_int + 1) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a ha => ?_
        have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hp1 : 1 ≤ p.1 * p.2 :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hpr.1).1; omega)
            (by have := (Finset.mem_Ioc.mp hpr.2).1; omega)
        exact hΔ_any a (Finset.mem_filter.mp ha).1 (p.1 * p.2) hp1
      refine h1.trans ?_
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_filter]
      have hsub : Pbox.filter (fun p => a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) ⊆
          ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) := by
        intro p hp
        obtain ⟨hpP, hdvd, hnr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hlt, hα0, hβ0⟩ := Finset.mem_filter.mp hpP
        exact Finset.mem_filter.mpr ⟨hpr, hcop_α a ha p.1 hα0, hcop_β a ha p.2 hβ0, hlt, hdvd, hnr⟩
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) (by linarith)
    have hper_a : ∀ a ∈ Fam,
        ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤
          6 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) + 2 * Real.sqrt (N : ℝ) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      obtain ⟨hu1, hu12, hu2⟩ := hu a ha
      have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
        linarith
      have hβp : 0 < (u₂ a : ℝ) + 1 / 2 := by positivity
      have hαN : (u₁ a : ℝ) - 1 / 2 ≤ (N : ℝ) := by
        have : (u₁ a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₁ a ≤ N by omega)
        linarith
      have hβN : (u₂ a : ℝ) + 1 / 2 ≤ (N : ℝ) := by
        have : ((u₂ a + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ a + 1 ≤ N by omega)
        push_cast at this; linarith
      set S₁ := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / ((u₁ a : ℝ) - 1 / 2))| < ε)
      set S₂ := ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
        (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
          a ∣ (N - p.1 * p.2) ∧ |Real.log (((p.1 * p.2 : ℕ) : ℝ) / ((u₂ a : ℝ) + 1 / 2))| < ε)
      have hunion : ((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2)) ⊆ S₁ ∪ S₂ := by
        intro p hp
        obtain ⟨hpr, h1, h2, h3, h4, h5 | h5⟩ := Finset.mem_filter.mp hp
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, h1, h2, h3, h4, h5⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, h1, h2, h3, h4, h5⟩)
      have hc1 := near_coprime_pairs_le (N := N) (M₁ := M₁) (M₂ := M₂) (a := a)
        ha1 hM₁ hM₂ hMN hαp hε0 hε_le
      have hc2 := near_coprime_pairs_le (N := N) (M₁ := M₁) (M₂ := M₂) (a := a)
        ha1 hM₁ hM₂ hMN hβp hε0 hε_le
      have hcard_u : ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
          (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
            a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le S₁ S₂)
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have h31 : 3 * ((u₁ a : ℝ) - 1 / 2) * ε / (a : ℝ) ≤ 3 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) ha_pos.le
      have h32 : 3 * ((u₂ a : ℝ) + 1 / 2) * ε / (a : ℝ) ≤ 3 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) ha_pos.le
      linarith
    have hsum_a : ∑ a ∈ Fam,
          ((((Finset.Ioc M₁ (2 * M₁)) ×ˢ (Finset.Ioc M₂ (2 * M₂))).filter
            (fun p => Nat.Coprime p.1 a ∧ Nat.Coprime p.2 a ∧ p.1 * p.2 < N ∧
              a ∣ (N - p.1 * p.2) ∧ nearP a (p.1 * p.2))).card : ℝ) ≤
        6 * (N : ℝ) * ε * KcThm16.Vmass N k lam + 2 * (Fam.card : ℝ) * Real.sqrt (N : ℝ) := by
      calc _ ≤ ∑ a ∈ Fam, (6 * (N : ℝ) * ε * ((1 : ℝ) / (a : ℝ)) + 2 * Real.sqrt (N : ℝ)) :=
            Finset.sum_le_sum hper_a
        _ = 6 * (N : ℝ) * ε * (∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)) +
              (Fam.card : ℝ) * (2 * Real.sqrt (N : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hsum_inv]; ring
    calc (KcThm16.Vmass N k lam)⁻¹ * _
        ≤ (KcThm16.Vmass N k lam)⁻¹ *
            ((K_int + 1) * (6 * (N : ℝ) * ε * KcThm16.Vmass N k lam +
              2 * (Fam.card : ℝ) * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hstep1.trans (mul_le_mul_of_nonneg_left hsum_a (by linarith)))
            (inv_nonneg.mpr hVpos.le)
      _ = 6 * (K_int + 1) * (N : ℝ) * ε +
            (KcThm16.Vmass N k lam)⁻¹ * (2 * (K_int + 1) * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) := by
          field_simp [hVpos.ne']
      _ ≤ 6 * (K_int + 1) * (N : ℝ) * ε +
            (30 : ℝ) ^ k * (2 * (K_int + 1) * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) := by
          gcongr
      _ = _ := by ring
  -- Bound 2: Far sum via divisor moments
  have hFar_le : (KcThm16.Vmass N k lam)⁻¹ *
      (∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
        Δ a (p.1 * p.2)) ≤
      8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε := by
    have hmaps : ∀ p ∈ Pbox, p.1 * p.2 ∈ Finset.Icc 1 (N - 1) := by
      intro p hp
      obtain ⟨hpr, hlt, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpr
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
        (by have := (Finset.mem_Ioc.mp hn).1; omega), by omega⟩
    have hfib : ∑ p ∈ Pbox, ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)),
          Δ a (p.1 * p.2) ≤
        (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) * ε := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvI := Finset.mem_Icc.mp hv
      have hcard_fib : ((Pbox.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ) := by
        have hinj : (Pbox.filter (fun p => p.1 * p.2 = v)).card ≤ v.divisors.card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ hf
            have hm1 := (Finset.mem_filter.mp hp₁).2
            have hm2 := (Finset.mem_filter.mp hp₂).2
            have hp1pos : 0 < p₁.1 := by
              rcases Nat.eq_zero_or_pos p₁.1 with h0 | h0
              · rw [h0, zero_mul] at hm1; omega
              · exact h0
            exact Prod.ext hf (Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hm1, ← hm2, hf]))
        exact_mod_cast hinj
      have hpt : ∀ p ∈ Pbox.filter (fun p => p.1 * p.2 = v),
          ∑ a ∈ Fam.filter (fun a => a ∣ (N - p.1 * p.2) ∧ ¬ nearP a (p.1 * p.2)), Δ a (p.1 * p.2) ≤
            ((N - v).divisors.card : ℝ) * ε := by
        intro p hp
        have hmul : p.1 * p.2 = v := (Finset.mem_filter.mp hp).2
        rw [hmul]
        have hsub : Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v) ⊆ (N - v).divisors := fun a ha =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2.1, by omega⟩
        calc ∑ a ∈ Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v), Δ a v
            ≤ ∑ _a ∈ Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v), ε :=
              Finset.sum_le_sum fun a ha =>
                hΔ_far a (Finset.mem_filter.mp ha).1 v hvI.1 (Finset.mem_filter.mp ha).2.2
          _ = ((Fam.filter (fun a => a ∣ (N - v) ∧ ¬ nearP a v)).card : ℝ) * ε := by simp
          _ ≤ ((N - v).divisors.card : ℝ) * ε :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hε0.le
      calc ∑ p ∈ Pbox.filter (fun p => p.1 * p.2 = v), _
          ≤ ∑ _p ∈ Pbox.filter (fun p => p.1 * p.2 = v), ((N - v).divisors.card : ℝ) * ε :=
            Finset.sum_le_sum hpt
        _ = ((Pbox.filter (fun p => p.1 * p.2 = v)).card : ℝ) * (((N - v).divisors.card : ℝ) * ε) := by simp
        _ ≤ (v.divisors.card : ℝ) * (((N - v).divisors.card : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hcard_fib (by positivity)
        _ = _ := by ring
    have hbij_symm : ∑ v ∈ Finset.Icc 1 (N - 1), ((N - v).divisors.card : ℝ) ^ 2 =
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun v _ => N - v) ?_ ?_ ?_ ?_
      · intro v hv; have := Finset.mem_Icc.mp hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have := Finset.mem_Icc.mp hv₁; have := Finset.mem_Icc.mp hv₂; omega
      · intro v hv; have := Finset.mem_Icc.mp hv
        exact ⟨N - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hamgm : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
      have h2 := Finset.sum_le_sum (s := Finset.Icc 1 (N - 1)) fun v _ =>
        show (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
          ((v.divisors.card : ℝ) ^ 2 + ((N - v).divisors.card : ℝ) ^ 2) / 2 by
          nlinarith [sq_nonneg ((v.divisors.card : ℝ) - ((N - v).divisors.card : ℝ))]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hbij_symm] at h2
      linarith
    have htau2_bd : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 ≤ 8 * (N : ℝ) * L ^ 3 := by
      calc ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2
          ≤ ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
              fun _ _ _ => sq_nonneg _
        _ ≤ (N : ℝ) * (1 + L) ^ 3 := sum_divisors_sq_le N (by omega)
        _ ≤ (N : ℝ) * (2 * L) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1 + L ≤ 2 * L) 3)
              hNpos.le
        _ = 8 * (N : ℝ) * L ^ 3 := by ring
    calc (KcThm16.Vmass N k lam)⁻¹ * _
        ≤ (30 : ℝ) ^ k * ((8 * (N : ℝ) * L ^ 3) * ε) :=
          mul_le_mul hinvV (hfib.trans (mul_le_mul_of_nonneg_right (hamgm.trans htau2_bd) hε0.le))
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε := by ring
  refine hnorm_split.trans ?_
  rw [mul_assoc, mul_add]
  calc L ^ C * ((KcThm16.Vmass N k lam)⁻¹ * _ + (KcThm16.Vmass N k lam)⁻¹ * _)
      ≤ L ^ C * ((6 * (K_int + 1) * (N : ℝ) * ε +
            2 * (K_int + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ)) +
            8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hNear_le hFar_le) hLC0
    _ = _ := by rw [hε_def]

set_option maxHeartbeats 1600000 in
/-- **Proposition 10.3(ii) with signed multiplier weights `s` (`|s a| ≤ 1`) and per-multiplier
intervals `[u₁ a, u₂ a] ⊂ [1, N - 1]`**, with the exact sharp error factor
`L ^ (-E / 2) * (varsigma N c + L ^ (-1)) * log L`. -/
theorem prop103_ii_per_a_interval (hGRH : KcThm16.GRHHyp)
    (θ₂ ζ ϱ ι δ C E γ₀ : ℝ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (k : ℕ) (hk : 1 ≤ k)
    (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        let L := Real.log (N : ℝ)
        let z := Real.exp (L ^ ζ)
        ∀ (lam : ℕ → ℝ), KcThm16.Family N k lam B₀' θ₂ →
        ∀ (M₁ M₂ : ℕ), KcThm16.Ranges103 N δ γ₀ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
        ∀ (β : ℕ → ℂ),
          (∀ n, β n ≠ 0 → M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)) →
          (∀ n, ‖β n‖ ≤ L ^ C) →
        ∀ (s : ℕ → ℝ), (∀ a, |s a| ≤ 1) →
        ∀ (u₁ u₂ : ℕ → ℕ), (∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
            1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N) →
        ∀ (c : ℕ → ℂ), (∀ q, ‖c q‖ ≤ 1) →
          let α₀ : ℕ → ℂ := fun m =>
            if M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) then
              ((ArithmeticFunction.moebius m : ℤ) : ℂ)
            else 0
          let Λsum := ∑ i : Fin k, lam ((i : ℕ) + 1)
          ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
              α₀ m * β n * GextInt N k lam s u₁ u₂ c (m * n)‖ ≤
            K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
              (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, _, hK₁, N₁, hN₁16, h103i⟩ :=
    prop103_i_complex θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  set B₀' : ℝ := max B₀ (6 * (A₁ + 4)) with hB₀'def
  have hB₀'2 : 2 ≤ B₀' := le_trans hB₀2 (le_max_left _ _)
  obtain ⟨N_P, hP_thm⟩ := hypP_of_grh hGRH A₀ A₁ θ₂ hA₀ hA₁ hθ₂'
  set Z : ℝ := E + 2 * C + 20 with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; linarith
  have hM_ev := GoldbachCor110.small_twists_full hδ hδ' hA₀ hA₁ hZpos (hθ₂.trans hθ₂ζ) hζ1
  obtain ⟨N_M, hM_thm⟩ := eventually_atTop.mp hM_ev
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ N : ℕ in atTop,
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      2 * (Real.log (N : ℝ)) ^ θ₂ < (Real.log (N : ℝ)) ^ ζ ∧
      2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
        Real.exp (3 * (Real.log (N : ℝ)) ^ θ₂) * (Real.log (N : ℝ)) ^ C * Real.sqrt (N : ℝ) ≤
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-E / 2 - 1) := by
    have hθζ_ev : ∀ᶠ N : ℕ in atTop, 2 * (Real.log (N : ℝ)) ^ θ₂ < (Real.log (N : ℝ)) ^ ζ := by
      have ht := ((tendsto_rpow_atTop (sub_pos.mpr hθ₂ζ)).comp hL_tend).eventually_gt_atTop (2 : ℝ)
      filter_upwards [hL_tend.eventually_gt_atTop 1, ht] with N hL1 hgt
      have hL0 : 0 < Real.log (N : ℝ) := by linarith
      have hmul := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hL0 θ₂)
      dsimp only [Function.comp] at hmul
      rwa [← Real.rpow_add hL0, sub_add_cancel] at hmul
    have hsqrt_ev : ∀ᶠ N : ℕ in atTop,
        2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
          Real.exp (3 * (Real.log (N : ℝ)) ^ θ₂) * (Real.log (N : ℝ)) ^ C * Real.sqrt (N : ℝ) ≤
          (N : ℝ) * (Real.log (N : ℝ)) ^ (-E / 2 - 1) := by
      have h1 := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually_ge_atTop (12 : ℝ)
      set K_sq : ℝ := 2 * (2 * Z + 5) * (30 : ℝ) ^ k
      have hKsq : 0 < K_sq := by positivity
      have h2 := (isLittleO_log_rpow_rpow_atTop (C + E / 2 + 2) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 / K_sq by positivity)
      filter_upwards [eventually_ge_atTop 4, hL_tend.eventually_ge_atTop 2, h1,
        tendsto_natCast_atTop_atTop.eventually h2] with N hN hL2 h1' h2'
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have h1'' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      have hexp : Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hLpos _), abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at h2'
      have hLA : K_sq * Real.log (N : ℝ) ^ (C + E / 2 + 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left h2' hKsq.le
        calc _ ≤ K_sq * (1 / K_sq * (N : ℝ) ^ ((1 : ℝ) / 4)) := this
          _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by field_simp [hKsq.ne']
      have hlogL_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hLpos]
      have hNsplit : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) = (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      have hEpos : 0 < Real.log (N : ℝ) ^ (E / 2 + 1) := Real.rpow_pos_of_pos hLpos _
      rw [show -E / 2 - 1 = -(E / 2 + 1) by ring, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
        le_div_iff₀ hEpos]
      have hLpow : Real.log (N : ℝ) * Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ (E / 2 + 1) =
          Real.log (N : ℝ) ^ (C + E / 2 + 2) := by
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      calc 2 * ((2 * Z + 5) * Real.log (Real.log (N : ℝ))) * (30 : ℝ) ^ k *
              Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ C * Real.sqrt (N : ℝ) *
              Real.log (N : ℝ) ^ (E / 2 + 1)
          = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * (Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) ^ C *
                Real.log (N : ℝ) ^ (E / 2 + 1))) * Real.sqrt (N : ℝ) := by dsimp only [K_sq]; ring
        _ ≤ Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ C *
                Real.log (N : ℝ) ^ (E / 2 + 1))) * Real.sqrt (N : ℝ) := by gcongr
        _ = Real.exp (3 * Real.log (N : ℝ) ^ θ₂) *
              (K_sq * Real.log (N : ℝ) ^ (C + E / 2 + 2)) * Real.sqrt (N : ℝ) := by rw [hLpow]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (N : ℝ) := by gcongr
        _ = (N : ℝ) := hNsplit
    filter_upwards [hL_tend.eventually_ge_atTop (Real.exp 20),
      KcThm16Lem25.ev_rpow_ge δ 2 hδ, hθζ_ev, hsqrt_ev] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N_ev, hNev⟩ := eventually_atTop.mp hev_small
  set K : ℝ := max ((2 * Z + 4) * K₁) (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) + 1 with hKdef
  refine ⟨B₀', K, hB₀'2, by positivity, max (max N₁ N_P) (max N_M N_ev),
    le_trans hN₁16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN _hEven L z lam hfam' M₁ M₂ hran β hβs hβ s hs u₁ u₂ hu c hc α₀ Λsum
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : N_P ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : N_M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNe : N_ev ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN₁
  obtain ⟨hLexp20, h2Nδ, h2Lθ_lt, hsqrt_small⟩ := hNev N hNe
  have hL_ge_1296 : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hLexp20
  have hL4 : 4 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hL0).mpr h1
  have hlogL0 : 0 < Real.log L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hΛge1 : 1 ≤ Λsum / Real.log 2 + 3 := by
    have h1 : 0 ≤ Λsum := Finset.sum_nonneg fun i _ =>
      le_trans (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le
        (MinRed.lam_one_le hfam' (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Λsum / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hfam : KcThm16.Family N k lam B₀ θ₂ := family_mono (le_max_left _ _) (by omega) hfam'
  have hlam1_P : 6 * (A₁ + 4) * Real.log L ≤ lam 1 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0.le) hfam'.1
  have hlam1_hi : lam 1 ≤ L ^ θ₂ :=
    le_trans (MinRed.lam_one_le hfam' (by linarith) (by omega) k hk le_rfl) hfam'.2.1
  have hPhyp : KcThm16.HypP N A₀ A₁ (lam 1) := hP_thm N hNP (by omega) (lam 1) hlam1_P hlam1_hi
  -- Family basic bounds
  obtain ⟨ha_props, hcard_Fam, hsum_inv, hV_lo, _⟩ :=
    KcThm16.TypeI.family_basic_bounds hk hB₀'2 hθ₂ hθ₂' (by omega) hLexp20 hfam'
  have hVpos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hV_lo
  have hinvV : (KcThm16.Vmass N k lam)⁻¹ ≤ (30 : ℝ) ^ k := by
    have h1 : (1 / 30 : ℝ) ^ k = ((30 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
    rw [h1] at hV_lo
    exact inv_le_of_inv_le₀ (by positivity) hV_lo
  -- Size of M₁, M₂
  have hM₁2 : 2 ≤ M₁ := by exact_mod_cast le_trans h2Nδ hran.1
  have hM₂2 : 2 ≤ M₂ := by exact_mod_cast le_trans h2Nδ hran.2.1
  have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hran.2.2.2.1
  have hM₁N : M₁ ≤ N := le_trans (Nat.le_mul_of_pos_right M₁ (by omega)) hMN
  -- Coprimality of rough m, n with a ∈ Fam
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam) with hFam_def
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hfam' (by linarith) (by omega) hij
  have ha_pf_lt_z : ∀ a ∈ Fam, ∀ p ∈ a.primeFactors, (p : ℝ) < z := by
    intro a ha p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨f, hf, heq⟩ := (MinRed.inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
    rw [heq] at hdvd
    have hpdvd_ex : ∃ i ∈ (Finset.univ : Finset (Fin k)), p ∣ f i := by
      have hgen : ∀ (s : Finset (Fin k)), p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro h1
          simp only [Finset.prod_empty] at h1
          exact absurd (Nat.dvd_one.mp h1) hpr.ne_one
        | cons x s hx ih =>
          intro h2
          rw [Finset.prod_cons] at h2
          rcases hpr.dvd_mul.mp h2 with hpx | hps
          · exact ⟨x, Finset.mem_cons_self x s, hpx⟩
          · obtain ⟨i, hi, hpi⟩ := ih hps
            exact ⟨i, Finset.mem_cons.mpr (Or.inr hi), hpi⟩
      exact hgen Finset.univ hdvd
    obtain ⟨i, _, hpf⟩ := hpdvd_ex
    have hfi := MinRed.mem_markSet.mp (hf i)
    have hpeq : p = f i := (Nat.prime_dvd_prime_iff_eq hpr hfi.2.1).mp hpf
    rw [hpeq]
    have hlam_i : lam ((i : ℕ) + 1) ≤ L ^ θ₂ :=
      (MinRed.lam_mono hfam' (by linarith) (by omega) ((i : ℕ) + 1) k (by omega) i.isLt le_rfl).trans
        hfam'.2.1
    calc (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := hfi.2.2.2.2
      _ ≤ Real.exp (2 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp (L ^ ζ) := Real.exp_lt_exp.mpr h2Lθ_lt
  have hcop_of_rough : ∀ a ∈ Fam, ∀ x : ℕ, 1 ≤ x → (∀ p ∈ x.primeFactors, z < (p : ℝ)) → Nat.Coprime x a := by
    intro a ha x hx1 hx
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x := dvd_trans hpdvd (Nat.gcd_dvd_left x a)
    have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_right x a)
    have hx0 : x ≠ 0 := by omega
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
    have h1 := hx p (Nat.mem_primeFactors.mpr ⟨hpr, hpx, hx0⟩)
    have h2 := ha_pf_lt_z a ha p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0⟩)
    linarith
  have hcop_α : ∀ a ∈ Fam, ∀ m, α₀ m ≠ 0 → Nat.Coprime m a := by
    intro a ha m hm
    have hcond : M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
      by_contra hnot; exact hm (ite_eq_right hnot)
    exact hcop_of_rough a ha m (by omega) hcond.2.2.2
  have hcop_β : ∀ a ∈ Fam, ∀ n, β n ≠ 0 → Nat.Coprime n a := by
    intro a ha n hn
    have hcond := hβs n hn
    exact hcop_of_rough a ha n (by omega) hcond.2.2.2
  -- Perron height T = L^Z and uniform envelope M(t) = perronEnv L t
  set T : ℝ := L ^ Z with hTdef
  have hT4 : 4 ≤ T := by
    have h1 : L ^ (1 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    rw [Real.rpow_one] at h1; linarith
  have hT0 : 0 < T := by linarith
  have hEnv_int : ∫ t in (-T)..T, perronEnv L t ≤ (2 * Z + 4) * Real.log L := by
    have h1 := integral_perronEnv_le hL4 hT4
    have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
    linarith
  have hKint_per : ∀ a ∈ Fam,
      ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤
        (2 * Z + 4) * Real.log L := by
    intro a ha
    obtain ⟨hu1, hu12, hu2⟩ := hu a ha
    have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
      ((KcThm16Perron.continuous_perronKernel hαp hαβ).norm.intervalIntegrable (μ := volume) (-T) T)
      ((continuous_perronEnv hL0).intervalIntegrable (μ := volume) (-T) T)
      (fun t _ => norm_perronKernel_le_perronEnv (by omega) hu1 hu12 hu2 t)
    exact hmono.trans hEnv_int
  -- Split target sum into Perron main integral minus truncation error
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (I * (t : ℂ)) with hIy_def
  set MainSum : ℂ := ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
    if m * n < N then
      α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
          ((s a : ℝ) : ℂ) * c ((N - m * n) / a) * Iy a (m * n)
    else 0
  set ErrSum : ℂ := ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
    if m * n < N then
      α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
          ((s a : ℝ) : ℂ) * c ((N - m * n) / a) *
            (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))
    else 0
  have hdecomp : ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        α₀ m * β n * GextInt N k lam s u₁ u₂ c (m * n) = MainSum - ErrSum := by
    dsimp only [MainSum, ErrSum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold GextInt
    by_cases hlt : m * n < N
    · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, ← mul_sub, ← Finset.sum_sub_distrib]
      have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - m * n)) =
          Fam.filter (fun a => a ∣ (N - m * n)) := by
        ext a; simp only [Fam, Finset.mem_filter]; tauto
      rw [hfilt, ← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hlt, mul_zero, sub_self]
  -- Swap integral out of MainSum and apply prop103_i_complex at every |t| ≤ T
  let h_t : ℝ → ℕ → ℂ := fun t a =>
    if a ∈ Fam then
      ((s a : ℝ) : ℂ) * KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t /
        ((perronEnv L t : ℝ) : ℂ)
    else 0
  have h_t_norm : ∀ t a, ‖h_t t a‖ ≤ 1 := by
    intro t a
    dsimp only [h_t]
    split_ifs with ha
    · obtain ⟨hu1, hu12, hu2⟩ := hu a ha
      have hEp : 0 < perronEnv L t := perronEnv_pos hL0 t
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hEp.le, div_le_one hEp]
      calc |s a| * ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖
          ≤ 1 * perronEnv L t :=
            mul_le_mul (hs a) (norm_perronKernel_le_perronEnv (by omega) hu1 hu12 hu2 t)
              (norm_nonneg _) zero_le_one
        _ = perronEnv L t := one_mul _
    · rw [norm_zero]; exact zero_le_one
  have hMain_swap : MainSum = ∫ t in (-T)..T, ((perronEnv L t : ℝ) : ℂ) *
      ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
          GextH N k lam (h_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
    have hpt_t : ∀ t : ℝ, ((perronEnv L t : ℝ) : ℂ) *
        (∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
            GextH N k lam (h_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ))) =
        ∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0 := by
      intro t
      have hEpC : ((perronEnv L t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (perronEnv_pos hL0 t).ne'
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      unfold GextH
      by_cases hlt : m * n < N
      · have hpos : (0 : ℤ) < (N : ℤ) - (m : ℤ) * (n : ℤ) := by omega
        have htoNat : ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat = N - m * n := by omega
        rw [ite_eq_left hpos, ite_eq_left hlt, htoNat]
        have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ (N - m * n)) =
            Fam.filter (fun a => a ∣ (N - m * n)) := by
          ext a; simp only [Fam, Finset.mem_filter]; tauto
        rw [hfilt]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have haFam : a ∈ Fam := (Finset.mem_filter.mp ha).1
        dsimp only [h_t]
        rw [ite_eq_left haFam, Complex.ofReal_natCast, Nat.cast_mul,
          Complex.natCast_mul_natCast_cpow]
        field_simp [hEpC]
      · have hnpos : ¬ (0 : ℤ) < (N : ℤ) - (m : ℤ) * (n : ℤ) := by omega
        rw [ite_eq_right hnpos, ite_eq_right hlt, mul_zero, mul_zero]
    simp_rw [hpt_t]
    have hint_a : ∀ a ∈ Fam, ∀ y : ℕ, 1 ≤ y → IntervalIntegrable
        (fun t : ℝ => KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
          ((y : ℝ) : ℂ) ^ (I * (t : ℂ))) volume (-T) T := by
      intro a ha y hy
      obtain ⟨hu1, hu12, _⟩ := hu a ha
      have hαp : 0 < (u₁ a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast hu1
        linarith
      have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
        have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast hu12
        linarith
      apply Continuous.intervalIntegrable
      simp only [Complex.ofReal_natCast]
      exact (KcThm16Perron.continuous_perronKernel hαp hαβ).mul (cont_cpow_nat y hy)
    have hint_mn : ∀ m ∈ Finset.Ioc M₁ (2 * M₁), ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
        IntervalIntegrable (fun t : ℝ =>
          if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0) volume (-T) T := by
      intro m hm n hn
      by_cases hlt : m * n < N
      · simp only [ite_eq_left hlt]
        have hmn1 : 1 ≤ m * n :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
            (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have := IntervalIntegrable.sum (μ := volume) (a := -T) (b := T)
          (Fam.filter (fun a => a ∣ (N - m * n)))
          (f := fun a t => (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
              ((s a : ℝ) : ℂ) * c ((N - m * n) / a)) *
            (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
              (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))))
          (fun a ha => (hint_a a (Finset.mem_filter.mp ha).1 (m * n) hmn1).const_mul _)
        convert this using 1; ext t; simp [Finset.sum_apply]
      · simp only [ite_eq_right hlt]; exact intervalIntegrable_const
    rw [intervalIntegral.integral_finsetSum]
    · dsimp only [MainSum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum (fun n hn => hint_mn m hm n hn)]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hlt : m * n < N
      · simp only [ite_eq_left hlt]
        have hmn1 : 1 ≤ m * n :=
          Nat.mul_pos (by have := (Finset.mem_Ioc.mp hm).1; omega)
            (by have := (Finset.mem_Ioc.mp hn).1; omega)
        rw [intervalIntegral.integral_finsetSum (fun a ha =>
          (hint_a a (Finset.mem_filter.mp ha).1 (m * n) hmn1).const_mul _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [intervalIntegral.integral_const_mul]; dsimp only [Iy]; ring
      · simp only [ite_eq_right hlt, intervalIntegral.integral_zero]
    · intro m hm
      have := IntervalIntegrable.sum (μ := volume) (a := -T) (b := T)
        (Finset.Ioc M₂ (2 * M₂))
        (f := fun n t => if m * n < N then
            ∑ a ∈ Fam.filter (fun a => a ∣ (N - m * n)),
              (α₀ m * β n * (1 / (KcThm16.Vmass N k lam : ℂ)) *
                ((s a : ℝ) : ℂ) * c ((N - m * n) / a)) *
                (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
                  (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))
          else 0)
        (fun n hn => hint_mn m hm n hn)
      convert this using 1; ext t; simp [Finset.sum_apply]
  -- Bound the twisted inner sum for every |t| ≤ T via prop103_i_complex
  set B_main : ℝ := K₁ * (Λsum / Real.log 2 + 3) * (N : ℝ) *
    L ^ (-E / 2) * KcThm16.varsigma N c with hBmaindef
  have hBmain0 : 0 ≤ B_main := by rw [hBmaindef]; positivity
  have htwist_bd : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (α₀ m * (m : ℂ) ^ (I * (t : ℂ))) * (β n * (n : ℂ) ^ (I * (t : ℂ))) *
            GextH N k lam (h_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤ B_main := by
    intro t ht
    set α_t : ℕ → ℂ := fun m => α₀ m * (m : ℂ) ^ (I * (t : ℂ)) with hαtdef
    set β_t : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (I * (t : ℂ)) with hβtdef
    have hLC1 : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    have hco : KcThm16.CoeffsRough N C ζ M₁ (2 * M₁) M₂ (2 * M₂) α_t β_t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only [α_t, α₀]
        split_ifs with hcond
        · rw [norm_mul, norm_cpow_It (by omega) t, mul_one, Complex.norm_intCast]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hLC1
        · rw [zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
      · intro n
        dsimp only [β_t]
        by_cases hn0 : n = 0
        · subst hn0
          have hβ0 : β 0 = 0 := by by_contra hne; have := (hβs 0 hne).1; omega
          rw [hβ0, zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
        · rw [norm_mul, norm_cpow_It (Nat.pos_of_ne_zero hn0) t, mul_one]
          exact hβ n
      · intro m hnot
        dsimp only [α_t, α₀]
        have hnot' : ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
          rintro ⟨h1, h2, hcop, hrough⟩
          exact hnot ⟨h1, h2, (rough_iff (by omega)).mpr hrough, hcop⟩
        rw [ite_eq_right hnot', zero_mul]
      · intro n hnot
        dsimp only [β_t]
        have hβ0 : β n = 0 := by
          by_contra hne
          obtain ⟨h1, h2, hcop, hrough⟩ := hβs n hne
          exact hnot ⟨h1, h2, (rough_iff (by omega)).mpr hrough, hcop⟩
        rw [hβ0, zero_mul]
    have hαt_eq : α_t = GoldbachPowers113.roughMobiusCoeff N M₁ M₁ (2 * M₁) z 0 t := by
      ext m
      dsimp only [α_t, α₀]
      unfold GoldbachPowers113.roughMobiusCoeff
      split_ifs with hcond
      · simp only [Complex.ofReal_zero, Complex.cpow_zero, one_mul, neg_zero, zero_add]
        congr 1; congr 1; ring
      · rw [zero_mul]
    have hMcond : GoldbachCor110.CondMFull N A₀ A₁ M₁ α_t := by
      rw [hαt_eq]
      exact hM_thm N hNM M₁ M₁ (2 * M₁) hran.1 (by exact_mod_cast hM₁N) le_rfl le_rfl
        t 0 ht le_rfl zero_le_one
    exact h103i N hN₁ lam hfam M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) hran α_t β_t hco hMcond hPhyp
      (h_t t) (h_t_norm t) c hc
  -- Bound the main Perron integral
  have hmain_bd : ‖MainSum‖ ≤ (2 * Z + 4) * Real.log L * B_main := by
    rw [hMain_swap]
    calc ‖∫ t in (-T)..T, ((perronEnv L t : ℝ) : ℂ) * _‖
        ≤ ∫ t in (-T)..T, perronEnv L t * B_main := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (((continuous_perronEnv hL0).mul continuous_const).intervalIntegrable _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (perronEnv_pos hL0 t).le]
          exact mul_le_mul_of_nonneg_left (htwist_bd t hta) (perronEnv_pos hL0 t).le
      _ = (∫ t in (-T)..T, perronEnv L t) * B_main := intervalIntegral.integral_mul_const _ _
      _ ≤ ((2 * Z + 4) * Real.log L) * B_main := mul_le_mul_of_nonneg_right hEnv_int hBmain0
  -- Bound the truncation error via perron_error_per_a_le
  have hα0_le : ∀ m, ‖α₀ m‖ ≤ 1 := by
    intro m; dsimp only [α₀]; split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have herr_raw := perron_error_per_a_le (M₁ := M₁) (M₂ := M₂) hN16 (by omega) (by omega) hMN
    hT4 hVpos hinvV hsum_inv hα0_le hβ hc hs hu hcop_α hcop_β hKint_per (by positivity)
  have herr_bd : ‖ErrSum‖ ≤
      (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
    refine herr_raw.trans ?_
    have hK1 : (2 * Z + 4) * Real.log L + 1 ≤ (2 * Z + 5) * Real.log L := by linarith
    have hpow1 : L ^ C * T ^ (-(1 : ℝ) / 2) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    have hpow2 : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 3,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; push_cast; linarith)
    have hterm1 : L ^ C * (6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2)) ≤
        6 * (2 * Z + 5) * (N : ℝ) * L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      calc _ = 6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * (L ^ C * T ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ 6 * ((2 * Z + 5) * Real.log L) * (N : ℝ) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by gcongr
        _ = _ := by ring
    have hterm2 : L ^ C * (2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
          (Fam.card : ℝ) * Real.sqrt (N : ℝ)) ≤
        1 * (N : ℝ) * L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      have hE1 : L ^ (-E / 2 - 1) = L ^ (-E / 2) * L ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hL0, sub_eq_add_neg]
      calc _ ≤ 2 * ((2 * Z + 5) * Real.log L) * (30 : ℝ) ^ k *
              Real.exp (3 * L ^ θ₂) * L ^ C * Real.sqrt (N : ℝ) := by
            have : L ^ C * (2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
                (Fam.card : ℝ) * Real.sqrt (N : ℝ)) =
                2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k *
                (Fam.card : ℝ) * L ^ C * Real.sqrt (N : ℝ) := by ring
            rw [this]; gcongr
        _ ≤ (N : ℝ) * L ^ (-E / 2 - 1) := hsqrt_small
        _ = (N : ℝ) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by rw [hE1]
        _ ≤ (N : ℝ) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L :=
            le_mul_of_one_le_right (by positivity) hlogL1
        _ = _ := by ring
    have hterm3 : L ^ C * (8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      calc _ = 8 * (30 : ℝ) ^ k * (N : ℝ) * (L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
        _ ≤ 8 * (30 : ℝ) ^ k * (N : ℝ) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by gcongr
        _ ≤ 8 * (30 : ℝ) ^ k * (N : ℝ) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) * Real.log L :=
            le_mul_of_one_le_right (by positivity) hlogL1
        _ = _ := by ring
    have hsum3 : L ^ C * (6 * ((2 * Z + 4) * Real.log L + 1) * (N : ℝ) * T ^ (-(1 : ℝ) / 2) +
          2 * ((2 * Z + 4) * Real.log L + 1) * (30 : ℝ) ^ k * (Fam.card : ℝ) * Real.sqrt (N : ℝ) +
          8 * (30 : ℝ) ^ k * (N : ℝ) * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * 1 * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      rw [mul_add, mul_add]; linarith
    refine hsum3.trans ?_
    gcongr
  -- Combine MainSum and ErrSum
  rw [hdecomp]
  have hK1_le : (2 * Z + 4) * K₁ ≤ K := le_trans (le_max_left _ _) (by rw [hKdef]; linarith)
  have hK2_le : 6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1 ≤ K :=
    le_trans (le_max_right _ _) (by rw [hKdef]; linarith)
  calc ‖MainSum - ErrSum‖
      ≤ ‖MainSum‖ + ‖ErrSum‖ := norm_sub_le _ _
    _ ≤ (2 * Z + 4) * Real.log L * B_main +
          (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
        exact add_le_add hmain_bd herr_bd
    _ = ((2 * Z + 4) * K₁) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        (6 * (2 * Z + 5) + 8 * (30 : ℝ) ^ k + 1) * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by rw [hBmaindef]; ring
    _ ≤ K * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        K * (Λsum / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
    _ = K * (Λsum / Real.log 2 + 3) * (N : ℝ) * L ^ (-E / 2) *
          (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by ring

end KcThm18

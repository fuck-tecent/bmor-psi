import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp.Part1
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.Analytic.MajorUnif
import Conjectures.Goldbach.KcTargetCor112ListTargetSets.Analytic.MinorUnif

/-! Weighted Proposition 10.3(i) and (ii) for KcTargetCor112ListTargetSets.
Supports arbitrary complex multiplier weights `‖w a‖ ≤ 1` and multiplier-dependent
intervals `[u₁ a, u₂ a] ⊆ [1, N)` with signs `|σ a| ≤ 1` via the uniform-in-`η`
major-arc and minor-arc bounds and a uniform `O(log L)` Perron majorant. -/

noncomputable section

namespace GoldbachCor112

open Finset Complex MeasureTheory Filter KcThm16 KcThm16.BilinearSharpAux
open scoped BigOperators Classical

/-- Weighted extended divisor sum with complex weight `w : ℕ → ℂ`. -/
def GextW (N k : ℕ) (lam : ℕ → ℝ) (w c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
        w a * c (u.toNat / a)
  else 0

/-- Multiplier-weighted bump on dyadic scale `Y`. -/
def bumpW (w : ℕ → ℝ) (Y : ℕ) (t : ℝ) : ℝ :=
  if h : ∃ a : ℕ, (a : ℝ) / (Y : ℝ) = t then w h.choose * KcThm16.bump0 t else 0

private lemma bumpW_bounds {w : ℕ → ℝ} (hw : ∀ a, 0 ≤ w a ∧ w a ≤ 1) (Y : ℕ) (t : ℝ) :
    0 ≤ bumpW w Y t ∧ bumpW w Y t ≤ 1 := by
  unfold bumpW
  by_cases h : ∃ a : ℕ, (a : ℝ) / (Y : ℝ) = t
  · rw [dite_eq_left h]
    have h1 := hw h.choose
    have h2 := isBump_bump0.2.2 t
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  · rw [dite_eq_right h]; norm_num

private lemma bumpW_eval (w : ℕ → ℝ) {Y : ℕ} (hY : 1 ≤ Y) (a : ℕ) :
    bumpW w Y ((a : ℝ) / (Y : ℝ)) = w a * KcThm16.bump0 ((a : ℝ) / (Y : ℝ)) := by
  have hY0 : (Y : ℝ) ≠ 0 := by positivity
  have hex : ∃ b : ℕ, (b : ℝ) / (Y : ℝ) = (a : ℝ) / (Y : ℝ) := ⟨a, rfl⟩
  unfold bumpW
  rw [dite_eq_left hex]
  have heq : hex.choose = a := Nat.cast_inj.mp ((div_left_inj₀ hY0).mp hex.choose_spec)
  rw [heq]

private lemma inner_gextW_eq (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ) (u : ℤ)
    (huN : u ≤ (N : ℤ)) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) =
      if 0 < u then
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
          (w a : ℂ) * c (u.toNat / a)
      else 0 := by
  set AN := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) =
      ∑ a ∈ AN, (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
        ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    have hq : ∀ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ q ∈ Finset.Icc 1 N,
        (if u = (a : ℤ) * (q : ℤ) then
          c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) =
        (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
          ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a ha
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have ha1 : 1 ≤ a := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
      rw [sum_q_ite_int N u a ha1 huN
        (fun q => c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)),
        bumpW_eval w h2j a]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hq]
    set g := fun a : ℕ => (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
      ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
    have hl : ∑ a ∈ KcThm16.AY N k lam (2 ^ j), g a =
        ∑ a ∈ KcThm16.AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have hInA : KcThm16.InA N k lam a := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
      have hnot : ¬ a ≤ N := fun haN =>
        hna (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩⟩)
      have hcond : ¬ (0 < u ∧ a ∣ u.toNat) := by
        rintro ⟨hu0, hd⟩
        have ha_le : a ≤ u.toNat := Nat.le_of_dvd (by omega) hd
        omega
      simp only [g, ite_eq_right hcond, zero_mul]
    rw [hl]
    refine Finset.sum_subset Finset.inter_subset_right fun a ha hna => ?_
    have hInA : KcThm16.InA N k lam a := (Finset.mem_filter.mp ha).2
    have hnotAY : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun hI =>
      hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hI, hInA⟩, ha⟩)
    have hY0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hb0 : KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
      apply isBump_bump0.2.1
      rcases not_and_or.mp hnotAY with h | h
      · left; rw [div_le_one hY0]; exact_mod_cast (Nat.lt_of_not_le h).le
      · right; rw [le_div_iff₀ hY0]; exact_mod_cast (Nat.lt_of_not_le h).le
    simp only [g, hb0, Complex.ofReal_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
  have h2 : ∀ a ∈ AN, ∑ j ∈ Finset.range J,
        (if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0) *
          ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) =
      if 0 < u ∧ a ∣ u.toNat then (w a : ℂ) * c (u.toNat / a) else 0 := by
    intro a ha
    rw [← Finset.mul_sum]
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have hInA := (Finset.mem_filter.mp ha).2
    have hb := hA a haI.1 haI.2 hInA
    have hsum1 : ∑ j ∈ Finset.range J, ((KcThm16.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, sum_bump0_eq_one hb.1 hb.2, Complex.ofReal_one]
    rw [hsum1, mul_one]
  rw [Finset.sum_congr rfl h2]
  by_cases hu0 : 0 < u
  · rw [ite_eq_left hu0]
    have heq : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat) =
        AN.filter (fun a => a ∣ u.toNat) := by
      ext a; simp only [AN, Finset.mem_filter, and_assoc]
    rw [heq]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => by simp [hu0]
  · rw [ite_eq_right hu0]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hu0 h.1)

private theorem gextW_decomp (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) (J : ℕ)
    (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → KcThm16.InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GextW N k lam (fun a => (w a : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
          c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) := by
  set F := fun (j q a m n : ℕ) =>
    (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
      c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) I₁ I₂ α β (2 ^ j) (q : ℤ) =
      ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [KcThm16.SYZ, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        F j q a m n := by
    intro j
    have hsw : ∀ q, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ KcThm16.AY N k lam (2 ^ j), F j q a m n := by
      intro q; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [hsw]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [e2]
  rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have huN : (N : ℤ) - (m : ℤ) * (n : ℤ) ≤ (N : ℤ) := by nlinarith
  have hin := inner_gextW_eq N k lam w J ((N : ℤ) - (m : ℤ) * (n : ℤ)) huN c hA
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm16.AY N k lam (2 ^ j),
        (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
          c q * ((bumpW w (2 ^ j) ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
        (α m * β n) := by
    simp only [Finset.sum_mul, hF]
  rw [e3, hin]
  unfold GextW
  split_ifs <;> ring

set_option maxHeartbeats 1200000 in
private theorem prop103_i_real_weighted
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
              ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n ∧ w n ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextW N k lam (fun x => (w x : ℂ)) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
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
  rw [gextW_decomp N k lam w J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c hA]
  set S_scales := (Finset.range J).filter (fun j => (KcThm16.AY N k lam (2 ^ j)).Nonempty) with hSdef
  have hsum_act : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) =
      ∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hne : ¬ (KcThm16.AY N k lam (2 ^ j)).Nonempty := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [SYZ_empty _ _ _ _ _ _ _ _ _ _ hne, mul_zero]
  rw [hsum_act]
  set M_sc : ℝ := Real.sqrt (C3 + C4) * (N : ℝ) * L ^ (-E / 2) * KcThm16.varsigma N c with hMscdef
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hMsc0 : 0 ≤ M_sc := by rw [hMscdef]; positivity
  have hper : ∀ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
      c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤ M_sc := by
    intro j hj
    have hne : (KcThm16.AY N k lam (2 ^ j)).Nonempty := (Finset.mem_filter.mp hj).2
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hηb : ∀ u, 0 ≤ bumpW w (2 ^ j) u ∧ bumpW w (2 ^ j) u ≤ 1 := bumpW_bounds hw (2 ^ j)
    have hQ3 := h33c N hN3 (bumpW w (2 ^ j)) hηb lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP (2 ^ j) hY1 hne
    have hQ4 := h34c N hN4 (bumpW w (2 ^ j)) hηb lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
    set Q := KcThm16.QpmY N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := KcThm16.QmajY N k lam (bumpW w (2 ^ j)) KcThm16.cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
      have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
      have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
        simpa using norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      have heq : (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
          C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
          C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by ring
      linarith
    have hQlb := div_Y_ge_sqrt_N hfam (by linarith) hθ₂' hN16 hLk hY1 hne
    have hCS := cauchy_scale_varsigma N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂)
      α β c hc (2 ^ j) hY1 hQlb
    have hLE : L ^ (-E) = (L ^ (-E / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hsq : ‖∑ q ∈ Finset.Icc 1 N,
        c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ^ 2 ≤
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
        _ ≤ (C3 + C4) * (N : ℝ) * (N : ℝ) * L ^ (-E) * (KcThm16.varsigma N c) ^ 2 := by gcongr
        _ = M_sc ^ 2 := by rw [hMscdef, hLE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCC]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hMsc0 two_ne_zero).mp hsq
  have hS_le : (S_scales.card : ℝ) ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 :=
    active_scales_card_le hfam (by linarith) (by omega) J
  have hsum_bd : ‖∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
      c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc := by
    calc _ ≤ ∑ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
            c q * KcThm16.SYZ N k lam (bumpW w (2 ^ j)) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ :=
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

/-- Complex-weighted Proposition 10.3(i): decomposes `‖w a‖ ≤ 1` into four `[0, 1]` real weights. -/
theorem prop103_i_complex_weighted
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
              ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextW N k lam w c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c := by
  obtain ⟨A₀, A₁, B₀, K₀, hA₀, hA₁, hB₀, hγA₀, hK₀, N₀, hN₀, hreal⟩ :=
    prop103_i_real_weighted θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  refine ⟨A₀, A₁, B₀, 4 * K₀, hA₀, hA₁, hB₀, hγA₀, by positivity, N₀, hN₀, ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w hw c hc
  let w1 : ℕ → ℝ := fun n => max 0 (w n).re
  let w2 : ℕ → ℝ := fun n => max 0 (-(w n).re)
  let w3 : ℕ → ℝ := fun n => max 0 (w n).im
  let w4 : ℕ → ℝ := fun n => max 0 (-(w n).im)
  have hw1 : ∀ n, 0 ≤ w1 n ∧ w1 n ≤ 1 := fun n =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.re_le_norm (w n)).trans (hw n))⟩
  have hw2 : ∀ n, 0 ≤ w2 n ∧ w2 n ≤ 1 := fun n =>
    ⟨le_max_left _ _, max_le zero_le_one ((neg_le.mp (Complex.neg_norm_le_re (w n))).trans (hw n))⟩
  have hw3 : ∀ n, 0 ≤ w3 n ∧ w3 n ≤ 1 := fun n =>
    ⟨le_max_left _ _, max_le zero_le_one ((Complex.im_le_norm (w n)).trans (hw n))⟩
  have hw4 : ∀ n, 0 ≤ w4 n ∧ w4 n ≤ 1 := fun n =>
    ⟨le_max_left _ _, max_le zero_le_one
      ((neg_le_abs (w n).im).trans ((Complex.abs_im_le_norm (w n)).trans (hw n)))⟩
  have hdecomp_w : ∀ n, w n = ((w1 n : ℝ) : ℂ) - ((w2 n : ℝ) : ℂ) +
      Complex.I * (((w3 n : ℝ) : ℂ) - ((w4 n : ℝ) : ℂ)) := by
    intro n
    apply Complex.ext
    · simp only [w1, w2, w3, w4, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im,
        zero_mul, one_mul, sub_zero, add_zero]
      rcases le_total 0 (w n).re with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · simp only [w1, w2, w3, w4, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re,
        zero_mul, sub_zero, one_mul, zero_add]
      rcases le_total 0 (w n).im with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  let S : (ℕ → ℂ) → ℂ := fun f =>
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
      α m * β n * GextW N k lam f c ((N : ℤ) - (m : ℤ) * (n : ℤ))
  have hS_eq : S w = S (fun n => (w1 n : ℂ)) - S (fun n => (w2 n : ℂ)) +
      Complex.I * (S (fun n => (w3 n : ℂ)) - S (fun n => (w4 n : ℂ))) := by
    simp only [S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    unfold GextW
    by_cases hu : (0 : ℤ) < (N : ℤ) - (m : ℤ) * (n : ℤ)
    · simp only [ite_eq_left hu]
      have hlin : ∑ x ∈ (Finset.Icc 1 N).filter
            (fun x => KcThm16.InA N k lam x ∧ x ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            w x * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / x) =
          (∑ x ∈ (Finset.Icc 1 N).filter
            (fun x => KcThm16.InA N k lam x ∧ x ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            (w1 x : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / x)) -
          (∑ x ∈ (Finset.Icc 1 N).filter
            (fun x => KcThm16.InA N k lam x ∧ x ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            (w2 x : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / x)) +
          Complex.I * ((∑ x ∈ (Finset.Icc 1 N).filter
            (fun x => KcThm16.InA N k lam x ∧ x ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            (w3 x : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / x)) -
          (∑ x ∈ (Finset.Icc 1 N).filter
            (fun x => KcThm16.InA N k lam x ∧ x ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            (w4 x : ℂ) * c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / x))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdecomp_w x]; ring
      rw [hlin]; ring
    · simp only [ite_eq_right hu, mul_zero, sub_self, add_zero]
  have hb1 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w1 hw1 c hc
  have hb2 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w2 hw2 c hc
  have hb3 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w3 hw3 c hc
  have hb4 := hreal N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP w4 hw4 c hc
  change ‖S w‖ ≤ _
  rw [hS_eq]
  have htri : ‖S (fun n => (w1 n : ℂ)) - S (fun n => (w2 n : ℂ)) +
      Complex.I * (S (fun n => (w3 n : ℂ)) - S (fun n => (w4 n : ℂ)))‖ ≤
      ‖S (fun n => (w1 n : ℂ))‖ + ‖S (fun n => (w2 n : ℂ))‖ +
      ‖S (fun n => (w3 n : ℂ))‖ + ‖S (fun n => (w4 n : ℂ))‖ := by
    calc _ ≤ ‖S (fun n => (w1 n : ℂ)) - S (fun n => (w2 n : ℂ))‖ +
            ‖Complex.I * (S (fun n => (w3 n : ℂ)) - S (fun n => (w4 n : ℂ)))‖ := norm_add_le _ _
      _ = ‖S (fun n => (w1 n : ℂ)) - S (fun n => (w2 n : ℂ))‖ +
            ‖S (fun n => (w3 n : ℂ)) - S (fun n => (w4 n : ℂ))‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (‖S (fun n => (w1 n : ℂ))‖ + ‖S (fun n => (w2 n : ℂ))‖) +
            (‖S (fun n => (w3 n : ℂ))‖ + ‖S (fun n => (w4 n : ℂ))‖) := by
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = _ := by ring
  linarith

/-- Uniform `O(log L)` majorant for `‖perronKernel (u₁ - 1/2) (u₂ + 1/2) t‖`. -/
def perronMaj (L t : ℝ) : ℝ :=
  if |t| ≤ 1 / L then L else 1 / |t|

private lemma perronMaj_pos {L : ℝ} (hL : 0 < L) (t : ℝ) : 0 < perronMaj L t := by
  unfold perronMaj
  split_ifs with h
  · exact hL
  · have ht : 0 < |t| := lt_of_lt_of_le (by positivity) (not_le.mp h).le
    positivity

private lemma perronMaj_continuous {L : ℝ} (hL : 0 < L) : Continuous (perronMaj L) := by
  have heq : perronMaj L = fun t => min L (1 / max (1 / L) |t|) := by
    funext t
    unfold perronMaj
    by_cases h : |t| ≤ 1 / L
    · rw [ite_eq_left h, max_eq_left h, one_div_one_div, min_self]
    · rw [ite_eq_right h, max_eq_right (not_le.mp h).le]
      have ht : 1 / L < |t| := not_le.mp h
      have hle : 1 / |t| ≤ L := by
        rw [div_le_iff₀ (lt_trans (by positivity) ht)]
        have := (div_lt_iff₀ hL).mp ht
        linarith
      exact (min_eq_right hle).symm
  rw [heq]
  have hpos : ∀ t : ℝ, max (1 / L) |t| ≠ 0 := fun t =>
    (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
  exact continuous_const.min (continuous_const.div (continuous_const.max continuous_abs) hpos)

private lemma norm_perronKernel_le_perronMaj {N u₁ u₂ : ℕ} {L : ℝ}
    (hL_eq : L = Real.log (N : ℝ)) (hL2 : 2 ≤ L) (hN : 4 ≤ N)
    (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu₂ : u₂ < N) (t : ℝ) :
    ‖KcThm16Perron.perronKernel ((u₁ : ℝ) - 1 / 2) ((u₂ : ℝ) + 1 / 2) t‖ ≤ perronMaj L t := by
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαp : (0 : ℝ) < (u₁ : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu₁
    linarith
  have hαβ : (u₁ : ℝ) - 1 / 2 ≤ (u₂ : ℝ) + 1 / 2 := by
    have : (u₁ : ℝ) ≤ u₂ := by exact_mod_cast hu12
    linarith
  unfold perronMaj
  by_cases ht : |t| ≤ 1 / L
  · rw [ite_eq_left ht]
    refine (KcThm16Perron.norm_perronKernel_le_const hαp hαβ t).trans ?_
    have hβp : (0 : ℝ) < (u₂ : ℝ) + 1 / 2 := lt_of_lt_of_le hαp hαβ
    have hden : (1 / 2 : ℝ) ≤ (u₁ : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu₁
      linarith
    have hnum : (u₂ : ℝ) + 1 / 2 ≤ (N : ℝ) := by
      have : ((u₂ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ + 1 ≤ N by omega)
      push_cast at this; linarith
    have hratio : ((u₂ : ℝ) + 1 / 2) / ((u₁ : ℝ) - 1 / 2) ≤ 2 * (N : ℝ) := by
      calc _ ≤ (N : ℝ) / (1 / 2) := div_le_div₀ hNpos.le hnum (by norm_num) hden
        _ = 2 * (N : ℝ) := by ring
    have hlog_sub : Real.log ((u₂ : ℝ) + 1 / 2) - Real.log ((u₁ : ℝ) - 1 / 2) ≤ 2 * L := by
      rw [← Real.log_div hβp.ne' hαp.ne']
      calc Real.log (((u₂ : ℝ) + 1 / 2) / ((u₁ : ℝ) - 1 / 2))
          ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (div_pos hβp hαp) hratio
        _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) hNpos.ne', hL_eq]
        _ ≤ 2 * L := by linarith [Real.log_two_lt_d9]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [ite_eq_right ht]
    have htne : t ≠ 0 := by
      intro h0; subst h0; simp at ht; exact not_le_of_gt (by positivity : (0 : ℝ) < 1 / L) (by linarith)
    exact KcThm16Perron.norm_perronKernel_le_inv hαp hαβ htne

private lemma integral_perronMaj_le {L T : ℝ} (hL2 : 2 ≤ L) (hT1 : 1 ≤ T) :
    ∫ t in (-T)..T, perronMaj L t ≤ 2 * Real.log T + 2 * Real.log L + 2 := by
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hδ0 : 0 < 1 / L := by positivity
  have hδT : 1 / L ≤ T := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; linarith
    linarith
  have hI : ∀ a b : ℝ, IntervalIntegrable (perronMaj L) volume a b := fun a b =>
    (perronMaj_continuous hL0).intervalIntegrable a b
  have hmid : ∫ t in (-(1 / L))..(1 / L), perronMaj L t = 2 := by
    have hcongr : ∫ t in (-(1 / L))..(1 / L), perronMaj L t =
        ∫ _t in (-(1 / L))..(1 / L), L := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have habs : |t| ≤ 1 / L := abs_le.mpr ht
      unfold perronMaj; rw [ite_eq_left habs]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  have hright : ∫ t in (1 / L)..T, perronMaj L t = Real.log T + Real.log L := by
    have hcongr : ∫ t in (1 / L)..T, perronMaj L t = ∫ t in (1 / L)..T, t⁻¹ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t hmem => ?_)
      rw [Set.uIoc_of_le hδT] at hmem
      have htp : 0 < t := lt_trans hδ0 hmem.1
      have hnot : ¬ |t| ≤ 1 / L := by rw [abs_of_pos htp]; linarith [hmem.1]
      unfold perronMaj; rw [ite_eq_right hnot, abs_of_pos htp, one_div]
    rw [hcongr, integral_inv_of_pos hδ0 hT0, show T / (1 / L) = T * L by field_simp,
      Real.log_mul hT0.ne' hL0.ne']
  have hleft : ∫ t in (-T)..(-(1 / L)), perronMaj L t = Real.log T + Real.log L := by
    have hcongr : ∫ t in (-T)..(-(1 / L)), perronMaj L t = ∫ t in (-T)..(-(1 / L)), -t⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ t : ℝ ∂volume, t ≠ -(1 / L) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le (by linarith : -T ≤ -(1 / L))] at hmem
      have htn : t < 0 := lt_of_le_of_lt hmem.2 (by linarith)
      have htne : t < -(1 / L) := lt_of_le_of_ne hmem.2 ht
      have hnot : ¬ |t| ≤ 1 / L := by rw [abs_of_neg htn]; linarith
      unfold perronMaj; rw [ite_eq_right hnot, abs_of_neg htn, one_div, inv_neg]
    have h0 : (0 : ℝ) ∉ Set.uIcc (-T) (-(1 / L)) := by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.2]
    rw [hcongr, intervalIntegral.integral_neg, integral_inv h0,
      show -(1 / L) / -T = (T * L)⁻¹ by field_simp, Real.log_inv, neg_neg,
      Real.log_mul hT0.ne' hL0.ne']
  have hsum : ∫ t in (-T)..T, perronMaj L t =
      (∫ t in (-T)..(-(1 / L)), perronMaj L t) +
      (∫ t in (-(1 / L))..(1 / L), perronMaj L t) +
      (∫ t in (1 / L)..T, perronMaj L t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  rw [hsum, hleft, hmid, hright]; linarith

private lemma card_dvd_interval_le {N a : ℕ} {c H : ℝ} (ha : 1 ≤ a) (hH : (a : ℝ) ≤ H) :
    (((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ |(v : ℝ) - c| ≤ H)).card : ℝ) ≤
      3 * H / (a : ℝ) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hH0 : 0 ≤ H := le_trans ha0.le hH
  set S := (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ |(v : ℝ) - c| ≤ H)
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set v0 := S.min' hne
  set v1 := S.max' hne
  have hv0 : v0 ∈ S := S.min'_mem hne
  have hv1 : v1 ∈ S := S.max'_mem hne
  have hv0_bd : |(v0 : ℝ) - c| ≤ H := (Finset.mem_filter.mp hv0).2.2
  have hv1_bd : |(v1 : ℝ) - c| ≤ H := (Finset.mem_filter.mp hv1).2.2
  have hv01 : v0 ≤ v1 := S.min'_le_max' hne
  have hdiff : ((v1 - v0 : ℕ) : ℝ) ≤ 2 * H := by
    rw [Nat.cast_sub hv01]
    have h1 := abs_le.mp hv0_bd
    have h2 := abs_le.mp hv1_bd
    linarith
  have hq_map : Set.MapsTo (fun v => (N - v) / a) (S : Set ℕ)
      (Finset.Icc ((N - v1) / a) ((N - v0) / a) : Set ℕ) := by
    intro v hv
    have hv_lo : v0 ≤ v := S.min'_le v hv
    have hv_hi : v ≤ v1 := S.le_max' v hv
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega),
      Nat.div_le_div_right (by omega)⟩)
  have hq_inj : Set.InjOn (fun v => (N - v) / a) (S : Set ℕ) := by
    intro x hx y hy heq
    have hxN : x ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2; omega
    have hyN : y ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2; omega
    have hxd : a ∣ N - x := (Finset.mem_filter.mp hx).2.1
    have hyd : a ∣ N - y := (Finset.mem_filter.mp hy).2.1
    have hsub : N - x = N - y := by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, heq]
    omega
  have hcard : S.card ≤ (N - v0) / a - (N - v1) / a + 1 := by
    have h1 := Finset.card_le_card_of_injOn _ hq_map hq_inj
    rw [Nat.card_Icc] at h1
    omega
  have hv0N : v0 ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv0).1).2; omega
  have hv1N : v1 ≤ N := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv1).1).2; omega
  have hd0 : a ∣ N - v0 := (Finset.mem_filter.mp hv0).2.1
  have hd1 : a ∣ N - v1 := (Finset.mem_filter.mp hv1).2.1
  have hmul_sub : a * ((N - v0) / a - (N - v1) / a) = v1 - v0 := by
    rw [Nat.mul_sub, Nat.mul_div_cancel' hd0, Nat.mul_div_cancel' hd1]; omega
  have hdiv_le : (((N - v0) / a - (N - v1) / a : ℕ) : ℝ) ≤ 2 * H / (a : ℝ) := by
    rw [le_div_iff₀ ha0]
    have hcast : ((a * ((N - v0) / a - (N - v1) / a) : ℕ) : ℝ) = ((v1 - v0 : ℕ) : ℝ) := by
      exact_mod_cast hmul_sub
    push_cast at hcast
    linarith
  have h1_le : (1 : ℝ) ≤ H / (a : ℝ) := by rw [one_le_div ha0]; exact hH
  calc (S.card : ℝ) ≤ (((N - v0) / a - (N - v1) / a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ 2 * H / (a : ℝ) + H / (a : ℝ) := add_le_add hdiv_le h1_le
    _ = 3 * H / (a : ℝ) := by ring

set_option maxHeartbeats 1200000 in
private theorem perron_error_sum_weighted_le {N k M₁ M₂ : ℕ} {lam : ℕ → ℝ} {C T K_int : ℝ}
    {α₀ β c : ℕ → ℂ} {u₁ u₂ : ℕ → ℕ} {σ : ℕ → ℝ}
    (hN : 16 ≤ N) (hu : ∀ a, 1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N)
    (hσ : ∀ a, |σ a| ≤ 1)
    (hT4 : 4 ≤ T)
    (hinvV : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k)
    (hVhi : ∑ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam), (1 : ℝ) / (a : ℝ) ≤ (6 : ℝ) ^ k)
    (ha_small : ∀ a ∈ (Finset.Icc 1 N).filter (KcThm16.InA N k lam),
      (a : ℝ) ≤ 2 * (N : ℝ) * T ^ (-(1 : ℝ) / 2))
    (hα : ∀ m, ‖α₀ m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ (Real.log (N : ℝ)) ^ C)
    (hc : ∀ q, ‖c q‖ ≤ 1)
    (hKint : ∀ a, ∫ t in (-T)..T,
      ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤ K_int)
    (hKint0 : 0 ≤ K_int) :
    let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
    let Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
      KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
        ((v : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))
    ‖(1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ Fam, (σ a : ℂ) *
        ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
            (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
      (30 : ℝ) ^ k * (Real.log (N : ℝ)) ^ C * (N : ℝ) *
        (256 * (6 : ℝ) ^ k * (K_int + 1) * (Real.log (N : ℝ)) ^ 5 * T ^ (-(1 : ℝ) / 4) +
          8 * (Real.log (N : ℝ)) ^ 3 * T ^ (-(1 : ℝ) / 2)) := by
  dsimp only
  set Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))
  set L : ℝ := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ L := by
    have h16 : Real.exp 1 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hNpos).mpr h16
  have hL0 : 0 < L := by linarith
  have hLC0 : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le C
  have hT0 : 0 < T := by linarith
  set ε : ℝ := T ^ (-(1 : ℝ) / 2) with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hT0 _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hεdef, ← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hT4 (by norm_num)
  set Δ : ℕ → ℕ → ℝ := fun a v =>
    ‖Iy a v - (if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0)‖
  -- Step 1: Fiberwise bound over (a, v) with a ∈ Fam, v ∈ Icc 1 (N - 1), a ∣ N - v
  have hfib : ‖(1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
      (30 : ℝ) ^ k * L ^ C *
        ∑ a ∈ Fam, ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
          (v.divisors.card : ℝ) * Δ a v := by
    rw [norm_mul]
    refine (mul_le_mul hinvV (norm_sum_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ (30 : ℝ) ^ k by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hσ a)).trans ?_
    let P := (Finset.Icc (M₁ + 1) (2 * M₁) ×ˢ Finset.Icc (M₂ + 1) (2 * M₂)).filter
      (fun p => p.1 * p.2 < N ∧ a ∣ (N - p.1 * p.2))
    have hprod : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
            (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0)) =
        ∑ p ∈ P, α₀ p.1 * β p.2 * c ((N - p.1 * p.2) / a) *
          (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_product']
      dsimp only [P]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [hprod]
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v) := by
      intro p hp
      obtain ⟨hpr, hlt, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpr
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hn1 : 1 ≤ p.2 := by have := (Finset.mem_Icc.mp hn).1; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1, by omega⟩, hdvd⟩
    calc ‖∑ p ∈ P, _‖
        ≤ ∑ p ∈ P, ‖α₀ p.1 * β p.2 * c ((N - p.1 * p.2) / a) *
            (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ = ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
            ∑ p ∈ P.filter (fun p => p.1 * p.2 = v),
              ‖α₀ p.1 * β p.2 * c ((N - p.1 * p.2) / a) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
            L ^ C * ((v.divisors.card : ℝ) * Δ a v) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
          have hcard_fib : ((P.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ) := by
            have hinj : Finset.card (P.filter (fun p => p.1 * p.2 = v)) ≤ v.divisors.card := by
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
          have hpt : ∀ p ∈ P.filter (fun p => p.1 * p.2 = v),
              ‖α₀ p.1 * β p.2 * c ((N - p.1 * p.2) / a) *
                (Iy a (p.1 * p.2) - (if u₁ a ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
                L ^ C * Δ a v := by
            intro p hp
            have hmul : p.1 * p.2 = v := (Finset.mem_filter.mp hp).2
            rw [hmul, norm_mul, norm_mul, norm_mul]
            have h1 := hα p.1
            have h2 := hβ p.2
            have h3 := hc ((N - v) / a)
            have h12 : ‖α₀ p.1‖ * ‖β p.2‖ ≤ L ^ C := by nlinarith [norm_nonneg (β p.2)]
            have h123 : ‖α₀ p.1‖ * ‖β p.2‖ * ‖c ((N - v) / a)‖ ≤ L ^ C := by
              nlinarith [norm_nonneg (c ((N - v) / a))]
            exact mul_le_mul_of_nonneg_right h123 (norm_nonneg _)
          calc ∑ p ∈ P.filter (fun p => p.1 * p.2 = v), _
              ≤ ∑ _p ∈ P.filter (fun p => p.1 * p.2 = v), (L ^ C * Δ a v) := Finset.sum_le_sum hpt
            _ = ((P.filter (fun p => p.1 * p.2 = v)).card : ℝ) * (L ^ C * Δ a v) := by simp
            _ ≤ (v.divisors.card : ℝ) * (L ^ C * Δ a v) :=
                mul_le_mul_of_nonneg_right hcard_fib (by positivity)
            _ = L ^ C * ((v.divisors.card : ℝ) * Δ a v) := by ring
      _ = L ^ C * ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
            (v.divisors.card : ℝ) * Δ a v := by rw [← Finset.mul_sum]
  -- Step 2: Split each (a, v) into near and far
  let nearP : ℕ → ℕ → Prop := fun a v =>
    |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| < ε ∨
    |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| < ε
  have hΔ_near : ∀ a v, 1 ≤ v → Δ a v ≤ K_int + 1 := by
    intro a v hv1
    have hαp : (0 : ℝ) < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast (hu a).1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast (hu a).2.1
      linarith
    have hIy_le : ‖Iy a v‖ ≤ K_int := by
      calc ‖Iy a v‖
          ≤ ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ := by
            refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
              ((KcThm16Perron.continuous_perronKernel hαp hαβ).norm.intervalIntegrable _ _)
            refine Filter.Eventually.of_forall fun t _ => ?_
            rw [norm_mul, Complex.ofReal_natCast, norm_cpow_It hv1 t, mul_one]
        _ ≤ K_int := hKint a
    have hind_le : ‖if u₁ a ≤ v ∧ v ≤ u₂ a then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs <;> simp
    exact (norm_sub_le _ _).trans (add_le_add hIy_le hind_le)
  have hΔ_far : ∀ a v, 1 ≤ v → ¬ nearP a v → Δ a v ≤ ε := by
    intro a v hv1 hnot
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    have hαp : (0 : ℝ) < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast (hu a).1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast (hu a).2.1
      linarith
    have hnot1 : ε ≤ |Real.log ((v : ℝ) / ((u₁ a : ℝ) - 1 / 2))| := not_lt.mp fun h => hnot (Or.inl h)
    have hnot2 : ε ≤ |Real.log ((v : ℝ) / ((u₂ a : ℝ) + 1 / 2))| := not_lt.mp fun h => hnot (Or.inr h)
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
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hTε : T * ε = ε⁻¹ := by
      calc T * ε = T ^ (1 : ℝ) * T ^ (-(1 : ℝ) / 2) := by rw [hεdef, Real.rpow_one]
        _ = T ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (-(-(1 : ℝ) / 2)) := by norm_num
        _ = ε⁻¹ := by rw [hεdef, Real.rpow_neg hT0.le]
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
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    exact hP.trans (by linarith)
  -- Step 3: Bijection v ↦ N - v on Icc 1 (N - 1) and divisor moments
  have hbij_symm : ∀ g : ℕ → ℝ, ∑ v ∈ Finset.Icc 1 (N - 1), g (N - v) =
      ∑ v ∈ Finset.Icc 1 (N - 1), g v := by
    intro g
    refine Finset.sum_bij (fun v _ => N - v) ?_ ?_ ?_ ?_
    · intro v hv; have := Finset.mem_Icc.mp hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have := Finset.mem_Icc.mp hv₁; have := Finset.mem_Icc.mp hv₂; omega
    · intro v hv; have := Finset.mem_Icc.mp hv
      exact ⟨N - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hsubN : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
  have hL12 : 1 + L ≤ 2 * L := by linarith
  have hdiv2 : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 ≤ 8 * (N : ℝ) * L ^ 3 := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun _ _ _ => by positivity)).trans
      (sum_divisors_sq_le N (by omega))
    calc _ ≤ (N : ℝ) * (1 + L) ^ 3 := h1
      _ ≤ (N : ℝ) * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL12 3) hNpos.le
      _ = 8 * (N : ℝ) * L ^ 3 := by ring
  have hdiv4 : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4 ≤ 32768 * (N : ℝ) * L ^ 15 := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun _ _ _ => by positivity)).trans
      (sum_divisors_pow_four_le N (by omega))
    calc _ ≤ (N : ℝ) * (1 + L) ^ 15 := h1
      _ ≤ (N : ℝ) * (2 * L) ^ 15 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL12 15) hNpos.le
      _ = 32768 * (N : ℝ) * L ^ 15 := by ring
  -- Helper: #{a ∈ Fam : a ∣ N - v} ≤ τ(N - v)
  have hfam_dvd_le : ∀ v ∈ Finset.Icc 1 (N - 1),
      ((Fam.filter (fun a => a ∣ N - v)).card : ℝ) ≤ ((N - v).divisors.card : ℝ) := by
    intro v hv
    have hvN : v ≤ N - 1 := (Finset.mem_Icc.mp hv).2
    have hsub : Fam.filter (fun a => a ∣ N - v) ⊆ (N - v).divisors := fun a ha =>
      Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
    exact_mod_cast Finset.card_le_card hsub
  -- Step 4: Bound far sum
  have hfar_sum : ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
        (fun v => ¬ nearP a v), (v.divisors.card : ℝ) * Δ a v ≤
      8 * (N : ℝ) * L ^ 3 * ε := by
    calc _ ≤ ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)),
              (v.divisors.card : ℝ) * ε := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc _ ≤ ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter (fun v => ¬ nearP a v),
                    (v.divisors.card : ℝ) * ε := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvf := Finset.mem_filter.mp hv
                have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hvf.1).1).1
                exact mul_le_mul_of_nonneg_left (hΔ_far a v hv1 hvf.2) (Nat.cast_nonneg _)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
      _ = ε * ∑ v ∈ Finset.Icc 1 (N - 1),
            (v.divisors.card : ℝ) * ((Fam.filter (fun a => a ∣ N - v)).card : ℝ) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by
            split_ifs
            · push_cast; ring
            · simp
      _ ≤ ε * ∑ v ∈ Finset.Icc 1 (N - 1),
            (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) hε0.le
          exact mul_le_mul_of_nonneg_left (hfam_dvd_le v hv) (Nat.cast_nonneg _)
      _ ≤ ε * ∑ v ∈ Finset.Icc 1 (N - 1),
            (((v.divisors.card : ℝ) ^ 2 + ((N - v).divisors.card : ℝ) ^ 2) / 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) hε0.le
          nlinarith [sq_nonneg ((v.divisors.card : ℝ) - ((N - v).divisors.card : ℝ))]
      _ = ε * ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
          congr 1
          rw [← Finset.sum_div, Finset.sum_add_distrib, hbij_symm (fun v => (v.divisors.card : ℝ) ^ 2)]
          ring
      _ ≤ ε * (8 * (N : ℝ) * L ^ 3) := mul_le_mul_of_nonneg_left hdiv2 hε0.le
      _ = 8 * (N : ℝ) * L ^ 3 * ε := by ring
  -- Step 5: Bound near sum by Cauchy-Schwarz on Pairs
  set Pairs := (Fam ×ˢ Finset.Icc 1 (N - 1)).filter (fun p => p.1 ∣ N - p.2 ∧ nearP p.1 p.2)
  have hlog_near : ∀ (c : ℝ) (v : ℕ), 0 < c → c ≤ (N : ℝ) → 1 ≤ v →
      |Real.log ((v : ℝ) / c)| < ε → |(v : ℝ) - c| ≤ 2 * (N : ℝ) * ε := by
    intro c v hc hcN hv1 hlt
    have hvpos : (0 : ℝ) < v := by exact_mod_cast hv1
    have habs := abs_lt.mp hlt
    have hexp_hi : Real.exp ε ≤ 1 + 2 * ε := by
      have h1 := Real.exp_bound (x := ε) (n := 2) (by rw [abs_of_pos hε0]; linarith) (by omega)
      have h2 := (abs_le.mp h1).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h2
      have hab : |ε| ^ 2 = ε ^ 2 := by rw [abs_of_pos hε0]
      rw [hab] at h2
      nlinarith [sq_nonneg ε]
    have hexp_lo : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have hhi : (v : ℝ) ≤ c * (1 + 2 * ε) := by
      have h1 : (v : ℝ) / c ≤ Real.exp ε := by
        rw [← Real.exp_log (div_pos hvpos hc)]; exact Real.exp_le_exp.mpr habs.2.le
      have h2 := (div_le_iff₀ hc).mp h1
      have h3 := mul_le_mul_of_nonneg_right hexp_hi hc.le
      linarith
    have hlo : c * (1 - ε) ≤ (v : ℝ) := by
      have h1 : Real.exp (-ε) ≤ (v : ℝ) / c := by
        rw [← Real.exp_log (div_pos hvpos hc)]; exact Real.exp_le_exp.mpr habs.1.le
      have h2 := (le_div_iff₀ hc).mp h1
      have h3 := mul_le_mul_of_nonneg_right hexp_lo hc.le
      linarith
    rw [abs_le]
    constructor <;> nlinarith
  have hPairs_card : (Pairs.card : ℝ) ≤ 12 * (6 : ℝ) ^ k * (N : ℝ) * ε := by
    have hcard_sum : Pairs.card = ∑ a ∈ Fam,
        ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v)).card := by
      have h1 : Pairs = Fam.biUnion (fun a =>
          ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v)).image (fun v => (a, v))) := by
        ext ⟨a, v⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, hv⟩, hd, hn⟩; exact ⟨a, ha, v, ⟨hv, hd, hn⟩, rfl⟩
        · rintro ⟨a', ha', v', ⟨hv', hd, hn⟩, heq⟩
          cases heq; exact ⟨⟨ha', hv'⟩, hd, hn⟩
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hcard_sum, Nat.cast_sum]
    have hper_a : ∀ a ∈ Fam,
        (((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v)).card : ℝ) ≤
          12 * (N : ℝ) * ε * (1 / (a : ℝ)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have haH : (a : ℝ) ≤ 2 * (N : ℝ) * ε := ha_small a ha
      have hαp : (0 : ℝ) < (u₁ a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast (hu a).1
        linarith
      have hαN : (u₁ a : ℝ) - 1 / 2 ≤ (N : ℝ) := by
        have : (u₁ a : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((hu a).2.1.trans (hu a).2.2.le)
        linarith
      have hβp : (0 : ℝ) < (u₂ a : ℝ) + 1 / 2 := by
        have : (1 : ℝ) ≤ u₂ a := by exact_mod_cast ((hu a).1.trans (hu a).2.1)
        linarith
      have hβN : (u₂ a : ℝ) + 1 / 2 ≤ (N : ℝ) := by
        have : ((u₂ a + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ a + 1 ≤ N by have := (hu a).2.2; omega)
        push_cast at this; linarith
      set S1 := (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ |(v : ℝ) - ((u₁ a : ℝ) - 1 / 2)| ≤ 2 * (N : ℝ) * ε)
      set S2 := (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ |(v : ℝ) - ((u₂ a : ℝ) + 1 / 2)| ≤ 2 * (N : ℝ) * ε)
      have hsub : (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v) ⊆ S1 ∪ S2 := by
        intro v hv
        obtain ⟨hvI, hd, hn⟩ := Finset.mem_filter.mp hv
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
        rcases hn with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvI, hd, hlog_near _ v hαp hαN hv1 h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvI, hd, hlog_near _ v hβp hβN hv1 h2⟩)
      have hc1 : (S1.card : ℝ) ≤ 3 * (2 * (N : ℝ) * ε) / (a : ℝ) := card_dvd_interval_le ha1 haH
      have hc2 : (S2.card : ℝ) ≤ 3 * (2 * (N : ℝ) * ε) / (a : ℝ) := card_dvd_interval_le ha1 haH
      have hc : (((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v)).card : ℝ) ≤
          (S1.card : ℝ) + (S2.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
      linarith [show 3 * (2 * (N : ℝ) * ε) / (a : ℝ) + 3 * (2 * (N : ℝ) * ε) / (a : ℝ) =
        12 * (N : ℝ) * ε * (1 / (a : ℝ)) by ring]
    calc ∑ a ∈ Fam, (((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v ∧ nearP a v)).card : ℝ)
        ≤ ∑ a ∈ Fam, 12 * (N : ℝ) * ε * (1 / (a : ℝ)) := Finset.sum_le_sum hper_a
      _ = 12 * (N : ℝ) * ε * ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 12 * (N : ℝ) * ε * (6 : ℝ) ^ k := mul_le_mul_of_nonneg_left hVhi (by positivity)
      _ = 12 * (6 : ℝ) ^ k * (N : ℝ) * ε := by ring
  have hPairs_sq : ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) ^ 2 ≤ 512 * (N : ℝ) * L ^ 9 := by
    have h1 : ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) ^ 2 ≤
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 * ((N - v).divisors.card : ℝ) := by
      calc ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) ^ 2
          ≤ ∑ p ∈ (Fam ×ˢ Finset.Icc 1 (N - 1)).filter (fun p => p.1 ∣ N - p.2),
              (p.2.divisors.card : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => by
                have := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr ⟨this.1, this.2.1⟩)
              (fun _ _ _ => by positivity)
        _ = ∑ v ∈ Finset.Icc 1 (N - 1),
              (v.divisors.card : ℝ) ^ 2 * ((Fam.filter (fun a => a ∣ N - v)).card : ℝ) := by
            rw [Finset.sum_filter, Finset.sum_product_right]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        _ ≤ _ := Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hfam_dvd_le v hv) (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (N - 1))
      (fun v => (v.divisors.card : ℝ) ^ 2) (fun v => ((N - v).divisors.card : ℝ))
    have hpow4 : ∑ v ∈ Finset.Icc 1 (N - 1), ((v.divisors.card : ℝ) ^ 2) ^ 2 =
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hpow4, hbij_symm (fun v => (v.divisors.card : ℝ) ^ 2)] at hcs
    have hsq : (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 * ((N - v).divisors.card : ℝ)) ^ 2 ≤
        (512 * (N : ℝ) * L ^ 9) ^ 2 := by
      refine hcs.trans ?_
      calc (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4) *
              (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2)
          ≤ (32768 * (N : ℝ) * L ^ 15) * (8 * (N : ℝ) * L ^ 3) :=
            mul_le_mul hdiv4 hdiv2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = (512 * (N : ℝ) * L ^ 9) ^ 2 := by ring
    exact h1.trans (le_of_sq_le_sq hsq (by positivity))
  have hnear_sum : ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
        (fun v => nearP a v), (v.divisors.card : ℝ) * Δ a v ≤
      256 * (6 : ℝ) ^ k * (K_int + 1) * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4) := by
    have hsum_eq : ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
          (fun v => nearP a v), (v.divisors.card : ℝ) =
        ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) := by
      dsimp only [Pairs]
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by by_cases h1 : a ∣ N - v <;> by_cases h2 : nearP a v <;> simp [h1, h2]
    have hcs_p := sq_sum_le_card_mul_sum_sq (s := Pairs) (f := fun p => (p.2.divisors.card : ℝ))
    have hT_half : (T ^ (-(1 : ℝ) / 4)) ^ 2 = ε := by
      rw [hεdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
    have h6k_ge : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hL9_L10 : L ^ 9 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    have hsq_p : (∑ p ∈ Pairs, (p.2.divisors.card : ℝ)) ^ 2 ≤
        (256 * (6 : ℝ) ^ k * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4)) ^ 2 := by
      refine hcs_p.trans ?_
      calc (Pairs.card : ℝ) * ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) ^ 2
          ≤ (12 * (6 : ℝ) ^ k * (N : ℝ) * ε) * (512 * (N : ℝ) * L ^ 9) :=
            mul_le_mul hPairs_card hPairs_sq (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ ≤ (12 * ((6 : ℝ) ^ k * (6 : ℝ) ^ k) * (N : ℝ) * ε) * (512 * (N : ℝ) * L ^ 10) := by
            have h6sq : (6 : ℝ) ^ k ≤ (6 : ℝ) ^ k * (6 : ℝ) ^ k :=
              le_mul_of_one_le_right (by positivity) h6k_ge
            gcongr
        _ = 6144 * ((6 : ℝ) ^ k) ^ 2 * (N : ℝ) ^ 2 * L ^ 10 * ε := by ring
        _ ≤ 65536 * ((6 : ℝ) ^ k) ^ 2 * (N : ℝ) ^ 2 * L ^ 10 * ε := by
            have : 0 ≤ ((6 : ℝ) ^ k) ^ 2 * (N : ℝ) ^ 2 * L ^ 10 * ε := by positivity
            nlinarith
        _ = (256 * (6 : ℝ) ^ k * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hT_half]; ring
    have hlin_p : ∑ p ∈ Pairs, (p.2.divisors.card : ℝ) ≤
        256 * (6 : ℝ) ^ k * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4) :=
      le_of_sq_le_sq hsq_p (by positivity)
    calc ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
            (fun v => nearP a v), (v.divisors.card : ℝ) * Δ a v
        ≤ ∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
            (fun v => nearP a v), (v.divisors.card : ℝ) * (K_int + 1) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun v hv => ?_
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1
          exact mul_le_mul_of_nonneg_left (hΔ_near a v hv1) (Nat.cast_nonneg _)
      _ = (∑ p ∈ Pairs, (p.2.divisors.card : ℝ)) * (K_int + 1) := by
          simp_rw [← Finset.sum_mul, hsum_eq]
      _ ≤ (256 * (6 : ℝ) ^ k * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4)) * (K_int + 1) :=
          mul_le_mul_of_nonneg_right hlin_p (by linarith)
      _ = _ := by ring
  -- Step 6: Combine near and far
  have htot : ∑ a ∈ Fam, ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
        (v.divisors.card : ℝ) * Δ a v ≤
      256 * (6 : ℝ) ^ k * (K_int + 1) * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4) +
        8 * (N : ℝ) * L ^ 3 * ε := by
    have hsp : ∑ a ∈ Fam, ∑ v ∈ (Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v),
          (v.divisors.card : ℝ) * Δ a v =
        (∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
          (fun v => nearP a v), (v.divisors.card : ℝ) * Δ a v) +
        (∑ a ∈ Fam, ∑ v ∈ ((Finset.Icc 1 (N - 1)).filter (fun v => a ∣ N - v)).filter
          (fun v => ¬ nearP a v), (v.divisors.card : ℝ) * Δ a v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_filter_add_sum_filter_not _ (nearP a) _).symm
    rw [hsp]
    exact add_le_add hnear_sum hfar_sum
  refine hfib.trans ?_
  calc (30 : ℝ) ^ k * L ^ C * _
      ≤ (30 : ℝ) ^ k * L ^ C *
          (256 * (6 : ℝ) ^ k * (K_int + 1) * (N : ℝ) * L ^ 5 * T ^ (-(1 : ℝ) / 4) +
            8 * (N : ℝ) * L ^ 3 * ε) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by rw [hεdef]; ring

set_option maxHeartbeats 1800000 in
/-- **Weighted Proposition 10.3(ii)** with multiplier-dependent intervals `[u₁ a, u₂ a]` and
bounded real signs `|σ a| ≤ 1`. -/
theorem prop103_ii_weighted (hGRH : KcThm16.GRHHyp)
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀' θ₂ →
        ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
          ∀ a₁ b₁ : ℕ, M₁ + 1 ≤ a₁ → b₁ ≤ 2 * M₁ →
            ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
              (∀ n, ¬ (M₂ + 1 ≤ n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧
                  ∀ p ∈ n.primeFactors, z < (p : ℝ)) → β n = 0) →
              ∀ (u₁ u₂ : ℕ → ℕ), (∀ a, 1 ≤ u₁ a ∧ u₁ a ≤ u₂ a ∧ u₂ a < N) →
              ∀ (σ : ℕ → ℝ), (∀ a, |σ a| ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                let Fam := (Finset.Icc 1 N).filter (KcThm16.InA N k lam)
                let α₀ : ℕ → ℂ := fun m =>
                  if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
                      ∀ p ∈ m.primeFactors, z < (p : ℝ)
                  then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0
                ‖(1 / (KcThm16.Vmass N k lam : ℂ)) *
                  ∑ a ∈ Fam, (σ a : ℂ) *
                    ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
                      if u₁ a ≤ m * n ∧ m * n ≤ u₂ a ∧ m * n < N ∧ a ∣ (N - m * n) then
                        α₀ m * β n * c ((N - m * n) / a)
                      else 0‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    L ^ (-E / 2) * (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, _, hK₁, N₁, hN₁16, h103i⟩ :=
    prop103_i_complex_weighted θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  set B₀' : ℝ := max B₀ (6 * (A₁ + 4)) with hB₀'def
  have hB₀'2 : 2 ≤ B₀' := le_trans hB₀2 (le_max_left _ _)
  obtain ⟨N_P, hP_thm⟩ := hypP_of_grh hGRH A₀ A₁ θ₂ hA₀ hA₁ hθ₂'
  set Z : ℝ := 2 * E + 4 * C + 40 with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; linarith
  obtain ⟨N_M, hM_thm⟩ := Filter.eventually_atTop.mp
    (condMFull_rough_twist hδ hδ' hA₀ hA₁ hZpos (hθ₂.trans hθ₂ζ) hζ1)
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ (Z / 2) ≤ 2 * (N : ℝ) := by
    have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hexp_ev : ∀ᶠ N : ℕ in atTop,
        Real.exp (3 * Real.log (N : ℝ) ^ θ₂) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr (by linarith : θ₂ < 1))).comp hL_tend).eventually
        (eventually_ge_atTop (6 : ℝ))
      filter_upwards [eventually_ge_atTop 4, ho] with N hN h1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have h1' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have hlog_ev := KcThm16Lem25.ev_logpow_le (Z / 2) (1 / 2) 1 (by norm_num) one_pos
    filter_upwards [KcThm16Lem25.ev_log_ge (Real.exp 20), KcThm16Lem25.ev_rpow_ge δ 2 hδ,
      eventually_ge_atTop 4, hexp_ev, hlog_ev] with N h1 h2 h4 h3 h5
    refine ⟨h1, h2, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [one_mul] at h5
    calc Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ (Z / 2)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul h3 h5 (by positivity) (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ 2 * (N : ℝ) := by linarith
  obtain ⟨N_ev, hNev⟩ := eventually_atTop.mp hev
  set K : ℝ := max ((2 * Z + 5) * K₁) ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) + 1 with hKdef
  refine ⟨B₀', K, hB₀'2, by positivity, max (max N₁ N_P) (max N_M N_ev),
    le_trans hN₁16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN L z lam hfam' M₁ M₂ hM₁ hM₂ hXlo hXhi a₁ b₁ ha₁ hb₁ β hβ hβs u₁ u₂ hu σ hσ c hc Fam α₀
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : N_P ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : N_M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNe : N_ev ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN₁
  obtain ⟨hLexp20, h2Nδ, ha_N_bd⟩ := hNev N hNe
  have hL_ge_1296 : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hLexp20
  have hL3 : 3 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hL0).mpr h1
  have hlogL0 : 0 < Real.log L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hvs0 : 0 ≤ KcThm16.varsigma N c := varsigma_nonneg (by omega) c hc
  have hΛge1 : 1 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
    have h1 : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 := by
      have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
        le_trans (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le
          (MinRed.lam_one_le hfam' (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    linarith
  have hRHS_nn : 0 ≤ K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
      L ^ (-E / 2) * (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by positivity
  rcases lt_or_ge b₁ a₁ with hab_empty | hab12
  · have hzero : (1 / (KcThm16.Vmass N k lam : ℂ)) * ∑ a ∈ Fam, (σ a : ℂ) *
        ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a ∧ m * n < N ∧ a ∣ (N - m * n) then
            α₀ m * β n * c ((N - m * n) / a) else 0) = 0 := by
      have hα0 : ∀ m, α₀ m = 0 := fun m => by
        dsimp only [α₀]; rw [Finset.Icc_eq_empty (a := a₁) (b := b₁) (by omega)]; simp
      simp [hα0]
    rw [hzero, norm_zero]
    exact hRHS_nn
  have hfam : KcThm16.Family N k lam B₀ θ₂ := family_mono (le_max_left _ _) (by omega) hfam'
  have hlam1_P : 6 * (A₁ + 4) * Real.log L ≤ lam 1 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0.le) hfam'.1
  have hlam1_hi : lam 1 ≤ L ^ θ₂ :=
    le_trans (MinRed.lam_one_le hfam' (by linarith) (by omega) k hk le_rfl) hfam'.2.1
  have hPhyp : KcThm16.HypP N A₀ A₁ (lam 1) := hP_thm N hNP (by omega) (lam 1) hlam1_P hlam1_hi
  have hfl := MinRed.family_large hfam' hB₀'2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam' (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVpos : 0 < KcThm16.Vmass N k lam := lt_of_lt_of_le (by positivity) hVi.2.1
  have hinvV : ‖(1 / (KcThm16.Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  have hM₁2 : 2 ≤ M₁ := by exact_mod_cast le_trans h2Nδ hM₁
  have hM₂2 : 2 ≤ M₂ := by exact_mod_cast le_trans h2Nδ hM₂
  have hM₁N_le : M₁ ≤ N := by
    have : (M₁ : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast (show 1 ≤ M₂ by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) M₁]
    exact_mod_cast this
  set T : ℝ := L ^ Z with hTdef
  have hT4 : 4 ≤ T := by
    have h1 : L ^ (1 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    rw [Real.rpow_one] at h1; linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hMaj_int : ∫ t in (-T)..T, perronMaj L t ≤ (2 * Z + 5) * Real.log L := by
    have h1 := integral_perronMaj_le hL2 hT1
    have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
    linarith
  have hKint_all : ∀ a, ∫ t in (-T)..T,
      ‖KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t‖ ≤
        (2 * Z + 5) * Real.log L := by
    intro a
    have hαp : (0 : ℝ) < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast (hu a).1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast (hu a).2.1
      linarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
      ((KcThm16Perron.continuous_perronKernel hαp hαβ).norm.intervalIntegrable (-T) T)
      ((perronMaj_continuous hL0).intervalIntegrable (-T) T)
      (fun t _ => norm_perronKernel_le_perronMaj rfl hL2 (by omega) (hu a).1 (hu a).2.1 (hu a).2.2 t)
    exact hmono.trans hMaj_int
  -- Family reciprocal sum ≤ 6^k and a ≤ 2 N T^(-1/2)
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm16.markSet N k lam i) (KcThm16.markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hfam' (by linarith) (by omega) hij
  have hVsum_le : ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ) ≤ (6 : ℝ) ^ k := by
    have hsub : Fam ⊆ (Fintype.piFinset (KcThm16.markSet N k lam)).image (fun f => ∏ i : Fin k, f i) := by
      intro a ha
      obtain ⟨f, hf, rfl⟩ := (MinRed.inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
    have hinj : Set.InjOn (fun f : Fin k → ℕ => ∏ i : Fin k, f i)
        (Fintype.piFinset (KcThm16.markSet N k lam) : Set (Fin k → ℕ)) := by
      intro f hf g hg heq
      have hf' := Fintype.mem_piFinset.mp hf
      have hg' := Fintype.mem_piFinset.mp hg
      have hpr_f : ∀ i, (f i).Prime := fun i => (MinRed.mem_markSet.mp (hf' i)).2.1
      have hpr_g : ∀ i, (g i).Prime := fun i => (MinRed.mem_markSet.mp (hg' i)).2.1
      funext i
      have hdvd : f i ∣ ∏ j : Fin k, g j := by
        dsimp only at heq
        rw [← heq]
        exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := (hpr_f i).prime.exists_mem_finset_dvd hdvd
      have hfeq : f i = g j := (Nat.prime_dvd_prime_iff_eq (hpr_f i) (hpr_g j)).mp hj
      by_contra hne
      have hij : i ≠ j := fun h => hne (h ▸ hfeq)
      exact Finset.disjoint_left.mp (hdisj i j hij) (hf' i) (hfeq ▸ hg' j)
    set imgA : Finset ℕ := (Fintype.piFinset (KcThm16.markSet N k lam)).image (fun f => ∏ i : Fin k, f i)
    calc ∑ a ∈ Fam, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ imgA, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ f ∈ Fintype.piFinset (KcThm16.markSet N k lam), ∏ i : Fin k, (1 : ℝ) / (f i : ℝ) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
      _ = KcThm16.Vmass N k lam := by
          unfold KcThm16.Vmass
          exact (Finset.prod_univ_sum (t := KcThm16.markSet N k lam)
            (f := fun _ p => (1 : ℝ) / (p : ℝ))).symm
      _ ≤ (6 : ℝ) ^ k := hVi.2.2
  have ha_small : ∀ a ∈ Fam, (a : ℝ) ≤ 2 * (N : ℝ) * T ^ (-(1 : ℝ) / 2) := by
    intro a ha
    have h1 := (inA_bounds hfam' (by linarith) (by omega) (Finset.mem_filter.mp ha).2).2
    have hlamk : lam k ≤ L ^ θ₂ := hfam'.2.1
    have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (3 / 2 : ℝ) * L ^ θ₂ := by
      have hpow : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := by
        intro i
        have hstep : ∀ (d m : ℕ), 1 ≤ m → m + d ≤ k → lam m ≤ (1 / 7 : ℝ) ^ d * lam (m + d) := by
          intro d
          induction d with
          | zero => intro m _ _; simp
          | succ d ih =>
            intro m hm hmd
            have h7 := hfam'.2.2 m hm (by omega)
            have hs := ih (m + 1) (by omega) (by omega)
            rw [show m + 1 + d = m + (d + 1) by omega] at hs
            have h1' : lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := by linarith
            calc lam m ≤ (1 / 7 : ℝ) * ((1 / 7 : ℝ) ^ d * lam (m + (d + 1))) :=
                  h1'.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
              _ = (1 / 7 : ℝ) ^ (d + 1) * lam (m + (d + 1)) := by rw [pow_succ']; ring
        have h := hstep (k - 1 - (i : ℕ)) ((i : ℕ) + 1) (by omega) (by omega)
        rwa [show (i : ℕ) + 1 + (k - 1 - (i : ℕ)) = k by omega] at h
      have hgeom : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) ≤ 3 / 2 := by
        have hbij : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) =
            ∑ j ∈ Finset.range k, (1 / 7 : ℝ) ^ j := by
          refine Finset.sum_bij (fun i _ => k - 1 - (i : ℕ))
            (fun i _ => Finset.mem_range.mpr (by omega))
            (fun i₁ _ i₂ _ h => by ext; omega)
            (fun j hj => ⟨⟨k - 1 - j, by have := Finset.mem_range.mp hj; omega⟩,
              Finset.mem_univ _, by change k - 1 - (k - 1 - j) = j; have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ => rfl)
        rw [hbij, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 7) k]
      have hlamk_nn : 0 ≤ lam k :=
        (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le.trans
          (MinRed.lam_one_le hfam' (by linarith) (by omega) k hk le_rfl)
      calc ∑ i : Fin k, lam ((i : ℕ) + 1)
          ≤ (∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ))) * lam k := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hpow i
        _ ≤ (3 / 2 : ℝ) * L ^ θ₂ := mul_le_mul hgeom hlamk hlamk_nn (by norm_num)
    have ha_exp : (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) :=
      h1.trans (Real.exp_le_exp.mpr (by linarith))
    have hT_eq : T ^ (-(1 : ℝ) / 2) = (L ^ (Z / 2))⁻¹ := by
      rw [hTdef, ← Real.rpow_mul hL0.le, show Z * (-(1 : ℝ) / 2) = -(Z / 2) by ring,
        Real.rpow_neg hL0.le]
    rw [hT_eq, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    exact (mul_le_mul_of_nonneg_right ha_exp (Real.rpow_nonneg hL0.le _)).trans ha_N_bd
  -- Decompose via truncated Perron
  set Iy : ℕ → ℕ → ℂ := fun a v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
      ((v : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))
  have hint_a : ∀ a (v : ℕ), 1 ≤ v → IntervalIntegrable
      (fun t : ℝ => KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
        ((v : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) volume (-T) T := by
    intro a v hv
    have hαp : (0 : ℝ) < (u₁ a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ u₁ a := by exact_mod_cast (hu a).1
      linarith
    have hαβ : (u₁ a : ℝ) - 1 / 2 ≤ (u₂ a : ℝ) + 1 / 2 := by
      have : (u₁ a : ℝ) ≤ u₂ a := by exact_mod_cast (hu a).2.1
      linarith
    apply Continuous.intervalIntegrable
    simp only [Complex.ofReal_natCast]
    exact (KcThm16Perron.continuous_perronKernel hαp hαβ).mul (cont_cpow_nat v hv)
  -- Swap integral to outside
  let w_t : ℝ → ℕ → ℂ := fun t a =>
    ((σ a : ℝ) : ℂ) * KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t /
      ((perronMaj L t : ℝ) : ℂ)
  have hwt_norm : ∀ t a, ‖w_t t a‖ ≤ 1 := by
    intro t a
    have hMpos : 0 < perronMaj L t := perronMaj_pos hL0 t
    dsimp only [w_t]
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hMpos, div_le_one hMpos]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hσ a)).trans
      (norm_perronKernel_le_perronMaj rfl hL2 (by omega) (hu a).1 (hu a).2.1 (hu a).2.2 t)
  have hswap : (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              Iy a (m * n) =
      ∫ t in (-T)..T, ((perronMaj L t : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          (α₀ m * (m : ℂ) ^ (Complex.I * (t : ℂ))) * (β n * (n : ℂ) ^ (Complex.I * (t : ℂ))) *
            GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
    let term : ℕ → ℕ → ℕ → ℝ → ℂ := fun a m n t =>
      (1 / (KcThm16.Vmass N k lam : ℂ)) * (σ a : ℂ) *
        (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
        (KcThm16Perron.perronKernel ((u₁ a : ℝ) - 1 / 2) ((u₂ a : ℝ) + 1 / 2) t *
          (((m * n : ℕ) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)))
    have hpt : ∀ t : ℝ,
        ((perronMaj L t : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (α₀ m * (m : ℂ) ^ (Complex.I * (t : ℂ))) * (β n * (n : ℂ) ^ (Complex.I * (t : ℂ))) *
              GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
        ∑ a ∈ Fam, ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          term a m n t := by
      intro t
      have hMne : ((perronMaj L t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (perronMaj_pos hL0 t).ne'
      rw [Finset.mul_sum]
      have h1 : ∀ m ∈ Finset.Icc (M₁ + 1) (2 * M₁),
          ((perronMaj L t : ℝ) : ℂ) * ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (α₀ m * (m : ℂ) ^ (Complex.I * (t : ℂ))) * (β n * (n : ℂ) ^ (Complex.I * (t : ℂ))) *
              GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
          ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), ∑ a ∈ Fam, term a m n t := by
        intro m _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold GextW
        by_cases hlt : m * n < N
        · have hpos : (0 : ℤ) < (N : ℤ) - (m : ℤ) * (n : ℤ) := by omega
          have htoNat : ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat = N - m * n := by omega
          rw [ite_eq_left hpos, htoNat]
          have hfilt : (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ N - m * n) =
              Fam.filter (fun a => a ∣ N - m * n) := by
            ext a; simp only [Fam, Finset.mem_filter, and_assoc]
          rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [term, w_t]
          by_cases hd : a ∣ N - m * n
          · have hcpow : (((m * n : ℕ) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)) =
                (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)) := by
              rw [Nat.cast_mul, Complex.ofReal_mul,
                Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n),
                Complex.ofReal_natCast, Complex.ofReal_natCast]
            rw [ite_eq_left hd, ite_eq_left ⟨hlt, hd⟩, hcpow]
            field_simp [hMne]
          · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2)]; simp
        · have hnpos : ¬ (0 : ℤ) < (N : ℤ) - (m : ℤ) * (n : ℤ) := by omega
          rw [ite_eq_right hnpos, mul_zero, mul_zero]
          symm
          exact Finset.sum_eq_zero fun a _ => by
            dsimp only [term]; rw [ite_eq_right (fun h => hlt h.1)]; simp
      rw [Finset.sum_congr rfl h1]
      trans ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ a ∈ Fam, ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          term a m n t
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    simp_rw [hpt]
    have hint_t : ∀ a, ∀ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∀ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        IntervalIntegrable (term a m n) volume (-T) T := by
      intro a m hm n hn
      have hmn : 1 ≤ m * n := Nat.mul_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
        (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (hint_a a (m * n) hmn).const_mul _
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [intervalIntegral.integral_finsetSum]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [term, Iy]
          rw [intervalIntegral.integral_const_mul]; ring
        · exact fun n hn => hint_t a m hm n hn
      · intro m hm
        have heq : (fun x => ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), term a m n x) =
            ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), term a m n := by
          ext t; simp only [Finset.sum_apply]
        rw [heq]
        exact IntervalIntegrable.sum (Finset.Icc (M₂ + 1) (2 * M₂)) (fun n => hint_t a m hm n)
    · intro a _
      have heq : (fun t => ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁),
            ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), term a m n t) =
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁),
            ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), term a m n := by
        ext t; simp only [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum (Finset.Icc (M₁ + 1) (2 * M₁)) (fun m hm =>
        IntervalIntegrable.sum (Finset.Icc (M₂ + 1) (2 * M₂)) (fun n hn => hint_t a m hm n hn))
  -- Bound twisted inner sum for every |t| ≤ T via prop103_i_complex_weighted
  set B_main : ℝ := K₁ * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
    L ^ (-E / 2) * KcThm16.varsigma N c with hBmaindef
  have hBmain0 : 0 ≤ B_main := by rw [hBmaindef]; positivity
  have htwist_bd : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          (α₀ m * (m : ℂ) ^ (Complex.I * (t : ℂ))) * (β n * (n : ℂ) ^ (Complex.I * (t : ℂ))) *
            GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤ B_main := by
    intro t ht
    set α_t : ℕ → ℂ := fun m => α₀ m * (m : ℂ) ^ (Complex.I * (t : ℂ))
    set β_t : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (Complex.I * (t : ℂ))
    have hran : KcThm16.Ranges103 N δ γ₀ M₁ M₂ (a₁ - 1) b₁ M₂ (2 * M₂) :=
      ⟨hM₁, hM₂, hXlo, hXhi, by omega, by omega, hb₁, le_rfl, by omega, le_rfl⟩
    have hLC1 : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    have hco : KcThm16.CoeffsRough N C ζ (a₁ - 1) b₁ M₂ (2 * M₂) α_t β_t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only [α_t, α₀]
        by_cases hcond : m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)
        · rw [ite_eq_left hcond, norm_mul]
          have hm1 : 0 < m := by have := (Finset.mem_Icc.mp hcond.1).1; omega
          rw [norm_cpow_It hm1 t, mul_one, Complex.norm_intCast]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hLC1
        · rw [ite_eq_right hcond, zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
      · intro n
        dsimp only [β_t]
        by_cases hn0 : n = 0
        · subst hn0; rw [hβs 0 (by omega), zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
        · rw [norm_mul, norm_cpow_It (Nat.pos_of_ne_zero hn0) t, mul_one]; exact hβ n
      · intro m hnot
        dsimp only [α_t, α₀]
        have hnot' : ¬ (m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
          rintro ⟨hI, hcop, hrough⟩
          have hmI := Finset.mem_Icc.mp hI
          have hm2 : 2 ≤ m := by omega
          exact hnot ⟨by omega, hmI.2, (rough_iff hm2).mpr hrough, hcop⟩
        rw [ite_eq_right hnot', zero_mul]
      · intro n hnot
        dsimp only [β_t]
        have hβ0 : β n = 0 := by
          apply hβs n
          rintro ⟨hn1, hn2, hcop, hrough⟩
          have hn_two : 2 ≤ n := by omega
          exact hnot ⟨by omega, hn2, (rough_iff hn_two).mpr hrough, hcop⟩
        rw [hβ0, zero_mul]
    have hMcond : GoldbachCor110.CondMFull N A₀ A₁ M₁ α_t :=
      hM_thm N hNM M₁ a₁ b₁ hM₁ hM₁N_le (by omega) hb₁ t ht
    have h103 := h103i N hN₁ lam hfam M₁ M₂ (a₁ - 1) b₁ M₂ (2 * M₂) hran α_t β_t hco hMcond hPhyp
      (w_t t) (hwt_norm t) c hc
    have hsum_eq : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          α_t m * β_t n * GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
        ∑ m ∈ Finset.Ioc (a₁ - 1) b₁, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          α_t m * β_t n * GextW N k lam (w_t t) c ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
      have hIoc2 : Finset.Ioc M₂ (2 * M₂) = Finset.Icc (M₂ + 1) (2 * M₂) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hsub1 : Finset.Ioc (a₁ - 1) b₁ ⊆ Finset.Icc (M₁ + 1) (2 * M₁) := fun m hm => by
        have := Finset.mem_Ioc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hIoc2]; symm
      refine Finset.sum_subset hsub1 fun m _ hnot => Finset.sum_eq_zero fun n _ => ?_
      have hnot_in : m ∉ Finset.Icc a₁ b₁ := fun hI =>
        hnot (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩)
      have hα0 : α₀ m = 0 := by dsimp only [α₀]; rw [ite_eq_right (fun h => hnot_in h.1)]
      simp [α_t, hα0]
    rw [hsum_eq]; exact h103
  -- Bound main Perron integral
  have hmain_int : ‖(1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              Iy a (m * n)‖ ≤ (2 * Z + 5) * Real.log L * B_main := by
    rw [hswap]
    calc ‖∫ t in (-T)..T, ((perronMaj L t : ℝ) : ℂ) * _‖
        ≤ ∫ t in (-T)..T, perronMaj L t * B_main := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (((perronMaj_continuous hL0).mul continuous_const).intervalIntegrable _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (perronMaj_pos hL0 t)]
          exact mul_le_mul_of_nonneg_left (htwist_bd t hta) (perronMaj_pos hL0 t).le
      _ = (∫ t in (-T)..T, perronMaj L t) * B_main := intervalIntegral.integral_mul_const _ _
      _ ≤ ((2 * Z + 5) * Real.log L) * B_main := mul_le_mul_of_nonneg_right hMaj_int hBmain0
  -- Bound truncation error
  have hα0_le : ∀ m, ‖α₀ m‖ ≤ 1 := fun m => by
    dsimp only [α₀]; split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have herr_raw := perron_error_sum_weighted_le (M₁ := M₁) (M₂ := M₂) hN16 hu hσ hT4
    hinvV hVsum_le ha_small hα0_le hβ hc hKint_all (by positivity)
  have herr_bd : ‖(1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))‖ ≤
      ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) *
        ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
    refine herr_raw.trans ?_
    have hK1 : (2 * Z + 5) * Real.log L + 1 ≤ (2 * Z + 6) * Real.log L := by linarith
    have hpow1 : L ^ C * (L ^ 5 * T ^ (-(1 : ℝ) / 4)) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 5,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; push_cast; linarith)
    have hpow2 : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 3,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; push_cast; linarith)
    have hpow2' : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L :=
      hpow2.trans (le_mul_of_one_le_right (by positivity) hlogL1)
    have hsum2 : L ^ C * (256 * (6 : ℝ) ^ k * ((2 * Z + 5) * Real.log L + 1) * L ^ 5 *
          T ^ (-(1 : ℝ) / 4) + 8 * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8) * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
      have t1 : L ^ C * (256 * (6 : ℝ) ^ k * ((2 * Z + 5) * Real.log L + 1) * L ^ 5 *
            T ^ (-(1 : ℝ) / 4)) ≤
          256 * (6 : ℝ) ^ k * (2 * Z + 6) * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
        calc _ = 256 * (6 : ℝ) ^ k * ((2 * Z + 5) * Real.log L + 1) * (L ^ C * (L ^ 5 * T ^ (-(1 : ℝ) / 4))) := by ring
          _ ≤ 256 * (6 : ℝ) ^ k * ((2 * Z + 6) * Real.log L) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by gcongr
          _ = _ := by ring
      have t2 : L ^ C * (8 * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
          8 * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
        calc _ = 8 * (L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
          _ ≤ 8 * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by gcongr
      rw [mul_add]; linarith
    calc (30 : ℝ) ^ k * L ^ C * (N : ℝ) * _
        = (30 : ℝ) ^ k * (N : ℝ) * (L ^ C * (256 * (6 : ℝ) ^ k * ((2 * Z + 5) * Real.log L + 1) *
            L ^ 5 * T ^ (-(1 : ℝ) / 4) + 8 * L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
      _ ≤ (30 : ℝ) ^ k * (N : ℝ) * ((256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8) *
            (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L)) := by gcongr
      _ = ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) * 1 * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by ring
      _ ≤ ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) *
            ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
  -- Combine main integral and truncation error
  have hdecomp : (1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a ∧ m * n < N ∧ a ∣ (N - m * n) then
              α₀ m * β n * c ((N - m * n) / a) else 0) =
      ((1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              Iy a (m * n)) -
      ((1 / (KcThm16.Vmass N k lam : ℂ)) *
        ∑ a ∈ Fam, (σ a : ℂ) *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            (if m * n < N ∧ a ∣ (N - m * n) then α₀ m * β n * c ((N - m * n) / a) else 0) *
              (Iy a (m * n) - (if u₁ a ≤ m * n ∧ m * n ≤ u₂ a then (1 : ℂ) else 0))) := by
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : u₁ a ≤ m * n ∧ m * n ≤ u₂ a <;> by_cases h2 : m * n < N ∧ a ∣ (N - m * n)
    · simp only [h1, h2, and_self, ite_true]; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hdecomp]
  have hK1_le : (2 * Z + 5) * K₁ ≤ K := le_trans (le_max_left _ _) (by rw [hKdef]; linarith)
  have hK2_le : (30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8) ≤ K :=
    le_trans (le_max_right _ _) (by rw [hKdef]; linarith)
  calc ‖_ - _‖
      ≤ (2 * Z + 5) * Real.log L * B_main +
          ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) *
            ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L :=
        (norm_sub_le _ _).trans (add_le_add hmain_int herr_bd)
    _ = ((2 * Z + 5) * K₁) * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        ((30 : ℝ) ^ k * (256 * (6 : ℝ) ^ k * (2 * Z + 6) + 8)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by rw [hBmaindef]; ring
    _ ≤ K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * KcThm16.varsigma N c * Real.log L +
        K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
    _ = K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * (KcThm16.varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by ring

end GoldbachCor112

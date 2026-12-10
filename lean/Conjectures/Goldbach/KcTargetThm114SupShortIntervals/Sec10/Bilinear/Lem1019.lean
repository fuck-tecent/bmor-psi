import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem1019Core
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem109
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem23Fork
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.VLowerFork
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017A

/-! Block (b), KTb2: **Lemma 10.19** (`KcSec10.Lem1019Stmt`) from Proposition 10.17
(`KcThm114.Prop1017AStmt`) and the single-`N` engine `lem1019At`.  The twisted sequences
`twA`, `twB` satisfy the hypotheses of Proposition 10.17 uniformly in the height: the
coefficient bounds directly, `M+_tw` by Lemma 10.9 (`lem109`), Hypothesis P by the
premise-free fork of Lemma 2.3.  The cells outside `A` are replaced by `(0, 0)`. -/

namespace KcSec10.Bil

open Finset Complex
open Classical

/-- The cells, extended by `(0, 0)` outside `A`. -/
noncomputable def cellExt (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (a : ℕ) : ℝ × ℝ :=
  if a ∈ KcThm114.Aset N k lam then T a else ((0 : ℝ), (0 : ℝ))

theorem cellExt_eq {N k : ℕ} {lam : ℕ → ℝ} {T : ℕ → ℝ × ℝ} {a : ℕ}
    (ha : a ∈ KcThm114.Aset N k lam) : cellExt N k lam T a = T a := by
  unfold cellExt; rw [if_pos ha]

theorem cellExt_isCells (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Pm Pp l : ℝ)
    (hPm : 0 ≤ Pm) (hPp : Pp ≤ (N : ℝ)) (hl : 0 < l) (hlT : l ≤ Pp - Pm)
    (hT : ∀ a ∈ KcThm114.Aset N k lam, Pm ≤ (T a).1 ∧ (T a).2 ≤ Pp ∧ (T a).2 - (T a).1 = l) :
    KcThm114.IsCells N l (cellExt N k lam T) := by
  refine ⟨hl, by linarith, ?_⟩
  intro a
  by_cases ha : a ∈ KcThm114.Aset N k lam
  · rw [cellExt_eq ha]
    obtain ⟨h1, h2, h3⟩ := hT a ha
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold cellExt; rw [if_neg ha]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · exact Nat.cast_nonneg N
    · simp only [sub_self]; exact hl.le

theorem twA_eq_lem109 (N : ℕ) (ζ : ℝ) (x₁ x₂ M₁ : ℕ) (t : ℝ) :
    twA N ζ x₁ x₂ M₁ t = (fun m => if x₁ < m ∧ m ≤ x₂ then
      nuc N ζ m * ((m : ℂ) / (M₁ : ℂ)) ^ (-(-(Complex.I * (t : ℂ)))) else 0) := by
  funext m; unfold twA; rw [neg_neg]

set_option maxHeartbeats 4000000 in
/-- **Lemma 10.19**, from Proposition 10.17 (`Prop1017AStmt`). -/
theorem lem1019_of (hP : KcThm114.Prop1017AStmt) : Lem1019Stmt := by
  intro hW θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ1 hι hθι hϱ δ C E d₁ hδ hδ' hC hE hd₁ roughβ F hF k hk1 hk2
  have hW' := hW
  obtain ⟨β₀, hβ₀, -⟩ := hW
  obtain ⟨A₀, A₁, B₁, hA₀, hA₁, hB₁, hA₀F, hrest⟩ :=
    hP θ₂ ζ ι ϱ hθ₂ hθ₂' hθζ hζ1 hι hθι hϱ δ C E d₁ hδ hδ' hC hE hd₁ roughβ hF k hk1 hk2
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      rw [h0] at hk1
      simp only [Nat.cast_zero, mul_zero] at hk1
      have : 0 < ϱ := by linarith
      linarith
    · exact h0
  set Bh : ℝ := (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) with hBh
  refine ⟨A₀, max B₁ (max 2 Bh), hA₀, hA₀F, le_max_of_le_right (le_max_left _ _), ?_⟩
  intro γ₀ hγ₀ hγ₀' B hB Z hZ
  have hBB₁ : B₁ ≤ B := le_trans (le_max_left _ _) hB
  have hB2 : 2 ≤ B := le_trans (le_max_of_le_right (le_max_left _ _)) hB
  have hBA : Bh ≤ B := le_trans (le_max_of_le_right (le_max_right _ _)) hB
  obtain ⟨Csq, hCsq, N₁, hN₁⟩ := hrest γ₀ hγ₀ hγ₀' B hBB₁
  obtain ⟨C', hC', N₂, hN₂⟩ := lem1019At θ₂ C E δ Z d₁ hθ₂ hθ₂' hC hE hδ hZ hd₁ k hk B hB2 Csq hCsq
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨N₃, hN₃⟩ := lem109 hW' δ ζ A₀ A₁ hδ hζ0 hζ1 hA₀ hA₁
  obtain ⟨N₄, hN₄⟩ := L23.lem23NoZF β₀ hβ₀ A₀ A₁ θ₂ hA₀ hA₁ hθ₂ hθ₂'
  obtain ⟨N₅, hN₅⟩ := KcThm26.KTbFork.vLowerNoZF θ₂ hθ₂ hθ₂'
  obtain ⟨N₆, hN₆⟩ := lem1019_asym k θ₂ C δ Z (by linarith) hδ
  refine ⟨C', hC', max (max N₁ N₂) (max (max N₃ N₄) (max N₅ N₆)), ?_⟩
  intro N hN lam hfam M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hX hX' hx₁ hx₂ hy₁ hy₂ β hβ hβs hβr
    Pm Pp l T hPm hPmp hPp hl hlT hd hT I hI c sc hc hsc
  have hN1' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3' : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hN
  have hN4' : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hN
  have hN5' : N₅ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  have hN6' : N₆ ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  obtain ⟨hL3, hlogL, hN16, -, hLL, -⟩ := hN₆ N hN6'
  have hN3 : 3 ≤ N := by omega
  haveI : NeZero N := ⟨by omega⟩
  set L := Real.log (N : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogL0 : 0 ≤ Real.log L := by linarith
  obtain ⟨hfam1, hfamk, hfam7⟩ := hfam
  have hlam1 : 0 < lam 1 := by
    have : 0 < B * Real.log L := by positivity
    linarith
  have hadm : Adm k lam := ⟨hlam1, hfam7⟩
  -- the height
  set W : ℝ := Z + 4 * (k : ℝ) + 40 with hW
  have hTN : L ^ W ≤ (N : ℝ) := by
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have : W * Real.log L ≤ L := by nlinarith
    calc L ^ W = Real.exp (W * Real.log L) := by rw [Real.rpow_def_of_pos hLpos]; ring_nf
      _ ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = N := by rw [hLdef, Real.exp_log hNpos]
  -- sizes
  have hM₁1 : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow hNr1 hδ.le) hM₁
  have hM₂1 : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow hNr1 hδ.le) hM₂
  have hM₁pos : 0 < M₁ := by exact_mod_cast (show (0 : ℝ) < M₁ by linarith)
  have hM₂pos : 0 < M₂ := by exact_mod_cast (show (0 : ℝ) < M₂ by linarith)
  have hM₁N : (M₁ : ℝ) ≤ N := by
    have : (M₁ : ℝ) * 1 ≤ (M₁ : ℝ) * M₂ := mul_le_mul_of_nonneg_left hM₂1 (by positivity)
    linarith
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  -- Hypothesis P
  have hPhyp : KcThm26.HypP N A₀ A₁ (lam 1) := by
    intro κ hκ hκ' _ χ hχ t ht P₀ hP1 hP2 u' v' hu' hv'
    rcases lt_or_ge v' u' with hvu | huv
    · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
      have hP0 : 0 ≤ P₀ := le_trans (by positivity) hP1
      positivity
    have hlamA : Bh * Real.log L ≤ lam 1 :=
      le_trans (mul_le_mul_of_nonneg_right hBA hlogL0) hfam1
    have hlamk : lam 1 ≤ L ^ θ₂ := by
      rcases Nat.lt_or_ge 1 k with h | h
      · have := lam_mono hadm 1 k le_rfl h le_rfl; linarith
      · have : k = 1 := by omega
        rw [this] at hfamk; exact hfamk
    have := hN₄ N hN4' hN3 (lam 1) hlamA hlamk κ hκ hκ' χ hχ t ht P₀ hP1 hP2 u' v' huv hu' hv'
    refine le_of_eq_of_le ?_ this
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [L23.cpow_It_exp p hp' t]
  have hVl := hN₅ N hN5' k lam
    ⟨le_trans (mul_le_mul_of_nonneg_right hB2 hlogL0) hfam1, hfamk, hfam7⟩
  have hcells := cellExt_isCells N k lam T Pm Pp l hPm hPp hl0 hlT hT
  have hT' : ∀ a ∈ KcThm114.Aset N k lam, Pm ≤ (cellExt N k lam T a).1 ∧
      (cellExt N k lam T a).2 ≤ Pp ∧ (cellExt N k lam T a).2 - (cellExt N k lam T a).1 = l := by
    intro a ha; rw [cellExt_eq ha]; exact hT a ha
  have hI' : ∀ a ∈ KcThm114.Aset N k lam,
      (cellExt N k lam T a).1 ≤ (I a).1 ∧ (I a).2 ≤ (cellExt N k lam T a).2 := by
    intro a ha; rw [cellExt_eq ha]; exact hI a ha
  refine hN₂ N hN2' lam ⟨hfam1, hfamk, hfam7⟩ hVl ζ M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hX' hx₁ hx₂
    hy₁ hy₂ β hβ Pm Pp l (cellExt N k lam T) hPm hPmp hPp hl hlT hd hT' ?_ I hI' c sc hc hsc
  intro υ₁ hυ hυ1 hυd t ht h hh Y hY hvan
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow (by linarith) hC.le
  have hcoef : KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      unfold twA
      split_ifs with hm
      · rw [norm_mul, norm_natDiv_cpow_It (by omega) hM₁pos t, mul_one]
        exact le_trans (norm_nuc_le' N ζ m) hLC
      · simp only [norm_zero]; positivity
    · intro n
      unfold twB
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hβs n (fun h' => by omega), zero_mul, norm_zero]; positivity
      · rw [norm_mul, norm_natDiv_cpow_It hn hM₂pos t, mul_one]
        exact hβ n
    · intro m hm
      unfold twA
      split_ifs with h'
      · rw [nuc, if_neg, zero_mul]
        rintro ⟨h1, h2⟩
        exact hm ⟨h'.1, h'.2, h1, h2⟩
      · rfl
    · intro n hn
      unfold twB
      rw [hβs n hn, zero_mul]
  have hrough : roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → twB β M₂ t n = 0 := by
    intro hr n hn
    unfold twB
    rw [hβr hr n hn, zero_mul]
  have hMP : KcThm114.MPlusTw N A₀ A₁ M₁ (twA N ζ x₁ x₂ M₁ t) := by
    rw [twA_eq_lem109]
    refine hN₃ N hN3' M₁ x₁ x₂ hM₁ hM₁N hx₁ hx₂ (-(Complex.I * (t : ℂ))) ?_ ?_ ?_
    · simp
    · simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_self, neg_zero]
      positivity
    · simp only [neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
        abs_neg]
      linarith
  exact hN₁ N hN1' lam ⟨hfam1, hfamk, hfam7⟩ M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hX hX' hx₁ hx₂ hy₁ hy₂
    (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) hcoef hrough hMP hPhyp l (cellExt N k lam T) hcells
    Y hY υ₁ hυ hυ1 hυd h hh hvan

end KcSec10.Bil

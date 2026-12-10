import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.PerronW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Struct
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3Core
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3Cells
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step3Sum

/-! **Proposition 10.17, Step 3: the major arcs with the cells inside.**  From (10.16)
(`KcSec10.MajW.MajWStmt`, with the exponent `E + 2`) and two truncated Perron formulas of
height `N^10`: `|Q^maj_{Y,T}| ≪ X Y L^(-E)` for the weight `cellTW U T`, uniformly in the set
`U` and the system of cells.  Block (e), owner KTe. -/

namespace KcSec10.Cells

open Complex Finset Filter
open Classical

lemma card_sIdx_le (N k : ℕ) (lam : ℕ → ℝ) (x₁ x₂ y₁ y₂ M₁ M₂ Y : ℕ) (hY : 1 ≤ Y)
    (hx : x₂ ≤ 2 * M₁) (hy : y₂ ≤ 2 * M₂) :
    ((sIdx N k lam (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) Y).card : ℝ) ≤
      (4 * (Y : ℝ)) ^ 2 * (2 * (M₁ : ℝ)) ^ 2 * (2 * (M₂ : ℝ)) ^ 2 := by
  unfold sIdx
  simp only [Finset.card_product]
  have hA : ((KcThm26.AY N k lam Y).card : ℝ) ≤ 4 * Y := by
    have h1 : (KcThm26.AY N k lam Y).card ≤ (Finset.Icc Y (4 * Y)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at h1
    have : ((4 * Y + 1 - Y : ℕ) : ℝ) ≤ 4 * Y := by
      rw [Nat.cast_sub (by omega)]; push_cast; have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
      linarith
    exact le_trans (by exact_mod_cast h1) this
  have hX : ((Finset.Ioc x₁ x₂).card : ℝ) ≤ 2 * M₁ := by
    rw [Nat.card_Ioc]; have : x₂ - x₁ ≤ 2 * M₁ := by omega
    exact_mod_cast this
  have hYc : ((Finset.Ioc y₁ y₂).card : ℝ) ≤ 2 * M₂ := by
    rw [Nat.card_Ioc]; have : y₂ - y₁ ≤ 2 * M₂ := by omega
    exact_mod_cast this
  push_cast
  have h0 : (0 : ℝ) ≤ (KcThm26.AY N k lam Y).card := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (Finset.Ioc x₁ x₂).card := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (Finset.Ioc y₁ y₂).card := Nat.cast_nonneg _
  have e1 := mul_le_mul hA hA h0 (by positivity)
  have e2 := mul_le_mul hX hX h1 (by positivity)
  have e3 := mul_le_mul hYc hYc h2 (by positivity)
  calc _ = ((KcThm26.AY N k lam Y).card : ℝ) * (KcThm26.AY N k lam Y).card *
        (((Finset.Ioc x₁ x₂).card : ℝ) * (Finset.Ioc x₁ x₂).card) *
        (((Finset.Ioc y₁ y₂).card : ℝ) * (Finset.Ioc y₁ y₂).card) := by ring
    _ ≤ (4 * (Y : ℝ)) * (4 * Y) * ((2 * (M₁ : ℝ)) * (2 * M₁)) * ((2 * (M₂ : ℝ)) * (2 * M₂)) := by
        gcongr
    _ = _ := by ring

lemma norm_Gt_le (N : ℕ) (η ψ : ℝ → ℝ) (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (A₀ : ℝ) (α β : ℕ → ℂ) (K : ℝ)
    (hα : ∀ m, ‖α m‖ ≤ K) (hβ : ∀ n, ‖β n‖ ≤ K) (Y : ℕ) (U : Finset ℕ)
    (i : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ‖Gt N η ψ A₀ α β Y U i‖ ≤ K ^ 4 := by
  unfold Gt
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (hα 0)
  have hs : ∀ a, 0 ≤ KcSec10.W.setInd U a ∧ KcSec10.W.setInd U a ≤ 1 := fun a =>
    KcSec10.W.zero_one_mem_Icc (KcSec10.W.setInd_mem U a)
  have hr : ‖(((KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 * η ((i.1 : ℝ) / (Y : ℝ)) *
      η ((i.2.1 : ℝ) / (Y : ℝ)) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have a1 := hs i.1; have a2 := hs i.2.1
    have a3 := hη ((i.1 : ℝ) / (Y : ℝ)); have a4 := hη ((i.2.1 : ℝ) / (Y : ℝ))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1.1 a2.1) a3.1) a4.1)]
    have : KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 ≤ 1 :=
      KcSec10.W.mul_le_one_aux a1.2 a2.1 a2.2
    have : KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 * η ((i.1 : ℝ) / (Y : ℝ)) ≤ 1 :=
      KcSec10.W.mul_le_one_aux this a3.1 a3.2
    exact KcSec10.W.mul_le_one_aux this a4.1 a4.2
  have hH := norm_Hmaj_le N ψ hψ A₀ Y ((i.2.1 : ℤ) * i.2.2.1 * i.2.2.2.2.1 -
    (i.1 : ℤ) * i.2.2.2.1 * i.2.2.2.2.2) i.1 i.2.1
  simp only [norm_mul, norm_star]
  have b1 := hα i.2.2.1; have b2 := hα i.2.2.2.1
  have b3 := hβ i.2.2.2.2.1; have b4 := hβ i.2.2.2.2.2
  have e := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hr b1 (norm_nonneg _)
    zero_le_one) b2 (norm_nonneg _) (by nlinarith)) b3 (norm_nonneg _) (by nlinarith [mul_nonneg hK hK]))
    b4 (norm_nonneg _) (by nlinarith [mul_nonneg (mul_nonneg hK hK) hK])) hH (norm_nonneg _)
    (by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK hK) hK) hK])
  calc _ ≤ 1 * K * K * K * K * 1 := e
    _ = K ^ 4 := by ring

/-- For an admissible family at a large `N`, the scales that meet `A` are at most `N`. -/
lemma Y_le_N {N k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ} (hF : KcThm26.Family N k lam B θ₂)
    (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2) (hθ₀ : 0 < θ₂) (hL20 : Real.exp 20 ≤ Real.log (N : ℝ))
    (hLk : (2 * (k : ℝ)) ^ 2 ≤ Real.log (N : ℝ)) (Y : ℕ)
    (hne : (KcThm26.AY N k lam Y).Nonempty) : (Y : ℝ) ≤ N := by
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL20
  have hL1 : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hlogL : 20 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have hA : KcSec10.Bil.Adm k lam := ⟨by have := hF.1; nlinarith, hF.2.2⟩
  obtain ⟨a, ha⟩ := hne
  have haA := (Finset.mem_filter.mp ha).2
  have hYa : (Y : ℝ) ≤ a := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; exact_mod_cast this
  have hexp := KcSec10.Bil.le_exp_Lam hA haA
  have hsum : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ k * Real.sqrt L := by
    have hlk : lam k ≤ Real.sqrt L := by
      have := hF.2.1
      refine this.trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hθ₂.le
    calc ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ ∑ _i : Fin k, Real.sqrt L := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine le_trans ?_ hlk
          rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
          · have h7 := KcSec10.Bil.lam_mono hA ((i : ℕ) + 1) k (by omega) h le_rfl
            have hp := KcSec10.Bil.lam_pos hA ((i : ℕ) + 1) (by omega) (by omega)
            linarith
          · have : (i : ℕ) + 1 = k := by omega
            rw [this]
      _ = k * Real.sqrt L := by simp
  have hsq : 2 * (k : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by positivity) hLpos.le]; exact hLk
  have h2 : 2 * ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ L := by
    have := Real.mul_self_sqrt hLpos.le
    nlinarith [Real.sqrt_nonneg L]
  have hN : Real.exp L = N := by
    have hN0 : (0 : ℝ) < N := by
      by_contra h; push Not at h
      have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
      simp only [L, this, Real.log_zero] at hLpos; linarith
    exact Real.exp_log hN0
  calc (Y : ℝ) ≤ a := hYa
    _ ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := hexp
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    _ = N := hN

/-- The size conditions on `N` used below hold eventually. -/
lemma eventually_step3 (k q : ℕ) (N₁ : ℕ) :
    ∀ᶠ N : ℕ in atTop, N₁ ≤ N ∧ 2 ≤ N ∧ Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (2 * (k : ℝ)) ^ 2 ≤ Real.log (N : ℝ) ∧
      30000 * Real.log (N : ℝ) ^ q ≤ (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ q / (1 * (N : ℝ) + 0)) atTop
      (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 q one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h4 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ q / (1 * (N : ℝ) + 0) ≤ 1 / 30000 :=
    hratio.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop 2,
    hlog.eventually (eventually_ge_atTop (Real.exp 20)),
    hlog.eventually (eventually_ge_atTop ((2 * (k : ℝ)) ^ 2)), h4] with N h1 h2 h3 h5 h6
  refine ⟨h1, h2, h3, h5, ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [one_mul, add_zero, div_le_iff₀ hN] at h6
  linarith

set_option maxHeartbeats 1000000 in
/-- **Proposition 10.17, Step 3.** -/
theorem step3_major (hMaj : KcSec10.MajW.MajWStmt) (θ₂ ζ : ℝ) (hθ₀ : 0 < θ₂) (hθ₁ : θ₂ < 1 / 2)
    (hθζ : θ₂ < ζ) (hζ : ζ < 1) (C E A₀ : ℝ) (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀)
    (η ψ : ℝ → ℝ) (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) (k : ℕ) (hk : 1 ≤ k)
    (B₀ : ℝ) (hB₀ : 2 ≤ B₀) (hB₀' : ((E + 2) + 17 * A₀ + 4 * C + 5) + 2 ≤ B₀)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
    KcThm26.HypP N A₀ ((E + 2) + 17 * A₀ + 4 * C + 5) (lam 1) →
    ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
      (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
      M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
    ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
      KcThm114.MPlusTw N A₀ ((E + 2) + 17 * A₀ + 4 * C + 5) M₁ α →
    ∀ Y : ℕ, 1 ≤ Y → (KcThm26.AY N k lam Y).Nonempty →
    ∀ (U : Finset ℕ) (l : ℝ) (T : ℕ → ℝ × ℝ), KcThm114.IsCells N l T →
      ‖KcSec10.W.QmajYw N k lam η ψ A₀ (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) α β Y
          (KcSec10.W.cellTW U T)‖ ≤
        C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) := by
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hMaj θ₂ ζ hθ₀ hθ₁ hθζ hζ C (E + 2) A₀ hC (by linarith) hA₀ η ψ
    hη hψ k hk B₀ hB₀ hB₀' δ hδ hδ'
  set q : ℕ := ⌈4 * C + E + 1⌉₊
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_step3 k q N₁)
  refine ⟨169 * C₀ + 1, by positivity, N₂, ?_⟩
  intro N _ hN lam hF hP M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hMN hx₁ hx₂ hy₁ hy₂ α β hco hα Y hY hne
    U l T hT
  obtain ⟨hN1, hN2, hL20, hLk, hLq⟩ := hN₂ N hN
  set L := Real.log (N : ℝ)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL1 : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have hM₁0 : 0 < M₁ := by
    have : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast lt_of_lt_of_le this hM₁
  have hηb : ∀ u, 0 ≤ η u ∧ η u ≤ 1 := hη.2.2
  have hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1 := hψ.2.2.2.2
  set Tt : ℝ := (N : ℝ) ^ (10 : ℝ)
  have hTt : Tt = (N : ℝ) ^ 10 := by simp only [Tt]; exact_mod_cast Real.rpow_natCast (N : ℝ) 10
  have hTpos : 0 < Tt := by rw [hTt]; positivity
  set ℓ := Real.log (2 * (N : ℝ) + 1)
  have hℓ : 0 < ℓ := Real.log_pos (by linarith)
  set I₁ := Finset.Ioc x₁ x₂
  set I₂ := Finset.Ioc y₁ y₂
  have hI₁ : ∀ m ∈ I₁, 1 ≤ m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hI₂ : ∀ n ∈ I₂, 1 ≤ n := fun n hn => by have := (Finset.mem_Ioc.mp hn).1; omega
  set s := sIdx N k lam I₁ I₂ Y
  have hmem : ∀ i ∈ s, 1 ≤ i.2.2.1 ∧ 1 ≤ i.2.2.2.1 ∧ 1 ≤ i.2.2.2.2.1 ∧ 1 ≤ i.2.2.2.2.2 ∧
      i.2.2.1 ≤ x₂ ∧ i.2.2.2.1 ≤ x₂ ∧ i.2.2.2.2.1 ≤ y₂ ∧ i.2.2.2.2.2 ≤ y₂ := by
    intro i hi
    simp only [s, sIdx, Finset.mem_product, I₁, I₂, Finset.mem_Ioc] at hi
    obtain ⟨_, _, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hi
    refine ⟨by omega, by omega, by omega, by omega, h2, h4, h6, h8⟩
  have hTcell : ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ (N : ℝ) := fun a =>
    ⟨(hT.2.2 a).1, (hT.2.2 a).2.1, (hT.2.2 a).2.2.1⟩
  set Bm := C₀ * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 2))
  have hmaj : ∀ t t' : ℝ, |t| ≤ Tt → |t'| ≤ Tt → ∀ h h' : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      (∀ x, ‖h' x‖ ≤ 1) →
      ‖∑ i ∈ s, h' i.2.1 * (h i.1 * Gt N η ψ A₀ α β Y U i *
        (((i.2.2.1 * i.2.2.2.2.1 : ℕ) : ℕ) : ℂ) ^ (I * (t : ℂ))) *
        (((i.2.2.2.1 * i.2.2.2.2.2 : ℕ) : ℕ) : ℂ) ^ (I * (t' : ℂ))‖ ≤ Bm := by
    intro t t' ht ht' h h' hh hh'
    rw [twisted_eq]
    have hs1 : ∀ x, ‖h x * (KcSec10.W.setInd U x : ℂ)‖ ≤ 1 := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := KcSec10.W.zero_one_mem_Icc (KcSec10.W.setInd_mem U x)
      rw [abs_of_nonneg this.1]
      nlinarith [hh x, norm_nonneg (h x)]
    have hs2 : ∀ x, ‖h' x * (KcSec10.W.setInd U x : ℂ)‖ ≤ 1 := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := KcSec10.W.zero_one_mem_Icc (KcSec10.W.setInd_mem U x)
      rw [abs_of_nonneg this.1]
      nlinarith [hh' x, norm_nonneg (h' x)]
    have htn : |-t'| ≤ (N : ℝ) ^ (10 : ℝ) := by rw [abs_neg]; exact ht'
    exact hN₁ N hN1 lam hF hP M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hMN hx₁ hx₂ hy₁ hy₂
      (tw α t) (tw β t) (tw α (-t')) (tw β (-t')) (coeffs_tw N C ζ x₁ x₂ y₁ y₂ α β hco t t)
      (coeffs_tw N C ζ x₁ x₂ y₁ y₂ α β hco (-t') (-t'))
      (mplus_tw N A₀ _ M₁ hM₁0 α hα t ht) (mplus_tw N A₀ _ M₁ hM₁0 α hα (-t') htn)
      _ _ hs1 hs2 Y hY hne
  have hmain := perron_two_cells s (fun i => i.1) (fun i => i.2.1)
    (fun i => i.2.2.1 * i.2.2.2.2.1) (fun i => i.2.2.2.1 * i.2.2.2.2.2)
    (Gt N η ψ A₀ α β Y U) (cLo T) (cHi T) (cLo_pos T) (cLo_le_cHi T) ℓ hℓ
    (log_cHi_sub_le T N hTcell)
    (fun i hi => by have := hmem i hi; exact Nat.mul_pos (by omega) (by omega))
    (fun i hi => by have := hmem i hi; exact Nat.mul_pos (by omega) (by omega))
    (fun i _ => ne_of_dist (dist_cLo T _ _)) (fun i _ => ne_of_dist (dist_cHi T _ _))
    (fun i _ => ne_of_dist (dist_cLo T _ _)) (fun i _ => ne_of_dist (dist_cHi T _ _))
    Tt Bm hTpos hmaj
  rw [QmajYw_cell_eq N k lam η ψ A₀ I₁ I₂ hI₁ hI₂ α β Y U T]
  refine hmain.trans ?_
  -- the Perron errors
  have hV : ∀ i ∈ s, ∀ v : ℕ, v = i.2.2.1 * i.2.2.2.2.1 ∨ v = i.2.2.2.1 * i.2.2.2.2.2 →
      ∀ a : ℕ, perrErr (cLo T a) (cHi T a) ℓ Tt v ≤ 2 * (4 * N) / Tt := by
    intro i hi v hv a
    have hm := hmem i hi
    have hv1 : 1 ≤ v := by
      rcases hv with rfl | rfl <;> exact Nat.mul_pos (by omega) (by omega)
    have hvN : (v : ℝ) ≤ 4 * N := by
      have hle : v ≤ x₂ * y₂ := by
        rcases hv with rfl | rfl <;> exact Nat.mul_le_mul (by omega) (by omega)
      have : (x₂ : ℝ) * y₂ ≤ (2 * M₁) * (2 * M₂) := by
        have a1 : (x₂ : ℝ) ≤ 2 * M₁ := by exact_mod_cast hx₂
        have a2 : (y₂ : ℝ) ≤ 2 * M₂ := by exact_mod_cast hy₂
        exact mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      have h3 : (v : ℝ) ≤ x₂ * y₂ := by exact_mod_cast hle
      nlinarith
    have hb := cHi_le T N a (hTcell a).2.1 (hTcell a).2.2 (hTcell a).1
    exact perrErr_le (cLo T a) (cHi T a) ℓ Tt (4 * N) v hTpos hv1 hvN (cLo_pos T a)
      (by linarith [hb.2]) (lt_of_lt_of_le (cLo_pos T a) (cLo_le_cHi T a)) (by linarith [hb.1])
      (dist_cLo T a v) (dist_cHi T a v)
  set K := L ^ C
  have hK : 0 ≤ K := by positivity
  have hG : ∀ i, ‖Gt N η ψ A₀ α β Y U i‖ ≤ K ^ 4 := norm_Gt_le N η ψ hηb hψb A₀ α β K
    hco.1 hco.2.1 Y U
  set Sc : ℝ := (s.card : ℝ)
  have hSc := card_sIdx_le N k lam x₁ x₂ y₁ y₂ M₁ M₂ Y hY hx₂ hy₂
  set Em := Sc * K ^ 4 * (2 * (4 * N) / Tt)
  have hEm0 : 0 ≤ Em := by positivity
  have hE1 : ∑ i ∈ s, ‖Gt N η ψ A₀ α β Y U i‖ *
      perrErr (cLo T i.1) (cHi T i.1) ℓ Tt (i.2.2.1 * i.2.2.2.2.1) ≤ Em := by
    calc _ ≤ ∑ i ∈ s, K ^ 4 * (2 * (4 * N) / Tt) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hp : 0 ≤ perrErr (cLo T i.1) (cHi T i.1) ℓ Tt (i.2.2.1 * i.2.2.2.2.1) := by
            unfold perrErr; apply le_min
            · have := Real.log_nonneg (le_max_left 1 (Tt * ℓ)); linarith
            · positivity
          exact mul_le_mul (hG i) (hV i hi _ (Or.inl rfl) _) hp (by positivity)
      _ = Em := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hE2 : ∑ i ∈ s, ‖Gt N η ψ A₀ α β Y U i‖ *
      perrErr (cLo T i.2.1) (cHi T i.2.1) ℓ Tt (i.2.2.2.1 * i.2.2.2.2.2) ≤ Em := by
    calc _ ≤ ∑ i ∈ s, K ^ 4 * (2 * (4 * N) / Tt) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hp : 0 ≤ perrErr (cLo T i.2.1) (cHi T i.2.1) ℓ Tt (i.2.2.2.1 * i.2.2.2.2.2) := by
            unfold perrErr; apply le_min
            · have := Real.log_nonneg (le_max_left 1 (Tt * ℓ)); linarith
            · positivity
          exact mul_le_mul (hG i) (hV i hi _ (Or.inr rfl) _) hp (by positivity)
      _ = Em := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- `P ≤ 13 L`
  set P := 1 + Real.log (max 1 (Tt * ℓ))
  have hP0 : 1 ≤ P := by have := Real.log_nonneg (le_max_left 1 (Tt * ℓ)); linarith
  have hPL : P ≤ 13 * L := by
    have hℓN : ℓ ≤ 2 * N := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * N + 1 by linarith); linarith
    have hmax : max 1 (Tt * ℓ) ≤ (N : ℝ) ^ 12 := by
      apply max_le
      · exact one_le_pow₀ (by linarith)
      · rw [hTt]
        calc (N : ℝ) ^ 10 * ℓ ≤ (N : ℝ) ^ 10 * (2 * N) :=
              mul_le_mul_of_nonneg_left hℓN (by positivity)
          _ ≤ (N : ℝ) ^ 10 * (N * N) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
          _ = (N : ℝ) ^ 12 := by ring
    have hl := Real.log_le_log (by positivity) hmax
    rw [Real.log_pow] at hl
    simp only [P]; push_cast at hl; linarith
  -- the main term
  have hC₀' : 0 ≤ C₀ := hC₀.le
  have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hBm0 : 0 ≤ Bm :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₀' hX0) hY0) (Real.rpow_nonneg hLpos.le _)
  have hmain2 : P * (P * Bm + Em) + Em ≤ 169 * L ^ 2 * Bm + 14 * L * Em := by
    have h1 : P * P ≤ 169 * L ^ 2 := by
      calc P * P ≤ (13 * L) * (13 * L) := mul_le_mul hPL hPL (by linarith) (by linarith)
        _ = 169 * L ^ 2 := by ring
    have h2 : (P + 1) * Em ≤ 14 * L * Em := mul_le_mul_of_nonneg_right (by linarith) hEm0
    have h3 := mul_le_mul_of_nonneg_right h1 hBm0
    calc P * (P * Bm + Em) + Em = P * P * Bm + (P + 1) * Em := by ring
      _ ≤ 169 * L ^ 2 * Bm + 14 * L * Em := add_le_add h3 h2
  have hBmL : 169 * L ^ 2 * Bm = 169 * C₀ * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    simp only [Bm]
    have : L ^ 2 * L ^ (-(E + 2)) = L ^ (-E) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; push_cast; ring
    calc 169 * L ^ 2 * (C₀ * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 2)))
        = 169 * C₀ * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L ^ 2 * L ^ (-(E + 2))) := by ring
      _ = _ := by rw [this]
  -- the error term
  have hYN : (Y : ℝ) ≤ N := Y_le_N hF (by linarith) hθ₁ hθ₀ hL20 hLk Y hne
  set X := (M₁ : ℝ) * (M₂ : ℝ)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN7 : (0 : ℝ) < (N : ℝ) ^ 7 := pow_pos hN0 7
  have hK4 : K ^ 4 = L ^ (4 * C) := by
    simp only [K]; rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hSc' : Sc ≤ 256 * (Y : ℝ) ^ 2 * X ^ 2 := by
    calc Sc ≤ (4 * (Y : ℝ)) ^ 2 * (2 * (M₁ : ℝ)) ^ 2 * (2 * (M₂ : ℝ)) ^ 2 := hSc
      _ = _ := by rw [show X = (M₁ : ℝ) * (M₂ : ℝ) from rfl]; ring
  have hYX : (Y : ℝ) ^ 2 * X ^ 2 ≤ X * Y * (N : ℝ) ^ 2 := by
    have h1 : (Y : ℝ) * X ≤ (N : ℝ) * N := mul_le_mul hYN hMN hX0 hN0.le
    have h2 : 0 ≤ (Y : ℝ) * X := mul_nonneg hY0 hX0
    calc (Y : ℝ) ^ 2 * X ^ 2 = ((Y : ℝ) * X) * ((Y : ℝ) * X) := by ring
      _ ≤ ((Y : ℝ) * X) * ((N : ℝ) * N) := mul_le_mul_of_nonneg_left h1 h2
      _ = X * Y * (N : ℝ) ^ 2 := by ring
  have hScN : Sc * (2 * (4 * (N : ℝ))) ≤ 2048 * (X * Y) * (N : ℝ) ^ 3 := by
    calc Sc * (2 * (4 * (N : ℝ))) ≤ 256 * (Y : ℝ) ^ 2 * X ^ 2 * (8 * N) :=
          mul_le_mul hSc' (by linarith) (by linarith)
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      _ = 2048 * ((Y : ℝ) ^ 2 * X ^ 2) * N := by ring
      _ ≤ 2048 * (X * Y * (N : ℝ) ^ 2) * N := by
          apply mul_le_mul_of_nonneg_right _ hN0.le
          exact mul_le_mul_of_nonneg_left hYX (by norm_num)
      _ = 2048 * (X * Y) * (N : ℝ) ^ 3 := by ring
  have hL4C : 0 ≤ L ^ (4 * C) := Real.rpow_nonneg hLpos.le _
  have hEm : Em ≤ 2048 * (X * Y) * L ^ (4 * C) / (N : ℝ) ^ 7 := by
    have e1 : Em = Sc * (2 * (4 * (N : ℝ))) * L ^ (4 * C) / (N : ℝ) ^ 10 := by
      simp only [Em]; rw [hTt, hK4]; ring
    have e2 : 2048 * (X * Y) * L ^ (4 * C) / (N : ℝ) ^ 7 =
        2048 * (X * Y) * (N : ℝ) ^ 3 * L ^ (4 * C) / (N : ℝ) ^ 10 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hN0.le 10)
    exact mul_le_mul_of_nonneg_right hScN hL4C
  have hq : L ^ (4 * C + E + 1) ≤ L ^ q := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
  have hLq' : L ^ (q : ℝ) = L ^ q := Real.rpow_natCast L q
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ 7 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hR : 28672 * L ^ (4 * C + E + 1) ≤ (N : ℝ) ^ 7 := by
    have hpos : 0 ≤ L ^ q := pow_nonneg hLpos.le q
    rw [← hLq'] at hpos
    have : L ^ (4 * C + E + 1) ≤ L ^ (q : ℝ) := by rw [hLq']; exact hq
    rw [hLq'] at this
    linarith
  have hsplit : L * L ^ (4 * C) = L ^ (4 * C + E + 1) * L ^ (-E) := by
    have : L ^ (4 * C + E + 1) * L ^ (-E) = L ^ (4 * C) * L ^ (1 : ℝ) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    rw [this, Real.rpow_one]; ring
  have hLE : 0 ≤ L ^ (-E) := Real.rpow_nonneg hLpos.le _
  have hXY0 : 0 ≤ X * Y := mul_nonneg hX0 hY0
  have hErr : 14 * L * Em ≤ X * (Y : ℝ) * L ^ (-E) := by
    calc 14 * L * Em ≤ 14 * L * (2048 * (X * Y) * L ^ (4 * C) / (N : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left hEm (by linarith)
      _ = (X * Y) * L ^ (-E) * (28672 * L ^ (4 * C + E + 1) / (N : ℝ) ^ 7) := by
          rw [show 14 * L * (2048 * (X * Y) * L ^ (4 * C) / (N : ℝ) ^ 7) =
            28672 * (X * Y) * (L * L ^ (4 * C)) / (N : ℝ) ^ 7 by ring, hsplit]
          ring
      _ ≤ (X * Y) * L ^ (-E) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hXY0 hLE)
          rw [div_le_one hN7]; exact hR
      _ = X * (Y : ℝ) * L ^ (-E) := by ring
  have hPnn : (0 : ℝ) ≤ P := by linarith
  calc P * (P * Bm + ∑ i ∈ s, ‖Gt N η ψ A₀ α β Y U i‖ *
          perrErr (cLo T i.2.1) (cHi T i.2.1) ℓ Tt (i.2.2.2.1 * i.2.2.2.2.2)) +
        ∑ i ∈ s, ‖Gt N η ψ A₀ α β Y U i‖ *
          perrErr (cLo T i.1) (cHi T i.1) ℓ Tt (i.2.2.1 * i.2.2.2.2.1)
      ≤ P * (P * Bm + Em) + Em := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE2) hPnn) hE1
    _ ≤ 169 * L ^ 2 * Bm + 14 * L * Em := hmain2
    _ ≤ 169 * C₀ * X * (Y : ℝ) * L ^ (-E) + X * (Y : ℝ) * L ^ (-E) := by
        rw [hBmL]; exact add_le_add le_rfl hErr
    _ = (169 * C₀ + 1) * X * (Y : ℝ) * L ^ (-E) := by ring

end KcSec10.Cells

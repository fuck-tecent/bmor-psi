import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src055

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Vanishing.Stability (algHom_binary)

variable {K : Type*} [CommRing K] {s : ℕ}

def WPairLow (p : ℕ) [Fact p.Prime] [NeZero s] (b : ℝ) (f : WP (Fin 2) s K) : Prop :=
  ∀ {σ : Type} (w : σ → ℝ), (∀ i, 0 ≤ w i) →
    ∀ G Z Y : W p s (MvPolynomial σ K), Low w 1 (W.base G) →
      Low w b (waeval ![G*Z,G*Y] f)

variable {p : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

theorem wPairLow_of_low_xBase_wChart {b : ℝ} {f : WP (Fin 2) s K}
    (hf : Low Count.xBase b (wChart p f)) : WPairLow p b f := by
  intro σ w hw G Z Y hG
  exact low_waeval_mul_pair_of_wChart hw hf G Z Y hG

private inductive PairVar | g | z | y | d0 | d1

private def pairCost (p : ℕ) {s : ℕ} (a : PairVar × Fin s) : ℝ :=
  match a with
  | (.g, j) => if j.val = 0 then 1 else 0
  | (.d0, j) | (.d1, j) => s * (p:ℝ)^j.val
  | _ => 0

private def pairCost0 {s : ℕ} (a : PairVar × Fin s) : ℝ :=
  match a with
  | (.g, j) => if j.val = 0 then 1 else 0
  | _ => 0

omit [NeZero s] in
private theorem pairCost0_nonneg (a : PairVar × Fin s) : 0 ≤ pairCost0 a := by
  rcases a with ⟨i,j⟩
  cases i <;> simp only [pairCost0] <;> positivity

private def pairShear (p : ℕ) {s : ℕ} (a : PairVar × Fin s) : ℕ :=
  match a with
  | (.d0, j) | (.d1, j) => s * p^j.val
  | _ => 0

private def pairPack {A : Type*} (G Z Y Δ₀ Δ₁ : A) : PairVar → A
  | .g => G | .z => Z | .y => Y | .d0 => Δ₀ | .d1 => Δ₁

private theorem formal_pair_translation {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) :
    Low (pairCost p) b (waeval (p := p)
      ![wx (R := K) PairVar.g * wx PairVar.z + wx PairVar.d0,
        wx PairVar.g * wx PairVar.y + wx PairVar.d1] f) := by
  let S := Shear.send (R := K) (PairVar.g, (0 : Fin s)) (pairShear p)
  apply low_of_shear (b := (PairVar.g, (0 : Fin s))) (r := pairShear p) (v := pairCost0)
  · rintro ⟨i,j⟩
    cases i <;> simp [pairCost, pairCost0, pairShear]
  change Low pairCost0 b (S (waeval (p := p)
    ![wx (R := K) PairVar.g * wx PairVar.z + wx PairVar.d0,
      wx PairVar.g * wx PairVar.y + wx PairVar.d1] f))
  have hfixed (i : PairVar) (hi : ∀ j : Fin s, pairShear p (i,j) = 0) :
      W.map S (wx (p := p) i) = wx i := by
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _]
    simp [hi]
  have hscaled (i : PairVar) (hi : ∀ j : Fin s, pairShear p (i,j) = s*p^j.val) :
      W.map S (wx (p := p) i) =
        W.teich (W.base (wx (p := p) (s := s) (R := K) PairVar.g)) ^ s * wx i := by
    rw [← map_pow]
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _,
      W.slot_teich_mul, ← pow_mul]
    simp [hi, base_wx, slot_wx]
  obtain ⟨U,hU⟩ := dvd_teich_power (e := 1) (k := s)
    (wx (p := p) (s := s) (R := K) PairVar.g) (by omega)
  rw [pow_one] at hU
  rw [algHom_binary, map_add, map_add, map_mul, map_mul,
    hfixed .g (fun _ => rfl), hfixed .z (fun _ => rfl), hfixed .y (fun _ => rfl),
    hscaled .d0 (fun _ => rfl), hscaled .d1 (fun _ => rfl), hU]
  simp only [mul_assoc, ← mul_add]
  apply hf _ pairCost0_nonneg _ _ _
  rw [base_wx]
  exact Low.X (by simp [pairCost0])

theorem WPairLow.translation {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G Z Y Δ₀ Δ₁ : W p s (MvPolynomial σ K)) (hG : Low w 1 (W.base G))
    (hΔ₀ : WLow w (s:ℝ) Δ₀) (hΔ₁ : WLow w (s:ℝ) Δ₁) :
    Low w b (waeval ![G*Z+Δ₀,G*Y+Δ₁] f) := by
  have h : Low w b (waeval (pairPack G Z Y Δ₀ Δ₁)
    (waeval (p := p) ![wx (R := K) (s := s) PairVar.g * wx PairVar.z + wx PairVar.d0,
      wx PairVar.g * wx PairVar.y + wx PairVar.d1] f)) := by
    apply Low.aeval (formal_pair_translation (p := p) (f := f) hf)
    rintro ⟨i,j⟩
    cases i with
    | g =>
      change Low w (if j.val = 0 then 1 else 0) (G.slot j)
      by_cases hj : j = 0
      · subst j
        simpa [W.base_apply] using hG
      · have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
        simpa [hj'] using (Low.any hw : Low w 0 (G.slot j))
    | z => exact Low.any hw
    | y => exact Low.any hw
    | d0 => exact hΔ₀ j
    | d1 => exact hΔ₁ j
  simpa only [algHom_binary, map_add, map_mul, map_waeval_wx, pairPack] using h

end Singmaster
end

end Src055

section Src056

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {b c : ℝ} {f g : WP (Fin 2) s K} {A : ℕ}

theorem waeval_invDeriv_coeffL {σ τ : Type*} (a : σ × Fin s →₀ ℕ) (F : WP σ s K)
    (x : σ → W p s (MvPolynomial τ K)) :
    waeval x (invDeriv p a F) = coeffL a (waeval (p := p)
      (fun i => W.map (rename Sum.inr) (x i) +
        W.map (rename (Sum.inl : σ × Fin s → σ × Fin s ⊕ τ)) (wx i)) F) := by
  change aeval (fun i : σ × Fin s => (x i.1).slot i.2) (coeffL a (coadd p F)) = _
  rw [aeval_coeffL, coadd, algHom_waeval]
  congr 1
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> apply W.ext <;> intro j <;> simp

variable [NeZero s]

theorem WPairLow.mono (hf : WPairLow p b f) (h : c ≤ b) : WPairLow p c f :=
  fun w hw G Z Y hG => (hf w hw G Z Y hG).mono h

theorem WPairLow.add (hf : WPairLow p b f) (hg : WPairLow p b g) : WPairLow p b (f+g) := by
  intro σ w hw G Z Y hG
  rw [map_add]
  exact (hf w hw G Z Y hG).add (hg w hw G Z Y hG)

theorem WPairLow.sub (hf : WPairLow p b f) (hg : WPairLow p b g) : WPairLow p b (f-g) := by
  intro σ w hw G Z Y hG
  rw [map_sub]
  exact (hf w hw G Z Y hG).sub (hg w hw G Z Y hG)

theorem WPairLow.inv [CharP K p] (hf : WPairLow p b f) (a : Count.Exps s) :
    WPairLow p (b - s * weight (wt p) a) (invDeriv p a f) := by
  intro σ w hw G Z Y hG
  let V : Count.Slot s ⊕ σ → ℝ := Sum.elim ((s:ℝ) • wt p) w
  let r := rename (R := K) (Sum.inr : σ → Count.Slot s ⊕ σ)
  let l := rename (R := K) (Sum.inl : Count.Slot s → Count.Slot s ⊕ σ)
  have hV : ∀ i, 0 ≤ V i := by
    rintro (j|i)
    · exact mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _)
    · exact hw _
  have hG' : Low V 1 (W.base (W.map r G)) := by
    rw [W.base_map]
    exact hG.rename (fun _ => le_rfl)
  have hΔ (i : Fin 2) : WLow V (s:ℝ) (W.map l (wx (p := p) i)) := by
    intro j
    rw [W.slot_map, slot_wx]
    unfold l
    rw [rename_X]
    apply Low.X
    exact le_rfl
  have h := hf.translation hV (W.map r G) (W.map r Z) (W.map r Y)
    (W.map l (wx 0)) (W.map l (wx 1)) hG' (hΔ 0) (hΔ 1)
  rw [waeval_invDeriv_coeffL]
  have h' := h.coeffL a
  rw [Witt.weight_smul] at h'
  have hx : (fun i => W.map r ((![G*Z,G*Y] : Fin 2 → W p s (MvPolynomial σ K)) i) +
      W.map l (wx (p := p) i)) =
      ![W.map r G * W.map r Z + W.map l (wx 0), W.map r G * W.map r Y + W.map l (wx 1)] := by
    funext i
    fin_cases i <;> simp
  change Low w _ (coeffL a (waeval (fun i => W.map r ((![G*Z,G*Y] :
    Fin 2 → W p s (MvPolynomial σ K)) i) + W.map l (wx (p := p) i)) f))
  rw [hx]
  exact h'

theorem wPairLow_high_window (p : ℕ) [Fact p.Prime] (A : ℕ) (f : WP (Fin 2) s K) :
    WPairLow p (A:ℝ) (f - keep (slotWindow s A) f) := by
  let v : Count.Slot s → ℝ := fun j => if j.2 = 0 then 1 else 0
  have h : Low v (A:ℝ) (f - keep (slotWindow s A) f) := by
    intro a ha
    have hn := onSupp_sub_keep (slotWindow s A) f a ha
    unfold slotWindow at hn
    change (A:ℝ) ≤ weight v a
    have hterm (i : Fin 2) : (a (i,0):ℝ) ≤ weight v a := by
      have hv : ∀ j, 0 ≤ v j := fun j => by unfold v; split <;> norm_num
      simpa only [v, ite_true, nsmul_eq_mul, mul_one] using Witt.nsmul_le_weight hv a (i,0)
    by_cases h0 : A ≤ a (0,0)
    · exact (Nat.cast_le.mpr h0).trans (hterm 0)
    · exact (Nat.cast_le.mpr (by omega : A ≤ a (1,0))).trans (hterm 1)
  intro σ w hw G Z Y hG
  apply h.aeval
  rintro ⟨i,j⟩
  by_cases hj : j=0
  · subst j
    change Low w 1 (W.base ((![G*Z,G*Y] : Fin 2 → W p s (MvPolynomial σ K)) i))
    fin_cases i
    · change Low w 1 (W.base (G*Z))
      rw [map_mul]
      exact hG.mul_right hw
    · change Low w 1 (W.base (G*Y))
      rw [map_mul]
      exact hG.mul_right hw
  · dsimp only [v]; rw [ite_eq_right hj]; exact Low.any hw

theorem wPairLow_iff_window (A : ℕ) (f : WP (Fin 2) s K) :
    WPairLow p (A:ℝ) f ↔ WPairLow p (A:ℝ) (keep (slotWindow s A) f) := by
  constructor
  · intro h
    have hh : WPairLow p (A:ℝ) (f-(f-keep (slotWindow s A) f)) :=
      WPairLow.sub h (wPairLow_high_window p A f)
    rw [sub_sub_cancel] at hh
    exact @hh
  · intro h
    have hh : WPairLow p (A:ℝ) (f-keep (slotWindow s A) f + keep (slotWindow s A) f) :=
      WPairLow.add (wPairLow_high_window p A f) h
    rw [sub_add_cancel] at hh
    exact @hh

end Singmaster
end

end Src056

section Src057

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {ι σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

theorem jet_waeval_add_truncate {f : WP ι s K} (x Δ : ι → W p s (WP σ s K))
    (z : σ → W p s K) (r : ℝ)
    (hΔ : ∀ i, WLow (wt p) 1 (W.map (shift z) (Δ i))) :
    Jet z r (waeval (x+Δ) f)
      (∑ a ∈ (invSupport p f).filter (fun a => Finsupp.weight (wt p) a ≤ r),
        waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  classical
  rw [Jet, map_sub, waeval_add, map_sum, map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (invSupport p f)
    (fun a => Finsupp.weight (wt p) a ≤ r), add_sub_cancel_left]
  apply High.sum
  intro a ha
  have ha' : r < Finsupp.weight (wt p) a := lt_of_not_ge (Finset.mem_filter.mp ha).2
  rw [map_mul]
  apply High.mul_left _ (wt_nonneg p)
  rw [algHom_waeval]
  exact ((Low.monomial (r := (1:K)) (w := wt p) (m := a) le_rfl).waeval_wt hΔ).high ha'

omit [Fact p.Prime] in
private theorem deg_waeval_wt_mul {w : σ → ℝ} {d e : ℝ} {f : WP ι s K}
    (hd : 0 ≤ d) (hf : Deg (wt p) e f) {x : ι → W p s (MvPolynomial σ K)}
    (hx : ∀ i, WDeg w d (x i)) : Deg w (d*e) (waeval x f) :=
  (hf.scaled hd).waeval hx

theorem deg_witt_taylor_term {w : σ → ℝ} {d e : ℝ} {f : WP ι s K}
    (hd : 0 ≤ d) (hf : Deg (wt p) e f) (x Δ : ι → W p s (MvPolynomial σ K))
    (hx : ∀ i, WDeg w d (x i)) (hΔ : ∀ i, WDeg w d (Δ i))
    (a : ι × Fin s →₀ ℕ) :
    Deg w (d*e) (waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  have h₀ := deg_waeval_wt_mul hd (hf.invDeriv a) hx
  have h₁ := deg_waeval_wt_mul hd (Deg.monomial (w := wt p) (m := a) (r := (1:K)) le_rfl) hΔ
  convert h₀.mul h₁ using 1
  ring

theorem energy_witt_taylor_term {w : σ → ℝ} {e : ℝ} {f : WP ι s K}
    (hf : Deg (energy p) e f) (x Δ : ι → W p s (MvPolynomial σ K))
    (hx : ∀ i, WEnergy w (x i)) (hΔ : ∀ i, WEnergy w (Δ i))
    (a : ι × Fin s →₀ ℕ) :
    Deg w e (waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) := by
  have h₀ := (hf.invDeriv_energy a).waeval_energy hx
  have h₁ := (Deg.monomial (w := energy p) (m := a) (r := (1:K)) le_rfl).waeval_energy hΔ
  convert h₀.mul h₁ using 1
  ring

end Singmaster
end

end Src057

section Src058

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

variable {K : Type*} [CommRing K] {σ : Type*} {s : ℕ}

def wPiece (p n : ℕ) : WP σ s K →ₗ[K] WP σ s K :=
  keep (fun a => weight (wt p) a = (n:ℝ))

theorem homog_wPiece (p n : ℕ) (f : WP σ s K) :
    Homog (wt p) (n:ℝ) (wPiece p n f) := onSupp_keep _ _

theorem sum_wPiece_of_deg (p N : ℕ) (f : WP σ s K) (hf : Deg (wt p) (N:ℝ) f) :
    f = ∑ n ∈ Finset.range (N+1), wPiece p n f := by
  classical
  apply MvPolynomial.ext
  intro m
  let n : ℕ := weight (fun i : σ × Fin s => p^i.2.val) m
  have hn : weight (wt p) m = (n:ℝ) := by
    rw [show wt p = (fun i : σ × Fin s => ((p^i.2.val : ℕ):ℝ)) from by
      funext i; exact (Nat.cast_pow p i.2.val).symm]
    exact weight_natCast _ _
  rw [coeff_sum]
  by_cases hc : f.coeff m = 0
  · simp [wPiece,coeff_keep,hc]
  · have hms : m ∈ f.support := mem_support_iff.mpr hc
    have hN : n ≤ N := by
      have h := hf m hms
      change weight (wt p) m ≤ (N:ℝ) at h
      rw [hn] at h
      exact_mod_cast h
    rw [Finset.sum_eq_single n]
    · simp [wPiece,coeff_keep,hn]
    · intro k _ hk
      have hk' : (n:ℝ) ≠ (k:ℝ) := by exact_mod_cast hk.symm
      simp [wPiece,coeff_keep,hn,hk']
    · exact fun hn' => False.elim (hn' (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))

private theorem keep_eq_of_homog {d : ℝ} {w : σ × Fin s → ℝ} {f : WP σ s K}
    (hf : Homog w d f) (e : ℝ) :
    keep (fun m => weight w m = e) f = if d = e then f else 0 := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_keep]
  by_cases hc : f.coeff m = 0
  · simp only [hc, ite_self]
    split <;> simp [hc]
  · have hm : weight w m = d := hf m (mem_support_iff.mpr hc)
    by_cases hde : d = e <;> simp [hm,hde]

variable {p : ℕ} [Fact p.Prime]

theorem homog_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Homog (wt p) d f) :
    Homog (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  apply hf.waeval_wt
  intro i
  have h0 : WHomog (wAxis p (0 : Fin 2)) 1 (wx (p := p) (s := s) (R := K) 0) := by
    exact WHomog.wx_scaled
  have h1 : WHomog (wAxis p (0 : Fin 2)) 0 (wx (p := p) (s := s) (R := K) 1) := by
    exact WHomog.wx_scaled
  fin_cases i
  · simpa using h0
  · simpa using h0.mul h1

theorem wChart_wPiece (n : ℕ) (f : WP (Fin 2) s K) :
    wChart p (wPiece p n f) =
      keep (fun a => weight (Count.xWt p) a = (n:ℝ)) (wChart p f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    have hs : Homog (wt p) (weight (wt p) m) (monomial m r) := Homog.monomial rfl
    have hh := homog_xWt_wChart (p := p) hs
    rw [wPiece, keep_eq_of_homog hs, keep_eq_of_homog hh]
    split <;> simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hg, hf, map_add]

theorem low_xBase_wChart_of_wPairLow [NeZero s] {b : ℝ} {f : WP (Fin 2) s K}
    (h : WPairLow p b f) : Low Count.xBase b (wChart p f) := by
  have hw (i : Fin 2 × Fin s) : 0 ≤ Count.xBase i := by unfold Count.xBase; split <;> norm_num
  have hG : Low Count.xBase 1 (W.base (wx (p := p) (s := s) (R := K) (0 : Fin 2))) := by
    rw [base_wx]
    exact Low.X (by simp [Count.xBase])
  simpa only [mul_one, wChart] using h Count.xBase hw (wx 0) 1 (wx 1) hG

theorem wPairLow_wPiece [NeZero s] [CharP K p] {b : ℝ} {f : WP (Fin 2) s K}
    (hf : WPairLow p b f) (n : ℕ) : WPairLow p b (wPiece p n f) := by
  apply wPairLow_of_low_xBase_wChart
  rw [wChart_wPiece]
  exact (low_xBase_wChart_of_wPairLow hf).keep _

end Singmaster
end

end Src058

section Src059

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {m : σ → ℕ} {d e r t : ℝ} {f : WP (Fin 2) s K} {b : ℕ} {i : σ}
variable [CharP K p]
variable {S : Set (σ → W p s K)}

theorem WPairLow.taylor {N : ℝ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) N f)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hN : 0 ≤ N)
    (x Δ : Fin 2 → W p s (WP σ s K))
    (hx : ∀ j, WBound m d (x j)) (hΔ : ∀ j, WBound m d (Δ j))
    (hdiv : ∀ j, wx i ∣ x j)
    (hres : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j))) :
    JetFactor S m i b r (e+d*N) (waeval (x+Δ) f) := by
  classical
  refine JetFactor.congr (JetFactor.sum (u :=
    (invSupport p f).filter (fun a => Finsupp.weight (wt p) a ≤ r))
      (F := fun a => waeval x (invDeriv p a f) * waeval Δ (monomial a (1:K))) ?_)
      (fun z hz => jet_waeval_add_truncate x Δ z r (hres z hz))
  intro a ha
  apply JetFactor.of_low
  · constructor
    · exact (energy_witt_taylor_term hen x Δ (fun j => (hx j).en) (fun j => (hΔ j).en) a).mono
        (le_add_of_nonneg_right (by positivity))
    · intro l
      refine (deg_witt_taylor_term (d := d*m l) (by positivity) hdeg x Δ
        (fun j => (hx j).axis l) (fun j => (hΔ j).axis l) a).mono ?_
      rw [add_mul, mul_right_comm d]
      exact le_add_of_nonneg_left (by positivity)
  · let w : σ × Fin s → ℝ := Pi.single (i,0) 1
    have hw (j : σ × Fin s) : 0 ≤ w j := by
      unfold w
      rw [Pi.single_apply]
      split <;> norm_num
    apply Low.mul_right _ hw
    obtain ⟨Y,hY⟩ := hdiv 0
    obtain ⟨Z,hZ⟩ := hdiv 1
    have hG : Low w 1 (W.base (wx (p := p) (s := s) (R := K) i)) := by
      rw [base_wx]; exact Low.X (by simp [w])
    have h0 : Low w (b + s*r - s*Finsupp.weight (wt p) a)
        (waeval ![wx (p := p) i*Y, wx i*Z] (invDeriv p a f)) :=
      hf.inv a w hw _ _ _ hG
    have heq : x = ![wx i*Y, wx i*Z] := funext (Fin.forall_fin_two.mpr ⟨hY,hZ⟩)
    rw [heq]
    refine h0.mono ?_
    rw [le_sub_iff_add_le]
    gcongr
    exact (Finset.mem_filter.mp ha).2

theorem WPairLow.dilation {N : ℕ} {c : ℝ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) (N:ℝ) f)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ c)
    (x Δ Z : Fin 2 → W p s (WP σ s K)) (T : WP σ s K) (hT : WBox p m c T)
    (hx : ∀ j, WBound m d (x j)) (hΔ : ∀ j, WBound m d (Δ j))
    (hdiv : ∀ j, wx i ∣ x j)
    (hres : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j)))
    (heq : ∀ j, x j + Δ j = W.teich T * Z j) :
    JetFactor S m i b r (N*c+(e+d*N)) (T^N * waeval Z f) := by
  have hsub : x + Δ = (fun j => W.teich T * Z j) := funext heq
  rw [sum_wPiece_of_deg p N f hdeg, map_sum, Finset.mul_sum]
  apply JetFactor.sum
  intro n hn
  have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hdeg' : Deg (wt p) (N:ℝ) (wPiece p n f) := hdeg.keep _
  have hen' : Deg (energy p) e (wPiece p n f) := hen.keep _
  have h := WPairLow.taylor (wPairLow_wPiece hf n) hen' hdeg' hd he (by positivity)
    x Δ hx hΔ hdiv hres
  rw [hsub, waeval_teich_mul_of_homog (homog_wPiece _ _ _)] at h
  have hh := h.mul_left ((hT.pow (N-n)).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N n)) hc))
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hn'] at hh
  exact hh

theorem WPairLow.clear {N : ℕ} (hf : WPairLow p (b + s*r) f)
    (hen : Deg (energy p) e f) (hdeg : Deg (wt p) (N:ℝ) f)
    (he : 0 ≤ e) (hi : 1 ≤ m i)
    (A Z Y : Fin 2 → W p s (WP σ s K))
    (hA : ∀ j, WBound m 1 (A j)) (hZ : ∀ j, WBound m 1 (Z j))
    (hY : ∀ j, WBound m 1 (Y j))
    (hres : ∀ z ∈ S, ∀ j,
      WLow (wt p) 1 (W.map (shift z) (A j * Z j - wx i * Y j))) :
    JetFactor S m i b r (e+(4*s+3)*N)
      ((W.base (A 0))^(s*N) * (W.base (A 1))^(s*N) * waeval Z f) := by
  let U := A 0 * A 1
  let B := fun j : Fin 2 => wAdj U * A (1-j)
  let x := fun j => wx i * (B j * Y j)
  let Δ := fun j => B j * (A j * Z j - wx i * Y j)
  have hG : WBound m 1 (wx (p := p) (s := s) (R := K) i) := WBound.wx _ hi
  have hU : WBound m 2 U := ((hA 0).mul (hA 1)).mono (by norm_num)
  have hB (j : Fin 2) : WBound m (s*2+1) (B j) :=
    (hU.adj (by norm_num)).mul (hA _)
  have hx (j : Fin 2) : WBound m (s*2+3) (x j) :=
    (hG.mul ((hB j).mul (hY j))).mono (by linarith)
  have hΔ (j : Fin 2) : WBound m (s*2+3) (Δ j) :=
    ((hB j).mul (((hA j).mul (hZ j)).sub (hG.mul (hY j)))).mono (by linarith)
  have heq (j : Fin 2) : x j + Δ j = W.teich ((W.base U)^s) * Z j := by
    have hmul : A j * A (1-j) = U := by
      fin_cases j
      · rfl
      · exact mul_comm _ _
    rw [← mul_wAdj]
    dsimp only [x,Δ,B]
    conv_rhs => lhs; lhs; rw [← hmul]
    ring
  have hres' : ∀ z ∈ S, ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j)) := by
    intro z hz j
    rw [show Δ j = _ from rfl, map_mul]
    exact ((WLow.any (wt_nonneg p)).mul (hres z hz j)).mono (by simp)
  have h := WPairLow.dilation hf hen hdeg (d := (s:ℝ)*2+3)
    (by positivity) he (by positivity : 0 ≤ (s:ℝ)*2)
    x Δ Z ((W.base U)^s) ((hU.base (by norm_num)).pow s) hx hΔ
    (fun j => dvd_mul_right _ _) hres' heq
  rw [← pow_mul, show W.base U = _ from map_mul W.base _ _, mul_pow] at h
  exact h.mono (by apply le_of_eq; ring) le_rfl

end Singmaster
end

end Src059

section Src060

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [CharP K p]

theorem jet_pow_of_low_one {F G : WP σ s K} {z : σ → W p s K}
    (h : Low (wt p) 1 (shift z (F-G))) {k H : ℕ} (hH : p^k ∣ H) :
    Jet z ((p:ℝ)^k/2) (F^H) (G^H) := by
  obtain ⟨q,rfl⟩ := hH
  simp only [pow_mul]
  apply Jet.pow
  rw [Jet, ← sub_pow_char_pow, map_pow]
  have h' := h.pow (p^k)
  rw [Nat.cast_pow, mul_one] at h'
  have hp : 0 < (p:ℝ)^k :=
    pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
  exact h'.high (by linarith)

variable [DecidableEq σ] [NeZero s]

theorem jetFactor_high_term (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ)
    (hi : 1 ≤ m i) (A Z Y : W p s (WP σ s K))
    (hA : WBound m 1 A) (_hZ : WBound m 1 Z) (hY : WBound m 1 Y)
    (hrel : ∀ z ∈ S, WLow (wt p) 1 (W.map (shift z) (A*Z-wx i*Y)))
    (b H E : ℕ) (hbH : b ≤ H) (hHE : H ≤ E) (hH : p^(s-1) ∣ H) :
    JetFactor S m i b ((p:ℝ)^(s-1)/2) (2*(E:ℝ)) ((W.base A)^E * (W.base Z)^H) := by
  let T : WP σ s K := X (i,(0:Fin s))
  let L := (W.base A)^(E-H) * T^(H-b) * (W.base Y)^H
  have hA' := hA.base (show (0:ℝ) ≤ 1 by norm_num)
  have hY' := hY.base (show (0:ℝ) ≤ 1 by norm_num)
  have hT : WBox p m 1 T := by
    simpa [T, base_wx] using (WBound.wx (p := p) (s := s) (K := K) i hi).base (show (0:ℝ) ≤ 1 by norm_num)
  have hdeg : WBox p m (2*(E:ℝ)) L := by
    have hh := ((hA'.pow (E-H)).mul (hT.pow (H-b))).mul (hY'.pow H)
    refine hh.mono ?_
    simp only [mul_one, Nat.cast_sub hHE, Nat.cast_sub hbH]
    have h' : (H:ℝ) ≤ E := by exact_mod_cast hHE
    have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  refine ⟨L,hdeg,?_⟩
  intro z hz
  have hlow : Low (wt p) 1
      (shift z (W.base A * W.base Z - T * W.base Y)) := by
    have hh := hrel z hz (0 : Fin s)
    change Low (wt p) ((1:ℝ)*(p:ℝ)^(0:ℕ)) ((W.map (shift z) (A*Z-wx i*Y)).slot 0) at hh
    rw [W.slot_map, ← W.base_apply] at hh
    simpa only [map_sub, map_mul, base_wx, T, pow_zero, mul_one] using hh
  have hj := (jet_pow_of_low_one (k := s-1) hlow hH).mul_left ((W.base A)^(E-H))
  rw [mul_pow, mul_pow] at hj
  have hleft : (W.base A)^(E-H)*((W.base A)^H*(W.base Z)^H) =
      (W.base A)^E*(W.base Z)^H := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hHE]
  have hright : (W.base A)^(E-H)*(T^H*(W.base Y)^H) = T^b*L := by
    dsimp only [L]
    have ht : T^H = T^b * T^(H-b) := by rw [← pow_add, Nat.add_sub_of_le hbH]
    rw [ht]
    ring
  rwa [hleft, hright] at hj

end Singmaster
end

end Src060

section Src061

open Module MvPolynomial
namespace Singmaster

def boxIndices (u v : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {s | s 0 ≤ u ∧ s 1 ≤ v}

noncomputable def boxEquiv (u v : ℕ) : boxIndices u v ≃ Fin (u+1) × Fin (v+1) where
  toFun s := (⟨s.val 0,Nat.lt_succ_of_le s.property.1⟩,
    ⟨s.val 1,Nat.lt_succ_of_le s.property.2⟩)
  invFun p := ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 2 =>
    if i = 0 then p.1.val else p.2.val), by
      simp only [boxIndices, Set.mem_ofPred_eq, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact ⟨by simpa using (Nat.le_of_lt_succ p.1.isLt),
        by simpa using (Nat.le_of_lt_succ p.2.isLt)⟩⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp

variable (K : Type*) [Field K]

noncomputable def box (u v : ℕ) : Submodule K (MvPolynomial (Fin 2) K) :=
  restrictSupport K (boxIndices u v)

noncomputable def boxBasis (u v : ℕ) : Basis (Fin (u+1) × Fin (v+1)) K (box K u v) :=
  (basisRestrictSupport K (boxIndices u v)).reindex (boxEquiv u v)

instance finite_box (u v : ℕ) : Module.Finite K (box K u v) :=
  Module.Finite.of_basis (boxBasis K u v)

theorem finrank_box (u v : ℕ) : finrank K (box K u v) = (u+1)*(v+1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using finrank_eq_card_basis (boxBasis K u v)

variable {K}

theorem mem_box_iff {P : MvPolynomial (Fin 2) K} {u v : ℕ} :
    P ∈ box K u v ↔ P.degreeOf 0 ≤ u ∧ P.degreeOf 1 ≤ v := by
  rw [box, mem_restrictSupport_iff, degreeOf_le_iff, degreeOf_le_iff]
  exact ⟨fun h => ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩,
    fun h s hs => ⟨h.1 s hs,h.2 s hs⟩⟩

theorem box_mono {u v r s : ℕ} (hu : u ≤ r) (hv : v ≤ s) :
    box K u v ≤ box K r s := by
  intro P hp
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hp
  exact mem_box_iff.mpr ⟨h₁.trans hu,h₂.trans hv⟩

theorem box_mul {u v r s : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hp : P ∈ box K u v) (hq : Q ∈ box K r s) :
    P * Q ∈ box K (u+r) (v+s) := by
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hp
  obtain ⟨h₃,h₄⟩ := mem_box_iff.mp hq
  exact mem_box_iff.mpr ⟨(degreeOf_mul_le _ _ _).trans (Nat.add_le_add h₁ h₃),
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add h₂ h₄)⟩

theorem box_of_mul_mem {u v : ℕ} {P Q : MvPolynomial (Fin 2) K} (hp : P ≠ 0)
    (h : P*Q ∈ box K (P.degreeOf 0+u) (P.degreeOf 1+v)) :
    Q ∈ box K u v := by
  by_cases hq : Q = 0
  · rw [hq]; exact Submodule.zero_mem _
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp h
  rw [degreeOf_mul_eq hp hq] at h₁ h₂
  exact mem_box_iff.mpr ⟨Nat.le_of_add_le_add_left h₁, Nat.le_of_add_le_add_left h₂⟩

theorem box_of_dvd {u v : ℕ} {P Q : MvPolynomial (Fin 2) K}
    (hq : Q ≠ 0) (hd : P ∣ Q) (h : Q ∈ box K u v) : P ∈ box K u v := by
  obtain ⟨R,rfl⟩ := hd
  have ⟨hp,hr⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp h
  rw [degreeOf_mul_eq hp hr] at h₁ h₂
  exact mem_box_iff.mpr ⟨by omega,by omega⟩

noncomputable def multiples (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  (box K u v).map (LinearMap.mulLeft K P)

instance finite_multiples (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    Module.Finite K (multiples P u v) :=
  Module.Finite.map _ _

theorem mem_multiples_iff {P H : MvPolynomial (Fin 2) K} {u v : ℕ} :
    H ∈ multiples P u v ↔ ∃ R ∈ box K u v, P*R = H :=
  Submodule.mem_map

theorem finrank_multiples {P : MvPolynomial (Fin 2) K} (hp : P ≠ 0) (u v : ℕ) :
    finrank K (multiples P u v) = (u+1)*(v+1) := by
  have hi : Function.Injective (LinearMap.mulLeft K P) := fun _ _ he => mul_left_cancel₀ hp he
  exact (Submodule.equivMapOfInjective _ hi (box K u v)).finrank_eq.symm.trans
    (finrank_box K u v)

theorem multiples_le_box (P : MvPolynomial (Fin 2) K) (u v : ℕ) :
    multiples P u v ≤ box K (P.degreeOf 0+u) (P.degreeOf 1+v) := by
  intro H h
  obtain ⟨R,hR,rfl⟩ := mem_multiples_iff.mp h
  exact box_mul (mem_box_iff.mpr ⟨le_rfl,le_rfl⟩) hR

end Singmaster

end Src061

section Src062

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC MvPolynomial
open scoped Classical

theorem exists_slot_selection {K : Type*} [Field K] {s : ℕ}
    {J : Type*} [Fintype J] (U B : Finset (Count.Exps s))
    (L₁ L₂ : J → Witt.WP (Fin 2) s K →ₗ[K] Witt.WP (Fin 2) s K)
    (hcard : Fintype.card J * (2*B.card) < U.card) :
    ∃ f : Witt.WP (Fin 2) s K, f ≠ 0 ∧ f.support ⊆ U ∧
      ∀ j b, b ∈ B → (L₁ j f).coeff b = 0 ∧ (L₂ j f).coeff b = 0 := by
  classical
  let E := restrictSupport K (↑U : Set (Count.Exps s))
  let T := J × Fin 2 × ↥B
  let N : E →ₗ[K] (T → K) := LinearMap.pi (fun z =>
    (lcoeff K z.2.2.val).comp
      (((if z.2.1 = 0 then L₁ z.1 else L₂ z.1)).comp E.subtype))
  have hE : Module.finrank K E = U.card := by
    simpa [E] using Module.finrank_eq_card_basis
      (basisRestrictSupport K (↑U : Set (Count.Exps s)))
  have hT : Module.finrank K (T → K) = Fintype.card J * (2 * B.card) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp [T]
  have hker : LinearMap.ker N ≠ ⊥ := by
    intro hk
    have hd := N.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
    rw [hE,hT] at hd
    exact hcard.not_ge hd
  obtain ⟨f,hf,hf0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hf' := LinearMap.mem_ker.mp hf
  refine ⟨f.val,fun h => hf0 (Subtype.ext h),?_,?_⟩
  · exact (mem_restrictSupport_iff K).mp f.property
  · intro j b hb
    have hz₁ := congrFun hf' (j,0,⟨b,hb⟩)
    have hz₂ := congrFun hf' (j,1,⟨b,hb⟩)
    exact ⟨by simpa [N] using hz₁, by simpa [N] using hz₂⟩

theorem exists_slot_rectangle_selection {K : Type*} [Field K] {s : ℕ} [NeZero s]
    {J : Type*} [Fintype J] (p A a b : ℕ) (L : ℝ)
    (L₁ L₂ : J → Witt.WP (Fin 2) s K →ₗ[K] Witt.WP (Fin 2) s K)
    (hcard : Fintype.card J * (2 * ((badSlots p s (4*A) L).card * (7*A)*(7*A))) <
      ((Count.grid p s (4*A) L).card - (badSlots p s (4*A) L).card) * a * b) :
    ∃ f : Witt.WP (Fin 2) s K, f ≠ 0 ∧
      f.support ⊆ slotRect ((Count.grid p s (4*A) L) \ badSlots p s (4*A) L) a b ∧
      ∀ j m, m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A) →
        (L₁ j f).coeff m = 0 ∧ (L₂ j f).coeff m = 0 := by
  classical
  have hbad : badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
    fun _ hx => (mem_badSlots_iff.mp hx).1
  apply exists_slot_selection _ _ L₁ L₂
  rw [slotRect_card hbad, slotRect_card (Finset.sdiff_subset (s := Count.grid p s (4*A) L)),
    Finset.card_sdiff_of_subset hbad]
  exact hcard

end Singmaster
end

end Src062

section Src063

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped Classical

theorem slot_source_bounds {K : Type*} [CommRing K] {p s A a b : ℕ} [NeZero s]
    {L : ℝ} {f : WP (Fin 2) s K}
    (hf : f.support ⊆ slotRect ((Count.grid p s (4*A) L) \ badSlots p s (4*A) L) a b) :
    Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+3*A) f ∧ Deg (yWt p) ((b:ℝ)+3*A) f := by
  have hmemb (m : Count.Exps s) (hm : m ∈ f.support) :
      slotTail m ∈ Count.grid p s (4*A) L ∧ slotTail m ∉ badSlots p s (4*A) L ∧
      m (0,0) < a ∧ m (1,0) < b := by
    have ht : Count.grid p s (4*A) L \ badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
      Finset.sdiff_subset
    obtain ⟨hh,ha,hb⟩ := (mem_slotRect_iff ht).mp (hf hm)
    obtain ⟨hg,hbad⟩ := Finset.mem_sdiff.mp hh
    exact ⟨hg,hbad,ha,hb⟩
  have hweights (m : Count.Exps s) (hm : m ∈ f.support) :
      weight (Count.xWt p) (slotTail m) ≤ (55/100:ℝ)*((4*A:ℕ):ℝ) ∧
      weight (yWt p) (slotTail m) ≤ (55/100:ℝ)*((4*A:ℕ):ℝ) := by
    obtain ⟨hg,hbad,_,_⟩ := hmemb m hm
    rw [mem_badSlots_iff] at hbad
    simp only [hg, true_and, slotOutside, not_or, not_lt] at hbad
    exact ⟨hbad.1.2,hbad.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro m hm
    rw [← slot_reconstruct m, slot_extend_energy]
    exact (Finset.mem_filter.mp (hmemb m hm).1).2
  · intro m hm
    rw [slot_weight_x]
    have hhigh := (hweights m hm).1
    have hbase : (m (0,0):ℝ) < a := by exact_mod_cast (hmemb m hm).2.2.1
    push_cast at hhigh
    linarith
  · intro m hm
    rw [slot_weight_y]
    have hhigh := (hweights m hm).2
    have hbase : (m (1,0):ℝ) < b := by exact_mod_cast (hmemb m hm).2.2.2
    push_cast at hhigh
    linarith

theorem exists_slot_source_low_windows {K : Type*} [Field K] {p s A a b : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero s] {J : Type*} [Fintype J]
    (z : J → Fin 2 → W p s K) {L : ℝ} (hA : 0 < A) (hL : L ≤ s*((4*A:ℕ):ℝ))
    (hcard : Fintype.card J * (2 * ((badSlots p s (4*A) L).card * (7*A)*(7*A))) <
      ((Count.grid p s (4*A) L).card - (badSlots p s (4*A) L).card) * a * b) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (energy p) L f ∧
      Deg (Count.xWt p) ((a:ℝ)+3*A) f ∧ Deg (yWt p) ((b:ℝ)+3*A) f ∧
      ∀ j, Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) (shift (z j) f))) := by
  let L₁ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K := (shift (z j)).toLinearMap
  let L₂ (j : J) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K :=
    (wChart p).toLinearMap.comp ((keep (slotWindow s A)).comp (L₁ j))
  obtain ⟨f,hf0,hsupp,hvan⟩ := exists_slot_rectangle_selection p A a b L L₁ L₂ hcard
  obtain ⟨he,hx,hy⟩ := slot_source_bounds hsupp
  refine ⟨f,hf0,he,hx,hy,?_⟩
  intro j
  exact low_xBase_wChart_slotWindow hA hL (shift (z j) f) (he.shift_energy (z j))
    (fun m hm => hvan j m hm)

end Singmaster
end

end Src063

section Src064

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt

def slotParameterA (p s q : ℕ) : ℕ := (200*q+s*(4*s+1))*p^(s-1)

def slotBudgetK : ℕ := 10000000000

theorem exists_slot_scale : ∃ s : ℕ, 2 ≤ s ∧
    120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2 := by
  let c : ℝ := 120*(slotBudgetK:ℝ)+1
  have hc : 0 < c := by positivity
  obtain ⟨s,hs⟩ := exists_nat_ge (max (2:ℝ) (Real.exp (100*c)))
  have hs2 : 2 ≤ s := by
    exact_mod_cast (le_max_left (2:ℝ) (Real.exp (100*c))).trans hs
  have hl := Real.log_le_log (Real.exp_pos (100*c)) ((le_max_right (2:ℝ) _).trans hs)
  rw [Real.log_exp] at hl
  have h1 : c ≤ (1/100:ℝ)*Real.log s := by linarith
  have h2 := pow_le_pow_left₀ hc.le h1 2
  refine ⟨s,hs2,?_⟩
  exact (show 120*(slotBudgetK:ℝ) ≤ c^2 by dsimp [c,slotBudgetK]; norm_num).trans h2

theorem exists_slot_source_parameters {K : Type*} [Field K]
    {p s q m n : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]
    {J : Type*} [Fintype J] (z : J → Fin 2 → W p s K)
    (hs : 2 ≤ s) (hq : 0 < q) (hm : 1200 ≤ m) (hn : 1200 ≤ n)
    (hsq : s*(4*s+1) ≤ 200*q) (hsq' : s^2 ≤ 200*q)
    (hJ : Fintype.card J ≤ 25*m*n)
    (hscale : 120*(slotBudgetK:ℝ) ≤ ((1/100:ℝ)*Real.log s)^2) :
    ∃ f : WP (Fin 2) s K, f ≠ 0 ∧
      Deg (energy p) ((1600*s*q*p^(s-1):ℕ):ℝ) f ∧
      Deg (Count.xWt p) ((2*q*m*p^(s-1):ℕ):ℝ) f ∧
      Deg (yWt p) ((2*q*n*p^(s-1):ℕ):ℝ) f ∧
      ∀ j, Low Count.xBase (slotParameterA p s q : ℝ)
        (wChart p (keep (slotWindow s (slotParameterA p s q)) (shift (z j) f))) := by
  let P : ℕ := p^(s-1)
  let A : ℕ := slotParameterA p s q
  let a : ℕ := q*m*P
  let b : ℕ := q*n*P
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < P := pow_pos hp _
  have hA : 0 < A := Nat.mul_pos (by omega) hP
  have hAup : A ≤ 400*q*P := Nat.mul_le_mul_right P (by omega)
  have hD : s^2 * P ≤ 4*A := by
    calc
      _ ≤ (200*q)*P := Nat.mul_le_mul_right P hsq'
      _ ≤ A := Nat.mul_le_mul_right P (by omega)
      _ ≤ _ := by omega
  obtain ⟨L,M,_,hL,hbud,hsmall⟩ := exists_slot_concentration hp hs
    (show (1:ℝ) ≤ (slotBudgetK:ℝ) by norm_num [slotBudgetK]) hscale hD
  let d := (badSlots p s (4*A) L).card
  let g := (Count.grid p s (4*A) L).card
  have hsmallN : slotBudgetK*d < g := by exact_mod_cast hsmall
  have hcount :
      Fintype.card J * (2*(d*(7*A)*(7*A))) < (g-d)*a*b := by
    have h7 : 7*A ≤ 7*(400*q*P) := Nat.mul_le_mul_left 7 hAup
    have hcost : Fintype.card J * (2*(d*(7*A)*(7*A))) ≤ 392000000*d*a*b := by
      calc
        _ ≤ (25*m*n) * (2*(d*(7*(400*q*P))*(7*(400*q*P)))) :=
          Nat.mul_le_mul hJ
            (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left d h7) h7))
        _ = _ := by dsimp [a,b]; ring
    have hcount' : 392000000*d < g-d := by
      unfold slotBudgetK at hsmallN
      omega
    exact hcost.trans_lt (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hcount' (by dsimp [a]; positivity))
      (by dsimp [b]; positivity))
  obtain ⟨f,hf,he,hx,hy,hwin⟩ := exists_slot_source_low_windows z hA hL hcount
  refine ⟨f,hf,?_,?_,?_,hwin⟩
  · refine he.mono (hL.trans ?_)
    have hup : s*(4*A) ≤ 1600*s*q*P := by
      calc
        _ ≤ s*(4*(400*q*P)) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left 4 hAup)
        _ = _ := by ring
    exact_mod_cast hup
  · refine hx.mono ?_
    have hsmallA : 3*A ≤ a := by
      calc
        _ ≤ 3*(400*q*P) := Nat.mul_le_mul_left 3 hAup
        _ = 1200*q*P := by ring
        _ = (q*1200)*P := by ring
        _ ≤ a := Nat.mul_le_mul_right P (Nat.mul_le_mul_left q hm)
    have hsum : a+3*A ≤ 2*q*m*P := by
      calc
        _ ≤ a+a := Nat.add_le_add_left hsmallA a
        _ = _ := by dsimp [a]; ring
    exact_mod_cast hsum
  · refine hy.mono ?_
    have hsmallA : 3*A ≤ b := by
      calc
        _ ≤ 3*(400*q*P) := Nat.mul_le_mul_left 3 hAup
        _ = 1200*q*P := by ring
        _ = (q*1200)*P := by ring
        _ ≤ b := Nat.mul_le_mul_right P (Nat.mul_le_mul_left q hn)
    have hsum : b+3*A ≤ 2*q*n*P := by
      calc
        _ ≤ b+b := Nat.add_le_add_left hsmallA b
        _ = _ := by dsimp [b]; ring
    exact_mod_cast hsum

end Singmaster
end

end Src064

section Src065

noncomputable section

namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]

theorem invDeriv_composition (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) =
      ∑ u ∈ invSupport p f,
        C (coeff m (invDeriv p n (monomial u (1 : R)))) * invDeriv p u f := by
  classical
  apply MvPolynomial.ext
  intro t
  change coeff t _ = coeff t _
  rw [coeff_invDeriv_comm p t m, invDeriv_comm p t n, coeff_sum_apply]
  have sub : (invDeriv p t f).support ⊆ invSupport p f := by
    intro a ha
    have hn : coeff a (invDeriv p t f) ≠ 0 := mem_support_iff.mp ha
    rw [coeff_invDeriv_comm] at hn
    exact mem_invSupport_iff.mpr fun h => hn (by rw [h]; rfl)
  refine Eq.trans ?_ (Finset.sum_subset sub (fun a _ ha => ?_))
  · conv_lhs => rw [as_sum (invDeriv p t f)]
    rw [map_sum, coeff_sum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h (c : R) : monomial u c = c • (monomial u (1:R)) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, coeff_smul_apply, smul_eq_mul, coeff_C_mul_apply,
      coeff_invDeriv_comm p t u, mul_comm]
  · rw [mem_support_iff, not_not] at ha
    change coeff a (invDeriv p t f) = 0 at ha
    rw [coeff_C_mul_apply, coeff_invDeriv_comm p t a, ha, mul_zero]

theorem invDeriv_structure_weight {m n u : σ × Fin s →₀ ℕ}
    (h : coeff m (invDeriv p n (monomial u (1:R))) ≠ 0) :
    Finsupp.weight (wt p) u = Finsupp.weight (wt p) m + Finsupp.weight (wt p) n := by
  have hm : Homog (wt p) (Finsupp.weight (wt p) u) (monomial u (1:R)) :=
    Homog.monomial rfl
  exact (eq_sub_iff_add_eq.mp ((hm.invDeriv n) m (mem_support_iff.mpr h))).symm

theorem invDeriv_pth [CharP R p] (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    (invDeriv p m f) ^ p = invDeriv p (p • m) (f ^ p) := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow]
  conv_rhs => rw [← map_frobenius_expand p, coeff_map_apply]
  exact (congrArg (frobenius _ p) (coeff_expand_smul p
    (Fact.out (p := p.Prime)).ne_zero _ m)).symm

end Singmaster
end

end Src065

section Src066

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (D D_apply)
variable {σ R : Type*} [DecidableEq σ] [CommRing R] {p s : ℕ}
variable {m : σ → ℕ} {d e r t : ℝ} {f g h : WP σ s R}

inductive WRep (p : ℕ) [Fact p.Prime] (m : σ → ℕ) (d r : ℝ)
    (f : WP σ s R) : WP σ s R → Prop
  | zero : WRep p m d r f 0
  | add {g h : WP σ s R} : WRep p m d r f g → WRep p m d r f h → WRep p m d r f (g+h)
  | term {a : σ × Fin s →₀ ℕ} {u : WP σ s R} :
      WBox p m d u → Finsupp.weight (wt p) a ≤ r → WRep p m d r f (u * invDeriv p a f)

namespace WRep
variable [Fact p.Prime]

theorem mono (hf : WRep p m d r f g) (he : d ≤ e) (ht : r ≤ t) : WRep p m e t f g := by
  induction hf with
  | zero => exact zero
  | add _ _ hx hy => exact add hx hy
  | term hu ha => exact term (hu.mono he) (ha.trans ht)

theorem refl (hd : 0 ≤ d) (hr : 0 ≤ r) : WRep p m d r f f := by
  simpa only [one_mul, invDeriv_zero] using
    (term (f := f) (p := p) (m := m) (a := 0) (WBox.one hd) (by simpa using hr :
      Finsupp.weight (wt p) (0 : σ × Fin s →₀ ℕ) ≤ r))

theorem sum {ι : Type*} {u : Finset ι} {F : ι → WP σ s R}
    (hF : ∀ i ∈ u, WRep p m d r f (F i)) : WRep p m d r f (∑ i ∈ u, F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hF _ (Finset.mem_insert_self _ _)) (ih (fun j hj => hF _ (Finset.mem_insert_of_mem hj)))

theorem mul_left (hf : WRep p m d r f g) (hh : WBox p m e h) : WRep p m (e+d) r f (h*g) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | add _ _ hx hy => rw [mul_add]; exact add hx hy
  | term hu ha => rw [← mul_assoc]; exact term (hh.mul hu) ha

theorem comp_term {a : σ × Fin s →₀ ℕ} (b : σ × Fin s →₀ ℕ) (ha : Finsupp.weight (wt p) a ≤ r) :
    WRep p m 0 (r + Finsupp.weight (wt p) b) f (invDeriv p b (invDeriv p a f)) := by
  rw [invDeriv_composition]
  apply sum
  intro u _
  by_cases hz : coeff b (invDeriv p a (monomial u (1:R))) = 0
  · rw [hz, map_zero, zero_mul]; exact zero
  · refine term (WBox.const _ le_rfl) ?_
    rw [invDeriv_structure_weight hz, add_comm]
    exact add_le_add_left ha _

theorem inv (hf : WRep p m d r f g) (b : σ × Fin s →₀ ℕ) :
    WRep p m d (r + Finsupp.weight (wt p) b) f (invDeriv p b g) := by
  induction hf with
  | zero => rw [map_zero]; exact zero
  | add _ _ hx hy => rw [map_add]; exact add hx hy
  | @term a u hu ha =>
    rw [invDeriv_mul]
    refine sum fun i hi => ?_
    have he := Finset.mem_antidiagonal.mp hi
    have hw : Finsupp.weight (wt p) i.2 ≤ Finsupp.weight (wt p) b := by
      rw [← he, map_add]
      exact le_add_of_nonneg_left (weight_nonneg (wt_nonneg p) _)
    exact ((comp_term (m := m) (f := f) i.2 ha).mul_left (hu.inv i.1)).mono
      (add_zero d).le (by gcongr)

theorem iter (hf : WRep p m d r f g) (i : σ) (k : Fin s) (n : ℕ) :
    WRep p m d (r+n*(p:ℝ)^k.val) f ((D p i k)^[n] g) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', D_apply, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    simpa only [Finsupp.weight_single, one_smul, wt] using ih.inv (Finsupp.single (i,k) 1)

theorem trans (hf : WRep p m d r f g) (hg : WRep p m e t g h) :
    WRep p m (e+d) (r+t) f h := by
  induction hg with
  | zero => exact zero
  | add _ _ hx hy => exact add hx hy
  | @term a u hu ha => exact ((hf.inv a).mul_left hu).mono le_rfl (by gcongr)

theorem pth [CharP R p] (hf : WRep p m d r f g) :
    WRep p m (p*d) (p*r) (f^p) (g^p) := by
  induction hf with
  | zero => rw [zero_pow (Fact.out (p := p.Prime)).ne_zero]; exact zero
  | add _ _ hx hy => rw [add_pow_char]; exact add hx hy
  | @term a u hu ha =>
    rw [mul_pow, invDeriv_pth]
    refine term (hu.pow p) ?_
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem coefficients (hf : WRep p m d r f g) :
    ∃ u : (σ × Fin s →₀ ℕ) → WP σ s R, (∀ a, WBox p m d (u a)) ∧
      g = ∑ a ∈ invSupport p f with Finsupp.weight (wt p) a ≤ r, u a * invDeriv p a f := by
  classical
  induction hf with
  | zero => exact ⟨fun _ => 0, fun _ => WBox.zero, by simp⟩
  | add _ _ hx hy =>
    obtain ⟨u, hu, eu⟩ := hx
    obtain ⟨v, hv, ev⟩ := hy
    exact ⟨fun a => u a + v a, fun a => (hu a).add (hv a),
      by simp only [add_mul, Finset.sum_add_distrib, eu, ev]⟩
  | @term a u hu ha =>
    by_cases h : invDeriv p a f = 0
    · exact ⟨fun _ => 0, fun _ => WBox.zero, by simp [h]⟩
    refine ⟨fun b => if b=a then u else 0, fun b => ?_, ?_⟩
    · dsimp only; split <;> first | exact hu | exact WBox.zero
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr h, ha⟩)]
      · simp
      · intro b _ hba; simp [hba]

theorem det_col {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) (WP σ s R)}
    (hM : ∀ i j, WBox p m d (M i j))
    (hcol : ∀ i, WRep p m d r f (M i 0)) :
    WRep p m ((n+1:ℝ)*d) r f M.det := by
  rw [Matrix.det_succ_column_zero, add_mul, one_mul]
  apply sum
  intro i _
  have hx := WBox.det (M := M.submatrix i.succAbove Fin.succ)
    (fun a b => hM (i.succAbove a) b.succ)
  have h := (hcol i).mul_left (hx.C_mul ((-1:R)^i.val))
  rw [map_pow, map_neg, map_one, mul_right_comm] at h
  exact h

end WRep
end Singmaster
end

end Src066

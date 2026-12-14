import Conjectures.Erdos.P838.PosetShift
import Conjectures.Erdos.P838.PosetScaleData

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset.DenseTest

variable {α : Type*} {s : Finset α} {π u v : α → ℝ} {m : ℕ}
variable (D : DenseTest s π u v m)

theorem cellOrder_height {H : ℕ} (hLabel : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H) :
    ∀ C ∈ chains (cellSet s π u v m) cellOrder, C.card ≤ H := by
  intro C hC
  have hsub := (mem_chains.mp hC).1
  have hpre (c : C) : ∃ i ∈ s, cellAt s π u v m i = c.val := Finset.mem_image.mp (hsub c.property)
  let f : C → α := fun c => (hpre c).choose
  have hf (c : C) : f c ∈ s ∧ cellAt s π u v m (f c) = c.val := (hpre c).choose_spec
  have hi : Function.Injective f := fun c d h => Subtype.ext ((hf c).2.symm.trans ((congrArg (cellAt s π u v m) h).trans (hf d).2))
  have hchain : C.attach.image f ∈ chains s (labelOrder s π u v m) := by
    refine mem_chains.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
      exact (hf c).1
    · intro i hi j hj hne
      change i ∈ C.attach.image f at hi
      change j ∈ C.attach.image f at hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      have hne' : a.val ≠ b.val := fun h => hne (congrArg f (Subtype.ext h))
      rcases (mem_chains.mp hC).2 a.property b.property hne' with hab | hba
      · refine Or.inl (cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m) ?_)
        change cellOrder (cellAt s π u v m (f a)) (cellAt s π u v m (f b))
        rwa [(hf a).2, (hf b).2]
      · refine Or.inr (cellOrder_lifts_crossReversal (gridBin_monotone m) (gridBin_monotone m) ?_)
        change cellOrder (cellAt s π u v m (f b)) (cellAt s π u v m (f a))
        rwa [(hf a).2, (hf b).2]
  have h := hLabel _ hchain
  rwa [Finset.card_image_of_injective _ hi, Finset.card_attach] at h

theorem correctionProb_nonneg (hπ : IsLaw s π) {H : ℕ}
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H) : 0 ≤ D.correctionProb := by
  refine Finset.sum_nonneg fun k hk => mul_nonneg (atomLength_pos hk).le (sub_nonneg.mpr ?_)
  have h₀ : 0 ∈ Finset.range (H + 1) := by simp
  exact (Finset.single_le_sum (s := Finset.range (H + 1))
    (f := D.symbolDensity (cutValue D.cuts k)) (fun e _ => D.symbolDensity_nonneg hπ _ e) h₀).trans_eq
    (D.sum_symbolDensity hh (D.atomLeft_mem hk))


theorem supplement_le_of_relative_gap (hπ : IsLaw s π) {H : ℕ} (hH : 0 < H)
    (hh : ∀ C ∈ chains s (labelOrder s π u v m), C.card ≤ H)
    {e h₀ h₁ κ : ℝ} (he : 0 < e) (he₁ : e ≤ 1) (hh₀ : 0 < h₀) (h₀D : h₀ ≤ D.cellCost) (hD₁ : D.cellCost ≤ h₁)
    (hgap : D.labelCost ≤ (1 + e^2) * D.cellCost)
    (hsmall : correctionFactor H e * h₁ ≤ 1)
    (htol : correctionFactor H e * (2 + Real.log (H : ℝ) - Real.log (correctionFactor H e * h₀)) ≤ κ) :
    D.supplementEntropy H ≤ κ * D.cellCost := by
  let h := D.cellCost
  let a := correctionFactor H e
  have ha : 0 < a := by unfold a correctionFactor; positivity
  have hp : 0 < h := hh₀.trans_le h₀D
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hd : D.labelCost - D.cellCost ≤ e^2 * h := by dsimp [h]; linarith only [hgap]
  have hsqrt : Real.sqrt (D.labelCost - D.cellCost) ≤ e * Real.sqrt h := by
    apply (Real.sqrt_le_sqrt hd).trans_eq
    rw [Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq he.le]
  have hpbound : D.correctionProb ≤ a * h := by
    refine (D.correctionProb_bound hπ (cellOrder_height hh)).trans ?_
    have hδ : D.labelCost - D.cellCost ≤ e * h := hd.trans (mul_le_mul_of_nonneg_right (by nlinarith) hp.le)
    have hs := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg h)
    have heq : (e * Real.sqrt h) * Real.sqrt h = e * h := by rw [mul_assoc, Real.mul_self_sqrt hp.le]
    rw [heq] at hs
    have hn : 0 ≤ (2 * H : ℝ) := by positivity
    calc
      _ = (2 * H : ℝ) * (4 * (Real.sqrt (D.labelCost - D.cellCost) * Real.sqrt h) + 2 * (D.labelCost - D.cellCost)) := by
        dsimp [h]
        ring
      _ ≤ (2 * H : ℝ) * (4 * (e * h) + 2 * (e * h)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
          (mul_le_mul_of_nonneg_left hδ (by norm_num))) hn
      _ = _ := by unfold a correctionFactor; ring
  have h₁' : a * h ≤ 1 := (mul_le_mul_of_nonneg_left hD₁ ha.le).trans hsmall
  have hbinary := binary_entropy_le_of_le (D.correctionProb_nonneg hπ hh) hpbound (mul_pos ha hp) h₁' (Real.log_nonneg hH')
  have hlog := Real.log_le_log (mul_pos ha hh₀) (mul_le_mul_of_nonneg_left h₀D ha.le)
  refine (D.supplementEntropy_le hπ hH hh).trans (hbinary.trans ?_)
  have hbound : a * (2 + Real.log (H : ℝ) - Real.log (a * h)) ≤ κ :=
    (mul_le_mul_of_nonneg_left (by linarith) ha.le).trans htol
  exact (by simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hbound hp.le)

theorem cellCost_cast {n : ℕ} (he : m = n) : (he ▸ D).cellCost = D.cellCost := by
  cases he
  rfl

end Erdos838.Poset.DenseTest

namespace Erdos838.Tree
open Poset Poset.DenseTest


theorem denseScales_of_arithmetic {H R J : ℕ} {τ κ e : ℝ} (hH : 0 < H) (D : DenseArithmetic H R J τ κ e) :
    DenseScales H (gridScale H R J) τ κ := by
  intro X u v hu hv hRev hδ hprob
  have hR : 0 < R := by have h := D.ratio; omega
  let g : ℕ → ℕ := gridScale H R
  have hg₀ (j : ℕ) : 0 < g j := hR.trans_le (gridScale_ge H hR j)
  let A (j : ℕ) : DenseTest X.s X.μ u v (g j) := Classical.choice (DenseTest.nonempty X.law)
  let h (j : ℕ) := (A j).cellCost
  let p (j : ℕ) := (A j).labelCost
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hδ₀ : 0 < (g J : ℝ) := by exact_mod_cast hg₀ J
  have hJ : (1 : ℝ) ≤ g J := by exact_mod_cast hg₀ J
  have hLabel (j : ℕ) : ∀ C ∈ Poset.chains X.s (labelOrder X.s X.μ u v (g j)), C.card ≤ H := labelOrder_height X.law hu hv hRev
  have hlower (j : ℕ) : τ / 4 ≤ h j := by
    have hb := (A j).cellCost_lower X.law (hg₀ j) hu hv hδ
    have hgR : (R : ℝ) ≤ g j := by exact_mod_cast gridScale_ge H hR j
    have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
    have hr := one_div_le_one_div_of_le hR' hgR
    have hbin := D.bins
    change 2 * (1 / (R : ℝ) + 1 / (g J : ℝ)^2) ≤ τ / 2 at hbin
    rw [← one_div] at hb
    have hbase : τ / 2 ≤ comparableProb X.s (reversal u v) X.μ - 2 * (1 / (g j : ℝ) + 1 / (g J : ℝ)^2) := by linarith
    have hmid := mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ Real.log 2)
    have hlast := mul_le_mul_of_nonneg_left hlog (show 0 ≤ τ / 2 by linarith [D.tau_pos])
    exact (by nlinarith only [hmid, hlast, hb])
  have hupper (j : ℕ) : h j ≤ Real.log (H : ℝ) := by
    exact (A j).cellCost_le_labelCost X.law |>.trans ((A j).labelLaw.cost_le_log_height X.law hH (hLabel j))
  have hshift (j : ℕ) (hj : j < J) : p j ≤ h (j + 1) + shiftError H R := by
    have hm : g (j + 1) = g j * R ^ (H + 1) := gridScale_succ H R j
    have hδ' (i : Pt) (hi : i ∈ X.s) : X.μ i ≤ 1 / ((g j * R ^ (H + 1) : ℕ) : ℝ) := by
      rw [← hm]
      have hj' : (g (j + 1) : ℝ) ≤ g J := by exact_mod_cast gridScale_mono H hR (Nat.succ_le_iff.mpr hj)
      refine (hδ i hi).trans (one_div_le_one_div_of_le (by exact_mod_cast hg₀ (j + 1)) ?_)
      nlinarith
    have h := (A j).labelCost_le_finer (hg₀ j) hH D.ratio (hm ▸ A (j + 1)) X.law hu hv hRev hδ'
    rw [cellCost_cast] at h
    simpa only [shiftError, add_assoc] using h
  have hex : ∃ j < J, p j ≤ (1 + e^2) * h j := by
    by_contra hn
    have hstep (j : ℕ) (hj : j < J) : (1 + e^2 / 2) * h j ≤ h (j + 1) := by
      have hbad : (1 + e^2) * h j < p j := lt_of_not_ge (fun h => hn ⟨j, hj, h⟩)
      have hm := mul_le_mul_of_nonneg_left (hlower j) (show 0 ≤ e^2 / 2 by positivity)
      nlinarith only [hbad, hshift j hj, D.shift, hm]
    have hgrow (j : ℕ) (hj : j ≤ J) : (1 + e^2 / 2)^j * (τ / 4) ≤ h j := by
      induction j with
      | zero => simpa using hlower 0
      | succ j ih =>
        have hj' : j < J := Nat.succ_le_iff.mp hj
        calc
          _ = (1 + e^2 / 2) * ((1 + e^2 / 2)^j * (τ / 4)) := by rw [pow_succ]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left (ih hj'.le) (by positivity : 0 ≤ 1 + e^2 / 2)).trans (hstep j hj')
    exact (not_lt_of_ge ((hgrow J le_rfl).trans (hupper J))) D.growth
  obtain ⟨j, hj, hgap⟩ := hex
  refine ⟨g j, hg₀ j, gridScale_mono H hR hj.le, A j, hlower j, ?_⟩
  exact (A j).supplement_le_of_relative_gap X.law hH (hLabel j) D.eps_pos D.eps_le (by linarith [D.tau_pos])
    (hlower j) (hupper j) hgap D.small D.tolerance

end Erdos838.Tree

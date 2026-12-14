import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.GRay.LabelMass
import Conjectures.EmberEdisonNumberTheory.ChenrayClassicalMassPair.ChenRay.SieveFunctions.Riemann

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (feat/chenray-gray, commit ac3ddfb89ad29579bfb398e213a45e9999dfe493).
Source ChenRay.GRay.MassPair (ac3ddfb89ad29579bfb398e213a45e9999dfe493).
Adapted for Goldbach Proofs.
-/

namespace ChenrayClassicalMassPair.ChenRay.GRay

open MeasureTheory intervalIntegral Set ChenrayClassicalMassPair.ChenRay.SieveFunctions

structure ClassicalBounds (F f : ℝ → ℝ) : Prop where
  F_ge : ∀ s, 3 ≤ s → 1 ≤ F s
  f_le : ∀ s, 2 ≤ s → f s ≤ 1

noncomputable def Fcl (A : ℝ) (F : ℝ → ℝ) (v : ℝ) : ℝ := if v ≤ 3 then A / v else F v

noncomputable def fcl (A δ : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v < 2 then -(A / (1 - δ)) * (2 - v) / v else f v

section
variable {A δ : ℝ} {F f : ℝ → ℝ}

lemma Fcl_eq (hF : LinearSieveFns A F f) {v : ℝ} (hv : 1 ≤ v) : Fcl A F v = F v := by
  unfold Fcl; split_ifs with h
  · exact (hF.F_init v hv h).symm
  · rfl

lemma fcl_eq {v : ℝ} (hv : 2 ≤ v) : fcl A δ f v = f v := by
  unfold fcl; rw [if_neg (not_lt.2 hv)]

lemma F_le3 (hF : LinearSieveFns A F f) {v : ℝ} (hv : 3 ≤ v) : F v ≤ A / 3 := by
  have h3 := hF.F_init 3 (by norm_num) le_rfl
  rw [← h3]; exact hF.F_anti (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) hv

lemma F_pos (hF : LinearSieveFns A F f) (hB : ClassicalBounds F f) (hA : 0 < A) {v : ℝ}
    (hv : 1 ≤ v) : 0 < F v := by
  by_cases h : v ≤ 3
  · rw [hF.F_init v hv h]; positivity
  · linarith [hB.F_ge v (by linarith)]

lemma f_nonneg (hF : LinearSieveFns A F f) (hB : ClassicalBounds F f) (hA : 0 < A) {v : ℝ}
    (hv : 2 ≤ v) : 0 ≤ f v := by
  have h := hF.f_eq v hv
  have hI : 0 ≤ ∫ u in (1 : ℝ)..(v - 1), F u :=
    integral_nonneg (by linarith) fun u hu => (F_pos hF hB hA hu.1).le
  rw [← h] at hI
  by_contra hneg; push Not at hneg
  nlinarith

lemma psi_eq (hF : LinearSieveFns A F f) {v : ℝ} (hv : 3 ≤ v) :
    v * F v = A + ∫ u in (2 : ℝ)..(v - 1), f u := hF.F_eq v hv

theorem massPair_classical (hF : LinearSieveFns A F f) (hB : ClassicalBounds F f) (hA : 3 ≤ A)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    MassPair δ (A / (1 - δ) * δ / (2 - δ)) (Fcl A F) (fcl A δ f) := by
  have hA0 : 0 < A := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  set A' := A / (1 - δ) with hA'
  have hA'A : A ≤ A' := by rw [hA', le_div_iff₀ h1δ]; nlinarith

  have hFA' : ∀ u, 1 - δ < u → Fcl A F u ≤ A' := by
    intro u hu
    unfold Fcl; split_ifs with h
    · rw [hA']; exact div_le_div_of_nonneg_left hA0.le h1δ hu.le
    · push Not at h; linarith [F_le3 hF h.le]
  have hfm := hF.f_mono
  have hFa := hF.F_anti
  refine ⟨div_nonneg (mul_nonneg (div_nonneg hA0.le h1δ.le) hδ0.le) (by linarith), by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro a b ha hab hb
    unfold Fcl; rw [if_pos hb, if_pos (hab.trans hb)]
    have hb0 : 0 < b := by linarith
    rw [mul_div_cancel₀ _ hb0.ne', mul_div_cancel₀ _ ha.ne']
  ·
    intro a b ha hab hb
    have hb1 : 2 ≤ b - 1 := by linarith
    rw [fcl_eq hb1]
    have hfb := f_nonneg hF hB hA0 hb1
    have hFb : Fcl A F b = F b := by unfold Fcl; rw [if_neg (not_le.2 hb)]
    rw [hFb, psi_eq hF hb.le]
    by_cases ha3 : a ≤ 3
    · have hFa' : a * Fcl A F a = A := by
        unfold Fcl; rw [if_pos ha3, mul_div_cancel₀ _ ha.ne']
      rw [hFa']
      have := monotone_integral_le hfm (a := 2) (b := b - 1) (by norm_num) (by linarith)
      nlinarith
    · push Not at ha3
      have hFa'' : Fcl A F a = F a := by unfold Fcl; rw [if_neg (not_le.2 ha3)]
      rw [hFa'', psi_eq hF ha3.le]
      have hi1 := mono_intervalIntegrable hfm (a := 2) (b := b - 1) (by norm_num) (by linarith)
      have hi2 := mono_intervalIntegrable hfm (a := 2) (b := a - 1) (by norm_num) (by linarith)
      have hsub := integral_interval_sub_left hi1 hi2
      have := monotone_integral_le hfm (a := a - 1) (b := b - 1) (by linarith) (by linarith)
      have e : b - 1 - (a - 1) = b - a := by ring
      rw [e] at this
      linarith
  ·
    intro a b ha hab
    have hb1 : 1 - δ < b - 1 := by linarith
    have hFb := hFA' (b - 1) hb1
    have phi_lt : ∀ v, 0 < v → v < 2 → v * fcl A δ f v = -A' * (2 - v) := by
      intro v hv hv2
      unfold fcl; rw [if_pos hv2, hA']; field_simp
    have phi_ge : ∀ v, 2 ≤ v → v * fcl A δ f v = ∫ u in (1 : ℝ)..(v - 1), F u := by
      intro v hv; rw [fcl_eq hv]; exact hF.f_eq v hv
    have ha0 : 0 < a := by linarith
    by_cases hb2 : b < 2
    · rw [phi_lt b (by linarith) hb2, phi_lt a ha0 (by linarith)]
      nlinarith
    · push Not at hb2
      have hFeq : Fcl A F (b - 1) = F (b - 1) := Fcl_eq hF (by linarith)
      rw [phi_ge b hb2]
      by_cases ha2 : a < 2
      · rw [phi_lt a ha0 ha2]
        have := antitone_le_integral hFa (a := 1) (b := b - 1) le_rfl (by linarith)
        rw [hFeq] at hFb ⊢
        nlinarith
      · push Not at ha2
        rw [phi_ge a ha2]
        have hi1 := anti_intervalIntegrable hFa (a := 1) (b := b - 1) le_rfl (by linarith)
        have hi2 := anti_intervalIntegrable hFa (a := 1) (b := a - 1) le_rfl (by linarith)
        have hsub := integral_interval_sub_left hi1 hi2
        have := antitone_le_integral hFa (a := a - 1) (b := b - 1) (by linarith) (by linarith)
        have e : b - 1 - (a - 1) = b - a := by ring
        rw [e] at this
        rw [hFeq]; linarith
  ·
    intro v hv
    unfold Fcl; split_ifs with h
    · rw [le_div_iff₀ hv]; linarith
    · exact hB.F_ge v (by push Not at h; linarith)
  ·
    intro v hv
    unfold fcl; split_ifs with h
    · have : 0 ≤ A' * (2 - v) / v := by
        apply div_nonneg _ (by linarith); exact mul_nonneg (by positivity) (by linarith)
      have e : -A' * (2 - v) / v = -(A' * (2 - v) / v) := by ring
      rw [e]; linarith
    · exact hB.f_le v (not_lt.1 h)
  ·
    intro u v hu huv
    unfold Fcl
    split_ifs with h1 h2 h2
    · exact div_le_div_of_nonneg_left hA0.le hu huv
    · linarith
    · push Not at h1
      have := F_le3 hF h1.le
      have : A / 3 ≤ A / u := div_le_div_of_nonneg_left hA0.le hu h2
      linarith
    · push Not at h1 h2
      exact hFa (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) huv
  ·
    intro u v hu huv
    have hu0 : 0 < u := by linarith
    unfold fcl
    split_ifs with h1 h2 h2
    ·
      have hv0 : 0 < v := by linarith
      rw [div_le_div_iff₀ hu0 hv0]
      have hA'0 : 0 ≤ A' := by positivity
      nlinarith
    · push Not at h2
      have : 0 ≤ A' * (2 - u) / u := by
        apply div_nonneg _ hu0.le; exact mul_nonneg (by positivity) (by linarith)
      have e : -(A / (1 - δ)) * (2 - u) / u = -(A' * (2 - u) / u) := by rw [hA']; ring
      rw [e]; linarith [f_nonneg hF hB hA0 h2]
    · linarith
    · push Not at h1 h2
      exact hfm (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) huv
  ·
    intro v hv
    unfold fcl
    split_ifs with h
    · have hv0 : 0 < v := by linarith
      have h2d : 0 < 2 - δ := by linarith
      rw [show -A' * (2 - v) / v = -(A' * (2 - v) / v) by ring, neg_le_neg_iff,
        show A / (1 - δ) * δ / (2 - δ) = A' * δ / (2 - δ) by rw [hA']]
      rw [div_le_div_iff₀ hv0 h2d]
      have hA'0 : 0 ≤ A' := by positivity
      nlinarith
    · push Not at h
      have := f_nonneg hF hB hA0 h
      have : 0 ≤ A / (1 - δ) * δ / (2 - δ) := by
        apply div_nonneg _ (by linarith); positivity
      linarith

theorem mass_bound_classical (hF : LinearSieveFns A F f) (hB : ClassicalBounds F f)
    (hA : 3 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {Z η et E : ℝ} {L : List Rosser.Item}
    (hZ : 0 < Z) (hη : A / (1 - δ) * δ / (2 - δ) ≤ η) (hG : Good Z δ η et E L) (k : ℤ) :
    (1 ≤ (k : ℝ) / (Z * et) → Rosser.W true k L ≤ Rosser.V L * (F ((k : ℝ) / (Z * et)) + E)) ∧
    (2 ≤ (k : ℝ) / (Z * et) →
      Rosser.V L * (f ((k : ℝ) / (Z * et)) - E) ≤ Rosser.W false k L) := by
  obtain ⟨_, _, h⟩ := mass_bound (massPair_classical hF hB hA hδ0 hδ) hZ hη hG
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hk : (0 : ℝ) < k := by
      have hk0 : 0 < (k : ℝ) / (Z * et) := by linarith
      have het : 0 < et := (Good.top_pos hG)
      rwa [div_pos_iff_of_pos_right (by positivity)] at hk0
    have := (h k).1 (by exact_mod_cast hk)
    rwa [Fcl_eq hF hs] at this
  · have := (h k).2 (by linarith)
    rwa [fcl_eq hs] at this

end

end ChenrayClassicalMassPair.ChenRay.GRay

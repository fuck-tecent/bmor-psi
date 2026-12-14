import Conjectures.Tfc.Q4OneOrbitNearBase

namespace Tf77

open TfcRoute251 Route255Cert
open scoped Topology

noncomputable section

theorem denseRange_tp : DenseRange tpFun := by
  have hR : Set.Ioc (-1 : ℝ) 1 ⊆ Subtype.val '' Set.range tpFun := by
    intro x hx
    let t : I := ⟨x, hx.1.le, hx.2⟩
    have ht : 0 < Route255Helpers.vFun t := by
      change 0 < (1 + x) / 2
      linarith only [hx.1]
    exact ⟨t, ⟨Nearby.pole t, Nearby.pole_tp ht⟩, rfl⟩
  intro t
  apply closure_subtype.mpr
  apply closure_mono hR
  rw [closure_Ioc (by norm_num : (-1 : ℝ) ≠ 1)]
  exact t.property

theorem profile_closed {A : Set I} (hA : IsClosed A) (h : ∀ x : X3, tpFun x ∈ A) :
    ∀ t : I, t ∈ A :=
  fun t => (closure_minimal (by rintro _ ⟨x, rfl⟩; exact h x) hA) (denseRange_tp t)

theorem profile_val_gap {q : ℝ} (hq : 3 ≤ q) (t : I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |Nearby.valAt t q a - Nearby.valAt t q b| := by
  rcases le_total a b with h | h
  · have hgap := Nearby.val_inc t hq ha h
    rw [abs_sub_comm a b, abs_sub_comm (Nearby.valAt t q a) (Nearby.valAt t q b),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith : 0 ≤ Nearby.valAt t q b - Nearby.valAt t q a)]
    exact hgap
  · have hgap := Nearby.val_inc t hq hb h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith : 0 ≤ Nearby.valAt t q a - Nearby.valAt t q b)]
    exact hgap

private theorem profile_val_cont (q : ℝ) (hq : 3 ≤ q) (t : I) :
    Continuous (Nearby.valAt t q) := by
  unfold Nearby.valAt
  exact continuous_id.add (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith)))

private theorem profile_val_cont_t (q : ℝ) (hq : 3 ≤ q) (a : ℝ) :
    Continuous (fun t : I => Nearby.valAt t q a) := by
  unfold Nearby.valAt
  exact continuous_const.add
    ((continuous_vI.rpow_const (fun _ => Or.inr (by linarith))).mul continuous_const)

theorem profile_val_inverse {q : ℝ} (hq : 3 ≤ q) (W : Field) (hW : ∀ t : I, 0 ≤ W t) :
    ∃ Y : Field, (∀ t : I, 0 ≤ Y t) ∧ ∀ t : I, Nearby.valAt t q (Y t) = W t := by
  have hsolve (t : I) : ∃ a, 0 ≤ a ∧ Nearby.valAt t q a = W t := by
    have hz : Nearby.valAt t q 0 = 0 := by
      unfold Nearby.valAt
      rw [Real.zero_rpow (by linarith : 2 * q - 3 ≠ 0), mul_zero, add_zero]
    have hmem : W t ∈ Set.Icc (Nearby.valAt t q 0) (Nearby.valAt t q (W t)) :=
      ⟨hz.symm ▸ hW t, Nearby.val_ge t q (hW t)⟩
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc (hW t) (profile_val_cont q hq t).continuousOn hmem
    exact ⟨a, ha.1, he⟩
  choose y hy he using hsolve
  have hY : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro t
    let g : I → ℝ := fun s => W s - Nearby.valAt s q (y t)
    have hg : Continuous g := W.continuous.sub (profile_val_cont_t q hq (y t))
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) ε hε
    refine ⟨δ, hδ, fun {s} hs => ?_⟩
    have h := hd hs
    have hgt : g t = 0 := by dsimp only [g]; rw [he t, sub_self]
    rw [Real.dist_eq, hgt, sub_zero] at h
    rw [Real.dist_eq]
    exact (profile_val_gap hq s (hy s) (hy t)).trans_lt (by simpa only [he s, g] using h)
  exact ⟨⟨y, hY⟩, hy, he⟩

end

end Tf77

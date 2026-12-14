import Conjectures.Tfc.Tf055.PackCapture

-- Conjectures.Tfc.Tf055.RelSeq
section UnitConjecturesTfcTf055RelSeq
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open Tf051Proof
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h v : Profile N}
open Dot042 (Domain dot mixed perturb testPair)

private theorem relSides (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᵐ x ∂volume,
      b*wt ((N:ℝ)/(2/p-1)) x ≤ f x ∧ f x ≤ B*wt ((N:ℝ)/(2/p-1)) x := by
  obtain ⟨b,B,hb,hB,h⟩ := twoSided hn hp hu ht |J t f|
  exact ⟨b,B,hb,hB,h _ _ ⟨by linarith,by linarith,hf,le_rfl⟩⟩

theorem relSeq {u : ℕ → ℝ} {g : ℕ → Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (tp : ∀ i, 0 < u i) (tu : Tendsto u atTop (𝓝 t)) (hg : ∀ i, Champion p (u i) (g i))
    (td : Tendsto (fun i=>massL2 (g i-f)) atTop (𝓝 0)) :
    (∀ i, ∃ C : ℝ, ∀ᵐ x ∂volume, |g i x/f x-1| ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᵐ x ∂volume, |g i x/f x-1| ≤ ε) ∧
    Tendsto (fun i=>J (u i) (g i)-J t f) atTop (𝓝 0) ∧
    Tendsto (fun i=>entropy (g i)-entropy f) atTop (𝓝 0) := by
  obtain ⟨b,_,hb,_,h⟩ := relSides hn hp hu ht hf
  obtain ⟨tj,te⟩ := costLimit hn hp hu ht hf tp tu hg td
  refine ⟨?_,?_,by simpa using tj.sub_const (J t f),by simpa using te.sub_const (entropy f)⟩
  · intro i
    obtain ⟨a,B,ha,hB,k⟩ := relSides hn hp hu (tp i) (hg i)
    refine ⟨B/b+1,?_⟩
    filter_upwards [h,k] with x hx hy
    have fx := (mul_pos hb (wt_pos _ x)).trans_le hx.1
    have gx := (mul_pos ha (wt_pos _ x)).trans_le hy.1
    have hz : g i x/f x ≤ B/b := by
      apply (div_le_iff₀ fx).mpr
      exact hy.2.trans (by
        have he := mul_le_mul_of_nonneg_left hx.1 (div_pos hB hb).le
        rwa [←mul_assoc,div_mul_cancel₀ _ hb.ne'] at he)
    exact abs_le.mpr ⟨by linarith [div_pos gx fx,div_pos hB hb],by linarith⟩
  intro ε he
  filter_upwards [capture hn hp hu ht hf tp tu hg td _ (mul_pos he hb)] with i hi
  filter_upwards [h,hi] with x hx hd
  have fx := (mul_pos hb (wt_pos _ x)).trans_le hx.1
  rw [div_sub_one fx.ne',abs_div,abs_of_pos fx]
  exact (div_le_iff₀ fx).mpr (hd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx.1 he.le))

theorem relBound (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ x ∂volume, |f x^(2-2/p)| ≤ B ∧ |f x^(2-2/p)*Real.log (f x)| ≤ B := by
  obtain ⟨b,B,hb,hB,h⟩ := relSides hn hp hu ht hf
  have hq := div_nonneg (Nat.cast_nonneg N) (sub_pos.mpr (indices hp hu).1).le
  let a := 2-2/p
  have ha : 0 < a := sub_pos.mpr (indices hp hu).2
  have hp' := Real.rpow_pos_of_pos hB a
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=B^a)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  refine ⟨max (B^a) (D/a),hp'.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h] with x hx
  have fx := (mul_pos hb (wt_pos _ x)).trans_le hx.1
  have fx' := hx.2.trans (mul_le_of_le_one_right hB.le (wt_le hq x))
  have hx' := Real.rpow_le_rpow fx.le fx' ha.le
  have pos := Real.rpow_pos_of_pos fx a
  refine ⟨(abs_of_pos pos).le.trans (hx'.trans (le_max_left _ _)),?_⟩
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ ha).mpr
  have e := hD (f x^a) ⟨pos.le,hx'⟩
  change ‖f x^a * Real.log (f x^a)‖ ≤ D at e
  rw [Real.log_rpow fx,Real.norm_eq_abs,mul_comm a,←mul_assoc,abs_mul,
    abs_of_pos ha] at e
  exact e

end TF55
end
end UnitConjecturesTfcTf055RelSeq

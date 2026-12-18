import Conjectures.Goldbach.ZetaZeroCountExplicit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Count032
open Finset
noncomputable section

def axis (t : ℝ) : ℂ := 1/2 + (t:ℂ)*Complex.I
def ord (s : ℂ) : ℝ := (analyticOrderNatAt riemannZeta s : ℝ)
def weight (t : ℝ) := ord (axis t)
theorem nn (t : ℝ) : 0 ≤ weight t := by unfold weight ord; positivity

def main (t : ℝ) := t/(2*Real.pi)*Real.log (t/(2*Real.pi*Real.exp 1)) + 7/8
def Count : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
  (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
  |(∑ s ∈ Z, ord s) - main T| ≤ 0.2 * Real.log T + 5

theorem slope {Y u v : ℝ} (hv : 3 ≤ v) (hv' : v ≤ u) (hu : u ≤ Y) :
    main u - main v ≤ (u-v) * Real.log Y := by
  have vp : 0 < v := by linarith
  have up : 0 < u := by linarith
  have py : 1 ≤ Y := by linarith
  let c := 2 * Real.pi
  have hc : 1 ≤ c := by unfold c; linarith [Real.pi_gt_three]
  have cp : 0 < c := by linarith
  have logUpper : Real.log (u/(c*Real.exp 1)) ≤ Real.log Y - 1 := by
    rw [Real.log_div up.ne' (by positivity), Real.log_mul cp.ne' (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_nonneg hc, Real.log_le_log up hu]
  have ratio : v * Real.log (u/v) ≤ u-v := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos up vp)) vp.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ vp.ne', mul_one]
  have diff : Real.log (v/(c*Real.exp 1)) = Real.log (u/(c*Real.exp 1)) - Real.log (u/v) := by
    rw [Real.log_div vp.ne' (by positivity), Real.log_div up.ne' (by positivity),
      Real.log_div up.ne' vp.ne']
    ring
  change u/c * Real.log (u/(c*Real.exp 1)) + 7/8 -
    (v/c * Real.log (v/(c*Real.exp 1)) + 7/8) ≤ _
  rw [diff]
  calc
    _ = ((u-v)*Real.log (u/(c*Real.exp 1)) + v * Real.log (u/v))/c := by ring
    _ ≤ ((u-v)*(Real.log Y - 1) + (u-v))/c :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left logUpper (sub_nonneg.mpr hv')) ratio) cp.le
    _ = ((u-v)*Real.log Y)/c := by ring
    _ ≤ _ := div_le_self (mul_nonneg (sub_nonneg.mpr hv') (Real.log_nonneg py)) hc

def full (I : Set ℝ) (S : Finset ℝ) : Prop :=
  ∀ y, y ∈ S ↔ y ∈ I ∧ 0 < analyticOrderNatAt riemannZeta (axis y)

def table (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0

def embed : ℝ ↪ ℂ := ⟨axis, fun x y h => by
  simpa [axis] using congrArg Complex.im h⟩

theorem restrict {T : ℝ} {Z : Finset ℂ} (hz : table T Z) {I : Set ℝ}
    (hi : I ⊆ Set.Ioc 0 T) : ∃ S, full I S ∧ S.map embed ⊆ Z := by
  classical
  let S := (Z.image Complex.im).filter
    (fun y => y ∈ I ∧ 0 < analyticOrderNatAt riemannZeta (axis y))
  have hx (y : ℝ) (hy : y ∈ I) (h : 0 < analyticOrderNatAt riemannZeta (axis y)) :
      axis y ∈ Z := by
    apply (hz _).mpr
    have he := apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'
    exact ⟨by norm_num [axis], by norm_num [axis], by simpa [axis] using (hi hy).1,
      by simpa [axis] using (hi hy).2,he⟩
  refine ⟨S,fun y => ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_image.mpr ⟨axis y,hx y h.1 h.2,by simp [axis]⟩,h⟩
  · intro z h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact hx y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2

theorem first {s : ℝ} (h : Count) (hs : s ≤ 4) :
    ∃ S, full (Set.Ico s (s+1) ∩ Set.Ioi 0) S ∧ ∑ y ∈ S, weight y ≤ 10*Real.log (|s|+3) := by
  obtain ⟨Z,hz,hc⟩ := h 5 (by norm_num)
  obtain ⟨S,he,hin⟩ := restrict (I:=Set.Ico s (s+1) ∩ Set.Ioi 0) hz
    (fun _ hy => ⟨hy.2,by linarith [hy.1.2]⟩)
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=ord) hin (fun _ _ _ => by unfold ord;positivity)
  rw [sum_map] at h1
  have h2 : main 5 ≤ 7/8 := by
    have hpi := Real.pi_pos
    have hx : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    have hu : 5/(2*Real.pi*Real.exp 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    unfold main
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (by positivity) hu))
  have h3 : 1 ≤ Real.log (|s|+3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,abs_nonneg s]
  refine ⟨S,he,h1.trans ?_⟩
  linarith [(abs_le.mp hc).2, Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]

theorem rest {s : ℝ} (h : Count) (hs : 4 ≤ s) :
    ∃ S, full (Set.Ico s (s+1) ∩ Set.Ioi 0) S ∧ ∑ y ∈ S, weight y ≤ 10*Real.log (|s|+3) := by
  obtain ⟨Z,hz,hc⟩ := h (s+1) (by linarith)
  obtain ⟨W,hw,hb⟩ := h (s-1) (by linarith)
  obtain ⟨S,he,hin⟩ := restrict (I:=Set.Ico s (s+1) ∩ Set.Ioi 0) hz
    (fun _ hy => ⟨hy.2,hy.1.2.le⟩)
  have hd : Disjoint W (S.map embed) := by
    apply disjoint_left.mpr
    intro z hw' hz'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz'
    have hh := ((hw _).mp hw').2.2.2.1
    change (axis y).im ≤ s-1 at hh
    have hy' : y ≤ s-1 := by simpa [axis] using hh
    linarith [((he y).mp hy).1.1.1]
  have hun : W ∪ S.map embed ⊆ Z := by
    refine union_subset ?_ hin
    intro z h'
    obtain ⟨u,v,w,b,e⟩ := (hw z).mp h'
    exact (hz z).mpr ⟨u,v,w,by linarith,e⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=ord) hun (fun _ _ _ => by unfold ord;positivity)
  rw [sum_union hd,sum_map] at h1
  change (∑ z ∈ W, ord z) + ∑ y ∈ S, weight y ≤ _ at h1
  have h2 : 3/2 ≤ Real.log (s+3) := by
    rw [Real.le_log_iff_exp_le (by linarith),show (3/2:ℝ)=1+1/2 by norm_num,Real.exp_add,Real.exp_half]
    have hx : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hy : Real.sqrt (Real.exp 1) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    exact (mul_le_mul hx hy (Real.sqrt_nonneg _) (by norm_num)).trans (by linarith)
  have h3 := Real.log_le_log (show 0 < s-1 by linarith) (show s-1 ≤ s+3 by linarith)
  have h4 := Real.log_le_log (show 0 < s+1 by linarith) (show s+1 ≤ s+3 by linarith)
  have h5 := slope (v:=s-1) (u:=s+1) (Y:=s+3) (by linarith) (by linarith) (by linarith)
  refine ⟨S,he,?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ s)]
  linarith only [h1,h2,h3,h4,h5,(abs_le.mp hc).2,(abs_le.mp hb).1]
end
end Count032

namespace Count032
theorem density : Count := by
  intro T hT
  obtain ⟨Z, hz, hc⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  refine ⟨Z,hz,?_⟩
  rw [Nat.cast_sum] at hc
  exact hc
end Count032

theorem Conjectures.TriangleLogSaving.Y032V2 : (
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∀ s : ℝ, ∃ Γ : Finset ℝ, full (Set.Ico s (s+1) ∩ Set.Ioi 0) Γ ∧
 ((∑ y ∈ Γ, mult y):ℝ) ≤ 10*Real.log (|s|+3)) := by
  intro ρ mult full s
  have h := (le_total s 4).elim (Count032.first Count032.density) (Count032.rest Count032.density)
  obtain ⟨S,hf,hb⟩ := h
  refine ⟨S,hf,?_⟩
  exact hb

import Conjectures.Goldbach.BuchstabD1aMultibandL1.Raised
/- Adapted from tazocin and Goldbach-Proofs contributors, WeakChenUnrestrictedComplementMass, Apache-2.0. -/
namespace ChenMass
open WangSieve
open Dyadic2k.RI (rosserSieveAmplitude_eq)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne


theorem widerate0_le_Pure {z x y d t : ℝ} (h : wideCell z x y d t) :
    rate0 z x y t ≤ Pure z x y t := by
  have hz : 0 < z := by linarith only [h.pos]
  have hx : 0 < x := hz.trans h.low
  have hs : 1 < t := by linarith only [h.min_s]
  have ht : 0 < t := zero_lt_one.trans hs
  have hc : densityLimit z * (2 * Real.exp Real.eulerMascheroniConstant / t) =
      4 / (z*t) := by
    rw [densityLimit,Real.exp_neg]
    field_simp
    ring
  by_cases hu : t ≤ 3
  · have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
      jr1965Section13HatSourceContract hs hu
    have hf : suzukiContinuousUpperFactor t = 2 * Real.exp Real.eulerMascheroniConstant / t := by
      rw [suzukiContinuousUpperFactor,eq_div_iff ht.ne']
      rw [rosserSieveAmplitude_eq] at he
      linarith only [he]
    rw [rate0,hf,hc,Pure,ite_eq_left hu,add_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (Price.log_ratio_upper hx h.order) (by positivity)
  · have hl : 3 ≤ t := le_of_not_ge hu
    have he := suzukiContinuousUpperFactor_eq_second_source_formula
      jr1965Section13HatSourceContract hl h.max_s
    have hv : 0 ≤ (t-3)/(t-1) := div_nonneg (sub_nonneg.mpr hl) (by linarith)
    have hp : 0 ≤ 4/(z*t) * (1+PricePoly ((t-3)/(t-1))) := by
      unfold PricePoly
      positivity
    have hb : densityLimit z * suzukiContinuousUpperFactor t ≤
        4/(z*t) * (1+PricePoly ((t-3)/(t-1))) := by
      rw [he,rosserSieveAmplitude_eq,← mul_assoc,hc]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Price.integral_upper hl h.max_s))
        (by positivity)
    rw [rate0,Pure,ite_eq_right hu]
    exact mul_le_mul hb (Price.log_ratio_upper hx h.order)
      (Real.log_nonneg ((one_le_div hx).mpr h.order)) hp

end ChenMass

noncomputable section
namespace ChenMass.Grid
open Finset
def widetest (c : Row) : Bool := decide (
  26700 ≤ c.z ∧ c.z ≤ 30000 ∧ c.z < c.x ∧ c.x ≤ c.y ∧ c.y ≤ 100000 ∧
  (c.y ≤ 99840 ∨ c.y+c.r+3 ≤ 149670) ∧ c.y+c.r+3 ≤ 173985 ∧
  3*c.z ≤ 2*c.r ∧ c.r ≤ 5*c.z ∧
  (c.z ≤ 27000 ∨ (c.y+2*c.z ≤ 130350 ∧ c.r+3 ≤ 134970)))

def wideallTests (f : ℕ → Row) : ℕ → Bool
  | 0 => true
  | n+1 => wideallTests f n && widetest (f n)

theorem widetests {f : ℕ → Row} {n : ℕ} (h : wideallTests f n = true) :
    ∀ j < n, widetest (f j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [wideallTests, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · exact ih h.1 j hlt
    exact h.2

theorem widetest_spec {c : Row} (h : widetest c = true) :
    26700 ≤ c.z ∧ c.z ≤ 30000 ∧ c.z < c.x ∧ c.x ≤ c.y ∧ c.y ≤ 100000 ∧
    (c.y ≤ 99840 ∨ c.y+c.r+3 ≤ 149670) ∧ c.y+c.r+3 ≤ 173985 ∧
    3*c.z ≤ 2*c.r ∧ c.r ≤ 5*c.z ∧
    (c.z ≤ 27000 ∨ (c.y+2*c.z ≤ 130350 ∧ c.r+3 ≤ 134970)) := by
  exact of_decide_eq_true h

theorem widescale_mul {c : Row} (h : widetest c = true) :
    unit c.z * scale c = unit c.r := by
  have hz : 0 < (c.z:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 26700) (widetest_spec h).1)
  unfold unit scale
  field_simp

set_option maxHeartbeats 600000 in
theorem widecell {c : Row} (h : widetest c = true) :
    wideCell (unit c.z) (unit c.x) (unit c.y) (unit (c.r+3)) (scale c) := by
  obtain ⟨hz,hz',hx,hy,hc,hm,hd,hr,hr',ha⟩ := widetest_spec h
  have hp : 0 < (c.z : ℝ) := by exact_mod_cast (by omega : 0 < c.z)
  have hlo : (26700:ℝ) ≤ c.z := by exact_mod_cast hz
  have hhi : (c.z:ℝ) ≤ 30000 := by exact_mod_cast hz'
  have hx' : (c.z:ℝ) < c.x := by exact_mod_cast hx
  have hy' : (c.x:ℝ) ≤ c.y := by exact_mod_cast hy
  have hc' : (c.y:ℝ) ≤ 100000 := by exact_mod_cast hc
  have hd' : (c.y:ℝ)+c.r+3 ≤ 173985 := by exact_mod_cast hd
  have hr₁ : 3*(c.z:ℝ) ≤ 2*c.r := by exact_mod_cast hr
  have hr₂ : (c.r:ℝ) ≤ 5*c.z := by exact_mod_cast hr'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · rcases hm with hm|hm
    · left
      have : (c.y:ℝ) ≤ 99840 := by exact_mod_cast hm
      unfold unit; linarith
    right
    have : (c.y:ℝ)+c.r+3 ≤ 149670 := by exact_mod_cast hm
    unfold unit; push_cast; linarith
  · unfold unit; push_cast; linarith
  · exact (le_div_iff₀ hp).mpr (by linarith)
  · exact (div_le_iff₀ hp).mpr hr₂
  · rw [widescale_mul h]
    unfold unit; push_cast; linarith
  · rcases ha with ha|⟨h₁,h₂⟩
    · left
      have : (c.z:ℝ) ≤ 27000 := by exact_mod_cast ha
      unfold unit; linarith
    right
    have he : (c.y:ℝ)+2*c.z ≤ 130350 := by exact_mod_cast h₁
    have hf : (c.r:ℝ)+3 ≤ 134970 := by exact_mod_cast h₂
    unfold unit; push_cast
    constructor <;> linarith

private theorem denom_pos {c : Row} (h : widetest c = true) :
    0 < c.z ∧ 0 < c.x ∧ 0 < c.y ∧ 0 < c.r ∧ 0 < v c ∧ 0 < den c := by
  obtain ⟨hz,_,hx,hy,_,_,_,hr,_⟩ := widetest_spec h
  have h₁ : 0 < c.z := by omega
  have h₂ : 0 < c.x := by omega
  have h₃ : 0 < c.y := by omega
  have h₄ : 0 < c.r := by omega
  have h₅ : 0 < v c := by unfold v; omega
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
  unfold den
  positivity

private theorem ratio {c : Row} (h : widetest c = true) :
    (1 + if scale c ≤ 3 then 0 else PricePoly ((scale c-3)/(scale c-1))) =
      (terms (u c) (v c) : ℝ)/(51975*(v c:ℝ)^12) := by
  obtain ⟨hz,_,_,_,hv,_⟩ := denom_pos h
  rw [← terms_eq _ _ hv]
  have hz' : 0 < (c.z:ℝ) := Nat.cast_pos.mpr hz
  have hv' : c.z < c.r := by unfold v at hv; omega
  have hp : (c.z:ℝ) < c.r := by exact_mod_cast hv'
  split
  · next he =>
      have ht := (div_le_iff₀ hz').mp he
      have hc : c.r ≤ 3*c.z := by exact_mod_cast ht
      simp [u, Nat.sub_eq_zero_of_le hc, PricePoly]
  · next he =>
      have ht := (lt_div_iff₀ hz').mp (lt_of_not_ge he)
      have hc : 3*c.z < c.r := by exact_mod_cast ht
      have heq : (scale c-3)/(scale c-1) = (u c:ℝ)/v c := by
        rw [scale,u,v,Nat.cast_sub hc.le,Nat.cast_sub hv'.le]
        push_cast
        have hv1 : (c.r:ℝ) - c.z ≠ 0 := (sub_pos.mpr hp).ne'
        have hv2 : (c.r:ℝ)/c.z - 1 ≠ 0 :=
          (sub_pos.mpr ((one_lt_div hz').mpr hp)).ne'
        field_simp
      rw [heq]

private theorem clear (x y r t w : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hw : 0 < w) :
    4/(r/300000) * (t/(51975*w^12)) *
      ((y/300000-x/300000)*(x/300000+y/300000)/(2*(x/300000)*(y/300000))) =
      1200000*(y-x)*(x+y)*t/(2*r*x*y*51975*w^12) := by
  field_simp
  ring

theorem wideamount_eq {c : Row} (h : widetest c = true) : amount c = (num c:ℝ)/den c := by
  obtain ⟨_,hx,hy,hr,hv,_⟩ := denom_pos h
  have hxy := (widetest_spec h).2.2.2.1
  rw [amount, Pure, widescale_mul h, ratio h, num, den, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hxy]
  unfold unit
  push_cast
  exact clear _ _ _ _ _ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hv)

theorem wideamount_le {c : Row} (h : widetest c = true) : amount c ≤ (roundUp c:ℝ)/10^9 := by
  have hd := (denom_pos h).2.2.2.2.2
  rw [wideamount_eq h, div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
  have hlt : num c * 10^9 < roundUp c * den c :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast hlt.le

theorem widetotal_bound {f : ℕ → Row} {n : ℕ} (h : ∀ i < n, widetest (f i) = true) :
    (∑ i ∈ range n, amount (f i)) ≤ (total f n:ℝ)/10^9 := by
  rw [total_sum, Nat.cast_sum, Finset.sum_div]
  exact sum_le_sum fun i hi => wideamount_le (h i (mem_range.mp hi))

end ChenMass.Grid
end
noncomputable section
namespace ChenMass.Grid
open Filter Finset WangSieve

private theorem H_nonneg (N : ℕ) : 0 ≤ WangSieve.H N := by
  have hs : 0 ≤ sing N := le_trans (by norm_num) (sing_half N)
  exact div_nonneg (mul_nonneg hs (Nat.cast_nonneg N)) (sq_nonneg _)

theorem widesum_of_estimates {n : ℕ} {f : ℕ → Row} {B : ℝ}
    (valid : ∀ j < n, widetest (f j) = true)
    (price : (∑ j ∈ range n, Pure (unit (f j).z) (unit (f j).x) (unit (f j).y)
      (scale (f j))) < B)
    (estimate : ∀ j < n, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      charge N (f j) ≤ (rate0 (unit (f j).z) (unit (f j).x) (unit (f j).y)
        (scale (f j)) + ε) * WangSieve.H N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range n, charge N (f j)) ≤ B * WangSieve.H N := by
  let r := fun j => rate0 (unit (f j).z) (unit (f j).x) (unit (f j).y) (scale (f j))
  have hr : (∑ j ∈ range n, r j) < B :=
    lt_of_le_of_lt (sum_le_sum fun j hj =>
      widerate0_le_Pure (widecell (valid j (mem_range.mp hj)))) price
  let δ := (B - ∑ j ∈ range n, r j) / ((n:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  have ht : ((n:ℝ)+1)*δ = B - ∑ j ∈ range n, r j := mul_div_cancel₀ _ (by positivity)
  have he : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range n, Even N →
      charge N (f j) ≤ (r j + δ) * WangSieve.H N :=
    (eventually_all_finset _).mpr fun j hj => estimate j (mem_range.mp hj) δ hδ
  filter_upwards [he] with N hN hEven
  refine (sum_le_sum (fun j hj => hN j hj hEven)).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,hδ]) (H_nonneg N)

end ChenMass.Grid
end

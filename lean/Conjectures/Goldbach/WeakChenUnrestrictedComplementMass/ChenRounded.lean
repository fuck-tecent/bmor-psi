import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenGrid
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPriceTerms

/-!
Round each charge upward after clearing the rational denominators.
Adapted from the directed rounding technique in WangS7.Grid, Goldbach-Proofs,
PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean, Apache-2.0, revision
c6a5a42cd0b842eec733443a0beacaa839792dba. Both the variable mesh
and the polynomial are different, including the range below 3.
-/
noncomputable section
namespace ChenMass.Grid
open Finset

def u (c : Row) : ℕ := c.r - 3*c.z
def v (c : Row) : ℕ := c.r - c.z
def num (c : Row) : ℕ := 1200000*(c.y-c.x)*(c.x+c.y)*terms (u c) (v c)
def den (c : Row) : ℕ := 2*c.r*c.x*c.y*51975*(v c)^12
def roundUp (c : Row) : ℕ := num c * 10^9 / den c + 1
def total (f : ℕ → Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + roundUp (f n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem totalFirst : total first 100 = 1252949029 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem totalSecond : total second 700 = 14902732549 := by decide +kernel

theorem total_sum (f : ℕ → Row) (n : ℕ) :
    total f n = ∑ i ∈ range n, roundUp (f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

def amount (c : Row) := Pure (unit c.z) (unit c.x) (unit c.y) (scale c)

private theorem denom_pos {c : Row} (h : test c = true) :
    0 < c.z ∧ 0 < c.x ∧ 0 < c.y ∧ 0 < c.r ∧ 0 < v c ∧ 0 < den c := by
  obtain ⟨hz,_,hx,hy,_,_,_,hr,_⟩ := test_spec h
  have h₁ : 0 < c.z := by omega
  have h₂ : 0 < c.x := by omega
  have h₃ : 0 < c.y := by omega
  have h₄ : 0 < c.r := by omega
  have h₅ : 0 < v c := by unfold v; omega
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
  unfold den
  positivity

private theorem ratio {c : Row} (h : test c = true) :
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

theorem amount_eq {c : Row} (h : test c = true) : amount c = (num c:ℝ)/den c := by
  obtain ⟨_,hx,hy,hr,hv,_⟩ := denom_pos h
  have hxy := (test_spec h).2.2.2.1
  rw [amount, Pure, scale_mul h, ratio h, num, den, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hxy]
  unfold unit
  push_cast
  exact clear _ _ _ _ _ (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hv)

theorem amount_le {c : Row} (h : test c = true) : amount c ≤ (roundUp c:ℝ)/10^9 := by
  have hd := (denom_pos h).2.2.2.2.2
  rw [amount_eq h, div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
  have hlt : num c * 10^9 < roundUp c * den c :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast hlt.le

theorem total_bound {f : ℕ → Row} {n : ℕ} (h : ∀ i < n, test (f i) = true) :
    (∑ i ∈ range n, amount (f i)) ≤ (total f n:ℝ)/10^9 := by
  rw [total_sum, Nat.cast_sum, Finset.sum_div]
  exact sum_le_sum fun i hi => amount_le (h i (mem_range.mp hi))

theorem front_charge : (∑ i ∈ range 100, amount (first i)) ≤ 125295/100000 := by
  apply (total_bound validFirst).trans
  rw [totalFirst]
  norm_num

theorem main_charge : (∑ i ∈ range 700, amount (second i)) ≤ 1490274/100000 := by
  apply (total_bound validSecond).trans
  rw [totalSecond]
  norm_num

end ChenMass.Grid
end

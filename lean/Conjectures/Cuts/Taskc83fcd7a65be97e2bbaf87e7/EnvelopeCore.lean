import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Grid
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Gate
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongDefs

/-!
Strict cut analogue of the integer enclosures of 1t1b5i7 in
Taskdb224990207d55f40b279c8c, BridgeAndCheck, 97e63d23f, Apache-2.0.
The wheel and centre estimates are from wanyank, Task0ad539d62a93ecfbfe274a9d,
be18a54a4, Apache-2.0.  On this band the seventh-order expansion is exact.
The rate of the centre is sixteen times the rate of the short moments.
-/

namespace QuadAP

open Finset PrimePowerAP PrimePowerAP.WheelCertificate PrimePowerAP.Long PrimePowerAP.FiniteBand
open scoped ArithmeticFunction.Moebius

private theorem scale_envelope {r f h F ρ d L j s t m v sl su cl cu : ℝ}
    (hr : 0 < r) (hf : 0 ≤ f) (hh : 0 ≤ h) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hρ : f * ρ = F * h) (hj : r * L ≤ j)
    (hs : sl ≤ 840 * r * s ∧ 840 * r * s ≤ su)
    (hc : cl ≤ F * (16 * r) * m ∧ F * (16 * r) * m ≤ cu)
    (ht : |t - ρ * m| ≤ d * L)
    (hv : s + t ≤ v ∧ v ≤ s + t + 13 * L) :
    16 * f * sl + 840 * h * cl - 16 * 840 * f * (d + 13) * j ≤ 16 * 840 * f * r * v ∧
    16 * 840 * f * r * v ≤ 16 * f * su + 840 * h * cu + 16 * 840 * f * (d + 13) * j := by
  have hlo : s + ρ * m - (d + 13) * L ≤ v := by linarith only [hv.1, (abs_le.mp ht).1, hL]
  have hhi : v ≤ s + ρ * m + (d + 13) * L := by linarith only [hv.2, (abs_le.mp ht).2]
  have hden : 0 ≤ 16 * 840 * f * r := by positivity
  have hs' : 0 ≤ 16 * f := by positivity
  have hc' : 0 ≤ 840 * h := by positivity
  have herr := mul_le_mul_of_nonneg_left hj (show 0 ≤ 16 * 840 * f * (d + 13) by positivity)
  have hm := congrArg (fun x : ℝ => 16 * 840 * r * m * x) hρ
  constructor
  · linarith only [hm, herr, mul_le_mul_of_nonneg_left hlo hden,
      mul_le_mul_of_nonneg_left hs.1 hs', mul_le_mul_of_nonneg_left hc.1 hc']
  · linarith only [hm, herr, mul_le_mul_of_nonneg_left hhi hden,
      mul_le_mul_of_nonneg_left hs.2 hs', mul_le_mul_of_nonneg_left hc.2 hc']

variable (long_bound : ∀ {q a x : ℕ}, Even4AP.Good q →
    a < q → a.Coprime q → 99900000000 ≤ x → x ≤ 1000999999999 →
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long 1000000000 n) -
      Rank.rho q * ∑ d ∈ divs 1000000000 x, (μ d : ℝ) * mainTerm 1000000000 x d| ≤
      (((nonzeroDivs 1000000000 x).card : ℝ) * D q + K q) * Real.log x)
include long_bound in
theorem envelope_of_long {q a J : ℕ} (hm : Even4AP.Good q)
    (ha : a < q) (hc : a.Coprime q) (hJ : 0 < J)
    (hl : 99900000000 ≤ Strict.node (Even4AP.rate q) J)
    (hu : Strict.node (Even4AP.rate q) J ≤ 1000999999999) :
    let R := Even4AP.rate q
    let x := Strict.node R J
    let f := Center.F * Rank.denominator q
    let h := Rank.numerator
    let S := Strict.side R q 1000000000 a J
    let C := Center.center (16 * R) 1000000000 x
    let E := (nonzeroDivs 1000000000 x).card * D q + K q + 13
    (16 : ℝ) * f * S false + 840 * h * C.lo - 16 * 840 * f * E * J ≤
      16 * 840 * (f : ℝ) * (R : ℕ) * psi q a x ∧
    16 * 840 * (f : ℝ) * (R : ℕ) * psi q a x ≤
      (16 : ℝ) * f * S true + 840 * h * C.hi + 16 * 840 * f * E * J := by
  intro R x f h S C E
  have hx3 : 3 ≤ x := le_trans (by decide) hl
  have hx : 1 ≤ x := by omega
  have hq : 0 < q := lt_of_lt_of_le (by decide) (Even4AP.good_mod_bounds hm).1
  have hden : 0 < Rank.denominator q :=
    Nat.mul_pos (by decide) (Nat.totient_pos.mpr hq)
  have hρ : (f : ℝ) * Rank.rho q = (Center.F : ℝ) * h := by
    have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast hden
    dsimp only [f, h, Rank.rho]
    rw [Nat.cast_mul]
    field_simp
  have hr : (0 : ℝ) < (R : ℕ) := by exact_mod_cast R.2
  have hj : ((R : ℕ) : ℝ) * Real.log x ≤ J := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hr).mp (Strict.node_bounds R hJ).2.1).le
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hs := Strict.short_bounds_node (R := R) (q := q) (a := a) (B := 1000000000)
    (by decide) hJ
  have hv := full_mass_bounds 1000000000 q a x (by decide) hx
    (lt_of_le_of_lt hu (by decide)) (lt_of_le_of_lt hu (by decide))
  change mass 1000000000 q a x ≤ psi q a x ∧
    psi q a x ≤ mass 1000000000 q a x + 13 * Real.log x at hv
  unfold mass at hv
  rw [Finset.sum_add_distrib] at hv
  have hc' := Center.center_ok (16 * R) (B := 1000000000) (by decide) hx3
  unfold Boxes.Contains at hc'
  have h16 : (((16 * R : ℕ+) : ℕ) : ℝ) = 16 * (R : ℕ) := by
    change ((16 * (R : ℕ) : ℕ) : ℝ) = _
    push_cast
    rfl
  rw [h16] at hc'
  have ht := long_bound hm ha hc hl hu
  rw [← (show Nat.mod a q = a from Nat.mod_eq_of_lt ha)] at ht
  have hE : (E : ℝ) = ((nonzeroDivs 1000000000 x).card : ℝ) * D q + K q + 13 := by
    unfold E
    push_cast
    rfl
  rw [hE]
  exact scale_envelope hr (Nat.cast_nonneg f) (Nat.cast_nonneg h) (by positivity) hlog hρ hj
    hs hc' ht hv


/-! Each cell test uses the opposite endpoint for the main term and the
Chebyshev function.  The square root at the lower endpoint suffices for
the entire closed interval between the two nodes. -/

theorem CoversSide.gate {q a J : ℕ} {u : Bool} (h : CoversSide q a J u) :
    Gate q J u (Strict.side (Even4AP.rate q) q 1000000000 a J u) := by
  obtain ⟨t, ht, hs⟩ := h
  have hv : 0 ≤ (q.totient : ℤ) := by positivity
  have hf : 0 ≤ (16 : ℤ) * (↑(Center.F * Rank.denominator q) : ℤ) := by positivity
  cases u <;> simp only [Gate, Bool.false_eq_true, ite_false, ite_true] at ht hs ⊢
  · exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_sub
      (add_le_add (mul_le_mul_of_nonneg_left hs hf) le_rfl) le_rfl) hv)
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hs hf) le_rfl) le_rfl) hv) ht

private theorem compare_cell {v d l n r s w A B y L U : ℝ}
    (hv : 0 < v) (hd : 0 < d) (hln : l ≤ n) (hnr : n ≤ r) (hs : s ≤ w)
    (hA : A ≤ y) (hB : y ≤ B)
    (hL : L ≤ d * A) (hU : d * B ≤ U)
    (hl : d * (r - v * 4 * s) ≤ v * L)
    (hu : v * U ≤ d * (l + v * 4 * s)) :
    |y - n / v| ≤ 4 * w := by
  have lo : r - v * 4 * s ≤ v * y := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_left_comm d v]
    exact hl.trans (mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hA hd.le)) hv.le)
  have hi : v * y ≤ l + v * 4 * s := by
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_left_comm d v]
    exact le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hB hd.le).trans hU) hv.le) hu
  have hs' := mul_le_mul_of_nonneg_left hs hv.le
  have low : n / v ≤ y + 4 * w := (div_le_iff₀ hv).mpr (by linarith only [lo, hnr, hs'])
  have high : y - 4 * w ≤ n / v := (le_div_iff₀ hv).mpr (by linarith only [hi, hln, hs'])
  exact abs_le.mpr ⟨by linarith only [low], by linarith only [high]⟩

include long_bound in
theorem of_cell_of_long {q a J n : ℕ} (hm : Even4AP.Good q) (ha : a < q) (hc : a.Coprime q)
    (hJ : 0 < J)
    (hl : 99900000000 ≤ Strict.node (Even4AP.rate q) J)
    (hu : Strict.node (Even4AP.rate q) (J + 1) ≤ 1000999999999)
    (hln : Strict.node (Even4AP.rate q) J ≤ n)
    (hnr : n ≤ Strict.node (Even4AP.rate q) (J + 1))
    (hs : CoversSide q a J false ∧ CoversSide q a (J + 1) true) :
    |psi q a n - (n : ℝ) / q.totient| ≤ 4 * Real.sqrt (n : ℝ) := by
  let R := Even4AP.rate q
  let l := Strict.node R J
  let r := Strict.node R (J + 1)
  have hq : 0 < q := lt_of_lt_of_le (by decide) (Even4AP.good_mod_bounds hm).1
  have hv : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hf : 0 < Rank.denominator q := Nat.mul_pos (by decide) (Nat.totient_pos.mpr hq)
  have hd : 0 < 16 * 840 * ((Center.F * Rank.denominator q : ℕ) : ℝ) * (R : ℕ) := by
    have hF : 0 < Center.F := by decide
    positivity
  have hL := (envelope_of_long long_bound hm ha hc hJ hl ((hln.trans hnr).trans hu)).1
  have hU := (envelope_of_long long_bound hm ha hc (Nat.succ_pos J) (hl.trans (hln.trans hnr)) hu).2
  have gl := hs.1.gate
  have gu := hs.2.gate
  simp only [Gate, Bool.false_eq_true, ite_false, ite_true, Nat.add_sub_cancel] at gl gu
  have gl' := (Int.cast_le (R := ℝ)).mpr gl
  have gu' := (Int.cast_le (R := ℝ)).mpr gu
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at gl' gu'
  have hln' : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnr' : (n : ℝ) ≤ r := by exact_mod_cast hnr
  have he : (Nat.sqrt l : ℝ) ≤ Real.sqrt n :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hln')
  exact compare_cell hv hd hln' hnr' he (psi_mono q a hln) (psi_mono q a hnr) hL hU gl' gu'

include long_bound in
theorem of_covers_of_long {q a n : ℕ} (hm : Even4AP.Good q) (ha : a < q) (hc : a.Coprime q)
    (hl : 10^11 ≤ n) (hu : n ≤ 10^12)
    (covers : ∀ i : ℕ, i + 1 < Grid.Count q →
      CoversSide q a (Grid.J0 q + i) false ∧ CoversSide q a (Grid.J0 q + i + 1) true) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ 4 * Real.sqrt (n : ℝ) := by
  obtain ⟨i, hi, hln, hnr⟩ := Grid.cover hm hl hu
  obtain ⟨hJ, hleft, _, _⟩ := Grid.bounds hm (show i < Grid.Count q by omega)
  have hright := (Grid.bounds hm hi).2.2.1
  rw [← Nat.add_assoc] at hnr hright
  exact of_cell_of_long long_bound hm ha hc hJ hleft hright hln hnr (covers i hi)

end QuadAP

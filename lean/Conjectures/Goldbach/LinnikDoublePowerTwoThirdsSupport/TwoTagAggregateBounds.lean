import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserPrimes
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagAggregateMerge

/- TwoRosserCells -/
section

/-! The normalized progression estimates on one coarse label cell. -/

open Finset Filter
open scoped Classical

namespace Lin2.Tag.Row

private theorem cell_support {R : Row} (hR : R.Valid) {r N : ℕ} (hN : 2 ≤ N)
    (x : Fin r → ℕ) (p : Fin r → ℕ) (hp : p ∈ R.cell N x 1) :
    (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ (N : ℝ)^R.alpha ≤ p i := by
  obtain ⟨h,hp'⟩ := mem_cell.mp hp
  rw [one_mul, ← Nat.cast_prod] at hp'
  exact ⟨by exact_mod_cast hp', fun i =>
    ⟨(h i).1, ((inBin_iff hR hN (h i).1.pos).mp (h i).2).1⟩⟩

theorem cell_one (r : ℕ) {R : Row} (hR : R.Valid) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {u ε : ℝ} (hu : 1 < u) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ x : Fin r → ℕ,
      let S := R.cell N x 1
      let U := R.cell N x u
      Real.log N / N * ((S.filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a)).card : ℝ) ≤
        1 / (H.totient : ℝ) * u * (Real.log N / N * U.card) + ε := by
  filter_upwards [Rosser.one r hH (alpha_pos hR) hu he,
    eventually_ge_atTop (2 : ℕ)] with N h hN
  intro a ha x
  exact h a ha _ _ (cell_support hR hN x) Bricks.cell_closed

theorem cell_two (r : ℕ) {R : Row} (hR : R.Valid) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {s u ε : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) (hu : 1 < u) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ, Δ ≠ 0 → ∀ x : Fin r → ℕ,
      let S := R.cell N x 1
      let U := R.cell N x u
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        ((S.filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a ∧
           ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^R.alpha →
             ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ)).card : ℝ) ≤
        (Rosser.cost R.alpha s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) * u *
          (Real.log N / N * U.card) + ε := by
  filter_upwards [Rosser.two r hH (alpha_pos hR) hl hs hu he,
    eventually_ge_atTop (2 : ℕ)] with N h hN
  intro a ha Δ hΔ x
  exact h a ha Δ hΔ _ _ (cell_support hR hN x) Bricks.cell_closed

end Lin2.Tag.Row

end

/- TwoTagAggregateBounds -/
section

/-! Uniform estimates for an entire row from the cell volume inequalities. -/

namespace Lin2.Tag.Row.Aggregate
open Finset Filter
open scoped Classical

def Volumes (R : Row) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ h ∈ Icc 2 R.H, ∀ x : Fin h → Fin R.width,
    Real.log N / N * (R.cell N (fun i => (x i).val) (1 + δ)).card ≤
      (1 + δ) * R.costWeight x + δ

theorem one {R : Row} (hR : R.Valid) (hv : Volumes R) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a →
      Real.log N / N *
        (∑ n ∈ R.orderSet N (fun n => (n : ZMod H) = a),
          ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
        R.cost / (H.totient : ℝ) + ε := by
  obtain ⟨δ,hd,hc,hm⟩ := margin R (1 / (H.totient : ℝ)) 0 (half_pos he)
  rw [zero_mul, add_zero] at hc
  have hu : 1 < 1 + δ := lt_add_of_pos_right _ hd
  filter_upwards [eventually_ge_atTop (2 : ℕ), small hR 1 hd, hv δ hd,
    Rosser.prime_one (H := H) hd,
    (eventually_all_finset (Icc 2 R.H)).mpr (fun h _ => cell_one h hR hH hu hd)]
    with N hN hsmall hV hp hcell
  intro a ha
  have hlog := Real.log_natCast_nonneg N
  rw [pow_one] at hsmall
  refine (bound hR hN (fun n => (n : ZMod H) = a) hd (by positivity) (by positivity)
    hsmall (hp a ha) ?_ hV).trans ((add_le_add hc hm).trans_eq (by ring))
  intro h hh x
  simpa only [orderCell] using hcell h hh a ha (fun i => (x i).val)

theorem two {R : Row} (hR : R.Valid) (hv : Volumes R) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {s ε : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ, Δ ≠ 0 →
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        (∑ n ∈ R.orderSet N (fun n => (n : ZMod H) = a ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^R.alpha → ¬ (q : ℤ) ∣ (n : ℤ) + Δ),
          ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
        (R.cost * Rosser.cost R.alpha s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) + ε := by
  obtain ⟨δ,hd,hc,hm⟩ := margin R (Rosser.cost R.alpha s) 1 he
  rw [one_mul, mul_comm (Rosser.cost R.alpha s) R.cost] at hc
  have hu : 1 < 1 + δ := lt_add_of_pos_right _ hd
  have hα := (alpha_bounds hR).2.trans_lt (by norm_num : (1:ℝ)/3 < 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ), small hR 2 hd, hv δ hd,
    Rosser.prime_two hH (alpha_pos hR) hα hl hs hd,
    (eventually_all_finset (Icc 2 R.H)).mpr (fun h _ => cell_two h hR hH hl hs hu hd)]
    with N hN hsmall hV hp hcell
  intro a ha Δ hΔ
  let B := H * Δ.natAbs
  let k := Real.log N / N * (Real.log N / 2)
  let A := (Rosser.cost R.alpha s + δ) * ((B : ℝ) / B.totient) / (2 * H.totient)
  have hlog := Real.log_natCast_nonneg N
  have hpos : 0 < Rosser.cost R.alpha s :=
    mul_pos (lt_max_of_lt_left (by norm_num)) (Rosser.price_pos hl)
  have hA : 0 ≤ A := by unfold A; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hsm : k * (9 * (N : ℝ)^R.theta) ≤ δ := by
    calc
      _ = (Real.log N ^ 2 / N * (9 * (N : ℝ)^R.theta)) / 2 := by unfold k; ring
      _ ≤ δ := by linarith only [hsmall, hd]
  refine (bound hR hN (fun n => (n : ZMod H) = a ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^R.alpha → ¬ (q : ℤ) ∣ (n : ℤ) + Δ)
    hd hA hk hsm (hp a ha Δ hΔ) ?_ hV).trans (add_le_add ?_ hm)
  · intro h hh x
    simpa only [orderCell] using hcell h hh a ha Δ hΔ (fun i => (x i).val)
  · calc
      _ = (Rosser.cost R.alpha s + δ) * mass R δ * ((B : ℝ) / B.totient) /
          (2 * H.totient) := by unfold A; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end Lin2.Tag.Row.Aggregate

end

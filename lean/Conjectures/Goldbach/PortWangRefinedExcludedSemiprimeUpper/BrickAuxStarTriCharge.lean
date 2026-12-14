import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarCost
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriSum
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFeeNat

/- BrickAuxStarTriCharge -/
section

/-! The innermost coordinate is summed with its first two local moments.
Adapted from the Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower/
Quad.lean (Apache-2.0), for three factors and a variable mesh. -/

open Finset
open Wang2.Tail (Measure fee quadFee quadFee_nonneg quad_fee)
noncomputable section
namespace EXBrick.Star.Tri

private lemma upper_endpoint {lo : ℕ → ℕ} {i j : ℕ} {a b : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) :
    10^6 * (0.5949-a-b) ≤ (U lo i j : ℝ) := by
  have hu : (594900:ℝ) ≤ U lo i j + (lo i:ℝ) + (lo j:ℝ) := by
    exact_mod_cast (show 594900 ≤ U lo i j + lo i + lo j by unfold U; omega)
  linarith only [hu, ha.1, hb.1]

theorem cap_sound {lo : ℕ → ℕ} {i j y : ℕ} {a b t : ℝ}
    (hok : capOK (U lo i j) y = true) (ha : mem lo i a) (hb : mem lo j b)
    (hf : fail a b t) : 0.5949-a-b-3*t ≤ (y:ℝ)/800*t := by
  obtain ⟨_, _, _, ht, _, hgap, _⟩ := hf
  have ht0 : 0 ≤ t := by linarith
  by_cases hy : 1200 ≤ (y:ℝ)
  · linarith only [hgap, mul_le_mul_of_nonneg_right hy ht0]
  have cap : 800 * (3 * (U lo i j : ℝ)) ≤
      2 * (y:ℝ) * ((U lo i j:ℝ)+56910) + 800 * 341460 := by
    unfold capOK at hok
    exact_mod_cast of_decide_eq_true hok
  have hu := mul_le_mul_of_nonneg_left (upper_endpoint ha hb)
    (by linarith only [hy] : 0 ≤ 2400 - 2*(y:ℝ))
  have hs := mul_le_mul_of_nonneg_left hgap.le (by positivity : 0 ≤ 2400 + (y:ℝ))
  linarith only [cap, hu, hs]

private lemma lower_endpoint {lo : ℕ → ℕ} {i j : ℕ} {a b t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hf : fail a b t) :
    0.11382 ≤ (L lo i j:ℝ)/10^6 ∧ (L lo i j:ℝ)/10^6 ≤ 0.5949-a-b := by
  obtain ⟨_, _, _, ht, hd, _, _⟩ := hf
  have hmin : (113820:ℝ) ≤ L lo i j := by exact_mod_cast (le_max_left 113820 _)
  refine ⟨by linarith only [hmin], ?_⟩
  rw [div_le_iff₀ (by positivity), L, Nat.cast_max]
  refine max_le (by push_cast; linarith only [ht,hd]) ?_
  by_cases he : 594900 ≤ lo (i+1) + lo (j+1)
  · rw [show 594900 - lo (i+1) - lo (j+1) = 0 by omega, Nat.cast_zero]
    linarith only [ht,hd]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith only [ha.2,hb.2]

private lemma live {lo : ℕ → ℕ} {i j y : ℕ} {a b t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hf : fail a b t)
    (hv : 0.5949-a-b-3*t ≤ (y:ℝ)/800*t) : skip lo i j y = false := by
  have hu := upper_endpoint ha hb
  have hl := (lower_endpoint ha hb hf).2
  obtain ⟨_, _, htb, _, hd, hgap, _⟩ := hf
  simp only [skip, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, ge_iff_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have e : (113820:ℝ) < U lo i j := by linarith only [hu,hd,hgap]
    exact_mod_cast e
  · have e : 2 * ((L lo i j:ℝ) + 56910) < 9 * (lo (j+1):ℝ) := by
      linarith only [hl, hgap, htb, hb.2]
    exact_mod_cast e
  · have hy := mul_le_mul_of_nonneg_left (htb.trans hb.2) (Nat.cast_nonneg (α := ℝ) y)
    have e : 800 * (L lo i j:ℝ) ≤ (2400 + (y:ℝ)) * lo (j+1) := by
      linarith only [hl, hv, hy, htb, hb.2]
    exact_mod_cast e

private def charge (lo : ℕ → ℕ) (i j y : ℕ) : ℝ :=
  if skip lo i j y then 0 else quadFee ((L lo i j:ℝ)/10^6) ((y:ℝ)/800)

private lemma charge_nonneg (lo : ℕ → ℕ) (i j y : ℕ) : 0 ≤ charge lo i j y := by
  unfold charge
  split
  · exact le_rfl
  · exact quadFee_nonneg (by positivity) (by positivity)

private theorem inner {P S : Finset ℕ} {x w : ℕ → ℝ} (hm : Measure P x w 0.19829)
    (hS : S ⊆ P) {lo : ℕ → ℕ} {i j y : ℕ} (hy : y ≤ 1200)
    {a b : ℝ} (ha : mem lo i a) (hb : mem lo j b)
    (hf : ∀ p ∈ S, fail a b (x p))
    (hv : ∀ t : ℝ, fail a b t → 0.5949-a-b-3*t ≤ (y:ℝ)/800*t) :
    (∑ p ∈ S, w p * fee (x p) (0.5949-a-b-3*x p)) ≤ charge lo i j y := by
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h, sum_empty]
    exact charge_nonneg lo i j y
  have he := live ha hb (hf p hp) (hv _ (hf p hp))
  simp only [charge, he, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hL, hL'⟩ := lower_endpoint ha hb (hf p hp)
  have ha' : 0 ≤ a := le_trans (by positivity) ha.1
  have hb' : 0 ≤ b := le_trans (by positivity) hb.1
  have hy' : (y:ℝ) ≤ 1200 := by exact_mod_cast hy
  refine quad_fee hm hS (by linarith only [hL]) hL'
    (by linarith only [ha',hb']) (by positivity) ?_ ?_
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hL,hL',hy']
  · exact fun q hq => ⟨(hf q hq).2.2.2.2.1, hv _ (hf q hq)⟩

private lemma cost_cell {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (i j y : ℕ) :
    wt lo i * wt lo j * charge lo i j y ≤ (cell lo i j y : ℝ)/10^12 := by
  dsimp only [charge, cell]
  split
  · simp
  · exact feeNat_bound hg i j y

theorem estimate {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (Y : ℕ → ℕ → ℕ)
    (hY : ∀ i j, i < n → j ≤ i → Y i j ≤ 1200)
    (hv : ∀ i j, i < n → j ≤ i → ∀ a b t : ℝ, mem lo i a → mem lo j b → fail a b t →
      0.5949-a-b-3*t ≤ (Y i j:ℝ)/800*t) :
    Estimate 3 (((∑ i ∈ range n, ∑ j ∈ range (i+1), cell lo i j (Y i j) : ℕ) : ℝ)/10^12) := by
  intro P Fs x w F hm hf
  refine (sum_grid hg (fun i j => charge lo i j (Y i j))
    (fun i j => charge_nonneg lo i j _) ?_ hm hf).trans ?_
  · intro P S x w hx hS i j hi hj a b ha hb h
    exact inner hx hS (hY i j hi hj) ha hb h (fun t => hv i j hi hj a b t ha hb)
  · simp only [Nat.cast_sum, sum_div]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => cost_cell hg i j _

end EXBrick.Star.Tri
end

end

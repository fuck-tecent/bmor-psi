import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarCost
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFeeNat
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveSum

/- BrickAuxStarFiveCharge -/
section

/-!
The fifth coordinate is summed by its local moments. Adapted from our
WeakChenLi2026S2SieveLower/Quad.lean (#4304), Goldbach-Proofs, Apache-2.0.
The summation proof also follows the three-factor case in StarTriCharge.
The bounds below use the strict gap to exclude empty boxes.
-/
open Finset
open Wang2.Tail (Measure fee quadFee quadFee_nonneg quad_fee)
noncomputable section
namespace EXBrick.Star.Five

private theorem upper_endpoint {lo : ℕ → ℕ} {i j k l : ℕ} {a b c d : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d) :
    10^6 * (0.5949-a-b-c-d) ≤ (U lo i j k l:ℝ) := by
  have hu : (594900:ℝ) ≤ (U lo i j k l:ℝ) + lo i + lo j + lo k + lo l := by
    exact_mod_cast (show 594900 ≤ U lo i j k l + lo i + lo j + lo k + lo l by unfold U; omega)
  linarith only [hu,ha.1,hb.1,hc.1,hd.1]

private theorem lower_endpoint {lo : ℕ → ℕ} {i j k l : ℕ} {a b c d t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (hf : fail a b c d t) :
    0.11382 ≤ (L lo i j k l:ℝ)/10^6 ∧ (L lo i j k l:ℝ)/10^6 ≤ 0.5949-a-b-c-d := by
  have h : (113820:ℝ) ≤ (L lo i j k l:ℝ) := by
    exact_mod_cast (show 113820 ≤ L lo i j k l from le_max_left _ _)
  refine ⟨by linarith only [h],?_⟩
  have he : L lo i j k l = 113820 ∨
      L lo i j k l + lo (i+1) + lo (j+1) + lo (k+1) + lo (l+1) = 594900 := by
    unfold L
    omega
  rcases he with he|he
  · rw [he]
    obtain ⟨_,_,_,_,_,ht,hΔ,_⟩ := hf
    push_cast
    linarith only [ht,hΔ]
  · have he' : (L lo i j k l:ℝ) + lo (i+1) + lo (j+1) + lo (k+1) + lo (l+1) = 594900 := by
      exact_mod_cast he
    linarith only [he',ha.2,hb.2,hc.2,hd.2]

theorem cap_sound {lo : ℕ → ℕ} {i j k l y : ℕ} {a b c d t : ℝ}
    (hok : capOK (U lo i j k l) y = true)
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (hf : fail a b c d t) : 0.5949-a-b-c-d-3*t ≤ (y:ℝ)/800*t := by
  obtain ⟨_,_,_,_,_,ht,_,hgap,_⟩ := hf
  by_cases hy : (y:ℝ) ≤ 1200
  · have hcap : 800 * (3*(U lo i j k l:ℝ)) ≤
        2*(y:ℝ)*((U lo i j k l:ℝ)+56910)+800*341460 := by
      exact_mod_cast (of_decide_eq_true hok)
    have hu := mul_le_mul_of_nonneg_left (upper_endpoint ha hb hc hd)
      (by linarith only [hy] : 0 ≤ 2400 - 2*(y:ℝ))
    have hv := mul_le_mul_of_nonneg_left hgap.le (Nat.cast_nonneg (α := ℝ) y)
    linarith only [hu,hv,hcap,hgap]
  · have hv := mul_le_mul_of_nonneg_right (le_of_not_ge hy) (by linarith only [ht] : 0 ≤ t)
    linarith only [hv,hgap]

private lemma live {lo : ℕ → ℕ} {i j k l y : ℕ} {a b c d t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d) (hf : fail a b c d t)
    (hv : 0.5949-a-b-c-d-3*t ≤ (y:ℝ)/800*t) : skip lo i j k l y = false := by
  have hu := upper_endpoint ha hb hc hd
  have hl := (lower_endpoint ha hb hc hd hf).2
  obtain ⟨_, _, _, _, htd, _, hΔ, hgap, _⟩ := hf
  simp only [skip, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, ge_iff_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have e : (113820:ℝ) < U lo i j k l := by linarith only [hu,hΔ,hgap]
    exact_mod_cast e
  · have e : 2 * ((L lo i j k l:ℝ) + 56910) < 9 * (lo (l+1):ℝ) := by
      linarith only [hl, hgap, htd, hd.2]
    exact_mod_cast e
  · have hy := mul_le_mul_of_nonneg_left (htd.trans hd.2) (Nat.cast_nonneg (α := ℝ) y)
    have e : 800 * (L lo i j k l:ℝ) ≤ (2400 + (y:ℝ)) * lo (l+1) := by
      linarith only [hl, hv, hy, htd, hd.2]
    exact_mod_cast e

private def charge (lo : ℕ → ℕ) (i j k l y : ℕ) : ℝ :=
  if skip lo i j k l y then 0 else quadFee ((L lo i j k l:ℝ)/10^6) ((y:ℝ)/800)

private lemma charge_nonneg (lo : ℕ → ℕ) (i j k l y : ℕ) : 0 ≤ charge lo i j k l y := by
  unfold charge
  split
  · exact le_rfl
  · exact quadFee_nonneg (by positivity) (by positivity)

private theorem inner {P S : Finset ℕ} {x w : ℕ → ℝ} (hm : Measure P x w 0.19829)
    (hS : S ⊆ P) {lo : ℕ → ℕ} {i j k l y : ℕ} (hy : y ≤ 1200)
    {a b c d : ℝ} (ha : mem lo i a) (hb : mem lo j b) (hc : mem lo k c) (hd : mem lo l d)
    (hf : ∀ p ∈ S, fail a b c d (x p))
    (hv : ∀ t : ℝ, fail a b c d t → 0.5949-a-b-c-d-3*t ≤ (y:ℝ)/800*t) :
    (∑ p ∈ S, w p * fee (x p) (0.5949-a-b-c-d-3*x p)) ≤ charge lo i j k l y := by
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h, sum_empty]
    exact charge_nonneg lo i j k l y
  have he := live ha hb hc hd (hf p hp) (hv _ (hf p hp))
  simp only [charge, he, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hL, hL'⟩ := lower_endpoint ha hb hc hd (hf p hp)
  have ha' : 0 ≤ a := le_trans (by positivity) ha.1
  have hb' : 0 ≤ b := le_trans (by positivity) hb.1
  have hc' : 0 ≤ c := le_trans (by positivity) hc.1
  have hd' : 0 ≤ d := le_trans (by positivity) hd.1
  have hy' : (y:ℝ) ≤ 1200 := by exact_mod_cast hy
  refine quad_fee hm hS (by linarith only [hL]) hL'
    (by linarith only [ha',hb',hc',hd']) (by positivity) ?_ ?_
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hL,hL',hy']
  · exact fun q hq => ⟨(hf q hq).2.2.2.2.2.2.1, hv _ (hf q hq)⟩

private lemma cost_cell {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (i j k l y : ℕ) :
    wt lo i * wt lo j * wt lo k * wt lo l * charge lo i j k l y ≤ (cell lo i j k l y : ℝ)/10^12 := by
  dsimp only [charge, cell]
  split
  · simp
  · exact feeNat_bound hg i j k l y

theorem estimate {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (Y : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hY : ∀ i j k l, i < n → j ≤ i → k ≤ j → l ≤ k → Y i j k l ≤ 1200)
    (hv : ∀ i j k l, i < n → j ≤ i → k ≤ j → l ≤ k → ∀ a b c d t : ℝ,
      mem lo i a → mem lo j b → mem lo k c → mem lo l d → fail a b c d t →
        0.5949-a-b-c-d-3*t ≤ (Y i j k l:ℝ)/800*t) :
    Estimate 5 (((∑ i ∈ range n, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), ∑ l ∈ range (k+1),
      cell lo i j k l (Y i j k l) : ℕ) : ℝ)/10^12) := by
  intro P Fs x w F hm hf
  refine (sum_grid hg (fun i j k l => charge lo i j k l (Y i j k l))
    (fun i j k l => charge_nonneg lo i j k l _) ?_ hm hf).trans ?_
  · intro P S x w hx hS i j k l hi hj hk hl a b c d ha hb hc hd h
    exact inner hx hS (hY i j k l hi hj hk hl) ha hb hc hd h
      (fun t => hv i j k l hi hj hk hl a b c d t ha hb hc hd)
  · simp only [Nat.cast_sum, sum_div]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      sum_le_sum fun k _ => sum_le_sum fun l _ => cost_cell hg i j k l _

end EXBrick.Star.Five
end

end

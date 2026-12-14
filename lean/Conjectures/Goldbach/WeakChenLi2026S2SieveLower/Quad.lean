import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadSafe
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadCert
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadSum

/-! The fourth coordinate is summed using its first two local moments.
Empty boxes are suppressed only when the spacing or ordering forces it. -/
open Finset
noncomputable section
namespace Wang2.Tail.Quad

private theorem left_endpoint {i j k : ℕ} {a b c : ℝ}
    (ha : mem i a) (hb : mem j b) (hc : mem k c) :
    0.0516 ≤ (L i j k:ℝ)/10^6 ∧ (L i j k:ℝ)/10^6 ≤ 0.58002-a-b-c := by
  have hi' : hi i ≤ 161820 := min_le_right _ _
  have hj : hi j ≤ 161820 := min_le_right _ _
  have hk : hi k ≤ 161820 := min_le_right _ _
  have h := show L i j k = 580020 - hi i - hi j - hi k from
    max_eq_right (by omega)
  have hl : (51600:ℝ) ≤ (L i j k:ℝ) := by exact_mod_cast (show 51600 ≤ L i j k from le_max_left _ _)
  refine ⟨by linarith only [hl], ?_⟩
  rw [h, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith only [ha.2, hb.2, hc.2]

private theorem live {i j k y n l : ℕ} {a b c t : ℝ}
    (hv : valid i j k y n l = true) (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (hf : fail a b c t) : skip i j k y = false := by
  have h := valid_sound hv ha hb hc hf
  have hd := (left_endpoint ha hb hc).2
  obtain ⟨_, _, _, htc, _, hab, _⟩ := hf
  simp only [skip, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  constructor
  · have e : (lo i:ℝ) + 3 * lo j ≤ 580020 := by linarith only [hab, ha.1, hb.1]
    exact_mod_cast e
  · have h' := mul_le_mul_of_nonneg_left (htc.trans hc.2) (Nat.cast_nonneg (α := ℝ) y)
    have e : 800 * (L i j k:ℝ) ≤ (2400+(y:ℝ)) * hi k := by
      linarith only [hd, h, h', htc, hc.2]
    exact_mod_cast e

def charge (i j k : ℕ) : ℝ :=
  let y := witness i j k % 512
  if skip i j k y then 0 else quadFee ((L i j k:ℝ)/10^6) ((y:ℝ)/800)

private theorem charge_nonneg (i j k : ℕ) : 0 ≤ charge i j k := by
  dsimp only [charge]
  split
  · exact le_rfl
  · exact quadFee_nonneg (by positivity) (by positivity)

private theorem inner {P S : Finset ℕ} {x w : ℕ → ℝ} (hm : Measure P x w 0.16182)
    (hS : S ⊆ P) (i j k : ℕ) (hi : i < 39) (hj : j ≤ i) (hk : k ≤ j)
    (a b c : ℝ) (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (hf : ∀ p ∈ S, fail a b c (x p)) :
    (∑ p ∈ S, w p * fee (x p) (0.58002-a-b-c-3*x p)) ≤ charge i j k := by
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, sum_empty]
    exact charge_nonneg i j k
  let m := witness i j k
  let y := m % 512
  have hv : valid i j k y (m/4096) (m/512 % 8) = true := valid_witness i j k hi hj hk
  have he := live hv ha hb hc (hf p hp)
  change _ ≤ if skip i j k y then 0 else quadFee ((L i j k:ℝ)/10^6) ((y:ℝ)/800)
  simp only [he, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hL, hL'⟩ := left_endpoint ha hb hc
  have hc' : 0 ≤ c := le_trans (by positivity) hc.1
  have hb' : 0 ≤ b := le_trans (by positivity) hb.1
  have ha' : 0 ≤ a := le_trans (by positivity) ha.1
  have hy : y ≤ 400 := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hy' : (y:ℝ) ≤ 400 := by exact_mod_cast hy
  refine quad_fee hm hS (by linarith only [hL]) hL'
    (by linarith only [ha', hb', hc']) (by positivity) ?_ ?_
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hL, hL', hy']
  · intro q hq
    exact ⟨(hf q hq).2.2.2.2.2.2.1, valid_sound hv ha hb hc (hf q hq)⟩

private theorem cell_bound (i j k : ℕ) :
    mass i * mass j * mass k * charge i j k ≤ (cell i j k : ℝ)/10^12 := by
  dsimp only [charge, cell]
  split
  · simp
  · exact feeNat_bound i j k _

private theorem cost_bound :
    (∑ i ∈ range 39, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1),
      mass i * mass j * mass k * charge i j k) ≤ 0.0048 := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun k _ => cell_bound i j k).trans ?_
  simp_rw [← sum_div, ← Nat.cast_sum]
  have he := Nat.cast_le (α := ℝ) |>.mpr cert
  norm_num only [Nat.cast_ofNat] at he
  exact (div_le_iff₀ (by positivity)).mpr (he.trans (by norm_num))

end Wang2.Tail.Quad
namespace Wang2.Tail
open Quad

theorem four_sharp : Estimate 4 0.0048 := by
  intro P Fs x w F hm h
  exact (sum_grid Quad.charge Quad.charge_nonneg Quad.inner hm h).trans Quad.cost_bound

theorem four : Estimate 4 0.0053 := by
  intro P Fs x w F hm h
  exact (four_sharp hm h).trans (by norm_num)

end Wang2.Tail
end

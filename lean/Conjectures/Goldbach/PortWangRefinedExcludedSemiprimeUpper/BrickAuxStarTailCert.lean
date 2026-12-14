import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTailDefs

/- BrickAuxStarTailCert -/
section

/-! Integer upper sums for the odd tail after two primes have been selected.
Adapted from Goldbach-Proofs, WeakChenLi2026S2SieveLower.TailCert
(Apache-2.0). Each cell is rounded upward in units of 10^(-10). -/

open Finset Wang2.Tail
namespace EXBrick.Star

private def tickInner (x p d z b : ℕ) : ℕ :=
  let num := 1001*1072*z^5*(2006*p+9*d)*p*(200000*x)
  let den := 100000*1000*101000^5*120*2000*d^2*b
  10^10 * num / den + 1

private def tick (i : ℕ) : ℕ :=
  let x := 100^(i+1)
  let y := 101^(i+1)
  let p := 3*(y-x)*10^6+2*y
  let d := 2*y*10^6
  let z := 1654*101 - 1000*i
  let b := 130162*x - 9*3794*y
  tickInner x p d z b

private def ticks : ℕ → ℕ
  | 0 => 0
  | n+1 => ticks n + tick n

private theorem rounded (num den : ℕ) :
    (num:ℝ)/den ≤ ((10^10 * num / den + 1:ℕ):ℝ) / 10^10 := by
  by_cases h : den = 0
  · subst den; norm_num
  have h' := Nat.lt_mul_div_succ (10^10 * num) (Nat.pos_of_ne_zero h)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (den:ℝ)]
  exact_mod_cast h'.le

private theorem tickInner_bound (x p d z b : ℕ) (hd : 0 < d) :
    0.01001 * (1.072 * ((z:ℝ) / 101000)^5 / 120 * charge ((p:ℝ)/d) /
      ((b:ℝ)/(200000*x))) ≤ (tickInner x p d z b:ℝ) / 10^10 := by
  refine le_trans ?_ (rounded (1001*1072*z^5*(2006*p+9*d)*p*(200000*x))
    (100000*1000*101000^5*120*2000*d^2*b))
  push_cast
  rw [show charge ((p:ℝ) / d) = (2006 * (p:ℝ) + 9*d)*p / (2000*d^2) by
    unfold charge; field_simp]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  exact le_of_eq (by ring)

private theorem edge_fraction (i : ℕ) :
    edge i = 3794*((101^i:ℕ):ℝ) / (100000*(100^i:ℕ)) := by
  unfold edge
  rw [show (1.01:ℝ) = 101/100 by norm_num,div_pow]
  push_cast
  ring

private theorem width_fraction {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    let t : ℝ := 3794*(y:ℝ)/(100000*x)
    width (3*0.03794-2*t) t =
      (((3*(y-x)*10^6+2*y:ℕ):ℝ) / ((2*y*10^6:ℕ):ℝ)) := by
  have hy := hx.trans_le hxy
  dsimp only [width]
  push_cast [Nat.cast_sub hxy]
  field_simp
  ring

private theorem denom_fraction {x y : ℕ} (hx : 0 < x)
    (he : 3794*(y:ℝ)/(100000*x) ≤ 0.1) :
    0.65081 - 4.5*(3794*(y:ℝ)/(100000*x)) =
      ((130162*x - 9*3794*y:ℕ):ℝ) / (200000*x) := by
  rw [div_le_iff₀ (by positivity)] at he
  have hh : 9*3794*y ≤ 130162*x := by
    have : 9*3794*(y:ℝ) ≤ 130162*x := by linarith
    exact_mod_cast this
  push_cast [Nat.cast_sub hh]
  field_simp
  ring

private theorem tick_bound {i : ℕ} (hi : i < 56) :
    cell i ≤ (tick i:ℝ)/10^10 := by
  have he : edge (i+1) ≤ 0.1 := by
    refine le_trans (b := edge 56) ?_ ?_
    · unfold edge
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by norm_num)
    · rw [edge_fraction]; norm_num
  have hr : 1000*i ≤ 1654*101 := by omega
  have hz : (1.654:ℝ) - i/101 = ((1654*101 - 1000*i:ℕ):ℝ)/101000 := by
    push_cast [Nat.cast_sub hr]
    ring
  unfold cell major
  rw [edge_fraction] at he ⊢
  rw [denom_fraction (by positivity) he,hz,width_fraction (by positivity)
    (Nat.pow_le_pow_left (by decide : 100 ≤ 101) _)]
  unfold tick
  exact tickInner_bound _ _ _ _ _ (by positivity)

private theorem ticks_bound {n : ℕ} (hn : n ≤ 56) :
    (∑ i ∈ range n, cell i) ≤ (ticks n:ℝ)/10^10 := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [sum_range_succ,ticks,Nat.cast_add,add_div]
    exact add_le_add (ih (by omega)) (tick_bound hn)

theorem grid_cert_fine : (∑ i ∈ range 56, cell i) ≤ 0.0068607622 := by
  refine (ticks_bound (n:=56) le_rfl).trans ?_
  have hc : ticks 56 = 68607622 := by decide +kernel
  rw [hc]
  norm_num

theorem grid_cert : (∑ i ∈ range 56, cell i) ≤ 0.00687 :=
  grid_cert_fine.trans (by norm_num)

end EXBrick.Star

end

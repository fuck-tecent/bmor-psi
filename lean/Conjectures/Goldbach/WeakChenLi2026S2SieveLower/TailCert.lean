import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailGrid

/-! Exact natural arithmetic certificate for the geometric grid. Each cell
is rounded upwards separately in units of ten to the minus ten. -/

open Finset
namespace Wang2.Tail

def tickInner (x p d z b : ℕ) : ℕ :=
  let num := 1001*1101*z^6*(2006*p+9*d)*p*(20000*x)
  let den := 100000*1000*101000^6*720*2000*d^2*b
  10^10 * num / den + 1

def tick (a R i : ℕ) : ℕ :=
  let x := 100^(i+1)
  let y := 101^(i+1)
  let p := (y-x)*10^6+2*y
  let d := 2*y*10^6
  let z := R*101 - 1000*i
  let b := 11580*x - 7*a*y
  tickInner x p d z b

def ticks (a R : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ticks a R n + tick a R n

private theorem rounded (num den : ℕ) :
    (num:ℝ)/den ≤ ((10^10 * num / den + 1:ℕ):ℝ) / 10^10 := by
  by_cases h : den = 0
  · subst den; norm_num
  have h' := Nat.lt_mul_div_succ (10^10 * num) (Nat.pos_of_ne_zero h)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (den:ℝ)]
  exact_mod_cast h'.le

private theorem tickInner_bound (x p d z b : ℕ) (hd : 0 < d) :
    0.01001 * (1.101 * ((z:ℝ) / 101000)^6 / 720 * charge ((p:ℝ)/d) /
      ((b:ℝ)/(20000*x))) ≤ (tickInner x p d z b:ℝ) / 10^10 := by
  refine le_trans ?_ (rounded (1001*1101*z^6*(2006*p+9*d)*p*(20000*x))
    (100000*1000*101000^6*720*2000*d^2*b))
  push_cast
  rw [show charge ((p:ℝ) / d) = (2006 * (p:ℝ) + 9*d)*p / (2000*d^2) by
    unfold charge; field_simp]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  exact le_of_eq (by ring)

theorem edge_nat (a i : ℕ) :
    edge ((a:ℝ)/10000) i = (a:ℝ)*(101^i:ℕ) / (10000*(100^i:ℕ)) := by
  unfold edge
  rw [show (1.01:ℝ) = 101/100 by norm_num, div_pow]
  push_cast
  ring

private theorem width_nat {a x y : ℕ} (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) :
    width ((a:ℝ)/10000) ((a:ℝ)*y / (10000*x)) =
      (((y-x)*10^6+2*y:ℕ):ℝ) / ((2*y*10^6:ℕ):ℝ) := by
  have hy := hx.trans_le hxy
  unfold width
  push_cast [Nat.cast_sub hxy]
  field_simp
  ring

private theorem den_nat {a x y : ℕ} (hx : 0 < x)
    (he : (a:ℝ)*y / (10000*x) ≤ 0.1) :
    0.579 - 3.5*((a:ℝ)*y / (10000*x)) =
      ((11580*x - 7*a*y:ℕ):ℝ) / (20000*x) := by
  rw [div_le_iff₀ (by positivity)] at he
  have hh : 7*a*y ≤ 11580*x := by
    have : (7:ℝ)*a*y ≤ 11580*x := by nlinarith
    exact_mod_cast this
  push_cast [Nat.cast_sub hh]
  field_simp
  ring

theorem tick_bound {a R i : ℕ} (ha : 0 < a) (hr : 1000*i ≤ R*101)
    (he : edge ((a:ℝ)/10000) (i+1) ≤ 0.1) :
    cell ((a:ℝ)/10000) ((R:ℝ)/1000) i ≤ (tick a R i:ℝ)/10^10 := by
  have hz : (R:ℝ)/1000 - i/101 = ((R*101 - 1000*i:ℕ):ℝ)/101000 := by
    push_cast [Nat.cast_sub hr]
    ring
  unfold cell major
  rw [edge_nat] at he ⊢
  rw [den_nat (by positivity) he, hz, width_nat ha (by positivity)
    (Nat.pow_le_pow_left (by decide : 100 ≤ 101) _)]
  unfold tick
  exact tickInner_bound _ _ _ _ _ (by positivity)

theorem ticks_bound {a R n : ℕ} (ha : 0 < a) (hr : 1000*n ≤ R*101)
    (he : edge ((a:ℝ)/10000) n ≤ 0.1) :
    (∑ i ∈ range n, cell ((a:ℝ)/10000) ((R:ℝ)/1000) i) ≤ (ticks a R n:ℝ)/10^10 := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [sum_range_succ, ticks, Nat.cast_add, add_div]
    have h' : 1000*n ≤ R*101 := by omega
    exact add_le_add (ih h' ((edge_mono (by positivity) (Nat.le_succ n)).trans he))
      (tick_bound ha h' he)

theorem grid_cert {P : Finset ℕ} {x w : ℕ → ℝ} {Z θ : ℝ} (hm : Measure P x w Z)
    {Fs : Finset (Finset ℕ)} {F : Finset ℕ → ℝ}
    (hZ : 0 < Z) (hZ' : Z ≤ 1) (hθ : 0.579 ≤ θ) (hθ' : θ ≤ 0.5801)
    (a R n : ℕ) (ha : 0.01 ≤ (a:ℝ)/10000) (hr : 1000*n ≤ R*101)
    (hR : Real.log (Z/((a:ℝ)/10000)) + 1/10^10 ≤ (R:ℝ)/1000)
    (hR' : (R:ℝ)/1000 ≤ 2.25)
    (hl : 0.05801 < edge ((a:ℝ)/10000) n)
    (hu : edge ((a:ℝ)/10000) n ≤ 0.1)
    (h : ∀ s ∈ Fs, admissible P x w θ ((a:ℝ)/10000) F s) :
    (∑ s ∈ Fs, F s) ≤ (ticks a R n:ℝ)/10^10 := by
  have hpos : 0 < a := by exact_mod_cast (by linarith : (0:ℝ) < a)
  exact (grid_sum hm hZ hZ' hθ hθ' ha hR hR' hl hu h).trans (ticks_bound hpos hr hu)

end Wang2.Tail

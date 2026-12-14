import Conjectures.PlanarJacobian.DegreeWindowReduction.FacePower
import Conjectures.PlanarJacobian.DegreeWindowReduction.Successor
import Mathlib.Tactic.NormNum

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] [CharZero k]
variable {f b g : k[X]} {h n D : ℕ} {ρ σ i : ℤ}

private theorem euler_degree_bound (p : k[X]) :
    (X * p.derivative).natDegree ≤ p.natDegree := by
  by_cases h0 : p.natDegree = 0
  · simp [derivative_eq_zero.mpr h0]
  have bd := natDegree_mul_le (p := (X : k[X])) (q := p.derivative)
  rw [natDegree_X, natDegree_derivative] at bd
  omega

private theorem euler_at (p : k[X]) (j : ℕ) :
    (X * p.derivative).coeff j = p.coeff j * (j : k) := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- Comparing leading terms works for a constant b as well. -/
theorem homogeneous_degree (hf : f ≠ 0) (hb : b ≠ 0)
    (eqn : C (h : k) * f * b.derivative - C (n : k) * f.derivative * b = 0) :
    h * b.natDegree = f.natDegree * n := by
  have eu : C (h : k) * (f * (X * b.derivative)) -
      C (n : k) * ((X * f.derivative) * b) = 0 := by
    linear_combination X * eqn
  have top := congrArg (fun p : k[X] => p.coeff (f.natDegree + b.natDegree)) eu
  simp only [coeff_sub, coeff_C_mul, coeff_zero,
    coeff_mul_add_eq_of_natDegree_le (le_refl f.natDegree) (euler_degree_bound b),
    coeff_mul_add_eq_of_natDegree_le (euler_degree_bound f) (le_refl b.natDegree),
    euler_at] at top
  have nonzero : f.coeff f.natDegree * b.coeff b.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hb)
  have balance : (h : k) * b.natDegree = (f.natDegree : k) * n := by
    apply mul_right_cancel₀ nonzero
    linear_combination top
  exact_mod_cast balance

private theorem power_solution (p : k[X]) {j : ℕ} (hj : h * j = n) :
    C (h : k) * p * (p ^ j).derivative - C (n : k) * p.derivative * p ^ j = 0 := by
  rw [← hj, Nat.cast_mul, map_mul]
  cases j with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

theorem proportional_solution (hh : 0 < h) (hf : f ≠ 0) (hb : b ≠ 0)
    (div : h ∣ n)
    (eqn : C (h : k) * f * b.derivative - C (n : k) * f.derivative * b = 0) :
    ∃ a : k, a ≠ 0 ∧ b = C a * f ^ (n / h) := by
  let p := f ^ (n / h)
  have hp : p ≠ 0 := pow_ne_zero _ hf
  have sol : C (h : k) * f * p.derivative - C (n : k) * f.derivative * p = 0 :=
    power_solution f (Nat.mul_div_cancel' div)
  have deg := homogeneous_degree hf hb eqn
  have same : b.natDegree = p.natDegree :=
    Nat.eq_of_mul_eq_mul_left hh (deg.trans (homogeneous_degree hf hp sol).symm)
  let a := b.leadingCoeff / p.leadingCoeff
  have ha : a ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hb) (leadingCoeff_ne_zero.mpr hp)
  have nap := mul_ne_zero (C_ne_zero.mpr ha) hp
  have ord : b.degree = (C a * p).degree := by
    rw [degree_eq_natDegree hb, degree_eq_natDegree nap, natDegree_C_mul ha, same]
  have lead : b.leadingCoeff = (C a * p).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hp)).symm
  refine ⟨a, ha, ?_⟩
  change b = C a * p
  by_contra ne
  have lower := degree_sub_lt_left ord hb lead
  have diff : C (h : k) * f * (b - C a * p).derivative -
      C (n : k) * f.derivative * (b - C a * p) = 0 := by
    rw [map_sub, derivative_mul, derivative_C]
    linear_combination eqn - C a * sol
  have hn := sub_ne_zero.mpr ne
  have same' := Nat.eq_of_mul_eq_mul_left hh ((homogeneous_degree hf hn diff).trans deg.symm)
  rw [degree_eq_natDegree hn, degree_eq_natDegree hb, same'] at lower
  exact lt_irrefl _ lower

/-- At the primitive vertex (24,7), the signed x-coordinate of the
    leading monomial makes the exponent of the common power integral. -/
theorem homogeneous_face (hh : 0 < h) (hf : f.natDegree = 7) (hb : b ≠ 0)
    (hr : ρ ≠ 0) (ht : ρ * 24 + σ * 7 = h) (hw : ρ * i + σ * b.natDegree = n)
    (eqn : C (h : k) * f * b.derivative - C (n : k) * f.derivative * b = 0) :
    h ∣ n ∧ ∃ a : k, a ≠ 0 ∧ b = C a * f ^ (n / h) := by
  have nz : f ≠ 0 := by intro z; simp [z] at hf
  have deg := homogeneous_degree nz hb eqn
  rw [hf] at deg
  have bal : (h : ℤ) * b.natDegree = 7 * (n : ℤ) := by exact_mod_cast deg
  have line : 7 * i = 24 * (b.natDegree : ℤ) := by
    apply mul_left_cancel₀ hr
    linear_combination 7 * hw - (b.natDegree : ℤ) * ht - bal
  obtain ⟨m, hm⟩ : 7 ∣ b.natDegree := by omega
  rw [hm, show h * (7 * m) = 7 * (h * m) by ring] at deg
  have div : h ∣ n := ⟨m, by omega⟩
  exact ⟨div, proportional_solution hh nz hb div eqn⟩

theorem homogeneous_steps (_hh : 0 < h) (hd : h ∣ n) (lo : h + D < n) (hi : n < 6 * h) :
    n / h = 2 ∨ n / h = 3 ∨ n / h = 4 ∨ n / h = 5 := by
  have e := Nat.mul_div_cancel' hd
  have a : 1 < n / h := by
    by_contra ha
    have := Nat.mul_le_mul_left h (show n / h ≤ 1 by omega)
    omega
  have bnd : n / h < 6 := by
    by_contra hb
    have bound := Nat.mul_le_mul_left h (show 6 ≤ n / h by omega)
    omega
  omega

omit [CharZero k] in
private theorem missing_six (hr : ρ < 0) (_lo : 0 < 7 * ρ + 2 * σ) (hi : 4 * ρ + σ < 0)
    (ht : ρ * 24 + σ * 7 = h)
    (grid : ∀ j ∈ f.support, ∃ u : ℤ, ρ * u + σ * j = h) : f.coeff 6 = 0 := by
  by_contra ne
  obtain ⟨u, hu⟩ := grid 6 (mem_support_iff.mpr ne)
  norm_num at hu
  have d : ρ * (u - 24) = σ := by linear_combination hu - ht
  have high : ρ * (u - 20) < 0 := by
    rw [show ρ * (u - 20) = 4 * ρ + σ by linear_combination d]
    exact hi
  have low : 0 < ρ * (u - 21) := by
    rw [show ρ * (u - 21) = 3 * ρ + σ by linear_combination d]
    omega
  by_cases hu' : u ≤ 20
  · exact high.not_ge (mul_nonneg_of_nonpos_of_nonpos hr.le (by omega))
  · exact low.not_ge (mul_nonpos_of_nonpos_of_nonneg hr.le (by omega))

private theorem two_face_roots [IsAlgClosed k] (hf : f ≠ 0)
    (deg : f.natDegree = 7) (low : f.rootMultiplicity 0 < 7) (gap : f.coeff 6 = 0) :
    ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  classical
  have card : f.roots.card = 7 := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans deg
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  by_contra bad
  have all : f.roots = Multiset.replicate 7 x := by
    rw [← card]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    by_contra ne
    exact bad ⟨x, y, (mem_roots hf).mp hx, (mem_roots hf).mp hy, Ne.symm ne⟩
  have hn : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), deg]
    exact gap
  have s := (IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, all, Multiset.sum_replicate, nsmul_eq_mul] at s
  have hx0 : x = 0 := by
    simpa [leadingCoeff_ne_zero.mpr hf, show (7 : k) ≠ 0 by norm_num] using s.symm
  have total : f.rootMultiplicity 0 = 7 := by rw [← count_roots, all, hx0]; simp
  omega

private theorem early_bounds {a t : ℤ} (hr : ρ < 0) (hh : 0 < h)
    (lo : 0 < 7 * ρ + 2 * σ) (hi : 4 * ρ + σ < 0)
    (ht : ρ * 24 + σ * 7 = h) (he : ρ * a + σ * t = h) (lt : t < 7) :
    4 * t - 4 < a ∧ 7 * a < 24 * t ∧ 1 < -2 * a + 7 * t := by
  have gap : 0 < 7 - t := by omega
  have neg (z : ℤ) (hz : ρ * z < 0) : 0 < z := by
    by_contra bad
    exact hz.not_ge (mul_nonneg_of_nonpos_of_nonpos hr.le (by omega))
  have e₁ : ρ * (a - 4 * t + 4) = (4 * ρ + σ) * (7 - t) := by
    linear_combination he - ht
  have e₂ : ρ * (24 * t - 7 * a) = -(h : ℤ) * (7 - t) := by
    linear_combination t * ht - 7 * he
  have e₃ : ρ * (-2 * a + 7 * t - 1) = -(7 * ρ + 2 * σ) * (7 - t) := by
    linear_combination 2 * ht - 2 * he
  have n₁ := neg _ (e₁.trans_lt (mul_neg_of_neg_of_pos hi gap))
  have n₂ := neg _ (e₂.trans_lt (mul_neg_of_neg_of_pos (by omega) gap))
  have n₃ := neg _ (e₃.trans_lt (mul_neg_of_neg_of_pos (by omega) gap))
  omega

/-- A face with normal strictly between (-1,4) and (-2,7) cannot
    support the terminal equation. The two roots and both arithmetic
    obstructions follow from the signed lattice data. -/
theorem no_early_face [IsAlgClosed k] {c : k}
    (lo : 0 < 7 * ρ + 2 * σ) (hi : 4 * ρ + σ < 0)
    (ht : ρ * 24 + σ * 7 = h) (hs : ρ + σ = D)
    (deg : f.natDegree = 7) (low : f.rootMultiplicity 0 < 7)
    (grid : ∀ j ∈ f.support, ∃ u : ℤ, ρ * u + σ * j = h)
    (hw : ρ * i + σ * g.natDegree = (h : ℤ) + D)
    (hc : c ≠ 0)
    (ode : C (h : k) * f * g.derivative - C ((h + D : ℕ) : k) * f.derivative * g =
      C c * f ^ 2) : False := by
  have hr : ρ < 0 := by omega
  have hh : 0 < h := by omega
  have hD : 0 < D := by omega
  have hf : f ≠ 0 := by intro z; simp [z] at deg
  obtain ⟨x, y, hx, hy, ne⟩ := two_face_roots hf deg low (missing_six hr lo hi ht grid)
  have bal := (face_power_balance hh hD hc deg hx hy ne ode).2
  have div := face_power_primitive hr.ne ht hw bal
  have mem : f.rootMultiplicity 0 ∈ f.support := by
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_mem_support_of_ne_zero hf
  obtain ⟨a, he⟩ := grid _ mem
  have lt : (f.rootMultiplicity 0 : ℤ) < 7 := by omega
  obtain ⟨left, pos, above⟩ := early_bounds hr hh lo hi ht he lt
  have off : a ≠ (f.rootMultiplicity 0 : ℤ) := by
    intro eq
    have one : f.rootMultiplicity 0 = 1 := by omega
    have hz := (rootMultiplicity_pos hf).mp (show 0 < f.rootMultiplicity 0 by omega)
    have hd : f.derivative.eval 0 ≠ 0 := by
      intro e
      have := (one_lt_rootMultiplicity_iff_isRoot hf).mpr ⟨hz, e⟩
      omega
    apply face_weights_ne hh hc hf hz hd ode
    rw [eq, one, Nat.cast_one, mul_one, mul_one] at he
    omega
  have line := successor_weight (by omega) lt left pos off (face_weight_divisor hh ht he hs div)
  omega

end DegreeWindow

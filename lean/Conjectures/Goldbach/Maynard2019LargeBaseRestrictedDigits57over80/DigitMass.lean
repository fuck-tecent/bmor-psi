import Mathlib

/-!
Fourier estimates for the initial digit interval in base q.
The shifted form below includes both endpoints of each grid cell.
-/

namespace LargeBaseDigits
noncomputable section
open Finset Filter

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

def digitalKernel (m : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range m, phase x ^ j

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phase_nat (a : ℕ) : phase (a : ℝ) = 1 := by
  unfold phase
  push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) * a) =
    (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

lemma phase_mul_nat (x : ℝ) (a : ℕ) : phase (x * a) = phase x ^ a := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma kernel_trivial (m : ℕ) (x : ℝ) : ‖digitalKernel m x‖ ≤ m := by
  exact (norm_sum_le _ _).trans (by simp [norm_pow, phase_norm])

lemma kernel_sine (m : ℕ) (x : ℝ) :
    ‖digitalKernel m x‖ * Real.sin (Real.pi*x) ≤ 1 := by
  have h : ‖digitalKernel m x‖ * ‖phase x - 1‖ ≤ 2 := by
    rw [← norm_mul, digitalKernel, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, phase_norm]; norm_num)
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs] at h
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans h
  linarith

lemma sine_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    2*x ≤ Real.sin (Real.pi*x) := by
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (mul_nonneg hpi.le hx)
    (by nlinarith : Real.pi*x ≤ Real.pi/2)
  rwa [show (2 / Real.pi) * (Real.pi*x) = 2*x by field_simp] at h

lemma lower_half {q m j : ℕ} (hq : 0 < q) (hm : m ≤ q) {x : ℝ}
    (hl : (j : ℝ) ≤ q*x) (hu : x ≤ 1/2) :
    ‖digitalKernel m x‖ ≤ (q : ℝ) / ((j : ℝ) + 1) := by
  have hq' : (0 : ℝ) < q := by positivity
  by_cases hj : j = 0
  · subst j
    simpa using (kernel_trivial m x).trans (by exact_mod_cast hm : (m : ℝ) ≤ q)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (q : ℝ) * x) hq'
  have h1 := (mul_le_mul_of_nonneg_left (sine_lower x hx hu)
    (norm_nonneg (digitalKernel m x))).trans (kernel_sine m x)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ ‖digitalKernel m x‖ * (q * (2*x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = (q : ℝ) * (‖digitalKernel m x‖ * (2*x)) := by ring
    _ ≤ _ := mul_le_of_le_one_right hq'.le h1

lemma kernel_reflect (m : ℕ) (x : ℝ) :
    ‖digitalKernel m (1-x)‖ = ‖digitalKernel m x‖ := by
  have hp : phase (1-x) = starRingEnd ℂ (phase x) := by
    have h1 : phase 1 = 1 := by simpa using phase_nat 1
    rw [sub_eq_add_neg, phase_add, h1, one_mul]
    unfold phase
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_neg, map_ofNat]
  simp only [digitalKernel, hp, ← map_pow, ← map_sum, Complex.norm_conj]

lemma kernel_cell {q m j : ℕ} (hq : 0 < q) (hm : m ≤ q) (hj : j < q)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖digitalKernel m (((j : ℝ)+t)/q)‖ ≤ (q : ℝ) / (j+1 : ℝ) +
      (q : ℝ) / (((q-1-j : ℕ) : ℝ) + 1) := by
  let x := ((j : ℝ)+t)/q
  have hq' : (0 : ℝ) < q := by positivity
  have hx : (q : ℝ)*x = j+t := by unfold x; field_simp
  rcases le_total x (1/2) with h | h
  · exact (lower_half hq hm (j := j) (by linarith : (j : ℝ) ≤ q*x) h).trans
      (le_add_of_nonneg_right (by positivity))
  · change ‖digitalKernel m x‖ ≤ _
    rw [← kernel_reflect]
    apply le_add_of_nonneg_of_le (by positivity)
    apply lower_half hq hm _ (by linarith)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith

theorem kernel_grid {q m : ℕ} (hq : 0 < q) (hm : m ≤ q)
    (t : ℕ → ℝ) (ht : ∀ j < q, 0 ≤ t j ∧ t j ≤ 1) :
    ∑ j ∈ range q, ‖digitalKernel m (((j : ℝ)+t j)/q)‖ ≤
      2 * (q : ℝ) * (1 + Real.log q) := by
  let w := fun j : ℕ => (q : ℝ) / ((j : ℝ)+1)
  have hw : ∑ j ∈ range q, w j ≤ (q : ℝ) * (1 + Real.log q) := by
    have he : ∑ j ∈ range q, w j = (q : ℝ) * harmonic q := by
      simp [harmonic, w, div_eq_mul_inv, Finset.mul_sum]
    rw [he]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by positivity)
  calc
    _ ≤ ∑ j ∈ range q, (w j + w (q-1-j)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      exact kernel_cell hq hm hj' (ht j hj').1 (ht j hj').2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_reflect]
      linarith


-- A mixed radix decomposition valid for both digit and frequency sums.
lemma block_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) {a b : ℕ} (ha : 0 < a) :
    ∑ n ∈ range (a*b), f n = ∑ j ∈ range a, ∑ d ∈ range b, f (j + a*d) := by
  let g : ℕ × ℕ → A := fun z => f (z.1 + a*z.2)
  change _ = ∑ j ∈ range a, ∑ d ∈ range b, g (j,d)
  rw [← sum_product]
  refine sum_bij' (fun n _ => (n % a,n / a)) (fun z _ => z.1 + a*z.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n ha),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; exact mem_range.mp hn))⟩
  · rintro ⟨j,d⟩ hz
    obtain ⟨hj,hd⟩ := mem_product.mp hz
    have h₁ : j < a := mem_range.mp hj
    have h₂ := Nat.mul_le_mul_left a (Nat.succ_le_of_lt (mem_range.mp hd))
    simp only [Nat.mul_succ] at h₂
    exact mem_range.mpr (by dsimp; omega)
  · intro n _
    exact Nat.mod_add_div _ _
  · rintro ⟨j,d⟩ hz
    have hj : j < a := mem_range.mp (mem_product.mp hz).1
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hj, zero_add]
  · intro n _
    simp [g, Nat.mod_add_div]

def digitOK (q m n : ℕ) : Prop := ∀ j : ℕ, q ^ j ≤ n → (n / (q ^ j)) % q < m

open Classical in
def digits (q m k : ℕ) := (range (q^k)).filter (digitOK q m)

lemma digit_step {q m d : ℕ} (hq : 0 < q) (hm : 0 < m) (hd : d < q) (n : ℕ) :
    digitOK q m (d + q*n) ↔ d < m ∧ digitOK q m n := by
  have he : (d + q*n) / q = n := by rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hd, zero_add]
  constructor
  · intro hh
    constructor
    · by_cases hz : d = 0
      · simpa [hz] using hm
      · have h := hh 0 (by rw [pow_zero]; omega)
        simpa only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd] using h
    · intro j hj
      have h := hh (j+1) (by
        rw [pow_succ']
        exact (Nat.mul_le_mul_left q hj).trans (Nat.le_add_left _ _))
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, he] at h
  · rintro ⟨hdm,hn⟩ (_|j) hj
    · simpa only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd] using hdm
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, he]
      apply hn j
      rw [← he, Nat.le_div_iff_mul_le hq]
      simpa only [pow_succ] using hj

def fourier (q m k : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ digits q m k, phase x ^ n

lemma fourier_step {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (x : ℝ) :
    fourier q m (k+1) x = digitalKernel m x * fourier q m k (x*q) := by
  classical
  unfold fourier digits
  rw [pow_succ', sum_filter, block_sum _ hq]
  unfold digitalKernel
  rw [show range m = (range q).filter (fun d => d < m) by
    ext d; simp only [mem_filter,mem_range]; omega, sum_mul, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hstep := digit_step hq hm (mem_range.mp hd)
  by_cases hdm : d < m
  · rw [ite_eq_left hdm, sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hstep n, hdm, true_and, phase_mul_nat, pow_add, pow_mul]
    split <;> simp
  · simp [hstep, hdm]

lemma digits_zero {q m : ℕ} (hq : 0 < q) : digits q m 0 = {0} := by
  classical
  have h : digitOK q m 0 := by
    intro j hj
    exact ((not_lt_of_ge hj) (pow_pos hq j)).elim
  simp [digits, h]

lemma fourier_nat_period (q m k a : ℕ) (x : ℝ) :
    fourier q m k (x + a) = fourier q m k x := by
  simp only [fourier, phase_add, phase_nat, mul_one]

def grid (q m k : ℕ) (t : ℝ) :=
  ∑ a ∈ range (q ^ k), ‖fourier q m k (((a : ℝ) + t) / (q : ℝ)^k)‖

lemma grid_step {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    grid q m (k+1) t ≤ grid q m k t * (2*(q : ℝ)*(1 + Real.log q)) := by
  let y (j : ℕ) := ((j : ℝ)+t)/(q : ℝ)^k
  have hq' : (0 : ℝ) < q := by positivity
  have hk : 0 < q^k := pow_pos hq k
  unfold grid
  rw [pow_succ, block_sum _ hk, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj1 : (j : ℝ) + 1 ≤ (q : ℝ)^k := by exact_mod_cast (mem_range.mp hj : j < q^k)
  have hy : 0 ≤ y j := by unfold y; positivity
  have hy' : y j ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ = ∑ d ∈ range q, ‖fourier q m k (y j)‖ *
          ‖digitalKernel m (((d : ℝ) + y j) / q)‖ := by
      refine sum_congr rfl fun d _ => ?_
      have he : ((↑(j + q^k * d) : ℝ) + t) / (q : ℝ)^(k+1) =
          ((d : ℝ) + y j)/q := by
        unfold y
        push_cast
        rw [pow_succ]
        field_simp
        ring
      rw [he, fourier_step hq hm hmq, div_mul_cancel₀ _ hq'.ne', add_comm (d : ℝ), fourier_nat_period, norm_mul, mul_comm]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (kernel_grid hq hmq (fun _ => y j)
        (fun _ _ => ⟨hy,hy'⟩)) (norm_nonneg _)

theorem grid_bound {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    grid q m k t ≤ (2*(q : ℝ)*(1 + Real.log q))^k := by
  have hl := Real.log_natCast_nonneg q
  induction k with
  | zero => simp [grid, fourier, digits_zero hq]
  | succ k ih =>
    rw [pow_succ]
    exact (grid_step hq hm hmq k ht ht').trans
      (mul_le_mul_of_nonneg_right ih (by positivity))

lemma grid_periodic {q : ℕ} (hq : 0 < q) (m k : ℕ) :
    Function.Periodic (grid q m k) 1 := by
  intro t
  let f := fun a : ℕ => ‖fourier q m k (((a : ℝ)+t)/(q : ℝ)^k)‖
  have hq' : (0 : ℝ) < q := by positivity
  have he : f (q^k) = f 0 := by
    unfold f
    rw [Nat.cast_pow, Nat.cast_zero, zero_add, add_div, div_self (by positivity), add_comm]
    have hper := fourier_nat_period q m k 1 (t / (q : ℝ)^k)
    simpa using congrArg norm hper
  have hs := sum_range_succ' f (q^k)
  rw [sum_range_succ, he, add_left_inj] at hs
  unfold grid
  change _ = ∑ a ∈ range (q^k), f a
  rw [hs]
  refine sum_congr rfl fun a _ => ?_
  unfold f
  rw [Nat.cast_add, Nat.cast_one]
  ring_nf

theorem grid_bound_real {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (t : ℝ) :
    grid q m k t ≤ (2*(q : ℝ)*(1 + Real.log q))^k := by
  have h := (grid_periodic hq m k).int_mul ⌊t⌋ (Int.fract t)
  rw [mul_one, Int.fract_add_floor] at h
  rw [h]
  exact grid_bound hq hm hmq k (Int.fract_nonneg _) (Int.fract_lt_one _).le

def F (q m k : ℕ) (x : ℝ) := ‖fourier q m k x‖ / (m : ℝ)^k

lemma shift_bound {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (β : ℝ) :
    ∑ a ∈ range (q^k), F q m k (β + (a : ℝ)/(q : ℝ)^k) ≤
      (2*(q : ℝ)*(1 + Real.log q) / (m : ℝ))^k := by
  unfold F
  rw [← Finset.sum_div, div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (le_of_eq ?_) (grid_bound_real hq hm hmq k (β*(q : ℝ)^k))
  unfold grid
  refine sum_congr rfl fun a _ => ?_
  have hq' : (0 : ℝ) < q := by positivity
  rw [add_div, mul_div_cancel_right₀ _ (by positivity), add_comm]

lemma log_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, 2 * (1 + Real.log q) ≤ (q : ℝ)^ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 1/4)
  have h' := (tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (4 : ℝ))
  refine (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (p := fun x : ℝ => 2 * (1 + Real.log x) ≤ x ^ ε) ?_
  filter_upwards [h,h'] with x hx hx'
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ x ^ ε), Real.norm_eq_abs] at hx
  linarith [le_abs_self (Real.log x)]

lemma one_scale {q m : ℕ} {ε : ℝ} (hq : 0 < q)
    (hm : ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m)
    (hlog : 2 * (1 + Real.log q) ≤ (q : ℝ)^ε) :
    2*(q : ℝ)*(1 + Real.log q)/(m : ℝ) ≤ (q : ℝ)^((23 : ℝ)/80 + ε) := by
  have hq' : (0 : ℝ) < q := by positivity
  have hm' := Nat.ceil_le.mp hm
  have hmp := lt_of_lt_of_le (by positivity) hm'
  apply (div_le_iff₀ hmp).mpr
  calc
    _ = (q : ℝ) * (2 * (1 + Real.log q)) := by ring
    _ ≤ (q : ℝ) * (q : ℝ)^ε := mul_le_mul_of_nonneg_left hlog hq'.le
    _ = (q : ℝ)^((23 : ℝ)/80 + ε) * (q : ℝ)^((57 : ℝ)/80) := by
      rw [← Real.rpow_add hq', show (23 : ℝ)/80 + ε + 57/80 = 1 + ε by ring,
        Real.rpow_add hq', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)

-- Maynard, section 16, estimate (16.2), uniform over translated grids.
theorem maynard_16_2 {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
      ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
      ∀ (k : ℕ) (β : ℝ),
        ∑ a ∈ range (q^k), F q m k (β + (a : ℝ)/(q : ℝ)^k) ≤
          ((q : ℝ)^k)^((23 : ℝ)/80 + ε) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_loss hε)
  refine ⟨max T 16, le_max_right _ _, ?_⟩
  intro q m hq hm hmq k β
  have hq0 : 0 < q := by omega
  have hmp : 0 < m := by
    have h := Nat.ceil_le.mp hm
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  have hl := Real.log_natCast_nonneg q
  refine (shift_bound hq0 hmp hmq k β).trans ?_
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
    Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (one_scale hq0 hm (hT q (by omega))) k

lemma digit_count {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) : (digits q m k).card = m ^ k := by
  have hp : phase 0 = 1 := by simpa using phase_nat 0
  have hz : fourier q m k 0 = (m : ℂ)^k := by
    induction k with
    | zero => simp [fourier, digits_zero hq]
    | succ k ih =>
      rw [fourier_step hq hm hmq, zero_mul, ih, pow_succ']
      simp [digitalKernel, hp]
  have hh : ((digits q m k).card : ℂ) = (m : ℂ)^k := by
    simpa [fourier, hp] using hz
  exact_mod_cast hh

lemma F_nonneg (q m k : ℕ) (x : ℝ) : 0 ≤ F q m k x := by
  unfold F
  positivity

lemma F_le_one {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (x : ℝ) : F q m k x ≤ 1 := by
  unfold F fourier
  apply (div_le_one (by positivity)).mpr
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow, phase_norm, digit_count hq hm hmq]

lemma orthogonal {Q i j : ℕ} (hi : i < Q) (hj : j < Q) (β : ℝ) :
    ∑ a ∈ range Q, (phase (β + (a : ℝ) / Q) ^ i) *
      starRingEnd ℂ (phase (β + (a : ℝ) / Q) ^ j) = if i = j then (Q : ℂ) else 0 := by
  have hQ : 0 < Q := by omega
  by_cases hij : i = j
  · subst j
    simp only [Complex.mul_conj', norm_pow, phase_norm, one_pow, Complex.ofReal_one,
      sum_const, card_range, nsmul_eq_mul, mul_one, ite_true]
  rw [ite_eq_right hij]
  let z := phase (1 / Q)
  have hprim : IsPrimitiveRoot z Q := by
    have he : z = Complex.exp (2 * Real.pi * Complex.I / Q) := by
      unfold z phase
      congr 1
      push_cast
      ring
    rw [he]
    exact Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hne : z^i / z^j - 1 ≠ 0 := by
    intro hh
    exact hij (hprim.pow_inj hi hj ((div_eq_one_iff_eq (pow_ne_zero _ hz)).mp (sub_eq_zero.mp hh)))
  have hgeom : ∑ a ∈ range Q, (z^i / z^j)^a = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hne
    rw [geom_sum_mul, div_pow, pow_right_comm z i Q, pow_right_comm z j Q,
      hprim.pow_eq_one, one_pow, one_pow, div_one, sub_self]
  calc
    _ = ∑ a ∈ range Q, (phase β ^ i / phase β ^ j) * (z^i / z^j)^a := by
      refine sum_congr rfl fun a _ => ?_
      rw [← Complex.inv_eq_conj (by simp [norm_pow, phase_norm]), ← div_eq_mul_inv,
        phase_add, show phase ((a : ℝ) / Q) = z^a by
          rw [show (a : ℝ) / Q = 1 / (Q : ℝ) * a by ring, phase_mul_nat],
        mul_pow, mul_pow, pow_right_comm z a i, pow_right_comm z a j, div_pow,
        div_mul_div_comm]
    _ = 0 := by rw [← mul_sum, hgeom, mul_zero]

theorem parseval {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k : ℕ) (β : ℝ) :
    ∑ a ∈ range (q^k), F q m k (β + (a : ℝ)/(q : ℝ)^k) ^ 2 =
      ((q : ℝ) / m)^k := by
  classical
  let A := digits q m k
  let Q := q^k
  let x := fun a : ℕ => β + (a : ℝ) / (Q : ℝ)
  have raw : ∑ a ∈ range Q, ‖fourier q m k (x a)‖ ^ 2 = (m : ℝ)^k * (Q : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', fourier, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, (Q : ℂ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_comm]
        calc
          _ = ∑ j ∈ A, if j = i then (Q : ℂ) else 0 := by
            refine sum_congr rfl fun j hj => ?_
            exact orthogonal (mem_range.mp (mem_filter.mp hj).1)
              (mem_range.mp (mem_filter.mp hi).1) β
          _ = _ := by simp [hi]
      _ = _ := by simp [A, digit_count hq hm hmq]
  have hr : ∑ a ∈ range (q^k), ‖fourier q m k (β + (a : ℝ)/(q : ℝ)^k)‖^2 =
      (m : ℝ)^k * (q : ℝ)^k := by simpa only [x,Q,Nat.cast_pow] using raw
  simp only [F, div_pow, ← Finset.sum_div, hr]
  field_simp

-- An exact family on the density boundary, in arbitrarily large bases.
lemma scale_power (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (a : ℝ) :
    (x^k)^a = (x^a)^k := by
  rw [← Real.rpow_natCast_mul hx, mul_comm (k : ℝ), Real.rpow_mul_natCast hx]

lemma endpoint_power {t : ℕ} (a : ℕ) :
    ((↑(t^80 : ℕ) : ℝ))^((a : ℝ)/80) = (t : ℝ)^a := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), show (↑(80 : ℕ) : ℝ) *
    ((a : ℝ)/80) = a by push_cast; ring, Real.rpow_natCast]

theorem endpoint_admissible {t : ℕ} (ht : 2 ≤ t) :
    16 ≤ t^80 ∧ ⌈((t^80 : ℕ) : ℝ)^((57 : ℝ)/80)⌉₊ ≤ t^57 ∧ t^57 ≤ t^80 := by
  refine ⟨?_,Nat.ceil_le.mpr ?_, Nat.pow_le_pow_right (by omega) (by decide)⟩
  · exact (show 16 ≤ (2:ℕ)^80 by norm_num).trans (Nat.pow_le_pow_left ht _)
  · simpa only [Nat.cast_ofNat, Nat.cast_pow] using (endpoint_power (t:=t) 57).le

theorem endpoint_parseval {t : ℕ} (ht : 2 ≤ t) (k : ℕ) (β : ℝ) :
    ∑ a ∈ range ((t^80)^k),
      F (t^80) (t^57) k (β + (a : ℝ) / ((t^80 : ℕ) : ℝ)^k) ^ 2 =
      (((t^80 : ℕ) : ℝ)^k)^((23 : ℝ)/80) := by
  have htp : 0 < t := by omega
  rw [parseval (by positivity) (by positivity) (endpoint_admissible ht).2.2,
    scale_power _ (by positivity)]
  have he := endpoint_power (t:=t) 23
  rw [Nat.cast_ofNat] at he
  rw [he, Nat.cast_pow, Nat.cast_pow]
  have e : (t : ℝ)^80 / (t : ℝ)^57 = (t : ℝ)^23 := by
    rw [div_eq_iff (by positivity), ← pow_add]
  rw [e]

lemma moment_majorizes_square {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^2 ≤ x^((235 : ℝ)/154) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by norm_num)]
    simp
  · rw [← Real.rpow_natCast x 2]
    exact Real.rpow_le_rpow_of_exponent_ge h hx' (by norm_num)

theorem endpoint_moment_obstruction {t : ℕ} (ht : 2 ≤ t) (β C r : ℝ)
    (hr : r < 23/80) :
    ∀ᶠ k : ℕ in atTop,
      C * (((t^80 : ℕ) : ℝ)^k)^r <
        ∑ a ∈ range ((t^80)^k),
          F (t^80) (t^57) k (β + (a : ℝ)/((t^80 : ℕ) : ℝ)^k)^((235 : ℝ)/154) := by
  have htp : 0 < t := by omega
  have hh := endpoint_admissible ht
  let b : ℝ := ↑(t^80 : ℕ)
  have hb : 1 < b := by
    unfold b
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 16) hh.1)
  have hb0 : 0 < b := by linarith
  have hp : 1 < b^((23 : ℝ)/80-r) := Real.one_lt_rpow hb (by linarith)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp).eventually (eventually_gt_atTop C)]
    with k hk
  have hb' := pow_pos hb0 k
  have hs : C * (b^k)^r < (b^k)^((23:ℝ)/80) := by
    apply (lt_div_iff₀ (Real.rpow_pos_of_pos hb' _)).mp
    rw [← Real.rpow_sub hb', scale_power b hb0.le k]
    exact hk
  refine hs.trans_le ?_
  unfold b
  rw [← endpoint_parseval ht k β]
  exact sum_le_sum fun a _ => moment_majorizes_square (F_nonneg _ _ _ _)
    (F_le_one (by positivity) (by positivity) hh.2.2 k _)

-- Digitwise majorant. Uniformity within cells is needed to drop middle digits.
def edge (q j : ℕ) := (q : ℝ)/((j : ℝ)+1)
def envelope (q m j : ℕ) :=
  min 1 ((edge q j + edge q (q-1-j)) / (m : ℝ))

def G (q m k a : ℕ) := ∏ i ∈ range k, envelope q m ((a / q^i) % q)

lemma edge_nonneg (q j : ℕ) : 0 ≤ edge q j := by unfold edge; positivity

lemma env_nonneg (q m j : ℕ) : 0 ≤ envelope q m j := by
  unfold envelope
  exact le_min zero_le_one (div_nonneg (add_nonneg (edge_nonneg _ _) (edge_nonneg _ _)) (by positivity))

lemma G_nonneg (q m k a : ℕ) : 0 ≤ G q m k a :=
  prod_nonneg fun _ _ => env_nonneg _ _ _

lemma G_le_one (q m k a : ℕ) : G q m k a ≤ 1 :=
  prod_le_one₀ (fun _ _ => env_nonneg _ _ _) fun _ _ => min_le_left _ _

lemma G_add (q m u v a : ℕ) : G q m (u+v) a = G q m u a * G q m v (a/q^u) := by
  unfold G
  rw [prod_range_add]
  simp only [Nat.div_div_eq_div_mul, pow_add]

lemma G_mod (q m k a : ℕ) : G q m k (a % (q^k)) = G q m k a := by
  refine prod_congr rfl ?_
  intro i hi
  have hik : i+1 ≤ k := mem_range.mp hi
  have hh : (a % q^k / q^i) % q = (a / q^i) % q := by
    rw [← Nat.mod_mul_right_div_self, ← pow_succ,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow q hik), pow_succ, Nat.mod_mul_right_div_self]
  rw [hh]

lemma env_sum (q m : ℕ) :
    ∑ j ∈ range q, envelope q m j ≤ 2*(q : ℝ)*(1 + Real.log q)/m := by
  have he : ∑ j ∈ range q, edge q j ≤ (q : ℝ) * (1 + Real.log q) := by
    have h : ∑ j ∈ range q, edge q j = (q : ℝ) * harmonic q := by
      simp [harmonic, edge, div_eq_mul_inv, Finset.mul_sum]
    rw [h]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by positivity)
  calc
    _ ≤ ∑ j ∈ range q, (edge q j + edge q (q-1-j))/(m : ℝ) :=
      sum_le_sum fun j _ => min_le_right _ _
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib, sum_range_reflect]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma G_sum {q : ℕ} (hq : 0 < q) (m k : ℕ) :
    ∑ a ∈ range (q^k), G q m k a = (∑ j ∈ range q, envelope q m j)^k := by
  induction k with
  | zero => simp [G]
  | succ k ih =>
    rw [pow_succ', block_sum _ hq, pow_succ', ← ih, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.add_comm k 1, G_add, pow_one, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj',
      zero_add]
    simp [G, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']

theorem F_cell {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k a : ℕ) (ha : a < q^k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    F q m k (((a : ℝ)+t)/(q : ℝ)^k) ≤ G q m k a := by
  induction k generalizing a with
  | zero =>
    rw [show G q m 0 a = 1 by simp [G]]
    exact F_le_one hq hm hmq _ _
  | succ k ih =>
    let b := a % q^k
    let d := a / q^k
    have hd : d < q := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [pow_succ'] at ha)
    have hb : b < q^k := Nat.mod_lt _ (by positivity)
    have hab : a = b + q^k*d := (Nat.mod_add_div _ _).symm
    let y := ((b : ℝ)+t)/(q : ℝ)^k
    have hy : 0 ≤ y := by unfold y; positivity
    have hy' : y ≤ 1 := by
      have hh : (b : ℝ)+1 ≤ (q : ℝ)^k := by exact_mod_cast hb
      exact (div_le_one (by positivity)).mpr (by linarith)
    have he : (((a : ℝ)+t)/(q : ℝ)^(k+1)) = ((d : ℝ) + y)/q := by
      rw [hab]
      unfold y
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have hker : ‖digitalKernel m (((d : ℝ)+y)/q)‖ / (m : ℝ) ≤ envelope q m d :=
      le_min ((div_le_one (by positivity)).mpr (kernel_trivial _ _))
        (div_le_div_of_nonneg_right (kernel_cell hq hmq hd hy hy') (by positivity))
    have hg : G q m (k+1) a = G q m k b * envelope q m d := by
      rw [G_add, show G q m k b = G q m k a from G_mod _ _ _ _]
      simp [G, d, Nat.mod_eq_of_lt hd]
    rw [he, hg]
    calc
      _ = F q m k y * (‖digitalKernel m (((d : ℝ)+y)/q)‖ / (m : ℝ)) := by
        unfold F
        rw [fourier_step hq hm hmq, div_mul_cancel₀ _ (by positivity), add_comm (d : ℝ), fourier_nat_period, norm_mul, pow_succ]
        ring
      _ ≤ _ := mul_le_mul (ih b hb) hker (by positivity) (G_nonneg _ _ _ _)

lemma F_grid_le_G {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (k a : ℕ) (ha : a < q^k) : F q m k ((a : ℝ)/(q : ℝ)^k) ≤ G q m k a := by
  simpa only [add_zero] using F_cell hq hm hmq k a ha le_rfl zero_le_one

lemma G_outside {l h k : ℕ} (hl : l ≤ h) (hh : h ≤ k) (q m a : ℕ) :
    G q m k a ≤ G q m l (a % q^l) * G q m (k-h) (a/q^h) := by
  rw [G_mod]
  have hg : G q m k a = G q m h a * G q m (k-h) (a/q^h) := by
    simpa only [Nat.add_sub_of_le hh] using G_add q m h (k-h) a
  have hf : G q m h a = G q m l a * G q m (h-l) (a/q^l) := by
    simpa only [Nat.add_sub_of_le hl] using G_add q m l (h-l) a
  rw [hg,hf]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (G_nonneg _ _ _ _)
    (G_le_one _ _ _ _)) (G_nonneg _ _ _ _)

lemma bucket_span {L a b : ℕ} (hL : 0 < L) (h : a / L = b / L) :
    |(a : ℝ) - b| < (L : ℝ) := by
  have ha := Nat.div_add_mod a L
  have hb := Nat.div_add_mod b L
  have h₁ := Nat.mod_lt a hL
  have h₂ := Nat.mod_lt b hL
  rw [h] at ha
  rw [abs_lt]
  constructor
  · rw [neg_lt_sub_iff_lt_add]
    linarith [show (b : ℝ) < (a : ℝ)+L by exact_mod_cast (show b < a + L by omega)]
  · rw [sub_lt_iff_lt_add]
    exact_mod_cast (show a < L+b by omega)

lemma mod_unique {L a b : ℕ} (h : a % L = b % L)
    (hsmall : |(a : ℝ) - b| < (L : ℝ)) : a = b := by
  have ha := Nat.div_add_mod a L
  have hb := Nat.div_add_mod b L
  rw [h] at ha
  have hlo : b < a + L := by exact_mod_cast (show (b:ℝ) < a + (L:ℝ) by linarith [(abs_lt.mp hsmall).1])
  have hhi : a < b + L := by exact_mod_cast (show (a:ℝ) < b + (L:ℝ) by linarith [(abs_lt.mp hsmall).2])
  rcases lt_trichotomy (a/L) (b/L) with hh | hh | hh
  · have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at this
    omega
  · rw [hh] at ha
    omega
  · have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at this
    omega

lemma G_gap_nat {q m k l h : ℕ} (hq : 0 < q) (hl : l ≤ h) (hh : h ≤ k)
    (S : Finset ℕ) (hS : S ⊆ range (q^k))
    (hgap : ∀ a ∈ S, ∀ b ∈ S,
      |(a:ℝ)-b| < (q:ℝ)^h → |(a:ℝ)-b| < (q:ℝ)^l) :
    ∑ a ∈ S, G q m k a ≤ (∑ j ∈ range q, envelope q m j)^(l+(k-h)) := by
  let R := fun a => a/q^h
  let T := fun a => a % q^l
  have hr : ∀ a ∈ S, R a ∈ range (q^(k-h)) := by
    intro a ha
    apply mem_range.mpr
    rw [show R a = a / q^h from rfl, Nat.div_lt_iff_lt_mul (by positivity),
      ← pow_add, Nat.sub_add_cancel hh]
    exact mem_range.mp (hS ha)
  rw [← sum_fiberwise_of_maps_to hr, pow_add, ← G_sum hq m l, ← G_sum hq m (k-h),
    mul_sum]
  refine sum_le_sum fun i _ => ?_
  let A := S.filter (fun a => R a = i)
  have ht : Set.InjOn T (A : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    obtain ⟨hb',he'⟩ := mem_filter.mp hb
    have hd := bucket_span (by positivity : 0 < q^h) (he.trans he'.symm)
    rw [Nat.cast_pow] at hd
    apply mod_unique hab
    rw [Nat.cast_pow]
    exact hgap a ha' b hb' hd
  have hsub : A.image T ⊆ range (q^l) := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ ≤ ∑ a ∈ A, G q m l (T a) * G q m (k-h) i := by
      refine sum_le_sum fun a ha => ?_
      rw [← (mem_filter.mp ha).2]
      exact G_outside hl hh q m a
    _ = (∑ a ∈ A.image T, G q m l a) * G q m (k-h) i := by rw [sum_image ht, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => G_nonneg _ _ _ _)) (G_nonneg _ _ _ _)

structure MassBound (q m : ℕ) (s : ℝ) : Prop where
  base : 1 < q
  nonneg : 0 ≤ s
  growth : ∑ j ∈ range q, envelope q m j ≤ (q : ℝ)^s

lemma massBound_of_scale {q m : ℕ} {ε : ℝ} (hq : 1 < q) (hε : 0 < ε)
    (hm : ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m)
    (hlog : 2 * (1 + Real.log q) ≤ (q : ℝ)^ε) :
    MassBound q m (23/80 + ε) :=
  ⟨hq, by positivity, (env_sum q m).trans (one_scale (by omega) hm hlog)⟩

lemma mass_pow {q m : ℕ} {s : ℝ} (H : MassBound q m s) (k : ℕ) :
    (∑ j ∈ range q, envelope q m j)^k ≤ ((q : ℝ)^k)^s := by
  rw [scale_power _ (by positivity)]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => env_nonneg _ _ _) H.growth k

lemma mass_all {q m k : ℕ} {s : ℝ} (H : MassBound q m s) (S : Finset ℕ)
    (hS : S ⊆ range (q^k)) : ∑ a ∈ S, G q m k a ≤ ((q:ℝ)^k)^s := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => G_nonneg _ _ _ _))
  rw [G_sum (lt_trans Nat.zero_lt_one H.base)]
  exact mass_pow H k

-- A pair of points must be in the same small cluster, or separated by at least R.
theorem mass_gap {q m k : ℕ} {s : ℝ} (H : MassBound q m s)
    (S : Finset ℕ) (hS : S ⊆ range (q^k))
    {T R : ℝ} (ht : 1 ≤ T) (hr : 0 < R) (hrx : R ≤ (q:ℝ)^k)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, |(a:ℝ)-b| < R → |(a:ℝ)-b| ≤ T) :
    ∑ a ∈ S, G q m k a ≤ ((q:ℝ)^2 * (q:ℝ)^k * T / R)^s := by
  have hq : (1:ℝ) < q := by exact_mod_cast H.base
  have h0 : (0:ℝ) < q := by linarith
  have ht0 : 0 < T := by linarith
  by_cases htr : R ≤ (q:ℝ)*T
  · apply (mass_all H S hS).trans
    apply Real.rpow_le_rpow (by positivity) _ H.nonneg
    rw [le_div_iff₀ hr]
    have hh : R ≤ (q:ℝ)^2 * T :=
      htr.trans (mul_le_mul_of_nonneg_right (by nlinarith) ht0.le)
    simpa only [mul_left_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_left hh (pow_nonneg h0.le k)
  have hrt : 1 ≤ R := (one_le_mul_of_one_le_of_one_le hq.le ht).trans (le_of_not_ge htr)
  obtain ⟨l,hlo,hli⟩ := exists_nat_pow_near ht hq
  obtain ⟨h,hhi,hup⟩ := exists_nat_pow_near hrt hq
  have hhk := (pow_le_pow_iff_right₀ hq).mp (hhi.trans hrx)
  have hlh : l+1 ≤ h := by
    by_contra! hd
    have ha := pow_le_pow_right₀ hq.le (show h ≤ l by omega)
    rw [pow_succ'] at hup
    exact htr (hup.le.trans (mul_le_mul_of_nonneg_left (ha.trans hlo) h0.le))
  refine (G_gap_nat (lt_trans Nat.zero_lt_one H.base) hlh hhk S hS ?_).trans
    ((mass_pow H _).trans (Real.rpow_le_rpow (by positivity) ?_ H.nonneg))
  · exact fun a ha b hb hd => (hgap a ha b hb (hd.trans_le hhi)).trans_lt hli
  · rw [le_div_iff₀ hr]
    calc
      _ ≤ ((q:ℝ)^(l+1) * (q:ℝ)^(k-h)) * (q:ℝ)^(h+1) := by
        rw [pow_add (q:ℝ) (l+1)]
        exact mul_le_mul_of_nonneg_left hup.le (by positivity)
      _ = (q:ℝ)^2 * (q:ℝ)^k * (q:ℝ)^l := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

-- If two approximate rational centers coincide, their points are close.
-- Otherwise a lower bound on their determinant separates the clusters.
lemma determinant_gap {x y d e a b D C Z : ℝ} (hD : 0 < D) (_hC : 0 ≤ C)
    (hd : D ≤ |d|) (hd' : |d| ≤ 2*D) (he : D ≤ |e|) (he' : |e| ≤ 2*D)
    (hx : |d*x + a| ≤ C) (hy : |e*y + b| ≤ C)
    (hdet : e*a - d*b = 0 ∨ Z ≤ |e*a - d*b|)
    (hxy : |x-y| < Z / (8 * D^2)) : |x-y| ≤ 4*C / D := by
  have htri : |d*e*(x-y) + (e*a-d*b)| ≤ 4*D*C := by
    rw [show d*e*(x-y) + (e*a-d*b) = e*(d*x+a)-d*(e*y+b) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul he' hx (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hd' hy (abs_nonneg _) (by positivity)
    linarith
  have hlo : D^2 * |x-y| ≤ |d*e*(x-y)| := by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hd he hD.le (abs_nonneg _)) (abs_nonneg _)
  have hup : |d*e*(x-y)| ≤ 4*D^2 * |x-y| := by
    rw [abs_mul, abs_mul, show 4*D^2 = (2*D)*(2*D) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hd' he' (abs_nonneg _) (by positivity)) (abs_nonneg _)
  apply (le_div_iff₀ hD).mpr
  by_contra! hn
  have hi : 4*D*C < D^2*|x-y| := by
    have h := mul_lt_mul_of_pos_left hn hD
    linarith
  rcases hdet with hz|hz
  · rw [hz,add_zero] at htri
    linarith
  · have hclose := (lt_div_iff₀ (by positivity : 0 < 8 * D^2)).mp hxy
    have h := abs_sub (d*e*(x-y)+(e*a-d*b)) (d*e*(x-y))
    rw [add_sub_cancel_left] at h
    linarith

lemma mass_resonant {q m k : ℕ} {s : ℝ} (H : MassBound q m s)
    {S : Finset ℕ} (hS : S ⊆ range (q^k))
    {D C Z : ℝ} (hD : 1 ≤ D) (hc : D ≤ 4*C) (hz : 0 < Z) (hz' : Z ≤ (q:ℝ)^k)
    (witness : ℝ → ℝ → Prop)
    (hw : ∀ x ∈ S, ∃ d a : ℝ, witness d a ∧ D ≤ |d| ∧ |d| ≤ 2*D ∧ |d*x+a| ≤ C)
    (hsep : ∀ d a e b : ℝ, witness d a → witness e b →
      e*a-d*b = 0 ∨ Z ≤ |e*a-d*b|) :
    ∑ x ∈ S, G q m k x ≤ (32*(q:ℝ)^2 * (q:ℝ)^k * D * C / Z)^s := by
  have hd : 0 < D := by linarith
  have hR : Z / (8*D^2) ≤ (q:ℝ)^k :=
    (div_le_self hz.le (by nlinarith)).trans hz'
  have he : (q:ℝ)^2 * (q:ℝ)^k * (4*C/D) / (Z/(8*D^2)) =
      32*(q:ℝ)^2 * (q:ℝ)^k * D * C / Z := by field_simp; ring
  rw [← he]
  apply mass_gap H S hS ((one_le_div hd).mpr hc) (by positivity) hR
  intro x hx y hy hxy
  obtain ⟨d,a,hw1,h1,h2,h3⟩ := hw x hx
  obtain ⟨e,b,hw2,h4,h5,h6⟩ := hw y hy
  exact determinant_gap hd (by linarith) h1 h2 h4 h5 h3 h6 (hsep d a e b hw1 hw2) hxy

lemma int_separation (z : ℤ) (X : ℝ) (hx : 0 ≤ X) :
    (z : ℝ)*X = 0 ∨ X ≤ |(z : ℝ)*X| := by
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    rw [abs_mul, abs_of_nonneg hx]
    have h : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    exact le_mul_of_one_le_left hx h

-- A resolution H for rational approximations to a/X. At the coarsest
-- resolution no lower bound is required on the approximation error.
def regular (X V H : ℝ) (a : ℕ) : Prop :=
  ∀ d z : ℤ, d ≠ 0 → |(d:ℝ)| ≤ 2 * V^2 → H ≤ |(d : ℝ)*a + z*X|

def firstClass (X V H D : ℝ) (a : ℕ) : Prop :=
  (H ≤ V^2 ∨ regular X V H a) ∧
  ∃ d z : ℤ, D ≤ |(d : ℝ)| ∧ |(d : ℝ)| ≤ 2*D ∧ |(d:ℝ)*a+z*X| ≤ 2*H

def secondClass (X V W : ℝ) (a b : ℕ) : Prop :=
  ∃ u v z : ℤ, |(u:ℝ)| ≤ V ∧ |(v:ℝ)| ≤ V ∧ W ≤ |(v:ℝ)| ∧ |(v:ℝ)| ≤ 2*W ∧
    |(u:ℝ)*a + (v:ℝ)*b + z*X| ≤ V

lemma first_mass {q m k : ℕ} {s : ℝ} (hb : MassBound q m s)
    {V H D : ℝ} (hd : 1 ≤ D) (hd' : D ≤ 2 * V^2) (hh : V^2 ≤ 2*H)
    {S : Finset ℕ} (hS : S ⊆ range (q^k))
    (hs : ∀ a ∈ S, firstClass ((q:ℝ)^k) V H D a) :
    ∑ a ∈ S, G q m k a ≤ (128 * (q:ℝ)^2 * V^2 * H)^s := by
  let X := (q:ℝ)^k
  have hq := hb.base
  have hx : 0 < X := by unfold X; positivity
  have hH : 0 < H := by linarith
  let wit := fun d a : ℝ => ∃ i j : ℤ, d = i ∧ a = j*X
  have hw : ∀ a ∈ S, ∃ d b : ℝ, wit d b ∧ D ≤ |d| ∧ |d| ≤ 2*D ∧ |d*a+b| ≤ 2*H := by
    intro a ha
    obtain ⟨i,j,h1,h2,h3⟩ := (hs a ha).2
    exact ⟨i,j*X,⟨i,j,rfl,rfl⟩,h1,h2,h3⟩
  have hsep : ∀ d a e b : ℝ, wit d a → wit e b → e*a-d*b = 0 ∨ X ≤ |e*a-d*b| := by
    rintro d a e b ⟨i,j,rfl,rfl⟩ ⟨p,r,rfl,rfl⟩
    rw [show (p:ℝ)*(j*X)-i*(r*X) = ((↑(p*j-i*r) : ℝ))*X by push_cast; ring]
    exact int_separation _ X hx.le
  refine (mass_resonant hb hS hd (by linarith) hx le_rfl wit hw hsep).trans ?_
  apply Real.rpow_le_rpow (by positivity) _ hb.nonneg
  change 32*(q:ℝ)^2 * X * D * (2*H) / X ≤ _
  rw [div_le_iff₀ hx]
  have h := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ 64*(q:ℝ)^2*H*X)
  linarith

lemma second_mass {q m k : ℕ} {s : ℝ} (hb : MassBound q m s)
    {V H W : ℝ} (hw : 1 ≤ W) (hw' : W ≤ V) (hh : 0 < H) (hh' : H ≤ (q:ℝ)^k)
    {a : ℕ} (ha : H ≤ V^2 ∨ regular ((q:ℝ)^k) V H a)
    {S : Finset ℕ} (hS : S ⊆ range (q^k))
    (hs : ∀ b ∈ S, secondClass ((q:ℝ)^k) V W a b) :
    ∑ b ∈ S, G q m k b ≤ (32 * (q:ℝ)^2 * (q:ℝ)^k * V^2 / H)^s := by
  let X := (q:ℝ)^k
  have hq := hb.base
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hx : 0 < X := by unfold X; positivity
  have hv : 0 < V := by linarith
  rcases ha with ha | ha
  · refine (mass_all hb S hS).trans (Real.rpow_le_rpow (by positivity) ?_ hb.nonneg)
    rw [le_div_iff₀ hh]
    have h := mul_le_mul_of_nonneg_left ha hx.le
    have hq2 : 1 ≤ 32*(q:ℝ)^2 := by nlinarith
    have h' := mul_le_mul_of_nonneg_right hq2 (by positivity : 0 ≤ X*V^2)
    change X*H ≤ 32*(q:ℝ)^2*X*V^2
    linarith
  let wit := fun d c : ℝ => ∃ u v z : ℤ,
    |(u:ℝ)| ≤ V ∧ |(v:ℝ)| ≤ V ∧ d = v ∧ c = (u:ℝ)*a + z*X
  have hwit : ∀ b ∈ S, ∃ d c : ℝ, wit d c ∧ W ≤ |d| ∧ |d| ≤ 2*W ∧ |d*b+c| ≤ V := by
    intro b hb'
    obtain ⟨u,v,z,h1,h2,h3,h4,h5⟩ := hs b hb'
    refine ⟨v,(u:ℝ)*a+z*X,⟨u,v,z,h1,h2,rfl,rfl⟩,h3,h4,?_⟩
    convert h5 using 2
    ring
  have hsep : ∀ d c e f : ℝ, wit d c → wit e f → e*c-d*f = 0 ∨ H ≤ |e*c-d*f| := by
    rintro d c e f ⟨u,v,z,hu,hv',rfl,rfl⟩ ⟨r,t,w,hr,ht,rfl,rfl⟩
    have hd : |(↑(t*u-v*r) : ℝ)| ≤ 2 * V^2 := by
      push_cast
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ht hu (abs_nonneg _) hv.le
      have h2 := mul_le_mul hv' hr (abs_nonneg _) hv.le
      linarith
    rw [show (t:ℝ)*(u*a + z*X) - v*(r*a + w*X) =
      (↑(t*u-v*r) : ℝ)*a + (↑(t*z-v*w) : ℝ)*X by push_cast; ring]
    by_cases h : t*u-v*r = 0
    · rw [h, Int.cast_zero, zero_mul, zero_add]
      exact (int_separation _ X hx.le).imp_right (le_trans hh')
    · exact Or.inr (ha _ _ h hd)
  refine (mass_resonant hb hS hw (by linarith) hh hh' wit hwit hsep).trans ?_
  apply Real.rpow_le_rpow (by positivity) _ hb.nonneg
  rw [sq V, mul_assoc (32*(q:ℝ)^2*(q:ℝ)^k) W V]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw' hv.le) (by positivity)) hh.le

def dyads (X : ℕ) := range (Nat.log 2 X + 1)
def scale (i : ℕ) : ℝ := 2^i

lemma scale_one (i : ℕ) : 1 ≤ scale i := one_le_pow₀ (by norm_num)

lemma scale_cover {X : ℕ} {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ X) :
    ∃ i ∈ dyads X, scale i ≤ x ∧ x ≤ 2 * scale i := by
  obtain ⟨i, h1,h2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  have hi : 2^i ≤ X := by exact_mod_cast h1.trans hx'
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have h := (pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp (hi.trans_lt hlt)
  exact ⟨i, mem_range.mpr h, h1, by rw [pow_succ'] at h2; exact h2.le⟩

lemma residue_witness {X V : ℕ} (hv : 1 ≤ V) {a : ℕ} (ha : a < X) :
    ∃ d z : ℤ, d ≠ 0 ∧ |(d:ℝ)| ≤ 2*(V:ℝ)^2 ∧
      |(d:ℝ)*a + z*X| ≤ (X:ℝ) ∧
      regular (X:ℝ) V |(d:ℝ)*a + z*X| a := by
  classical
  let P := fun n : ℕ => ∃ d z : ℤ, d ≠ 0 ∧ |(d:ℝ)| ≤ 2*(V:ℝ)^2 ∧
    (d * (a:ℤ) + z * X).natAbs = n
  have hv' : (1:ℝ) ≤ V := by exact_mod_cast hv
  have he : P a := by
    refine ⟨1,0,one_ne_zero,?_,by simp⟩
    norm_num
    nlinarith
  have hex : ∃ n, P n := ⟨_,he⟩
  obtain ⟨d,z,hne,hsize,heq⟩ := Nat.find_spec hex
  refine ⟨d,z,hne,hsize,?_,?_⟩
  · have hl := (Nat.find_min' hex he).trans ha.le
    rw [← heq] at hl
    have hl' := Int.ofNat_le.mpr hl
    simp only [Int.natCast_natAbs] at hl'
    exact_mod_cast hl'
  · intro d' z' hne' hs'
    have hl := Nat.find_min' hex (m := (d' * (a:ℤ) + z' * X).natAbs)
      ⟨d',z',hne',hs',rfl⟩
    rw [← heq] at hl
    have hl' := Int.ofNat_le.mpr hl
    simp only [Int.natCast_natAbs] at hl'
    exact_mod_cast hl'

def firstBin (X V i j : ℕ) : Prop :=
  (V:ℝ)^2 ≤ 2*scale i ∧ scale i ≤ X ∧ scale j ≤ 2*(V:ℝ)^2

lemma cover_first {X V : ℕ} (hv : 1 ≤ V) (hvx : 2*V^2 ≤ X) {a : ℕ} (ha : a < X) :
    ∃ i ∈ dyads X, ∃ j ∈ dyads X, firstBin X V i j ∧ firstClass X V (scale i) (scale j) a := by
  obtain ⟨d,z,hne,hs,hx,hreg⟩ := residue_witness hv ha
  have hv' : (1:ℝ) ≤ V := by exact_mod_cast hv
  have hvx' : (2:ℝ)*V^2 ≤ X := by exact_mod_cast hvx
  let M : ℝ := max ((V:ℝ)^2) |(d:ℝ)*a + z*X|
  have hm : 1 ≤ M := (one_le_pow₀ hv').trans (le_max_left _ _)
  have hmx : M ≤ X := max_le (by nlinarith) hx
  obtain ⟨i,hi,h1,h2⟩ := scale_cover hm hmx
  have hlow : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  obtain ⟨j,hj,h3,h4⟩ := scale_cover hlow (hs.trans hvx')
  refine ⟨i,hi,j,hj,⟨(le_max_left _ _).trans h2, h1.trans hmx, h3.trans hs⟩,
     ?_, d,z,h3,h4,(le_max_right _ _).trans h2⟩
  rcases le_max_iff.mp h1 with he|he
  · exact Or.inl he
  · exact Or.inr fun u v hne' hsize => he.trans (hreg u v hne' hsize)

def onLine (X V a b : ℕ) : Prop :=
  ∃ u v z : ℤ, v ≠ 0 ∧ |(u:ℝ)| ≤ V ∧ |(v:ℝ)| ≤ V ∧
    |(u:ℝ)*a + (v:ℝ)*b + z*X| ≤ V

lemma cover_second {X V a b : ℕ} (hvx : V ≤ X) (h : onLine X V a b) :
    ∃ l ∈ dyads X, scale l ≤ V ∧ secondClass X V (scale l) a b := by
  obtain ⟨u,v,z,hne,hu,hv,hz⟩ := h
  have hl : (1:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  obtain ⟨l,hl',h1,h2⟩ := scale_cover hl (hv.trans (by exact_mod_cast hvx : (V:ℝ) ≤ X))
  exact ⟨l,hl',h1.trans hv,u,v,z,hu,hv,h1,h2,hz⟩

open Classical in
lemma cover_weight {α ι : Type} (S : Finset α) (T : Finset ι) (P : ι → α → Prop)
    (f : α → ℝ) (hn : ∀ a, 0 ≤ f a) (M : ℝ)
    (hc : ∀ a ∈ S, ∃ i ∈ T, P i a)
    (hb : ∀ i ∈ T, ∑ a ∈ S.filter (P i), f a ≤ M) :
    ∑ a ∈ S, f a ≤ (T.card : ℝ) * M := by
  classical
  calc
    _ ≤ ∑ a ∈ S, ∑ i ∈ T, if P i a then f a else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨i,hi,hp⟩ := hc a ha
      have h := single_le_sum (f := fun j => if P j a then f a else 0)
        (fun j _ => ite_nonneg (hn a) le_rfl) hi
      simpa only [ite_eq_left hp] using h
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_filter,nsmul_eq_mul] using
        sum_le_card_nsmul T (fun i => ∑ a ∈ S.filter (P i), f a) M hb

open Classical in
def lineMass (q m k V a : ℕ) :=
  ∑ b ∈ (range (q^k)).filter (onLine (q^k) V a), G q m k b

lemma lineMass_nonneg (q m k V a : ℕ) : 0 ≤ lineMass q m k V a :=
  sum_nonneg fun _ _ => G_nonneg _ _ _ _

lemma lineMass_le {q m k V i a : ℕ} {s : ℝ} (hb : MassBound q m s) (hvx : V ≤ q^k)
    (hi : scale i ≤ ↑(q^k : ℕ))
    (ha : scale i ≤ (V:ℝ)^2 ∨ regular (↑(q^k : ℕ)) V (scale i) a) :
    lineMass q m k V a ≤ ((dyads (q^k)).card:ℝ) *
      (32*(q:ℝ)^2 * (q:ℝ)^k * (V:ℝ)^2 / scale i)^s := by
  classical
  let T := (dyads (q^k)).filter (fun l => scale l ≤ (V:ℝ))
  have hct : (T.card:ℝ) ≤ (dyads (q^k)).card := by exact_mod_cast card_filter_le _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hct (by unfold scale; positivity))
  unfold lineMass
  apply cover_weight _ T (fun l => secondClass (↑(q^k : ℕ)) V (scale l) a) _ (G_nonneg _ _ _)
  · intro b hb'
    obtain ⟨l,hl,h1,h2⟩ := cover_second hvx (mem_filter.mp hb').2
    exact ⟨l,mem_filter.mpr ⟨hl,h1⟩,h2⟩
  · intro l hl
    rw [Nat.cast_pow] at hi ha
    refine second_mass hb (scale_one l) (mem_filter.mp hl).2
      (lt_of_lt_of_le zero_lt_one (scale_one i)) hi ha ?_ ?_
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · intro b hb'
      simpa only [Nat.cast_pow] using (mem_filter.mp hb').2

def orientSum (q m k V : ℕ) :=
  ∑ a ∈ range (q^k), G q m k a * lineMass q m k V a

lemma orient_le {q m k V : ℕ} {s : ℝ} (hb : MassBound q m s) (hv : 1 ≤ V)
    (hvx : 2 * V^2 ≤ q^k) :
    orientSum q m k V ≤ ((dyads (q^k)).card : ℝ)^3 *
      (4096*(q:ℝ)^4 * (q:ℝ)^k * (V:ℝ)^4)^s := by
  classical
  let X := q^k
  let J := dyads X
  let B := (J ×ˢ J).filter (fun ij => firstBin X V ij.1 ij.2)
  let P := fun ij : ℕ × ℕ => firstClass X V (scale ij.1) (scale ij.2)
  let M := (4096*(q:ℝ)^4 * (q:ℝ)^k * (V:ℝ)^4)^s
  have hX : V ≤ X := (show V ≤ 2*V^2 by nlinarith).trans hvx
  have hB : (B.card:ℝ) ≤ (J.card:ℝ)^2 := by
    have h := card_filter_le (J ×ˢ J) (fun ij : ℕ × ℕ => firstBin X V ij.1 ij.2)
    rw [card_product, ← sq] at h
    exact_mod_cast h
  have hcov : ∀ a ∈ range X, ∃ ij ∈ B, P ij a := by
    intro a ha
    obtain ⟨i,hi,j,hj,hij,h⟩ := cover_first hv hvx (mem_range.mp ha)
    exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩,h⟩
  have hh (ij : ℕ × ℕ) (hij : ij ∈ B) :
      ∑ a ∈ (range X).filter (P ij), G q m k a * lineMass q m k V a ≤ (J.card:ℝ)*M := by
    let S := (range X).filter (P ij)
    let Y := scale ij.1
    have hy : 0 < Y := lt_of_lt_of_le zero_lt_one (scale_one _)
    obtain ⟨hv2,his,hds⟩ := (mem_filter.mp hij).2
    have ha : ∑ a ∈ S, G q m k a ≤ (128*(q:ℝ)^2*(V:ℝ)^2*Y)^s := by
      refine first_mass hb (scale_one ij.2) hds hv2 (filter_subset _ _) ?_
      intro a ha
      have hs : firstClass (↑(q^k : ℕ)) V Y (scale ij.2) a := (mem_filter.mp ha).2
      rwa [Nat.cast_pow] at hs
    let L := 32*(q:ℝ)^2 * (q:ℝ)^k * (V:ℝ)^2 / Y
    calc
      _ ≤ ∑ a ∈ S, G q m k a * ((J.card:ℝ)*L^s) := by
        apply sum_le_sum
        intro a ha'
        exact mul_le_mul_of_nonneg_left (lineMass_le hb hX his (mem_filter.mp ha').2.1)
          (G_nonneg _ _ _ _)
      _ ≤ (128*(q:ℝ)^2*(V:ℝ)^2*Y)^s * ((J.card:ℝ)*L^s) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ha (by unfold L; positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.mul_rpow (by positivity) (by unfold L; positivity)]
        have he : 128*(q:ℝ)^2*(V:ℝ)^2*Y*L = 4096*(q:ℝ)^4 * (q:ℝ)^k * (V:ℝ)^4 := by
          unfold L
          field_simp
          ring
        rw [he]
  calc
    _ ≤ (B.card:ℝ) * ((J.card:ℝ)*M) := cover_weight (range X) B P
      (fun a => G q m k a * lineMass q m k V a)
      (fun a => mul_nonneg (G_nonneg _ _ _ _) (lineMass_nonneg _ _ _ _ _)) _ hcov hh
    _ ≤ (J.card:ℝ)^2 * ((J.card:ℝ)*M) :=
      mul_le_mul_of_nonneg_right hB (by unfold M; positivity)
    _ = _ := by change _ = (J.card:ℝ)^3 * M; ring

def plane (X V a b : ℕ) : Prop :=
  ∃ u v z r : ℤ,
    |u| ≤ (V:ℤ) ∧ |v| ≤ (V:ℤ) ∧ |z| ≤ (V:ℤ) ∧ |r| ≤ (V:ℤ) ∧
    (u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0 ∨ r ≠ 0) ∧
    u * (a:ℤ) + v * (b:ℤ) + z * (X:ℤ) + r = 0

lemma plane_orient {X V a b : ℕ} (hv : V < X) (hp : plane X V a b) :
    onLine X V a b ∨ onLine X V b a := by
  obtain ⟨u,v,z,r,hu,hv',_,hr,hn,he⟩ := hp
  have hle : |(u:ℝ)*a + v*b + z*X| ≤ (V:ℝ) := by
    have h : |u*(a:ℤ) + v*(b:ℤ) + z*(X:ℤ)| ≤ (V:ℤ) := by
      rw [show u*(a:ℤ) + v*(b:ℤ) + z*(X:ℤ) = -r by linarith, abs_neg]
      exact hr
    exact_mod_cast h
  have hu0 : |(u:ℝ)| ≤ V := by exact_mod_cast hu
  have hv0 : |(v:ℝ)| ≤ V := by exact_mod_cast hv'
  by_cases h1 : v ≠ 0
  · exact Or.inl ⟨u,v,z,h1,hu0,hv0,hle⟩
  by_cases h2 : u ≠ 0
  · rw [add_comm ((u:ℝ)*a)] at hle
    exact Or.inr ⟨v,u,z,h2,hv0,hu0,hle⟩
  push Not at h1 h2
  subst u v
  simp only [Int.cast_zero, zero_mul, zero_add] at hle
  have hlt : (V : ℝ) < X := by exact_mod_cast hv
  rcases int_separation z X (by positivity) with hz | hz
  · have hX : (0:ℝ) < X := lt_of_le_of_lt (by positivity) hlt
    have hz' : z = 0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_right hX.ne'
    subst z
    simp at he
    simp [he] at hn
  · linarith

open Classical in
def planeSet (X V : ℕ) :=
  ((range X) ×ˢ (range X)).filter (fun p => plane X V p.1 p.2)

lemma plane_majorant {q m k V : ℕ} (hv : V < q^k) :
    ∑ p ∈ planeSet (q^k) V, G q m k p.1 * G q m k p.2 ≤
      2 * orientSum q m k V := by
  classical
  let X := q^k
  let w := fun a b => if onLine X V a b then G q m k a * G q m k b else 0
  have hw (a b : ℕ) : 0 ≤ w a b := ite_nonneg (mul_nonneg (G_nonneg _ _ _ _) (G_nonneg _ _ _ _)) le_rfl
  have hsum : (∑ a ∈ range X, ∑ b ∈ range X, w a b) = orientSum q m k V := by
    simp only [orientSum, lineMass, sum_filter, mul_sum, mul_ite, mul_zero, w,X]
  unfold planeSet
  rw [sum_filter, sum_product]
  calc
    _ ≤ ∑ a ∈ range X, ∑ b ∈ range X, (w a b + w b a) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      dsimp only
      split
      next hp =>
        rcases plane_orient hv hp with h|h
        · exact le_add_of_le_of_nonneg (le_of_eq (ite_eq_left h).symm) (hw b a)
        · rw [mul_comm]
          exact le_add_of_nonneg_of_le (hw a b) (le_of_eq (ite_eq_left h).symm)
      next => exact add_nonneg (hw _ _) (hw _ _)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hsum, sum_comm, hsum, two_mul]

-- Weighted low-height plane incidences. This uses the digit distribution
-- at two separated scales and no high moment bound.
theorem plane_weighted {q m k V : ℕ} {s : ℝ} (hb : MassBound q m s)
    (hm : 0 < m) (hmq : m ≤ q) (hv : 1 ≤ V) (hvx : 2 * V^2 ≤ q^k) :
    ∑ p ∈ planeSet (q^k) V,
      F q m k ((p.1:ℝ)/(q:ℝ)^k) * F q m k ((p.2:ℝ)/(q:ℝ)^k) ≤
      2 * (((dyads (q^k)).card : ℝ)^3 * (4096*(q:ℝ)^4 * (q:ℝ)^k * (V:ℝ)^4)^s) := by
  classical
  have hq := lt_trans Nat.zero_lt_one hb.base
  have hlt : V < q^k := lt_of_lt_of_le (by nlinarith : V < 2*V^2) hvx
  apply le_trans _ ((plane_majorant (q:=q) (m:=m) (k:=k) hlt).trans
    (mul_le_mul_of_nonneg_left (orient_le hb hv hvx) (by norm_num)))
  apply sum_le_sum
  intro p hp
  obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mul_le_mul (F_grid_le_G hq hm hmq k _ (mem_range.mp ha))
    (F_grid_le_G hq hm hmq k _ (mem_range.mp hb')) (F_nonneg _ _ _ _) (G_nonneg _ _ _ _)

lemma plane_exponents {X V : ℝ} (hX : 0 < X) (hv : 0 < V) (hv4 : V^4 ≤ X) :
    (X * V^4)^((36:ℝ)/125) ≤ X^((163:ℝ)/500) * V := by
  have he : (V^4)^((1:ℝ)/4) = V := by
    rw [← Real.rpow_natCast_mul hv.le]
    norm_num
  rw [Real.mul_rpow hX.le (by positivity), show (36:ℝ)/125 = 19/500 + 1/4 by norm_num,
    Real.rpow_add (by positivity : 0 < V^4), he]
  calc
    _ ≤ X^((19:ℝ)/500+1/4) * (X^((19:ℝ)/500) * V) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hv4 (by norm_num)) hv.le)
        (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hX]; norm_num

lemma dyad_absorption (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ X : ℕ in atTop, c * ((dyads X).card : ℝ)^3 ≤ (X:ℝ)^((1:ℝ)/250) := by
  have ha : ∀ᶠ X : ℕ in atTop, Real.log (X:ℝ) ≤ (X:ℝ)^((1:ℝ)/1000) := by
    refine (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (p:=fun x : ℝ => Real.log x ≤ x^((1:ℝ)/1000)) ?_
    filter_upwards [(isLittleO_log_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).bound
      (show (0:ℝ)<1 by norm_num),eventually_ge_atTop (0:ℝ)] with x h hx
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x ^ ((1:ℝ)/1000)), Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/1000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ha,ht.eventually (eventually_ge_atTop (27*c)),
    eventually_ge_atTop (4:ℕ)] with X h1 h2 h4
  have hx : 0 < X := by omega
  have hl : Real.log 2 * ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 X))
      (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast Nat.pow_log_le_self 2 hx.ne')
    rw [Real.log_pow, mul_comm] at h
    exact h
  have hl1 : 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (X:ℝ) from Real.exp_one_lt_three.le.trans
        (by exact_mod_cast (by omega : 3 ≤ X)))
    rwa [Real.log_exp] at h
  have hb : ((dyads X).card:ℝ) ≤ 3*(X:ℝ)^((1:ℝ)/1000) := by
    simp only [dyads, card_range, Nat.cast_add, Nat.cast_one]
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]
  calc
    _ ≤ c * (3*(X:ℝ)^((1:ℝ)/1000))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) hc
    _ = 27*c*((X:ℝ)^((1:ℝ)/1000))^3 := by ring
    _ ≤ (X:ℝ)^((1:ℝ)/1000) * ((X:ℝ)^((1:ℝ)/1000))^3 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (X:ℝ)^((1:ℝ)/250) := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (by positivity)]
      norm_num

theorem plane_power {q m : ℕ} (hb : MassBound q m (36/125))
    (hm : 0 < m) (hmq : m ≤ q) :
    ∀ᶠ k : ℕ in atTop, ∀ V : ℕ, 1 ≤ V → V^4 ≤ q^k →
      (∑ p ∈ planeSet (q^k) V,
        F q m k ((p.1:ℝ)/(q:ℝ)^k) * F q m k ((p.2:ℝ)/(q:ℝ)^k)) ≤
          ((q:ℝ)^k)^((33:ℝ)/100) * (V:ℝ) := by
  let C := (4096*(q:ℝ)^4)^((36:ℝ)/125)
  have hC : 0 ≤ C := by unfold C; positivity
  have hq := hb.base
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  filter_upwards [ht.eventually (dyad_absorption (2*C) (by positivity)),
    ht.eventually (eventually_ge_atTop (4:ℕ))] with k hk hx
  intro V hv hv4
  have hV : 2 * V^2 ≤ q^k := by
    rcases eq_or_ne V 1 with he|he
    · subst V; norm_num; omega
    · have h : 2 ≤ V^2 := by nlinarith [show 2 ≤ V by omega]
      exact le_trans (by nlinarith [Nat.mul_le_mul_right (V^2) h] : 2 * V^2 ≤ V^4) hv4
  have hpos : 0 < (q:ℝ)^k := by positivity
  have hv' : (V:ℝ)^4 ≤ (q:ℝ)^k := by exact_mod_cast hv4
  have h1 : 2*C * ((dyads (q^k)).card:ℝ)^3 ≤ ((q:ℝ)^k)^((1:ℝ)/250) := by
    simpa only [Nat.cast_pow] using hk
  apply (plane_weighted hb hm hmq hv hV).trans
  calc
    _ = (2*C * ((dyads (q^k)).card:ℝ)^3) * ((q:ℝ)^k * (V:ℝ)^4)^((36:ℝ)/125) := by
      rw [mul_assoc (4096 * (q:ℝ)^4), Real.mul_rpow (by positivity : 0 ≤ 4096*(q:ℝ)^4) (by positivity)]
      unfold C
      ring
    _ ≤ ((q:ℝ)^k)^((1:ℝ)/250) * (((q:ℝ)^k)^((163:ℝ)/500) * (V:ℝ)) :=
      mul_le_mul h1 (plane_exponents hpos (by positivity) hv') (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hpos]; norm_num

theorem at_large_bases :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
    ∀ᶠ k : ℕ in atTop, ∀ V : ℕ, 1 ≤ V → V^4 ≤ q^k →
      (∑ p ∈ planeSet (q^k) V,
        F q m k ((p.1:ℝ)/(q:ℝ)^k) * F q m k ((p.2:ℝ)/(q:ℝ)^k)) ≤
          ((q:ℝ)^k)^((33:ℝ)/100) * (V:ℝ) := by
  have he : (0:ℝ) < 1/2000 := by norm_num
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_loss he)
  refine ⟨max T 16,le_max_right _ _,?_⟩
  intro q m hq hm hmq
  have hq1 : 1 < q := by omega
  have hb := massBound_of_scale hq1 he hm (hT q (by omega))
  rw [show (23:ℝ)/80 + 1/2000 = 36/125 by norm_num] at hb
  have hp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.ceil_le.mp hm)
  exact plane_power hb (by exact_mod_cast hp) hmq

end
end LargeBaseDigits

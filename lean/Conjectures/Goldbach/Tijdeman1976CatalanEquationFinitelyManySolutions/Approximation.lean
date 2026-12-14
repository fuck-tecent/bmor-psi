import Mathlib

namespace TijdemanApproximation

theorem scaled_power_gap {w z k : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z)
    (hk : 0 ≤ k) (hstep : k * (z - w) ≤ z) (n : ℕ) :
    k * (z ^ n - w ^ n) ≤ n * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (hw.trans hwz)
    have h₂ := mul_le_mul_of_nonneg_right hstep (pow_nonneg hw n)
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hwz n) (hw.trans hwz)
    push_cast
    rw [pow_succ, pow_succ]
    linarith only [h₁, h₂, h₃]

theorem powered_error {p q x y a b A B : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hX : x = A * a ^ q + 1) (hY : y + 1 = B * b ^ p)
    (hEq : x ^ p = y ^ q + 1) :
    let D := p * q
    let U : ℝ := (A : ℝ) ^ p * (a : ℝ) ^ D
    let V : ℝ := (B : ℝ) ^ q * (b : ℝ) ^ D
    U < V ∧ (b : ℝ) ^ 3 * (V - U) ≤ (p + q : ℕ) * V := by
  have hbpow : 1 ≤ b ^ p := Nat.one_le_pow p b hb
  have hby : b ^ p ≤ y := by nlinarith only [hY, Nat.mul_le_mul_right (b ^ p) hB, hbpow]
  have hbx : b ^ q ≤ x := by
    have he : (b ^ q) ^ p ≤ x ^ p := by
      rw [← pow_mul, Nat.mul_comm q p, pow_mul, hEq]
      exact (Nat.pow_le_pow_left hby q).trans (Nat.le_succ _)
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by omega : p ≠ 0)).not_ge he)
  have hxy : x ^ p ≤ (y+1) ^ q := by
    have ht := Nat.pow_lt_pow_left (Nat.lt_succ_self y) (by omega : q ≠ 0)
    rw [hEq]
    exact ht
  have hxU : A * a ^ q < x := by omega
  have hU : (A * a ^ q) ^ p < (y+1) ^ q :=
    (Nat.pow_lt_pow_left hxU (by omega)).trans_le hxy
  have hb3x : b ^ 3 ≤ x := (Nat.pow_le_pow_right hb hq).trans hbx
  have hb3y : b ^ 3 ≤ y + 1 := (Nat.pow_le_pow_right hb hp).trans (by omega)
  let X : ℝ := x
  let Y : ℝ := y
  let W : ℝ := A * (a : ℝ) ^ q
  have hWX : W + 1 = X := by dsimp [W, X]; exact_mod_cast hX.symm
  have hWY : Y + 1 = (B : ℝ) * (b : ℝ) ^ p := by dsimp [Y]; exact_mod_cast hY
  have hXE : X ^ p = Y ^ q + 1 := by dsimp [X,Y]; exact_mod_cast hEq
  have hXle : X ^ p ≤ (Y+1) ^ q := by dsimp [X,Y]; exact_mod_cast hxy
  have hbX : (b : ℝ) ^ 3 ≤ X := by dsimp [X]; exact_mod_cast hb3x
  have hbY : (b : ℝ) ^ 3 ≤ Y+1 := by dsimp [Y]; exact_mod_cast hb3y
  have gx := scaled_power_gap (w := W) (z := X) (k := (b : ℝ)^3)
    (by dsimp [W]; positivity) (by linarith) (by positivity)
    (by rwa [show X-W=1 by linarith, mul_one]) p
  have gy := scaled_power_gap (w := Y) (z := Y+1) (k := (b : ℝ)^3)
    (by dsimp [Y]; positivity) (by linarith) (by positivity) (by simpa using hbY) q
  have hWpow : W ^ p = (A : ℝ)^p * (a : ℝ)^(p*q) := by
    dsimp [W]; rw [mul_pow, ← pow_mul, Nat.mul_comm q p]
  have hYpow : (Y+1)^q = (B : ℝ)^q * (b : ℝ)^(p*q) := by
    rw [hWY, mul_pow, ← pow_mul]
  dsimp only
  rw [← hWpow, ← hYpow]
  constructor
  · dsimp [W,Y]; exact_mod_cast hU
  · push_cast
    have hpX := mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg (α := ℝ) p)
    rw [hXE] at gx
    nlinarith only [gx, gy, hpX, hXE, show (0 : ℝ) ≤ (b : ℝ)^3 by positivity]

theorem root_error {u v k C : ℝ} {n : ℕ} (hn : n ≠ 0) (hu : 0 ≤ u)
    (hv : 0 < v) (hk : 0 ≤ k) (huv : u^n < v^n)
    (h : k * (v^n - u^n) ≤ C * v^n) :
    u < v ∧ k * |v - u| ≤ C * v := by
  have huv' : u < v := lt_of_not_ge fun h' =>
    huv.not_ge (pow_le_pow_left₀ hv.le h' n)
  refine ⟨huv', ?_⟩
  rw [abs_of_pos (sub_pos.mpr huv')]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv'.le m) hu
  rw [pow_succ, pow_succ] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hv m)).mp
  have hgap : (v-u)*v^m ≤ v^m*v - u^m*u := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hgap hk
  linarith only [hscaled, h]

noncomputable def coefficientRoot (p q A B : ℕ) : ℝ :=
  ((B : ℝ)^q / (A : ℝ)^p) ^ (((p*q : ℕ) : ℝ)⁻¹)

theorem coefficientRoot_algebraic {p q A B : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) :
    IsAlgebraic ℚ (coefficientRoot p q A B) := by
  apply IsAlgebraic.of_pow (Nat.mul_pos hp hq)
  rw [coefficientRoot, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos hp hq).ne']
  simpa using (isAlgebraic_algebraMap (A := ℝ) ((B : ℚ)^q / (A : ℚ)^p))

theorem cubic_approximation {p q x y a b A B : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hX : x = A * a ^ q + 1) (hY : y + 1 = B * b ^ p)
    (hEq : x ^ p = y ^ q + 1) :
    let α := coefficientRoot p q A B
    (a : ℝ) / b < α ∧ (b : ℝ)^3 * |α - (a : ℝ)/b| ≤ (p + q : ℕ) * α := by
  let d := p*q
  let α := coefficientRoot p q A B
  let t := (a : ℝ)/(b : ℝ)
  let F := (A : ℝ)^p * (b : ℝ)^d
  have hd : d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hBr : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have hF : 0 < F := by dsimp [F]; positivity
  have hα : 0 < α := by dsimp [α, coefficientRoot]; positivity
  have hαpow : α^d = (B : ℝ)^q / (A : ℝ)^p :=
    Real.rpow_inv_natCast_pow (by positivity) hd
  have hv : F * α^d = (B : ℝ)^q * (b : ℝ)^d := by
    rw [hαpow]; dsimp [F]; field_simp
  have hu : F * t^d = (A : ℝ)^p * (a : ℝ)^d := by
    dsimp [t,F]; rw [div_pow]; field_simp
  obtain ⟨hlt, hle⟩ := powered_error hp hq ha hb hA hB hX hY hEq
  change (A : ℝ)^p * (a : ℝ)^d < (B : ℝ)^q * (b : ℝ)^d at hlt
  rw [← hu, ← hv] at hlt
  change (b : ℝ)^3 * ((B : ℝ)^q*(b : ℝ)^d - (A : ℝ)^p*(a : ℝ)^d) ≤
    (p+q : ℕ) * ((B : ℝ)^q*(b : ℝ)^d) at hle
  rw [← hu, ← hv] at hle
  apply root_error (u := t) (v := α) (k := (b : ℝ)^3) (C := (p+q : ℕ))
    hd (div_nonneg (Nat.cast_nonneg _) hbr.le) hα (by positivity)
    ((mul_lt_mul_iff_right₀ hF).mp hlt)
  apply (mul_le_mul_iff_right₀ hF).mp
  linarith only [hle]

end TijdemanApproximation

import Mathlib

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.AdditiveCertificates

open scoped BigOperators

/-! The coefficients are in the basis `1, ζ, θ, ζθ`, followed by powers of `π`.
The two quadratic relations and the quartic relation specify all the arithmetic
needed to check the certificates. -/

structure RadicalBasis (K : Type*) [Field K] where
  z : K
  theta : K
  pi : K
  z_sq : z ^ 2 = -z - 1
  theta_sq : theta ^ 2 = -theta - z
  pi_four : pi ^ 4 =
    2 * z + (-8 * z - 8) * pi + (8 - 4 * z) * pi ^ 2 + (4 + 6 * z) * pi ^ 3

structure ZetaCoeff where
  rational : ℤ
  zeta : ℤ

structure Coeff where
  lower : ZetaCoeff
  upper : ZetaCoeff

structure Expression where
  coeff0 : Coeff
  coeff1 : Coeff
  coeff2 : Coeff
  coeff3 : Coeff

namespace ZetaCoeff

private def add (a b : ZetaCoeff) : ZetaCoeff := ⟨a.rational + b.rational, a.zeta + b.zeta⟩

private def neg (a : ZetaCoeff) : ZetaCoeff := ⟨-a.rational, -a.zeta⟩

private def mul (a b : ZetaCoeff) : ZetaCoeff :=
  ⟨a.rational * b.rational - a.zeta * b.zeta,
    a.rational * b.zeta + a.zeta * b.rational - a.zeta * b.zeta⟩

def eval {K : Type*} [Field K] (z : K) (a : ZetaCoeff) : K :=
  (a.rational : K) + (a.zeta : K) * z

@[simp] private theorem eval_add {K : Type*} [Field K] {z : K} (a b : ZetaCoeff) :
    eval z (add a b) = eval z a + eval z b := by
  simp only [eval, add, Int.cast_add]
  ring

@[simp] private theorem eval_neg {K : Type*} [Field K] {z : K} (a : ZetaCoeff) :
    eval z (neg a) = -eval z a := by
  simp only [eval, neg, Int.cast_neg]
  ring

private theorem eval_mul {K : Type*} [Field K] {z : K} (hz : z ^ 2 = -z - 1)
    (a b : ZetaCoeff) : eval z (mul a b) = eval z a * eval z b := by
  simp only [eval, mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -(a.zeta : K) * (b.zeta : K) * hz

end ZetaCoeff

namespace Coeff

private def base (a b : ℤ) : Coeff := ⟨⟨a, b⟩, ⟨0, 0⟩⟩

private def zero : Coeff := base 0 0

private def add (a b : Coeff) : Coeff := ⟨a.lower.add b.lower, a.upper.add b.upper⟩

private def neg (a : Coeff) : Coeff := ⟨a.lower.neg, a.upper.neg⟩

private def mul (a b : Coeff) : Coeff :=
  let m := a.upper.mul b.upper
  ⟨(a.lower.mul b.lower).add ((⟨0, 1⟩ : ZetaCoeff).mul m).neg,
    ((a.lower.mul b.upper).add (a.upper.mul b.lower)).add m.neg⟩

def eval {K : Type*} [Field K] (R : RadicalBasis K) (a : Coeff) : K :=
  a.lower.eval R.z + a.upper.eval R.z * R.theta

@[simp] private theorem eval_base {K : Type*} [Field K] (R : RadicalBasis K) (a b : ℤ) :
    eval R (base a b) = (a : K) + (b : K) * R.z := by
  simp [eval, base, ZetaCoeff.eval]

@[simp] private theorem eval_zero {K : Type*} [Field K] (R : RadicalBasis K) :
    eval R zero = 0 := by simp [zero]

@[simp] private theorem eval_add {K : Type*} [Field K] (R : RadicalBasis K) (a b : Coeff) :
    eval R (add a b) = eval R a + eval R b := by
  simp only [eval, add, ZetaCoeff.eval_add]
  ring

@[simp] private theorem eval_neg {K : Type*} [Field K] (R : RadicalBasis K) (a : Coeff) :
    eval R (neg a) = -eval R a := by
  simp only [eval, neg, ZetaCoeff.eval_neg]
  ring

@[simp] private theorem eval_mul {K : Type*} [Field K] (R : RadicalBasis K) (a b : Coeff) :
    eval R (mul a b) = eval R a * eval R b := by
  simp only [eval, mul, ZetaCoeff.eval_mul R.z_sq, ZetaCoeff.eval_add, ZetaCoeff.eval_neg]
  have hz : (⟨0, 1⟩ : ZetaCoeff).eval R.z = R.z := by simp [ZetaCoeff.eval]
  rw [hz]
  linear_combination -(a.upper.eval R.z * b.upper.eval R.z) * R.theta_sq

def DvdAt (a : Coeff) (k : ℕ) : Prop :=
  (2 : ℤ) ^ k ∣ a.lower.rational ∧ (2 : ℤ) ^ k ∣ a.lower.zeta ∧
  (2 : ℤ) ^ k ∣ a.upper.rational ∧ (2 : ℤ) ^ k ∣ a.upper.zeta

instance (a : Coeff) (k : ℕ) : Decidable (a.DvdAt k) := by unfold DvdAt; infer_instance

private def scale (c : ℤ) (a : Coeff) : Coeff :=
  ⟨⟨c * a.lower.rational, c * a.lower.zeta⟩, ⟨c * a.upper.rational, c * a.upper.zeta⟩⟩

private theorem dvdAt_iff (a : Coeff) (k : ℕ) :
    a.DvdAt k ↔ ∃ b : Coeff, a = b.scale (2 ^ k) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := a
  constructor
  · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩
    exact ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, rfl⟩
  · rintro ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, h⟩
    rw [h]
    exact ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩, ⟨d', rfl⟩⟩

@[simp] private theorem eval_scale {K : Type*} [Field K] (R : RadicalBasis K) (a : Coeff)
    (c : ℤ) : eval R (a.scale c) = (c : K) * eval R a := by
  simp only [eval, scale, ZetaCoeff.eval, Int.cast_mul]
  ring

private theorem scale_scale (a : Coeff) (c d : ℤ) : (a.scale c).scale d = a.scale (d * c) := by
  simp only [scale, mul_assoc]

end Coeff

namespace Expression

private def constant (c : Coeff) : Expression := ⟨c, .zero, .zero, .zero⟩

private def ofInt (n : ℤ) : Expression := constant (.base n 0)

private def add (a b : Expression) : Expression :=
  ⟨a.coeff0.add b.coeff0, a.coeff1.add b.coeff1, a.coeff2.add b.coeff2, a.coeff3.add b.coeff3⟩

private def neg (a : Expression) : Expression :=
  ⟨a.coeff0.neg, a.coeff1.neg, a.coeff2.neg, a.coeff3.neg⟩

private def sub (a b : Expression) : Expression := a.add b.neg

private def scale (a : Expression) (b : Coeff) : Expression :=
  ⟨a.coeff0.mul b, a.coeff1.mul b, a.coeff2.mul b, a.coeff3.mul b⟩

private def piMul (a : Expression) : Expression :=
  ⟨a.coeff3.mul (.base 0 2), a.coeff0.add (a.coeff3.mul (.base (-8) (-8))),
    a.coeff1.add (a.coeff3.mul (.base 8 (-4))), a.coeff2.add (a.coeff3.mul (.base 4 6))⟩

private def mul (a b : Expression) : Expression :=
  (a.scale b.coeff0).add ((a.scale b.coeff1).add
    ((a.scale b.coeff2).add (a.scale b.coeff3).piMul).piMul).piMul

private def piPowMul (n : ℕ) (a : Expression) : Expression :=
  match n with
  | 0 => a
  | n + 1 => (piPowMul n a).piMul

def get (a : Expression) (i : Fin 4) : Coeff :=
  ![a.coeff0, a.coeff1, a.coeff2, a.coeff3] i

def eval {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression) : K :=
  a.coeff0.eval R + a.coeff1.eval R * R.pi + a.coeff2.eval R * R.pi ^ 2 +
    a.coeff3.eval R * R.pi ^ 3

private theorem eval_eq_sum {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression) :
    eval R a = ∑ i : Fin 4, (a.get i).eval R * R.pi ^ i.val := by
  simp [eval, get, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_succ, add_assoc]

@[simp] private theorem eval_ofInt {K : Type*} [Field K] (R : RadicalBasis K) (n : ℤ) :
    eval R (ofInt n) = (n : K) := by simp [ofInt, constant, eval]

@[simp] private theorem eval_add {K : Type*} [Field K] (R : RadicalBasis K) (a b : Expression) :
    eval R (a.add b) = eval R a + eval R b := by
  simp only [eval, add, Coeff.eval_add]
  ring

@[simp] private theorem eval_neg {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression) :
    eval R a.neg = -eval R a := by
  simp only [eval, neg, Coeff.eval_neg]
  ring

@[simp] private theorem eval_sub {K : Type*} [Field K] (R : RadicalBasis K) (a b : Expression) :
    eval R (a.sub b) = eval R a - eval R b := by simp [sub, sub_eq_add_neg]

@[simp] private theorem eval_scale {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression)
    (b : Coeff) : eval R (a.scale b) = eval R a * b.eval R := by
  simp only [eval, scale, Coeff.eval_mul]
  ring

@[simp] private theorem eval_piMul {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression) :
    eval R a.piMul = eval R a * R.pi := by
  simp only [eval, piMul, Coeff.eval_mul, Coeff.eval_add, Coeff.eval_base]
  push_cast
  linear_combination -(a.coeff3.eval R) * R.pi_four

@[simp] private theorem eval_mul {K : Type*} [Field K] (R : RadicalBasis K) (a b : Expression) :
    eval R (a.mul b) = eval R a * eval R b := by
  simp only [mul, eval_add, eval_scale, eval_piMul]
  generalize e : eval R a = x
  unfold eval
  ring

@[simp] private theorem eval_piPowMul {K : Type*} [Field K] (R : RadicalBasis K) (a : Expression)
    (n : ℕ) : eval R (a.piPowMul n) = eval R a * R.pi ^ n := by
  induction n with
  | zero => simp [piPowMul]
  | succ n ih => simp [piPowMul, ih, pow_succ, mul_assoc]

def DvdAt (a : Expression) (n : ℕ) : Prop :=
  ∀ i : Fin 4, (a.get i).DvdAt ((n + 3 - i.val) / 4)

instance (a : Expression) (n : ℕ) : Decidable (a.DvdAt n) := by unfold DvdAt; infer_instance

private def termIndex (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def ExactAt (a : Expression) (n : ℕ) : Prop :=
  (a.get (termIndex n)).DvdAt (n / 4) ∧ ¬(a.get (termIndex n)).DvdAt (n / 4 + 1) ∧
    ∀ i : Fin 4, i ≠ termIndex n → (a.get i).DvdAt ((n + 4 - i.val) / 4)

instance (a : Expression) (n : ℕ) : Decidable (a.ExactAt n) := by unfold ExactAt; infer_instance

end Expression

private def binaryCoeff (n : ℕ) : Coeff :=
  ⟨⟨(n / 8 % 2 : ℕ), (n / 4 % 2 : ℕ)⟩, ⟨(n / 2 % 2 : ℕ), (n % 2 : ℕ)⟩⟩

private theorem exists_binaryCoeff (a : Coeff) :
    ∃ i : Fin 16, (a.add (binaryCoeff i.val).neg).DvdAt 1 := by
  let x := a.lower.rational % 2
  let y := a.lower.zeta % 2
  let z := a.upper.rational % 2
  let w := a.upper.zeta % 2
  have bounds (n : ℤ) : 0 ≤ n % 2 ∧ n % 2 < 2 :=
    ⟨Int.emod_nonneg n (by decide), Int.emod_lt_of_pos n (by decide)⟩
  have hx : 0 ≤ x ∧ x < 2 := bounds _
  have hy : 0 ≤ y ∧ y < 2 := bounds _
  have hz : 0 ≤ z ∧ z < 2 := bounds _
  have hw : 0 ≤ w ∧ w < 2 := bounds _
  let i : Fin 16 := ⟨8 * x.toNat + 4 * y.toNat + 2 * z.toNat + w.toNat, by omega⟩
  have hx' : ((i.val / 8 % 2 : ℕ) : ℤ) = x := by dsimp [i]; omega
  have hy' : ((i.val / 4 % 2 : ℕ) : ℤ) = y := by dsimp [i]; omega
  have hz' : ((i.val / 2 % 2 : ℕ) : ℤ) = z := by dsimp [i]; omega
  have hw' : ((i.val % 2 : ℕ) : ℤ) = w := by dsimp [i]; omega
  refine ⟨i, ?_⟩
  simp only [Coeff.DvdAt, binaryCoeff, Coeff.add, Coeff.neg, ZetaCoeff.add, ZetaCoeff.neg,
    hx', hy', hz', hw', pow_one]
  dsimp [x, y, z, w]
  exact ⟨⟨a.lower.rational / 2, by omega⟩, ⟨a.lower.zeta / 2, by omega⟩,
    ⟨a.upper.rational / 2, by omega⟩, ⟨a.upper.zeta / 2, by omega⟩⟩

private theorem exists_binaryInverse (i : Fin 16) (hi : i ≠ 0) :
    ∃ j : Fin 16, (((binaryCoeff i.val).mul (binaryCoeff j.val)).add (.base (-1) 0)).DvdAt 1 := by
  fin_cases i <;> first | exact (hi rfl).elim | decide

section Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation conditions on the radical basis. -/
structure Values (v : Valuation K Γ₀) (R : RadicalBasis K) : Prop where
  pi_pos : 0 < v R.pi
  pi_lt_one : v R.pi < 1
  two : v (2 : K) = v R.pi ^ 4
  z_le_one : v R.z ≤ 1
  theta_le_one : v R.theta ≤ 1

private theorem valuation_int_le_one (v : Valuation K Γ₀) (m : ℤ) : v (m : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases m with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

variable {v : Valuation K Γ₀} {R : RadicalBasis K}

private theorem quadratic_root_le_one {x y : K} (hy : v y ≤ 1) (he : x ^ 2 = -x - y) :
    v x ≤ 1 := by
  by_contra! hx
  have hsq : v x < v x ^ 2 := by
    simpa only [pow_one] using pow_lt_pow_right₀ hx (by decide : 1 < 2)
  have hb : v x ^ 2 ≤ v x := by
    rw [← map_pow, he]
    exact v.map_sub_le (by rw [v.map_neg]) (hy.trans hx.le)
  exact hsq.not_ge hb

/-- Every realization of the radical basis at a place above `2` has the required values. -/
theorem Values.of_two [CharZero K] (h2 : v (2 : K) < 1) : Values v R := by
  have hz₁ : v R.z ≤ 1 := quadratic_root_le_one v.map_one.le R.z_sq
  have ht : v R.theta ≤ 1 := quadratic_root_le_one hz₁ R.theta_sq
  have hz : v R.z = 1 := by
    by_contra! h
    have hlt := lt_of_le_of_ne hz₁ h
    have hsq : v (R.z ^ 2) < 1 := by
      rw [map_pow]
      simpa only [one_pow] using pow_lt_pow_left₀ hlt zero_le (by decide : 2 ≠ 0)
    have hs := v.map_add_lt hsq hlt
    rw [show R.z ^ 2 + R.z = -1 by linear_combination R.z_sq, v.map_neg, map_one] at hs
    exact (lt_irrefl _ hs)
  let b := (-4 : K) * R.z + (-4)
  let c := (-2 : K) * R.z + 4
  let d := (3 : K) * R.z + 2
  have hbase (m n : ℤ) : v ((m : K) * R.z + (n : K)) ≤ 1 := by
    apply v.map_add_le _ (valuation_int_le_one v n)
    rw [map_mul, hz, mul_one]
    exact valuation_int_le_one v m
  have hb : v b ≤ 1 := by simpa [b] using hbase (-4) (-4)
  have hc : v c ≤ 1 := by simpa [c] using hbase (-2) 4
  have hd : v d ≤ 1 := by simpa [d] using hbase 3 2
  have hf : R.pi ^ 4 = 2 * (R.z + b * R.pi + c * R.pi ^ 2 + d * R.pi ^ 3) := by
    dsimp [b, c, d]
    linear_combination R.pi_four
  have hmul {u : K} (hu : v u ≤ 1) (n : ℕ) : v (u * R.pi ^ n) ≤ v R.pi ^ n := by
    rw [map_mul, map_pow]
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ v R.pi ^ n from zero_le)
    simpa only [one_mul] using h
  have hπ₁ : v R.pi < 1 := by
    by_contra! hπ
    have hb₁ : v (b * R.pi) ≤ v R.pi ^ 1 := by
      simpa only [pow_one] using hmul hb 1
    have ht₁ : v (b * R.pi) ≤ v R.pi ^ 3 := by
      exact hb₁.trans (pow_le_pow_right₀ hπ (by decide : 1 ≤ 3))
    have ht₂ := (hmul hc 2).trans (pow_le_pow_right₀ hπ (by decide : 2 ≤ 3))
    have hz' : v R.z ≤ v R.pi ^ 3 := by
      rw [hz]
      simpa only [pow_zero] using (pow_le_pow_right₀ hπ (by decide : 0 ≤ 3))
    have hr := v.map_add_le (v.map_add_le (v.map_add_le hz' ht₁) ht₂) (hmul hd 3)
    have he : v R.pi ^ 4 ≤ v (2 : K) * v R.pi ^ 3 := by
      rw [← map_pow, hf, map_mul]
      gcongr
    have hlt := mul_lt_mul_of_pos_right (h2.trans_le hπ)
      (pow_pos (zero_lt_one.trans_le hπ) 3)
    rw [← pow_succ'] at hlt
    exact hlt.not_ge he
  have hterm {u : K} (hu : v u ≤ 1) {n : ℕ} (hn : n ≠ 0) : v (u * R.pi ^ n) < 1 :=
    (hmul hu n).trans_lt (by
      simpa only [one_pow] using pow_lt_pow_left₀ hπ₁ zero_le hn)
  have hright : v (R.z + b * R.pi + c * R.pi ^ 2 + d * R.pi ^ 3) = 1 := by
    have hl := hterm hb (by decide : 1 ≠ 0)
    rw [pow_one] at hl
    have hb' := (v.map_add_eq_of_lt_left (hl.trans_eq hz.symm)).trans hz
    have hc' := (v.map_add_eq_of_lt_left ((hterm hc (by decide : 2 ≠ 0)).trans_eq hb'.symm)).trans hb'
    exact (v.map_add_eq_of_lt_left ((hterm hd (by decide : 3 ≠ 0)).trans_eq hc'.symm)).trans hc'
  have hπ₂ : v R.pi ^ 4 = v (2 : K) := by
    rw [← map_pow, hf, map_mul, hright, mul_one]
  have hπ₀ : 0 < v R.pi := by
    by_contra! hn
    rw [le_antisymm hn zero_le, zero_pow (by decide)] at hπ₂
    exact ((map_ne_zero v).mpr (by norm_num)) hπ₂.symm
  exact ⟨hπ₀, hπ₁, hπ₂.symm, hz₁, ht⟩

private theorem Values.coeff_le_one (hv : Values v R) (c : Coeff) : v (c.eval R) ≤ 1 := by
  have hmul {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
    rw [map_mul, ← one_mul (1 : Γ₀)]
    gcongr
  have hz (a : ZetaCoeff) : v (a.eval R.z) ≤ 1 :=
    v.map_add_le (valuation_int_le_one v a.rational)
      (hmul (valuation_int_le_one v a.zeta) hv.z_le_one)
  exact v.map_add_le (hz c.lower) (hmul (hz c.upper) hv.theta_le_one)

private theorem Values.coeff_le (hv : Values v R) {c : Coeff} {k : ℕ} (h : c.DvdAt k) :
    v (c.eval R) ≤ v R.pi ^ (4 * k) := by
  obtain ⟨b, rfl⟩ := (Coeff.dvdAt_iff c k).mp h
  rw [Coeff.eval_scale, map_mul, Int.cast_pow, Int.cast_ofNat, map_pow, hv.two, ← pow_mul]
  calc
    _ ≤ v R.pi ^ (4 * k) * 1 := by gcongr; exact hv.coeff_le_one b
    _ = _ := mul_one _

private theorem Values.basis_unit (hv : Values v R) (c : Coeff) (hc : ¬c.DvdAt 1) :
    v (c.eval R) = 1 := by
  obtain ⟨i, hi⟩ := exists_binaryCoeff c
  have hi₀ : i ≠ 0 := by
    intro hh
    subst i
    apply hc
    simpa [binaryCoeff, Coeff.add, Coeff.neg, ZetaCoeff.add, ZetaCoeff.neg, Coeff.DvdAt] using hi
  obtain ⟨j, hj⟩ := exists_binaryInverse i hi₀
  let a := binaryCoeff i.val
  let b := binaryCoeff j.val
  have hπ : v R.pi ^ 4 < 1 := by
    simpa only [pow_zero] using
      (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (by decide : 0 < 4))
  have hdiff : v (a.eval R * b.eval R - 1) < 1 := by
    have h := (hv.coeff_le hj).trans_lt (by simpa only [mul_one] using hπ)
    simpa only [a, b, Coeff.eval_add, Coeff.eval_mul, Coeff.eval_base, Int.cast_neg, Int.cast_one,
      Int.cast_zero, zero_mul, add_zero, sub_eq_add_neg] using h
  have hprod : v (a.eval R * b.eval R) = 1 := by
    rw [← sub_add_cancel (a.eval R * b.eval R) (1 : K)]
    exact (v.map_add_eq_of_lt_right (hdiff.trans_eq v.map_one.symm)).trans v.map_one
  have ha : v (a.eval R) = 1 := by
    apply le_antisymm (hv.coeff_le_one a)
    calc
      1 = v (a.eval R) * v (b.eval R) := by rw [← map_mul, hprod]
      _ ≤ v (a.eval R) * 1 := by gcongr; exact hv.coeff_le_one b
      _ = _ := mul_one _
  have hclose : v (c.eval R - a.eval R) < 1 := by
    have h := (hv.coeff_le hi).trans_lt (by simpa only [mul_one] using hπ)
    simpa only [a, Coeff.eval_add, Coeff.eval_neg, sub_eq_add_neg] using h
  rw [← sub_add_cancel (c.eval R) (a.eval R)]
  exact (v.map_add_eq_of_lt_right (hclose.trans_eq ha.symm)).trans ha

private theorem Values.coeff_eq (hv : Values v R) {c : Coeff} {k : ℕ}
    (h : c.DvdAt k) (hn : ¬c.DvdAt (k + 1)) : v (c.eval R) = v R.pi ^ (4 * k) := by
  obtain ⟨b, rfl⟩ := (Coeff.dvdAt_iff c k).mp h
  have hb : ¬b.DvdAt 1 := by
    intro hb
    obtain ⟨d, rfl⟩ := (Coeff.dvdAt_iff b 1).mp hb
    apply hn
    refine (Coeff.dvdAt_iff _ _).mpr ⟨d, ?_⟩
    simp only [Coeff.scale_scale, pow_succ, pow_zero, one_mul]
  rw [Coeff.eval_scale, map_mul, Int.cast_pow, Int.cast_ofNat, map_pow, hv.two, ← pow_mul,
    hv.basis_unit b hb, mul_one]

private theorem Values.term_le (hv : Values v R) {a : Expression} {i : Fin 4} {n : ℕ}
    (h : (a.get i).DvdAt ((n + 3 - i.val) / 4)) :
    v ((a.get i).eval R * R.pi ^ i.val) ≤ v R.pi ^ n := by
  rw [map_mul, map_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (hv.coeff_le h) zero_le)
  rw [← pow_add]
  have hn : n ≤ 4 * ((n + 3 - i.val) / 4) + i.val := by omega
  rcases hn.eq_or_lt with he | hl
  · exact le_of_eq (congrArg (fun k : ℕ => v R.pi ^ k) he.symm)
  · exact (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one hl).le

theorem Values.expression_le (hv : Values v R) {a : Expression} {n : ℕ} (h : a.DvdAt n) :
    v (a.eval R) ≤ v R.pi ^ n := by
  rw [Expression.eval_eq_sum]
  exact v.map_sum_le fun i _ => hv.term_le (h i)

theorem Values.expression_eq (hv : Values v R) {a : Expression} {n : ℕ} (h : a.ExactAt n) :
    v (a.eval R) = v R.pi ^ n := by
  let j := Expression.termIndex n
  have hj : v ((a.get j).eval R * R.pi ^ j.val) = v R.pi ^ n := by
    rw [map_mul, hv.coeff_eq h.1 h.2.1, map_pow, ← pow_add]
    have he : 4 * (n / 4) + j.val = n := by dsimp [j, Expression.termIndex]; omega
    rw [he]
  rw [Expression.eval_eq_sum, ← hj]
  apply v.map_sum_eq_of_lt (Finset.mem_univ j)
  intro i hi
  have hi' : i ≠ j := by simpa using (Finset.mem_sdiff.mp hi).2
  rw [hj]
  exact (hv.term_le (n := n + 1) (h.2.2 i hi')).trans_lt
    (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (Nat.lt_succ_self n))

end Valuation

/-! Each approximation is recorded by its four coefficients in powers of `π`.
Each decimal block stores four integers in order `1, ζ, θ, ζθ`. Square witnesses
use four hexadecimal digits, each storing one bit for the same four elements. -/

private def decimalCoeff (n : ℕ) : Coeff :=
  ⟨⟨(n / 1000 : ℕ), (n / 100 % 10 : ℕ)⟩, ⟨(n / 10 % 10 : ℕ), (n % 10 : ℕ)⟩⟩

private def approximation (a b c d : ℕ) : Expression :=
  ⟨decimalCoeff a, decimalCoeff b, decimalCoeff c, decimalCoeff d⟩

private def hexWitness (n : ℕ) : Expression :=
  ⟨binaryCoeff (n / 4096), binaryCoeff (n / 256 % 16),
    binaryCoeff (n / 16 % 16), binaryCoeff (n % 16)⟩

def parameters : Fin 13 → ℤ × ℤ :=
  ![(0, 1), (0, 3), (0, 5), (0, 7), (2, 1), (2, 3), (2, 5), (2, 7),
    (1, 2), (1, 6), (-3, -1), (-3, -2), (-270, -63)]

def approximateRoot : Fin 13 → Expression :=
  ![approximation 3400 4000 700 0, approximation 7200 6200 6200 3000,
    approximation 7200 4000 2500 0, approximation 3400 2200 2200 3600,
    approximation 3624 0 4302 6204, approximation 3420 2644 200 7020,
    approximation 3420 0 2546 2604, approximation 3624 6644 200 7224,
    approximation 6620 6244 4100 20, approximation 0 6600 4100 2400,
    approximation 7400 6200 200 0, approximation 0 6600 4500 6400,
    approximation 3624 0 4302 6204]

def approximateRootLevel : Fin 13 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0]

def quarticLevel (j : Fin 13) : ℕ := if j = 10 then 30 else 24

/-- In order, the two reference classes and their respective twists by `2`. -/
def referenceRoot : Fin 4 → Expression :=
  ![approximateRoot 0, approximateRoot 12,
    (Expression.ofInt 2).mul (approximateRoot 0), (Expression.ofInt 2).mul (approximateRoot 12)]

def referenceRootLevel : Fin 4 → ℕ := ![0, 0, 4, 4]

theorem referenceRoot_eval_twice_zero {K : Type*} [Field K] (B : RadicalBasis K) :
    (referenceRoot 2).eval B = 2 * (referenceRoot 0).eval B := by
  simp [referenceRoot]

theorem referenceRoot_eval_twice_one {K : Type*} [Field K] (B : RadicalBasis K) :
    (referenceRoot 3).eval B = 2 * (referenceRoot 1).eval B := by
  simp [referenceRoot]

def comparisonClass : Fin 13 → Fin 4 := ![0, 2, 0, 2, 1, 3, 1, 3, 3, 2, 0, 2, 1]

def positiveWitness : Fin 13 → Expression :=
  ![hexWitness 0x8000, hexWitness 0xc440, hexWitness 0x8084, hexWitness 0xc48c,
    hexWitness 0x8000, hexWitness 0xc44c, hexWitness 0x8084, hexWitness 0xc480,
    hexWitness 0x42c0, hexWitness 0x4808, hexWitness 0x8c40, hexWitness 0x4808,
    hexWitness 0x8000]

def negativePair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def negativeWitness : Fin 6 → Expression :=
  ![hexWitness 0x8012, hexWitness 0xc000, hexWitness 0xc000,
    hexWitness 0xc000, hexWitness 0xc000, hexWitness 0x8012]

def negativeDefect : Fin 6 → ℕ := ![7, 3, 3, 3, 3, 7]

theorem negative_pair_covers (i j : Fin 4) (h : i < j) : ∃ k, negativePair k = (i, j) := by
  fin_cases i <;> fin_cases j <;> first | exact (False.elim ((by decide : ¬ _ ) h)) | decide

private def quarticExpression (a b : ℤ) (x : Expression) : Expression :=
  let square := x.mul x
  (((square.mul square).add ((Expression.ofInt (6 * b)).mul square)).sub
    ((Expression.ofInt (8 * a)).mul x)).sub (Expression.ofInt (3 * b ^ 2))

private theorem eval_quarticExpression {K : Type*} [Field K] (R : RadicalBasis K)
    (a b : ℤ) (x : Expression) :
    (quarticExpression a b x).eval R =
      (x.eval R) ^ 4 + 6 * (b : K) * (x.eval R) ^ 2 - 8 * (a : K) * x.eval R - 3 * (b : K) ^ 2 := by
  simp only [quarticExpression, Expression.eval_mul, Expression.eval_add, Expression.eval_sub,
    Expression.eval_ofInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private def squareDifference (x y w : Expression) (a b : ℕ) : Expression :=
  (x.piPowMul (b - a)).sub ((w.mul w).mul (y.piPowMul (a - b)))

private theorem eval_squareDifference {K : Type*} [Field K] (R : RadicalBasis K)
    (x y w : Expression) (a b : ℕ) :
    (squareDifference x y w a b).eval R =
      x.eval R * R.pi ^ (b - a) - (w.eval R) ^ 2 * (y.eval R * R.pi ^ (a - b)) := by
  simp only [squareDifference, Expression.eval_mul, Expression.eval_sub,
    Expression.eval_piPowMul, pow_two]

set_option maxHeartbeats 1600000 in
private theorem approximateRoot_exact (j : Fin 13) :
    (approximateRoot j).ExactAt (approximateRootLevel j) := by
  fin_cases j <;> decide

set_option maxHeartbeats 1600000 in
private theorem quarticExpression_dvd (j : Fin 13) :
    (quarticExpression (parameters j).1 (parameters j).2 (approximateRoot j)).DvdAt
      (quarticLevel j) := by
  fin_cases j <;> decide

private theorem referenceRoot_exact (j : Fin 4) :
    (referenceRoot j).ExactAt (referenceRootLevel j) := by
  fin_cases j <;> decide

set_option maxHeartbeats 1600000 in
private theorem positiveDifference_dvd (j : Fin 13) :
    let a := approximateRootLevel j
    let b := referenceRootLevel (comparisonClass j)
    (squareDifference (approximateRoot j) (referenceRoot (comparisonClass j))
      (positiveWitness j) a b).DvdAt (max a b + 8) := by
  fin_cases j <;> decide

set_option maxHeartbeats 1600000 in
private theorem negativeDifference_exact (j : Fin 6) :
    let a := referenceRootLevel (negativePair j).1
    let b := referenceRootLevel (negativePair j).2
    (squareDifference (referenceRoot (negativePair j).1) (referenceRoot (negativePair j).2)
      (negativeWitness j) a b).ExactAt (max a b + negativeDefect j) := by
  fin_cases j <;> decide

section Certificates

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} {R : RadicalBasis K}

theorem approximateRoot_valuation (hv : Values v R) (j : Fin 13) :
    v ((approximateRoot j).eval R) = v R.pi ^ approximateRootLevel j :=
  hv.expression_eq (approximateRoot_exact j)

theorem referenceRoot_valuation (hv : Values v R) (j : Fin 4) :
    v ((referenceRoot j).eval R) = v R.pi ^ referenceRootLevel j :=
  hv.expression_eq (referenceRoot_exact j)

theorem quartic_valuation (hv : Values v R) (j : Fin 13) :
    let a : K := ((parameters j).1 : ℤ)
    let b : K := ((parameters j).2 : ℤ)
    let x := (approximateRoot j).eval R
    v (x ^ 4 + 6 * b * x ^ 2 - 8 * a * x - 3 * b ^ 2) ≤ v R.pi ^ quarticLevel j := by
  simpa only [eval_quarticExpression] using hv.expression_le (quarticExpression_dvd j)

theorem positive_square_defect (hv : Values v R) (j : Fin 13) :
    let a := approximateRootLevel j
    let b := referenceRootLevel (comparisonClass j)
    let x := (approximateRoot j).eval R
    let y := (referenceRoot (comparisonClass j)).eval R
    let w := (positiveWitness j).eval R
    v (x * R.pi ^ (b - a) - w ^ 2 * (y * R.pi ^ (a - b))) ≤ v R.pi ^ (max a b + 8) := by
  simpa only [eval_squareDifference] using hv.expression_le (positiveDifference_dvd j)

theorem negative_square_defect (hv : Values v R) (j : Fin 6) :
    let a := referenceRootLevel (negativePair j).1
    let b := referenceRootLevel (negativePair j).2
    let x := (referenceRoot (negativePair j).1).eval R
    let y := (referenceRoot (negativePair j).2).eval R
    let w := (negativeWitness j).eval R
    v (x * R.pi ^ (b - a) - w ^ 2 * (y * R.pi ^ (a - b))) =
      v R.pi ^ (max a b + negativeDefect j) := by
  simpa only [eval_squareDifference] using hv.expression_eq (negativeDifference_exact j)

theorem odd_negative_defect (j : Fin 6) : Odd (negativeDefect j) ∧ negativeDefect j < 8 := by
  fin_cases j <;> norm_num [negativeDefect]

end Certificates

section SquareDefect

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} {R : RadicalBasis K}

/-- If a square is `1` modulo `4`, subtracting `1` from its square root gives an element
divisible by `2` in the valuation subring. -/
theorem half_sub_one_integral [CharZero K] {s : K}
    (h : v (s ^ 2 - 1) ≤ v (2 : K) ^ 2) : v ((s - 1) / 2) ≤ 1 := by
  by_contra! hlarge
  have h₂ : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  rw [v.map_div, lt_div_iff₀ h₂, one_mul] at hlarge
  have hs : v (s + 1) = v (s - 1) := by
    rw [show s + 1 = (s - 1) + 2 by ring]
    exact v.map_add_eq_of_lt_left hlarge
  rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, map_mul, hs, ← pow_two] at h
  exact (pow_lt_pow_left₀ hlarge zero_le (by decide : 2 ≠ 0)).not_ge h

theorem near_one_root_unit [CharZero K] {s : K} (hv : v (2 : K) < 1)
    (h : v (s ^ 2 - 1) ≤ v (2 : K) ^ 2) : v s = 1 := by
  have h₂ : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hs := half_sub_one_integral h
  rw [v.map_div, div_le_iff₀ h₂, one_mul] at hs
  have hlt := (hs.trans_lt hv).trans_eq v.map_one.symm
  simpa only [sub_add_cancel, map_one] using
    (v.map_add_eq_of_lt_right (x := s - 1) (y := (1 : K)) hlt)

/-- The two roots of a square congruent to `1` modulo `4` have different residues after
subtracting `1` and dividing by `2`. This detects which root an inertia automorphism fixes. -/
theorem fixes_near_one_root [CharZero K] (g : K ≃+* K)
    (hg : ∀ t : K, v t ≤ 1 → v (t - g t) < 1)
    (hv : v (2 : K) < 1) {s : K} (h : v (s ^ 2 - 1) ≤ v (2 : K) ^ 2)
    (hsq : g (s ^ 2) = s ^ 2) : g s = s := by
  have he : (g s - s) * (g s + s) = 0 := by
    rw [map_pow] at hsq
    linear_combination hsq
  rcases mul_eq_zero.mp he with hfix | hneg
  · exact sub_eq_zero.mp hfix
  · have he := add_eq_zero_iff_eq_neg.mp hneg
    have ht := hg ((s - 1) / 2) (half_sub_one_integral h)
    have hg' : g ((s - 1) / 2) = (-s - 1) / 2 := by
      rw [map_div₀ g, map_sub g, map_one g, map_ofNat g, he]
    rw [hg'] at ht
    rw [show (s - 1) / 2 - (-s - 1) / 2 = s by ring, near_one_root_unit hv h] at ht
    exact (lt_irrefl _ ht).elim

/-- A square defect of level below `8` has twice the level of the difference of the roots. -/
theorem Values.square_defect (hv : Values v R) {s w : K} (hw : v w = 1)
    {n : ℕ} (hn : n < 8) (h : v (s ^ 2 - w ^ 2) = v R.pi ^ n) :
    v (s - w) ^ 2 = v R.pi ^ n := by
  have h₂w : v (2 * w) = v (2 : K) := by rw [map_mul, hw, mul_one]
  have hsum : s + w = (s - w) + 2 * w := by ring
  have hfactor : v (s - w) * v (s + w) = v R.pi ^ n := by
    rw [← map_mul, show (s - w) * (s + w) = s ^ 2 - w ^ 2 by ring, h]
  have hlarge : v (2 : K) < v (s - w) := by
    by_contra! hn'
    have hp : v (s + w) ≤ v (2 : K) := by rw [hsum]; exact v.map_add_le hn' h₂w.le
    have he : v (s - w) * v (s + w) ≤ v (2 : K) ^ 2 := by rw [pow_two]; gcongr
    rw [hfactor, hv.two, ← pow_mul] at he
    exact (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one hn).not_ge he
  have hplus : v (s + w) = v (s - w) := by
    rw [hsum]
    exact v.map_add_eq_of_lt_left (h₂w.trans_lt hlarge)
  simpa only [hplus, pow_two] using hfactor

/-- An odd square defect gives a value outside the discrete value group of the base field. -/
theorem Values.odd_square_defect (hv : Values v R) {s w : K} (hw : v w = 1) {n : ℕ}
    (hn : Odd n) (hn' : n < 8) (h : v (s ^ 2 - w ^ 2) = v R.pi ^ n) (k : ℤ) :
    v (s - w) ≠ v R.pi ^ k := by
  intro hk
  have hs := hv.square_defect hw hn' h
  rw [hk] at hs
  have hp : v R.pi ^ (k * 2) = v R.pi ^ (n : ℤ) := by
    rw [zpow_mul]
    change (v R.pi ^ k) ^ ((2 : ℕ) : ℤ) = v R.pi ^ (n : ℤ)
    simpa only [zpow_natCast] using hs
  have he := (zpow_right_strictAnti₀ hv.pi_pos hv.pi_lt_one).injective hp
  obtain ⟨j, hj⟩ := hn
  omega

end SquareDefect

end Conjectures.Goldbach.FnsTwistsAtTwoAux.AdditiveCertificates

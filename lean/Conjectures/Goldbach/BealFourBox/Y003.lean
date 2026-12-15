import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Jets.Valuation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Real
variable {p : ℕ} {a b c : ℝ}
variable {K : Type*} [NormedField K] {x y : K}
theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity
theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]
theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx
theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx
theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]
theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]
theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
variable [hp : Fact p.Prime]
private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one
theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))
theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))
theorem VBound.sub_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x - y) (min a b) :=
  (hx.mono (min_le_left ..)).sub (hy.mono (min_le_right ..))
theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]
theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)
theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))
theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]
theorem VExact.sub_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add_of_lt hy.neg h
theorem VExact.add_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x + y) (min a b) := by
  rcases h.lt_or_gt with h|h
  · rw [min_eq_left h.le]
    exact hx.add_of_lt hy.bound h
  · rw [add_comm, min_eq_right h.le]
    exact hy.add_of_lt hx.bound h
theorem VExact.sub_of_ne [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VExact p y b) (h : a ≠ b) :
    VExact p (x - y) (min a b) := by
  rw [sub_eq_add_neg]
  exact hx.add_of_ne hy.neg h
theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _
theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)
theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]
theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]
theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound
theorem VExact.div (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv
theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx
theorem VBound.pow (hx : VBound p x a) (n : ℕ) : VBound p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one.bound
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
theorem VExact.log_eq (hx : VExact p x a) : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow p_pos]
  field_simp [(Real.log_pos p_one).ne']
theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]
theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩
theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb
omit hp in
theorem VBound.natCast [IsUltrametricDist K] (n : ℕ) : VBound p (n : K) 0 := by
  rw [VBound, neg_zero, Real.rpow_zero]
  exact IsUltrametricDist.norm_natCast_le_one _ _
theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h
theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h
theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]
theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (multiplicity p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)
theorem VExact.intCast {n : ℤ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValInt p n) := by
  simpa only [map_intCast, Padic.valuation_intCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)
theorem VExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValRat p n) := by
  simpa only [map_ratCast, Padic.valuation_ratCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)
theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [Nat.multiplicity_self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero
theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : multiplicity p q = 0 := multiplicity_eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Jets.Algebra
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}
theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx
namespace Jet
structure Proxy (j : Jet p) (x : PadicAlgCl p) (dx : ℂ_[p]) (a : ℝ) : Prop where
  val : VBound p x a
  err : VBound p (j.D x - dx) a
theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0
theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1
theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)
theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)
theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩
namespace Proxy
variable {j : Jet p} {dx dy : ℂ_[p]}
theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩
theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩
theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩
theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring
theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring
theorem sub (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x-y) (dx-dy) a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg
theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring
theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd
theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring
theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring
end Proxy
end Jet
theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩
theorem JBound.tighten (hx : JBound x a d) (h : VBound p x b) : JBound x b d :=
  ⟨h, hx.der⟩
theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩
theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩
theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩
theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j
theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val
theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩
theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩
theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))
theorem JBound.add_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x+y) (min a b) (min d e) :=
  (hx.mono (min_le_left ..) (min_le_left ..)).add
    (hy.mono (min_le_right ..) (min_le_right ..))
theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩
theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg
theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
theorem JBound.sub_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x-y) (min a b) (min d e) := by
  rw [sub_eq_add_neg]
  exact hx.add_min hy.neg
theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  (hx.bound.add_min hy).exact (hx.val.add_of_lt hy.val h)
theorem JExact.add_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x+y) (min a b) (min d e) :=
  (hx.bound.add_min hy.bound).exact (hx.val.add_of_ne hy.val h)
theorem JExact.sub_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x-y) a (min d e) :=
  (hx.bound.sub_min hy).exact (hx.val.sub_of_lt hy.val h)
theorem JExact.sub_of_ne (hx : JExact x a d) (hy : JExact y b e) (h : a ≠ b) :
    JExact (x-y) (min a b) (min d e) :=
  (hx.bound.sub_min hy.bound).exact (hx.val.sub_of_ne hy.val h)
theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))
theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)
theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast; linarith)
theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound
theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))
theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))
theorem JExact.div (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv
theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))
theorem JExact.div_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono (le_min (by linarith) (by linarith))
theorem JExact.inv_loss (hx : JExact x a (a-d)) : JExact x⁻¹ (-a) (-a-d) :=
  hx.inv.mono (by linarith)
theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx
theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Jets.Cast
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime]
theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound
theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg
theorem JExact.self : JExact (p : PadicAlgCl p) 1 (1-1) := by
  rw [sub_self]
  exact (JBound.natCast p).exact VExact.self
theorem JExact.natCast {n : ℕ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (multiplicity p n) (multiplicity p n - 1 : ℝ) := by
  refine ⟨VExact.natCast hn, ?_⟩
  generalize hm : multiplicity p n = m
  obtain ⟨k,hk⟩ : p^m ∣ n := hm ▸ pow_multiplicity_dvd p n
  rw [hk, Nat.cast_mul, Nat.cast_pow]
  have h := (self (p:=p)).pow_loss m
  have h' := h.bound.mul_loss ((JBound.natCast k).mono le_rfl (by norm_num))
  rw [mul_one, add_zero] at h'
  exact h'.der
theorem JExact.intCast {n : ℤ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValInt p n) (padicValInt p n - 1 : ℝ) := by
  cases n with
  | ofNat n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n) (by simpa using hn))
  | negSucc n =>
    simpa [padicValInt] using (natCast (p:=p) (n:=n+1) (by omega)).neg
theorem JExact.ratCast {n : ℚ} (hn : n ≠ 0) :
    JExact (n : PadicAlgCl p) (padicValRat p n) (padicValRat p n - 1 : ℝ) := by
  rw [Rat.cast_def, padicValRat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (intCast (by simpa using hn)).div_loss (natCast n.den_ne_zero)
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Jets.Peel
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}
theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring
theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)
theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h
theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two
theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num
theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)
private theorem peel_sq_aux (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w)
    (hl : ‖x-y‖ ≤ ‖x+y‖) :
    JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1) := by
  have he : JExact (2*y) w (w-1) := by
    simpa only [add_zero] using (JExact.two_of ht).mul_loss hy
  have eq : x+y - (x-y) = 2*y := by ring
  have hle : ‖2*y‖ ≤ ‖x+y‖ := by
    rw [← eq, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, max_eq_left hl]
  have near : VBound p (x-y) (m-w) := by
    apply he.val.cancel_left
    rw [add_sub_cancel]
    apply hx.val.bound.of_norm_le
    rw [sq_sub_sq, norm_mul, norm_mul (x+y)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h₁ := hx.bound.peel hy (by simpa using ht) ht.two_le near hm
  have h₂ : JBound (x+y) w (w-1) := by
    rw [← sub_add_cancel (x+y) (x-y), eq]
    exact he.bound.add (h₁.mono hm' (by linarith))
  have h₂v : VExact p (x+y) w := le_antisymm h₂.val (by rwa [← he.val])
  have h₁v := hx.val.div h₂v
  rw [sq_sub_sq, mul_div_cancel_left₀ _ h₂v.ne] at h₁v
  exact ⟨h₁.exact h₁v, h₂.exact h₂v⟩
theorem JExact.peel_sq (hx : JExact (x^2 - y^2) m (m-1))
    (hy : JExact y 0 (0-1)) (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-y) (m-w) (m-w-1) ∧ JExact (x+y) w (w-1)) ∨
    (JExact (x+y) (m-w) (m-w-1) ∧ JExact (x-y) w (w-1)) := by
  rcases le_total ‖x-y‖ ‖x+y‖ with h|h
  · exact Or.inl (peel_sq_aux hx hy ht hm hm' h)
  · right
    rw [← sub_neg_eq_add, sub_eq_add_neg x y]
    exact peel_sq_aux (by rwa [neg_sq]) hy.neg ht hm hm'
      (by rwa [sub_neg_eq_add, ← sub_eq_add_neg])
theorem JExact.peel_sq_one (hx : JExact (x^2 - 1) m (m-1))
    (ht : VExact p (2 : PadicAlgCl p) w)
    (hm : w < m) (hm' : w ≤ m-w) :
    (JExact (x-1) (m-w) (m-w-1) ∧ JExact (x+1) w (w-1)) ∨
    (JExact (x+1) (m-w) (m-w-1) ∧ JExact (x-1) w (w-1)) :=
  peel_sq (by rwa [one_pow]) (one.mono (by norm_num)) ht hm hm'
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Spectral.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]
namespace Flag
variable (F : Flag)
section Map
variable {R S : Type*}
theorem map_pivot [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun i ↦ f (z i)) := by simp [pivot]
theorem map_cross [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun i ↦ f (z i)) := by simp [cross]
theorem map_slope [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun i ↦ f (z i)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]
end Map
section Coords
variable {R : Type*} [CommRing R] (a b : R)
theorem det_cast :
    (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ (z : R)) h
theorem α_ne_zero [Nontrivial R] : (fun i ↦ (F.α i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.α i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd
theorem β_ne_zero [Nontrivial R] : (fun i ↦ (F.β i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.β i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd
theorem coords (z : Fin 2 → R) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast (R := R)
  · linear_combination -z 1 * F.det_cast (R := R)
theorem pivot_coords :
    F.pivot (fun i ↦ a * F.α i + b * F.β i) = a := by
  rw [pivot]
  linear_combination a * F.det_cast (R := R)
theorem cross_coords :
    F.cross (fun i ↦ a * F.α i + b * F.β i) = b := by
  rw [cross]
  linear_combination b * F.det_cast (R := R)
theorem pivot_smul (z : Fin 2 → R) : F.pivot (a • z) = a * F.pivot z := by
  simp [pivot, mul_assoc, mul_sub]
theorem cross_smul (z : Fin 2 → R) : F.cross (a • z) = a * F.cross z := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]
  ring
end Coords
theorem slope_coords {E : Type*} [Field E] {z : Fin 2 → E} (hp : F.pivot z ≠ 0)
    (i : Fin 2) : z i = F.pivot z * (F.α i + F.slope z * F.β i) := by
  rw [mul_add, slope, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ hp]
  exact F.coords _ _
theorem slope_smul {E : Type*} [Field E] (z : Fin 2 → E) {a : E} (ha : a ≠ 0) :
    F.slope (a • z) = F.slope z := by
  rw [slope, pivot_smul, cross_smul, mul_div_mul_left _ _ ha, slope]
theorem fits_iff (v : FinPlace K) (z : Fin 2 → K) :
    F.Fits v z ↔ F.FitsLocal (fun i ↦ v.embedding (z i)) := by
  rw [FitsLocal, ← map_pivot, map_ne_zero_iff _ v.embedding.injective,
    ← map_slope, Fits]
theorem Fits.smul {v : FinPlace K} {z : Fin 2 → K} {F : Flag}
    (h : F.Fits v z) {a : K} (ha : a ≠ 0) :
    F.Fits v (a • z) := by
  rw [Fits, pivot_smul, slope_smul _ _ ha]
  exact ⟨mul_ne_zero ha h.1, h.2⟩
theorem Null.psi_eq_zero {F : Flag} (h : F.Null) (band : Band) :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]
end Flag
theorem max_abv_pos (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    0 < max (v.abv (z 0)) (v.abv (z 1)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (v.abv.pos hi).trans_le (le_max_left _ _)
  · exact (v.abv.pos hi).trans_le (le_max_right _ _)
theorem exp_neg_delta (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    exp (-delta v z) = max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [delta, neg_neg, exp_log (max_abv_pos v hz)]
theorem delta_smul (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) {a : K} (ha : a ≠ 0) :
    delta v (a • z) = -log (v.abv a) + delta v z := by
  simp only [delta, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← mul_max_of_nonneg _ _ (v.abv.nonneg _),
    log_mul (v.abv.pos ha).ne' (max_abv_pos v hz).ne']
  ring
theorem eventually_delta (z : Fin 2 → K) : ∀ᶠ v in cofinite, delta v z = 0 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_log (z 0)),
    Place.eventually_iff_fin.mp (Place.eventually_log (z 1))] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice (v.abv (z 0)) (v.abv (z 1)) with h | h
  · rw [h]; exact h₀
  · rw [h]; exact h₁
theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (fun v ↦ delta v z) :=
  eventually_cofinite.mp (eventually_delta z)
namespace Flag
private theorem abv_int_mul_le (v : FinPlace K) (x : K) (i : ℤ) :
    v.abv (x * i) ≤ v.abv x := by
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)
theorem abv_pivot_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.pivot z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)
theorem abv_cross_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.cross z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, mul_comm _ (z 0), mul_comm _ (z 1)]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)
theorem max_abv_eq (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    max (v.abv (z 0)) (v.abv (z 1)) = max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
  have h (i : Fin 2) : v.abv (z i) ≤ max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
    rw [F.coords z i]
    exact (v.isNonarchimedean _ _).trans (max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..))
  exact le_antisymm (max_le (h 0) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))
variable {F : Flag} {v : FinPlace K} {z : Fin 2 → K}
private theorem vBound_iff {p : Nat.Primes} {E : Type*} [Norm E] {x : E} {e : ℝ} :
    VBound p.val x (e / log p.val) ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (log_pos hp).ne']
theorem Fits.abv_slope (h : F.Fits v z) : v.abv (F.slope z) ≤ exp (-F.c) := by
  rw [← v.norm_embedding]
  exact (vBound_iff (p := v.resPrime)).mp h.2.val
theorem Fits.der_slope (h : F.Fits v z) (j : Jet v.resPrime.val) :
    ‖j.D (v.embedding (F.slope z))‖ ≤ exp (-F.d) :=
  (vBound_iff (p := v.resPrime)).mp (h.2.der _)
theorem Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ exp (-F.c) * v.abv (F.pivot z) :=
  (div_le_iff₀ (v.abv.pos h.1)).mp (by simpa [slope] using h.abv_slope)
theorem Fits.delta_eq (h : F.Fits v z) : delta v z = -log (v.abv (F.pivot z)) := by
  rw [delta, F.max_abv_eq, max_eq_left]
  exact h.abv_cross.trans (mul_le_of_le_one_left (v.abv.nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))
end Flag
namespace Input
variable (s : Input K)
theorem x_coe_ne_zero : (fun i ↦ (s.x i : K)) ≠ 0 :=
  fun h ↦ s.x_ne_zero (funext fun i ↦ RingOfIntegers.ext (congrFun h i))
theorem slot_ne_zero (τ : Gal(K/ℚ)) : s.L (s.slot τ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp s.x_coe_ne_zero
  intro he
  refine (map_ne_zero τ).mpr hi ?_
  rw [← s.slot_eq, he]
  rfl
theorem δ_nonneg (v : FinPlace K) : 0 ≤ s.δ v :=
  neg_nonneg.mpr <| log_nonpos (max_abv_pos v s.x_coe_ne_zero).le
    (max_le (v.abv_le_one _) (v.abv_le_one _))
def pivot (v : FinPlace K) : 𝓞 K := (s.flag v).pivot s.x
theorem coe_pivot (v : FinPlace K) :
    (s.pivot v : K) = (s.flag v).pivot (fun i ↦ (s.x i : K)) :=
  (s.flag v).map_pivot (algebraMap (𝓞 K) K) _
theorem log_pivot (v : FinPlace K) :
    -log (v.abv (s.pivot v)) = s.δ v := by rw [coe_pivot, δ, (s.fits v).delta_eq]
theorem finite_δ : HasFiniteSupport s.δ := finite_delta _
theorem finite_w : HasFiniteSupport (fun v ↦ (s.flag v).w) :=
  s.finite.subset fun _ hv hn ↦ hv hn.1
theorem finite_psi : HasFiniteSupport (fun v ↦ (s.flag v).psi s.band) :=
  s.finite.subset fun _ hv hn ↦ hv (hn.psi_eq_zero s.band)
theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩
end Input
end OAI.NumberTheory.Beal.Spectral
end
end
end

-- OAI.NumberTheory.Beal.Weighted
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Weighted
open Function Filter Topology Real OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators
variable {K : Type*} [Field K] [NumberField K]
def wsum (f : FinPlace K → ℝ) : ℝ :=
  ∑ᶠ v, v.place.weight * f v
structure Total (f : FinPlace K → ℝ) (a : ℝ) : Prop where
  finite : f.HasFiniteSupport
  eq : wsum f = a
variable {f g : FinPlace K → ℝ} {a b : ℝ}
lemma total_wsum (h : f.HasFiniteSupport) : Total f (wsum f) := ⟨h, rfl⟩
lemma total_wsum' (h : ∀ᶠ v in cofinite, f v = 0) : Total f (wsum f) :=
  total_wsum (eventually_cofinite.mp h)
lemma total_zero : Total (fun _ : FinPlace K ↦ 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [wsum]⟩
namespace Total
lemma eventually (h : Total f a) : ∀ᶠ v in cofinite, f v = 0 :=
  eventually_cofinite.mpr h.finite
lemma finite' (h : Total f a) :
    HasFiniteSupport (fun v ↦ v.place.weight * f v) :=
  h.finite.mul_right (fun v ↦ v.place.weight)
lemma unique (h : Total f a) (h' : Total f b) : a = b := h.eq.symm.trans h'.eq
lemma congr (h : Total f a) (he : ∀ v, f v = g v) : Total g a :=
  funext he ▸ h
lemma le (hf : Total f a) (hg : Total g b) (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum hf.finite' hg.finite' fun v ↦
    mul_le_mul_of_nonneg_left (h v) v.place.weight_pos.le
lemma add (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v + g v) (a + b) := by
  refine ⟨hf.finite.add hg.finite, ?_⟩
  rw [← hf.eq, ← hg.eq]
  simp only [wsum, mul_add]
  exact finsum_add_distrib hf.finite' hg.finite'
lemma mul (c : ℝ) (hf : Total f a) : Total (fun v ↦ c * f v) (c * a) := by
  refine ⟨hf.finite.mul_right (fun _ ↦ c), ?_⟩
  rw [← hf.eq, wsum, wsum, mul_finsum]
  exact finsum_congr fun v ↦ mul_left_comm ..
lemma neg (hf : Total f a) : Total (fun v ↦ -f v) (-a) := by simpa using hf.mul (-1)
lemma sub (hf : Total f a) (hg : Total g b) : Total (fun v ↦ f v - g v) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma div (hf : Total f a) (b : ℝ) : Total (fun v ↦ f v / b) (a / b) := by
  simpa only [div_eq_inv_mul] using hf.mul b⁻¹
lemma sum {ι : Type*} {s : Finset ι} {f : ι → FinPlace K → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Total (f i) (a i)) :
    Total (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact total_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
end Total
lemma total_resPrime (K : Type*) [Field K] [NumberField K]
    {f : Nat.Primes → ℝ} (hf : f.HasFiniteSupport) :
    Total (fun v : FinPlace K ↦ f v.resPrime) (∑ᶠ p, f p) := by
  let g (o : Option Nat.Primes) := o.elim 0 f
  have hg : g.HasFiniteSupport := by
    refine (hf.image some).subset ?_
    rintro (_ | p) hp
    · exact (hp rfl).elim
    · exact ⟨p, hp, rfl⟩
  have h := Place.hasFiniteSupport_base (K := K) hg
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  have h' := Place.weighted_base K hg
  rw [finsum_option (f := g) hf, Place.finsum_split] at h'
  · simpa [g, wsum] using h'
  · exact h.mul_right Place.weight
lemma total_log (x : K) :
    Total (fun v ↦ log (v.abv x)) (-(𝔼 σ : K →+* ℂ, log ‖σ x‖)) := by
  have h := Place.hasFiniteSupport_log x
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  apply eq_neg_of_add_eq_zero_right
  have he : (𝔼 σ : K →+* ℂ, log ‖σ x‖) =
      ∑ᶠ v : Place K, (if v.base = none then v.weight * log (v.abv x) else 0) :=
    Emb.expect_place none (fun v ↦ log (v.abv x))
  rw [he, Place.finsum_split]
  · have hp := Place.product_formula x
    rw [Place.finsum_split] at hp
    · simpa [wsum] using hp
    · exact h.mul_right Place.weight
  · exact (Place.finite_base K none).subset (fun v hv ↦ Classical.byContradiction fun hn ↦ hv (ite_eq_right hn))
lemma tendsto_wsum {ι : Type*} {l : Filter ι} {g : ι → FinPlace K → ℝ}
    (h : ∀ v, Tendsto (fun i ↦ g i v) l (𝓝 (f v)))
    (hf : ∀ᶠ v in cofinite, f v = 0 ∧ ∀ i, g i v = 0) :
    Tendsto (fun i ↦ wsum (g i)) l (𝓝 (wsum f)) := by
  let s := (eventually_cofinite.mp hf).toFinset
  have hout (v : FinPlace K) (hv : v ∉ s) : f v = 0 ∧ ∀ i, g i v = 0 := by
    simpa [s] using hv
  have he (k : FinPlace K → ℝ) (hk : ∀ v ∉ s, k v = 0) :
      wsum k = ∑ v ∈ s, v.place.weight * k v := by
    exact finsum_eq_sum_of_support_subset _ (fun v hv ↦ Classical.byContradiction
      fun hn ↦ hv (by simp [hk v hn]))
  have hg (i : ι) := he (g i) (fun v hv ↦ (hout v hv).2 i)
  simp only [he f (fun v hv ↦ (hout v hv).1), hg]
  exact tendsto_finsetSum _ (fun v _ ↦ (h v).const_mul _)
end OAI.NumberTheory.Beal.Weighted
end
end
end

import Conjectures.Erdos.P1110.Residues
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

section PriceCheck

namespace Erdos1110.Price

structure Table where
  p : Nat
  q : Nat
  M : Nat
  S : Nat
  Z : Nat
  R : Nat
  b : Nat
  d : Nat
  period : Nat
  initials : Nat
  potentialWord : Nat → Nat
  policyWord : Nat → Nat

namespace Table

def digit (a : Nat) : Nat := if Nat.beq a 0 then 0 else 1

def capacity : Nat := 1048576

def v (T : Table) (e t : Nat) : Nat :=
  let i := Nat.add (Nat.mul e T.M) t
  Nat.mod (Nat.shiftRight (T.potentialWord i) (Nat.mul 20 (Nat.mod i 1024))) capacity

def extra (T : Table) (e y : Nat) : Nat :=
  let k := Nat.mod (Nat.shiftRight (T.policyWord y) (Nat.mul 2 (Nat.mod y 8192))) 4
  if Nat.beq e 0 then 0 else Nat.mod (Nat.mul T.period k) 32

def first (T : Table) (z : Nat) : Nat :=
  Nat.mod (Nat.shiftRight T.initials (Nat.mul 3 (Nat.mod z T.q))) 8

def pay (T : Table) (e y : Nat) : Nat :=
  let a := T.extra e y
  let t := Nat.mul (Nat.pow T.p a) (Nat.add e (Nat.mul T.q y))
  let z := Nat.div t T.q
  let g := T.first z
  let u := Nat.mul (Nat.pow T.p g) z
  if Nat.beq (Nat.mod t T.q) e && Nat.beq (Nat.mod u T.q) (digit g) then
    Nat.mul (Nat.div (Nat.mul T.S (Nat.pow T.Z (Nat.add a g))) (Nat.pow T.S (Nat.add a g)))
      (T.v (digit g) (Nat.mod (Nat.div u T.q) T.M))
  else 0

def total (T : Table) (e x : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nat.add (T.total e x j) (T.pay e (Nat.add x (Nat.mul j T.M)))

def compute (T : Table) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => Nat.ble (Nat.mul T.R (T.v 0 (Nat.add s i))) (T.total 0 (Nat.add s i) T.q)
      && Nat.ble (Nat.mul T.R (T.v 1 (Nat.add s i))) (T.total 1 (Nat.add s i) T.q)
      && T.compute s i

def Block (T : Table) (s n : Nat) : Prop :=
  ∀ x : Nat, s ≤ x → x < s + n → ∀ e ≤ 1, T.R * T.v e x ≤ T.total e x T.q

theorem block_of_compute {T : Table} {s n : Nat} (h : T.compute s n = true) :
    T.Block s n := by
  induction n with
  | zero => intro x hx hy; omega
  | succ n ih =>
    rw [compute, Bool.and_eq_true, Bool.and_eq_true] at h
    intro x h₁ h₂
    by_cases he : x = s + n
    · subst x
      intro e hₑ
      rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
      · exact Nat.le_of_ble_eq_true h.1.1
      · exact Nat.le_of_ble_eq_true h.1.2
    · exact ih h.2 x h₁ (by omega)

theorem Block.append {T : Table} {s a b : Nat} (ha : T.Block s a)
    (hb : T.Block (s+a) b) : T.Block s (a+b) := by
  intro x h₁ h₂
  by_cases h : x < s+a
  · exact ha x h₁ h
  · exact hb x (by omega) (by omega)

structure Valid (T : Table) : Prop where
  hp : 1 < T.p
  hq : 1 < T.q
  cop : Nat.gcd T.p T.q = 1
  hM : 0 < T.M
  hS : 0 < T.S
  hZ : 0 < T.Z
  hZS : T.Z ≤ T.S
  hR : 0 < T.R
  hb : 0 < T.b
  hbd : T.b < T.d
  hv : 0 < T.v 0 0
  tilt : T.Z ^ T.d * T.p ^ (T.d - T.b) ≤ T.S ^ T.d
  growth : T.q ^ T.b * T.S ^ T.d < T.R ^ T.d
  rows : T.Block 0 T.M

end Table
end Erdos1110.Price

end PriceCheck

section PriceProjection

open Finset
open scoped Classical

namespace Erdos1110.Price

private lemma projection_blocks (n b : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (n*b), f x) = ∑ i ∈ range n, ∑ j ∈ range b, f (j+i*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [add_comm])

private lemma projection_affine {m h : ℕ} (hm : 0 < m) (hc : h.Coprime m)
    (a : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range m, f ((a+h*j) % m)) = ∑ j ∈ range m, f j := by
  let g (j : ℕ) := (a+h*j) % m
  have inj : Set.InjOn g (range m : Set ℕ) := by
    intro i hi j hj e
    have e' : a+h*i ≡ a+h*j [MOD m] := e
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm (e'.add_left_cancel' a)
    exact hh.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have eq : (range m).image g = range m := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hm)
    · rw [card_image_of_injOn inj]
  exact (sum_image (f := f) inj).symm.trans (by rw [eq])

namespace Table

variable {T : Table}

noncomputable def tilt (T : Table) : ℝ := T.Z / (T.S : ℝ)
noncomputable def rate (T : Table) : ℝ := T.R / (T.S : ℝ)

def N (T : Table) : ℕ := capacity * (T.q*T.M)

def Feasible (T : Table) (n w x : ℕ) : Prop :=
  ∃ d : ℕ, BoxRep T.p T.q w n d ∧ T.p^w * x ≡ d [MOD T.q^n]

noncomputable def term (T : Table) (n x w : ℕ) : ℝ :=
  if T.Feasible n w x then T.tilt ^ w else 0

noncomputable def weight (T : Table) (n x : ℕ) : ℝ :=
  ∑ w ∈ range (255*n+1), T.term n x w

noncomputable def credit (T : Table) (e y : ℕ) : ℝ :=
  (T.pay e (y % (T.q*T.M)) : ℝ) / T.S

lemma tilt_nonneg (T : Table) : 0 ≤ T.tilt := by unfold tilt; positivity
lemma rate_nonneg (T : Table) : 0 ≤ T.rate := by unfold rate; positivity

lemma digit_le (g : ℕ) : digit g ≤ 1 := by unfold digit; split <;> omega

lemma tilt_le (ht : T.Valid) : T.tilt ≤ 1 :=
  (div_le_one (by exact_mod_cast ht.hS : 0 < (T.S:ℝ))).mpr (by exact_mod_cast ht.hZS)

lemma term_nonneg (T : Table) (n x w : ℕ) : 0 ≤ T.term n x w := by
  unfold term
  split
  · exact pow_nonneg T.tilt_nonneg _
  · exact le_rfl

lemma weight_nonneg (T : Table) (n x : ℕ) : 0 ≤ T.weight n x :=
  sum_nonneg fun _ _ => T.term_nonneg _ _ _

lemma weight_zero (T : Table) (x : ℕ) : T.weight 0 x = 1 := by
  have hf : T.Feasible 0 0 x := ⟨0, BoxRep.zero _ _ _ _, by simp [Nat.modEq_one]⟩
  simp [weight, term, hf]

lemma weight_periodic {n x y : ℕ} (h : x ≡ y [MOD T.q^n]) :
    T.weight n x = T.weight n y := by
  unfold weight
  refine sum_congr rfl fun w _ => ?_
  have e : T.Feasible n w x ↔ T.Feasible n w y := by
    constructor
    · rintro ⟨d, hd, he⟩
      exact ⟨d, hd, (h.symm.mul_left _).trans he⟩
    · rintro ⟨d, hd, he⟩
      exact ⟨d, hd, (h.mul_left _).trans he⟩
  simp only [term, e]

lemma feasible_step (ht : T.Valid) {n w x g : ℕ}
    (leg : T.p^g*x % T.q = digit g)
    (h : T.Feasible n w (T.p^g*x/T.q)) :
    T.Feasible (n+1) (g+w) x := by
  obtain ⟨d, hd, he⟩ := h
  have f : BoxRep T.p T.q g 1 (digit g) := by
    by_cases hg : g = 0
    · subst g; exact BoxRep.zero _ _ _ _
    · have e : digit g = 1 := by simp [digit, hg]
      rw [e]
      exact (BoxRep.one _ _).mono (by omega) le_rfl
  refine ⟨T.p^w * digit g + T.q*d, ?_, ?_⟩
  · simpa only [pow_one, Nat.add_comm 1 n] using f.join hd ht.hp ht.hq ht.cop
  · have e := Nat.mod_add_div (T.p^g*x) T.q
    rw [leg] at e
    rw [pow_succ', pow_add, mul_comm (T.p^g), mul_assoc, ← e, mul_add,
      mul_left_comm (T.p^w) T.q]
    exact (he.mul_left' T.q).add_left _

lemma weight_step (ht : T.Valid) {n x g : ℕ} (hg : g ≤ 255)
    (leg : T.p^g*x % T.q = digit g) :
    T.tilt ^ g * T.weight n (T.p^g*x/T.q) ≤ T.weight (n+1) x := by
  unfold weight
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ range (255*n+1), T.term (n+1) x (g+w) := by
      refine sum_le_sum fun w _ => ?_
      by_cases h : T.Feasible n w (T.p^g*x/T.q)
      · rw [term, ite_eq_left h, term, ite_eq_left (feasible_step ht leg h), pow_add]
      · rw [term, ite_eq_right h, mul_zero]
        exact T.term_nonneg _ _ _
    _ ≤ ∑ w ∈ range (g+(255*n+1)), T.term (n+1) x w := by
      rw [sum_range_add _ g (255*n+1)]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => T.term_nonneg _ _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => T.term_nonneg _ _ _)

lemma total_sum (T : Table) (e x n : ℕ) :
    T.total e x n = ∑ j ∈ range n, T.pay e (x+j*T.M) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]; rfl

lemma sum_credit (ht : T.Valid) (g x h : ℕ) (hc : h.Coprime T.q) :
    T.rate * T.v (digit g) (x % T.M) ≤ ∑ i ∈ range T.q, T.credit (digit g) (x+T.M*h*i) := by
  have hq : 0 < T.q := Nat.zero_lt_of_lt ht.hq
  have e (i : ℕ) : (x+T.M*h*i) % (T.q*T.M) = x % T.M + ((x/T.M+h*i) % T.q)*T.M := by
    refine Nat.ModEq.eq_of_lt_of_lt ?_ (Nat.mod_lt _ (Nat.mul_pos hq ht.hM)) ?_
    · apply (Nat.mod_modEq _ _).trans
      have a := (Nat.mod_modEq (x/T.M+h*i) T.q).symm.mul_right' T.M
      have b : x+T.M*h*i = x % T.M + (x/T.M+h*i)*T.M := by
        calc
          _ = (x % T.M + T.M*(x/T.M)) + T.M*h*i := by rw [Nat.mod_add_div]
          _ = _ := by ring
      rw [b]
      exact a.add_left _
    · calc
        _ < T.M + ((x/T.M+h*i) % T.q)*T.M :=
          Nat.add_lt_add_right (Nat.mod_lt _ ht.hM) _
        _ = ((x/T.M+h*i) % T.q+1)*T.M := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt _ hq)
  unfold credit rate
  simp_rw [e]
  rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg T.S))
  rw [projection_affine hq hc (x/T.M) (fun j => (T.pay (digit g) (x % T.M+j*T.M) : ℝ))]
  have hb := ht.rows (x % T.M) (Nat.zero_le _) (by simpa using Nat.mod_lt x ht.hM) _ (digit_le g)
  rw [total_sum] at hb
  exact_mod_cast hb

lemma div_congr {p m x y : ℕ} (h : x ≡ y [MOD p*m]) : x/p ≡ y/p [MOD m] := by
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self _ p m]
  exact congrArg (· / p) h

lemma credit_choice (ht : T.Valid) (g y : ℕ) :
    T.credit (digit g) y = 0 ∨ ∃ a ≤ 31, ∃ k ≤ 7,
      let t := T.p^a * (digit g + T.q*y)
      let u := T.p^k * (t/T.q)
      t % T.q = digit (g+a) ∧ u % T.q = digit k ∧
      T.credit (digit g) y ≤ T.tilt ^ (a+k) * T.v (digit k) ((u/T.q) % T.M) := by
  let w := y % (T.q*T.M)
  let a := T.extra (digit g) w
  let t := T.p^a * (digit g + T.q*y)
  let t₀ := T.p^a * (digit g + T.q*w)
  let k := T.first (t₀/T.q)
  let u := T.p^k * (t/T.q)
  let u₀ := T.p^k * (t₀/T.q)
  have ht₀ : t₀ ≡ t [MOD T.q*(T.q*T.M)] :=
    (((Nat.mod_modEq _ _).mul_left' T.q).add_left _).mul_left _
  have hu₀ : u₀ ≡ u [MOD T.q*T.M] := (div_congr ht₀).mul_left _
  have hpay : T.pay (digit g) w =
      if Nat.beq (t₀ % T.q) (digit g) && Nat.beq (u₀ % T.q) (digit k) then
        (T.S*T.Z^(a+k)/T.S^(a+k)) * T.v (digit k) ((u₀/T.q) % T.M)
      else 0 := rfl
  by_cases leg : (Nat.beq (t₀ % T.q) (digit g) && Nat.beq (u₀ % T.q) (digit k)) = true
  · right
    have ha : a ≤ 31 := by
      unfold a extra
      split
      · exact Nat.zero_le _
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32))
    have hd : digit (g+a) = digit g := by
      by_cases h : g = 0
      · subst g; rfl
      · simp [digit, h]
    have he := Bool.and_eq_true _ _ |>.mp leg
    refine ⟨a, ha, k, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8)), ?_, ?_, ?_⟩
    · rw [hd]
      exact (show t % T.q = t₀ % T.q from ht₀.symm.of_mul_right _).trans
        (Nat.eq_of_beq_eq_true he.1)
    · exact (show u % T.q = u₀ % T.q from hu₀.symm.of_mul_right _).trans
        (Nat.eq_of_beq_eq_true he.2)
    have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
    have hf : ((T.S*T.Z^(a+k)/T.S^(a+k) : ℕ) : ℝ) ≤
        (T.S:ℝ)*T.Z^(a+k)/T.S^(a+k) := by
      rw [le_div_iff₀ (pow_pos hs _)]
      exact_mod_cast Nat.div_mul_le_self (T.S*T.Z^(a+k)) (T.S^(a+k))
    change (T.pay (digit g) w : ℝ) / T.S ≤ _
    rw [hpay, ite_eq_left leg, Nat.cast_mul, show (u₀/T.q) % T.M = (u/T.q) % T.M from div_congr hu₀]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))
      hs.le).trans ?_
    unfold tilt
    rw [div_pow]
    apply le_of_eq
    field_simp
    rfl
  · left
    unfold credit
    rw [hpay, ite_eq_right leg, Nat.cast_zero, zero_div]

lemma progression (ht : T.Valid) (n x h g : ℕ) (hc : h.Coprime T.q) (hg : g ≤ 7)
    (leg : T.p^g*x % T.q = digit g) :
    T.rate^n * (T.tilt^g * T.v (digit g) ((T.p^g*x/T.q) % T.M)) ≤
      capacity * ∑ i ∈ range (T.q^n), T.weight n (x+(T.q*T.M)*h*i) := by
  have hq := Nat.zero_lt_of_lt ht.hq
  have hm : 0 ≤ (capacity:ℝ) := Nat.cast_nonneg _
  induction n generalizing x h g with
  | zero =>
    simp only [pow_zero, range_one, sum_singleton, weight_zero, one_mul, mul_one]
    refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ T.tilt_nonneg
      (tilt_le ht))).trans ?_
    exact_mod_cast (show T.v (digit g) ((T.p^g*x/T.q) % T.M) ≤ capacity from
      (Nat.mod_lt _ (by decide : 0 < capacity)).le)
  | succ n ih =>
    let Y := T.p^g*x/T.q
    have moving (g : ℕ) := ((show T.p.Coprime T.q from ht.cop).pow_left g).mul_left hc
    rw [pow_succ T.q n, projection_blocks, sum_comm, mul_sum]
    have splitL : T.rate^(n+1) * (T.tilt^g * T.v (digit g) (Y % T.M)) =
        (T.rate^n * T.tilt^g) * (T.rate * T.v (digit g) (Y % T.M)) := by rw [pow_succ]; ring
    rw [splitL]
    apply le_trans (mul_le_mul_of_nonneg_left (sum_credit ht g Y (T.p^g*h) (moving g))
      (mul_nonneg (pow_nonneg T.rate_nonneg _) (pow_nonneg T.tilt_nonneg _)))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    let X := x+(T.q*T.M)*h*i
    let y := Y+T.M*(T.p^g*h)*i
    rcases credit_choice ht g y with he | ⟨a, ha, k, hk, hc₁, hc₂, hc₃⟩
    · rw [show T.credit (digit g) (Y+T.M*(T.p^g*h)*i) = 0 from he, mul_zero]
      exact mul_nonneg hm (sum_nonneg fun _ _ => T.weight_nonneg _ _)
    have he : T.p^a*(digit g + T.q*y) = T.p^(g+a)*X := by
      have hl : digit g + T.q*Y = T.p^g*x := by
        rw [← leg]; exact Nat.mod_add_div _ _
      unfold X y
      rw [mul_add T.q Y, ← add_assoc, hl, pow_add]
      ring
    rw [he] at hc₁ hc₂ hc₃
    let z := T.p^(g+a)*X/T.q
    calc
      _ ≤ T.rate^n * T.tilt^g * (T.tilt^(a+k) * T.v (digit k) ((T.p^k*z/T.q) % T.M)) :=
        mul_le_mul_of_nonneg_left hc₃
          (mul_nonneg (pow_nonneg T.rate_nonneg _) (pow_nonneg T.tilt_nonneg _))
      _ = T.tilt^(g+a) * (T.rate^n * (T.tilt^k * T.v (digit k) ((T.p^k*z/T.q) % T.M))) := by
        rw [pow_add, pow_add]; ring
      _ ≤ T.tilt^(g+a) * (capacity * ∑ j ∈ range (T.q^n),
          T.weight n (z+(T.q*T.M)*(T.p^(g+a)*h)*j)) :=
        mul_le_mul_of_nonneg_left (ih z _ k (moving _) hk hc₂)
          (pow_nonneg T.tilt_nonneg _)
      _ ≤ _ := by
        rw [mul_left_comm, mul_sum]
        apply mul_le_mul_of_nonneg_left _ hm
        refine sum_le_sum fun j _ => ?_
        have eq : T.p^(g+a) * (x+(T.q*T.M)*h*(i+j*T.q)) =
            T.p^(g+a)*X + T.q*((T.q*T.M)*(T.p^(g+a)*h)*j) := by
          unfold X
          ring
        have hl : T.p^(g+a) * (x+(T.q*T.M)*h*(i+j*T.q)) % T.q = digit (g+a) := by
          rw [eq, Nat.add_mul_mod_self_left, hc₁]
        have step := weight_step (n := n) ht (by omega : g+a ≤ 255) hl
        rw [eq, Nat.add_mul_div_left _ _ hq] at step
        exact step

theorem pressure (ht : T.Valid) (n : ℕ) :
    T.rate^n ≤ (T.N : ℝ) * ∑ j ∈ range (T.q^n), T.weight n j := by
  have h := progression ht n 0 1 0 (Nat.coprime_one_left _) (by decide) (by simp [digit])
  simp only [pow_zero, mul_zero, Nat.zero_div, Nat.zero_mod, digit, one_mul, mul_one,
    zero_add] at h
  have hi : 1 ≤ (T.v 0 0 : ℝ) := by exact_mod_cast ht.hv
  have hp : 0 < T.q*T.M := Nat.mul_pos (Nat.zero_lt_of_lt ht.hq) ht.hM
  calc
    _ ≤ T.rate^n * T.v 0 0 :=
      le_mul_of_one_le_right (pow_nonneg T.rate_nonneg _) hi
    _ ≤ capacity * ∑ i ∈ range (T.q^n), T.weight n ((T.q*T.M)*i) := h
    _ ≤ capacity * ∑ j ∈ range (T.q^n*(T.q*T.M)), T.weight n j := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [projection_blocks]
      apply sum_le_sum
      intro i hi
      rw [mul_comm (T.q*T.M) i]
      simpa only [zero_add] using single_le_sum (f := fun j => T.weight n (j+i*(T.q*T.M)))
        (fun _ _ => T.weight_nonneg _ _) (mem_range.mpr hp)
    _ = capacity * ∑ _i ∈ range (T.q*T.M), ∑ j ∈ range (T.q^n), T.weight n j := by
      rw [mul_comm (T.q^n), projection_blocks]
      apply congrArg ((capacity:ℝ) * ·)
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => weight_periodic ?_
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_right]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, N, Nat.cast_mul capacity, mul_assoc]

end Table
end Erdos1110.Price

end PriceProjection

section PriceMenu

open Finset Real
open scoped Classical

namespace Erdos1110.Price

private lemma beats_linear (N : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ n : ℕ, (N : ℝ) * (255 * (n : ℝ) + 1) < r^n := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((N:ℝ)*511 / (r-1)^2 + 1)
  have hr' : 0 < r - 1 := by linarith
  have hl : (1:ℝ) ≤ m := by
    have hn : 0 ≤ (N:ℝ)*511 / (r-1)^2 := by positivity
    linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hb : (N:ℝ)*511 < m * (r-1)^2 :=
    (div_lt_iff₀ (by positivity : 0 < (r-1)^2)).mp (by linarith)
  have hc : (m:ℝ)*(r-1) ≤ r^m := by
    linarith [one_add_mul_sub_le_pow (by linarith : -1 ≤ r) m]
  refine ⟨m*2, ?_⟩
  rw [pow_mul, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (N:ℝ) * 511 * m := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith
    _ < ((m:ℝ)*(r-1))^2 := by
      convert mul_lt_mul_of_pos_right hb hm0 using 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2

namespace Table

variable {T : Table}

noncomputable def price (T : Table) : ℝ := T.b / (T.d : ℝ)
noncomputable def base (T : Table) : ℝ := exp (T.price * log T.q)

noncomputable def labels (T : Table) (n w : ℕ) : Finset ℕ :=
  (range (T.q^n)).filter (T.Feasible n w)

lemma price_pos (ht : T.Valid) : 0 < T.price := by
  unfold price
  exact div_pos (by exact_mod_cast ht.hb) (by exact_mod_cast (ht.hb.trans ht.hbd))

lemma price_lt_one (ht : T.Valid) : T.price < 1 :=
  (div_lt_one (by exact_mod_cast (ht.hb.trans ht.hbd) : 0 < (T.d:ℝ))).mpr
    (by exact_mod_cast ht.hbd)

lemma tilt_pos (ht : T.Valid) : 0 < T.tilt :=
  div_pos (by exact_mod_cast ht.hZ) (by exact_mod_cast ht.hS)

lemma base_pos (T : Table) : 0 < T.base := exp_pos _

lemma log_tilt (ht : T.Valid) : log T.tilt ≤ (T.price-1)*log T.p := by
  have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
  have hp : 0 < (T.p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht.hp
  have hz := tilt_pos ht
  have hd : 0 < (T.d:ℝ) := by exact_mod_cast ht.hb.trans ht.hbd
  have e : T.tilt^T.d * (T.p : ℝ)^(T.d-T.b) ≤ 1 := by
    unfold tilt
    rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact_mod_cast ht.tilt
  have h := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_one, Nat.cast_sub ht.hbd.le] at h
  unfold price
  rw [div_sub_one hd.ne', div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

lemma base_lt_rate (ht : T.Valid) : T.base < T.rate := by
  have hs : 0 < (T.S : ℝ) := by exact_mod_cast ht.hS
  have hq : 0 < (T.q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ht.hq
  have hd : 0 < (T.d : ℝ) := by exact_mod_cast ht.hb.trans ht.hbd
  have hr : 0 < T.rate := div_pos (by exact_mod_cast ht.hR) hs
  have e : (T.q:ℝ)^T.b < T.rate^T.d := by
    unfold rate
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast ht.growth
  have h := Real.log_lt_log (by positivity) e
  rw [Real.log_pow, Real.log_pow] at h
  rw [← Real.log_lt_log_iff T.base_pos hr]
  unfold base price
  rw [Real.log_exp, div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith

lemma labels_to_menu (ht : T.Valid) (n w : ℕ) :
    ∃ D : Finset ℕ, D.card = (T.labels n w).card ∧
      (∀ d ∈ D, BoxRep T.q T.p n w d) ∧ Set.InjOn (fun d => d % T.q^n) (D : Set ℕ) := by
  let L := T.labels n w
  have hex (x : ℕ) : ∃ d, x ∈ L → BoxRep T.p T.q w n d ∧ T.p^w*x ≡ d [MOD T.q^n] := by
    by_cases h : x ∈ L
    · obtain ⟨d, hd⟩ := (mem_filter.mp h).2
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun hx => False.elim (h hx)⟩
  choose f hf using hex
  have inj (x : ℕ) (hx : x ∈ L) (y : ℕ) (hy : y ∈ L)
      (e : f x ≡ f y [MOD T.q^n]) : x = y := by
    have ec := (hf x hx).2.trans (e.trans (hf y hy).2.symm)
    have cop := ((show T.p.Coprime T.q from ht.cop).pow w n).symm
    exact (Nat.ModEq.cancel_left_of_coprime cop ec).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  refine ⟨L.image f, card_image_of_injOn ?_, ?_, ?_⟩
  · intro x hx y hy e
    exact inj x hx y hy (by rw [e])
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    exact (hf x hx).1.swap
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact congrArg f (inj x hx y hy e)

lemma slice_log (ht : T.Valid) (hnm : ¬ StrictMenu T.q T.p T.price)
    (n w : ℕ) (hL : 0 < ((T.labels n w).card : ℝ)) :
    log ((T.labels n w).card : ℝ) ≤
      T.price * log ((T.q^n : ℕ) : ℝ) + (1-T.price) * log ((T.p^w : ℕ) : ℝ) := by
  have hp : 0 < ((T.p^w : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt ht.hp)
  have hq : 0 < ((T.q^n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.zero_lt_of_lt ht.hq)
  have hcard : (T.labels n w).card ≤ T.q^n := by
    unfold labels
    exact (card_filter_le _ _).trans_eq (card_range _)
  have hlq := Real.log_le_log hL (by exact_mod_cast hcard : ((T.labels n w).card : ℝ) ≤
    ((T.q^n : ℕ) : ℝ))
  by_contra! e
  have hqp : log ((T.p^w : ℕ) : ℝ) < log ((T.q^n : ℕ) : ℝ) := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (price_lt_one ht).le)]
  have hpl : log ((T.p^w : ℕ) : ℝ) < log ((T.labels n w).card : ℝ) := by
    linarith [mul_lt_mul_of_pos_left hqp (price_pos ht)]
  have hpow : T.p^w < T.q^n := by exact_mod_cast (Real.log_lt_log_iff hp hq).mp hqp
  obtain ⟨D, hD, hbox, hinj⟩ := labels_to_menu ht n w
  have hsize : T.p^w < D.card := by
    rw [hD]
    exact_mod_cast (Real.log_lt_log_iff hp hL).mp hpl
  apply hnm
  refine ⟨n,w,D,?_,?_,hpow,hbox,hinj,hsize,?_⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hpow
    exact (not_le.mpr hpow) (Nat.pow_pos (Nat.zero_lt_of_lt ht.hp))
  · by_contra! hw
    have hw0 := Nat.eq_zero_of_le_zero hw
    subst w
    rw [pow_zero] at hsize
    have hs : D ⊆ {0} := by
      intro d hd
      obtain ⟨s, hsub, _, rfl⟩ := hbox d hd
      have he : s = ∅ := eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨_,_,_,hj,_⟩ := hsub hx
        omega
      simp [he]
    exact (not_le.mpr hsize) ((card_le_card hs).trans_eq (card_singleton 0))
  · rw [hD]
    linarith

lemma slice_bound (ht : T.Valid) (hnm : ¬ StrictMenu T.q T.p T.price) (n w : ℕ) :
    ((T.labels n w).card : ℝ) * T.tilt^w ≤ T.base^n := by
  have hz := tilt_pos ht
  have hb := T.base_pos
  by_cases h : (T.labels n w).card = 0
  · rw [h, Nat.cast_zero, zero_mul]
    exact pow_nonneg hb.le _
  have hl : 0 < ((T.labels n w).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have e := slice_log ht hnm n w hl
  simp only [Nat.cast_pow, Real.log_pow] at e
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul hl.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  unfold base
  rw [Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left (log_tilt ht) (Nat.cast_nonneg w)]

theorem strict_menu (ht : T.Valid) : StrictMenu T.q T.p T.price := by
  by_contra hnm
  obtain ⟨n, hn⟩ := beats_linear T.N ((one_lt_div T.base_pos).mpr (base_lt_rate ht))
  rw [div_pow, lt_div_iff₀ (pow_pos T.base_pos _)] at hn
  apply (not_le.mpr hn)
  refine (pressure ht n).trans ?_
  unfold weight
  rw [sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg T.N)
  calc
    _ ≤ ∑ _w ∈ range (255*n+1), T.base^n := by
      refine sum_le_sum fun w _ => ?_
      unfold term
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact slice_bound ht hnm n w
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; norm_num

end Table
end Erdos1110.Price

end PriceMenu

section PriceData29

namespace Erdos1110.Price

def potentialWord29 (x : Nat) : Nat :=
  if Nat.ble x 1023 then
    0x361a133b106ca006b4d1e26107aab94139014a70c3a9012f1881010444f00ad9059d11101a1b83021085097430230b865f613cd70a6271e7810b56404017317033085609721436510b27404eb51401b393681fb6d0124a131a51275205d9122fe401b2a0f8cb0463410dbc514b80add904df3132fd0ac1904dfa312ee0b9e40267f19b3b3f89a029f82a7b91e83d0344914e8603a18690576b2931f01a0110905a701480601e4d165b204ef24638410c2932703052980888d1022a055160386e0f8b5144d820fc407d7d01c37343be04cf0024f60765d08ba8ad97102920157e7032ddb120613518012e631cd411e5e06948276ab0a4f304f9924a4b1c4ef0742d26bc20576603f8b1b831210af0261ca445a05a2802296178d4206c0269090482e3edda0e2db01bff09e4201eed198131803f3c22d23ee0040f2033801bb3f316ba0223c212d91b03c51a8610adc4d9c10477328c6027da601aa4142a606f1d0e7a8124761aab900c1b0e6d613a960b2aa0986013a34732d105d466bcf700f2017e5b19b17033dd0f671163700ff5d25bd8346bb0103536858036ab0292a19b3b01fae1b0860555b0eec803bcb04fba13fdc003b918510129bf51aff08f11047a50e11e36ace0db7e088320c8ce02be404ef20619c28a0d0af198705603284021f71fdc42728f0585f0497f1db5a14ed5043fa1677600703037950ea38244f730e5e0dd0505ae733d681c3ea03c412670a19ce73f83b3c3e4277d203cbd090b10e9dc02a7230f60044fe5a58f5251514b6e01307115051d5ae064430907613fdc0e54c0b9ba0f276044724126f0bd8906b1d0a23c09c30228f21f99f69058044401e5e5055ee05fb710a50037a83a76e0103828520017ab374672edba014060b7600bed245ae50e75311ffb114cb10e5c0c3b101ee63167307e300217f51aff17d66064122d7970558d0089b24d16088d83632e0a7420d4f006c1d062263f89a00c53121871e3b72c0730a391099b605d502a14e085a603f690674c12a91fffff1df8626880000003189b3275e0000006179037123f8f840dfe3cb15000000774f07d5100000046ce2ec4851b78181785367f000004e07a123600000002c5009964000000a11e0bcaa000002ec0a05b08000003c20800d25690f305a331ef94000006b3b320ca500000143b608a55636241769c06aa6000003b637038f9000000c53503b5f0000045ae60cf24000000f28f02c07000001de63326d6210b20750851aff000000b7a94d4d700000010e707d520576436d71073f70000027d2419ba9000000d6981702986f902a28204bd0000001b8301a02e000000b1d904eb57fc5f78ea81e19e000000891c16002000000322f20ca5436510493f3fc870000021acb0fd8b0000004c55026e0000000ba275995f0000010a4f018a3000001de8f03449132fc0389b0a237000001dc162670a0000040d500c1822a7b80529d0967700000690570c6da0000017d8d0ec210000063625207fb0000046384015bb000000a11e175890705c08ba74681500000095181fb6e00000033a40c183316b92114101a8d0000009a2c113e5000001d95410e86ad8730578a3632f00000061780258400000131e602296235ee217102a77e000000345c0e4a600000065302670aa445a197599b74c0000026b3124b80000000e9350b048000001c48f3f8f8000003e61904085000002a28201aa356a5706f1d05e2c000005200b02dde00000492760d4f728c60145f701784000001680e0622300000031fb0784e000002a7b90ef5300000732d10101000000034f6016b21566201fad688460000008d1626743000000433901bbf18aaf0d9d5048c7000000d08d3f3b800000083c92641600000316ba210b30000051aff5359f000000f8c9021f7369e3273b506a36000000c17219a810000001efd02dee870560ffa889c59000000ec791ea8b0000012f9406cdb0000019b387fc5f0000029c840382400000058c802a725a47401bf0158c30000040d890cf24000001e03c057990907514be90b38c000005aa530488c0000013fc10bfb00000028c612a685000000a15604264000000f8cb127623f899033392a86f000000222304bec00000018e10b9ba03af7162b5034df000001a694260890000015bcc1de63df18e18aaf0708b0000045ae6400720000016d530089b07d500303c32ad2000000797c189470000002c770cf242d7971f5ca2afe700000369980b3ed000000705d0435200000125f7235ee000002a7b40821800000316ba007a1d332503b6120bb500000c7dcc174fb00000273fb04bd1317032f35305ccc0000050d2d12bd3000000e2a30227800000092bf245d60000051b780462900000198130fbc94d4d6052f32e3170000002e2d3632f000000223f1741919b3a3f89a08edb00000079132aa7d00000140320a6ea68fbd03af81566300000639375e0ce00000111cc02709346bb319c81a3150000001e3c090ca000000132a1743b0eec707e2c1724f000002249e040420000009aac128c70000019473369e300000133b106ca00000018aaf0282a94139014a7077eb0000088101044160000001d2e0edef1b83021085028ba00000865f613cd7000001c8f80b56400000317033085600000436510566d00000023ad38e671fb6d0124a1180e0000005d91210b30000000c7e0293110a4f514b806dbd00000132fd0a96f00000312ee066810000019b3b3f89a000002a7b91e83d0000013f4b0181a690576b2930b7ef00000054aa13fda0000002bab0450e4638410c2932703000000888d1022a000000386e0f8b50000020fc407d7d00000343be027d70000003b0d0135aad97102920148b000000b1206132fe0000031cd411c2706178276ab05e7e0000024a4b1864c0000008bf305766000001b831210af00000a445a02e2f000001221c1e874267420482e3edda0000001acf07224000000369213d683c20723ee0023eb000001bb3f316ba00000212d90f90d51a8610a504d73a0000028c602696a000000709f00ee80b9b8120081aab9000000e6d613a96000000547d132fe732d105d4669d4f0000017e5b19b17000000f671163700000025bd8346bb000003685800e3a0000019b3b009b80cf220555b0eec80000004fba13fdc0000017bc20f85a51aff08f11041db0000036ace0d094000000c8ce02be4000000619c28a0d000008705601ffd000000eec826bc904bd00497f1c80700000043fa1566300000023ec0e1a71de8e30e5e014da0000033d681bf26000002670a19ce73f83b3c3e41fb6e00000090b10e009000000f4b1041b75995f525151296700000114761d5ae0000000b1113fdc0a11c0b9ba03e03000004126f06f47000000a23c09c30000001f99f69058000001e5e50392b0000010a5001bf13a76e010382852000000374672edba000000ae420be5345ae50e7530d7090000010e5c09076000000568e07e300000051aff179f0000002d79700c9d00000247260878a3632e0a7420d24a00000062263f89a00000009d01c5952a2810a39104c57000002a14e07f3900000062f504cf8ff996
  else
    0x1df8626980083333189b3275e0094320ca5047c1404a440dfe3cb15014d20774f0992503fc804c912ee5251b78181785baf3046d44e07a142a901bc002c50099641e8220a11e0bcaa046292ec0a05e0905b6f3e760052f4690f305a331ef94021c16b3b320ca500cdd1825908aa364b1e1769c077830705d3b637038f902e381a01a03b5f0248645ae60d04b01d980f28f0e5b4027091f456326d6210b20750851aff08d330b7a94e1f50125e0eec807d521724f36d710a3640280427d2419ba9041ee0ed60196f986f902a28212ea306ca01b8301a02e0282b2871105037803c578ea81f55a0087f0891c160020433b0b84e20ca5436510493f481330a60521acb1124a036e504c55026e009dd00ba275995f0644c10a4f026600421d1eba80360217d600389b0b02e00f891dc162670a0189b40d5014a332a7b80529d0967708a99690570f454052a617d8d0ec2100fdd63625207fb05b284638410e080181a0a20b1c4c70bff608ba746815033c9095181fb6e00bf5246070f7e73223b21141047c9048a309a2c1277c02a411d9542010fad873058453632f02afe0617803cec0135a13a2a030fd23ae12171030f0100e7a041c30e89203dc3073072670aa445a197599c1050742d26b312507c0143a0e9350b04805aaf1c48f3f8f80309b3e6190416305a1e2a28204acf56af106f1d05f81027845200b0401000f474ba5d1222f28c60145f71216c014f11680e07f6b0117b124b30784e03fc52a7b90ef7e0416e732d106ae300ee80bdbf1200815cfd020ea688460b2c808d16271e3010911e5c205b571920f0d9d50c25c045a90d08d3f3b801eb3083c92641602b0a316ba3690e0115d51aff5359f009b813ef10555b369e3273b507a3b00ca80c17219a810cab5025a608b8b870560ffa889c59088320ec791ea8b0292012f9406cdb0b2b419b387fc5f02b5529c84039280719c06a0004bc45a47401bf0158c3013f640d890cf2400fe31e03c160210907514be911ef70c0085aa530493304594187b30bfb001a7728c612a6850e0090a15609870041b81b03c12f9b3fa5d033392d15505c280222305e94010c70a6030b9ba0522e162b50c12c068011a694260890491e15bcc1e492df18e18aaf1e2140392b45ae64007201bf117ffd010d00d4a503bd535a3301d180797c1a564072df122860d0b72ebf51f5ca2c8ac00e2f369980c229054a60705d0435217dfa125f7235ee00c9d2a7b4083660878a32af20a742d332503b6120bb500b2fc7dcc174fb011c327a9309a9b317032f3531648507bfb50d2d13435046d43cb2f029d602151092bf245d6086c151b78046290371319813116e84ddae052f32e31700d7d02e2d3632f0250903cc717e461b8943f89a0ae77021e9079132aa7d04042140320a6ea68fbd042002caf305b08639375e81100d25111cc05a6c358de319c81d3f30180d01e3c0b4b408abf0f6e21753e0f13707e2c1998702dde2249e04e6900f8509aac128c7035b019473369e3

def policyWord29 (_ : Nat) : Nat :=
  0x10940460010410491020800414811400424450601414030900410410810421011410491010501811012441420010820851021801c944317504240504214110505404104204408110504204140129114200504484150104104110105414114104004210508084110115014208105418190705204540129c1421830441c14010810c950608014148115004240608004950305004104328408200514204144128514100725014144508204a0020400424811500414052440814010801410410440421050420454010911411050500414010410420050840410411410424012840498410500460810440810050410455310951410860440415010410821020841414410500424050801411010400810410440421011510410010901810210460455051820815070800414811540425010820c15031500410810540820850510454012900421010540c140104204a1030841410411400420451401414010501810412840820011921450010500411010540420012410411020911410811400424460801414010500410410410421010410451010501410022401624010420821020441454411540425050411415020440410420540821050420455050801410050508424022420411020441c14410400c24050401411010521410410441864070820454010941420830401c14010410891020810414810400424450800415830500410412840821010420454070a11410050540c140504104200108004248114004240504204140109004904105408200105104500109108110505414200524104a4010800450410440c14850440c9002850042081144182405191045501095141086044042101041042102044041481155042405080141541054041041054081505051041103091042005244145405082042003090141081150042401086041505844041042254182005051045001e940810032560c10010810491420440410811400425050800414010910450810440820011910890010501419010540464050410411020901414411400c24420801414830900410420811421020410450410501411012440654010820421021441c14831540421050420415010740410410940821050510410012921410050510c10020410411020441c14410400c20450400411010900450810540814050520458050951420410440c54010820415020841454430440424050840415230500410412450420010420415010901410050400414052410411020901424811401425050a40424410801410410440820010920c500109114280104014140108204a1410800410811410415052448491418401420810440851050911455010540410420540411010410815010400410811400428450441415411511810410440411050550410430900820210441414450820811030941810810500424050860411070540410810540860070520414412940421210450c140604204a1420400410810510c20450400c140309014904228408210119204900109108114105404610104104110109014148114004a4460801415030501420422800420010410450430550810032440824010810411410641c2481154c465050421415050800410411900821010410454412511420050450414020810495020441410410440c240108014900105014608104408240505204540109414a1420541615010810495020801450811400424050840c15030540420412450820010420450012a01410012501f14452410411020801464811440424050440424011800410410440420010511450030910418050500c140108104a0010840450811450415050440418059500420810400850051820455010941420820441411010410825010441490811401424450801411410500450410440820050550410030800820050440414050820811060601c14811540495450860c15050540410422540820010520454010941421070560c140104104a1420901450811510428050800410030911490410440820051920490010901411050540c200124104110204014208114004244504014140705014a0422400421210820454410541410010441414050820411021441c94810540425010420411010540410410840421050910451012921420050459414012410411020441414410440c24020409411011501460810541814050520454050941411830441c24010810c91020820c54811400465010800415030500410812840821010420454410a014100105514244524104a0020801c1481140042405040

def data29 : Table := ⟨2, 9, 729, 536870912, 417586548, 2178710238, 51, 80, 6, 0x340c170,
  potentialWord29, policyWord29⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part29_0 : data29.Block 0 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part29_256 : data29.Block 256 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part29_512 : data29.Block 512 217 := Table.block_of_compute (by decide +kernel)

theorem data29_valid : data29.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append part29_0 (Table.Block.append part29_256 part29_512))

end Erdos1110.Price

end PriceData29

section PriceData92

namespace Erdos1110.Price

def potentialWord92 (x : Nat) : Nat :=
  if Nat.ble x 1023 then
    0x24a006b601d9a006bf004e904eb5043e201354001720094b001ac0fefb0026b045300122803fcb0018b001e9006c801b3e00454002a2007ae0ff8b0021f00595005f007818011a7014260133c049930020f0021d03d57002be01ccc01179012b901b64003b900508004f2005f8003e2013ee014ca10374004be0062800fc30118e00297006a70163a13f55001900130b004490479d00fb401ded0f932052c4004f700545019bf00361011ed03d6b053820035c0006b047f10041f01ac60043f01f7a013e404e7a0020b005dd00f75008390074b0072b0097d014fb001100065300287025ba01110040ec005711282b0047e006960059c006800f8dd011fd01c9701ae3001a000581004af0135b004c504d810113d40a7b004b20027f03ed903fae006e00088d03ff405469001cd012d900443048ff03d570fefd01a3905a9e00718011a6014270061b004d401b40049ad007c60008601ccb004f703fef0045e052f3012170043e003bc001090046c0479d0066c004c701bee01c04003de00506006d8051c4011c00472900f85102e6006c9004c70071e006310050700ffe048bc01707003c1012bb012d70134c0013e013970121f01f5b00f7d001a0002480072b008ff0036c0482206e90003e0012720054004edf001ec0119003eda12ae6011a50073703fcf00a70005bd008461229000954000550f8dc004590124d005ec01f560142701ee400146001bf0026c00af40121600732007000242200134010a9004a9074d40114b01160007cf40801004590070801426005680110d03efc012220407c001ed0132200658014bd0023204be6009ba10368004a5004cb00fc2012a50118a0076a008b6053240047803d56002b30fe5f00f86044260147e1476c001c8011be04798011cc011610479d0496701428001800073a0046f01b580065f051c503fb800bd2001a500125010bb048010048f008ac0136304e09001ba00f2600f231227403d6c015020134100c2b001c1004310091b001a10122800677015be0483f0017e0085c011bb00922002160468201d06027b300441003fb002690079f004c700ad501d981228d0015e012040058f0f8db001e901a0e01524129ca004f20123c002f4007250135a0128b123e0008a70005600752004ca01281001af074d5047290506d0042100431004d201d6a013160147400fb90408300088001d80064601d5400f27014960052b04bf70015c00fb1011fe0024801472006e703fd0009d1003d10137000fba00907004750fe6000fe506e9f00f1e0066b006bd01bc5010bb011ce00afb072cb0047e004c3007400146f005090464001c4b14bc0004af03d6b01413007b5002870480310282014af000a40130200f740165d00461120b40115100bc900430000a10052e0f93000fc30051f03eb8015d500203006ae0071805171001f30479d00f7602f82004b500157010f20045c012170056804e0d01f4a0013401b8703d5701364004860090e043d30266b0021e001e8002be01368010b7007570491b12426004c80133d0136601c96002a9012820165d418c1011a700f2200947012670080e01e3c3f1a0011720007801d9900f1e03ff2001a3014650149504ea80018f0024e004c501d2504395006b600475040e5002140064c001c404d200020a00a84008e812715004b70049703eb300785014270133b0056f014b80017503d56001c30152c0066b0137d00fba05a2e0019800f3b0058303d6a011a7007b6012b211ca900651011a30072f04c01006c6016390462a4934800658001f70479e0121d0070b0f9310151703eb400104019be001b8049a2004c305540007c201ed20012d0019e00fb1007fc002250050c011f404e1c005cc010ff0029e1228e006d8047f101340020dd004b80023c011a50019403fb8010f6015c204987003d20058b00446015030044001c9603eb30796a003bb0023500760011060047e0123e04d713f2f8001a703ed9006b7024f00088903ff304eb6021c3011bb002960094c0069f0131a014cd0172a00219000eb01426002060094200237049ac0479e0fe750041b0021a0051c01564010cc011a600fb40135800108002e5001e006873006a9024820112405835004ca006d7005090057f047290058c00bb600cd70009f008960049301b1d010a8048bc0051b124a30045900476012260133f011bb0121f021a70f92f0045e0052200547021eb0118a0482103d6b14a7000fba0053e047f1013d100478007ea01f7b0076e000f403fce006300246b00f1e1228f008ee00b69001a900110003e50154c00454006f803ebd0170a00141004c700717123e00056c0f8dc011fd07c0b010aa0046a010bb004f000463007ce04d8205067001a4013190077703faa00121012210085b04256004b100150006990057501000008310fefd01fb20046201144011a7044c000434008b701b7c07fb703d57002b301ccc0102a012b50147d050b5005d40007b047970023e009c7002ab04966047f101e3400074003dd0048801d4901150011be004a600d47001400084c004c8102de007730136200fff13ca800f1e010a3012bb01108015030134000819024ab0010b012580024a03eb7005e80174a003cc0780f00143004e1008fa0080103d57013d10105a020d300f1e011a40073806fb20072901d970081749acc000c00058e0f8dc03ed700fba017140243b0137b000950030b0020f0491a00f7d123e001ccc01e720013b000e3005150168d002920125a0116004e1a0011d006bf008533f19e0136601a8003efd01f400019300453011a700112007c200571049000fefa0013601326004f700fc0001a303fd0011ed049bb0048c00317004ba008e5006440180a03ff1055c50045f006bc011bf04796004b1011910479e07f22001cd007400073a0026903eb301c4b051c60060600108014120042d00b2000477102810f8dd04f170018d0022900538049fb0057a03d6b00798014cd001290052d0044300b6f0070d043d30060a058450021d005190085c005370479e005ad01e9301d07001280123a007180080d0063704e8500909128980064700f7d0120401363006dd03ed9012f90279b001c9005880123c015c8011a704963009c34a02100276013650099b0115900164015ff074d50127800081009ff0082604e120044d3f19f010c301c6700160000c0001d204eb5008dd00f2201358048fd001f7004c4017d201cdd006b70147100722073fc0049e001c30137100363007b9008e70fe610466b001940439b011a50075c00223005a70136604b1700471004ce0048f011ed006ba0030401bdf0594100f23005b203d6c016590047500981048031d9fd0074b0072e013020055a004cd0462a120b5013150007f0479d0045901deb0047f010b8005b50467f000b60020e006ae03d6a0135c002c1002d001fad0041b010c20021d025a6005490123a0035113a71004850024c01b8801106047f10133f01011045f100130011a4001c80139000f2301cee007b713a300015d006aa0133e01c880050901174012820775d002420130e00f4304d7f011bb04d7001d6cfffff
  else
    0x24a011f101d9a019f4004e904eb5043e201354001720094b001ac0fefb0026b045300122803fcb001950118a011ed01b3e0045400475007ae0ff8b0044300fc0005f007818011a7014260133c0694e004ae0116103d570496701ccc01179012b901b64003b9006bf00731005f8003e2013ee014ca1037400684006280f8dd019930029b006a70163a13f55001f503d6c005e90479d00fb401ded0f932052c40052501228019bf015be011ed03d6b0538200789003ba047f10046f01bf80043f01f7a013e404e7a004440060400f7501d980074b011bb0097d014fb004c8006530046b025d601110040ec005711282b011a70135a0059c123e00f8dd011fd01c9701b3b001a000581011c00135b004c504d810113d40a7b004b20131603ed903fae006e00088d03ff405469003df017f700524048ff03d570fefd01a3905a9e00718014720142703fd0004d401b40049ad0133d0017501ccb004f703fef0045e052f3019f5007d5003bc0052d0067e0479d0066c00fb401bee02244005dd00506006d8051c4011c00472900f85102e6006c9004c701205102820050700ffe048bc0203f0041d012bb019ce019c40013e013970121f01f5b00f7d00fc3005b503eb8008ff00f740482206e90004520127200f9a04edf0041d0119003eda12ae6011a50121703fcf04e0d005bd0084612290010d3003d10f8dc00f8603ed9005ec01f560142701ee4001d5010b7007890491b0121603d57007000242200202010a900698074d40114b011c2007cf40801011bb0073c014263f1a00110d03efc012220407c001ed0132203d6c014bd0023204be6009ba10368004a503eda019c3012a50118a0076a008b6053240047803d56005200fe5f00f86044260147e1476c0044801a590479801b83011610479d0496701428001800073a0046f01b580065f051c503fb800bd2003e2011a70133d048010048f008ac013630617b001ba00f2600f231227403d6c01502013410479e00fb40070b01316009630122800677015be0483f0041b00865017f800fc3002160468201d06027b3005dd0042a013e400978004c700ad501d981228d001cf01204007190f8db001e901a0e01d66129ca00f7403fb8002f4015c20135a0128b123e0008a70010f00752004ca03d57001af074d5047290506d004c500665004d204d71013160147400fb904083004590044e006b604eb600f27014960052b04bf703d570131a011fe0165601472006e703fd003fb8003d101370017ca00945004750fe6000fe506e9f00f24010cc0121701bc5010bb011ce00afb072cb0047e006790118a0146f00f1e0464001c4b14bc0004af0472901a1d01200002870480310282016f6000a40130200f740165d00461120b401310014fb00430011bb0055d0f93000fc30051f03eb801a0100203006ae0071805171004580479d00f7604909004b50047803eda01f7b012170056804e0d04e770017901b8703d5701364004860090e043d30266b0021e0045401428013f3010b7007570491b12426004cc0133d0136601c96002a9013060165d418c1011a700f220094704d820080e01e3c3f1a0011720009801d9900f1e03ff2001ed019db0149504ea80022601000007360fefd04395008e000475040e5004600078e0049d04f0a0045903d57008e8127150069b012b503eb3050b5014270133b006d5014b80017503d560073f0152c0066b0137d00fba05a2e0041f017cd03fb803d6a011a7007b60178811ca900651011a30072f04c01006c601bb10462a4934800658015030479e03d7f0070b0f9310151703eb400104019be00439049a2004c305540011bb01ed20013103d5701a9d0105a003e30050c011f404e1c005cc010ff0029e1228e006d8047f101b030f8dc004b800fba011b7021fd03fb8010f6015c204987003d200f7d00446015030044001c9603eb30796a003c0002920472a0192f0047e0123e04d713f2f80045f03ed9006b7041360088903ff30676502617011bb007c20094c049000131a014cd0172a00fba00113014260041f00942003d1049ac0479e0fe75006980048f0067c03ff1010cc011a600fb40187900f23002e50072706991006a9024820112405835005ab03eb300509051c604729006af00bb600cd70011d008960058301b1d010a8048bc00f74124a30065f006d3012260133f011bb0121f021a70f92f0045e00707011a7021eb0118a0482103d6b14a7000fba0479e047f101e9300478007ea01f7b03eb30011003fce006300246b00f1e1228f03d5701488001a900688011fe01d98004540076203ebd0170a001bd004c700717123e00056c0f8dc011fd07c0b010aa0046a010bb074d500463007ce04d8207179003bb01319007b003faa0012101221010fa04256004b100760014950135801000008310fefd022da00f1e01144011a7044c000434008b701b7c07fb703d57007b901ccc0fe61012b50147d050b5007700019204797004be01223002ab04966047f101e34004b40051300fba0235d01150019f50063103d6c001400084c010b7102de007730136200fff13ca800f3d010a3012bb120b5015030134000819024ab0016d012580197c03eb7005e80174a003cc0780f0045f011c7009980080103d57013d10105a020d300f1e011a4011bb06fb20072901d970081749acc003e0047f10f8dc03ed700fba017140243b0137b0011900f230020f0491a00f7d123e001ccc01e720022f0050903eb30168d0049a0125a0116004e1a003ba00717008533f19e0136601a8003efd0266d00719004e9011b701466007c200571049000fefa0013601326006dd00fc0001a303fd0011ed049bb004a4004d00479f00a58006440180a03ff1055c5005fb01302011bf04796004b1011910479e089e4004c501ccc0073a012b903eb301c4b051c60060600123014120061a0135700477102810f8dd04f17010a800f1e00538049fb0057a03d6b00798014cd001b0006b900f740f9320070d043d30060a058450118a011ed00999051730479e005ad01e9301df2001280123a008a60080d0063704e85009091289800f1e00f7d0134801363006dd03ed9012f90279b001c90073103d57015c8011a704963009c34a021002760f8dd0099b01c9700164015ff074d501a910011b009ff0082604e120044d3f19f010c303ed900160004f70049d068ac008dd00f3401358048fd0043400684017d201cdd006b70147100722073fc0049e004d401a2c049ad007b9008e70fe610f8dd001940439b011a500904002230065d0136604b17004710066c047f20144e006ba0054d01bdf0594100f23011c003d6c016590047500a3e048031d9fd0074b0072e01302048bc004cd0462a120b5013150012c0479d0071201deb0047f01844005b50467f00424008ff006ae048220135c011a7002d001fad0041b010c20042f025a600f1e019f50048113a710052e005bd01b8812290047f10133f01011045f1001300124a011a70139000f2301cee007b713a30001b1012b701ccc01c880050901174012820775d00242019ce00f4304d7f011bb04d7001d6cfffff

def policyWord92 (_ : Nat) : Nat :=
  0x1100000054205000110000000500480051024700512045005102040010004400110240041420400005020100152040401100450055200010410004001000040050000000540000015600400004000400510043005100510051020200540014801100000414000001150200001500000001004000550050505104040054040000100004045500000912001000540040011102444001014500512044046000140011024004150040000102440015004000110145005501040041004400540004005000500054008001510004005400100151000500600045005500040044001400110040011500500011020000142010000100401051200448510004004400100002000000542040015100140044801000110245004120440051000400100050001102400110220000050044001520480011014500152044005100040014000000420000005402000155005700550044085100430061005500510204001400048016020001140200401500400014004010010040a01120455011000c0044000010120004041180000115001000050041081102404065004400110044041000040011020005142040000100400415014000110044005425040001000c005000040050005000544090005500000005004000510043006000550051020000400004001102400114204000150201101500101001004400512008505100140054000000

def data92 : Table := ⟨9, 2, 1024, 536870912, 132333973, 690294794, 33, 91, 1, 0x8,
  potentialWord92, policyWord92⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part92_0 : data92.Block 0 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part92_256 : data92.Block 256 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part92_512 : data92.Block 512 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part92_768 : data92.Block 768 256 := Table.block_of_compute (by decide +kernel)

theorem data92_valid : data92.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append (Table.Block.append part92_0 part92_256) (Table.Block.append part92_512 part92_768))

end Erdos1110.Price

end PriceData92

section PriceData35

namespace Erdos1110.Price

def potentialWord35 (x : Nat) : Nat :=
  if Nat.ble x 3071 then
    if Nat.ble x 1023 then
      0x3c010dbf901cef168650323900ce10a75c01c7d050c009b2f03a470f5a4007520e4d3033e70512f041550036200c49031350147c00a5800cb70ee400123e0512f054e2012c505719061f60380b196d701d030357607f22085fa0d0550112c0dcfd02f63014071698705e6d16866038570082302ce5007be2504e00b1301fdb018b40125c041570d0ec0086405b5a021f923172053c8035ab084b7012e50ff5a009e6007370157a0cfdc0237a0559e010491559900898089bb02565054be053e107ec30dbf7026ae015ee16866014a7029231559e0512f06b5f004613a5290381700d6f0173401e5703169013cb006eb032790042f18a34031b60263700ee3025fb05348012d70183118796081fb085eb1576700e8b04061013a90b867005850040908b8200d450220300daf005fb07f1e02ed2032f807fe700a94034230049a089330173d0149829ca40116f02777232be00c6f058560052e0d1140186c00df5067290142000853022270079000c680073e46c3e037f9037140173e032900595a084410867716b33004ee0200302ff1037d62522c0075303a010213f010372505207ec4085d701a3701e0e00d37002fe05351005d20512f032bc01494058e70298902f19013fd008f505fe7052fe0516f01df6012b63cd7700c7f026a8027c3025fb036380dbf9031650601800ab602a0e04e9f0196a0365d09b3006a0801ed105144088ea012be018cd05e740132239abe02eee08d4b00f64051700566b012370203e051d00109f0cfdc003aa1a9310111c008970203707f22016e8032cb020b41a32d030f60157901ed80076601c7301d1b09d7f00dea00bed03a4f00aed01f8501d82004e90254e020be0409502f8e01ecd2316a037c305525019d10517c0e25f0093300ba50db4501f040a74d0143904eb001b1e00715089dc016b2059c80591d01bf800d450131616982012f2064d8032801559f037180b06003aa225051037c3051f4014aa01997058c4004c72317205872016e303e2702eee0398405959007b601510002fa0ae7700546016090838d00b630384707f22007160328f008ae080720e0130dbf90222c00b715f00600e90007b10533407fe70170906a0a00e4f08389006fe02195024c700e520531300e885ec6d05880035ab03df4016ee058350969e051d0065d500e880d92e01f2f00e6702846037fa017d4034fe0085d02628001ab0e5740db4a0156300f6002f8e0360b1559f0686a09c1d0175101b98053ce013810dc1a0089d234610300a006fc03134004fa025b3032ad00d150276b00cfe06697014b201efb05e6c00e8c196d7018d9013b11152000bfe0353f0d055051840e5490028401f77010c20133a0386f00f0902258036180127b00b1a01190250460212f07e770d0eb05e74064c10856d00dd4053c800eb70ab9b01f06058cc0ff0d0053c060ba012c500bad06542013ff15668033cf0087e0190a005a30e076036a1051f403f49016671783103b8e025c11559d00c2009be806a2906a0a040de0155e39cdd01cc300f920268902fd203b6239aaf035bf045ae007730842300e80013cb013220db49061e2018d90517015766015fc090f803f34012df0a89e01e0e17460006a30318d0317400f2800cde03d4e00f1207fe7002e023a390d14a00ba9014fa014ab0f284060ce014d6232bc020a60200405067031c70d3e200b530f0b502b0300cde0272e00529033080938f00b2c04b8b00496085f70244900be607ec701e2d16b330162a008ce254eb00fbf023d82522d0360703510001f5053110338f031c801a4c015e500864052ff00df80124d00bc73d08200f9503c22029890969f014240db49020b8052fc01f0e028f0007d6033b03cd7b02f100a46d025b100991110640db4a015d21686701fd00106d011bf096d101ca70135d0098700e0f08867014c9014550637302ed20146f39abf39ab005cc700f1f060e10048e01f6d062bd014db0183005e8907e77010bc014c4091ef04a54033a6032cb0d0571a32d025bb0dbfa0207300f60168650103d032b009e5f00655088d900bde0cfd901ee8020fe014650cfdc007cc02f8d0056463fe8020c700ee90159501f060279e0969f054e363fe903166023cf0531907e79035fd0055e0dd6100733007c405bb1036a10867601ec0006c6012d400df4037d2012560248e09b300060325052012dc013fd04520006fb03e0d04084052f423451004940a79c010f307e79076b300e8002f17025de00de2012ca008670ae4300ce81559909fb203e6d042680d057053e20e012005ec0222802de916867028ed023f909c8801eae00e6e073d00d0570514308a1f003c704ecb00b3e5ec8500c5f037bd03dd303165064fb05af100ee40969d024830db48065d405e6c08b3b031660916a0064b00b19035d3022190208707ec301cd50e063004f31686400f0807f1e1559e020a709b5e00d1103418053f903390085d60db490cfdc237ca0082c0f15701eb601e3f0373e00eb80517c0272c0035c014d4003a42b12201fb900e2401a590079007f3603ec5014c72b0ec021830365d0dcfd01d2c0234b009de066490080a0038b0365f01ca803a5a0123b0079a0258101e0e0199402113012c00137000ba4055f803495031c7102b60053a00def0ff0d012c40602c0074102bfd016b301cef03b860319400716065cc0108003790011041d6bd01eba06b5103d2200f921559d025d10365d06a2700d680223d01ec30885739cdf004ae018b0050080166039aaf020a8035ab03df6012f9023060051708b9b0095b0cfdc0154c00bde1576601df001ed503e6c012da0f78b0a89e07ec30132500bb3168c3006c101431051c60086a0686909b3000b6c0d0570052a08892026820243d05edd04085232bd017722316a0506600c0b03b8f0d0f1026740e29301e2615af504dd207f580938f00cad0137a080ec01a2b01f0d006cc25d3e04d2400d7c01667020e00328a01000032802522a0249600c410327e004c4069b6005d205c46009fe0116f0533400c5f00c6e03873002c50126604cf3058cb01ee8016f50db4901ed705343012ce07e793cd7a009120181b3cd7b03290086b3004b905a4300b7400b281686700c29025c01575d00a5001d090087206a050612b07ec4014c80db4a05f3e046770540a39abe021ea03d7005ba403df505cac006c10db5d08888009250602801fb20516f1597a012af031ec0020b1a34e0100802631026fb011c003e3c0211500b170184000b690344e09d6a09b3001ae00119b11e6c021ce012b20cfdc02114014d4232bf030b2026a600b8b054f100cf5012370969f04d210db82031c205e6c053190160c15667030eb07f220d44b04d7c17043012e402eef023d001eba00774040520061500a34001b005abb0856d00b7100f1401ec4036eb0db4a0d0ec0408204d21039f223173037c20857900590107a301e60009c1026b0006bf01fd30105a014920171e01da1033ad05ba501e460d05604d5b0e012015ca0272303734006f60216a027401559e0a069005ef0245100e11037c30968f017d0014540619a0088f0129500535fffff
    else
      if Nat.ble x 2047 then
        0x17000397802838025b305bff0ee42009b90272b0669800cfa0571900a581986500dc0005b00357700c2c03e6c0355c002be038730134d0dcfb00c2c00d951686700c9d032b202326013bb250500118c0123a2505004e280415700881058d402fb200bb223173023160338b0ab9b02ed2012c901ca20ff0701d2702653025c7032fe02d5b15f18030ec089bc00cb6065cb0200e080730dbf80095b169bc064ac00e2802b2a00938020c109be900f0504ef4007e339f8e00b7b013120324600576050df03b630082e0274900b2103df608425058350534900481187960158000dfc090d2039b801def090f90155b039af01e140a89d0351b00bda02203013de16863032ec02741032f90094909b2f03a46017e9089340143f29ca40514001b9f028d600ca500be00205d005d3010610043b1c7740512e013b600ae600979057830330808b461566503611080ec085f90162b0595a00517178d4009e80042302003008ec00ff3023d900b1c01b8b01b890327c01f9a0128b085d70140005be101fbe018b605353008c903873035aa0856d058e80035a024f601e600159a0600e00668011b9028f101cdd01029008e13cd710581d037f40368a08677022c50cfd901ed302a0e01abd1575c0512e09b3d06a0900dc50a59707e770085b0db4a014e004084016bb00733028b600ad3089b20207c0182f02dec02f1111a090191603122032fd00e521597a091f1090f9016e902f5a1a32c007c40089a01c92009b4020e9168660239301eda005b209d690133001596020080512e08cb7080b0020dd0409702f11232be00c6e016f0055260512f0e28e00df5022f501f7f014070254c023cf0094503a5500aa6170e8036b00124f059c801dc4034c2086b1013a5169850512f03cdf037d6024d1037a201b8426a4600e77007fd061e100b620db4903e0d006f40202600b5c231710530e013ed04a9d0512f1003c02f1800d110ae7901377010480ae470274d038470037606a9c026a70231f080cd02fbb012b502229006cf02f460043d5f0020199802399019c803a47020170583004e98021960512f0619a01321014705ec6e017c50567b0585501e230f0030512f04d200db4900c3e00fbd008d90d92d00dff016f0017d5007e50f87e0208802078086750084401ed816866168660360c0071e0a0e100b6e011bc028d601dc403def085d703d410145d009232345f01e9702422025b3035ab0ee420581e05836067df007360db4701f0402375196d7010ce1151f009f7031650353f054be04e710365e0060700ae9006c2252c00517001350022c20512f0167c03a72018e92504d0220b015270199703165064c10051505c3f018c5013c40accb01de50d23400df0004b90146d015a505fc50137d04e4d157f800df4089d80132a015ca0e07700b230201a0dbf8021f917831004dc18e920138f0328909f19007f3009e80223e0178501e2d0042539cda00fb0035a804c3e00c6f0349e092090856d0842500df509732051d00db49061e300aca15c3b00c640129d094c6035ac0856b0f78b00610046b1003aa169e001526023900169c01e0e03821069230087b03be102fa4053df08894085d70f28301ebf232ce0125c0098b020250512f05bfe03b8f0078a055ae003b00dc2e00dc203ff903ba205170156710138f0243d085f8026ec0d05c051840319916b33004f1254ea0121c008200246d016bf013ba00e790052d01dc4004cd3d50900d5b019e100b2e0132203ae900d51025623d086051700206c058cc00f33017ca00b6d056790088100338028f0007b2030eb0181b007e5054bd00fb208071051d00221e015f30074f02b1602a89023fc096d200c7100dcb06a0901f72088680050b060d3016f600bd9015e401e110082d03d710135c01e0201337644e9013cb085d80199c01f040354b062d4027c0091f0006f904444018fc0f78c1a32e014b90211c04a60012c8168660517002740035c604cf400dfb00526088630054a0330a02bcd007a6043480151600ca600ce1020c305067054f2039cc0279f007a963fe900cfa04d58032180132e08b4515668019cc03df2002750d31a00fba00e81086760dbfa16986038131686703800007b2023dd0360700c032505200c22046d10344a03974045e800e050189503b2301d2b0512f002540f7df034730147302f18051d1016ab01fd40239b0ae4500e0000923033af0171c042c100e410e02f008170084b02229014e601ed20216a00ac0025bc0328c09b3a0137a04cf4051440121c02197017bc0316a5ec870081100d715ec6e025b3064fb00c130987b01fd1018da0db49007d6031220957601f940077d00c76090f3033a603b9b0208705185086750dbfa022471686401362027c103795032fa09b5f00463057970cfd9016c10a26d00d570190704155022210225f004360efd90090f00b7707a29008d907033054e200853029100066f0537b196d71566807f370087e2b0ec0078c0220f03e04051d101379169870143b07a3c01249032b101edf0194603a5a0318c2505001832085d801ab000f77040840534e03978058610318d1030c07e7900a6904de8013e600d0f0114f0087701382002fd0e02b1559900fb5008b2012df02fe1053e2036390dbf603d5c021851686600c931559e00ded06e9600cd100335022a80045004e27014cb008dc04df8008b40146e0328c035d9035df031c708425018810203e08b9c00d03020e205efd032fe15766004400411e017fc00c970f78b00bfb0206508b8200a320155300b3ea457207f1e0512f0686a0360803ada03d9d01f8608893031dd0e4e50cfdb04098232be00979058bc02a65008d2097220318d05835066980040a00bd60092b15af400cc303ae6019d801e4909276017d7059c8051830073d0dcfd16b33169880328a01e4a2522a00b230097b05c28013e8018e825053016ef0856d0135b05bc2005cc00ca501e232316b03af203c1403985058cb01f6d0ff0d013be009e10534407e773cd7a01cef013f201f00033a6015c9020da00461055f00041f0719c05e6d00b7a025c103279065fb048390170a06a070cfd9028670885601bef06132008c839f7302ff100786044a70090f0856c054b7003d401bdc0118b0db460cfdc007f30563407e79092d80219d017d51a34f0089a04d661a32e0867603e3c0022702543016d2014200344f01e4a0087a03a8400dcf01e2a00a0a11e69025320170201536052f500f042316a025b3054f207e790d0f1025fb066990db8200c4906d2407ec40176e15667155990243c089dc02f5a00d4c00fec1704200da1009bc01691002e603824032a00225904b7400df8032a92505225053036eb006ca042ff011ab03b1f096d3033220256103863053130326d00b5e0ff20017b8014210200205e6d0ae4607e7915668033af00b150858f0328f01dc40e30001c8f03734006350512f0270207f1f02342051360127b0137300c849bc6707ec400d42014540cfdc0161905b9c03b639bc3f0246705ec703df50512f09bc5003da0a5f601d3d013d80957600be2027bf01879003da0344b0093d0f789028d7
      else
        0x856c0d0540629f07ec70dcfd00938169870247402f8d033c10124e2504f012ce00e880528b04d5b013fc0152b00c9502113006cb1130d0274202ed20359a05ba5084b60d2350298a0ff0b0856e0100705fc700ede02d5c01da2193b6017e700c08065cc00e9c053e10201a005110554d003c5168650856d01329026e9012ea06b5f00a110058f39f8f0213d0143239cdf05e74050df003650421b021aa00eb703df600a3700ee309732014e600a68011a818793025dd00ffb01dfc030ec040600856c032cb0a89e012e408b810155401ed9168630209f08f25018f5011000a1000856d0341805c1b01598016990055b29ca30095902faf0111b00715057de05bff014020d0f10209f066980dc310db48057b300737156640048201c3a0a21505ba5014c60d05d01fb804de1006b416b31020ea00f2801401027412522c0165309b3003be9007ce2505204e27014bb05c980136b0535200d5f01e16039c503755031c70206d00cb901ee8002cb3cd76017e201cd7012330856d01df50345b07f223cd77016cf020d90807301e2d022ca0022506b64014af00dfa1575c01f5d0365c00dcb00b2b04e6302eee088540133a037d704085012b839abe04cf4039ab089b301298054b7058340969f11a09004190da1f04cf401f0e1597a0075401ed40444502f10010450090a1a32a00bdb0db4a02fe901eb901a5803efd1559f09d69012ce03a4e01870053ce08cb70070304a8c01ac4030b424106027422316a0506700e2002749011c90e25d013c7014e403d7600b7c0a74d08b4601803034af00933089dc0d31c0d056034c200d6f169850085300f6003f920856e0327f0240a006320a574004652505001744021f20db4a017e20439d01f7d00f2623172021ab035d50856c01f171003d00bbe0b078018af007320108c025b007e780092300cf705c30002805f47101615036a1012de012b10213201f58031de5f00601a160513609b3c008fa02088004cc084ea00b5f005950619a0060d052f400d72006e1037550132103df30182f0124b051b300d7e065d503ece010cb0d92e003ba01878090f803e6d0f87e00376088e1022590076801ef700c0100b17027c201d050235601c7d28391016fc0d5a003e3b04e280dc1a01a4405edd2346100b9a03134017e7050670ee4300882069ce02319020500db48017e205e6b0537b03170009130038b1151f006a101f0d0574800d7d0e5480137a015cf0230e00b48037e7032b3020a70167d00d252504c009d50359d053b0012c10d0eb0408404cf30290500461053c701bf100f430d235058360ff0c011620db4905fc700d220559d0274c0079009760015450e17f0237e021460263200bf402509021d9008cd0858a0043b44ae902d6601ca800f5d017e9040dd04e5f014c939cdd015a9013860146f00ba403530012560906a009930088409732013c1012c4020e2006f4028230254515765016f00359d0856c015930a89e0206602114169e200bc000dae1686400f920382100c0608fd400c6d00bdb053df00d42013880e4e600be70076900e4f232b902e64058db05bff0856d0d3e205a860969f0dc30015a3022260246f0531a15671005ce092da034220085f0d95c0160d07ec60dcfe00b050104800326254ea006cd0081a03618009400349d018e900eab04ecb014c201a3705bc40408403aea007363d0850124200c0b024b201830029890ff0e02d41036a502ed2052fb01aa600cd4033f00232a3cd7a01e7b0d05708072008d30dbf802213020df02b17022f5097010316501fea0342c015aa0058e0289e004ec015fb0068a088f10317200e7100992016f005cc60856d05af10583202444051d00db49021d20354b00dd80921e014ea005830444400511032cb04d6700497031eb00c4f01ed70238100eb802741022f809d9d02f6700a88088650098e01d21085d60db4a04349001f40313d02f7101ec10560c0139e014010d0f200e98014890063463fe203f880257d090d00274d035fd05bf503e6d0d31b023d60591c031980dcfe16986005c5039250512f00387155990230009b30032aa0119a021fe002aa0451e016f902bf208137010ff23450029c60338c0856b004d6059580ff220ff0e016ac00c3f0ae440125a016a2032a7016f007f210859004d210cfd901ccf0e01000dbb01ecd01f9916867028c305bc50224f09b3c00c3f06a0a01f7201ec30255b031655ec8600bd504d2107e7902422039ab05ec7011ca0194c002580e24f085d801e8f035640237508b3b027c001df0090f703165034fe0f78b04d5b0867600c2f1cf8601b51006bd0293b0051b1559e050c00060607e79009e9053cc0330a0178901c1f03165237ca00e1e00c0b0efdb01740032ac0ee430d0f20703300274025a704d5804dd30537b00c8801803035bf00edc00cc40049a2b0e900e24050780137d021f90234b1686700ff3032b1031650361700c290327f250500178502b4d03a7802fd6067850317200f16231740095d016de00a1d102b50139a01ee801f8a0048005fd40237a011f40282a012be033cf089bd0856b030800044f0e7440081200b870d380023ad031dd03603035d102bfe004b106a270500b04d5b04e27085d839cdf032a0040850146f008b739aaf025b205ba508425008c308bf2017370856e02a6e03f88010ca085ec01d3b016f0007f51740a0397400f1e02081031990132502256020ea1685f04cf303d4d032fa012e003adb0071a112f600f3c0213d0e4e5016f905edc027780118002c92020b40506400ba400f1e059e100b7b0e29301e170254d15af5007180938f15667030ec09275007d4056b602df7016140dd5e0055b015cf0204901f5f00daf0088025228019460856d01f2401f730640b0a5bd0db4a05bc400bc8052ff03c832317403b3c0131f05a8c00a2e02d3a121e0085d80db480605c00739017c7004be3cd7900d2105ba50263d04cf4086b2037ca012b6021f70163e1686602a0f02741065fb04cf406f2000b6e007da033c00330a014c8018e6012ab0915d0024c39abc0259e0375508880039730587a020c004d210db4804d5905e89033180856d092d8012671a52100cac0134d04d6700ca40211301579004e402891004a011ebf00bd301ffe008ac00b6b01ac30243703df011e6d0414c0cfdc04097012b700f0500d9d05c7e0154f005b10d0f2012c20969e00ba60041c03f87006f305318039b800e440244b017660d31b059c804e71170440083401ec01698601eb90382500a9b0368f00b32012ce0338304cf400eaa051f5006f8017ef006469c22600ca502ae002a10025b30857903a820d2350ff210173d025dd00ec105fc80ae4700b60034be01784007e2090f0039740d0550812c00b7e012b1003b3037330092c0856d03c71021ed0a0690178a009f301f710126b0885602197017e201619021ee9bc3e00b4e027110917300ba805af00583501f700912d006f6065d303188025b0027c015668090f701e110856c0f78a0220f07ec2086760162e16865008d70a75d01420017e30673901946009c001b9900e8b0334000315164f0017ad00620
  else
    if Nat.ble x 5119 then
      if Nat.ble x 4095 then
        0x41570d0ec008b705b5a0234e23172053c8035ab084b704f170ff5a022f500d2f0157a0cfdc0237a0559e0104915599008dd089bb02565054be053e107ec30dbf7026ae01a421686604d42029231559e0512f06b5f005de3a52903817013ff0173401e5703169013cb00bbb0327901c8e18a34031b60263700ee30565c05348012d70242c18796081fb085eb1576700e8b04061013a90b8670231f005b108b82011b302adc00daf0062f07f1e02ed2032f807fe700a9403423007ac089330173d0149829ca404dd302777232be00c6f0585600df30d1140186c0177f0672901420008920222700c7400c68007aa46c3e03855037140173e032900595a088380867716b33009260200316867037d62522c00a5a03a010213f020e42505207ec4085d70380201e0e00d3700d0005351024220512f032bc0856d058e70298902f19013fd00b1f05fe7052fe0516f022940199d3cd7703165026a8027c3025fb036380dbf90348c0601800ab602a0e04e9f0196a0365d0ad2706a0801ed105144088ea0856e0197c0625e0132239abe0339c08d4b0177b051700566b012be0203e051d00109f0cfdc0044a1a93101438008970203707f22016e8032cb020b41a32d035d0015790298200c0001c7301d1b09d7f0316502ed203a4f00b8501f8501f7b0075e027c6022a40409503fe6030962316a037c305525019e40517c0e25f0155700ba50db4501f040a74d021a704eb001ee90154c089dc016b2059c80591d01bf800d450136316982024f6064d8032801559f037180b06003aa225051037c3051f4085d802039058c4008282317205872016e303e2702eee0398405959007e3015100071e0ae7703f88016090838d027420384707f2200c790328f009eb080720e0130dbf90222c016705f00600f6400cc20533407fe70170906a0a00e4f08389006fe021950265300e52058980856e5ec6d058800365e03df401bce058350969e051d0065d500e910d92e01f2f00ebe02846037fa01b13034fe0085d0262802f250e5740db4a0156300f600336b0360b1559f0686a09c1d0175101b98053ce013b80dc1a0089d234610300a01f41031340055e029a60360e00d150276b00e8906697085d802c5105e6c00ef4196d7018d9013b1115200142f0353f0e35a051840e5490059c01f7701860031660386f00f6002258052a30127b00b1a01ad925046033a308a540d0eb05e74064c10856d00dd4053c800f3f0ab9b03973058cc0ff0d00c1e060ba04d590218906542013ff15668033cf00f160190a006350e076036a1051f403f4901ed91783103b8e025c11559d021ab09be806a2906a0a040de017d039cdd03c6300f920268902fd2041f239aaf035bf045ae00773084230174e013cb013220db49061e2018d9051701576601f59090f8042a80216d0a89e01e0e174600090d0318d0317400f2800cde03d4e00f1207fe70079c23a390e35b00bc1014fa015880f284060ce014d6232bc020a60200405132031c70d3e200b530f0b502ffe00cde0272e01155033080938f00b2c04b8b00541085f70397400bef07ec701e2d16b330162a00a1b254eb0104803a262522d0360703510007fe0531103513031c801a4c015e500864052ff00df80124d010893d0820108a03c22029890969f014240db49020b8052fc01f0e028f015668033b03cd7b02fad0a46d02c7601eee110640db4a015d21686701fd00106d011bf096d102638022a400ebd017cd08867014c9014550637302f700146f39abf39ab005cc701892060e1009e004de8062bd014db0183005e8907e77010bc014c4091ef04a54033a6032cb0d0571a32d029d40dbfa03a6c01818168650123c0596f09e5f006e2088d900bde0cfd901ee802326014650cfdc0086d02f8d01e0e63fe8028ad00ee9015950236b0279e0969f054e363fe903166023cf0594607e79035fd00e260dd6100c97007c405bb1036a10867601ec0006c6012d40123e03b8e014ae0248e09b300060325052012dc013fd04520015b5042a704084052f4234510054d0a79c010f307e79076b300e8002f17025de00f83012ca0092b0ae43039b81559909fb203e6d042680d057053e20e012005ec0222802de91686703d9d023f909c8801eb504d21073d00d0570514308a1f0064a04ecb02ed45ec8500f1b05af403dd30370a064fb05af100ee40969d024830db48065d405e6c08b3b0370a0916a013e201c97035d3022190208707ec301f290e063007ba1686400f0807f1e1559e024ae09b5e0135003418053f9038dd085d60db490cfdc237ca00b3b0f15701eb6054650373e00eb80517c0272c0050c014d40056b2b12201fb900e2401a59022f807f3603ec5014c72b0ec021830365d102e301d2c0234b00ce606649014200075a0365f020ed03a5a014e000a6e0258101e0e01994025ec014e20137000ba4055f803495031c7102b60231f00def0ff0d012c4063280080202bfd019e50201303b860319400803072ed0108003790011041d6bd01eba06b5103d220139c1559d025d10365d06a2700d68022ea0512e0885739cdf01045018b005dfe0856e39aaf020a8035ab05535012f90230601ccf08b9b014070cfdc016ae031651576601df001ed503e6c015c40f78b0a89e07ec30132503165168c30512f022ea051c6009580686909b3000c730d0570052a08892026820243d05edd0419a232bd019862316a050660316503b8f0e406026740e29301e2615af504dd207f580938f00cad031c8080ec01a2b01f0d00bdb25d3e05bc300d7c01667033630328a01000032802522a027b900c41045950116c069b60089905c460512f023010533400c5f00fb8038730041c0126604cf3058cb0512f0274a0db49021eb05343012ce07e793cd7a031650181b3cd7b03290086b3017af05a4300c4f00c381686700c29025c01575d00abd01d090087206a050612b07ec4014c80db4a05f3e046770540a39abe0236403d700670603df505cac0077b0db5d08888013190602801fb20516f1597a012af031ec004f71a34e054be02a34026fb085d803e3c0211502ed40196300c630344e0a3ca09b3001ae00132f11e6c021ce033410cfdc02d3d014d4232bf030b2026a600d11054f101df6012370969f05d060db82034a405e6c05319017f915667030eb07f220d44b04d7c17043012e40335f023d00208201c8e04052006d800aa401e2605abb0856d00b7100f1401f18036eb0db4a0d0ec0408204d21039f223173037c2085790087f107a301e600126e026b0008d1033ea0105a014920171e01da1033ad0670601e460d05604fda0e012015ca027de0373400c990216a032d01559e0a0690131f0245100e42037c30968f017d001454064c70088f0129500657fffff0403603bd4069870d0f209bc50625501329065d404dd2095750856d15767090f800e0410002033ac006550a19c04d240dbf901f7d00b710300e007a80a75b0209d07fe7051670090c0f5a403df0013880db4900ba80415423462232bf02839008f40ee41006550170a0316a01ee8054e10db4800f30054ec00d24196d500a68037fa04320
      else
        0x15f18030ec089bc01099065cb0d057080730dbf80095b169bc064ac0114f02b2a00938020c109be900f0504ef400d8539f8e0230601495048c205e6d050df03b63012fb0274900e9603df608425058350534901dca1879601580016ba090d2039b801def090f90155b039af01e140a89d0414300bda0243e0cfdc16863032ec032c403d6401cec09b2f03a4601f17089340145929ca40514001b9f028d600ca5014600205d005d301061008d71c7740512e013b600ae601cef057830330808b461566503611080ec085f90162b0595a007e3178d400a3a007b20200300dbc04cf3023d900b1c01b8b01b890327c0d0570128b085d70149505be101fbe018b60535301d9c038730443c0856d058e800d60024f602c51024af0600e00668011b9041ab01cdd0102900bee3cd710581d03a1a0368a08677022c50cfd901ed302a0e01abd1575c0512e09b3d06a09016350a59708ad2051700db4a015ba04084016bb0138e028b600dd5089b20207c0182f02dec07ec411a09019160339e032fd016ce1597a091f1090f9016e9033c41a32c020a80101e01c92009b4022d6168660239301eda005ce09d6901e1f01706020080512e08cb7080b0020dd0409707ec4232be00ec601955055260512f0e28e00df5022f501f7f014070254c023cf0094503a5500acf170e80445301264059c801dc4034c2086b1013a5169850512f03cdf037d6024d1037a201b8426a4600eec0157a061e100e8b0db4903e0d006f40202600b5c231710530e01a2104a9d0512f1003c02f18014b00ae7901377010700ae470274d038470077306a9c026a70231f080cd02fbb012b502229007b702f46004a85f0020199802399019c803a47020170583004e98021960512f0619a04085014705ec6e01bf90567b0585501e230f0030512f04d200db4900efd00fbd00cb10d92d00ffd017d5017d502eee0f87e020880207808675012b201ed816866168660360c02eee0a0e101e2603166028d60203403def085d703d410145d009232345f0202802422027d708ae20ee420782505836067df02eef0db47025ed03328196d7010ce1151f00a48032620353f054be04e710365e0060700ec800cee252c0051700141b022c205ee90167c03a72018e92504d0220b015270db4a03165064c10143905c3f02364013c40accb01de50d23400e2f011660146d019df05fc50202b04e4d157f800df4089d80132a015ca0e077037c30201a0dbf8021f9178310058118e920138f034ff09f19007f301432023710178501e2d0042539cda021b7035a804c3e00fd40349e092090856d0842500df5097320759c0db49061e300daf15c3b015a10318d094c60361d0856b0f78b00c1b046b10082c169e002136033600169c01e8403821069230099b03be103352053df08894085d70f28301f36232ce04d5900e1e020250512f05bfe03b8f00965055ae0040a0dc2e00e4603ff903ba205ecd156710214702f5a085f8026f70d05c0753b0319916b33006de254ea0121c031c80246d016bf0164800e790059e01dc400cf13d509017f0019e1014d00143603ae900d51025623d086051700206c0e45a00f33017ca00c4f0567904dd200878028f000a4903bea01aa6007e5054bd00fb2080710759d0221e015f3007a102b1602a89023fc096d200f46012d206a0901f72088680065d060d3017020237c015e401e11008ca03d710135c01e020138c644e902482087e00199c0223a0354b062d4027c0091f000cd8044440856c0f78c1a32e01cac0211c04a600cfd91686605170027400360904cf400dfb0088d0886304d5b08a5f02bcd0db4a043480151600fb900d850214905067070a6039cc0279f01e0e63fe90856e04d58032180132e08b4515668019cc03df2002840d31a0130500e81086760dbfa1698603813168670380001e16023dd0360701523250520107b046d103bbc08e42045e800e050189503b2301d2b0512f005550f7df034730147302f18051d1016ab020ed0239b0ae450123800d82040190171c042c100e410e02f0139d0101b02385014e601efc02d6b00c93025bc0328c09b3a0856d04cf40514402f8102197017bc0316a5ec8701f0e00d715ec6e025b3064fb02f110987b02cb9019b80db49007d6031220957601f940077d00ddf090f30637f03b9b0208705185086750dbfa022471686402f81027c103a69032fa09b5f00e23057970cfd90204f0a26d00d5701907042d2022210225f014a50efd90375501c9c07a290d05707033054e2008530291000f610537b196d71566807f37009342b0ec0136c0226f03e04051d101379169870143b07a3c01249032b102d330194603a5a035df25050031ee085d8020e800f77040840534e03978058610318d1030c07e7901d1104de80180300d600114f008770138200c510e02b1559901137008b2012df02fe1053e2036390dbf603d5c021851686600c931559e00ded06e96013b900d7b022a8006c504e27014cb008dc04df800af40146e0392f0363c035df031c70842501bc30203e08b9c00d03020e205efd032fe1576601ca30411e017fc013d10f78b00bfb0206508b8200a320155301364a45720856e0512f0686a0447103ada03d9d01f8608893031dd0e4e50cfdb04098232be03166058bc035e707ec4097220318d05835066980075300bd60099415af4025b003ae6019d80288709276017d7059c805183033900dcfd16b33169880328a021a32522a01a5b0138905c28013e8031c425053016ef0856d0135b05bc20067f0145801e232316b03af203c1403985058cb0298b0ff0d015fe00c9a0534407e773cd7a01cef013f201f00033a601c1c020da00461055f0004e80719c05e6d00b7a025c103279065fb048390170a06a070cfd90286709de301bef061320090839f7302ff1008cc044a700cee0856c054b70074701c99012290db460cfdc009df0563407e79092d80219d017d51a34f00bab04d661a32e0867604112004de02543016d2017160344f01e4a00cdf03a8400dcf01e2a00c2011e69026680171d01536052f500f042316a025b3054f207e790d0f105836066990db820108a06d2407ec40304115667155990243c089dc02f5a00d4c00ff417042011b102fb10169101e2603824032a00245d04b7401091032a92505225053036eb02555042ff019eb03b1f096d3033220305f03863053130326d00b5e0ff2001d06014210200205e6d0ae4607e7915668033af01e260858f0328f01dc40e30001c8f037340066105ee90270207f1f02342051360127b0137304cf39bc6707ec4015a6014540cfdc0161905b9c03b639bc3f0246705ec7095570512f09bc5005960a5f601e89013d80957600c93027bf01879005590344b00af00f7890297d03c010dbf901cef168650323900ce10a75c027eb0513909b2f03a470f5a40075d0e4d3033e70512f04155007c200cfb031350147c00a5800cb70ee4001efe0512f054e20166205719065d90380b196d701d030357607f22085fa0d055015b00dcfd02f63018891698705e6d1686603e410136902ce500da02504e015f501fdb01af604d21
    else
      if Nat.ble x 6143 then
        0x94f39f8f026a80231e39cdf05e74050df00b6d0421b0256200ec603df600a3700ee309732014e600a68017c0187930266f00ffb01dfc0378b040600856c032cb0a89e016fe08b810dbfa01ed91686302db108f25018f50191b0a1000856d0341805c1b016a2016990081229ca300e08035140143d0097a057de05bff014020d0f102d9f066980dc310db48057b300e301566400c20027020a21505ba5018bf0d05d01fb804de1006b416b31024c000f2801401039e52522c0316609b3003be900c2a2505204e270222205c980136b0535200df002386039c503755031c7021d300cb901ee8012493cd76017e201cd7013f30856d01df50345b07f223cd77016cf020d909905020a6022ca0099406b640199200dfa1575c01f5d0365c00e0700c6804e630339c08854014d0037d7040850142139abe04cf4039ab089b3014f3054b7058340969f11a09009740da1f04cf402fff1597a007540235e0444502f1001045009851a32a051d10db4a02fe901eb901a5803fd21559f09d690144503a4e032b705a0108cb70070304a8c01ac4036bb24106027422316a0572500e20027490206f0e25d01ab2024c303d76014cb0a74d08b4601803034af00bc6089dc0d31c0d056034c201625169850318d00f6003f920856e033120240a007c10a5740054a2505001744021f20db4a017e20439d01f7d0133723172021ab035d50856c01f171003d010730b078019a6022f801253025b007e780097700cf705c30012585f471016ca036a1013370198d0213201f58031de5f00601a160513609b3c00971020880062f084ea031c8005950619a00792052f400e06007ea037550132103df3032b80124b051b301014065d503ece010cb0d92e01420019d2090f803e6d0f87e00d6a088e10225901f4c01ef700c0100b170310801d050235601c7d2839101ad80d5a003e3b05c930dc1a0208805edd2346100f62031342316b050670ee4302f5a069ce02ede039780db48017e205e6b092aa0317000913005c91151f033a6031f2057480512f0e5480137a015cf0230e02f5e037e703d16020a7016b20512f2504c0cfd90359d053b0012c10d0eb0408404cf30290500461053c701bf100f430d235059680ff0c015290db4905fc70512f0559d081c2008ab0976001ac60e17f0237e033430263200bf4025b5021d9012150858a00bd044ae9034b501ca800f5d05287040dd04e5f014c939cdd01a1401386052f500ba403ebe013cb0906a07e79012e009732013c1012c4022d90076502823025451576515599038120856c015930a89e021f902114169e20512f00dae1686401061038210147c08fd40110d00bdb053df00d42013880e4e600be70076900e4f232b903b35058db05bff0856d0d3e205a860969f0dc30015a302226060330531a15671007da092da0342200afb0d95c0160d07ec60dcfe00d310104800812254ea07f1f00a2b03618035ac0349d019bc0210304ecb014c201a370df980408403aea00dc13d085020eb01e99024b201c63029890ff0e02d41036a502ed2052fb01aa600cd4033f0058ba3cd7a01e7b0d0570807200e680dbf80288502c9f02b170242e097010316501fea0342c023de006dd0289e004ec015fb01545088f10317200e71009920171305cc60856d05af10583202444051d00db49021d2039fd00ddc0921e021c6012b704444005d0032cb04d6700639031eb00c5701ed7060340139202741022f809d9d02f6700a88088650105b01d21085d60db4a04eec007730313d02fe204e3a0560c0139e014010d0f200e98014890094063fe20d6d605162090d0032dc035fd05bf503e6d0d31b023d60591c08a5f0dcfe1698601e0e039250512f03974155990230009b30032aa014d7021fe0033c0451e0258602bf2081370517023450029c60338c0856b026a8059580ff220ff0e016ac02ed20ae4407ec4016a2032a7016f007f210859004d210cfd901ccf0e01000eeb01ecd01f9916867028c305bc50224f09b3c0517006a0a01f72023850255b031cc5ec860154004de707e7902422039ab05ec7011ca0194c00b320e24f085d801e8f035640237508b3b027c001df0090f703165034fe0f78b04d5b0867600c2f1cf8601b5100b8502b14005971559e050c00073207e79009ef053cc08a5f0192601c1f03165237ca00e1e00f780efdb01740032ac0ee430d0f207033014b9025a704d5804e9a0537b00c880187b0365c00fd900cc4007132b0e9026d8051a10138f021f90234b1686700ff3032b1031650386409b300327f25050017b402b4d03a7802fd6067850317200f162317400b14016de00a1d102b501b7801ee801f8a00c1605fd40237a011f40282a013be033cf0c2660856b03080020e50e74402eef0127d0d380023ad031dd03603035d102bfe004b106a270500b04d5b04e2709d1939cdf032a00408504e6a00e4139aaf03dcf05ba50842500bf108bf2017370856e02a6e03f88010ca085ec01d3b016f0031661740a03974010d4020810326a0132502256021631685f04cf303d4d1559f0228d03adb00cef112f6037c30213d0e4e5016f905edc027780131b02c92021980506402eee01047059e100bcb0e29301e170254d15af50121c0938f15667030ec0927500866056b602df7025c20dd5e005c5017800213201f5f00daf008842522807fe70856d01f2401f730640b0a5bd0db4a05bc400be9052ff03c832317405c3a0150505a8c0191b02d3a121e0085d80db480605c0090c017c7012b53cd79037fa05ba50263d05d12086b2037ca012b6021f701863168660392702741065fb05d1206f2000e8801279033c00330a01a96018e6012ab0915d0038139abc0259e0375508880039ec0587a020c005bc30db4805d1205e89033180856d092d8018351a52100e030198d04d6700ca4021130157900905028910076211ebf0117a01ffe00d28031c801ac30243703df011e6d0414c0cfdc05f2e012c500f0500e2605c7e0183600aba0d0f2012c20969e00ba60059003f870076605318039b8011c70244b017660d31b059c804e7117044031c801ec01698601eb90382500dc10368f00eff0337d0338304cf400eaa051f500853017ef008cb9c2260306703ed602a10030e00857903a820d2350ff21017f2025dd0db4905fc80ae4702045034be01cf60512f090f0039740d0550812c00b7e012b10126e0373300fdd09c6e03c71155990a0690178a009f301f710243b088560224a017e20203907e779bc3e01e16028d80917300f2505af00583502c270912d006f6065d303188025b0027c015668090f701e110856c0f78a0cfd907ec2086760183a1686500b680a75d016b8052870673901946012a801b9900e8b0334001160164f001cfd0062a0170008e4202838025b305bff0ee4200b060272b098b500cfa057190130419865020880085e0357700ce303e6c0440b00311038730151c0dcfb0db4a015ba1686700fd8032b202326013bb2505007e790123a2505004e280415700e1d058d403f6800d7123173023160338b0ab9b02ed2012c901ca20ff0701fb802653025c7032fe02d5b
      else
        0x593e03bd4069870e3f409bc50625501329065d404fdb0957509c8715767090f804cf41000203a6c017e30a19c04d240dbf901f7d01c7d0300e008350a75b021cd07fe705167039740f5a403df0023b50db4904d590415423462232bf02c6b016260ee4105170018310316a01ee8054e10db4801759054ec00d24196d500a68037fa043200856c0d0540629f07ec70dcfd03974169870247402f8d033c1019d92504f012e60112d0528b04d5b013fc0152b00c9502113006cb1130d032d102ed20359a05bb5084b60d2350298a0ff0b0856e010070608100f0d02d5c01da2193b6017e700d3c065cc00e9c053e10225800aaa0554d004891686509c8701329026e9015dc06b5f00a11

def policyWord35 (x : Nat) : Nat :=
  if Nat.ble x 8191 then
    0x10000010040000411400400044104042000000041000001004001400010001000000000000000000000402040000004000004000001004010046000000104100400104000104401844000400081000000000450044500000014020100600041008445000401840010000004200004000040040011441100440000000040104001000415002004041004010800010000104100044100401100001044400010004100000014000000000041000441000010400110401000104004000410000000000000011080000040108200000001000000051000011000010001000100041000001100010000100401800410000000051014100046000400000010401100000000414000000401041010000110010004410040110020000010004100400000101404000000000600000000051000011040100420000010040100001000000401040440004010400010000100500440100401100001000004040004400000010401100200044000000000400400005400004600000000010004011000000440005000040100001100000101000440000011800000001004100440100000140501000100440000000014104001104010045008000004000000100401140504404000401000100000100010004510400008400104020001084400000010000000401004000004000041040110041100460000000040000000100000000008440085010000000001104100004500401100000044100010004000005100020104000040000040000500004114001004400800008000140411040000440000010050108000104411040010451000011000000001140000044100441140001400100400000000004104001144100002100001004100060100400000010804000401040011000010410004410040110000100010044000400000000400004000004000044000040000100040010460000010044000001000001004000041004000800010000010400044000041100000000100400044050004114010040010005000041000401400110400004400000000410042010040010010000510040010000000011001000045000010000010411004008040100001001001000110440104000000104011004100006000050004500000110000000110001000001000000000010000044010040118000004010004001000000411002000001004000004100040140110401000050080001044104211100000005000001004000400000001104100044100041100010000104010004000000014040104010044000040004010400114401000400004010000040010000000011004400000104001104000045004040004001010004000140000000000040004050400100c008041000041040010440100400400400040010001000001000008400004000040010000000000004100001140000002100000004010000010000004010040000000004400400110401014400800100401000010000014050040000040104000100001040000441000010800000410000200040000000080001440100450104000004114010004010004000040000000000100400000010004008501000010000010050000550040100000000001400004401000011000100001404000004000004040111440000060080010000104011004001005100000004010820000400104101044100401100200040100000800400005014000140010040000000000000400110412004200040000000046010000000420000000044110000100000041004001004011002000001004400000000000040201002040400000410004000001114000044000041104100000101000004400000000001082011000110010104010000010001000000045400404000101044010001004101000010041140411440110440000000045004211100001005014040104010000000000004200044114041184000000000400004000000414000140010044000051000410401000401004400004000410140010000000010000400800104000100001000004001000411800000005000000041100051100001400100021100400000510001104000006000001000001000110400040100800000401100101400210410004110040114400000010441000411004001401014001004400000000040000001140000420000010041000201004000041140041004410400100000004500440104000141000400100000000500000004400040200040008400000410000104401004610004110440000010040010400080400040000000100001045004440004000400000020104100044000041180001000140420000410004104001104000044000040004111000100040400680004100400100001000100400104510040000000000400001100400000000800104000004000044100001040111040100050000500041000201000000001000010004010400110000100100005104401000000000100010004100004100000000004000000040100000400110401004600000008401040110042000060480010040104010000011040010441000001000000001400010000000040144510400100420004400004100011104100040000041000000020100400000100004000001140011400010440040000040000000000010404000410000000040110000404000040000040040000140000020000001141000011104000044000440004010001010000000100844000001180000040000410004010000010440000010000000000000411400110400004500000010400002010000004450000510040100000000000041000c41040400840010000000008140100001081000002000400004
  else
    0x10041004041004011002000001004000004000010040210002040440000000004100021100000044000000104101800100000044001004000000080001000110000100500000110121000200041000400000011000010001004200004000441140011440110440000000045104011004001105000040004111000010000100000404100041180000040104001004000000014020040010141000050000410401110401004400004000400100010000000018000400000100221140001000000041004411800000004100000041000041100201000100400400400040010011100000046040400000000402101400100100040000400040110440010010004510040510420000010045080441000411404014401004000000000440000011441100400000010140000201004000005140040000010400000000000100400100401180001000110000000400000004000040200040004000000410001110401004610000100450000050000010440080400040100100104000045104440000011400000040004100040400040181001000140410400100044104001144000044000000004110000100001100405404000401000010000110410004510040118000100040001080410000001440100040004000004000001140101040100450000100001000200000000040008400004030020100000104100005100001001000000100000004100004110420100010040100000000010401010400004600000008401040110040000051400010040104011100411041010441000001000000001000400000000050140141400100440000400004100001104100002000045004000000100400000110044000401044410000110450004000040010000000011000000000000400040110001404000000000041100000400000040000000140000001100000044000040004010000110000010100445100000080010004100400040010004110000040010144000001000410404110400004500000000400002010040014450440410040100000000001040000441040000040110442000018540000000085000000100400104000000114010104110144008000004000000000400000001840108001000010000010000004410040118100004410000010404000011000100001004000004000040000011440000440000000000004001000000004104041004010800000000104101005100405100000004100410044410004410000100010040000040000400001114410000400000000010002010000000450000500000104000100000041000001004011000000001040000040000000000001400000410104000004000000104000044000000014410000100020144400044000400081011000001000044410004018101000010045000445000401002004001004500045000041040010040010440000000040114201100001044114051004000400010000100100084104001080001041504000004010000004100100010044010810000000441100401000600040000400000010000000051000000800100020000001040000041004011840011041140000000100041100001000100000500400004004011144000006008401080400400111400000615000000000140011040110010100510a44110000100010001000400000001604010401004400000000401000011440100040000001000000401000000005000040000010400110000004100404000401141001000114000004000000000420000010140040040000410400000401004400000000400000010400000400004000000000400004000040004401000011800000001004000440108000140000000100400040000044000041104020104000000004401000110001040500404010401180001000014400004410440110000004010001000400000000404014001104100004000041140100000100000400000001010001000000000100450005010000110000100100004400001180000000500400004000004110001000014000000040000041401000000000400040010000040010040000050040100040008040000001041000445000011040000001100008040100450100101400100450000000000004001104050002000040000000020100000000114004000441000000040010450040010840110000000010001000000000400002100000400100040000040040010400000460400411041004001000001044008001004010020010040000100041100400100010000000410004410000110000100010041010040000411000010401004400000110440000110040010050100401040110000000001040000451040410840000401100010040000004040211000100400004110000104001004010044000000004000000100000000110840008001000111100050400000010000118000004051040000400000501000010001004011004000004100111000100060404000800010011104001001004000004000400110400104500044100405100200000100040804600044110001100010040000440004400400104411004200000900

def data35 : Table := ⟨3, 5, 3125, 536870912, 326664291, 1296418332, 86, 157, 4, 0x2660,
  potentialWord35, policyWord35⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_0 : data35.Block 0 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_256 : data35.Block 256 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_512 : data35.Block 512 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_768 : data35.Block 768 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_1024 : data35.Block 1024 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_1280 : data35.Block 1280 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_1536 : data35.Block 1536 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_1792 : data35.Block 1792 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_2048 : data35.Block 2048 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_2304 : data35.Block 2304 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_2560 : data35.Block 2560 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_2816 : data35.Block 2816 256 := Table.block_of_compute (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem part35_3072 : data35.Block 3072 53 := Table.block_of_compute (by decide +kernel)

theorem data35_valid : data35.Valid where
  hp := by decide +kernel
  hq := by decide +kernel
  cop := by decide +kernel
  hM := by decide +kernel
  hS := by decide +kernel
  hZ := by decide +kernel
  hZS := by decide +kernel
  hR := by decide +kernel
  hb := by decide +kernel
  hbd := by decide +kernel
  hv := by decide +kernel
  tilt := by decide +kernel
  growth := by decide +kernel
  rows := (Table.Block.append (Table.Block.append (Table.Block.append part35_0 (Table.Block.append part35_256 part35_512)) (Table.Block.append part35_768 (Table.Block.append part35_1024 part35_1280))) (Table.Block.append (Table.Block.append part35_1536 (Table.Block.append part35_1792 part35_2048)) (Table.Block.append (Table.Block.append part35_2304 part35_2560) (Table.Block.append part35_2816 part35_3072))))

end Erdos1110.Price

end PriceData35

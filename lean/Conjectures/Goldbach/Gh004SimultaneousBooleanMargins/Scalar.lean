import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring

open Finset
namespace Margins

def ok (m : ℕ) (I : Finset ℕ) (D Z : ℕ → ℕ) : Prop :=
  (∀ i ∈ I, Nat.gcd m (D i) ∣ Z i) ∧
  ∀ i ∈ I, ∀ j ∈ I, m * Nat.gcd m (Nat.gcd (D i) (D j)) ∣
    Nat.dist (D i * Z j) (D j * Z i)

def sat (m : ℕ) (I : Finset ℕ) (D Z : ℕ → ℕ) (x : ZMod m) : Prop :=
  ∀ i ∈ I, (D i : ZMod m) * x = Z i

lemma distDvd (m a b : ℕ) : m ∣ Nat.dist a b ↔ (m : ℤ) ∣ (a : ℤ) - b := by
  rcases le_total b a with h|h
  · rw [Nat.dist_eq_sub_of_le_right h, ← Int.natCast_dvd_natCast, Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le h, ← Int.natCast_dvd_natCast, Nat.cast_sub h, ← dvd_neg,
      neg_sub]

lemma bez (m : ℕ) (I : Finset ℕ) (D : ℕ → ℕ) (P : ℤ → Prop)
    (hm : P m) (hi : ∀ i ∈ I, P (D i))
    (hc : ∀ a b, P a → P b → ∀ u v : ℤ, P (a*u + b*v)) :
    P (Nat.gcd m (I.gcd D)) := by
  have hg (a b : ℕ) (ha : P a) (hb : P b) : P (Nat.gcd a b) := by
    rw [Nat.gcd_eq_gcd_ab]
    exact hc _ _ ha hb _ _
  apply hg _ _ hm
  induction I using Finset.induction_on with
  | empty =>
    simpa using hc _ _ hm hm 0 0
  | @insert i s hi' ih =>
    rw [Finset.gcd_insert]
    exact hg (D i) (s.gcd D) (hi i (by simp)) (ih fun j hj => hi j (mem_insert_of_mem hj))

variable {m : ℕ} {I : Finset ℕ} {D Z : ℕ → ℕ}

lemma necessary [NeZero m] {x : ZMod m} (hx : sat m I D Z x) : ok m I D Z := by
  have h (i : ℕ) (hi : i ∈ I) : (m : ℤ) ∣ (Z i : ℤ) - D i * (x.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    simpa using hx i hi
  constructor
  · intro i hi
    rw [← Int.natCast_dvd_natCast]
    have he := dvd_trans (Nat.cast_dvd_cast (α := ℤ) (Nat.gcd_dvd_left m (D i))) (h i hi)
    exact (dvd_sub_left (dvd_mul_of_dvd_left (Nat.cast_dvd_cast (Nat.gcd_dvd_right m (D i))) _)).mp he
  intro i hi j hj
  rw [distDvd]
  push_cast
  let g := Nat.gcd m (Nat.gcd (D i) (D j))
  have gi : (g : ℤ) ∣ D i :=
    Nat.cast_dvd_cast ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have gj : (g : ℤ) ∣ D j :=
    Nat.cast_dvd_cast ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  convert dvd_sub (mul_dvd_mul (h j hj) gi) (mul_dvd_mul (h i hi) gj) using 1
  ring

lemma sufficient [NeZero m] (ho : ok m I D Z) : ∃ x, sat m I D Z x := by
  let d := Nat.gcd m (I.gcd D)
  have dm : d ∣ m := Nat.gcd_dvd_left _ _
  have di (i : ℕ) (hi : i ∈ I) : d ∣ D i :=
    (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hi)
  have dz (i : ℕ) (hi : i ∈ I) : (d : ℤ) ∣ Z i :=
    Nat.cast_dvd_cast ((Nat.dvd_gcd dm (di i hi)).trans (ho.1 i hi))
  let P := fun a : ℤ => ∃ z : ℤ, (d : ℤ) ∣ z ∧
    ∀ i ∈ I, (m : ℤ) * d ∣ a * Z i - (D i : ℤ) * z
  have h : P d := by
    apply bez m I D P
    · refine ⟨0, dvd_zero _, fun i hi => ?_⟩
      simpa using mul_dvd_mul (dvd_refl (m : ℤ)) (dz i hi)
    · intro j hj
      refine ⟨Z j, dz j hj, fun i hi => ?_⟩
      have ht := (distDvd _ _ _).mp (ho.2 j hj i hi)
      push_cast at ht
      exact dvd_trans (mul_dvd_mul (dvd_refl _) (Nat.cast_dvd_cast
        (Nat.dvd_gcd dm (Nat.dvd_gcd (di j hj) (di i hi))))) ht
    · rintro a b ⟨z,hz,h1⟩ ⟨w,hw,h2⟩ u v
      refine ⟨z*u+w*v, dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left hw _),
        fun i hi => ?_⟩
      convert dvd_add (dvd_mul_of_dvd_left (h1 i hi) u)
        (dvd_mul_of_dvd_left (h2 i hi) v) using 1
      ring
  obtain ⟨z, ⟨x, rfl⟩, hx⟩ := h
  have hd : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos dm (NeZero.pos m)).ne'
  refine ⟨x, fun i hi => ?_⟩
  have hh : (m : ℤ) ∣ (Z i : ℤ) - (D i : ℤ) * x := by
    apply (mul_dvd_mul_iff_left hd).mp
    rw [mul_comm (d : ℤ) (m : ℤ)]
    convert hx i hi using 1
    ring
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
  push_cast at hh
  exact hh

lemma kernel_iff (x : ZMod m) :
    (∀ i ∈ I, (D i : ZMod m)*x = 0) ↔ (Nat.gcd m (I.gcd D) : ZMod m)*x = 0 := by
  constructor
  · intro h
    have hh := bez m I D (fun a => (a : ZMod m)*x = 0) (by simp)
      (fun i hi => by simpa using h i hi) (by
        intro a b ha hb u v
        push_cast
        rw [add_mul, mul_right_comm _ _ x, ha, mul_right_comm _ _ x, hb]
        simp)
    simpa using hh
  · intro h i hi
    obtain ⟨r,hr⟩ := (Nat.gcd_dvd_right m (I.gcd D)).trans (Finset.gcd_dvd (f := D) hi)
    rw [hr, Nat.cast_mul, mul_right_comm, h, zero_mul]

lemma cardKer [NeZero m] {d : ℕ} (hd : d ∣ m) :
    Fintype.card {x : ZMod m // (d : ZMod m)*x = 0} = d := by
  obtain ⟨q,hq⟩ := hd
  have dp : 0 < d := Nat.pos_of_dvd_of_pos ⟨q,hq⟩ (NeZero.pos m)
  have qp : 0 < q := Nat.pos_of_dvd_of_pos ⟨d, by rw [hq, mul_comm]⟩ (NeZero.pos m)
  have small (i) (hi : i ∈ range d) : q*i < m := by
    rw [hq, mul_comm d q]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) qp
  rw [Fintype.card_subtype]
  symm
  conv => lhs; rw [← card_range d]
  refine card_bij (fun i _ => ((q*i : ℕ) : ZMod m)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    rw [← mul_assoc, ← hq]
    exact dvd_mul_right _ _
  · intro i hi j hj he
    have hh := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (small i hi), ZMod.val_natCast_of_lt (small j hj)] at hh
    exact Nat.eq_of_mul_eq_mul_left qp hh
  · intro x hx
    have ht : m ∣ d*x.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact (mem_filter.mp hx).2
    have ht : d*q ∣ d*x.val := by rw [← hq]; exact ht
    rw [Nat.mul_dvd_mul_iff_left dp] at ht
    obtain ⟨i, hi⟩ := ht
    have hh := ZMod.val_lt x
    rw [hi,hq,mul_comm d q] at hh
    exact ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hh), by rw [← hi, ZMod.natCast_zmod_val]⟩

open scoped Classical in
lemma scalarCount [NeZero m] (ho : ok m I D Z) :
    Fintype.card {x // sat m I D Z x} = Nat.gcd m (I.gcd D) := by
  obtain ⟨y,hy⟩ := sufficient ho
  refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.subRight y) ?_))
    (cardKer (m := m) (Nat.gcd_dvd_left _ _))
  intro x
  rw [← kernel_iff]
  change sat m I D Z x ↔ ∀ i ∈ I, (D i : ZMod m)*(x-y) = 0
  unfold sat
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [mul_sub, sub_eq_zero, hy i hi]

end Margins

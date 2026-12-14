import Conjectures.Erdos.P1110.Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

section MenuMod

namespace Erdos1110.Menu

variable {A P Q R S k x y z m n a b c d : ℕ}

theorem solve (hm : 0 < m) (hc : Nat.Coprime m P) (x y : ℕ) :
    ∃ z : ℕ, P * z + x ≡ y [MOD m] := by
  let f : Fin m → Fin m := fun j => ⟨(P * j.val + x) % m, Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro i j he
    have he' : P * i.val + x ≡ P * j.val + x [MOD m] := congrArg Fin.val he
    apply Fin.ext
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' x he')).eq_of_lt_of_lt i.isLt j.isLt
  obtain ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, rfl⟩ |>.2 ⟨y % m, Nat.mod_lt y hm⟩
  exact ⟨i.val, congrArg Fin.val hi⟩

theorem extend (hm : 0 < m) (hn : 0 < n) (hx : x ≡ y [MOD m]) :
    ∃ j : Fin n, x + m * j.val ≡ y [MOD m * n] := by
  have hmn := Nat.mul_pos hm hn
  have hle : x ≤ y + m * n * x :=
    (Nat.le_mul_of_pos_left x hmn).trans (Nat.le_add_left _ _)
  have hy : y + m * n * x ≡ y [MOD m * n] := by
    simpa only [add_zero] using
      ((dvd_mul_right (m * n) x).modEq_zero_nat.add_left y)
  have hx' := hx.trans ((hy.of_mul_right n).symm)
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hx'
  have he : x + m * t = y + m * n * x := by omega
  refine ⟨⟨t % n, Nat.mod_lt t hn⟩, ?_⟩
  exact (((Nat.mod_modEq t n).mul_left' m).add_left x).trans (by rw [he]; exact hy)

theorem prefix_label (hA : 0 < A) (hQ : 0 < Q) (hc : Nat.Coprime (A * Q) P)
    (hP : P ≡ 1 [MOD A]) (hd : A ∣ Q) (hx : x ≡ 1 [MOD A]) :
    ∃ z : ℕ, z ≡ 1 [MOD A] ∧ P * z + Q ≡ x [MOD A * Q] := by
  obtain ⟨z, hz⟩ := solve (Nat.mul_pos hA hQ) hc Q x
  refine ⟨z, ?_, hz⟩
  have he := ((hP.mul_right z).add hd.modEq_zero_nat).symm.trans
    ((hz.of_mul_right Q).trans hx)
  simpa only [one_mul, add_zero] using he

theorem suffix_label (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hz : P * z + Q ≡ x [MOD A * Q]) :
    ∃ v : ℕ, v ≡ 1 [MOD A] ∧ ∀ d, d ≡ v [MOD A * R] →
      P * z + Q * d ≡ x [MOD A * (Q * R)] := by
  obtain ⟨j, hj⟩ := extend (Nat.mul_pos hA hQ) hR hz
  refine ⟨1 + A * j.val, ?_, ?_⟩
  · simpa only [add_zero] using ((dvd_mul_right A j.val).modEq_zero_nat.add_left 1)
  intro d hd
  have he := (hd.mul_left' Q).add_left (P * z)
  rw [show Q * (A * R) = A * (Q * R) by ring,
      show P * z + Q * (1 + A * j.val) = P * z + Q + A * Q * j.val by ring] at he
  exact he.trans (by simpa only [Nat.mul_assoc] using hj)

end Erdos1110.Menu

end MenuMod

section PriceGainDefs

open Finset

namespace Erdos1110.Price

def child {Q : ℕ} (j x : ℕ) (t : Fin Q) : ℕ := x + t.val * Q^j

def FirstStep (Q : ℕ) (δ : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ) (j x : ℕ) : Prop :=
  (∃ r : Fin Q → ℝ, (∑ t, r t) = Q ∧ ∀ t : Fin Q,
    1-δ ≤ r t ∧ r t ≤ 1+δ ∧ R (j+1) (child j x t) = R j x ∧
      A (j+1) (child j x t) = A j x + Real.log (r t)) ∨
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x + 1 ∧
    A j x + δ / (2*Q) ≤ A (j+1) (child j x t))

def SecondStep (Q : ℕ) (ε : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ) (j x : ℕ) : Prop :=
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x ∧
    A j x - 4*ε ≤ A (j+1) (child j x t)) ∨
  (∀ t : Fin Q, R (j+1) (child j x t) = R j x + 1 ∧
    A j x + Real.log 2 ≤ A (j+1) (child j x t))

noncomputable def mix {Q : ℕ} {α : Type*} (C : Fin Q → ℝ) (s : Finset α)
    (μ : α → ℝ) (σ : α → Equiv.Perm (Fin Q)) (t : Fin Q) : ℝ :=
  (Q : ℝ) * ∑ a ∈ s, μ a * C (σ a t)

noncomputable def partialMass {Q : ℕ} (C : Fin Q → ℝ) (s : Finset (Fin Q))
    (σ : Equiv.Perm (Fin Q)) : ℝ :=
  (Q : ℝ) * (∑ a ∈ s, C (σ a)) / s.card

open scoped Classical in
noncomputable def goodLabels (Q n : ℕ) (η : ℝ) (R : ℕ → ℕ → ℕ) : Finset ℕ :=
  (range (Q^n)).filter fun x => (R n x : ℝ) ≤ η*n

end Erdos1110.Price

end PriceGainDefs

section PriceDefs

namespace Erdos1110

def StrictMenu (p q : ℕ) (c : ℝ) : Prop :=
  ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ q^w < p^h ∧
    (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
    q^w < D.card ∧
    c * (Real.log ((p^h : ℕ) : ℝ) - Real.log ((q^w : ℕ) : ℝ)) <
      Real.log (D.card : ℝ) - Real.log ((q^w : ℕ) : ℝ)

def paired_prices (p q : ℕ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1 ∧ 1 < c + d ∧
    StrictMenu p q c ∧ StrictMenu q p d

end Erdos1110

end PriceDefs

section AntichainPrice

namespace Erdos1110
open Finset

variable {p q h w h' w' P Q R n C : ℕ} {A B : Finset ℕ}

def joinMenu (P Q : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun x => P * x.1 + Q * x.2)

theorem mem_joinMenu {d : ℕ} : d ∈ joinMenu P Q A B ↔
    ∃ x ∈ A, ∃ y ∈ B, P * x + Q * y = d := by
  simp [joinMenu, and_assoc, exists_and_left]

theorem joinMenu_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (ha : ∀ x ∈ A, BoxRep p q h w x) (hb : ∀ y ∈ B, BoxRep p q h' w' y) :
    ∀ d ∈ joinMenu (p ^ h') (q ^ w) A B, BoxRep p q (h + h') (w + w') d := by
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp hd
  exact (ha x hx).join (hb y hy) hp hq hc

private theorem join_pair_eq (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ))
    {x y : ℕ × ℕ} (hx : x ∈ A ×ˢ B) (hy : y ∈ A ×ˢ B)
    (he : P * x.1 + Q * x.2 ≡ P * y.1 + Q * y.2 [MOD R * P]) : x = y := by
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.mp hy
  have he₂ := hb hx₂ hy₂ (peel_last hc he)
  rw [he₂] at he
  exact Prod.ext (ha hx₁ hy₁ (peel_prefix hp he)) he₂

theorem joinMenu_card (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ)) :
    (joinMenu P Q A B).card = A.card * B.card := by
  rw [joinMenu, card_image_of_injOn, card_product]
  intro x hx y hy he
  exact join_pair_eq hp hc ha hb hx hy (congrArg (· % (R * P)) he)

theorem joinMenu_injOn (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % R) (A : Set ℕ))
    (hb : Set.InjOn (fun y => y % P) (B : Set ℕ)) :
    Set.InjOn (fun x => x % (R * P)) (joinMenu P Q A B : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
  rw [join_pair_eq hp hc ha hb ha' hb' he]

def groupMenu (P Q : ℕ) (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => joinMenu P (Q ^ n) (groupMenu P Q A n) A

theorem groupMenu_box (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (ha : ∀ x ∈ A, BoxRep p q h w x) (n : ℕ) :
    ∀ d ∈ groupMenu (p ^ h) (q ^ w) A n, BoxRep p q (h * n) (w * n) d := by
  induction n with
  | zero =>
    intro d hd
    simp only [groupMenu, mem_singleton] at hd
    subst d
    exact BoxRep.zero _ _ _ _
  | succ n ih =>
    rw [groupMenu, Nat.mul_succ, Nat.mul_succ, ← pow_mul]
    exact joinMenu_box hp hq hc ih ha

theorem groupMenu_injOn (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % P) (A : Set ℕ)) (n : ℕ) :
    Set.InjOn (fun x => x % (P ^ n)) (groupMenu P Q A n : Set ℕ) := by
  induction n with
  | zero =>
    intro a ha b hb _
    simp only [groupMenu, mem_coe, mem_singleton] at ha hb
    exact ha.trans hb.symm
  | succ n ih =>
    rw [groupMenu, pow_succ P n]
    exact joinMenu_injOn hp (hc.pow_right n) ih ha

theorem groupMenu_card (hp : 0 < P) (hc : Nat.Coprime P Q)
    (ha : Set.InjOn (fun x => x % P) (A : Set ℕ)) (n : ℕ) :
    (groupMenu P Q A n).card = A.card ^ n := by
  induction n with
  | zero => simp [groupMenu]
  | succ n ih =>
    rw [groupMenu, joinMenu_card hp (hc.pow_right n) (groupMenu_injOn hp hc ha n) ha,
      ih, pow_succ]

theorem wordValue_congr {F D E : ℕ → ℕ} (h : ∀ i < n, D i = E i) :
    wordValue Q F D n = wordValue Q F E n := by
  rw [wordValue_eq_sum, wordValue_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem mem_groupMenu {d : ℕ} : d ∈ groupMenu P Q A n ↔
    ∃ D : ℕ → ℕ, (∀ i < n, D i ∈ A) ∧ wordValue Q (fun _ => P) D n = d := by
  induction n generalizing d with
  | zero => simp [groupMenu, eq_comm]
  | succ n ih =>
    rw [groupMenu, mem_joinMenu]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨D, hD, rfl⟩ := ih.mp hx
      let E (i : ℕ) := if i = n then y else D i
      have he (i : ℕ) (hi : i < n) : E i = D i := ite_eq_right hi.ne
      refine ⟨E, ?_, ?_⟩
      · intro i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
        · simpa [E] using hy
        · rw [he i h]
          exact hD i h
      · rw [wordValue_succ, wordValue_congr he, show E n = y by simp [E]]
    · rintro ⟨D, hD, rfl⟩
      exact ⟨_, ih.mpr ⟨D, fun i hi => hD i (by omega), rfl⟩, D n, hD n (by omega), rfl⟩

theorem groupMenu_bound (ha : ∀ x ∈ A, x + Q * C ≤ P * C) (n : ℕ) :
    ∀ d ∈ groupMenu P Q A n, d + Q ^ n * C ≤ P ^ n * C := by
  intro d hd
  obtain ⟨D, hD, rfl⟩ := mem_groupMenu.mp hd
  simpa using (wordValue_bound (Q := Q) (P := fun _ => P) (D := D) (C := C)
    (n := n) fun i hi => ha (D i) (hD i hi))

end Erdos1110

open Real
namespace Erdos1110

variable {p q P Q M x y t : ℕ} {c : ℝ}

private theorem dominates {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b < n * a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (b / a)
  exact ⟨N, fun n hn => (div_lt_iff₀ ha).mp (hN.trans_le (by exact_mod_cast hn))⟩

private theorem logco_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a : ℝ) < Real.log (b : ℝ) ↔ a < b := by
  rw [Real.log_lt_log_iff (by positivity) (by positivity)]
  exact Nat.cast_lt

private theorem logco_mul_pow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Real.log ((a ^ n * b : ℕ) : ℝ) = n * Real.log (a : ℝ) + Real.log (b : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]

private theorem grouped_rates (hQ : 0 < Q) (hP : Q < P) (hM : Q < M)
    (hprice : c * (log (P : ℝ) - log (Q : ℝ)) < log (M : ℝ) - log (Q : ℝ))
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ t ∣ n ∧ Q ^ n * y < P ^ n * x ∧ Q ^ n * y < M ^ n ∧
    c * (log ((P ^ n * x : ℕ) : ℝ) - log ((Q ^ n * y : ℕ) : ℝ)) <
      log ((M ^ n : ℕ) : ℝ) - log ((Q ^ n * y : ℕ) : ℝ) := by
  have p0 := hQ.trans hP
  have m0 := hQ.trans hM
  obtain ⟨a, ha⟩ := dominates (sub_pos.mpr ((logco_lt hQ p0).mpr hP))
    (log (y : ℝ) - log (x : ℝ))
  obtain ⟨b, hb⟩ := dominates (sub_pos.mpr ((logco_lt hQ m0).mpr hM)) (log (y : ℝ))
  obtain ⟨d, hd⟩ := dominates (sub_pos.mpr hprice)
    (log (y : ℝ) + c * (log (x : ℝ) - log (y : ℝ)))
  let n := t * (a + b + d + 1)
  have hn : a + b + d + 1 ≤ n := Nat.le_mul_of_pos_left _ ht
  refine ⟨n, by omega, dvd_mul_right _ _, ?_, ?_, ?_⟩
  · rw [← logco_lt (by positivity) (by positivity), logco_mul_pow hQ hy, logco_mul_pow p0 hx]
    linarith only [ha n (by omega)]
  · rw [← logco_lt (by positivity) (by positivity), logco_mul_pow hQ hy, Nat.cast_pow, log_pow]
    linarith only [hb n (by omega)]
  · rw [logco_mul_pow p0 hx, logco_mul_pow hQ hy, Nat.cast_pow, log_pow]
    linarith only [hd n (by omega)]

theorem StrictMenu.budget (hs : StrictMenu p q c) (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (ht : 0 < t) (r s : ℕ) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ q^(w+s) < p^(h+r) ∧
      (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
      q^(w+s) < D.card ∧ c * (log ((p^(h+r) : ℕ) : ℝ) - log ((q^(w+s) : ℕ) : ℝ)) <
      log (D.card : ℝ) - log ((q^(w+s) : ℕ) : ℝ) := by
  obtain ⟨h, w, A, hh, hw, hlt, hrep, hinj, hm, hg⟩ := hs
  have p0 : 0 < p := by omega
  have q0 : 0 < q := by omega
  obtain ⟨n, hn, htn, h₁, h₂, h₃⟩ :=
    grouped_rates (Nat.pow_pos q0) hlt hm hg
      (show 0 < p ^ r from Nat.pow_pos p0) (show 0 < q ^ s from Nat.pow_pos q0) ht
  have hjoin := hc.pow h w
  have hcap := Nat.pow_pos (n := h) p0
  refine ⟨h * n, w * n, groupMenu (p ^ h) (q ^ w) A n,
    Nat.mul_pos hh hn, Nat.mul_pos hw hn, dvd_mul_of_dvd_right htn w, ?_,
    groupMenu_box hp hq hc hrep n, ?_, ?_, ?_⟩
  · simpa only [pow_add, pow_mul] using h₁
  · rw [pow_mul]
    exact groupMenu_injOn hcap hjoin hinj n
  · rw [groupMenu_card hcap hjoin hinj]
    simpa only [pow_add, pow_mul] using h₂
  · rw [groupMenu_card hcap hjoin hinj]
    simpa only [pow_add, pow_mul] using h₃

theorem StrictMenu.overhead (hs : StrictMenu p q c) (hp : 1 < p) (hq : 1 < q)
    (hc : Nat.Coprime p q) (_hc0 : 0 < c) (ht : 0 < t) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ q^(w+t) < p^(h+1) ∧
      (∀ d ∈ D, BoxRep p q h w d) ∧ Set.InjOn (fun d => d % p^h) (D : Set ℕ) ∧
      q^(w+t) < D.card ∧ c * (log ((p^(h+1) : ℕ) : ℝ) - log ((q^(w+t) : ℕ) : ℝ)) <
      log (D.card : ℝ) - log ((q^(w+t) : ℕ) : ℝ) :=
  hs.budget hp hq hc ht 1 t

end Erdos1110

end AntichainPrice

section MenuCarry

namespace Erdos1110.Menu

open Finset Price
variable {Q M j x y d s : ℕ}

section One
variable {P : ℕ}

theorem next_test {i t : Fin Q} (hq : 0 < Q)
    (hs : s ≡ M * x + Q^j * i.val [MOD Q^(j+1)]) :
    P * s + Q^j * d ≡ M * P * child j x t [MOD Q^(j+1)] ↔
      P * i.val + d ≡ M * P * t.val [MOD Q] := by
  have hu := (hs.mul_left P).add_right (Q^j * d)
  rw [show P * (M * x + Q^j * i.val) + Q^j * d =
    P * (M*x) + Q^j * (P * i.val + d) by ring] at hu
  rw [show M * P * child j x t = P * (M*x) + Q^j * (M*P*t.val) by unfold child; ring]
  constructor
  · intro h
    have he := Nat.ModEq.add_left_cancel' _ (hu.symm.trans h)
    rw [pow_succ] at he
    exact Nat.ModEq.mul_left_cancel' (Nat.pow_pos hq).ne' he
  · intro h
    apply hu.trans
    rw [pow_succ]
    exact (h.mul_left' (Q^j)).add_left (P * (M*x))

noncomputable def solveFin (hq : 0 < Q) (hp : Nat.Coprime Q P) (x y : ℕ) : Fin Q :=
  ⟨(Classical.choose (solve hq hp x y)) % Q, Nat.mod_lt _ hq⟩

theorem solveFin_spec (hq : 0 < Q) (hp : Nat.Coprime Q P) (x y : ℕ) :
    P * (solveFin hq hp x y).val + x ≡ y [MOD Q] :=
  (((Nat.mod_modEq _ Q).mul_left P).add_right x).trans (Classical.choose_spec (solve hq hp x y))

noncomputable def sigma (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (d : ℕ) : Equiv.Perm (Fin Q) :=
  let f := fun t : Fin Q => solveFin hq hp d (M * P * t.val)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨by
      intro t u he
      have ht : P * (f t).val + d ≡ M * P * t.val [MOD Q] := solveFin_spec hq hp _ _
      rw [he] at ht
      have hu : P * (f u).val + d ≡ M * P * u.val [MOD Q] := solveFin_spec hq hp _ _
      exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime (hm.mul_right hp)
        (ht.symm.trans hu)).eq_of_lt_of_lt t.isLt u.isLt), rfl⟩)

theorem sigma_iff (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (d : ℕ) (t i : Fin Q) :
    sigma hq hp hm d t = i ↔ P*i.val + d ≡ M*P*t.val [MOD Q] := by
  have h : P*(sigma hq hp hm d t).val + d ≡ M*P*t.val [MOD Q] :=
    solveFin_spec hq hp _ _
  constructor
  · rintro rfl
    exact h
  · intro hi
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hp
      (Nat.ModEq.add_right_cancel' _ (h.trans hi.symm))).eq_of_lt_of_lt
      (sigma hq hp hm d t).isLt i.isLt)

theorem sigma_label (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (d e : ℕ) (t : Fin Q) :
    sigma hq hp hm d t = sigma hq hp hm e t ↔ d ≡ e [MOD Q] := by
  rw [sigma_iff]
  have he := (sigma_iff hq hp hm e t _).mp rfl
  exact ⟨fun hd => Nat.ModEq.add_left_cancel' _ (hd.trans he.symm),
    fun hd => (hd.add_left _).trans he⟩

noncomputable def residuePerm (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (t : Fin Q) : Equiv.Perm (Fin Q) :=
  let f := fun d : Fin Q => sigma hq hp hm d.val t
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun d e he => Fin.ext (((sigma_label hq hp hm d.val e.val t).mp he).eq_of_lt_of_lt
      d.isLt e.isLt), rfl⟩)

end One

variable {P : ℕ → ℕ} {D : ℕ → Finset ℕ}

def mult (P : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ range j, P i

def words (D : ℕ → Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun i : Fin j => D i.val)

def labelCount (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ) : ℕ :=
  fiber Q P D j (mult P j * x)

def carrySet (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ)
    (i : Fin Q) : Finset (Fin j → ℕ) :=
  (words D j).filter (fun s => wordValue Q P (rawWord s) j ≡
    mult P j * x + Q^j * i.val [MOD Q^(j+1)])

noncomputable def carryLaw (Q : ℕ) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ)
    (i : Fin Q) : ℝ :=
  ((carrySet Q P D j x i).card : ℝ) / labelCount Q P D j x

theorem carry_sum (hQ : 0 < Q) (P : ℕ → ℕ) (D : ℕ → Finset ℕ) (j x : ℕ) :
    ∑ i, (carrySet Q P D j x i).card = labelCount Q P D j x := by
  let S := carrySet Q P D j x
  have he : (univ.biUnion S) = fiberSet Q P D j (mult P j * x) := by
    ext d
    constructor
    · intro hd
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
      obtain ⟨hm, h⟩ := mem_filter.mp hi
      rw [pow_succ] at h
      have ht := (dvd_mul_right (Q^j) i.val).modEq_zero_nat.add_left (mult P j * x)
      rw [add_zero] at ht
      exact mem_filter.mpr ⟨hm, (h.of_mul_right Q).trans ht⟩
    · intro hd
      obtain ⟨hm, h⟩ := mem_filter.mp hd
      obtain ⟨i, hi⟩ := extend (Nat.pow_pos hQ) hQ h.symm
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hm,
        by simpa only [pow_succ] using hi.symm⟩⟩
  have hdis : ((univ : Finset (Fin Q)) : Set (Fin Q)).PairwiseDisjoint S := by
    intro i _ i' _ hi
    apply disjoint_left.mpr
    intro d hd hd'
    have h := (mem_filter.mp hd).2.symm.trans (mem_filter.mp hd').2
    rw [pow_succ] at h
    apply hi
    exact Fin.ext ((Nat.ModEq.mul_left_cancel' (Nat.pow_pos hQ).ne'
      (Nat.ModEq.add_left_cancel' _ h)).eq_of_lt_of_lt i.isLt i'.isLt)
  exact (card_biUnion hdis).symm.trans (congrArg Finset.card he)

theorem carry_one (hQ : 0 < Q) (hd : 0 < labelCount Q P D j x) :
    ∑ i, carryLaw Q P D j x i = 1 := by
  unfold carryLaw
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Nat.cast_sum, carry_sum hQ, mul_inv_cancel₀]
  exact_mod_cast hd.ne'

theorem wordValue_init (Q : ℕ) (P : ℕ → ℕ) (s : Fin (j+1) → ℕ) :
    wordValue Q P (rawWord s) (j+1) =
      P j * wordValue Q P (rawWord (Fin.init s)) j + Q^j * s (Fin.last j) := by
  have he (i : ℕ) (hi : i < j) :
      rawWord s i = rawWord (Fin.init s) i := by
    simp only [rawWord, dite_eq_left hi, dite_eq_left (show i < j+1 by omega), Fin.init]
    rfl
  have hlast : rawWord s j = s (Fin.last j) := by
    simp only [rawWord, dite_eq_left (Nat.lt_succ_self j)]
    rfl
  rw [wordValue_succ, wordValue_congr he, hlast]

theorem wordValue_step_iff (hQ : 0 < Q) (hp : Nat.Coprime Q (P j))
    (hm : Nat.Coprime Q (mult P j)) (t : Fin Q) (s : Fin (j+1) → ℕ) :
    wordValue Q P (rawWord s) (j+1) ≡ mult P (j+1) * child j x t [MOD Q^(j+1)] ↔
      wordValue Q P (rawWord (Fin.init s)) j ≡ mult P j * x +
        Q^j * (sigma hQ hp hm (s (Fin.last j)) t).val [MOD Q^(j+1)] := by

  let i := sigma hQ hp hm (s (Fin.last j)) t
  let u := mult P j * x + Q^j * i.val
  have hu : u ≡ mult P j * x + Q^j * i.val [MOD Q^(j+1)] := Nat.ModEq.refl _
  have hnext := (next_test (t := t) (d := s (Fin.last j)) (P := P j) hQ hu).mpr
    ((sigma_iff hQ hp hm (s (Fin.last j)) t i).mp rfl)
  rw [wordValue_init, show mult P (j+1) = mult P j * P j by exact prod_range_succ P j]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (hp.pow_left (j+1))
      (Nat.ModEq.add_right_cancel' _ (h.trans hnext.symm))
  · intro h
    exact ((h.mul_left (P j)).add_right _).trans hnext

theorem label_step (hQ : 0 < Q) (hp : Nat.Coprime Q (P j))
    (hm : Nat.Coprime Q (mult P j)) (D : ℕ → Finset ℕ) (x : ℕ) (t : Fin Q) :
    labelCount Q P D (j+1) (child j x t) =
      ∑ d ∈ D j, (carrySet Q P D j x (sigma hQ hp hm d t)).card := by
  let S := fiberSet Q P D (j+1) (mult P (j+1) * child j x t)
  let last := fun s : Fin (j+1) → ℕ => s (Fin.last j)
  have hs (s : Fin (j+1) → ℕ) : s ∈ S ↔ last s ∈ D j ∧
      Fin.init s ∈ carrySet Q P D j x (sigma hQ hp hm (last s) t) := by
    simp only [S, fiberSet, mem_filter, Fintype.mem_piFinset, Fin.forall_fin_succ',
      wordValue_step_iff hQ hp hm, carrySet, words, and_assoc]
    exact and_left_comm
  have hmem : Set.MapsTo last S ↑(D j) := fun s sh => ((hs s).mp sh).1

  change S.card = _
  rw [card_eq_sum_card_fiberwise hmem]
  refine sum_congr rfl ?_
  intro d hd
  let append (u : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.snoc u d
  refine card_bij' (fun s _ => Fin.init s) (fun u _ => append u) ?_ ?_ ?_ ?_
  · intro s h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hh := ((hs s).mp h₁).2
    rw [h₂] at hh
    exact hh
  · intro u hu
    have he : last (append u) = d := Fin.snoc_last _ _
    refine mem_filter.mpr ⟨(hs _).mpr ?_, he⟩
    rw [he, show Fin.init (append u) = u by exact Fin.init_snoc _ _]
    exact ⟨hd,hu⟩
  · intro s sh
    have he : s (Fin.last j) = d := (mem_filter.mp sh).2
    change append (Fin.init s) = s
    unfold append
    rw [← he]
    exact Fin.snoc_init_self s
  · intro u _
    exact Fin.init_snoc _ _

end Erdos1110.Menu

end MenuCarry

section PriceGainLocal

open Finset Real
namespace Erdos1110.Price

variable {Q : ℕ} {δ ε : ℝ} {C : Fin Q → ℝ}

lemma log_quadratic {x : ℝ} (hδu : δ ≤ 1/2) (lo : 1-δ ≤ x) (hi : x ≤ 1+δ) :
    x-1-2*δ^2 ≤ log x := by
  have hx : 0 < x := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos hx)
  apply le_of_mul_le_mul_right _ hx
  rw [sub_mul 1, inv_mul_cancel₀ hx.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sq_nonneg δ)]

lemma log_linear {x : ℝ} (hδ : 0 ≤ δ) (hδu : δ ≤ 1/2) (lo : 1-δ ≤ x) :
    -2*δ ≤ log x := by
  have hp : 0 < 1-δ := by linarith
  apply le_trans _ (Real.log_le_log hp lo)
  nlinarith [log_quadratic hδu (le_refl (1-δ)) (by linarith)]

lemma first_split (hQ : 0 < Q) (hδ : 0 ≤ δ) (hs : ∑ t, C t = 1) :
    (∀ t, 1-δ ≤ (Q:ℝ)*C t ∧ (Q:ℝ)*C t ≤ 1+δ) ∨
    ∃ t, 1 + δ/Q ≤ (Q:ℝ)*C t := by
  by_cases h : ∃ t, 1 + δ/Q ≤ (Q:ℝ)*C t
  · exact Or.inr h
  push Not at h
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hu : δ/Q ≤ δ := div_le_self hδ (by exact_mod_cast hQ : 1 ≤ (Q:ℝ))
  have hs' : (∑ t, (1 + δ/Q - (Q:ℝ)*C t)) = δ := by
    rw [sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  left
  intro t
  have hi : 1 + δ/Q - (Q:ℝ)*C t ≤ δ := by
    exact (single_le_sum (f := fun j => 1 + δ/Q - (Q:ℝ)*C j)
      (fun j _ => sub_nonneg.mpr (h j).le) (mem_univ t)).trans_eq hs'
  constructor
  · linarith [div_nonneg hδ hq.le]
  · linarith [h t]

lemma first_rescue (hQ : 0 < Q) (hδ : 0 ≤ δ) (hδu : δ ≤ 1/2)
    {x : ℝ} (hx : 1 + δ/Q ≤ x) :
    0 < x ∧ δ / (2*Q) ≤ log x := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hu : δ/Q ≤ δ := div_le_self hδ (by exact_mod_cast hQ : 1 ≤ (Q:ℝ))
  have hz := div_nonneg hδ hq.le
  have hp : 0 < 1+δ/Q := by linarith
  refine ⟨hp.trans_le hx, ?_⟩
  apply le_trans _ (Real.log_le_log hp hx)
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [show δ/(2*Q) = δ/Q/2 by ring]
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul 1, inv_mul_cancel₀ hp.ne']
  nlinarith [mul_nonneg hz (show 0 ≤ 1-δ/Q by linarith)]

theorem first_normal {α : Type*} {s : Finset α} {μ : α → ℝ}
    (hs : ∑ t, C t = 1)
    (hc : ∀ t, 1-δ ≤ (Q:ℝ)*C t ∧ (Q:ℝ)*C t ≤ 1+δ)
    (hm : ∀ a ∈ s, 0 ≤ μ a) (hm1 : ∑ a ∈ s, μ a = 1)
    (σ : α → Equiv.Perm (Fin Q)) :
    (∑ t, mix C s μ σ t) = Q ∧
      ∀ t, 1-δ ≤ mix C s μ σ t ∧ mix C s μ σ t ≤ 1+δ := by
  have he (t : Fin Q) : mix C s μ σ t = ∑ a ∈ s, μ a * ((Q:ℝ) * C (σ a t)) := by
    rw [mix, mul_sum]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  constructor
  · simp_rw [he]
    rw [sum_comm]
    calc
      _ = ∑ a ∈ s, μ a * Q := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← mul_sum, Equiv.sum_comp, hs, mul_one]
      _ = _ := by rw [← sum_mul, hm1, one_mul]
  · intro t
    rw [he]
    constructor
    · calc
        _ = ∑ a ∈ s, μ a * (1-δ) := by rw [← sum_mul, hm1, one_mul]
        _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc _).1 (hm a ha)
    · calc
        _ ≤ ∑ a ∈ s, μ a * (1+δ) :=
          sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hc _).2 (hm a ha)
        _ = _ := by rw [← sum_mul, hm1, one_mul]

lemma second_rescue {x : ℝ} (hx : 2 < x) : 0 < x ∧ log 2 ≤ log x :=
  ⟨by linarith, Real.log_le_log (by norm_num) hx.le⟩

theorem second_normal (hQ : 0 < Q) (hε : 0 ≤ ε) (hεu : ε ≤ 1/4)
    (hs : ∑ t, C t = 1) (hc : ∀ t, (Q:ℝ)*C t ≤ 2)
    {s : Finset (Fin Q)} (hd : (1-ε)*(Q:ℝ) ≤ s.card)
    (σ : Equiv.Perm (Fin Q)) :
    1-2*ε ≤ partialMass C s σ ∧ 0 < partialMass C s σ ∧
      -4*ε ≤ log (partialMass C s σ) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hp : 0 < (s.card:ℝ) := (mul_pos (by linarith : 0 < 1-ε) hq).trans_le hd
  have hc' : (sᶜ.card:ℝ) + s.card = Q := by
    exact_mod_cast (show sᶜ.card + s.card = Q by simp)
  have ht : (Q:ℝ) * (∑ a ∈ s, C (σ a)) + (∑ a ∈ sᶜ, (Q:ℝ)*C (σ a)) = Q := by
    rw [← mul_sum, ← mul_add, sum_add_sum_compl, Equiv.sum_comp, hs, mul_one]
  have ho : (∑ a ∈ sᶜ, (Q:ℝ)*C (σ a)) ≤ (sᶜ.card:ℝ)*2 := by
    calc
      _ ≤ ∑ _a ∈ sᶜ, (2:ℝ) := sum_le_sum fun a _ => hc _
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hlo : 1-2*ε ≤ partialMass C s σ := by
    rw [partialMass, le_div_iff₀ hp]
    have hsc : (s.card:ℝ) ≤ Q := by linarith [show 0 ≤ (sᶜ.card:ℝ) by positivity]
    have h₁ := mul_le_mul_of_nonneg_left hsc (by linarith : 0 ≤ 1-2*ε)
    linarith
  exact ⟨hlo, by linarith, by
    linarith [log_linear (δ := 2*ε) (by linarith) (by linarith) hlo]⟩

end Erdos1110.Price

end PriceGainLocal

section MenuScores

namespace Erdos1110.Menu
open Finset Real Price

variable {Q j x P M : ℕ} {D : Finset ℕ} {B : ℕ → ℕ} {W : ℕ → Finset ℕ}

noncomputable def weight (W : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((W i).card : ℝ)

noncomputable def score (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) (j x : ℕ) : ℝ :=
  log ((labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j)

noncomputable def ratio (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M)
    (C : Fin Q → ℝ) (D : Finset ℕ) (t : Fin Q) :=
  mix C D (fun _ => ((D.card : ℝ)⁻¹)) (sigma hq hp hm) t

theorem ratio_step (hq : 0 < Q) (hp : Nat.Coprime Q (B j))
    (hm : Nat.Coprime Q (mult B j)) (W : ℕ → Finset ℕ) (x : ℕ) (t : Fin Q) :
    ratio hq hp hm (carryLaw Q B W j x) (W j) t =
      (Q : ℝ) * (labelCount Q B W (j+1) (child j x t) : ℝ) /
        ((W j).card * (labelCount Q B W j x : ℝ)) := by
  rw [label_step hq hp hm, ratio, mix, ← mul_sum]
  simp only [carryLaw]
  simp only [div_eq_mul_inv, mul_inv, Nat.cast_sum]
  rw [← sum_mul]
  ring

theorem score_step (hq : 0 < Q) (hp : Nat.Coprime Q (B j))
    (hm : Nat.Coprime Q (mult B j)) (hw : 0 < weight W j)
    (hc : 0 < labelCount Q B W j x) (hd : 0 < (W j).card)
    (t : Fin Q) (hs : 0 < ratio hq hp hm (carryLaw Q B W j x) (W j) t) :
    0 < labelCount Q B W (j+1) (child j x t) ∧
      score Q B W (j+1) (child j x t) = score Q B W j x +
        log (ratio hq hp hm (carryLaw Q B W j x) (W j) t) := by
  have ht : 0 < labelCount Q B W (j+1) (child j x t) := by
    by_contra! h
    rw [ratio_step, Nat.eq_zero_of_le_zero h] at hs
    simp only [Nat.cast_zero, mul_zero, zero_div, lt_self_iff_false] at hs
  refine ⟨ht, ?_⟩
  have h0 : 0 < (labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j := by positivity
  rw [score, score, ← Real.log_mul h0.ne' hs.ne', ratio_step,
    show weight W (j+1) = weight W j * (W j).card by exact prod_range_succ _ _, pow_succ]
  congr 1
  field_simp

theorem ratio_normal {δ : ℝ} {C : Fin Q → ℝ} (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (hd : 0 < D.card) (hC : ∑ i, C i = 1)
    (hc : ∀ i, 1-δ ≤ (Q:ℝ)*C i ∧ (Q:ℝ)*C i ≤ 1+δ) :
    (∑ i, ratio hq hp hm C D i) = Q ∧
      ∀ i, 1-δ ≤ ratio hq hp hm C D i ∧ ratio hq hp hm C D i ≤ 1+δ := by
  apply Price.first_normal hC hc
  · intro _ _
    positivity
  · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hd.ne'

theorem ratio_rescue {C : Fin Q → ℝ} (hq : 0 < Q) (hp : Nat.Coprime Q P)
    (hm : Nat.Coprime Q M) (hd : 0 < D.card) (t i : Fin Q)
    (hr : ∀ d ∈ D, d ≡ ((residuePerm hq hp hm t).symm i).val [MOD Q]) :
    ratio hq hp hm C D t = (Q:ℝ) * C i := by
  unfold ratio mix
  have he (d : ℕ) (hh : d ∈ D) : sigma hq hp hm d t = i := by
    exact ((sigma_label hq hp hm _ _ _).mpr (hr d hh)).trans
      ((residuePerm hq hp hm t).apply_symm_apply i)
  rw [← mul_sum, sum_congr rfl (fun d hd => congrArg C (he d hd)), sum_const,
    nsmul_eq_mul, ← mul_assoc ((D.card:ℝ)⁻¹), inv_mul_cancel₀, one_mul]
  exact_mod_cast hd.ne'

def residue (hq : 0 < Q) (d : ℕ) : Fin Q := ⟨d % Q, Nat.mod_lt d hq⟩

theorem residue_iff (hq : 0 < Q) (d : ℕ) (i : Fin Q) :
    residue hq d = i ↔ d ≡ i.val [MOD Q] := by
  rw [Fin.ext_iff]
  exact ⟨fun h => h.trans (Nat.mod_eq_of_lt i.isLt).symm,
    fun h => Eq.trans h (Nat.mod_eq_of_lt i.isLt)⟩

def EvenOn (hq : 0 < Q) (G : Finset (Fin Q)) (T : ℕ) (D : Finset ℕ) : Prop :=
  Set.MapsTo (residue hq) (D : Set ℕ) (G : Set (Fin Q)) ∧
  ∀ i ∈ G, (D.filter fun d => residue hq d = i).card = T

theorem EvenOn.card {hq : 0 < Q} {G : Finset (Fin Q)} {T : ℕ} (he : EvenOn hq G T D) :
    D.card = G.card * T := by
  rw [card_eq_sum_card_fiberwise he.1, sum_congr rfl he.2, sum_const, smul_eq_mul]

theorem ratio_partial {C : Fin Q → ℝ} {G : Finset (Fin Q)} {T : ℕ}
    (hq : 0 < Q) (hp : Nat.Coprime Q P) (hm : Nat.Coprime Q M) (t : Fin Q)
    (he : EvenOn hq G T D) (ht : 0 < T) :
    ratio hq hp hm C D t = partialMass C G (residuePerm hq hp hm t) := by
  have hs : (∑ d ∈ D, C (sigma hq hp hm d t)) =
      (T : ℝ) * ∑ i ∈ G, C (residuePerm hq hp hm t i) := by
    rw [← sum_fiberwise_of_maps_to (g := residue hq) (s := D) (t := G)
      (fun _ hd => he.1 hd), mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hu (d : ℕ) (hd : d ∈ D.filter fun d => residue hq d = i) :
        C (sigma hq hp hm d t) = C (residuePerm hq hp hm t i) :=
      congrArg C ((sigma_label hq hp hm d i.val t).mpr
        ((residue_iff hq d i).mp (mem_filter.mp hd).2))
    rw [sum_congr rfl hu, sum_const, nsmul_eq_mul, he.2 i hi]
  rw [ratio, mix, ← mul_sum, hs, he.card, Nat.cast_mul, partialMass]
  simp only [div_eq_mul_inv, mul_inv]
  rw [show ((G.card:ℝ)⁻¹ * (T:ℝ)⁻¹) * ((T:ℝ) * ∑ i ∈ G,
      C (residuePerm hq hp hm t i)) =
      (G.card:ℝ)⁻¹ * ∑ i ∈ G, C (residuePerm hq hp hm t i) by
        rw [mul_assoc, ← mul_assoc ((T:ℝ)⁻¹), inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_mul]]
  ring

@[simp] theorem label_zero (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) :
    labelCount Q B W 0 0 = 1 := by
  simp [labelCount, fiber, fiberSet, Nat.ModEq]

@[simp] theorem score_zero (Q : ℕ) (B : ℕ → ℕ) (W : ℕ → Finset ℕ) :
    score Q B W 0 0 = 0 := by
  simp [score, weight]

theorem score_cap {b : ℝ} (hq : 0 < Q)
    (hw : 0 < weight W j) (hc : 0 < labelCount Q B W j x)
    (hu : (labelCount Q B W j x : ℝ) * (Q : ℝ)^j ≤ exp (j * b) * weight W j) :
    score Q B W j x ≤ j * b :=
  (Real.log_le_iff_le_exp (by positivity :
    0 < (labelCount Q B W j x : ℝ) * (Q : ℝ)^j / weight W j)).mpr
    ((div_le_iff₀ hw).mpr hu)

end Erdos1110.Menu

end MenuScores

section MenuBank

namespace Erdos1110.Menu
open Finset Price

abbrev Profile (Q : ℕ) := ℕ → Option (Fin Q)

def increment {Q : ℕ} : Option (Fin Q) → ℕ
  | none => 0
  | some _ => 1

def rescues {Q : ℕ} (j : ℕ) (s : Profile Q) : ℕ :=
  ∑ i ∈ range j, increment (s i)

structure Bank (Q : ℕ) where
  pos : 0 < Q
  modulus : Option (Fin Q) → ℕ
  digits : Option (Fin Q) → Finset ℕ
  tall : ∀ a, Q < modulus a
  prime : ∀ a, Nat.Coprime Q (modulus a)
  size : ∀ a, Q ≤ (digits a).card
  peel : ∀ a, Set.InjOn (fun d => d % modulus a) (digits a : Set ℕ)
  fixed : ∀ i j, modulus (some i) = modulus (some j)
  rescue : ∀ i, ∀ d ∈ digits (some i), d ≡ i.val [MOD Q]

namespace Bank

variable {Q j x n : ℕ} (b : Bank Q) (s : Profile Q)

def P : ℕ → ℕ := fun i => b.modulus (s i)

def W : ℕ → Finset ℕ := fun i => b.digits (s i)

def count (j x : ℕ) := labelCount Q (b.P s) (b.W s) j x

def valid (j x : ℕ) (s : Profile Q) := 0 < b.count s j x

noncomputable def F (j x : ℕ) (s : Profile Q) := score Q (b.P s) (b.W s) j x

noncomputable def C (j x : ℕ) := carryLaw Q (b.P s) (b.W s) j x

theorem prime_mult (j : ℕ) : Nat.Coprime Q (mult (b.P s) j) := by
  induction j with
  | zero => simp [mult]
  | succ j ih =>
    rw [mult, prod_range_succ]
    exact ih.mul_right (b.prime (s j))

noncomputable def gain (j x : ℕ) (a : Option (Fin Q)) (t : Fin Q) : ℝ :=
  ratio b.pos (b.prime a) (b.prime_mult s j) (b.C s j x) (b.digits a) t

theorem weight_pos (j : ℕ) : 0 < weight (b.W s) j :=
  prod_pos fun i _ => Nat.cast_pos.mpr (b.pos.trans_le (b.size (s i)))

theorem prefix_eq {u : Profile Q} (hu : ∀ i < j, s i = u i) (x : ℕ) :
    mult (b.P s) j = mult (b.P u) j ∧
    b.count s j x = b.count u j x ∧
    b.F j x s = b.F j x u ∧ b.C s j x = b.C u j x := by
  have hm : mult (b.P s) j = mult (b.P u) j :=
    prod_congr rfl fun i hi => congrArg b.modulus (hu i (mem_range.mp hi))
  have hw : weight (b.W s) j = weight (b.W u) j :=
    prod_congr rfl fun i hi => by simp only [W, hu i (mem_range.mp hi)]
  have hD : (fun i : Fin j => b.W s i.val) = (fun i : Fin j => b.W u i.val) :=
    funext fun i => congrArg b.digits (hu i.val i.isLt)
  have hV (d : Fin j → ℕ) : wordValue Q (b.P s) (rawWord d) j =
      wordValue Q (b.P u) (rawWord d) j := by
    suffices ∀ k ≤ j, wordValue Q (b.P s) (rawWord d) k =
        wordValue Q (b.P u) (rawWord d) k from this j le_rfl
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [wordValue_succ, wordValue_succ, ih (by omega),
        show b.P s k = b.P u k from congrArg b.modulus (hu k hk)]
  have hc : labelCount Q (b.P s) (b.W s) j x = labelCount Q (b.P u) (b.W u) j x := by
    unfold labelCount fiber fiberSet
    rw [hm, hD]
    simp_rw [hV]
  refine ⟨hm, hc, ?_, ?_⟩
  · unfold F score
    rw [hc, hw]
  · funext i
    unfold C carryLaw carrySet words
    rw [hc, hm, hD]
    simp_rw [hV]

theorem ratio_congr {P P' M M' : ℕ} {hQ : 0 < Q} {hp : Nat.Coprime Q P}
    {hp' : Nat.Coprime Q P'} {hm : Nat.Coprime Q M} {hm' : Nat.Coprime Q M'}
    {C C' : Fin Q → ℝ} {D D' : Finset ℕ} {t : Fin Q}
    (hP : P = P') (hM : M = M') (hC : C = C') (hD : D = D') :
    ratio hQ hp hm C D t = ratio hQ hp' hm' C' D' t := by
  subst P M C D
  rfl

theorem advance (hv : b.valid j x s) (a : Option (Fin Q)) (t : Fin Q)
    (hg : 0 < b.gain s j x a t) :
    ∃ u : Profile Q, b.valid (j+1) (child j x t) u ∧
      rescues (j+1) u = rescues j s + increment a ∧
      b.F (j+1) (child j x t) u = b.F j x s + Real.log (b.gain s j x a t) := by
  let u := Function.update s j a
  have hu : u j = a := Function.update_self _ _ _
  have he (i : ℕ) (hi : i < j) : s i = u i := (Function.update_of_ne hi.ne _ _).symm
  obtain ⟨hm,hc,hF,hC⟩ := b.prefix_eq s he x
  have hr : rescues (j+1) u = rescues j s + increment a := by
    rw [rescues, sum_range_succ, hu, rescues]
    exact congrArg (· + increment a) (sum_congr rfl (fun i hi =>
      congrArg increment (he i (mem_range.mp hi)).symm))
  have hvu : 0 < labelCount Q (b.P u) (b.W u) j x :=
    (show 0 < b.count s j x from hv).trans_eq hc
  have hg' : b.gain s j x a t = b.gain u j x (u j) t := by
    exact ratio_congr (congrArg b.modulus hu.symm) hm hC (congrArg b.digits hu.symm)
  rw [hg'] at hg
  obtain ⟨hv',hF'⟩ := score_step b.pos (b.prime (u j)) (b.prime_mult u j)
    (b.weight_pos u j) hvu (b.pos.trans_le (b.size (u j))) t hg
  refine ⟨u,hv',hr,?_⟩
  rw [hF, hg']
  exact hF'

theorem rescue_move (hv : b.valid j x s) (i : Fin Q)
    (hi : 0 < (Q : ℝ) * b.C s j x i) :
    ∃ next : Fin Q → Profile Q,
      (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      ∀ t, rescues (j+1) (next t) = rescues j s + 1 ∧
        b.F (j+1) (child j x t) (next t) =
          b.F j x s + Real.log ((Q : ℝ) * b.C s j x i) := by
  let hp := b.prime (some i)
  let hm := b.prime_mult s j
  have one (t : Fin Q) :
      ∃ u, b.valid (j+1) (child j x t) u ∧
      rescues (j+1) u = rescues j s + 1 ∧
      b.F (j+1) (child j x t) u = b.F j x s + Real.log ((Q : ℝ) * b.C s j x i) := by
    let r := (residuePerm b.pos hp hm t).symm i
    have hg : b.gain s j x (some r) t = (Q : ℝ) * b.C s j x i := by
      exact (ratio_congr (b.fixed r i) rfl rfl rfl).trans
        (ratio_rescue b.pos hp hm (b.pos.trans_le (b.size (some r))) t i (b.rescue r))
    rw [← hg]
    exact b.advance s hv (some r) t (hg.symm ▸ hi)
  choose next hv' hr hF using one
  exact ⟨next,hv',fun t => ⟨hr t,hF t⟩⟩

theorem normal_move (hv : b.valid j x s)
    (hi : ∀ t, 0 < b.gain s j x none t) :
    ∃ next : Fin Q → Profile Q,
      (∀ t, b.valid (j+1) (child j x t) (next t)) ∧
      ∀ t, rescues (j+1) (next t) = rescues j s ∧
        b.F (j+1) (child j x t) (next t) = b.F j x s + Real.log (b.gain s j x none t) := by
  choose next hv' hr hF using (fun t => b.advance s hv none t (hi t))
  exact ⟨next,hv',fun t => ⟨hr t,hF t⟩⟩

theorem uniform (hu : UniformTransport Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ x < Q^n, ∀ s, b.valid n x s → b.F n x s ≤ n*ε := by
  let B := univ.sup fun i => b.modulus i + (b.digits i).sup id
  obtain ⟨N,hN⟩ := hu B ε hε
  refine ⟨N, fun n hn x _ u hv => ?_⟩
  have hpu : ValidProfile Q B n (b.P u) (b.W u) := by
    intro i _
    have hB : b.modulus (u i) + (b.digits (u i)).sup id ≤ B :=
      le_sup (f := fun i => b.modulus i + (b.digits i).sup id) (mem_univ _)
    refine ⟨b.tall _, (Nat.le_add_right _ _).trans hB, (b.prime _).symm,
      b.size _, ?_, b.peel _⟩
    intro d hd
    exact (show d ≤ (b.digits (u i)).sup id from le_sup (f := id) hd).trans
      ((Nat.le_add_left _ _).trans hB)
  exact score_cap b.pos (b.weight_pos u n) hv (hN n hn _ _ hpu _)

end Bank

end Erdos1110.Menu

end MenuBank

section PriceGain

open Finset Real
open scoped Classical

namespace Erdos1110.Price

variable {Q n : ℕ} {A : ℕ → ℕ → ℝ} {R : ℕ → ℕ → ℕ} {δ ε η b : ℝ}

lemma sum_children (Q j : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ range (Q^(j+1)), f y) =
      ∑ x ∈ range (Q^j), ∑ t : Fin Q, f (child j x t) := by
  have blocks (a k : ℕ) :
      (∑ i ∈ range (a*k), f i) = ∑ i ∈ range a, ∑ x ∈ range k, f (x+i*k) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
      exact congrArg (_ + ·) (sum_congr rfl fun x _ => by rw [add_comm])
  rw [pow_succ', blocks, sum_comm]
  exact sum_congr rfl fun x _ => (Fin.sum_univ_eq_sum_range (fun t => f (x+t*Q^j)) Q).symm

lemma tree_pointwise (hQ : 0 < Q) (F : ℕ → ℕ → ℝ) (h0 : 0 ≤ F 0 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ t : Fin Q, F j x ≤ F (j+1) (child j x t)) :
    ∀ x < Q^n, 0 ≤ F n x := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    rw [show x=0 by omega]
    exact h0
  | succ n ih =>
    intro x hx
    have hp : 0 < Q^n := Nat.pow_pos hQ
    have he : x / Q^n < Q :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ'] at hx)
    let t : Fin Q := ⟨x/Q^n, he⟩
    have hm := Nat.mod_lt x hp
    have a := ih (fun j hj => step j (Nat.lt_succ_of_lt hj)) _ hm
    have e : child n (x % Q^n) t = x := by
      unfold child t
      dsimp only
      rw [mul_comm, Nat.mod_add_div]
    exact e ▸ a.trans (step n (Nat.lt_succ_self n) _ hm t)

lemma tree_mean (Q : ℕ) (F : ℕ → ℕ → ℝ) (h0 : 0 ≤ F 0 0)
    (step : ∀ j < n, ∀ x < Q^j,
      Q * F j x ≤ ∑ t : Fin Q, F (j+1) (child j x t)) :
    0 ≤ ∑ x ∈ range (Q^n), F n x := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [sum_children]
    have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
    apply le_trans (mul_nonneg (Nat.cast_nonneg Q) prev)
    rw [mul_sum]
    exact sum_le_sum fun x hx => step n (Nat.lt_succ_self n) x (mem_range.mp hx)

noncomputable def score (Q : ℕ) (δ : ℝ) (A : ℕ → ℕ → ℝ) (R : ℕ → ℕ → ℕ)
    (j x : ℕ) : ℝ :=
  A j x + 2*δ^2*j - (δ/(2*Q)) * R j x

lemma first_score (hδu : δ ≤ 1/2) {j x : ℕ} (st : FirstStep Q δ A R j x) :
    Q * score Q δ A R j x ≤
      ∑ t : Fin Q, score Q δ A R (j+1) (child j x t) := by
  rcases st with ⟨r, hr, he⟩ | he
  · calc
      _ = ∑ t : Fin Q, (score Q δ A R j x + r t - 1) := by
        rw [sum_sub_distrib, sum_add_distrib, hr, sum_const, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨lo,hi,hr',ha⟩ := he t
        unfold score
        rw [hr', ha, Nat.cast_add, Nat.cast_one]
        linarith [log_quadratic hδu lo hi]
  · calc
      _ = ∑ _t : Fin Q, score Q δ A R j x := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨hr,ha⟩ := he t
        unfold score
        rw [hr]
        simp only [Nat.cast_add, Nat.cast_one]
        linarith [sq_nonneg δ]

lemma first_mean (hQ : 0 < Q) (hδ : 0 < δ) (hδu : δ ≤ 1/2) (hb : b ≤ δ^2)
    (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, FirstStep Q δ A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    (∑ x ∈ range (Q^n), (R n x : ℝ)) ≤ 6*Q*δ*n*(Q:ℝ)^n := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hm := tree_mean (n := n) Q (score Q δ A R) (by simp [score, ha, hr])
    (fun j hj x hx => first_score hδu (steps j hj x hx))
  have hi : (δ/(2*Q)) * (∑ x ∈ range (Q^n), (R n x : ℝ)) ≤
      (Q:ℝ)^n * (3*δ^2*n) := by
    have hbound : 0 ≤ ∑ x ∈ range (Q^n), (3*δ^2*n - (δ/(2*Q)) * R n x) := by
      refine hm.trans (sum_le_sum fun x hx => ?_)
      unfold score
      linarith [cap x (mem_range.mp hx), mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, ← mul_sum] at hbound
    exact sub_nonneg.mp hbound
  apply le_of_mul_le_mul_left _ (show 0 < δ/(2*Q) by positivity)
  exact hi.trans_eq (by field_simp; ring)

theorem first_pass (hQ : 0 < Q) (hn : 0 < n) (hδ : 0 < δ) (hδu : δ ≤ 1/2)
    (hη : 0 < η) (hb : b ≤ δ^2) (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, FirstStep Q δ A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    (∀ x < Q^n, -2*δ*n ≤ A n x) ∧
      (1-6*Q*δ/η)*(Q:ℝ)^n ≤ (goodLabels Q n η R).card := by
  constructor
  · have aux : ∀ x < Q^n, 0 ≤ A n x + 2*δ*n := by
      refine tree_pointwise (n := n) hQ (fun j x => A j x + 2*δ*j) (by simp [ha]) ?_
      intro j hj x hx t
      rw [Nat.cast_add, Nat.cast_one]
      rcases steps j hj x hx with ⟨r, _, he⟩ | he
      · obtain ⟨lo, _, _, hg⟩ := he t
        linarith [log_linear hδ.le hδu lo]
      · have hd : 0 ≤ δ/(2*Q) := by positivity
        linarith [(he t).2]
    exact fun x hx => by linarith [aux x hx]
  · have hm := first_mean hQ hδ hδu hb ha hr steps cap
    have h₁ : ∑ _x ∈ range (Q^n), η*n ≤
        ∑ x ∈ range (Q^n), ((R n x : ℝ) + if (R n x : ℝ) ≤ η*n then η*n else 0) := by
      refine sum_le_sum fun x _ => ?_
      split
      · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      · rename_i he
        rw [add_zero]
        exact (not_le.mp he).le
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, sum_add_distrib,
      ← sum_filter, sum_const, nsmul_eq_mul] at h₁
    apply le_of_mul_le_mul_right _ (show 0 < η*n by positivity)
    unfold goodLabels
    calc
      _ = (Q:ℝ)^n*(η*n) - 6*Q*δ*n*(Q:ℝ)^n := by field_simp
      _ ≤ _ := by linarith

theorem second_pass (hQ : 0 < Q) (hε : 0 ≤ ε) (ha : A 0 0 = 0) (hr : R 0 0 = 0)
    (steps : ∀ j < n, ∀ x < Q^j, SecondStep Q ε A R j x)
    (cap : ∀ x < Q^n, A n x ≤ n*b) :
    ∀ x < Q^n, -4*ε*n ≤ A n x ∧ (R n x : ℝ) ≤ (4*ε+b)*n/log 2 := by
  let F (j x : ℕ) := A j x + 4*ε*j - log 2 * R j x
  have aux : ∀ x < Q^n, 0 ≤ F n x := by
    refine tree_pointwise hQ F (by simp [F,ha,hr]) ?_
    intro j hj x hx t
    unfold F
    rcases steps j hj x hx with he | he
    · rw [(he t).1, Nat.cast_add, Nat.cast_one]
      linarith [(he t).2]
    · rw [(he t).1]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [(he t).2]
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  intro x hx
  have h := aux x hx
  unfold F at h
  constructor
  · linarith [mul_nonneg hl.le (Nat.cast_nonneg (R n x))]
  · rw [le_div_iff₀ hl]
    linarith [cap x hx]

end Erdos1110.Price

end PriceGain

section PriceBudget

open Real Filter

namespace Erdos1110.Price

noncomputable def rawCount (e δ : ℝ) (n : ℕ) : ℕ :=
  ⌊exp (n*(e-2*δ))⌋₊

noncomputable def coarseRate (e δ ε : ℝ) (n : ℕ) : ℝ :=
  log ((1-ε)*rawCount e δ n) - 4*ε

noncomputable def coarseCount (e δ ε : ℝ) (n N : ℕ) : ℕ :=
  ⌊exp (N*coarseRate e δ ε n)⌋₊

noncomputable def paddedDrift (u h j η : ℝ) (n : ℕ) : ℝ :=
  n*u + ⌈(n:ℝ)*η⌉₊*h + j

noncomputable def upperDrift (u h j j₂ η ε : ℝ) (n N : ℕ) : ℝ :=
  N*paddedDrift u h j η n + (⌈(5*ε/log 2)*N⌉₊:ℝ)*n*h + j₂

lemma rawCount_le {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) {δ : ℝ}
    (hδ : 0 ≤ δ) (n : ℕ) :
    Q^n * rawCount (log ((L:ℝ)/Q)) δ n ≤ L^n := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have e : (rawCount (log ((L:ℝ)/Q)) δ n : ℝ) ≤ (L:ℝ)^n / (Q:ℝ)^n := by
    calc
      _ ≤ exp (n*(log ((L:ℝ)/Q)-2*δ)) := Nat.floor_le (exp_pos _).le
      _ ≤ exp (n*log ((L:ℝ)/Q)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n))
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow]
  rw [le_div_iff₀ (by positivity)] at e
  rw [mul_comm]
  exact_mod_cast e

private lemma floor_log {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌊exp x⌋₊ ∧ x - log 2 < log (⌊exp x⌋₊ : ℝ) := by
  have hpos := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr hx)
  have ha : (1:ℝ) ≤ ⌊exp x⌋₊ := by exact_mod_cast hpos
  have hl : exp x < (⌊exp x⌋₊ : ℝ) * 2 := by linarith [Nat.lt_floor_add_one (exp x)]
  have he := Real.log_lt_log (exp_pos _) hl
  rw [Real.log_exp, Real.log_mul (by linarith) (by norm_num)] at he
  exact ⟨hpos, by linarith⟩

private lemma eventually_large {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < n*a := by
  obtain ⟨m, hm⟩ := exists_nat_gt (B/a)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (div_lt_iff₀ ha).mp (hm.trans_le (by exact_mod_cast hn))

private lemma choose_tolerances {Q : ℕ} {e u c h : ℝ} (hQ : 0 < Q) (hc : 0 < c)
    (hh : 0 < h) (he : c*u < e) :
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*(Q:ℝ)*δ/η ∧
      c*(u+η*h+(5*ε/log 2)*h) < e-2*δ := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hq1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  let D := 2+c*h*(1+5/log 2)
  have hD : 0 < D := by unfold D; positivity
  let t := min (1/4) ((e-c*u)/(2*D))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht' : t ≤ 1/4 := min_le_left _ _
  have hloss : t*(2*D) ≤ e-c*u :=
    (le_div_iff₀ (by positivity : 0 < 2*D)).mp (min_le_right _ _)
  let δ := t*t/(6*(Q:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hdt : δ ≤ t := (div_le_iff₀ (by positivity : 0 < 6*(Q:ℝ))).mpr
    (mul_le_mul_of_nonneg_left (by linarith) ht.le)
  refine ⟨δ,t,t,hd,by linarith,ht,ht',ht,ht',?_,?_⟩
  · unfold δ
    field_simp
  · have hh' : c*(u+t*h+(5*t/log 2)*h) + 2*δ ≤ c*u + t*D := by
      unfold D
      rw [show 5*t/log 2 = (5/log 2)*t by ring]
      linarith
    linarith

private lemma final_budget {e u c h j δ η ε : ℝ} {n : ℕ}
    (hn : 0 < n) (hu : 0 < u) (hc : 0 < c) (hh : 0 < h) (hε : 0 < ε)
    (hr : 0 < coarseRate e δ ε n)
    (hgap : c*(paddedDrift u h j η n + (5*ε/log 2)*n*h) < coarseRate e δ ε n)
    (B j₂ : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < coarseCount e δ ε n N ∧
      B < (n:ℝ)*N*u ∧
      c*upperDrift u h j j₂ η ε n N + B < log (coarseCount e δ ε n N : ℝ) := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  filter_upwards [eventually_ge_atTop 1, eventually_large (mul_pos hn' hu) B,
      eventually_large (sub_pos.mpr hgap) (log 2 + c*(n*h+j₂) + B)] with N hN hB hM
  have hfloor := floor_log (mul_nonneg (Nat.cast_nonneg N) hr.le)
  refine ⟨hN, hfloor.1, by linarith, ?_⟩
  have hc' := Nat.ceil_lt_add_one (show 0 ≤ (5*ε/log 2)*N by positivity)
  have hextra := mul_le_mul_of_nonneg_right hc'.le (mul_pos hn' hh).le
  have huf : upperDrift u h j j₂ η ε n N ≤
      N * (paddedDrift u h j η n + (5*ε/log 2)*n*h) + (n*h+j₂) := by
    unfold upperDrift
    linarith
  unfold coarseCount
  linarith [hfloor.2, mul_le_mul_of_nonneg_left huf hc.le]

theorem price_budget {Q : ℕ} {e u c h j : ℝ} (hQ : 0 < Q) (hu : 0 < u)
    (hc : 0 < c) (hh : 0 < h) (hj : 0 ≤ j) (he : c*u < e) (B : ℝ) :
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*(Q:ℝ)*δ/η ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 ≤ rawCount e δ n ∧
        ⌈(n:ℝ)*η⌉₊*h + j < n*h ∧ 0 < coarseRate e δ ε n ∧
        ∀ j₂ : ℝ, ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < coarseCount e δ ε n N ∧
          B < (n:ℝ)*N*u ∧
          c*upperDrift u h j j₂ η ε n N + B < log (coarseCount e δ ε n N : ℝ) := by
  obtain ⟨δ,η,ε,hd,hdu,ht,htu,hε,hεu,hformula,hgap⟩ := choose_tolerances hQ hc hh he
  refine ⟨δ,η,ε,hd,hdu,ht,htu,hε,hεu,hformula,?_⟩
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hraw : 0 < e-2*δ := lt_trans (by positivity) hgap
  have hs : 0 < (1-η)*h := mul_pos (by linarith) hh
  filter_upwards [eventually_ge_atTop 1, eventually_large hraw (log 2),
      eventually_large hs (h+j),
      eventually_large (sub_pos.mpr hgap) (log 2 - log (1-ε) + 4*ε + c*(h+j))]
      with n hn hnT hnH hnM
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hm : 2 ≤ rawCount e δ n := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat]
    exact ((Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp hnT).le
  have hf := floor_log (mul_pos hn' hraw).le
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*η by positivity)
  have hextra := mul_le_mul_of_nonneg_right hceil.le hh.le
  have huf : paddedDrift u h j η n + (5*ε/log 2)*n*h ≤
      n * (u+η*h+(5*ε/log 2)*h) + (h+j) := by
    unfold paddedDrift
    linarith
  have hgap' : c*(paddedDrift u h j η n + (5*ε/log 2)*n*h) < coarseRate e δ ε n := by
    have hcnt : 0 < (rawCount e δ n : ℝ) := by exact_mod_cast (show 0 < rawCount e δ n by omega)
    unfold coarseRate
    rw [Real.log_mul (by linarith) hcnt.ne']
    have hrnd : n*(e-2*δ) - log 2 < log (rawCount e δ n : ℝ) := hf.2
    linarith [mul_le_mul_of_nonneg_left huf hc.le]
  have hr : 0 < coarseRate e δ ε n := by
    apply lt_trans _ hgap'
    unfold paddedDrift
    positivity
  refine ⟨hn, hm, by linarith, hr, ?_⟩
  exact final_budget hn hu hc hh hε hr hgap' B

private lemma leaf_count {Q k f : ℕ} {a e M : ℝ} (hQ : 0 < Q) (hf : 0 < f)
    (hM : 0 < M) (hm : (Q:ℝ)^k * exp (k*e) ≤ M)
    (hs : -a*k ≤ log ((f:ℝ)*Q^k/M)) :
    ⌊exp (k*(e-a))⌋₊ ≤ f := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have he := (le_div_iff₀ hM).mp ((Real.le_log_iff_exp_le (by positivity)).mp hs)
  have hu : exp (k*(e-a)) ≤ (f:ℝ) := by
    apply le_of_mul_le_mul_right _ (pow_pos hq k)
    calc
      _ = exp (-a*k) * ((Q:ℝ)^k * exp (k*e)) := by
        rw [show k*(e-a) = -a*k + k*e by ring, Real.exp_add]
        ring
      _ ≤ exp (-a*k) * M := mul_le_mul_of_nonneg_left hm (exp_pos _).le
      _ ≤ _ := he
  exact_mod_cast (Nat.floor_le (exp_pos _).le).trans hu

lemma first_count {Q L n f : ℕ} {δ : ℝ} (hQ : 0 < Q) (hL : 0 < L)
    (hf : 0 < f) (hs : -2*δ*n ≤ log ((f:ℝ)*Q^n/(L:ℝ)^n)) :
    rawCount (log ((L:ℝ)/Q)) δ n ≤ f := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  unfold rawCount
  refine leaf_count hQ hf (pow_pos hl n) ?_ ?_
  · rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow,
      mul_div_cancel₀ _ (pow_pos hq n).ne']
  · linarith

lemma second_count {Q n N f : ℕ} {δ ε e M : ℝ} (hQ : 0 < Q) (hf : 0 < f)
    (hM : 0 < M) (hε : ε < 1) (ht : 0 < rawCount e δ n)
    (hm : ((1-ε)*(Q:ℝ)^n*rawCount e δ n)^N ≤ M)
    (hs : -4*ε*N ≤ log ((f:ℝ)*((Q^n:ℕ):ℝ)^N/M)) :
    coarseCount e δ ε n N ≤ f := by
  have ht' : 0 < (rawCount e δ n:ℝ) := by exact_mod_cast ht
  unfold coarseCount coarseRate
  refine leaf_count (Q := Q^n) (Nat.pow_pos hQ) hf hM ?_ ?_
  · rw [Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (mul_pos (sub_pos.mpr hε) ht'),
      ← mul_pow, mul_left_comm, ← mul_assoc]
    exact hm
  · linarith

lemma first_rescue_count {n R : ℕ} {η : ℝ} (hr : (R:ℝ) ≤ η*n) :
    R ≤ ⌈(n:ℝ)*η⌉₊ := by
  have h := Nat.le_ceil ((n:ℝ)*η)
  exact_mod_cast (hr.trans (by simpa only [mul_comm η] using h :
    η*n ≤ (⌈(n:ℝ)*η⌉₊:ℝ)))

lemma second_rescue_count {N R : ℕ} {ε b : ℝ} (hb : b ≤ ε)
    (hr : (R:ℝ) ≤ (4*ε+b)*N/log 2) :
    R ≤ ⌈(5*ε/log 2)*N⌉₊ := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have h : (R:ℝ) ≤ (5*ε/log 2)*N := by
    rw [div_mul_eq_mul_div]
    exact hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hlog.le)
  exact_mod_cast h.trans (Nat.le_ceil _)

end Erdos1110.Price

end PriceBudget

section PriceTree

open Finset Real
open scoped Classical

namespace Erdos1110.Price

variable {S : Type*} {Q n : ℕ} {δ ε η b : ℝ}

def FirstMove (Q : ℕ) (δ : ℝ) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ)
    (j x : ℕ) (s : S) (next : Fin Q → S) : Prop :=
  (∃ r : Fin Q → ℝ, (∑ t, r t) = Q ∧ ∀ t : Fin Q,
    1-δ ≤ r t ∧ r t ≤ 1+δ ∧ R (j+1) (next t) = R j s ∧
      F (j+1) (child j x t) (next t) = F j x s + log (r t)) ∨
  (∀ t : Fin Q, R (j+1) (next t) = R j s + 1 ∧
    F j x s + δ/(2*Q) ≤ F (j+1) (child j x t) (next t))

def SecondMove (Q : ℕ) (ε : ℝ) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ)
    (j x : ℕ) (s : S) (next : Fin Q → S) : Prop :=
  (∀ t : Fin Q, R (j+1) (next t) = R j s ∧
    F j x s - 4*ε ≤ F (j+1) (child j x t) (next t)) ∨
  (∀ t : Fin Q, R (j+1) (next t) = R j s + 1 ∧
    F j x s + log 2 ≤ F (j+1) (child j x t) (next t))

lemma choose_tree (hQ : 0 < Q) (V : ℕ → ℕ → S → Prop)
    (move : ℕ → ℕ → S → (Fin Q → S) → Prop) (s0 : S) (hv : V 0 0 s0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧ move j x s next) :
    ∃ T : ℕ → ℕ → S, T 0 0 = s0 ∧ (∀ j ≤ n, ∀ x < Q^j, V j x (T j x)) ∧
      ∀ j < n, ∀ x < Q^j, move j x (T j x) (fun t => T (j+1) (child j x t)) := by
  have pick (j x : ℕ) (s : S) :
      ∃ f : Fin Q → S, j < n → x < Q^j → V j x s →
        (∀ t, V (j+1) (child j x t) (f t)) ∧ move j x s f := by
    by_cases h : j < n ∧ x < Q^j ∧ V j x s
    · obtain ⟨f,hf⟩ := step j h.1 x h.2.1 s h.2.2
      exact ⟨f, fun _ _ _ => hf⟩
    · exact ⟨fun _ => s0, fun hj hx hs => (h ⟨hj,hx,hs⟩).elim⟩
  let f (j x : ℕ) (s : S) := (pick j x s).choose
  have hf (j x : ℕ) (s : S) := (pick j x s).choose_spec
  let T : ℕ → ℕ → S := Nat.rec (motive := fun _ => ℕ → S) (fun _ => s0) (fun j prev y =>
    f j (y % Q^j) (prev (y % Q^j)) ⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩)
  have he (j x : ℕ) (hx : x < Q^j) (t : Fin Q) :
      T (j+1) (child j x t) = f j x (T j x) t := by
    let y := child j x t
    have hm : y % Q^j = x := by
      unfold y child
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hd : y/Q^j % Q = t.val := by
      unfold y child
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hQ), Nat.div_eq_of_lt hx, zero_add,
        Nat.mod_eq_of_lt t.isLt]
    change f j (y % Q^j) (T j (y % Q^j)) ⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩ = _
    rw [hm, show (⟨y/Q^j % Q, Nat.mod_lt _ hQ⟩ : Fin Q) = t from Fin.ext hd]
  have ht : ∀ j ≤ n, ∀ x < Q^j, V j x (T j x) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [pow_zero] at hx
      rw [show x = 0 by omega]
      exact hv
    | succ j ih =>
      intro hj y hy
      have hdiv : y / Q^j < Q := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hQ)).mpr
        (by rwa [pow_succ'] at hy)
      let t : Fin Q := ⟨y/Q^j, hdiv⟩
      have hx : y % Q^j < Q^j := Nat.mod_lt y (Nat.pow_pos hQ)
      have h : V (j+1) (child j (y % Q^j) t) (f j (y % Q^j) (T j (y % Q^j)) t) :=
        (hf j (y % Q^j) _ hj hx (ih (by omega) _ hx)).1 t
      rw [← he j (y % Q^j) hx t] at h
      have eq : child j (y % Q^j) t = y := by
        change y % Q^j + y / Q^j * Q^j = y
        rw [mul_comm, Nat.mod_add_div]
      rwa [eq] at h
  refine ⟨T, rfl, ht, ?_⟩
  intro j hj x hx
  rw [show (fun t : Fin Q => T (j+1) (child j x t)) = f j x (T j x) from funext (he j x hx)]
  exact (hf j x _ hj hx (ht j hj.le x hx)).2

theorem select_first (hQ : 0 < Q) (hn : 0 < n) (hδ : 0 < δ) (hδu : δ ≤ 1/2)
    (hη : 0 < η) (hb : b ≤ δ^2)
    (V : ℕ → ℕ → S → Prop) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ) (s0 : S)
    (hv : V 0 0 s0) (ha : F 0 0 s0 = 0) (hr : R 0 s0 = 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧
        FirstMove Q δ F R j x s next)
    (cap : ∀ x < Q^n, ∀ s, V n x s → F n x s ≤ n*b) :
    ∃ G : Finset ℕ, G ⊆ range (Q^n) ∧ (1-6*Q*δ/η)*(Q:ℝ)^n ≤ G.card ∧
      ∀ x ∈ G, ∃ s, V n x s ∧ -2*δ*n ≤ F n x s ∧ R n s ≤ ⌈(n:ℝ)*η⌉₊ := by
  obtain ⟨T,he,ht,hm⟩ := choose_tree hQ V (FirstMove Q δ F R) s0 hv step
  let A (j x : ℕ) := F j x (T j x)
  let B (j x : ℕ) := R j (T j x)
  have cmp (x : ℕ) (hx : x < Q^n) := cap x hx (T n x) (ht n le_rfl x hx)
  obtain ⟨low,size⟩ := first_pass (A := A) (R := B) hQ hn hδ hδu hη hb
    (by simp [A,he,ha]) (by simp [B,he,hr]) hm cmp
  refine ⟨goodLabels Q n η B, filter_subset _ _, size, ?_⟩
  intro x hx
  have h := mem_range.mp (mem_filter.mp hx).1
  exact ⟨T n x, ht n le_rfl x h, low x h, first_rescue_count (mem_filter.mp hx).2⟩

theorem select_second (hQ : 0 < Q) (hε : 0 ≤ ε) (hb : b ≤ ε)
    (V : ℕ → ℕ → S → Prop) (F : ℕ → ℕ → S → ℝ) (R : ℕ → S → ℕ) (s0 : S)
    (hv : V 0 0 s0) (ha : F 0 0 s0 = 0) (hr : R 0 s0 = 0)
    (step : ∀ j < n, ∀ x < Q^j, ∀ s, V j x s →
      ∃ next : Fin Q → S, (∀ t, V (j+1) (child j x t) (next t)) ∧
        SecondMove Q ε F R j x s next)
    (cap : ∀ x < Q^n, ∀ s, V n x s → F n x s ≤ n*b) :
    ∀ x < Q^n, ∃ s, V n x s ∧ -4*ε*n ≤ F n x s ∧ R n s ≤ ⌈(5*ε/log 2)*n⌉₊ := by
  obtain ⟨T,he,ht,hm⟩ := choose_tree hQ V (SecondMove Q ε F R) s0 hv step
  let A (j x : ℕ) := F j x (T j x)
  let B (j x : ℕ) := R j (T j x)
  have cmp (x : ℕ) (hx : x < Q^n) := cap x hx (T n x) (ht n le_rfl x hx)
  intro x hx
  obtain ⟨low,limit⟩ := second_pass (A := A) (R := B) hQ hε
    (by simp [A,he,ha]) (by simp [B,he,hr]) hm cmp x hx
  exact ⟨T n x, ht n le_rfl x hx, low, second_rescue_count hb limit⟩

end Erdos1110.Price

end PriceTree

section PriceHeight

open Real Filter
namespace Erdos1110.Price

noncomputable def firstHeight (h0 hR r1 : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  n*h0 + ⌈(n:ℝ)*η⌉₊*(hR-h0) + r1

noncomputable def secondHeight (h0 hR r1 r2 : ℕ) (η ε : ℝ) (n N : ℕ) : ℕ :=
  N*firstHeight h0 hR r1 η n + ⌈(5*ε/log 2)*N⌉₊*n*(hR-h0) + r2

noncomputable def physicalDrift (p q h w : ℕ) : ℝ :=
  log ((p^h:ℕ):ℝ) - log ((q^w:ℕ):ℝ)

variable {p q w h0 hR L : ℕ}

lemma drift_eq (p q h w : ℕ) : physicalDrift p q h w = h*log p - w*log q := by
  simp only [physicalDrift, Nat.cast_pow, Real.log_pow]

lemma first_drift (p q w : ℕ) (hh : h0 ≤ hR) (r1 : ℕ) (η : ℝ) (n : ℕ) :
    physicalDrift p q (firstHeight h0 hR r1 η n) (w*n) =
      paddedDrift (physicalDrift p q h0 w)
        (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) (log ((p^r1:ℕ):ℝ)) η n := by
  simp only [drift_eq, firstHeight, paddedDrift, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh,
    Nat.cast_pow, Real.log_pow]
  ring

lemma second_drift (p q w : ℕ) (hh : h0 ≤ hR) (r1 r2 : ℕ) (η ε : ℝ) (n N : ℕ) :
    physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) =
      upperDrift (physicalDrift p q h0 w)
        (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) (log ((p^r1:ℕ):ℝ))
        (log ((p^r2:ℕ):ℝ)) η ε n N := by
  unfold upperDrift
  rw [← first_drift p q w hh]
  simp only [drift_eq, secondHeight, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh,
    Nat.cast_pow, Real.log_pow]
  ring

lemma firstHeight_strict (hp : 1 < p) (hpow : q^w < p^h0)
    (hR r1 : ℕ) (η : ℝ) {n : ℕ} (hn : 0 < n) :
    q^(w*n) < p^(firstHeight h0 hR r1 η n) := by
  rw [pow_mul]
  refine (pow_lt_pow_left₀ hpow (Nat.zero_le _) hn.ne').trans_le ?_
  rw [← pow_mul, mul_comm h0]
  apply Nat.pow_le_pow_right hp.le
  unfold firstHeight
  omega

lemma secondHeight_strict (hp : 1 < p) (hpow : q^w < p^h0)
    (hR r1 r2 : ℕ) (η ε : ℝ) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    q^(w*n*N) < p^(secondHeight h0 hR r1 r2 η ε n N) := by
  rw [pow_mul _ (w*n)]
  refine (pow_lt_pow_left₀ (firstHeight_strict hp hpow hR r1 η hn)
    (Nat.zero_le _) hN.ne').trans_le ?_
  rw [← pow_mul, mul_comm (firstHeight _ _ _ _ _)]
  apply Nat.pow_le_pow_right hp.le
  unfold secondHeight
  omega

lemma firstHeight_lt (hp : 1 < p) (hh : h0 ≤ hR) {r1 n : ℕ} {η : ℝ}
    (h : ⌈(n:ℝ)*η⌉₊ * (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) +
        log ((p^r1:ℕ):ℝ) < n*(log ((p^hR:ℕ):ℝ)-log ((p^h0:ℕ):ℝ))) :
    firstHeight h0 hR r1 η n < n*hR := by
  have hl : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  suffices h' : (firstHeight h0 hR r1 η n:ℝ) < ((n*hR:ℕ):ℝ) by exact_mod_cast h'
  apply lt_of_mul_lt_mul_right _ hl.le
  simp only [Nat.cast_pow, Real.log_pow] at h
  simp only [firstHeight, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hh]
  linarith

theorem height_budget (hp : 1 < p) (hq : 0 < q) (hpow : q^w < p^h0) (hh : h0 < hR)
    {c : ℝ} (hc : 0 < c)
    (he : c * (log ((p^h0:ℕ):ℝ) - log ((q^w:ℕ):ℝ)) < log ((L:ℝ)/((q^w:ℕ):ℝ)))
    (r1 : ℕ) (B : ℝ) :
    let e := log ((L:ℝ)/((q^w:ℕ):ℝ))
    ∃ δ η ε : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < η ∧ η ≤ 1/4 ∧
      0 < ε ∧ ε ≤ 1/4 ∧ ε = 6*((q^w:ℕ):ℝ)*δ/η ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ 2 ≤ rawCount e δ n ∧
        firstHeight h0 hR r1 η n < n*hR ∧ 0 < coarseRate e δ ε n ∧
        ∀ r2 : ℕ, ∀ᶠ N : ℕ in atTop, 0 < N ∧ 0 < coarseCount e δ ε n N ∧
          B < physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) ∧
          c * physicalDrift p q (secondHeight h0 hR r1 r2 η ε n N) (w*n*N) + B <
            log (coarseCount e δ ε n N : ℝ) := by
  have hQ : 0 < q^w := Nat.pow_pos hq
  have hl : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  have hu : 0 < physicalDrift p q h0 w :=
    sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hQ) (by exact_mod_cast hpow))
  have hd : 0 < log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ) := by
    simp only [Nat.cast_pow, Real.log_pow, ← sub_mul]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hh)) hl
  have hj (r : ℕ) : 0 ≤ log ((p^r:ℕ):ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_nonneg (Nat.cast_nonneg _) hl.le
  obtain ⟨δ,η,ε,hδ,hδu,hη,hηu,hε,hεu,heq,hfirst⟩ :=
    price_budget hQ hu hc hd (hj r1) he B
  refine ⟨δ,η,ε,hδ,hδu,hη,hηu,hε,hεu,heq,?_⟩
  filter_upwards [hfirst] with n hn
  obtain ⟨hn, ht, hgt, hf, hsecond⟩ := hn
  refine ⟨hn, ht, firstHeight_lt hp hh.le hgt, hf, ?_⟩
  intro r2
  filter_upwards [hsecond (log ((p^r2:ℕ):ℝ))] with N hN
  obtain ⟨hN, hk, hB, hs⟩ := hN
  rw [second_drift p q w hh.le]
  refine ⟨hN, hk, hB.trans_le ?_, hs⟩
  have firstExtra : 0 ≤ (⌈(n:ℝ)*η⌉₊:ℝ) *
      (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) + log ((p^r1:ℕ):ℝ) := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) (hj _)
  have secondExtra : 0 ≤ (⌈(5*ε/log 2)*N⌉₊:ℝ)*n *
      (log ((p^hR:ℕ):ℝ) - log ((p^h0:ℕ):ℝ)) + log ((p^r2:ℕ):ℝ) := add_nonneg (mul_nonneg (by positivity) hd.le) (hj _)
  unfold upperDrift paddedDrift
  linarith [mul_nonneg (Nat.cast_nonneg N) firstExtra]

end Erdos1110.Price

end PriceHeight

section PricePad

open Finset Real
namespace Erdos1110.Price

variable {p Q n N h0 hR r r1 r2 k h H J C : ℕ} {η ε : ℝ}

lemma cap_columns (hp : 1 < p) (hr : 0 < r) (C : ℕ) :
    ∃ J : ℕ, r ∣ J ∧ C < p^J :=
  ⟨r*C, dvd_mul_right _ _, (Nat.lt_pow_self hp).trans_le
    (Nat.pow_le_pow_right hp.le (Nat.le_mul_of_pos_left C hr))⟩

lemma padded_word_lt {P D : ℕ → ℕ} (hp : 1 < p)
    (hP : ∀ i < n, Q < P i) (hd : ∀ i < n, D i ≤ C)
    (he : (∏ i ∈ range n, P i) = p^h) (hh : h ≤ H) (hC : C < p^J) :
    p^(H-h) * wordValue Q P D n < p^(H+J) := by
  have hi : ∀ i < n, D i + Q*C ≤ P i*C := by
    intro i hi
    calc
      _ ≤ C + Q*C := Nat.add_le_add_right (hd i hi) _
      _ = (Q+1)*C := by rw [Nat.succ_mul, add_comm]
      _ ≤ _ := Nat.mul_le_mul_right C (hP i hi)
  have hbound := wordValue_bound hi
  rw [he] at hbound
  calc
    _ ≤ p^(H-h)*(p^h*C) :=
      Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hbound)
    _ = p^H*C := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hh]
    _ < p^H*p^J := Nat.mul_lt_mul_of_pos_left hC (Nat.pow_pos (Nat.zero_lt_of_lt hp))
    _ = _ := (pow_add _ _ _).symm

lemma active_sum (hh : h0 ≤ hR) (n : ℕ) (res : ℕ → Prop) [DecidablePred res] :
    (∑ i ∈ range n, if res i then hR else h0) =
      n*h0 + ((range n).filter res).card * (hR-h0) := by
  calc
    _ = ∑ i ∈ range n, (h0 + if res i then hR-h0 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
        smul_eq_mul, smul_eq_mul]

lemma rescue_ceil_le (hη : η ≤ 1) (n : ℕ) : ⌈(n:ℝ)*η⌉₊ ≤ n :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hη)

lemma first_pad (hr : r ∣ hR-h0) (hk : k ≤ ⌈(n:ℝ)*η⌉₊) (r1 : ℕ) :
    n*h0+k*(hR-h0) ≤ firstHeight h0 hR r1 η n-r1 ∧
    r ∣ (firstHeight h0 hR r1 η n-r1)-(n*h0+k*(hR-h0)) := by
  rw [firstHeight, Nat.add_sub_cancel, Nat.add_sub_add_left]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _,
    Nat.dvd_sub (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hr _)⟩

lemma coarse_gap (hh : h0 ≤ hR) (r1 : ℕ) (η : ℝ) (n : ℕ) :
    n*hR-firstHeight h0 hR r1 η n = (n-⌈(n:ℝ)*η⌉₊)*(hR-h0)-r1 := by
  have he : n*hR = n*h0+n*(hR-h0) := by
    rw [← mul_add, Nat.add_sub_of_le hh]
  rw [firstHeight, he, Nat.sub_add_eq, Nat.add_sub_add_left, Nat.sub_mul]

lemma coarse_gap_dvd (hh : h0 ≤ hR) (hr : r ∣ hR-h0) (hr1 : r ∣ r1) (η : ℝ) (n : ℕ) :
    r ∣ n*hR-firstHeight h0 hR r1 η n := by
  rw [coarse_gap hh]
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hr _) hr1

lemma second_pad (hh : h0 ≤ hR) (hr : r ∣ hR-h0) (hr1 : r ∣ r1)
    (hk : k ≤ ⌈(5*ε/log 2)*N⌉₊) (r2 : ℕ) (η : ℝ) (n : ℕ) :
    let h1 := firstHeight h0 hR r1 η n
    let h2 := secondHeight h0 hR r1 r2 η ε n N
    N*h1 + k*(n*hR-h1) ≤ h2-r2 ∧
      r ∣ (h2-r2)-(N*h1 + k*(n*hR-h1)) := by
  dsimp only
  rw [secondHeight, Nat.add_sub_cancel, Nat.add_sub_add_left]
  have bound : n*hR - firstHeight h0 hR r1 η n ≤ n*(hR-h0) := by
    rw [coarse_gap hh]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le n _))
  constructor
  · rw [mul_assoc ⌈(5*ε/log 2)*N⌉₊]
    exact Nat.add_le_add_left (Nat.mul_le_mul hk bound) _
  · exact Nat.dvd_sub (dvd_mul_of_dvd_right hr _)
      (dvd_mul_of_dvd_right (coarse_gap_dvd hh hr hr1 η n) _)

lemma period_power {A d : ℕ} (h : p^r ≡ 1 [MOD A]) (hd : r ∣ d) :
    p^d ≡ 1 [MOD A] := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using h.pow k

end Erdos1110.Price

end PricePad

section MenuSeeds

namespace Erdos1110

def TerminalPair (p q A t : ℕ) : Prop :=
  ∃ v : ℕ, v ≡ 1 [MOD A] ∧ BoxRep p q 10 (2*t) v ∧
    BoxRep p q 10 (2*t) (v + A * q ^ (2*t))

structure MenuSeed (p q A a t r : ℕ) : Prop where
  hp : 1 < p
  hq : 1 < q
  hc : Nat.Coprime p q
  hA : 1 < A
  ha : a ≤ A
  hqA : q ∣ A^2
  ht : 0 < t
  hr : 0 < r
  hB : A ∣ q^t
  hpa : p * a ≡ 1 [MOD A]
  period : p^r ≡ 1 [MOD A * q^t]
  cover : ∀ j : Fin (q^t), ∃ g : Fin r, p^g.val ≡ 1 + A * j.val [MOD A * q^t]
  pair : TerminalPair p q A t

variable {p q A a t r g i j w : ℕ}

private theorem pair_term (hp : 1 < p) (hq : 1 < q) (hc : Nat.Coprime p q)
    (hi : i < g) (hg : g < 10) (hj : 0 < j) (hw : j < w) :
    BoxRep p q 10 w (p ^ g + q ^ j * p ^ i) := by
  have x : BoxRep p q 1 j 1 := (BoxRep.one p q).mono le_rfl hj
  have y : BoxRep p q g 1 (p ^ i) := by
    simpa using (BoxRep.single (p := p) (q := q) hi Nat.zero_lt_one)
  simpa only [mul_one] using (x.join y hp hq hc).mono (h' := 10) (w' := w)
    (by omega) (by omega)

theorem seed92 : MenuSeed 9 2 8 1 3 8 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨225, by decide, ?_, ?_⟩
  · exact pair_term (g := 2) (i := 1) (j := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact pair_term (g := 3) (i := 0) (j := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem seed29 : MenuSeed 2 9 3 2 1 18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨13, by decide, ?_, ?_⟩
  · exact pair_term (g := 2) (i := 0) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact BoxRep.single (i := 8) (j := 0) (by decide) (by decide)

theorem seed53 : MenuSeed 5 3 3 2 1 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨1, by decide, ?_, ?_⟩
  · exact (BoxRep.one 5 3).mono (by decide) (by decide)
  · exact pair_term (g := 2) (i := 0) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem seed35 : MenuSeed 3 5 5 2 1 20 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨1, by decide, ?_, ?_⟩
  · exact (BoxRep.one 3 5).mono (by decide) (by decide)
  · exact pair_term (g := 4) (i := 2) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos1110

end MenuSeeds

section MenuDefs

namespace Erdos1110.Menu

def Balanced (A Q K c : ℕ) (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, d ≡ c [MOD A]) ∧
  ∀ z : ℕ, z ≡ c [MOD A] → (D.filter (fun d => d ≡ z [MOD A * Q])).card = K

def ExactPair (A Q : ℕ) (D : Finset ℕ) : Prop :=
  ∃ d ∈ D, d + A * Q ∈ D

end Erdos1110.Menu

end MenuDefs

section MenuNormalize

namespace Erdos1110.Menu

open Finset

variable {A a p q t r P Q R x y d c k h w : ℕ} {D E : Finset ℕ}

def shift (A a P Q : ℕ) : ℕ := (P-Q) * (A-a)

def normDigit (A a P Q d : ℕ) : ℕ := (d + shift A a P Q) / A

def normalize (A a P Q : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.image (normDigit A a P Q)

theorem shift_mod (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q) :
    P * a + shift A a P Q ≡ 0 [MOD A] := by
  have he : P * a + shift A a P Q = Q * a + (P-Q) * A := by
    unfold shift
    have hr := congrArg (· * a) (Nat.sub_add_cancel hP)
    have hs := congrArg ((P-Q) * ·) (Nat.sub_add_cancel ha)
    rw [add_mul] at hr
    rw [mul_add] at hs
    omega
  rw [he]
  exact (dvd_add (hQ.trans (dvd_mul_right Q a)) (dvd_mul_left A (P-Q))).modEq_zero_nat

theorem shift_integral (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hd : d ≡ P * a [MOD A]) : A ∣ d + shift A a P Q :=
  Nat.modEq_zero_iff_dvd.mp ((hd.add_right _).trans (shift_mod ha hP hQ))

theorem normDigit_eq (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hd : d ≡ P * a [MOD A]) :
    A * normDigit A a P Q d = d + shift A a P Q :=
  Nat.mul_div_cancel' (shift_integral ha hP hQ hd)

theorem normDigit_injOn (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) :
    Set.InjOn (normDigit A a P Q) (D : Set ℕ) := by
  intro x hx y hy he
  have hh := congrArg (A * ·) he
  rw [normDigit_eq ha hP hQ (hc x hx), normDigit_eq ha hP hQ (hc y hy)] at hh
  exact Nat.add_right_cancel hh

theorem normalize_card (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) :
    (normalize A a P Q D).card = D.card :=
  card_image_of_injOn (normDigit_injOn ha hP hQ hc)

theorem normalize_inj (ha : a ≤ A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A])
    (hi : Set.InjOn (fun x => x % P) (D : Set ℕ)) :
    Set.InjOn (fun x => x % P) (normalize A a P Q D : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
  have h := Nat.ModEq.mul_left A (n := P) he
  rw [normDigit_eq ha hP hQ (hc _ hx'), normDigit_eq ha hP hQ (hc _ hy')] at h
  exact congrArg (normDigit A a P Q) (hi hx' hy' (Nat.ModEq.add_right_cancel' _ h))

theorem normalize_pair (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P) (hQ : A ∣ Q)
    (hc : ∀ d ∈ D, d ≡ P * a [MOD A]) (hh : ExactPair A Q D) :
    ExactPair 1 Q (normalize A a P Q D) := by
  obtain ⟨d, hd, hd'⟩ := hh
  refine ⟨normDigit A a P Q d, mem_image_of_mem _ hd, ?_⟩
  refine mem_image.mpr ⟨d + A * Q, hd', ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hA
  rw [normDigit_eq ha hP hQ (hc _ hd'), one_mul, mul_add, normDigit_eq ha hP hQ (hc _ hd)]
  ac_rfl

theorem normal_residue (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P)
    (hQ : A ∣ Q) (hq : 0 < Q) (z : ℕ) :
    ∃ x : ℕ, x ≡ P * a [MOD A] ∧ ∀ d, d ≡ P * a [MOD A] →
      (normDigit A a P Q d ≡ z [MOD Q] ↔ d ≡ x [MOD A * Q]) := by
  let b := shift A a P Q
  let x := A * z + (A * Q * b - b)
  have hle : b ≤ A * Q * b := Nat.le_mul_of_pos_left b (Nat.mul_pos hA hq)
  have hx : x + b ≡ A*z [MOD A*Q] := by
    unfold x
    rw [add_assoc, Nat.sub_add_cancel hle]
    simpa only [add_zero] using ((dvd_mul_right (A*Q) b).modEq_zero_nat.add_left (A*z))

  refine ⟨x, Nat.ModEq.add_right_cancel' b (((hx.of_mul_right Q).trans
    (dvd_mul_right A z).modEq_zero_nat).trans (shift_mod ha hP hQ).symm), ?_⟩
  intro d hd
  constructor
  · intro h
    have h' := h.mul_left' A
    rw [normDigit_eq ha hP hQ hd] at h'
    exact Nat.ModEq.add_right_cancel' b (h'.trans hx.symm)
  · intro h
    apply Nat.ModEq.mul_left_cancel' hA.ne'
    rw [normDigit_eq ha hP hQ hd]
    exact (h.add_right b).trans hx

theorem Balanced.normalize (hb : Balanced A Q k (P*a) D)
    (ha : a ≤ A) (hA : 0 < A) (hP : Q ≤ P) (hQ : A ∣ Q) (hq : 0 < Q) :
    Balanced 1 Q k 0 (Menu.normalize A a P Q D) := by
  refine ⟨fun _ _ => Nat.modEq_one, ?_⟩
  intro z _
  obtain ⟨x, hx, hl⟩ := normal_residue ha hA hP hQ hq z
  rw [one_mul, Menu.normalize, filter_image]
  have he := filter_congr (s := D) (fun d hd => hl d (hb.1 d hd))
  rw [he, card_image_of_injOn, hb.2 x hx]
  exact (normDigit_injOn ha hP hQ hb.1).mono (filter_subset _ _)

end Erdos1110.Menu

end MenuNormalize

section MenuSupply

namespace Erdos1110
namespace Menu

open Finset

variable {p q A a t r h w j u k l c d x y P Q R : ℕ}

variable {D E : Finset ℕ}

def Supply (A Q k c : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x : ℕ, x ≡ c [MOD A] → ∃ f : Fin k → ℕ, Function.Injective f ∧
    ∀ i, f i ∈ D ∧ f i ≡ x [MOD A * Q]

theorem prefix_low (hA : 0 < A) (hQ : 0 < Q) (hc : Nat.Coprime (A * Q) P)
    (hx : x ≡ P * c + Q * d [MOD A]) :
    ∃ z : ℕ, z ≡ c [MOD A] ∧ P * z + Q * d ≡ x [MOD A * Q] := by
  obtain ⟨z, hz⟩ := solve (Nat.mul_pos hA hQ) hc (Q * d) x
  refine ⟨z, Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_left (dvd_mul_right A Q))
    (Nat.ModEq.add_right_cancel' _ ((hz.of_mul_right Q).trans hx)), hz⟩

theorem suffix_high (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hz : P * y + Q * d ≡ x [MOD A * Q]) :
    ∃ v : ℕ, v ≡ d [MOD A] ∧ ∀ z, z ≡ v [MOD A * R] →
      P * y + Q * z ≡ x [MOD A * (Q * R)] := by
  obtain ⟨i, hi⟩ := extend (Nat.mul_pos hA hQ) hR hz
  refine ⟨d + A * i.val, ?_, ?_⟩
  · simpa only [add_zero] using ((dvd_mul_right A i.val).modEq_zero_nat.add_left d)
  intro z hd
  have he := (hd.mul_left' Q).add_left (P * y)
  rw [show Q * (A * R) = A * (Q * R) by ring,
      show P * y + Q * (d + A * i.val) = P * y + Q * d + A * Q * i.val by ring] at he
  exact he.trans (by simpa only [Nat.mul_assoc] using hi)

theorem Supply.join (hn : Supply A Q k c D) (hm : Supply A R l d E)
    (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hp : 0 < P) (hc : Nat.Coprime (A * Q) P)
    (hinj : Set.InjOn (fun x => x % P) (E : Set ℕ)) :
    Supply A (Q*R) (k*l) (P*c+Q*d) (joinMenu P Q D E) := by
  intro x hx
  obtain ⟨z, hz, ha⟩ := prefix_low hA hQ hc hx
  obtain ⟨f, hf, hf'⟩ := hn z hz
  have lifts (i : Fin k) : ∃ g : Fin l → ℕ, Function.Injective g ∧
      ∀ b, g b ∈ E ∧ P * f i + Q * g b ≡ x [MOD A * (Q * R)] := by
    have hi := ((((hf' i).2.mul_left P).add_right (Q * d)).trans ha)
    obtain ⟨v, hv, hz'⟩ := suffix_high hA hQ hR hi
    obtain ⟨g, hg, hg'⟩ := hm v hv
    exact ⟨g, hg, fun b => ⟨(hg' b).1, hz' _ (hg' b).2⟩⟩

  choose g hg hrel using lifts
  let J : Fin k × Fin l → ℕ := fun z => P * f z.1 + Q * g z.1 z.2
  have inj : Function.Injective J := by
    rintro ⟨i,b⟩ ⟨i',b'⟩ he
    change P * f i + Q * g i b = P * f i' + Q * g i' b' at he
    have he' : P * f i + Q * g i b ≡ P * f i' + Q * g i' b' [MOD 1 * P] :=
      congrArg (· % (1 * P)) he
    have hlast := hinj (hrel i b).1 (hrel i' b').1
      (peel_last (hc.of_dvd_left (dvd_mul_left Q A)).symm he')
    rw [hlast] at he
    have hi := hf (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he))
    subst i'
    have hb := hg i hlast
    subst b'
    rfl
  refine ⟨J ∘ finProdFinEquiv.symm, inj.comp finProdFinEquiv.symm.injective, ?_⟩
  intro i
  let z : Fin k × Fin l := finProdFinEquiv.symm i
  exact ⟨mem_joinMenu.mpr ⟨_, (hf' z.1).1, _, (hrel z.1 z.2).1, rfl⟩, (hrel z.1 z.2).2⟩

theorem Supply.relabel (hn : Supply A Q k c D) (hd : d ≡ c [MOD A]) :
    Supply A Q k d D :=
  fun x hx => hn x (hx.trans hd)

theorem Supply.group (hn : Supply A Q k c D)
    (hA : 0 < A) (hQ : 0 < Q) (hp : 0 < P)
    (hc : Nat.Coprime (A * Q) P) (hd : A ∣ Q)
    (hinj : Set.InjOn (fun x => x % P) (D : Set ℕ))
    (n : ℕ) (hnn : 0 < n) :
    Supply A (Q^n) (k^n) (P^(n-1)*c) (groupMenu P Q D n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      have he : groupMenu P Q D 1 = D := by
        ext x
        simp [groupMenu, mem_joinMenu]
      simpa only [he, Nat.zero_add, pow_one, Nat.sub_self, pow_zero, one_mul] using hn
    have ha := hc.of_dvd_left (dvd_mul_right A Q)
    have hb := hc.of_dvd_left (dvd_mul_left Q A)
    have hi := (ih (by omega)).join hn hA (Nat.pow_pos hQ) hQ hp
      (ha.mul_left (hb.pow_left n)) hinj
    rw [groupMenu, pow_succ Q n, pow_succ k n]
    apply hi.relabel
    have hz := ((hd.trans (dvd_pow_self Q hn0)).trans (dvd_mul_right (Q^n) c)).zero_modEq_nat
    have he : P ^ (n + 1 - 1) * c = P * (P ^ (n - 1) * c) := by
      rw [← mul_assoc, ← pow_succ', show n + 1 - 1 = n - 1 + 1 by omega]
    rw [he]
    simpa only [add_zero] using hz.add_left (P * (P ^ (n - 1) * c))

open scoped Classical in
noncomputable def board (p q h w : ℕ) : Finset ℕ :=
  (range (p^h)).filter (BoxRep p q h w)

@[simp] theorem mem_board : x ∈ board p q h w ↔ x < p^h ∧ BoxRep p q h w x := by
  simp [board]

theorem board_inj : Set.InjOn (fun d => d % p^h) (board p q h w : Set ℕ) := by
  intro x hx y hy he
  exact Nat.ModEq.eq_of_lt_of_lt he (mem_board.mp hx).1 (mem_board.mp hy).1

end Menu

namespace MenuSeed
open Menu

variable {p q A a t r k h w : ℕ}

theorem coprime (s : MenuSeed p q A a t r) : Nat.Coprime A p :=
  (s.hc.symm.pow_left t).of_dvd_left s.hB

theorem powers (s : MenuSeed p q A a t r) (hk : r*k ≤ h) :
    Supply A (q^t) k 1 (board p q h t) := by
  intro x hx
  obtain ⟨j, hj⟩ := Menu.extend (Nat.zero_lt_of_lt s.hA)
    (Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) hx.symm
  obtain ⟨g, hg⟩ := s.cover j
  let f (i : Fin k) := g.val + r * i.val
  have f_lt (i : Fin k) : f i < h := by
    have hi := Nat.mul_le_mul_left r i.isLt
    rw [Nat.mul_succ] at hi
    dsimp [f]
    omega
  refine ⟨fun i => p ^ f i, ?_, ?_⟩
  · intro i j he
    have hh : f i = f j := (Nat.pow_right_injective s.hp) he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left s.hr (Nat.add_left_cancel hh))
  intro i
  refine ⟨mem_board.mpr ⟨(Nat.pow_lt_pow_iff_right s.hp).mpr (f_lt i), ?_⟩, ?_⟩
  · simpa only [pow_zero, mul_one] using
      (BoxRep.single (p := p) (q := q) (f_lt i) (show 0 < t from s.ht))
  · change p ^ f i ≡ x [MOD A * q^t]
    rw [show f i = g.val + r * i.val by rfl, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hg.trans hj).mul (s.period.pow i.val)

end MenuSeed
end Erdos1110

end MenuSupply

section MenuBalance

namespace Erdos1110.Menu
open Finset

variable {A Q R P k l x y c d : ℕ} {D E : Finset ℕ}

theorem label_unique (hA : 0 < A) {i j : Fin Q}
    (h : c + A * i.val ≡ c + A * j.val [MOD A * Q]) : i = j :=
  Fin.ext ((Nat.ModEq.mul_left_cancel' hA.ne'
    (Nat.ModEq.add_left_cancel' c h)).eq_of_lt_of_lt i.isLt j.isLt)

theorem label_cover (A c : ℕ) {Q : ℕ} (i : Fin Q) : c + A * i.val ≡ c [MOD A] := by
  simpa only [add_zero] using (dvd_mul_right A i.val).modEq_zero_nat.add_left c

theorem enumerate (hA : 0 < A) (hQ : 0 < Q)
    (f : Fin Q → Fin k → ℕ) (hfi : ∀ i, Function.Injective (f i))
    (hf : ∀ i b, f i b ≡ c + A * i.val [MOD A * Q]) :
    let D := (univ : Finset (Fin Q × Fin k)).image (Function.uncurry f)
    Balanced A Q k c D ∧ D.card = Q * k := by
  let F := Function.uncurry f
  let D := (univ : Finset (Fin Q × Fin k)).image F
  have inj : Function.Injective F := by
    rintro ⟨i,b⟩ ⟨j,e⟩ he
    change f i b = f j e at he
    have hi : i = j := label_unique hA ((hf i b).symm.trans (by rw [he]; exact hf j e))
    subst j
    have hb := hfi i he
    subst e
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨⟨i,b⟩, _, rfl⟩ := mem_image.mp hz
    exact ((hf i b).of_mul_right Q).trans (label_cover A c i)

  · intro z hz
    obtain ⟨i, hi⟩ := extend hA hQ hz.symm
    have he : D.filter (fun n => n ≡ z [MOD A * Q]) = univ.image (f i) := by
      ext n
      constructor
      · intro h
        obtain ⟨hn, hz'⟩ := mem_filter.mp h
        obtain ⟨⟨j,b⟩, _, rfl⟩ := mem_image.mp hn
        have hj : j = i :=
          label_unique hA ((hf j b).symm.trans (hz'.trans hi.symm))
        subst j
        exact mem_image.mpr ⟨b, mem_univ b, rfl⟩
      · intro h
        obtain ⟨b, _, rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,b), mem_univ _, rfl⟩, (hf i b).trans hi⟩
    change (D.filter (fun n => n ≡ z [MOD A * Q])).card = k
    rw [he, card_image_of_injective _ (hfi i), card_univ, Fintype.card_fin]
  · change D.card = _
    dsimp only [D]
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]

theorem Supply.pick (h : Supply A Q k c D) (hA : 0 < A) (hQ : 0 < Q) :
    ∃ E ⊆ D, Balanced A Q k c E ∧ E.card = Q * k := by
  choose f hf hg using fun i : Fin Q => h _ (label_cover A c i)
  refine ⟨(univ : Finset (Fin Q × Fin k)).image (Function.uncurry f), ?_,
    enumerate hA hQ f hf (fun i b => (hg i b).2)⟩
  exact image_subset_iff.mpr (fun i _ => (hg i.1 i.2).1)

theorem Supply.balanced (h : Supply A Q k c D) (hA : 0 < A) (hQ : 0 < Q)
    (hd : D.card = Q * k) : Balanced A Q k c D := by
  obtain ⟨E, hE, hb, hk⟩ := h.pick hA hQ
  exact (eq_of_subset_of_card_le hE (hd.trans hk.symm).le) ▸ hb

theorem Balanced.supply (h : Balanced A Q k c D) : Supply A Q k c D := by
  intro x hx
  let s := D.filter (fun n => n ≡ x [MOD A * Q])
  have hs : Fintype.card s = k := (Fintype.card_coe s).trans (h.2 x hx)
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hs).symm
  exact ⟨fun i => e i, fun _ _ hi => e.injective (Subtype.ext hi),
    fun i => mem_filter.mp (e i).property⟩

theorem Balanced.card (h : Balanced A Q k c D) (hA : 0 < A) (hQ : 0 < Q) :
    D.card = Q*k := by
  obtain ⟨E, hE, hb, hk⟩ := h.supply.pick hA hQ
  have hD : D ⊆ E := by
    intro x hx
    have hc := h.1 _ hx
    have he := eq_of_subset_of_card_le
      (filter_subset_filter (fun n => n ≡ x [MOD A * Q]) hE)
      ((h.2 x hc).trans (hb.2 x hc).symm).le
    have hf : x ∈ E.filter (fun n => n ≡ x [MOD A * Q]) := by
      rw [he]
      exact mem_filter.mpr ⟨hx, Nat.ModEq.refl x⟩
    exact (mem_filter.mp hf).1
  rw [Subset.antisymm hD hE, hk]

theorem Balanced.join (hn : Balanced A Q k c D) (hm : Balanced A R l d E)
    (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R)
    (hp : 0 < P) (hc : Nat.Coprime (A * Q) P)
    {U : ℕ} (ha : Set.InjOn (fun x => x % U) (D : Set ℕ))
    (hb : Set.InjOn (fun x => x % P) (E : Set ℕ)) :
    Balanced A (Q*R) (k*l) (P*c+Q*d) (joinMenu P Q D E) := by
  apply (hn.supply.join hm.supply hA hQ hR hp hc hb).balanced hA (Nat.mul_pos hQ hR)
  rw [joinMenu_card hp (hc.of_dvd_left (dvd_mul_left Q A)).symm ha hb,
    hn.card hA hQ, hm.card hA hR]
  ring

end Erdos1110.Menu

end MenuBalance

section MenuConstruction

namespace Erdos1110

namespace Menu

open Finset

variable {p q A a h w t r k c m : ℕ} {D E : Finset ℕ}

structure Physical (p q A a h w : ℕ) (D : Finset ℕ) : Prop where
  drift : q^w < p^h
  width : A ∣ q^w
  box : ∀ d ∈ D, BoxRep p q h w d
  peel : Set.InjOn (fun d => d % p^h) (D : Set ℕ)
  label : ∀ d ∈ D, d ≡ p^h*a [MOD A]

theorem Physical.subset (hd : Physical p q A a h w D) (he : E ⊆ D) :
    Physical p q A a h w E :=
  ⟨hd.drift, hd.width, fun d h => hd.box d (he h), hd.peel.mono he,
    fun d h => hd.label d (he h)⟩

theorem Physical.unit (hd : Physical p q A a h w D) (s : MenuSeed p q A a t r)
    (d : ℕ) (hh : d ∈ D) : Nat.Coprime d q := by
  have hc : Nat.Coprime a A := (Nat.coprime_of_mul_modEq_one p
    (show a * p ≡ 1 [MOD A] by rw [mul_comm]; exact s.hpa))
  have hm : Nat.Coprime d A := ((hd.label d hh).gcd_eq).trans
    (((s.coprime.symm.pow_left h).mul_left hc) : Nat.gcd (p^h*a) A = 1)
  exact (hm.pow_right 2).of_dvd_right s.hqA

theorem front (s : MenuSeed p q A a t r)
    (drift : q^(w+t) < p^(h+1))
    (hb : ∀ d ∈ D, BoxRep p q h w d)
    (hi : Set.InjOn (fun d => d % p^h) (D : Set ℕ)) :
    ∃ E : Finset ℕ, E.card = D.card ∧ Physical p q A a (h+1) (w+t) E := by
  let E := joinMenu (p^h) (q^t) {1} D
  have hu : Set.InjOn (fun x => x % p^1) (({1} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy _
    simp only [mem_coe, mem_singleton] at hx hy
    exact hx.trans hy.symm
  have ht : ∀ d ∈ ({1} : Finset ℕ), BoxRep p q 1 t d := by
    intro d hd
    rw [mem_singleton.mp hd]
    exact (BoxRep.one p q).mono le_rfl s.ht
  have hp0 : 0 < p ^ h := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  refine ⟨E, ?_, drift, s.hB.trans (pow_dvd_pow q (Nat.le_add_left _ _)), ?_, ?_, ?_⟩
  · simp only [E, joinMenu_card hp0 (s.hc.pow h t) hu hi, card_singleton, one_mul]
  · rw [add_comm h, add_comm w]
    exact joinMenu_box s.hp s.hq s.hc ht hb
  · rw [add_comm h, pow_add]
    exact joinMenu_injOn hp0 (s.hc.pow h t) hu hi
  · intro d hd
    obtain ⟨x, hx, z, _, rfl⟩ := mem_joinMenu.mp hd
    rw [mem_singleton.mp hx, mul_one, pow_succ, mul_assoc]
    have ha := (s.hB.trans (dvd_mul_right (q^t) z)).modEq_zero_nat.add_left (p^h)
    rw [add_zero] at ha
    exact ha.trans (by simpa only [mul_one] using s.hpa.symm.mul_left (p^h))

theorem normal (s : MenuSeed p q A a t r) {b : ℝ} (hs : StrictMenu p q b) :
    ∃ (h w : ℕ) (D : Finset ℕ), 0 < h ∧ 0 < w ∧ t ∣ w ∧ Physical p q A a h w D ∧
      q^w < D.card ∧ b * (Real.log ((p^h : ℕ) : ℝ) - Real.log ((q^w : ℕ) : ℝ)) <
        Real.log (D.card : ℝ) - Real.log ((q^w : ℕ) : ℝ) := by
  obtain ⟨h,w,D,_,hw,ht,hP,hb,hi,hk,hu⟩ := hs.budget s.hp s.hq s.hc s.ht 1 t
  obtain ⟨E, he, hf⟩ := front s hP hb hi
  exact ⟨h+1,w+t,E,Nat.succ_pos _,by omega,dvd_add ht dvd_rfl,hf,by rw [he]; exact hk,
    by rw [he]; exact hu⟩

theorem Supply.shift_columns {Q : ℕ} (hn : Supply A Q k c D)
    (hA : 0 < A) (hQ : 0 < Q) {P : ℕ} (hp : 0 < P) (hc : Nat.Coprime (A * Q) P) :
    Supply A Q k (P*c) (joinMenu P Q D {0}) := by
  have hm : Supply A 1 1 0 {0} := by
    intro x hx
    exact ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨mem_singleton_self _, by rw [mul_one]; exact hx.symm⟩⟩
  have hi : Set.InjOn (fun x => x % P) (({0} : Finset ℕ) : Set ℕ) := by
    intro x hx y hy _
    simp only [mem_coe, mem_singleton] at hx hy
    exact hx.trans hy.symm
  simpa only [mul_one, mul_zero, add_zero] using hn.join hm hA hQ Nat.zero_lt_one hp hc hi

theorem Supply.weaken (hn : Supply A w m c D) (hk : k ≤ m) : Supply A w k c D := by
  intro x hx
  obtain ⟨f, hf, hg⟩ := hn x hx
  exact ⟨fun i => f (Fin.castLE hk i), fun _ _ e =>
    Fin.ext (congrArg (@Fin.val m) (hf e)), fun _ => hg _⟩

theorem seed_group (s : MenuSeed p q A a t r) (n : ℕ) (hn : 0 < n) (_hk : 0 < k) :
    let H := (r*k) * n
    ∃ D : Finset ℕ, Supply A (q^(t*n)) k 1 D ∧
      (∀ d ∈ D, BoxRep p q H (t*n) d) ∧
      Set.InjOn (fun d => d % p^H) (D : Set ℕ) ∧ p^H ≡ 1 [MOD A] := by
  have hd := s.powers (k := k) le_rfl
  have hp : 0 < p^(r*k) := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hg := hd.group (Nat.zero_lt_of_lt s.hA) (Nat.pow_pos (Nat.zero_lt_of_lt s.hq)) hp
      ((s.coprime.mul_left (s.hc.symm.pow_left t)).pow_right (r*k)) s.hB board_inj n hn
  have hP : p^(r*k) ≡ 1 [MOD A] := by
    rw [pow_mul]
    simpa only [one_pow] using (s.period.of_mul_right (q^t)).pow k
  refine ⟨groupMenu (p^(r*k)) (q^t) (board p q (r*k) t) n, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul q t n]
    apply (hg.weaken (Nat.le_self_pow hn.ne' k)).relabel
    simpa only [mul_one, one_pow] using (hP.pow (n-1)).symm
  · exact groupMenu_box s.hp s.hq s.hc (fun _ h => (mem_board.mp h).2) n
  · rw [pow_mul p (r*k) n]
    exact groupMenu_injOn hp (s.hc.pow (r*k) t) board_inj n
  · rw [pow_mul p (r*k) n]
    simpa only [one_pow] using hP.pow n

theorem rescue (s : MenuSeed p q A a t r) (hh : 0 < h) (hw : 0 < w) (ht : t ∣ w)
    (hP : q^w < p^h) (hk : 0 < k) :
    ∃ (m : ℕ) (E : Finset ℕ), h < m ∧ r ∣ m-h ∧ Physical p q A a m w E ∧
      Balanced A (q^w) k (p^m*a) E := by
  obtain ⟨n, rfl⟩ := ht
  have hn : 0 < n := by
    by_contra hm
    have he : n = 0 := by omega
    simp [he] at hw
  let H := r*k*n
  obtain ⟨D,hd,hb,hi,hg⟩ := seed_group s n hn hk
  let Q := q^(t*n)
  have hr : 0 < H := Nat.mul_pos (Nat.mul_pos s.hr hk) hn
  have hA := Nat.zero_lt_of_lt s.hA
  have hQ : 0 < Q := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hqA : A ∣ Q := s.hB.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right t hn))
  have hp : 0 < p^(h-1) := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hc := (s.coprime.mul_left (s.hc.symm.pow_left (t*n))).pow_right (h-1)
  have hl := hd.shift_columns hA hQ hp hc
  have he : p^(H+h)*a ≡ p^(h-1) * 1 [MOD A] := by
    rw [pow_add, show p^h = p^(h-1)*p by rw [← pow_succ, Nat.sub_add_cancel hh], mul_assoc,
      mul_assoc]
    simpa only [one_mul] using hg.mul (s.hpa.mul_left (p^(h-1)))
  obtain ⟨E, hE, hhE, _⟩ := (hl.relabel he).pick hA hQ
  refine ⟨H+h,E,by omega,?_,?_,hhE⟩
  · rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

  · refine ⟨hP.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.hp)
      (Nat.le_add_left h H)), hqA, ?_, ?_, hhE.1⟩
    · intro d hde
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_joinMenu.mp (hE hde)
      rw [mem_singleton.mp hy]
      exact ((hb x hx).join (BoxRep.zero p q (h-1) 0) s.hp s.hq s.hc).mono
        (by dsimp [H]; omega) (by omega)
    · have hz : Set.InjOn (fun x => x % p^(h-1)) (({0} : Finset ℕ) : Set ℕ) := by
        intro x hx y hy _
        simp only [mem_coe, mem_singleton] at hx hy
        exact hx.trans hy.symm
      have hj := joinMenu_injOn hp (s.hc.pow (h-1) (t*n)) hi hz
      intro x hx y hy hxy
      have hv : p^H * p^(h-1) ∣ p^(H+h) := by
        rw [← pow_add]
        exact pow_dvd_pow p (by omega)
      exact hj (hE hx) (hE hy) (Nat.ModEq.of_dvd hv hxy)

end Menu
end Erdos1110

end MenuConstruction

section PriceGroup

namespace Erdos1110.Menu

variable {p q A a H w t r L n : ℕ} {E : Finset ℕ}

theorem Physical.group (h : Physical p q A a H w E) (s : MenuSeed p q A a t r)
    (hb : Balanced A (q^w) L (p^H*a) E) (hn : 0 < n) :
    ∃ D, Physical p q A a (n*H) (w*n) D ∧
      Balanced A (q^(w*n)) (L^n) (p^(n*H)*a) D := by
  have hA := Nat.zero_lt_of_lt s.hA
  have hp : 0 < p^H := Nat.pow_pos (Nat.zero_lt_of_lt s.hp)
  have hq : 0 < q^w := Nat.pow_pos (Nat.zero_lt_of_lt s.hq)
  have hc := s.hc.pow H w
  have hs := hb.supply.group hA hq hp
    ((s.coprime.mul_left (s.hc.symm.pow_left w)).pow_right H) h.width h.peel n hn
  have he : (p^H)^n*a ≡ (p^H)^(n-1)*(p^H*a) [MOD A] := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hb' := (hs.relabel he).balanced hA (Nat.pow_pos hq)
    (by rw [groupMenu_card hp hc h.peel, hb.card hA hq, mul_pow])
  rw [← pow_mul q w n, ← pow_mul p H n] at hb'
  rw [Nat.mul_comm n H]
  refine ⟨groupMenu (p^H) (q^w) E n, ⟨?_,?_,groupMenu_box s.hp s.hq s.hc h.box n,
    ?_,hb'.1⟩, hb'⟩
  · rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ h.drift (Nat.zero_le _) hn.ne'
  · exact h.width.trans (pow_dvd_pow q (Nat.le_mul_of_pos_right w hn))
  · rw [pow_mul]
    exact groupMenu_injOn hp hc h.peel n

end Erdos1110.Menu

end PriceGroup

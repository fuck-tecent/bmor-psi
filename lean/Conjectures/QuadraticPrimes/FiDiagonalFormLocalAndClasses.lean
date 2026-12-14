import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open Finset

namespace FiDiag

def count (c d a : ℤ) (m : ℕ) : ℕ :=
  (((range m) ×ˢ (range m)).filter (fun x =>
    Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card

def hit (c d a : ℤ) (m x y : ℕ) : ℤ :=
  if x.Coprime m ∧ Int.ModEq (m : ℤ) (c*x^2 + d*y^2) a then 1 else 0

lemma counted (c d a : ℤ) (m : ℕ) :
    (count c d a m : ℤ) = ∑ x ∈ range m, ∑ y ∈ range m, hit c d a m x y := by
  unfold count
  rw [← sum_boole, sum_product]
  rfl

variable {p : ℕ} [Fact p.Prime]

lemma rangeZ (F : ZMod p → ℤ) :
    (∑ i ∈ range p, F i) = ∑ i : ZMod p, F i := by
  refine sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
  · exact fun b _ => ⟨b.val, mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩

lemma linearCount (u v : ZMod p) (hu : u ≠ 0) :
    (∑ i : ZMod p, if u*i = v then (1 : ℤ) else 0) = 1 := by
  simp_rw [mul_comm u, ← eq_div_iff hu]
  simp

lemma sqCount (hp : 2 < p) (d b : ZMod p) (hd : d ≠ 0) :
    (∑ y : ZMod p, if d*y^2 = b then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (b*d) + 1 := by
  have hr := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (b*d)
  rw [← hr]
  calc
    _ = ∑ y : ZMod p, if (d*y)^2 = b*d then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro y _
      simp only [show (d*y)^2 = d*y^2*d by ring, mul_left_inj' hd]
    _ = ∑ y : ZMod p, if y^2 = b*d then (1 : ℤ) else 0 :=
      Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun y => if y^2 = b*d then (1 : ℤ) else 0)
    _ = _ := by simp [sum_boole]

-- Count the same pairs by translating one variable along each diagonal.
lemma quadSum (hp : 2 < p) (b : ZMod p) (hb : b ≠ 0) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x^2-b)) = -1 := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show (↑(2 : ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have hpairs : (∑ x : ZMod p, ∑ y : ZMod p, if y^2 = x^2-b then (1 : ℤ) else 0) =
      (p : ℤ) - 1 := by
    rw [sum_comm]
    calc
      _ = ∑ y : ZMod p, ∑ t : ZMod p, if y^2 = (t+y)^2-b then (1 : ℤ) else 0 := by
        exact sum_congr rfl fun y _ => (Equiv.sum_comp (Equiv.addRight y)
          (fun x => if y^2 = x^2-b then (1 : ℤ) else 0)).symm
      _ = ∑ t : ZMod p, ((1 : ℤ) - if t = 0 then 1 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t = 0
        · subst t
          simp
          intro z heq
          exact hb (sub_eq_self.mp heq.symm)
        · rw [ite_eq_right ht, sub_zero]
          refine Eq.trans ?_ (linearCount (2*t) (b-t^2) (mul_ne_zero htwo ht))
          refine sum_congr rfl fun y _ => ?_
          have eq : y^2 = (t+y)^2-b ↔ 2*t*y = b-t^2 := by
            constructor <;> intro h <;> linear_combination -h
          simp only [eq]
      _ = _ := by simp [sum_sub_distrib, ZMod.card]
  have he (x : ZMod p) : (∑ y : ZMod p, if y^2 = x^2-b then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) (x^2-b) + 1 := by
    simpa only [one_mul, mul_one] using sqCount hp 1 (x^2-b) one_ne_zero
  simp_rw [he] at hpairs
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hpairs
  omega

lemma withoutZero (F : ZMod p → ℤ) :
    (∑ x : ZMod p, if x ≠ 0 then F x else 0) = (∑ x : ZMod p, F x) - F 0 := by
  have e : F 0 = ∑ x : ZMod p, if x = 0 then F x else 0 := by simp
  rw [e, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : x = 0 <;> simp [h]

lemma atPrime (hp : 2 < p) (c d a : ℤ) (hg : Int.gcd c d = 1) (ha : ¬ (p : ℤ) ∣ a) :
    (count c d a p : ℤ) =
      if (p : ℤ) ∣ d then (p : ℤ) * (1 + legendreSym p (a*c))
      else if (p : ℤ) ∣ c then (p-1 : ℤ) * (1 + legendreSym p (a*d))
      else (p : ℤ) - legendreSym p (-4*c*d) - 1 - legendreSym p (a*d) := by
  let F (x y : ZMod p) : ℤ := if (d : ZMod p)*y^2 = a - c*x^2 then 1 else 0
  have he : (count c d a p : ℤ) =
      ∑ x : ZMod p, if x ≠ 0 then ∑ y : ZMod p, F x y else 0 := by
    rw [counted, ← rangeZ]
    refine sum_congr rfl fun x _ => ?_
    rw [← rangeZ (F x)]
    have hc : x.Coprime p ↔ (x : ZMod p) ≠ 0 := by
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd,
        ne_eq, ZMod.natCast_eq_zero_iff]
    by_cases hx : (x : ZMod p) = 0
    · simp [hit, hc, hx]
    · rw [ite_eq_left hx]
      refine sum_congr rfl fun y _ => ?_
      unfold hit F
      simp only [hc, and_iff_right hx, ← ZMod.intCast_eq_intCast_iff, eq_sub_iff_add_eq']
      push_cast
      rfl
  rw [he, withoutZero]
  have ha' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  by_cases hd : (p : ℤ) ∣ d
  · have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hd
    have hc : (c : ZMod p) ≠ 0 := by
      intro hc
      have h := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc) hd
      rw [hg, Nat.dvd_one] at h
      omega
    have e (x : ZMod p) : (∑ y : ZMod p, F x y) =
        (if (c : ZMod p)*x^2 = a then (1 : ℤ) else 0) * p := by
      have eq : (0 : ZMod p) = a - c*x^2 ↔ (c : ZMod p)*x^2 = a := by
        rw [eq_comm, sub_eq_zero, eq_comm]
      simp [F, hd', eq, ZMod.card, mul_comm]
    simp_rw [e]
    rw [← sum_mul, sqCount hp _ _ hc, ite_eq_left hd]
    simp [Ne.symm ha', legendreSym, add_comm, mul_comm]
  · have hd' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
    have e (x : ZMod p) : (∑ y : ZMod p, F x y) =
        quadraticChar (ZMod p) (((a : ZMod p) - c*x^2)*d) + 1 :=
      sqCount hp _ _ hd'
    simp_rw [e]
    rw [ite_eq_right hd]
    by_cases hc : (p : ℤ) ∣ c
    · have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hc
      simp [hc, hc', legendreSym, ZMod.card]
      ring
    · have hc' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
      let b : ZMod p := a / (c : ZMod p)
      have hb : b ≠ 0 := div_ne_zero ha' hc'
      have eq (x : ZMod p) : ((a : ZMod p)-c*x^2)*d =
          (-(c : ZMod p)*d)*(x^2-b) := by
        dsimp [b]
        field_simp
        ring
      have hχ : legendreSym p (-4*c*d) = quadraticChar (ZMod p) (-(c : ZMod p)*d) := by
        rw [show -4*c*d = 2^2 * (-c*d) by ring, legendreSym.mul,
          legendreSym.sq_one' p (a := 2) (by
            rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp), one_mul]
        simp [legendreSym]
      rw [ite_eq_right hc, hχ, sum_add_distrib, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      simp_rw [eq, map_mul (quadraticChar (ZMod p)) (-(c : ZMod p)*d),
        ← Finset.mul_sum, quadSum hp b hb]
      simp only [legendreSym, Int.cast_mul]
      ring

lemma blocks (q n : ℕ) (F : ℕ → ℤ) :
    (∑ i ∈ range (q*n), F i) = ∑ x ∈ range q, ∑ t ∈ range n, F (x+q*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib, add_comm (q*n)]

lemma grid (q n : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ x ∈ range (q*n), ∑ y ∈ range (q*n), F x y) =
      ∑ x ∈ range q, ∑ y ∈ range q,
        ∑ i ∈ range n, ∑ j ∈ range n, F (x+q*i) (y+q*j) := by
  rw [blocks]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [blocks q n]
  rw [sum_comm]

omit [Fact p.Prime] in
lemma cop (x q i : ℕ) (hq : p ∣ q) :
    (x + q*i).Coprime (q*p) ↔ x.Coprime q := by
  have hi : (x + q*i).Coprime q ↔ x.Coprime q := by
    rw [Nat.coprime_comm, Nat.coprime_add_mul_left_right, Nat.coprime_comm]
  rw [Nat.coprime_mul_iff_right]
  exact ⟨fun h => hi.mp h.1, fun h => ⟨hi.mpr h, (hi.mpr h).of_dvd_right hq⟩⟩

lemma linTwo (u v b : ZMod p) (hn : u ≠ 0 ∨ v ≠ 0) :
    (∑ i : ZMod p, ∑ j : ZMod p, if u*i + v*j = b then (1 : ℤ) else 0) = p := by
  rcases hn with hu|hv
  · rw [sum_comm]
    simp_rw [← eq_sub_iff_add_eq, linearCount u _ hu]
    simp [ZMod.card]
  · simp_rw [← eq_sub_iff_add_eq', linearCount v _ hv]
    simp [ZMod.card]

lemma primeStep (hp : 2 < p) (c d a : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (q : ℕ) (hq : p ∣ q) (hq0 : 0 < q) :
    (count c d a (q*p) : ℤ) = p * (count c d a q : ℤ) := by
  rw [counted, counted, grid, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold hit
  simp_rw [cop (p := p) _ q _ hq]
  by_cases hx : x.Coprime q
  · simp only [and_iff_right hx]
    by_cases h : Int.ModEq (q : ℤ) (c*x^2 + d*y^2) a
    · rw [ite_eq_left h, mul_one]
      obtain ⟨b,hb⟩ := h.dvd
      have hqz : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hq
      have ha' := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
      have hx' : (x : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp (hx.of_dvd_right hq).symm
      have htwo : (2 : ZMod p) ≠ 0 := by
        exact_mod_cast (show (↑(2 : ℕ) : ZMod p) ≠ 0 from
          mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
      have hn : (2*c*x : ZMod p) ≠ 0 ∨ (2*d*y : ZMod p) ≠ 0 := by
        by_cases hc : (c : ZMod p) = 0
        · right
          have h' := congrArg (fun z : ℤ => (z : ZMod p)) hb
          push_cast at h'
          rw [hc, hqz, zero_mul, zero_mul, zero_add, sub_eq_zero] at h'
          have ne : (d : ZMod p) * y^2 ≠ 0 := by rw [← h']; exact ha'
          exact mul_ne_zero (mul_ne_zero htwo (left_ne_zero_of_mul ne))
            (fun hy => ne (by rw [hy]; ring))
        · exact Or.inl (mul_ne_zero (mul_ne_zero htwo hc) hx')
      have eq (i j : ℕ) : Int.ModEq ((↑(q*p) : ℤ))
          (c*↑(x+q*i)^2 + d*↑(y+q*j)^2) a ↔
          (2*c*x : ZMod p)*i + (2*d*y : ZMod p)*j = b := by
        rw [Int.modEq_iff_dvd]
        push_cast
        rw [show a - (c*((x : ℤ)+q*i)^2+d*((y : ℤ)+q*j)^2) =
          q*(b - (2*c*x*i + 2*d*y*j) - q*(c*i^2+d*j^2)) by
            linear_combination hb]
        rw [Int.mul_dvd_mul_iff_left (by omega : (q : ℤ) ≠ 0),
          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hqz, zero_mul, sub_zero, sub_eq_zero, eq_comm]
      simp_rw [eq]
      refine Eq.trans ?_ (linTwo (2*c*x : ZMod p) (2*d*y : ZMod p) b hn)
      rw [← rangeZ]
      exact sum_congr rfl fun i _ => rangeZ (fun j : ZMod p => if (2*c*x : ZMod p)*(i : ZMod p) + (2*d*y : ZMod p)*j = b then 1 else 0)
    · rw [ite_eq_right h, mul_zero]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right ?_
      intro hbad
      apply h
      have hm (r t : ℕ) : Int.ModEq (q : ℤ) ((r+q*t : ℕ) : ℤ) r := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(t:ℤ), by push_cast; ring⟩
      exact (((hm x i).pow 2).mul_left c |>.add (((hm y j).pow 2).mul_left d)).symm.trans
        (hbad.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right q p)))
  · simp [hx]

lemma atPower (hp : 2 < p) (c d a : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (e : ℕ) (he : 1 ≤ e) :
    (count c d a (p^e) : ℤ) = (p : ℤ)^(e-1) * (count c d a p : ℤ) := by
  induction e, he using Nat.le_induction with
  | base => simp
  | succ e he ih =>
    rw [pow_succ, primeStep hp c d a ha _ (dvd_pow_self p (by omega))
      (pow_pos (by omega) _), ih, Nat.succ_sub_one]
    conv_rhs => lhs; rw [show e = e - 1 + 1 by omega, pow_succ]
    ring

lemma twice (m : ℤ) (hm : m ≠ 0) (z : ℤ) :
    (if m*2 ∣ z then (1 : ℤ) else 0) + (if m*2 ∣ z-m then 1 else 0) =
    if m ∣ z then 1 else 0 := by
  by_cases h : m ∣ z
  · obtain ⟨b,rfl⟩ := h
    rw [show m*b-m=m*(b-1) by ring]
    simp only [Int.mul_dvd_mul_iff_left hm, dvd_mul_right, ↓reduceIte]
    split_ifs <;> omega
  · have h1 : ¬m*2 ∣ z := fun t => h ((dvd_mul_right m 2).trans t)
    have h2 : ¬m*2 ∣ z-m := fun t =>
      h ((dvd_sub_left (dvd_refl m)).mp ((dvd_mul_right m 2).trans t))
    simp [h, h1, h2]

def bh (a : ℤ) (q x y : ℕ) : ℤ :=
  if Odd x ∧ Int.ModEq (q : ℤ) ((x:ℤ)^2 + (y:ℤ)^2) a then 1 else 0

lemma bc (a : ℤ) (e : ℕ) (he : 0 < e) :
    (count 1 1 a (2^e) : ℤ) = ∑ x ∈ range (2^e), ∑ y ∈ range (2^e), bh a (2^e) x y := by
  rw [counted]
  simp only [hit, bh, Nat.coprime_pow_right_iff he, Nat.coprime_two_right, one_mul]

lemma evenPeriod (q x i : ℕ) (he : 2 ∣ q) :
    Int.ModEq ((↑(q*2) : ℤ)) (↑(x+q*i)^2) ((x:ℤ)^2) := by
  obtain ⟨v, rfl⟩ := he
  rw [Int.modEq_iff_dvd]
  refine ⟨-((x : ℤ)*i+v*i^2), ?_⟩
  push_cast
  ring

lemma bhGrid (a : ℤ) (q : ℕ) (he : 2 ∣ q) :
    (∑ x ∈ range (q*2), ∑ y ∈ range (q*2), bh a (q*2) x y) =
      4 * ∑ x ∈ range q, ∑ y ∈ range q, bh a (q*2) x y := by
  rw [grid, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have per (i j : ℕ) : bh a (q*2) (x+q*i) (y+q*j) = bh a (q*2) x y := by
    have eq := (evenPeriod q x i he).add (evenPeriod q y j he)
    have ho : Odd (x+q*i) ↔ Odd x := by
      have hd := dvd_mul_of_dvd_left he i
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    unfold bh
    refine if_congr (and_congr ho ⟨fun h => eq.symm.trans h, fun h => eq.trans h⟩) rfl rfl
  simp_rw [per]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma splitHalf (r : ℕ) (F : ℕ → ℤ) :
    (∑ x ∈ range (r*2), F x) = ∑ x ∈ range r, (F x + F (x+r)) := by
  rw [mul_two, sum_range_add, sum_add_distrib]
  simp only [add_comm r]

lemma bhHalf (a : ℤ) (r : ℕ) (hr : 4 ∣ r) (hr0 : 0 < r) (x y : ℕ) :
    bh a (r*2*2) x y + bh a (r*2*2) (x+r) y = bh a (r*2) x y ∧
    bh a (r*2) (x+r) y = bh a (r*2) x y := by
  have odd : Odd (x+r) ↔ Odd x := by rw [Nat.odd_iff, Nat.odd_iff]; omega
  by_cases hx : Odd x
  · let v := (x:ℤ)^2 + (y:ℤ)^2
    let v' := ((x+r:ℕ):ℤ)^2 + (y:ℤ)^2
    let m : ℤ := (r*2 : ℕ)
    have hs : Int.ModEq (m*2) v' (v+m) := by
      obtain ⟨t,ht⟩ := hr
      obtain ⟨l,hl⟩ := hx
      rw [Int.modEq_iff_dvd]
      refine ⟨-((l:ℤ)+t), ?_⟩
      dsimp [m,v,v']
      rw [hl,ht]
      push_cast
      ring
    have hs' : Int.ModEq m v' v := by
      refine (hs.of_dvd (dvd_mul_right m 2)).trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    have eq : Int.ModEq (m*2) v' a ↔ Int.ModEq (m*2) (v+m) a :=
      ⟨fun h => hs.symm.trans h, fun h => hs.trans h⟩
    have eq' : Int.ModEq m v' a ↔ Int.ModEq m v a :=
      ⟨fun h => hs'.symm.trans h, fun h => hs'.trans h⟩
    simp only [bh, odd, and_iff_right hx]
    rw [Nat.cast_mul (r*2) 2, Nat.cast_ofNat]
    change ((if Int.ModEq (m*2) v a then (1:ℤ) else 0) +
      (if Int.ModEq (m*2) v' a then 1 else 0) = (if Int.ModEq m v a then 1 else 0)) ∧
      (if Int.ModEq m v' a then (1:ℤ) else 0) = (if Int.ModEq m v a then 1 else 0)
    simp only [eq, eq', Int.modEq_iff_dvd, sub_add_eq_sub_sub]
    exact ⟨twice m (by dsimp [m]; omega) (a-v), trivial⟩
  · simp [bh, odd, hx]

lemma binaryStep (a : ℤ) (e : ℕ) (he : 3 ≤ e) :
    (count 1 1 a (2^(e+1)) : ℤ) = 2 * (count 1 1 a (2^e) : ℤ) := by
  rw [bc _ _ (by omega), bc _ _ (by omega)]
  obtain ⟨n,rfl⟩ : ∃ n, e = n+1 := ⟨e-1, by omega⟩
  let r := 2^n
  have hr : 4 ∣ r := Nat.pow_dvd_pow 2 (by omega : 2 ≤ n)
  have hr0 : 0 < r := pow_pos (by decide) _
  rw [pow_succ _ (n+1), pow_succ _ n, bhGrid a (r*2) (dvd_mul_left 2 r)]
  rw [splitHalf r, splitHalf r (fun x => ∑ y ∈ range (r*2), bh a (r*2) x y),
    mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [(bhHalf a r hr hr0 x y).1, (bhHalf a r hr hr0 x y).2]
  ring

lemma changeResidue {b a : ℤ} {n : ℕ} (h : Int.ModEq (n : ℤ) b a) :
    count 1 1 a n = count 1 1 b n := by
  unfold count
  congr 1
  apply filter_congr
  intro z _
  exact and_congr_right fun _ => ⟨fun k => k.trans h.symm, fun k => k.trans h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma twoBase (a : ℤ) (ha : Odd a) :
    count 1 1 a 2 = 1 ∧ count 1 1 a 4 = (if Int.ModEq 4 a 1 then 4 else 0) ∧
      count 1 1 a 8 = (if Int.ModEq 4 a 1 then 8 else 0) := by
  let b := Int.emod a 8
  have h8 : Int.ModEq ((8:ℕ):ℤ) b a := Int.mod_modEq _ _
  have h4 : Int.ModEq ((4:ℕ):ℤ) b a := h8.of_dvd (by decide)
  have h2 : Int.ModEq ((2:ℕ):ℤ) b a := h8.of_dvd (by decide)
  have hs : Int.ModEq 4 a 1 ↔ Int.ModEq 4 b 1 :=
    ⟨fun e => h4.trans e, fun e => h4.symm.trans e⟩
  rw [changeResidue h2, changeResidue h4, changeResidue h8]
  simp only [hs]
  have cases : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by
    rw [Int.odd_iff] at ha
    have hb : 0 ≤ b := Int.emod_nonneg a (by decide : (8:ℤ) ≠ 0)
    have hb' : b < 8 := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 8)
    have hodd : Odd b := Int.odd_iff.mpr (h2.trans (show Int.ModEq 2 a 1 from ha))
    obtain ⟨j, hj⟩ := hodd
    omega
  rcases cases with h|h|h|h <;> rw [h] <;> decide

lemma binary (a : ℤ) (ha : Odd a) (e : ℕ) (he : 2 ≤ e) :
    count 1 1 a (2^e) = if Int.ModEq 4 a 1 then 2^e else 0 := by
  induction e, he using Nat.le_induction with
  | base => exact (twoBase a ha).2.1
  | succ e he ih =>
    by_cases h : e = 2
    · subst e
      exact (twoBase a ha).2.2
    · have hh := binaryStep a e (by omega)
      rw [ih] at hh
      rw [pow_succ]
      rw [pow_succ] at hh
      split_ifs at hh ⊢ <;> omega

open Matrix

abbrev Rot : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]

lemma ortho (v : Fin 2 → ℤ) : dotProduct (Rot.mulVec v) v = 0 := by
  simp [Rot, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma rotForm (A : Matrix (Fin 2) (Fin 2) ℤ) (ha : A.transpose = A)
    (v : Fin 2 → ℤ) :
    let r := Rot.mulVec (A.mulVec v)
    dotProduct r (A.mulVec r) = A.det * dotProduct v (A.mulVec v) := by
  have h : A 1 0 = A 0 1 := congrArg (fun M => M 0 1) ha
  simp [Rot, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, h]
  ring

lemma lagrange (A : Matrix (Fin 2) (Fin 2) ℤ) (ha : A.transpose = A)
    (z v : Fin 2 → ℤ) :
    dotProduct z (A.mulVec z) * dotProduct v (A.mulVec v) =
    dotProduct z (A.mulVec v) ^ 2 + A.det * dotProduct z (Rot.mulVec v) ^ 2 := by
  have h : A 1 0 = A 0 1 := congrArg (fun M => M 0 1) ha
  simp [Rot, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, h]
  ring

lemma shift (A : Matrix (Fin 2) (Fin 2) ℤ) (z t : Fin 2 → ℤ) (k q : ℤ) :
    let u := z + (k*q) • t
    Int.ModEq q (dotProduct u (A.mulVec u)) (dotProduct z (A.mulVec z)) := by
  intro u
  have hc (i : Fin 2) : Int.ModEq q (u i) (z i) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-k*t i, ?_⟩
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  exact ((hc 0).mul (((hc 0).mul_left (A 0 0)).add ((hc 1).mul_left (A 0 1)))).add
    ((hc 1).mul (((hc 0).mul_left (A 1 0)).add ((hc 1).mul_left (A 1 1))))

end FiDiag

open FiDiag

theorem Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses : (let S := fun (c d a : ℤ) (m : ℕ) =>
  (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
    Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
(∀ (c d a : ℤ) (p : ℕ) [Fact p.Prime] (e : ℕ),
  0 < c → 0 < d → Int.gcd c d = 1 → 2 < p → 1 ≤ e → ¬ (p : ℤ) ∣ a →
  (S c d a (p^e) : ℤ) =
    if (p : ℤ) ∣ d then (p : ℤ)^e * (1 + legendreSym p (a*c))
    else if (p : ℤ) ∣ c then (p : ℤ)^(e-1) * (p-1 : ℤ) * (1 + legendreSym p (a*d))
    else (p : ℤ)^(e-1) * ((p : ℤ) - legendreSym p (-4*c*d) - 1 - legendreSym p (a*d))) ∧
(∀ a : ℤ, Odd a → S 1 1 a 2 = 1 ∧ ∀ e : ℕ, 2 ≤ e →
  S 1 1 a (2^e) = if Int.ModEq 4 a 1 then 2^e else 0) ∧
S 1 1 0 5 = 8 ∧
(∀ (q p : ℕ) (a : ℤ), 0 < q → 1 < Int.gcd a q → p.Prime →
  Int.ModEq q p a → p = Int.gcd a q) ∧
(let Q := fun (M : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) => dotProduct z (M.mulVec z)
 let J : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,0]
 ∀ (c d : ℤ) (A B H C : Matrix (Fin 2) (Fin 2) ℤ),
   0 < c → 0 < d → Int.gcd c d = 1 → A.transpose = A → B.transpose = B →
   A.det = c*d → H.det = c → H.transpose * A * H = c • B → c • C = A * H →
   let T := J*C
   H.transpose * C = B ∧ C.det = d ∧
   ∀ (z w : Fin 2 → ℤ) (k q : ℤ),
     let u := z + (k*q) • (T.mulVec w)
     Q A (T.mulVec w) = d * Q B w ∧
     Q A z * Q B w = c * (dotProduct z (C.mulVec w))^2 + d * (dotProduct z ((J*H).mulVec w))^2 ∧
     dotProduct u (C.mulVec w) = dotProduct z (C.mulVec w) ∧ Int.ModEq q (Q A u) (Q A z)) ∧
(∀ x y u v : ℤ, (2*x^2+2*x*y+3*y^2)*(2*u^2+2*u*v+3*v^2) =
  (2*x*u+x*v+y*u+3*y*v)^2 + 5*(y*u-x*v)^2)) := by
  intro S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d a p _ e _ _ hg hp he ha
    change (count c d a (p^e) : ℤ) = _
    rw [atPower hp c d a ha e he, atPrime hp c d a hg ha]
    have heq : (p:ℤ)^e = (p:ℤ)^(e-1) * p := by
      conv_lhs => rw [show e = e - 1 + 1 by omega, pow_succ]
    rw [heq]
    split_ifs <;> ring
  · intro a ha
    exact ⟨(twoBase a ha).1, binary a ha⟩
  · change count 1 1 0 5 = 8
    decide
  · intro q p a _ hg hp ha
    have h : Int.gcd a q ∣ p := by
      apply Int.natCast_dvd_natCast.mp
      have hd := (Int.gcd_dvd_right a q).trans ha.dvd
      simpa only [sub_sub_cancel] using dvd_sub (Int.gcd_dvd_left a q) hd
    exact ((hp.eq_one_or_self_of_dvd _ h).resolve_left (by omega)).symm
  · intro Q J c d A B H C hc _ _ ha _ detA detH hB hC T
    have c0 := hc.ne'
    have hBC : H.transpose * C = B := by
      apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℤ) c0
      change c • (H.transpose * C) = c • B
      rw [← Matrix.mul_smul, hC, ← Matrix.mul_assoc, hB]
    have hdet : C.det = d := by
      have h := congrArg Matrix.det hC
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, detA, detH] at h
      apply mul_left_cancel₀ (pow_ne_zero 2 c0)
      rw [h]
      ring
    refine ⟨hBC, hdet, ?_⟩
    intro z w k q u
    have hw : A.mulVec (H.mulVec w) = c • C.mulVec w := by
      rw [Matrix.mulVec_mulVec, ← hC, Matrix.smul_mulVec]
    have hb : dotProduct (H.mulVec w) (C.mulVec w) = Q B w := by
      change _ = dotProduct w (B.mulVec w)
      rw [← hBC, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w H.transpose,
        Matrix.vecMul_transpose]
    have ht : T.mulVec w = Rot.mulVec (C.mulVec w) := (Matrix.mulVec_mulVec w Rot C).symm
    refine ⟨?_, ?_, ?_, shift A z (T.mulVec w) k q⟩
    · have h := rotForm A ha (H.mulVec w)
      dsimp only at h
      rw [hw, Matrix.mulVec_smul, ← ht, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, detA, dotProduct_smul, hb] at h
      simp only [smul_eq_mul] at h
      apply mul_left_cancel₀ (pow_ne_zero 2 c0)
      dsimp only [Q] at h ⊢
      linear_combination h
    · have h := lagrange A ha z (H.mulVec w)
      rw [hw, dotProduct_smul, hb, dotProduct_smul, detA,
        Matrix.mulVec_mulVec w Rot H] at h
      simp only [smul_eq_mul] at h
      apply mul_left_cancel₀ c0
      change c * (Q A z * Q B w) =
        c * (c * dotProduct z (C.mulVec w)^2 + d * dotProduct z ((Rot*H).mulVec w)^2)
      dsimp only [Q] at h ⊢
      linear_combination h
    · dsimp only [u]
      rw [add_dotProduct, smul_dotProduct, ht, ortho, smul_zero, add_zero]
  · intro x y u v
    ring

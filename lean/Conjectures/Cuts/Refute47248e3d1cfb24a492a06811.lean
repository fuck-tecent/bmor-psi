import Mathlib

namespace Transient19

def pattern (d : ℕ) : ℕ :=
  ((1 <<< (d * (524289 / d + 1))) - 1) / ((1 <<< d) - 1)

def exclude (d : ℕ) : ℕ :=
  (pattern d <<< (2*d)) ||| (pattern d <<< (1057258 % d))

def unionUp (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => unionUp g i ||| g i

def remove (a b : ℕ) := a ^^^ (a &&& b)

def points : ℕ :=
  remove ((1 <<< 524289) - 1) (31 ||| unionUp (fun i => exclude (i+2)) 1027)

def free (p : ℕ) : ℕ → ℕ
  | 0 => p
  | i+1 => remove (free p i) ((p <<< (i+1)) ||| (p >>> (i+1)))

def left (p i : ℕ) := free p i &&& (p <<< (i+1))

def right (p i : ℕ) := remove (free p i &&& (p >>> (i+1))) (p <<< (i+1))

def pairs (p : ℕ) := unionUp (fun i =>
  (left p i &&& (right p i <<< (i+1))) |||
  (right p i &&& (left p i >>> (i+1)))) 522

def back (p t : ℕ) := unionUp (fun i =>
  (left p i &&& (t <<< (i+1))) ||| (right p i &&& (t >>> (i+1)))) 522

def check (p : ℕ) := remove p (back p (back p (back p (pairs p)))) = 0

theorem bit_remove (a b x : ℕ) :
    (remove a b).testBit x ↔ a.testBit x ∧ ¬ b.testBit x := by
  rw [remove, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit x <;> cases b.testBit x <;> decide

theorem bit_unionUp (g : ℕ → ℕ) (k x : ℕ) :
    (unionUp g k).testBit x ↔ ∃ i < k, (g i).testBit x := by
  induction k with
  | zero => simp [unionUp]
  | succ k ih =>
    rw [unionUp, Nat.testBit_or, Bool.or_eq_true, ih]
    exact (Nat.exists_lt_succ_right).symm

theorem bit_shl (a d x : ℕ) :
    (a <<< d).testBit x ↔ d ≤ x ∧ a.testBit (x-d) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]

theorem bit_shr (a d x : ℕ) :
    (a >>> d).testBit x ↔ a.testBit (d+x) := by rw [Nat.testBit_shiftRight]

theorem bit_geom (d k x : ℕ) (hd : 0 < d) :
    ((2 ^ (d*k) - 1) / (2 ^ d - 1)).testBit x ↔ x < d*k ∧ d ∣ x := by
  have hp : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hdvd : 2 ^ d - 1 ∣ 2 ^ (d*k) - 1 := by
      rw [pow_mul]
      exact Nat.sub_dvd_pow_sub_pow _ _ k |>.trans (by simp)
    obtain ⟨q,hq⟩ := hdvd
    have hstep : 2 ^ (d*(k+1)) - 1 = (2^d - 1) * (2^d * q + 1) := by
      have : 1 ≤ 2 ^ (d*k) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.mul_succ, pow_add, Nat.mul_add, Nat.mul_one, mul_left_comm, ← hq]
      rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (2^d)]
      have := Nat.mul_le_mul_right (2^d) this
      omega
    have hpos : 0 < 2^d - 1 := by omega
    rw [hq, Nat.mul_div_cancel_left _ hpos] at ih
    rw [hstep, Nat.mul_div_cancel_left _ hpos, Nat.testBit_two_pow_mul_add _ hp]
    rw [Nat.mul_succ]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨by omega, dvd_zero _⟩
      · exact fun h => Nat.eq_zero_of_dvd_of_lt h.2 (by omega)
    · refine (ih (x-d)).trans ?_
      rw [Nat.dvd_sub_iff_left (by omega : d ≤ x) dvd_rfl]
      omega

theorem bit_pattern {d x : ℕ} (hd : 0 < d) (hx : x ≤ 524288) :
    (pattern d).testBit x ↔ d ∣ x := by
  simp only [pattern, Nat.shiftLeft_eq, one_mul]
  rw [bit_geom _ _ _ hd, and_iff_right]
  rw [Nat.mul_succ]
  have := Nat.div_add_mod 524289 d
  have := Nat.mod_lt 524289 hd
  omega

theorem bit_exclude {d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ 524288) :
    (exclude d).testBit x ↔
      (2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1057258-x := by
  rw [exclude, Nat.testBit_or, Bool.or_eq_true, bit_shl, bit_shl,
    bit_pattern (by omega) (by omega), bit_pattern (by omega) (by omega)]
  apply or_congr
  · exact and_congr_right fun h => Nat.dvd_sub_iff_left h (dvd_mul_left d 2)
  · rw [← Nat.modEq_iff_dvd' (by omega : x ≤ 1057258)]
    constructor
    · rintro ⟨hle,hdiv⟩
      have h := (Nat.modEq_iff_dvd' hle).mpr hdiv
      change (1057258 % d) % d = x % d at h
      rw [Nat.mod_mod] at h
      exact h.symm
    · intro h
      change x % d = 1057258 % d at h
      rw [← h]
      have hle := Nat.mod_le x d
      exact ⟨hle, (Nat.modEq_iff_dvd' hle).mp (Nat.mod_mod _ _)⟩

theorem bit_points (x : ℕ) :
    points.testBit x ↔ (5 ≤ x ∧ x ≤ 524288) ∧ x.Prime ∧ (1057258-x).Prime := by
  have h31 : (31 : ℕ).testBit x ↔ x < 5 := by
    rw [show (31:ℕ) = 2^5-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [points, bit_remove, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true, h31, bit_unionUp]
  constructor
  · rintro ⟨hu, h⟩
    have hl : 5 ≤ x := by by_contra! hx; exact h (.inl hx)
    have he : ∀ d, 2 ≤ d → d ≤ 1028 → ¬ ((2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1057258-x) := by
      intro d hd hd' hb
      apply h
      right
      refine ⟨d-2, by omega, ?_⟩
      rw [Nat.sub_add_cancel hd]
      exact (bit_exclude hd (by omega)).mpr hb
    refine ⟨⟨hl, by omega⟩, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩,
      Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩⟩
    · intro d hd hs hdiv
      have hb : x.sqrt < 1029 := Nat.sqrt_lt.mpr (by omega)
      have h2 := Nat.mul_le_mul_right d hd
      exact he d hd (by omega) (.inl ⟨h2.trans (Nat.le_sqrt.mp hs), hdiv⟩)
    · intro d hd hs hdiv
      have hb : (1057258-x).sqrt < 1029 := Nat.sqrt_lt.mpr (by omega)
      exact he d hd (by omega) (.inr hdiv)
  · rintro ⟨⟨hl,hu⟩, hp,hq⟩
    refine ⟨by omega, ?_⟩
    rintro (hlt|⟨i,hi,hb⟩)
    · omega
    · rcases (bit_exclude (by omega : 2 ≤ i+2) hu).mp hb with ⟨h2,hdiv⟩|hdiv
      · exact Nat.prime_def_lt'.mp hp |>.2 _ (by omega) (by omega) hdiv
      · exact Nat.prime_def_lt'.mp hq |>.2 _ (by omega) (by omega) hdiv

def Chooses (p : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x y, p.testBit x → p.testBit y → y ≠ x →
    p.testBit (f x) ∧ f x ≠ x ∧
    (Nat.dist x (f x) < Nat.dist x y ∨
      (Nat.dist x (f x) = Nat.dist x y ∧ f x ≤ y))

theorem bit_free {p i x : ℕ} (h : (free p i).testBit x) :
    p.testBit x ∧ ∀ y, p.testBit y → y ≠ x → i < Nat.dist x y := by
  induction i with
  | zero =>
    refine ⟨h, fun y _ hne => ?_⟩
    unfold Nat.dist
    omega
  | succ i ih =>
    rw [free, bit_remove, Nat.testBit_or, Bool.or_eq_true, bit_shl, bit_shr] at h
    obtain ⟨hx,hl⟩ := ih h.1
    refine ⟨hx, fun y hy hne => ?_⟩
    have hd := hl y hy hne
    unfold Nat.dist at *
    by_contra! hle
    apply h.2
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · left
      exact ⟨by omega, by rwa [show x-(i+1) = y by omega]⟩
    · right
      rwa [show i+1+x = y by omega]

theorem goLeft {p i x : ℕ} {f : ℕ → ℕ} (hf : Chooses p f)
    (h : (left p i).testBit x) : f x = x-(i+1) ∧ i+1 ≤ x := by
  rw [left, Nat.testBit_and, Bool.and_eq_true, bit_shl] at h
  obtain ⟨hx,hmin⟩ := bit_free h.1
  obtain ⟨hle,hy⟩ := h.2
  obtain ⟨hz,hz',hc⟩ := hf x _ hx hy (by omega)
  have hd := hmin _ hz hz'
  unfold Nat.dist at hc hd
  omega

theorem goRight {p i x : ℕ} {f : ℕ → ℕ} (hf : Chooses p f)
    (h : (right p i).testBit x) : f x = i+1+x := by
  rw [right, bit_remove, Nat.testBit_and, Bool.and_eq_true, bit_shl, bit_shr] at h
  obtain ⟨hx,hmin⟩ := bit_free h.1.1
  obtain ⟨hz,hz',hc⟩ := hf x _ hx h.1.2 (by omega)
  have hd := hmin _ hz hz'
  unfold Nat.dist at hc hd
  by_contra hne
  apply h.2
  exact ⟨by omega, by rwa [show x-(i+1) = f x by omega]⟩

theorem back_spec {p t x : ℕ} {f : ℕ → ℕ} (hf : Chooses p f)
    (h : (back p t).testBit x) : t.testBit (f x) := by
  rw [back, bit_unionUp] at h
  obtain ⟨i,_,hi⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_and, Bool.and_eq_true, bit_shl, bit_shr] at hi
  rcases hi with ⟨hl,_,ht⟩|⟨hr,ht⟩
  · rwa [(goLeft hf hl).1]
  · rwa [goRight hf hr]

theorem pairs_spec {p x : ℕ} {f : ℕ → ℕ} (hf : Chooses p f)
    (h : (pairs p).testBit x) : f (f x) = x := by
  rw [pairs, bit_unionUp] at h
  obtain ⟨i,_,hi⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
    Nat.testBit_and, Bool.and_eq_true, bit_shl, bit_shr] at hi
  rcases hi with ⟨hl,hx,hr⟩|⟨hr,hl⟩
  · rw [(goLeft hf hl).1, goRight hf hr]
    omega
  · rw [goRight hf hr, (goLeft hf hl).1]
    omega

theorem stable {p x : ℕ} {f : ℕ → ℕ} (hc : check p) (hf : Chooses p f)
    (hx : p.testBit x) : f^[5] x = f^[3] x := by
  have h : (back p (back p (back p (pairs p)))).testBit x := by
    by_contra h
    have he := (bit_remove _ _ _).mpr ⟨hx,h⟩
    unfold check at hc
    rw [hc] at he
    simp at he
  exact pairs_spec hf (back_spec hf (back_spec hf (back_spec hf h)))

set_option maxRecDepth 10000 in
theorem certified : check points := by unfold check; decide +kernel

theorem select (P : Finset ℕ) :
    ∃ f : ℕ → ℕ, ∀ x ∈ P, f x ∈ P ∧ ((P.erase x).Nonempty →
      f x ∈ P.erase x ∧ ∀ y ∈ P.erase x,
        Nat.dist x (f x) < Nat.dist x y ∨
        (Nat.dist x (f x) = Nat.dist x y ∧ f x ≤ y)) := by
  classical
  have aux : ∀ x, ∃ z, x ∈ P → z ∈ P ∧ ((P.erase x).Nonempty →
      z ∈ P.erase x ∧ ∀ y ∈ P.erase x,
        Nat.dist x z < Nat.dist x y ∨
        (Nat.dist x z = Nat.dist x y ∧ z ≤ y)) := by
    intro x
    by_cases hn : (P.erase x).Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_min_image _ (Nat.dist x) hn
      let S := (P.erase x).filter (fun b => Nat.dist x b = Nat.dist x a)
      have hs : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
      obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image S id hs
      obtain ⟨he,hd⟩ := Finset.mem_filter.mp hz
      refine ⟨z, fun _ => ⟨(Finset.mem_erase.mp he).2, fun _ => ⟨he, ?_⟩⟩⟩
      intro y hy
      rw [hd]
      rcases (hm y hy).lt_or_eq with hl | heq
      · exact Or.inl hl
      · exact Or.inr ⟨heq, hmin y (Finset.mem_filter.mpr ⟨hy, heq.symm⟩)⟩
    · exact ⟨x, fun hx => ⟨hx, fun h => (hn h).elim⟩⟩
  exact Classical.axiomOfChoice aux

end Transient19

open Transient19

theorem Conjectures.Cuts.Refute47248e3d1cfb24a492a06811 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        ∀ f : ℕ → ℕ,
          (∀ x ∈ P, f x ∈ P ∧ ((P.erase x).Nonempty →
            f x ∈ P.erase x ∧ ∀ y ∈ P.erase x,
              Nat.dist x (f x) < Nat.dist x y ∨
              (Nat.dist x (f x) = Nat.dist x y ∧ f x ≤ y))) →
          let h := Nat.log 2 k - 1
          (∀ x ∈ P, f^[k+2] x = f^[k] x) ∧
          ∃ x ∈ P, f^[h+2] x ≠ f^[h] x) := by
  intro H
  let P := (Finset.Icc 5 524288).filter
    (fun x : ℕ => Nat.Prime x ∧ Nat.Prime (1057258-x))
  have spec (x : ℕ) : x ∈ P ↔ points.testBit x := by
    rw [bit_points, Finset.mem_filter, Finset.mem_Icc]
  obtain ⟨f,hf⟩ := Transient19.select P
  have hm : Chooses points f := by
    intro x y hx hy hne
    have hy' : y ∈ P.erase x := Finset.mem_erase.mpr ⟨hne,(spec y).mpr hy⟩
    obtain ⟨hz,hmin⟩ := (hf x ((spec x).mpr hx)).2 ⟨y,hy'⟩
    exact ⟨(spec _).mp (Finset.mem_erase.mp hz).2,
      (Finset.mem_erase.mp hz).1, hmin y hy'⟩
  have h := H 20 (by decide) 1057258 (by decide) (by decide) ⟨528629,rfl⟩ f hf
  obtain ⟨x,hx,hne⟩ := h.2
  exact hne (stable certified hm ((spec x).mp hx))

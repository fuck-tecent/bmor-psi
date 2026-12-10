import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace F4tTwoPointLiouvilleLawAux

open scoped BigOperators

section PureFin4Arithmetic

private def sum4 (f : Fin 4 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3

private lemma sum4_eq_sum (f : Fin 4 → ℤ) : sum4 f = ∑ x : Fin 4, f x := by
  unfold sum4
  rw [Fin.sum_univ_four]

private def add4 (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

private def mul4 (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => y
  | _, 1 => x
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | _, _ => 2

private def psi4 (x : Fin 4) : ℤ :=
  match x.val with
  | 0 => 1
  | 1 => 1
  | _ => -1

private def gTab (r : Fin 6) (p : Fin 4) : ℤ :=
  match r.val, p.val with
  | _, 0 => 0
  | 0, 1 => 2
  | 0, 2 => -1
  | 0, 3 => -1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => -2
  | 2, 1 => -1
  | 2, 2 => 2
  | 2, 3 => -1
  | 3, 1 => -2
  | 3, 2 => 1
  | 3, 3 => 1
  | 4, 1 => -1
  | 4, 2 => -1
  | 4, 3 => 2
  | 5, 1 => 1
  | 5, 2 => -2
  | _, _ => 1

private def targetR (r : Fin 6) : Fin 4 :=
  if r.val % 3 = 0 then 1 else if r.val % 3 = 1 then 3 else 2

private def c0 (r : Fin 6) (u v : Fin 4) : ℤ :=
  if u = 0 ∧ v = 0 then 63
  else if u = 0 then
    -12 - 3 * (if mul4 v v = targetR r then 2 else -1)
  else if v = 0 then
    -12 - 3 * (if mul4 u u = targetR r then 2 else -1)
  else
    1 + 3 * (if mul4 u v = targetR r then (if u = v then 2 else -1) else 0)

private def c1 (u v : Fin 4) : ℤ :=
  if u = 0 ∧ v = 0 then -27
  else if u = 0 ∨ v = 0 then 9
  else -3

private def c2 (r : Fin 6) (u v : Fin 4) : ℤ :=
  if u = 0 ∨ v = 0 then 0 else gTab r (mul4 u v)

private def mod6 (n : ℕ) : Fin 6 :=
  ⟨n % 6, Nat.mod_lt n (by decide)⟩

private def Atilde9 (n : ℕ) (u v : Fin 4) : ℤ :=
  if n = 0 then (if u = 1 ∧ v = 1 then 9 else 0)
  else if n = 1 then
    (if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1) then -9 else 0)
  else
    c0 (mod6 n) u v + c1 u v * (n : ℤ) + c2 (mod6 n) u v * (2 : ℤ) ^ n

private def M4 (n : ℕ) (a b : Fin 4) : ℤ :=
  if n = 0 then (if a = 1 ∧ b = 1 then 1 else 0)
  else if n = 1 then (if b = add4 2 a then 1 else 0)
  else (4 : ℤ) ^ (n - 2)

private def w1 (a b : Fin 4) : ℤ := M4 1 a b - 4 * M4 0 a b
private def w2 (a b : Fin 4) : ℤ := M4 2 a b - 4 * M4 1 a b

private def pTab (r : Fin 6) : ℤ :=
  match r.val with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 0

private def convTerm (f g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) : ℤ :=
  sum4 fun a1 => sum4 fun a2 => sum4 fun b1 => sum4 fun b2 =>
    if mul4 a1 a2 = u ∧ mul4 b1 b2 = v then f a1 b1 * g a2 b2 else 0

private lemma convTerm_eq_finset (f g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm f g u v =
      ∑ a1 : Fin 4, ∑ a2 : Fin 4, ∑ b1 : Fin 4, ∑ b2 : Fin 4,
        if mul4 a1 a2 = u ∧ mul4 b1 b2 = v then f a1 b1 * g a2 b2 else 0 := by
  simp only [convTerm, sum4_eq_sum]

private def C9 (n : ℕ) (u v : Fin 4) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), convTerm (Atilde9 k) (M4 (n - k)) u v

private lemma C9_base_0 : ∀ u v : Fin 4, C9 0 u v = if u = 1 ∧ v = 1 then 9 else 0 := by
  intro u v
  simp only [C9, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  revert u v
  decide

private lemma C9_base_1 : ∀ u v : Fin 4, C9 1 u v = 0 := by
  intro u v
  simp only [C9, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  revert u v
  decide

private lemma C9_base_2 : ∀ u v : Fin 4, C9 2 u v = 0 := by
  intro u v
  simp only [C9, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  revert u v
  decide

private lemma C9_base_3 : ∀ u v : Fin 4, C9 3 u v = 0 := by
  intro u v
  simp only [C9, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  revert u v
  decide

private lemma rec_K0 :
    ∀ r : Fin 6, ∀ u v : Fin 4,
      let r1 : Fin 6 := ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
      let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
      c0 r u v +
        convTerm (fun a b => c0 r1 a b - c1 a b) w1 u v +
        convTerm (fun a b => c0 r2 a b - 2 * c1 a b) w2 u v = 0 := by
  decide

private lemma rec_K1 :
    ∀ u v : Fin 4,
      c1 u v + convTerm c1 w1 u v + convTerm c1 w2 u v = 0 := by
  decide

private lemma rec_K2 :
    ∀ r : Fin 6, ∀ u v : Fin 4,
      let r1 : Fin 6 := ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
      let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
      4 * c2 r u v +
        convTerm (fun a b => 2 * c2 r1 a b) w1 u v +
        convTerm (c2 r2) w2 u v = 0 := by
  decide

private lemma M4_step {m : ℕ} (hm : 3 ≤ m) (a b : Fin 4) :
    M4 m a b = 4 * M4 (m - 1) a b := by
  have h1 : m ≠ 0 := by omega
  have h2 : m ≠ 1 := by omega
  have h3 : m - 1 ≠ 0 := by omega
  have h4 : m - 1 ≠ 1 := by omega
  simp only [M4, h1, h2, h3, h4, ↓reduceIte]
  have hsub : m - 2 = (m - 1 - 2) + 1 := by omega
  rw [hsub, pow_succ']

private lemma convTerm_add_left (f1 f2 g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm (fun a b => f1 a b + f2 a b) g u v = convTerm f1 g u v + convTerm f2 g u v := by
  simp only [convTerm_eq_finset, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  split_ifs <;> ring

private lemma convTerm_mul_left (c : ℤ) (f g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm (fun a b => f a b * c) g u v = convTerm f g u v * c := by
  simp only [convTerm_eq_finset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  split_ifs <;> ring

private lemma convTerm_sub_right (f g1 g2 : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm f (fun a b => g1 a b - g2 a b) u v = convTerm f g1 u v - convTerm f g2 u v := by
  simp only [convTerm_eq_finset, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  split_ifs <;> ring

private lemma convTerm_mul_right (c : ℤ) (f g : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm f (fun a b => c * g a b) u v = c * convTerm f g u v := by
  simp only [convTerm_eq_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  split_ifs <;> ring

private lemma convTerm_M4_zero (f : Fin 4 → Fin 4 → ℤ) (u v : Fin 4) :
    convTerm f (M4 0) u v = f u v := by
  have hmul : ∀ a1 a2 : Fin 4, a2 = 1 → mul4 a1 a2 = a1 := by decide
  rw [convTerm_eq_finset]
  simp only [M4, ↓reduceIte]
  trans (∑ a1 : Fin 4, ∑ b1 : Fin 4, if a1 = u ∧ b1 = v then f a1 b1 else 0)
  · refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_eq_single (1 : Fin 4)]
    · refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · simp only [hmul a1 1 rfl, hmul b1 1 rfl, and_self, ↓reduceIte, mul_one]
      · intro b2 _ hb2
        split_ifs with h1 h2
        · exact False.elim (hb2 h2.2)
        · ring
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a2 _ ha2
      apply Finset.sum_eq_zero; intro b1 _
      apply Finset.sum_eq_zero; intro b2 _
      split_ifs with h1 h2
      · exact False.elim (ha2 h2.1)
      · ring
      · rfl
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b1 _ hb1; simp [hb1]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro a1 _ ha1
      apply Finset.sum_eq_zero; intro b1 _
      simp [ha1]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mod6_sub_one {n : ℕ} (hn : 1 ≤ n) :
    mod6 (n - 1) = ⟨((mod6 n).val + 5) % 6, Nat.mod_lt _ (by decide)⟩ := by
  ext
  simp only [mod6]
  omega

private lemma mod6_sub_two {n : ℕ} (hn : 2 ≤ n) :
    mod6 (n - 2) = ⟨((mod6 n).val + 4) % 6, Nat.mod_lt _ (by decide)⟩ := by
  ext
  simp only [mod6]
  omega

private lemma C9_sub_four_eq_zero {n : ℕ} (hn : 4 ≤ n) (u v : Fin 4) :
    C9 n u v - 4 * C9 (n - 1) u v = 0 := by
  have h1 : n + 1 = (n - 2) + 3 := by omega
  have hC9n :
      C9 n u v =
        (∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - k)) u v) +
          convTerm (Atilde9 (n - 2)) (M4 2) u v +
          convTerm (Atilde9 (n - 1)) (M4 1) u v +
          Atilde9 n u v := by
    unfold C9
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : n - 2 + 2 = n := by omega
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - (n - 2) = 2 := by omega
    have e4 : n - (n - 1) = 1 := by omega
    rw [e1, e2, e3, e4, Nat.sub_self, convTerm_M4_zero]
  have hC9m :
      C9 (n - 1) u v =
        (∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - 1 - k)) u v) +
          convTerm (Atilde9 (n - 2)) (M4 1) u v +
          convTerm (Atilde9 (n - 1)) (M4 0) u v := by
    unfold C9
    have hn1 : n - 1 + 1 = (n - 2) + 2 := by omega
    rw [hn1, Finset.sum_range_succ, Finset.sum_range_succ]
    have e2 : n - 2 + 1 = n - 1 := by omega
    have e3 : n - 1 - (n - 2) = 1 := by omega
    rw [e2, e3, Nat.sub_self]
  have htail :
      (∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - k)) u v) =
        4 * ∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - 1 - k)) u v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < n - 2 := Finset.mem_range.mp hk
    have hge3 : 3 ≤ n - k := by omega
    have hsub : n - k - 1 = n - 1 - k := by omega
    rw [← convTerm_mul_right]
    congr 1
    funext a b
    rw [M4_step hge3, hsub]
  rw [hC9n, hC9m, htail]
  have hcomb :
      4 * (∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - 1 - k)) u v) +
          convTerm (Atilde9 (n - 2)) (M4 2) u v +
          convTerm (Atilde9 (n - 1)) (M4 1) u v +
          Atilde9 n u v -
        4 * ((∑ k ∈ Finset.range (n - 2), convTerm (Atilde9 k) (M4 (n - 1 - k)) u v) +
          convTerm (Atilde9 (n - 2)) (M4 1) u v +
          convTerm (Atilde9 (n - 1)) (M4 0) u v) =
      Atilde9 n u v +
        convTerm (Atilde9 (n - 1)) w1 u v +
        convTerm (Atilde9 (n - 2)) w2 u v := by
    have hw1 : convTerm (Atilde9 (n - 1)) w1 u v =
        convTerm (Atilde9 (n - 1)) (M4 1) u v - 4 * convTerm (Atilde9 (n - 1)) (M4 0) u v := by
      unfold w1
      rw [convTerm_sub_right, convTerm_mul_right]
    have hw2 : convTerm (Atilde9 (n - 2)) w2 u v =
        convTerm (Atilde9 (n - 2)) (M4 2) u v - 4 * convTerm (Atilde9 (n - 2)) (M4 1) u v := by
      unfold w2
      rw [convTerm_sub_right, convTerm_mul_right]
    rw [hw1, hw2]
    ring
  rw [hcomb]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnm1_0 : n - 1 ≠ 0 := by omega
  have hnm1_1 : n - 1 ≠ 1 := by omega
  have hnm2_0 : n - 2 ≠ 0 := by omega
  have hnm2_1 : n - 2 ≠ 1 := by omega
  have hp2n : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
    have he : (2 : ℤ) ^ n = (2 : ℤ) ^ ((n - 2) + 2) := by congr 1; omega
    rw [he, pow_add]; ring
  have hp2n1 : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by
    have he : (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ ((n - 2) + 1) := by congr 1; omega
    rw [he, pow_add]; ring
  have hcast1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  let r : Fin 6 := mod6 n
  let r1 : Fin 6 := ⟨(r.val + 5) % 6, Nat.mod_lt _ (by decide)⟩
  let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
  have hr1 : mod6 (n - 1) = r1 := mod6_sub_one (by omega)
  have hr2 : mod6 (n - 2) = r2 := mod6_sub_two (by omega)
  have hAn : Atilde9 n u v =
      c0 r u v + c1 u v * (n : ℤ) + (4 * c2 r u v) * (2 : ℤ) ^ (n - 2) := by
    simp only [Atilde9, hn0, hn1, ↓reduceIte, r, hp2n]
    ring
  have hAn1 : Atilde9 (n - 1) =
      fun a b => (c0 r1 a b - c1 a b) + c1 a b * (n : ℤ) + (2 * c2 r1 a b) * (2 : ℤ) ^ (n - 2) := by
    funext a b
    simp only [Atilde9, hnm1_0, hnm1_1, ↓reduceIte, hr1, hcast1, hp2n1]
    ring
  have hAn2 : Atilde9 (n - 2) =
      fun a b => (c0 r2 a b - 2 * c1 a b) + c1 a b * (n : ℤ) + c2 r2 a b * (2 : ℤ) ^ (n - 2) := by
    funext a b
    simp only [Atilde9, hnm2_0, hnm2_1, ↓reduceIte, hr2, hcast2]
    ring
  rw [hAn, hAn1, hAn2]
  simp only [convTerm_add_left, convTerm_mul_left]
  have hK0 := rec_K0 r u v
  have hK1 := rec_K1 u v
  have hK2 := rec_K2 r u v
  dsimp only at hK0 hK1 hK2
  linear_combination hK0 + hK1 * (n : ℤ) + hK2 * (2 : ℤ) ^ (n - 2)

private lemma C9_eq_delta :
    ∀ n : ℕ, ∀ u v : Fin 4, C9 n u v = if n = 0 ∧ u = 1 ∧ v = 1 then 9 else 0 := by
  intro n
  induction n with
  | zero =>
    intro u v
    simpa using C9_base_0 u v
  | succ m ih =>
    intro u v
    rcases m with _ | _ | _ | k
    · simpa using C9_base_1 u v
    · simpa using C9_base_2 u v
    · simpa using C9_base_3 u v
    · have hstep := C9_sub_four_eq_zero (n := k + 4) (by omega) u v
      have hprev := ih u v
      simp only [Nat.succ_ne_zero, false_and, ↓reduceIte] at hprev ⊢
      have hsub : k + 4 - 1 = k + 1 + 1 + 1 := by omega
      have hadd : k + 1 + 1 + 1 + 1 = k + 4 := by omega
      rw [hsub] at hstep
      rw [hadd]
      linarith

private def T9 (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 2 (n / 2), (4 : ℤ) ^ m * Atilde9 (n - 2 * m) 0 0

private lemma T9_rec {n : ℕ} (hn : 4 ≤ n) :
    T9 n = 16 * Atilde9 (n - 4) 0 0 + 4 * T9 (n - 2) := by
  unfold T9
  have hIcc : Finset.Icc 2 (n / 2) = insert 2 (Finset.Icc 3 (n / 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hshift :
      (∑ m ∈ Finset.Icc 3 (n / 2), (4 : ℤ) ^ m * Atilde9 (n - 2 * m) 0 0) =
        4 * ∑ m ∈ Finset.Icc 2 ((n - 2) / 2), (4 : ℤ) ^ m * Atilde9 (n - 2 - 2 * m) 0 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨b + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hpow : (4 : ℤ) ^ m = 4 * (4 : ℤ) ^ (m - 1) := by
        have hm1 : (4 : ℤ) ^ m = (4 : ℤ) ^ ((m - 1) + 1) := by congr 1; omega
        rw [hm1, pow_succ']
      have hsub : n - 2 * m = n - 2 - 2 * (m - 1) := by omega
      rw [hpow, hsub]
      ring
  rw [hshift]
  norm_num

private lemma T9_closed :
    ∀ n : ℕ, 4 ≤ n →
      T9 n = (if n % 2 = 0 then -3 else -6) * (2 : ℤ) ^ n + 144 * (n : ℤ) - 528 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h4 : n = 4
    · subst h4; decide
    · by_cases h5 : n = 5
      · subst h5; decide
      · rw [T9_rec (by omega), ih (n - 2) (by omega) (by omega)]
        have hnm4_0 : n - 4 ≠ 0 := by omega
        have hnm4_1 : n - 4 ≠ 1 := by omega
        have hA00 : Atilde9 (n - 4) 0 0 = 63 - 27 * ((n - 4 : ℕ) : ℤ) := by
          simp [Atilde9, hnm4_0, hnm4_1, c0, c1, c2]
          ring
        rw [hA00]
        have hcast4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
        have hmod2 : (n - 2) % 2 = n % 2 := by omega
        have hp2 : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
          have he : (2 : ℤ) ^ n = (2 : ℤ) ^ ((n - 2) + 2) := by congr 1; omega
          rw [he, pow_add]; ring
        rw [hcast4, hcast2, hmod2, hp2]
        split_ifs <;> ring

private def S0_9 (n : ℕ) : ℤ :=
  sum4 fun a => sum4 fun b => Atilde9 n a b * psi4 a * psi4 b

private lemma S0_9_eq_finset (n : ℕ) :
    S0_9 n = ∑ a : Fin 4, ∑ b : Fin 4, Atilde9 n a b * psi4 a * psi4 b := by
  simp only [S0_9, sum4_eq_sum]

private def S1_9 (n : ℕ) : ℤ :=
  4 * Atilde9 n 0 0 - 4 * Atilde9 n 1 1 + 4 * Atilde9 n 2 2 - 4 * Atilde9 n 3 3

private lemma B9_base_2 : S0_9 2 + S1_9 0 + T9 2 = 9 * ((2 : ℤ) ^ 2 * pTab (mod6 2)) := by
  decide

private lemma B9_base_3 : S0_9 3 + S1_9 1 + T9 3 = 9 * ((2 : ℤ) ^ 3 * pTab (mod6 3)) := by
  decide

private lemma B9_K0 :
    ∀ r : Fin 6,
      let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
      (sum4 fun a => sum4 fun b => c0 r a b * psi4 a * psi4 b) +
        (4 * (c0 r2 0 0 - 2 * c1 0 0) - 4 * (c0 r2 1 1 - 2 * c1 1 1) +
         4 * (c0 r2 2 2 - 2 * c1 2 2) - 4 * (c0 r2 3 3 - 2 * c1 3 3)) - 528 = 0 := by
  decide

private lemma B9_K1 :
    (sum4 fun a => sum4 fun b => c1 a b * psi4 a * psi4 b) +
      (4 * c1 0 0 - 4 * c1 1 1 + 4 * c1 2 2 - 4 * c1 3 3) + 144 = 0 := by
  decide

private lemma B9_K2 :
    ∀ r : Fin 6,
      let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
      (sum4 fun a => sum4 fun b => (4 * c2 r a b) * psi4 a * psi4 b) +
        (4 * c2 r2 0 0 - 4 * c2 r2 1 1 + 4 * c2 r2 2 2 - 4 * c2 r2 3 3) +
        4 * (if r.val % 2 = 0 then -3 else -6) = 36 * pTab r := by
  decide

private lemma B9_formula {n : ℕ} (hn : 2 ≤ n) :
    S0_9 n + S1_9 (n - 2) + T9 n = 9 * ((2 : ℤ) ^ n * pTab (mod6 n)) := by
  by_cases h2 : n = 2
  · subst h2; exact B9_base_2
  · by_cases h3 : n = 3
    · subst h3; exact B9_base_3
    · have h4 : 4 ≤ n := by omega
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hnm2_0 : n - 2 ≠ 0 := by omega
      have hnm2_1 : n - 2 ≠ 1 := by omega
      have hcast2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      have hp2 : (2 : ℤ) ^ n = 4 * (2 : ℤ) ^ (n - 2) := by
        have he : (2 : ℤ) ^ n = (2 : ℤ) ^ ((n - 2) + 2) := by congr 1; omega
        rw [he, pow_add]; ring
      let r : Fin 6 := mod6 n
      let r2 : Fin 6 := ⟨(r.val + 4) % 6, Nat.mod_lt _ (by decide)⟩
      have hr2 : mod6 (n - 2) = r2 := mod6_sub_two (by omega)
      have hmod2 : n % 2 = r.val % 2 := by
        simp only [r, mod6]
        omega
      have hS0 : S0_9 n =
          (sum4 fun a => sum4 fun b => c0 r a b * psi4 a * psi4 b) +
          (sum4 fun a => sum4 fun b => c1 a b * psi4 a * psi4 b) * (n : ℤ) +
          (sum4 fun a => sum4 fun b => (4 * c2 r a b) * psi4 a * psi4 b) * (2 : ℤ) ^ (n - 2) := by
        simp only [S0_9_eq_finset, sum4_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Atilde9, hn0, hn1, ↓reduceIte, r, hp2]
        ring
      have hS1 : S1_9 (n - 2) =
          (4 * (c0 r2 0 0 - 2 * c1 0 0) - 4 * (c0 r2 1 1 - 2 * c1 1 1) +
           4 * (c0 r2 2 2 - 2 * c1 2 2) - 4 * (c0 r2 3 3 - 2 * c1 3 3)) +
          (4 * c1 0 0 - 4 * c1 1 1 + 4 * c1 2 2 - 4 * c1 3 3) * (n : ℤ) +
          (4 * c2 r2 0 0 - 4 * c2 r2 1 1 + 4 * c2 r2 2 2 - 4 * c2 r2 3 3) * (2 : ℤ) ^ (n - 2) := by
        unfold S1_9
        simp only [Atilde9, hnm2_0, hnm2_1, ↓reduceIte, hr2, hcast2]
        ring
      have hT : T9 n =
          (4 * (if r.val % 2 = 0 then -3 else -6)) * (2 : ℤ) ^ (n - 2) + 144 * (n : ℤ) - 528 := by
        rw [T9_closed n h4, hmod2, hp2]
        ring
      rw [hS0, hS1, hT, hp2]
      have h0 := B9_K0 r
      have h1 := B9_K1
      have h2' := B9_K2 r
      dsimp only at h0 h1 h2'
      linear_combination h0 + h1 * (n : ℤ) + h2' * (2 : ℤ) ^ (n - 2)

private lemma sum_psi4_sq_mul (a1 : Fin 4) :
    (∑ a2 : Fin 4, psi4 (mul4 a1 (mul4 a2 a2))) = if a1 = 0 then 4 else 0 := by
  rw [← sum4_eq_sum]
  revert a1
  decide

private lemma sum_psi4_shift_sq (a1 b1 : Fin 4) :
    (∑ c : Fin 4, psi4 (mul4 a1 (mul4 c c)) * psi4 (mul4 b1 (mul4 (add4 2 c) (add4 2 c)))) =
      if a1 = 0 ∧ b1 = 0 then 4
      else if a1 = 1 ∧ b1 = 1 then -4
      else if a1 = 2 ∧ b1 = 2 then 4
      else if a1 = 3 ∧ b1 = 3 then -4
      else 0 := by
  rw [← sum4_eq_sum]
  revert a1 b1
  decide

end PureFin4Arithmetic

section FieldF4Bridge

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

private lemma add_self_eq_zero (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc
    x + x = (2 : F) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private def toF (α : F) (x : Fin 4) : F :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => α
  | _ => α + 1

private lemma alpha_ne_zero {α : F} (hα : α ^ 2 + α + 1 = 0) : α ≠ 0 := by
  intro h
  rw [h] at hα
  simp at hα

private lemma alpha_ne_one {α : F} (hα : α ^ 2 + α + 1 = 0) : α ≠ 1 := by
  intro h
  rw [h] at hα
  have h11 : (1 : F) + 1 = 0 := add_self_eq_zero 1
  have h0 : (1 : F) = 0 := by
    calc (1 : F) = 0 + 1 := by ring
      _ = (1 + 1) + 1 := by rw [h11]
      _ = 1 ^ 2 + 1 + 1 := by ring
      _ = 0 := hα
  exact one_ne_zero h0

private lemma alpha_sq {α : F} (hα : α ^ 2 + α + 1 = 0) : α ^ 2 = α + 1 := by
  have h := add_self_eq_zero (α + 1)
  calc
    α ^ 2 = (α ^ 2 + α + 1) + (α + 1) := by
      have : α ^ 2 + α + 1 + (α + 1) = α ^ 2 + ((α + 1) + (α + 1)) := by ring
      rw [this, h, add_zero]
    _ = 0 + (α + 1) := by rw [hα]
    _ = α + 1 := zero_add _

private lemma toF_injective {α : F} (hα : α ^ 2 + α + 1 = 0) : Function.Injective (toF α) := by
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have hα0 : α ≠ 0 := alpha_ne_zero hα
  have hα1 : α ≠ 1 := alpha_ne_one hα
  have hα10 : α + 1 ≠ 0 := by
    intro h
    have heq : α = 1 := by
      calc α = (α + 1) + 1 := by rw [add_assoc, add_self_eq_zero, add_zero]
        _ = 0 + 1 := by rw [h]
        _ = 1 := zero_add 1
    exact hα1 heq
  have hα11 : α + 1 ≠ 1 := by
    intro h
    have heq : α = 0 := by
      calc α = (α + 1) + 1 := by rw [add_assoc, add_self_eq_zero, add_zero]
        _ = 1 + 1 := by rw [h]
        _ = 0 := add_self_eq_zero 1
    exact hα0 heq
  have hα1α : α + 1 ≠ α := by
    intro h
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = α + (α + 1) := by
            rw [← add_assoc, add_self_eq_zero, zero_add]
        _ = α + α := by rw [h]
        _ = 0 := add_self_eq_zero α
    exact one_ne_zero h1
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp [toF] at hxy ⊢
  all_goals first
    | exact absurd hxy h01
    | exact absurd hxy.symm h01
    | exact absurd hxy hα0
    | exact absurd hxy.symm hα0
    | exact absurd hxy hα1
    | exact absurd hxy.symm hα1
    | exact absurd hxy hα10
    | exact absurd hxy.symm hα10
    | exact absurd hxy hα11
    | exact absurd hxy.symm hα11
    | exact absurd hxy hα1α
    | exact absurd hxy.symm hα1α

private noncomputable def equivF (hcard : Fintype.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0) :
    Fin 4 ≃ F :=
  Equiv.ofBijective (toF α)
    ((Fintype.bijective_iff_injective_and_card (toF α)).mpr
      ⟨toF_injective hα, by simp [hcard]⟩)

private lemma toF_add {α : F} (hα : α ^ 2 + α + 1 = 0) (x y : Fin 4) :
    toF α (add4 x y) = toF α x + toF α y := by
  have h11 : (1 : F) + 1 = 0 := add_self_eq_zero 1
  have hαα : α + α = 0 := add_self_eq_zero α
  fin_cases x <;> fin_cases y <;> simp [add4, toF]
  all_goals first
    | linear_combination h11
    | linear_combination -h11
    | linear_combination hαα
    | linear_combination -hαα
    | linear_combination h11 + hαα
    | linear_combination -(h11 + hαα)
    | ring

private lemma toF_mul {α : F} (hα : α ^ 2 + α + 1 = 0) (x y : Fin 4) :
    toF α (mul4 x y) = toF α x * toF α y := by
  have h11 : (1 : F) + 1 = 0 := add_self_eq_zero 1
  have hαα : α + α = 0 := add_self_eq_zero α
  have hsq : α ^ 2 = α + 1 := alpha_sq hα
  fin_cases x <;> fin_cases y <;> simp [mul4, toF]
  · linear_combination -hsq
  · linear_combination -hα + h11
  · linear_combination -hα + h11
  · linear_combination -hsq - h11 - α * h11

private lemma psi_toF {α : F} (hα : α ^ 2 + α + 1 = 0) (x : Fin 4) :
    (if toF α x + (toF α x) ^ 2 = 0 then (1 : ℤ) else -1) = psi4 x := by
  have h11 : (1 : F) + 1 = 0 := add_self_eq_zero 1
  have hαα : α + α = 0 := add_self_eq_zero α
  have hsq : α ^ 2 = α + 1 := alpha_sq hα
  fin_cases x
  · simp [toF, psi4]
  · simp [toF, psi4, h11]
  · have hne : α + α ^ 2 ≠ 0 := by
      have heq : α + α ^ 2 = 1 := by linear_combination hsq + hαα
      rw [heq]; exact one_ne_zero
    simp [toF, psi4, hne]
  · have hne : (α + 1) + (α + 1) ^ 2 ≠ 0 := by
      have heq : (α + 1) + (α + 1) ^ 2 = 1 := by linear_combination hsq + (1 + α) * h11 + hαα
      rw [heq]; exact one_ne_zero
    simp [toF, psi4, hne]

end FieldF4Bridge

section PolynomialMobius

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def polyOf (n : ℕ) (c : Fin n → F) : Polynomial F :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff_lt (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : j < n) :
    (polyOf n c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
  have hne : j ≠ n := Nat.ne_of_lt hj
  simp only [hne, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro b _ hb
    have hbj : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hbj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma polyOf_coeff_eq (n : ℕ) (c : Fin n → F) :
    (polyOf n c).coeff n = 1 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n :=
    map_sum (Polynomial.lcoeff F n) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [Polynomial.coeff_C_mul_X_pow, hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : n < j) :
    (polyOf n c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ n := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [Polynomial.coeff_C_mul_X_pow, hne']

private lemma polyOf_natDegree (n : ℕ) (c : Fin n → F) :
    (polyOf n c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt n c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (n : ℕ) (c : Fin n → F) :
    (polyOf n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (n : ℕ) : Function.Injective (polyOf n (F := F)) := by
  intro c1 c2 h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt n c1 i.2, polyOf_coeff_lt n c2 i.2] at hc
  exact hc

private lemma polyOf_eval_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin n → F) :
    (polyOf n c).eval 0 = c ⟨0, by omega⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact polyOf_coeff_lt n c (by omega)

private lemma polyOf_eval (n : ℕ) (c : Fin n → F) (x : F) :
    (polyOf n c).eval x = x ^ n + ∑ i : Fin n, c i * x ^ (i : ℕ) := by
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval x =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval x :=
    map_sum (Polynomial.evalRingHom x) _ _
  rw [polyOf, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, hsum]
  simp

private noncomputable def monicFinset (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (polyOf n)

private lemma mem_monicFinset {n : ℕ} {f : Polynomial F} :
    f ∈ monicFinset n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic n c, polyOf_natDegree n c⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin n => f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · exact polyOf_coeff_lt n _ hj
    · rw [polyOf_coeff_eq, ← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
    · rw [polyOf_coeff_gt n _ hj]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hj)).symm

private lemma monicFinset_zero : (monicFinset 0 : Finset (Polynomial F)) = {1} := by
  ext f
  simp only [mem_monicFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have h0 : f.coeff 0 = 1 := by
      rw [← hd]
      exact hm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_one]
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

private lemma card_monicFinset_eval_two_zero (α a b : F) :
    ((monicFinset 0).filter (fun f => f.eval 0 = a ∧ f.eval α = b)).card =
      if a = 1 ∧ b = 1 then 1 else 0 := by
  rw [monicFinset_zero]
  by_cases h : a = 1 ∧ b = 1
  · rcases h with ⟨rfl, rfl⟩
    simp [Finset.filter_singleton]
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    simp only [Polynomial.eval_one]
    intro h1
    exact h ⟨h1.1.symm, h1.2.symm⟩

private lemma card_monicFinset_eval_two_one (α a b : F) :
    ((monicFinset 1).filter (fun f => f.eval 0 = a ∧ f.eval α = b)).card =
      if b = α + a then 1 else 0 := by
  have heq : (monicFinset 1).filter (fun f => f.eval 0 = a ∧ f.eval α = b) =
      if b = α + a then {polyOf 1 (fun _ => a)} else ∅ := by
    ext f
    by_cases hb : b = α + a
    · simp only [hb, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton, monicFinset,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨c, rfl⟩, h0, _⟩
        rw [polyOf_eval_zero (by omega)] at h0
        congr 1
        funext i
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi, h0]
      · rintro rfl
        refine ⟨⟨fun _ => a, rfl⟩, ?_, ?_⟩
        · rw [polyOf_eval_zero (by omega)]
        · rw [polyOf_eval]; simp
    · simp only [hb, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false, monicFinset,
        Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨⟨c, rfl⟩, h0, hα⟩
      rw [polyOf_eval_zero (by omega)] at h0
      rw [polyOf_eval] at hα
      simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one] at hα
      change c 0 = a at h0
      exact hb (by rw [← hα, h0])
  rw [heq]
  split_ifs <;> simp

private lemma card_monicFinset_eval_two_ge {n : ℕ} (hn : 2 ≤ n) {α : F} (hα : α ≠ 0) (a b : F) :
    ((monicFinset n).filter (fun f => f.eval 0 = a ∧ f.eval α = b)).card =
      (Fintype.card F) ^ (n - 2) := by
  let coeff1 : (Fin (n - 2) → F) → F := fun v =>
    α⁻¹ * (b - α ^ n - a - ∑ j : Fin (n - 2), v j * α ^ ((j : ℕ) + 2))
  let g : (Fin (n - 2) → F) → Polynomial F := fun v =>
    polyOf n (fun i : Fin n =>
      if h0 : (i : ℕ) = 0 then a
      else if h1 : (i : ℕ) = 1 then coeff1 v
      else v ⟨(i : ℕ) - 2, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro v1 v2 hv
    have hfun := polyOf_injective n hv
    funext j
    have hval := congrFun hfun ⟨(j : ℕ) + 2, by omega⟩
    have hne0 : (j : ℕ) + 2 ≠ 0 := by omega
    have hne1 : (j : ℕ) + 2 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceDIte, Nat.add_sub_cancel] at hval
    exact hval
  have heval_split : ∀ (c : Fin n → F),
      (∑ i : Fin n, c i * α ^ (i : ℕ)) =
        c ⟨0, by omega⟩ + c ⟨1, by omega⟩ * α +
          ∑ j : Fin (n - 2), c ⟨(j : ℕ) + 2, by omega⟩ * α ^ ((j : ℕ) + 2) := by
    intro c
    have hL : (∑ i : Fin n, c i * α ^ (i : ℕ)) =
        ∑ k ∈ Finset.range n, if hk : k < n then c ⟨k, hk⟩ * α ^ k else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    rw [hL]
    have hsplit : n = 2 + (n - 2) := by omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
    have hhead : (∑ x ∈ Finset.range 2,
        if hx : x < n then c ⟨x, hx⟩ * α ^ x else 0) =
        c ⟨0, by omega⟩ + c ⟨1, by omega⟩ * α := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0lt : 0 < n := by omega
      have h1lt : 1 < n := by omega
      simp [h0lt, h1lt]
    have htail :
        (∑ x ∈ Finset.range (n - 2),
          if hx : 2 + x < n then c ⟨2 + x, hx⟩ * α ^ (2 + x) else 0) =
          ∑ j : Fin (n - 2), c ⟨(j : ℕ) + 2, by omega⟩ * α ^ ((j : ℕ) + 2) := by
      have hR : (∑ j : Fin (n - 2), c ⟨(j : ℕ) + 2, by omega⟩ * α ^ ((j : ℕ) + 2)) =
          ∑ x ∈ Finset.range (n - 2), if hx : x < n - 2 then
            c ⟨x + 2, by omega⟩ * α ^ (x + 2) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [j.2]
      rw [hR]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxlt : x < n - 2 := Finset.mem_range.mp hx
      have hx2 : 2 + x < n := by omega
      simp only [hxlt, hx2, ↓reduceDIte]
      have hcomm : 2 + x = x + 2 := Nat.add_comm 2 x
      have hfin : (⟨2 + x, hx2⟩ : Fin n) = ⟨x + 2, by omega⟩ := Fin.ext hcomm
      rw [hfin, hcomm]
    rw [hhead, htail]
  have himg : Finset.univ.image g = (monicFinset n).filter (fun f => f.eval 0 = a ∧ f.eval α = b) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨polyOf_monic n _, polyOf_natDegree n _⟩, ?_, ?_⟩
      · rw [polyOf_eval_zero (by omega)]; simp
      · rw [polyOf_eval, heval_split]
        have htail_eq :
            (∑ j : Fin (n - 2),
              (if h0 : (j : ℕ) + 2 = 0 then a
                else if h1 : (j : ℕ) + 2 = 1 then coeff1 v
                else v ⟨(j : ℕ) + 2 - 2, by omega⟩) * α ^ ((j : ℕ) + 2)) =
              ∑ j : Fin (n - 2), v j * α ^ ((j : ℕ) + 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne0 : (j : ℕ) + 2 ≠ 0 := by omega
          have hne1 : (j : ℕ) + 2 ≠ 1 := by omega
          simp [hne0, hne1]
        simp only [↓reduceDIte, one_ne_zero]
        rw [htail_eq]
        dsimp only [coeff1]
        have hmul : α⁻¹ * (b - α ^ n - a - ∑ j : Fin (n - 2), v j * α ^ ((j : ℕ) + 2)) * α =
            b - α ^ n - a - ∑ j : Fin (n - 2), v j * α ^ ((j : ℕ) + 2) := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
        rw [hmul]
        ring
    · rintro ⟨⟨hm, hd⟩, hev0, hevα⟩
      have hf : f ∈ monicFinset n := mem_monicFinset.mpr ⟨hm, hd⟩
      rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
      refine ⟨fun j : Fin (n - 2) => c ⟨(j : ℕ) + 2, by omega⟩, ?_⟩
      have hc0 : c ⟨0, by omega⟩ = a := by
        rw [← polyOf_eval_zero (by omega) c]
        exact hev0
      have hc1 : c ⟨1, by omega⟩ = coeff1 (fun j : Fin (n - 2) => c ⟨(j : ℕ) + 2, by omega⟩) := by
        rw [polyOf_eval, heval_split, hc0] at hevα
        dsimp only [coeff1]
        apply mul_left_cancel₀ hα
        rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
        linear_combination hevα
      apply congrArg (polyOf n)
      funext i
      by_cases hi0 : (i : ℕ) = 0
      · simp only [hi0, ↓reduceDIte]
        have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this, hc0]
      · by_cases hi1 : (i : ℕ) = 1
        · simp [hi1]
          have : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [this, hc1]
        · simp only [hi0, hi1, ↓reduceDIte]
          exact congrArg c (Fin.ext (by dsimp; omega))
  rw [← himg, Finset.card_image_of_injective _ hg_inj]
  simp

private lemma monic_of_mul_monic_left {d g : Polynomial F} (h : (d * g).Monic) (hd : d.Monic) :
    g.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, hd.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma exists_monic_prime_power_split :
    ∀ m : ℕ, ∀ f : Polynomial F, f.natDegree = m → f.Monic → 1 ≤ f.natDegree →
      ∃ p : Polynomial F, ∃ e : ℕ, ∃ g : Polynomial F,
        p.Monic ∧ Irreducible p ∧ 1 ≤ e ∧ g.Monic ∧ ¬ p ∣ g ∧ f = p ^ e * g := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m _ =>
    intro f hdeg hf h1
    have hf0 : f ≠ 0 := hf.ne_zero
    have hf_nu : ¬ IsUnit f := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    rcases WfDvdMonoid.exists_irreducible_factor hf_nu hf0 with ⟨p0, hp0_irr, hp0_dvd⟩
    have hp0_ne : p0 ≠ 0 := hp0_irr.ne_zero
    have hlc_ne : p0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0_ne
    let p : Polynomial F := Polynomial.C p0.leadingCoeff⁻¹ * p0
    have hp_assoc : Associated p0 p := by
      refine ⟨⟨Polynomial.C p0.leadingCoeff⁻¹, Polynomial.C p0.leadingCoeff,
        by rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one],
        by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one]⟩, ?_⟩
      simp [p, mul_comm]
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc_ne]
    have hp_irr : Irreducible p := hp_assoc.irreducible hp0_irr
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt
      push_neg at hlt
      have h0 : p.natDegree = 0 := by omega
      have h1' : p = 1 := by
        have hc0 : p.coeff 0 = 1 := by rw [← h0]; exact hp_monic.leadingCoeff
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_one]
      exact hp_irr.not_isUnit (h1' ▸ isUnit_one)
    have hp_dvd : p ∣ f := hp_assoc.dvd_iff_dvd_left.mp hp0_dvd
    rcases hp_dvd with ⟨f1, hf1⟩
    have hf1_monic : f1.Monic := monic_of_mul_monic_left (hf1 ▸ hf) hp_monic
    have hsplit : ∀ k : ℕ, ∀ h : Polynomial F, h.natDegree = k → h.Monic →
        ∃ e : ℕ, ∃ g : Polynomial F, g.Monic ∧ ¬ p ∣ g ∧ h = p ^ e * g := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro h hkdeg hhm
        by_cases hph : p ∣ h
        · rcases hph with ⟨h1, hh1⟩
          have hh1_monic : h1.Monic := monic_of_mul_monic_left (hh1 ▸ hhm) hp_monic
          have hh1_lt : h1.natDegree < k := by
            have hm := congrArg Polynomial.natDegree hh1
            rw [hkdeg, Polynomial.natDegree_mul hp_monic.ne_zero hh1_monic.ne_zero] at hm
            omega
          rcases ihk h1.natDegree hh1_lt h1 rfl hh1_monic with ⟨e, g, hgm, hng, heq⟩
          refine ⟨e + 1, g, hgm, hng, ?_⟩
          rw [hh1, heq, pow_succ']
          ring
        · exact ⟨0, h, hhm, hph, by simp⟩
    rcases hsplit f1.natDegree f1 rfl hf1_monic with ⟨e, g, hgm, hng, heq⟩
    refine ⟨p, e + 1, g, hp_monic, hp_irr, by omega, hgm, hng, ?_⟩
    rw [hf1, heq, pow_succ']
    ring

private lemma monic_dvd_prime_pow_mul {p g : Polynomial F}
    (hp_monic : p.Monic) (hp_irr : Irreducible p) (hng : ¬ p ∣ g) :
    ∀ e : ℕ, ∀ d : Polynomial F, d.Monic → d ∣ p ^ e * g →
      ∃ j : ℕ, j ≤ e ∧ ∃ d' : Polynomial F, d'.Monic ∧ d' ∣ g ∧ d = p ^ j * d' := by
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  intro e
  induction e with
  | zero =>
    intro d hdm hdvd
    exact ⟨0, le_rfl, d, hdm, by simpa using hdvd, by simp⟩
  | succ e ih =>
    intro d hdm hdvd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d1, rfl⟩
      have hd1_monic : d1.Monic := monic_of_mul_monic_left hdm hp_monic
      have hd1_dvd : d1 ∣ p ^ e * g := by
        rw [pow_succ', mul_assoc] at hdvd
        exact (mul_dvd_mul_iff_left hp_monic.ne_zero).mp hdvd
      rcases ih d1 hd1_monic hd1_dvd with ⟨j, hje, d', hd'm, hd'g, heq⟩
      refine ⟨j + 1, by omega, d', hd'm, hd'g, ?_⟩
      rw [heq, pow_succ', mul_assoc]
    · have hdvd' : d ∣ p ^ e * g := by
        rcases hdvd with ⟨q, hq⟩
        have hp_dq : p ∣ d * q := by
          rw [← hq, pow_succ', mul_assoc]
          exact dvd_mul_right p _
        rcases hp_prime.dvd_or_dvd hp_dq with hpd' | hpq
        · exact False.elim (hpd hpd')
        · rcases hpq with ⟨q1, rfl⟩
          refine ⟨q1, ?_⟩
          apply mul_left_cancel₀ hp_monic.ne_zero
          calc
            p * (p ^ e * g) = p ^ (e + 1) * g := by rw [pow_succ', mul_assoc]
            _ = d * (p * q1) := hq
            _ = p * (d * q1) := by ring
      rcases ih d hdm hdvd' with ⟨j, hje, d', hd'm, hd'g, heq⟩
      exact ⟨j, by omega, d', hd'm, hd'g, heq⟩

private lemma isRelPrime_prime_pow_of_not_dvd {p d' : Polynomial F}
    (hp_irr : Irreducible p) (hnd : ¬ p ∣ d') (j : ℕ) :
    IsRelPrime (p ^ j) d' := by
  intro u hu1 hu2
  by_contra hnu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu1
    have hpow0 : p ^ j = 0 := zero_dvd_iff.mp hu1
    exact pow_ne_zero j hp_irr.ne_zero hpow0
  rcases WfDvdMonoid.exists_irreducible_factor hnu hu0 with ⟨q, hq_irr, hq_u⟩
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_pj : q ∣ p ^ j := dvd_trans hq_u hu1
  have hq_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_pj
  rcases hq_p with ⟨v, hv⟩
  have hv_unit : IsUnit v := by
    rcases hp_irr.isUnit_or_isUnit hv with hqu | hvu
    · exact False.elim (hq_irr.not_isUnit hqu)
    · exact hvu
  have hp_q : p ∣ q := by
    rcases hv_unit with ⟨u0, rfl⟩
    refine ⟨(u0⁻¹ : (Polynomial F)ˣ), ?_⟩
    rw [hv, mul_assoc, Units.mul_inv, mul_one]
  exact hnd (dvd_trans hp_q (dvd_trans hq_u hu2))

private lemma sum_moebius_prime_pow {p : Polynomial F} (hp_irr : Irreducible p)
    {e : ℕ} (he : 1 ≤ e) :
    (∑ j : Fin (e + 1), UniqueFactorizationMonoid.moebius (p ^ (j : ℕ))) = 0 := by
  let f : ℕ → ℤ := fun j => UniqueFactorizationMonoid.moebius (p ^ j)
  change (∑ j : Fin (e + 1), f (j : ℕ)) = 0
  rw [Fin.sum_univ_eq_sum_range f (e + 1)]
  have hsplit : e + 1 = 2 + (e - 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hrest : (∑ x ∈ Finset.range (e - 1), f (2 + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply UniqueFactorizationMonoid.moebius_of_not_squarefree
    intro hsq
    have hdvd : p * p ∣ p ^ (2 + x) := by
      rw [pow_add, pow_two]
      exact dvd_mul_right (p * p) (p ^ x)
    exact hp_irr.not_isUnit (hsq p hdvd)
  rw [hrest, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, pow_zero, pow_one,
    UniqueFactorizationMonoid.moebius_one, hp_irr.moebius_eq]
  ring

private noncomputable def monicDivisors (f : Polynomial F) : Finset (Polynomial F) :=
  open Classical in
  (Finset.range (f.natDegree + 1)).biUnion (fun k => (monicFinset k).filter (fun d => d ∣ f))

private lemma mem_monicDivisors {f d : Polynomial F} (hf : f ≠ 0) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  classical
  simp only [monicDivisors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
  constructor
  · rintro ⟨_, _, ⟨hm, _⟩, hdvd⟩
    exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf
    exact ⟨d.natDegree, by omega, ⟨hm, rfl⟩, hdvd⟩

private lemma sum_moebius_monicDivisors {f : Polynomial F} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    (∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
  rcases exists_monic_prime_power_split f.natDegree f rfl hf hdeg with
    ⟨p, e, g, hp_monic, hp_irr, he, hg_monic, hng, rfl⟩
  let S : Finset (Fin (e + 1) × Polynomial F) := Finset.univ ×ˢ monicDivisors g
  let φ : Fin (e + 1) × Polynomial F → Polynomial F := fun x => p ^ (x.1 : ℕ) * x.2
  have himg : S.image φ = monicDivisors (p ^ e * g) := by
    ext d
    simp only [Finset.mem_image, S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors (mul_ne_zero (pow_ne_zero e hp_monic.ne_zero) hg_monic.ne_zero),
      mem_monicDivisors hg_monic.ne_zero, φ]
    constructor
    · rintro ⟨⟨j, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
      refine ⟨(hp_monic.pow _).mul hd'm, ?_⟩
      have hpj : p ^ (j : ℕ) ∣ p ^ e := pow_dvd_pow p (by omega)
      exact mul_dvd_mul hpj hd'g
    · rintro ⟨hdm, hdvd⟩
      rcases monic_dvd_prime_pow_mul hp_monic hp_irr hng e d hdm hdvd with
        ⟨j, hje, d', hd'm, hd'g, rfl⟩
      exact ⟨⟨⟨j, by omega⟩, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
  have hinj : Set.InjOn φ (S : Set (Fin (e + 1) × Polynomial F)) := by
    rintro ⟨j1, d1⟩ h1 ⟨j2, d2⟩ h2 heq
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors hg_monic.ne_zero] at h1 h2
    simp only [φ] at heq
    have hnd1 : ¬ p ∣ d1 := fun h => hng (dvd_trans h h1.2)
    have hnd2 : ¬ p ∣ d2 := fun h => hng (dvd_trans h h2.2)
    have hj_eq : (j1 : ℕ) = (j2 : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcancel : d1 = p ^ ((j2 : ℕ) - (j1 : ℕ)) * d2 := by
          apply mul_left_cancel₀ (pow_ne_zero (j1 : ℕ) hp_monic.ne_zero)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq
        have hp_dvd_pow : p ∣ p ^ ((j2 : ℕ) - (j1 : ℕ)) := dvd_pow_self p (by omega)
        exact hnd1 (hcancel ▸ dvd_mul_of_dvd_left hp_dvd_pow d2)
      · have hcancel : d2 = p ^ ((j1 : ℕ) - (j2 : ℕ)) * d1 := by
          apply mul_left_cancel₀ (pow_ne_zero (j2 : ℕ) hp_monic.ne_zero)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact heq.symm
        have hp_dvd_pow : p ∣ p ^ ((j1 : ℕ) - (j2 : ℕ)) := dvd_pow_self p (by omega)
        exact hnd2 (hcancel ▸ dvd_mul_of_dvd_left hp_dvd_pow d1)
    have hj : j1 = j2 := Fin.ext hj_eq
    subst hj
    have hd : d1 = d2 := mul_left_cancel₀ (pow_ne_zero (j1 : ℕ) hp_monic.ne_zero) heq
    exact Prod.ext rfl hd
  rw [← himg, Finset.sum_image hinj]
  have hmul :
      (∑ x ∈ S, UniqueFactorizationMonoid.moebius (φ x)) =
        ∑ x ∈ S, UniqueFactorizationMonoid.moebius (p ^ (x.1 : ℕ)) *
          UniqueFactorizationMonoid.moebius x.2 := by
    apply Finset.sum_congr rfl
    rintro ⟨j, d'⟩ hx
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors hg_monic.ne_zero] at hx
    have hnd' : ¬ p ∣ d' := fun h => hng (dvd_trans h hx.2)
    exact (isRelPrime_prime_pow_of_not_dvd hp_irr hnd' (j : ℕ)).moebius_mul
  rw [hmul, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_moebius_prime_pow hp_irr he, zero_mul]

private lemma sum_double_filter {n : ℕ} (hn : 1 ≤ n) (P : Polynomial F → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.range (n + 1),
      ∑ d ∈ monicFinset k,
        ∑ g ∈ (monicFinset (n - k)).filter (fun g => P (d * g)),
          UniqueFactorizationMonoid.moebius d) = 0 := by
  have hzero :
      (∑ f ∈ (monicFinset n (F := F)).filter P,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [Finset.mem_filter, mem_monicFinset] at hf
    exact sum_moebius_monicDivisors hf.1.1 (hf.1.2.symm ▸ hn)
  rw [← hzero]
  let T1 : Finset (Σ k : ℕ, (Σ d : Polynomial F, Polynomial F)) :=
    (Finset.range (n + 1)).sigma (fun k =>
      (monicFinset k).sigma (fun d => (monicFinset (n - k)).filter (fun g => P (d * g))))
  let T2 : Finset (Σ f : Polynomial F, Polynomial F) :=
    ((monicFinset n (F := F)).filter P).sigma (fun f => monicDivisors f)
  have hL :
      (∑ k ∈ Finset.range (n + 1),
        ∑ d ∈ monicFinset k,
          ∑ g ∈ (monicFinset (n - k)).filter (fun g => P (d * g)),
            UniqueFactorizationMonoid.moebius d) =
        ∑ x ∈ T1, UniqueFactorizationMonoid.moebius x.2.1 := by
    simp only [T1, Finset.sum_sigma']
  have hR :
      (∑ f ∈ (monicFinset n (F := F)).filter P,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) =
        ∑ y ∈ T2, UniqueFactorizationMonoid.moebius y.2 := by
    simp only [T2, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 * x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨d, g⟩⟩ hx
    simp only [T1, T2, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hx ⊢
    rcases hx with ⟨hk, ⟨hdm, hdd⟩, ⟨hgm, hgd⟩, hP⟩
    have hmulm : (d * g).Monic := hdm.mul hgm
    have hmuld : (d * g).natDegree = n := by
      rw [Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero, hdd, hgd]
      omega
    refine ⟨⟨⟨hmulm, hmuld⟩, hP⟩, ?_⟩
    rw [mem_monicDivisors hmulm.ne_zero]
    exact ⟨hdm, dvd_mul_right d g⟩
  · rintro ⟨k1, ⟨d1, g1⟩⟩ h1 ⟨k2, ⟨d2, g2⟩⟩ h2 heq
    simp only [T1, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at h1 h2
    have hd : d1 = d2 := congrArg Sigma.snd heq
    have hmul : d1 * g1 = d2 * g2 := congrArg Sigma.fst heq
    subst hd
    have hg : g1 = g2 := mul_left_cancel₀ h1.2.1.1.ne_zero hmul
    subst hg
    have hk : k1 = k2 := by rw [← h1.2.1.2, h2.2.1.2]
    subst hk
    rfl
  · rintro ⟨f, d⟩ hy
    simp only [T2, Finset.mem_sigma, Finset.mem_filter, mem_monicFinset] at hy
    rcases hy with ⟨⟨⟨hfm, hfd⟩, hPf⟩, hdmem⟩
    rw [mem_monicDivisors hfm.ne_zero] at hdmem
    rcases hdmem with ⟨hdm, g, hfg⟩
    have hgm : g.Monic := monic_of_mul_monic_left (hfg ▸ hfm) hdm
    have hdeg_sum : d.natDegree + g.natDegree = n := by
      rw [← hfd, hfg, Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero]
    refine ⟨⟨d.natDegree, ⟨d, g⟩⟩, ?_, ?_⟩
    · simp only [T1, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
      refine ⟨by omega, ⟨hdm, trivial⟩, ⟨hgm, by omega⟩, hfg ▸ hPf⟩
    · exact Sigma.ext hfg.symm (heq_of_eq rfl)
  · intro x _; rfl

end PolynomialMobius

section MainAssembly

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

private noncomputable def evalCount (α : F) (n : ℕ) (a b : Fin 4) : ℤ :=
  (((monicFinset n (F := F)).filter (fun f => f.eval 0 = toF α a ∧ f.eval α = toF α b)).card : ℤ)

private noncomputable def mobSum (α : F) (n : ℕ) (a b : Fin 4) : ℤ :=
  ∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = toF α a ∧ f.eval α = toF α b),
    UniqueFactorizationMonoid.moebius f

private lemma evalCount_eq_M4 (hcard : Fintype.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0)
    (n : ℕ) (a b : Fin 4) :
    evalCount α n a b = M4 n a b := by
  unfold evalCount M4
  rcases n with _ | _ | k
  · rw [card_monicFinset_eval_two_zero]
    have h1 : toF α a = 1 ↔ a = 1 := by
      have hi := toF_injective hα
      exact ⟨fun h => hi (by simpa [toF] using h), fun h => by subst h; rfl⟩
    have h2 : toF α b = 1 ↔ b = 1 := by
      have hi := toF_injective hα
      exact ⟨fun h => hi (by simpa [toF] using h), fun h => by subst h; rfl⟩
    simp only [↓reduceIte, h1, h2]
    split_ifs <;> rfl
  · rw [card_monicFinset_eval_two_one]
    have h1 : toF α b = α + toF α a ↔ b = add4 2 a := by
      have hi := toF_injective hα
      have ha : α + toF α a = toF α (add4 2 a) := (toF_add hα 2 a).symm
      rw [ha]
      exact ⟨fun h => hi h, fun h => by rw [h]⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, h1]
    split_ifs <;> rfl
  · rw [card_monicFinset_eval_two_ge (by omega) (alpha_ne_zero hα), hcard]
    simp

private lemma mobSum_zero {α : F} (hα : α ^ 2 + α + 1 = 0) (u v : Fin 4) :
    mobSum α 0 u v = if u = 1 ∧ v = 1 then 1 else 0 := by
  unfold mobSum
  rw [monicFinset_zero]
  have h1 : toF α u = 1 ↔ u = 1 := by
    have hi := toF_injective hα
    exact ⟨fun h => hi (by simpa [toF] using h), fun h => by subst h; rfl⟩
  have h2 : toF α v = 1 ↔ v = 1 := by
    have hi := toF_injective hα
    exact ⟨fun h => hi (by simpa [toF] using h), fun h => by subst h; rfl⟩
  by_cases h : u = 1 ∧ v = 1
  · rcases h with ⟨rfl, rfl⟩
    simp [toF, Finset.filter_singleton, UniqueFactorizationMonoid.moebius_one]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f hf
    rw [Finset.mem_filter, Finset.mem_singleton] at hf
    rcases hf with ⟨rfl, hu, hv⟩
    simp only [Polynomial.eval_one] at hu hv
    exact False.elim (h ⟨h1.mp hu.symm, h2.mp hv.symm⟩)

private lemma mobSum_conv_zero (hcard : Fintype.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0)
    {n : ℕ} (hn : 1 ≤ n) (u v : Fin 4) :
    (∑ k ∈ Finset.range (n + 1), convTerm (mobSum α k) (M4 (n - k)) u v) = 0 := by
  have hdf := sum_double_filter (F := F) hn (fun f => f.eval 0 = toF α u ∧ f.eval α = toF α v)
  rw [← hdf]
  refine Finset.sum_congr rfl fun k _ => ?_
  let e := equivF hcard hα
  have hpart_d : ∀ (G : Polynomial F → ℤ),
      (∑ d ∈ monicFinset k (F := F), G d) =
        ∑ a1 : Fin 4, ∑ b1 : Fin 4,
          ∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 = toF α a1 ∧ d.eval α = toF α b1),
            G d := by
    intro G
    rw [← Finset.sum_product']
    symm
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun d => (e.symm (d.eval 0), e.symm (d.eval α)))
      (fun _ _ => Finset.mem_univ _) _).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun ab _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Prod.ext_iff, Equiv.symm_apply_eq]
    rfl
  have hpart_g : ∀ (d : Polynomial F),
      (∑ g ∈ (monicFinset (n - k) (F := F)).filter
          (fun g => (d * g).eval 0 = toF α u ∧ (d * g).eval α = toF α v),
          UniqueFactorizationMonoid.moebius d) =
        ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          ∑ g ∈ ((monicFinset (n - k) (F := F)).filter
              (fun g => g.eval 0 = toF α a2 ∧ g.eval α = toF α b2)).filter
              (fun g => (d * g).eval 0 = toF α u ∧ (d * g).eval α = toF α v),
            UniqueFactorizationMonoid.moebius d := by
    intro d
    rw [← Finset.sum_product']
    symm
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun g => (e.symm (g.eval 0), e.symm (g.eval α)))
      (fun _ _ => Finset.mem_univ _) _).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun ab _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext g
    simp only [Finset.mem_filter, Prod.ext_iff, Equiv.symm_apply_eq]
    tauto
  rw [hpart_d, convTerm_eq_finset]
  conv_rhs =>
    arg 2; ext a1
    arg 2; ext b1
    rw [Finset.sum_congr rfl fun d _ => hpart_g d]
  have hswap :
      (∑ a1 : Fin 4, ∑ b1 : Fin 4,
        ∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 = toF α a1 ∧ d.eval α = toF α b1),
          ∑ a2 : Fin 4, ∑ b2 : Fin 4,
            ∑ g ∈ ((monicFinset (n - k) (F := F)).filter
                (fun g => g.eval 0 = toF α a2 ∧ g.eval α = toF α b2)).filter
                (fun g => (d * g).eval 0 = toF α u ∧ (d * g).eval α = toF α v),
              UniqueFactorizationMonoid.moebius d) =
      ∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
        ∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 = toF α a1 ∧ d.eval α = toF α b1),
          ∑ g ∈ ((monicFinset (n - k) (F := F)).filter
              (fun g => g.eval 0 = toF α a2 ∧ g.eval α = toF α b2)).filter
              (fun g => (d * g).eval 0 = toF α u ∧ (d * g).eval α = toF α v),
            UniqueFactorizationMonoid.moebius d := by
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
  rw [hswap]
  trans (∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
    if mul4 a1 a2 = u ∧ mul4 b1 b2 = v then mobSum α k a1 b1 * M4 (n - k) a2 b2 else 0)
  · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
    have hi := toF_injective hα
    by_cases hcond : mul4 a1 a2 = u ∧ mul4 b1 b2 = v
    · rw [if_pos hcond, ← evalCount_eq_M4 hcard hα (n - k) a2 b2]
      unfold mobSum evalCount
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter] at hd
      have hfilt :
          ((monicFinset (n - k) (F := F)).filter
              (fun g => g.eval 0 = toF α a2 ∧ g.eval α = toF α b2)).filter
              (fun g => (d * g).eval 0 = toF α u ∧ (d * g).eval α = toF α v) =
            (monicFinset (n - k) (F := F)).filter
              (fun g => g.eval 0 = toF α a2 ∧ g.eval α = toF α b2) := by
        rw [Finset.filter_eq_self]
        intro g hg
        rw [Finset.mem_filter] at hg
        rw [Polynomial.eval_mul, Polynomial.eval_mul, hd.2.1, hd.2.2, hg.2.1, hg.2.2,
          ← toF_mul hα, ← toF_mul hα, hcond.1, hcond.2]
        exact ⟨rfl, rfl⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_filter] at hd
      apply Finset.sum_eq_zero
      intro g hg
      rw [Finset.mem_filter, Finset.mem_filter] at hg
      have h0 : toF α (mul4 a1 a2) = toF α u := by
        rw [toF_mul hα, ← hd.2.1, ← hg.1.2.1, ← Polynomial.eval_mul, hg.2.1]
      have ha : toF α (mul4 b1 b2) = toF α v := by
        rw [toF_mul hα, ← hd.2.2, ← hg.1.2.2, ← Polynomial.eval_mul, hg.2.2]
      exact False.elim (hcond ⟨hi h0, hi ha⟩)

private lemma nine_mul_mobSum_eq (hcard : Fintype.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0) :
    ∀ n : ℕ, ∀ u v : Fin 4, 9 * mobSum α n u v = Atilde9 n u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v
    rcases n with _ | m
    · rw [mobSum_zero hα]
      simp only [Atilde9, ↓reduceIte]
      split_ifs <;> norm_num
    · have hmob := mobSum_conv_zero hcard hα (n := m + 1) (by omega) u v
      have hC9 := C9_eq_delta (m + 1) u v
      simp only [Nat.succ_ne_zero, false_and, ↓reduceIte] at hC9
      unfold C9 at hC9
      rw [Finset.sum_range_succ, Nat.sub_self, convTerm_M4_zero] at hmob hC9
      have h9mob :
          (∑ k ∈ Finset.range (m + 1), convTerm (fun a b => 9 * mobSum α k a b) (M4 (m + 1 - k)) u v) +
            9 * mobSum α (m + 1) u v = 0 := by
        have hmul : (∑ k ∈ Finset.range (m + 1),
            convTerm (fun a b => 9 * mobSum α k a b) (M4 (m + 1 - k)) u v) =
            9 * ∑ k ∈ Finset.range (m + 1), convTerm (mobSum α k) (M4 (m + 1 - k)) u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcm : (fun a b => 9 * mobSum α k a b) = (fun a b => mobSum α k a b * 9) := by
            funext a b; ring
          rw [hcm, convTerm_mul_left, mul_comm]
        rw [hmul]
        linarith
      have hsame :
          (∑ k ∈ Finset.range (m + 1), convTerm (fun a b => 9 * mobSum α k a b) (M4 (m + 1 - k)) u v) =
            ∑ k ∈ Finset.range (m + 1), convTerm (Atilde9 k) (M4 (m + 1 - k)) u v := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < m + 1 := Finset.mem_range.mp hk
        have hfun : (fun a b => 9 * mobSum α k a b) = Atilde9 k := by
          funext a b
          exact ih k hklt a b
        rw [hfun]
      rw [hsame] at h9mob
      linarith

private lemma liouville_sum_eq_conv (hcard : Fintype.card F = 4) {α : F} (hα : α ^ 2 + α + 1 = 0)
    (n : ℕ) :
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    let lam : Polynomial F → ℤ := fun Q =>
      ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ Q)
            (Classical.decPred _) Finset.univ,
          μ (Q / (polyOf m c) ^ 2)
    let ψ : F → ℤ := fun x => if x + x ^ 2 = 0 then 1 else -1
    (∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval 0) * ψ ((polyOf n c).eval α)) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          mobSum α (n - 2 * m) a1 b1 * M4 m a2 b2 *
            psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2)) := by
  classical
  intro μ lam ψ
  have h1 :
      (∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval 0) * ψ ((polyOf n c).eval α)) =
        ∑ f ∈ monicFinset n (F := F),
          (∑ m ∈ Finset.range (n / 2 + 1),
            ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ f),
              μ (f / d ^ 2) * ψ (f.eval 0) * ψ (f.eval α)) := by
    rw [monicFinset, Finset.sum_image (fun x _ y _ h => polyOf_injective n h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [lam]
    rw [polyOf_natDegree, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    have himg : ((Finset.univ : Finset (Fin m → F)).filter
        (fun d => (polyOf m d) ^ 2 ∣ polyOf n c)).image (polyOf m) =
        (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ polyOf n c) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, rfl⟩, hv⟩
      · rintro ⟨⟨v, rfl⟩, hv⟩; exact ⟨v, hv, rfl⟩
    rw [← himg, Finset.sum_image (fun x _ y _ h => polyOf_injective m h)]
  rw [h1]
  have h2 :
      (∑ f ∈ monicFinset n (F := F),
        ∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ f),
            μ (f / d ^ 2) * ψ (f.eval 0) * ψ (f.eval α)) =
        ∑ m ∈ Finset.range (n / 2 + 1),
          ∑ q ∈ monicFinset (n - 2 * m) (F := F),
            ∑ d ∈ monicFinset m (F := F),
              μ q * ψ (q.eval 0 * (d.eval 0) ^ 2) * ψ (q.eval α * (d.eval α) ^ 2) := by
    let T1 : Finset (Σ f : Polynomial F, Σ m : ℕ, Polynomial F) :=
      (monicFinset n (F := F)).sigma (fun f =>
        (Finset.range (n / 2 + 1)).sigma (fun m =>
          (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ f)))
    let T2 : Finset (Σ m : ℕ, Σ q : Polynomial F, Polynomial F) :=
      (Finset.range (n / 2 + 1)).sigma (fun m =>
        (monicFinset (n - 2 * m) (F := F)).sigma (fun _ => monicFinset m (F := F)))
    have hL :
        (∑ f ∈ monicFinset n (F := F),
          ∑ m ∈ Finset.range (n / 2 + 1),
            ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ f),
              μ (f / d ^ 2) * ψ (f.eval 0) * ψ (f.eval α)) =
          ∑ x ∈ T1, μ (x.1 / x.2.2 ^ 2) * ψ (x.1.eval 0) * ψ (x.1.eval α) := by
      simp only [T1, Finset.sum_sigma']
    have hR :
        (∑ m ∈ Finset.range (n / 2 + 1),
          ∑ q ∈ monicFinset (n - 2 * m) (F := F),
            ∑ d ∈ monicFinset m (F := F),
              μ q * ψ (q.eval 0 * (d.eval 0) ^ 2) * ψ (q.eval α * (d.eval α) ^ 2)) =
          ∑ y ∈ T2, μ y.2.1 * ψ (y.2.1.eval 0 * (y.2.2.eval 0) ^ 2) *
            ψ (y.2.1.eval α * (y.2.2.eval α) ^ 2) := by
      simp only [T2, Finset.sum_sigma']
    rw [hL, hR]
    symm
    refine Finset.sum_bij (fun y _ => ⟨y.2.1 * y.2.2 ^ 2, ⟨y.1, y.2.2⟩⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, ⟨q, d⟩⟩ hy
      simp only [T1, T2, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hy ⊢
      rcases hy with ⟨hm, ⟨hqm, hqd⟩, ⟨hdm, hdd⟩⟩
      have hd2m : (d ^ 2).Monic := hdm.pow 2
      have hmulm : (q * d ^ 2).Monic := hqm.mul hd2m
      have hmuld : (q * d ^ 2).natDegree = n := by
        rw [Polynomial.natDegree_mul hqm.ne_zero hd2m.ne_zero, Polynomial.natDegree_pow, hqd, hdd]
        omega
      exact ⟨⟨hmulm, hmuld⟩, hm, ⟨hdm, hdd⟩, dvd_mul_left (d ^ 2) q⟩
    · rintro ⟨m1, ⟨q1, d1⟩⟩ h1 ⟨m2, ⟨q2, d2⟩⟩ h2 heq
      simp only [T2, Finset.mem_sigma, Finset.mem_range, mem_monicFinset] at h1 h2
      have hfst : q1 * d1 ^ 2 = q2 * d2 ^ 2 := congrArg Sigma.fst heq
      have hsnd : (⟨m1, d1⟩ : Σ _ : ℕ, Polynomial F) = ⟨m2, d2⟩ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hm : m1 = m2 := congrArg Sigma.fst hsnd
      subst hm
      have hd : d1 = d2 := eq_of_heq (Sigma.mk.inj_iff.mp hsnd).2
      subst hd
      have hq : q1 = q2 := mul_right_cancel₀ (pow_ne_zero 2 h1.2.2.1.ne_zero) hfst
      subst hq
      rfl
    · rintro ⟨f, ⟨m, d⟩⟩ hx
      simp only [T1, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hx
      rcases hx with ⟨⟨hfm, hfd⟩, hm, ⟨hdm, hdd⟩, ⟨q, hfq⟩⟩
      have hd2m : (d ^ 2).Monic := hdm.pow 2
      have hqm : q.Monic := monic_of_mul_monic_left (hfq ▸ hfm) hd2m
      have hqd : q.natDegree = n - 2 * m := by
        have hd := congrArg Polynomial.natDegree hfq
        rw [hfd, Polynomial.natDegree_mul hd2m.ne_zero hqm.ne_zero, Polynomial.natDegree_pow, hdd] at hd
        omega
      refine ⟨⟨m, ⟨q, d⟩⟩, ?_, ?_⟩
      · simp only [T2, Finset.mem_sigma, Finset.mem_range, mem_monicFinset]
        exact ⟨hm, ⟨hqm, hqd⟩, ⟨hdm, hdd⟩⟩
      · have hcomm : q * d ^ 2 = f := by rw [mul_comm, ← hfq]
        exact Sigma.ext hcomm (heq_of_eq rfl)
    · rintro ⟨m, ⟨q, d⟩⟩ hy
      simp only [T2, Finset.mem_sigma, Finset.mem_range, mem_monicFinset] at hy
      have hd2ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hy.2.2.1.ne_zero
      have hdiv : q * d ^ 2 / d ^ 2 = q := by
        rw [mul_comm, mul_div_cancel_left₀ q hd2ne]
      rw [hdiv, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
  rw [h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  let e := equivF hcard hα
  have hpart_q : ∀ (G : Polynomial F → ℤ),
      (∑ q ∈ monicFinset (n - 2 * m) (F := F), G q) =
        ∑ a1 : Fin 4, ∑ b1 : Fin 4,
          ∑ q ∈ (monicFinset (n - 2 * m) (F := F)).filter
              (fun q => q.eval 0 = toF α a1 ∧ q.eval α = toF α b1), G q := by
    intro G
    rw [← Finset.sum_product']
    symm
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun q => (e.symm (q.eval 0), e.symm (q.eval α)))
      (fun _ _ => Finset.mem_univ _) _).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun ab _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Prod.ext_iff, Equiv.symm_apply_eq]
    rfl
  have hpart_d : ∀ (G : Polynomial F → ℤ),
      (∑ d ∈ monicFinset m (F := F), G d) =
        ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          ∑ d ∈ (monicFinset m (F := F)).filter
              (fun d => d.eval 0 = toF α a2 ∧ d.eval α = toF α b2), G d := by
    intro G
    rw [← Finset.sum_product']
    symm
    refine (Finset.sum_fiberwise_of_maps_to
      (g := fun d => (e.symm (d.eval 0), e.symm (d.eval α)))
      (fun _ _ => Finset.mem_univ _) _).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun ab _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Prod.ext_iff, Equiv.symm_apply_eq]
    rfl
  rw [hpart_q]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
  trans (∑ q ∈ (monicFinset (n - 2 * m) (F := F)).filter
      (fun q => q.eval 0 = toF α a1 ∧ q.eval α = toF α b1),
      ∑ a2 : Fin 4, ∑ b2 : Fin 4,
        ∑ d ∈ (monicFinset m (F := F)).filter
          (fun d => d.eval 0 = toF α a2 ∧ d.eval α = toF α b2),
          μ q * ψ (q.eval 0 * (d.eval 0) ^ 2) * ψ (q.eval α * (d.eval α) ^ 2))
  · exact Finset.sum_congr rfl fun q _ => hpart_d _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [← evalCount_eq_M4 hcard hα m a2 b2]
    unfold mobSum evalCount
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter] at hq
    have hinner :
        (∑ d ∈ (monicFinset m (F := F)).filter
            (fun d => d.eval 0 = toF α a2 ∧ d.eval α = toF α b2),
            μ q * ψ (q.eval 0 * (d.eval 0) ^ 2) * ψ (q.eval α * (d.eval α) ^ 2)) =
          ∑ _d ∈ (monicFinset m (F := F)).filter
            (fun d => d.eval 0 = toF α a2 ∧ d.eval α = toF α b2),
            μ q * psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter] at hd
      rw [hq.2.1, hq.2.2, hd.2.1, hd.2.2, sq, sq, ← toF_mul hα, ← toF_mul hα,
        ← toF_mul hα, ← toF_mul hα]
      dsimp only [ψ]
      rw [psi_toF hα, psi_toF hα]
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
    dsimp only [μ]
    ring

private lemma nine_mul_m0 (n : ℕ) :
    (∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
      Atilde9 n a1 b1 * M4 0 a2 b2 *
        psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2))) = S0_9 n := by
  rw [S0_9_eq_finset]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_eq_single (1 : Fin 4)]
  · rw [Finset.sum_eq_single (1 : Fin 4)]
    · have hm1 : ∀ x : Fin 4, mul4 x (mul4 1 1) = x := by decide
      simp only [M4, ↓reduceIte, hm1, and_self, mul_one]
    · intro b2 _ hb2
      simp [M4, hb2]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro a2 _ ha2
    apply Finset.sum_eq_zero; intro b2 _
    simp [M4, ha2]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma nine_mul_m1 (k : ℕ) :
    (∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
      Atilde9 k a1 b1 * M4 1 a2 b2 *
        psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2))) = S1_9 k := by
  have hinner : ∀ a1 b1 : Fin 4,
      (∑ a2 : Fin 4, ∑ b2 : Fin 4,
        Atilde9 k a1 b1 * M4 1 a2 b2 *
          psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2))) =
        Atilde9 k a1 b1 *
          (∑ c : Fin 4, psi4 (mul4 a1 (mul4 c c)) * psi4 (mul4 b1 (mul4 (add4 2 c) (add4 2 c)))) := by
    intro a1 b1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_eq_single (add4 2 a2)]
    · simp only [M4, Nat.one_ne_zero, ↓reduceIte]; ring
    · intro b2 _ hb2
      simp only [M4, Nat.one_ne_zero, ↓reduceIte, hb2]; ring
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hinner, sum_psi4_shift_sq]
  unfold S1_9
  simp only [Fin.sum_univ_four]
  norm_num
  ring

private lemma nine_mul_mge2 {k m : ℕ} (hm : 2 ≤ m) :
    (∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
      Atilde9 k a1 b1 * M4 m a2 b2 *
        psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2))) =
      (4 : ℤ) ^ m * Atilde9 k 0 0 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hM : ∀ a2 b2 : Fin 4, M4 m a2 b2 = (4 : ℤ) ^ (m - 2) := by
    intro a2 b2
    simp [M4, hm0, hm1]
  have hfactor : ∀ a1 b1 : Fin 4,
      (∑ a2 : Fin 4, ∑ b2 : Fin 4,
        Atilde9 k a1 b1 * M4 m a2 b2 *
          psi4 (mul4 a1 (mul4 a2 a2)) * psi4 (mul4 b1 (mul4 b2 b2))) =
        Atilde9 k a1 b1 * (4 : ℤ) ^ (m - 2) *
          (∑ a2 : Fin 4, psi4 (mul4 a1 (mul4 a2 a2))) *
          (∑ b2 : Fin 4, psi4 (mul4 b1 (mul4 b2 b2))) := by
    intro a1 b1
    have h1 :
        Atilde9 k a1 b1 * (4 : ℤ) ^ (m - 2) *
            (∑ a2 : Fin 4, psi4 (mul4 a1 (mul4 a2 a2))) *
            (∑ b2 : Fin 4, psi4 (mul4 b1 (mul4 b2 b2))) =
          ∑ a2 : Fin 4, (Atilde9 k a1 b1 * (4 : ℤ) ^ (m - 2) * psi4 (mul4 a1 (mul4 a2 a2))) *
            (∑ b2 : Fin 4, psi4 (mul4 b1 (mul4 b2 b2))) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [hM]
  simp_rw [hfactor, sum_psi4_sq_mul]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [↓reduceIte]
      have hpow : (4 : ℤ) ^ m = (4 : ℤ) ^ (m - 2) * 4 * 4 := by
        have he : (4 : ℤ) ^ m = (4 : ℤ) ^ ((m - 2) + 2) := by congr 1; omega
        rw [he, pow_add]; ring
      rw [hpow]; ring
    · intro b1 _ hb1; simp [hb1]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro a1 _ ha1
    apply Finset.sum_eq_zero; intro b1 _
    simp [ha1]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end MainAssembly

end F4tTwoPointLiouvilleLawAux

theorem Conjectures.TwinPrimes.F4tTwoPointLiouvilleLaw : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2],
  Fintype.card F = 4 →
  ∀ (α : F), α ^ 2 + α + 1 = 0 →
  ∀ (n : ℕ), 2 ≤ n →
  let polyOf : ∀ m : ℕ, (Fin m → F) → Polynomial F := fun m c =>
    Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  let lam : Polynomial F → ℤ := fun Q =>
    ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
      ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ Q)
          (Classical.decPred _) Finset.univ,
        μ (Q / (polyOf m c) ^ 2)
  let ψ : F → ℤ := fun x => if x + x ^ 2 = 0 then 1 else -1
  (∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval 0) * ψ ((polyOf n c).eval α))
    = (2 : ℤ) ^ n * (if n % 6 = 0 then 1 else if n % 6 = 1 then 0 else if n % 6 = 2 then -1
       else if n % 6 = 3 then -2 else if n % 6 = 4 then -1 else 0)) := by
  intro F _ _ _ _ hcard α hα n hn
  dsimp only
  have hconv := F4tTwoPointLiouvilleLawAux.liouville_sum_eq_conv hcard hα n
  dsimp only at hconv
  change (∑ c : Fin n → F,
    (∑ m ∈ Finset.range ((F4tTwoPointLiouvilleLawAux.polyOf n c).natDegree / 2 + 1),
      ∑ d ∈ @Finset.filter (Fin m → F)
          (fun d : Fin m → F => (F4tTwoPointLiouvilleLawAux.polyOf m d) ^ 2 ∣
            F4tTwoPointLiouvilleLawAux.polyOf n c)
          (Classical.decPred _) Finset.univ,
        @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
          (F4tTwoPointLiouvilleLawAux.polyOf n c / (F4tTwoPointLiouvilleLawAux.polyOf m d) ^ 2)) *
    (if (F4tTwoPointLiouvilleLawAux.polyOf n c).eval 0 +
        ((F4tTwoPointLiouvilleLawAux.polyOf n c).eval 0) ^ 2 = 0 then (1 : ℤ) else -1) *
    (if (F4tTwoPointLiouvilleLawAux.polyOf n c).eval α +
        ((F4tTwoPointLiouvilleLawAux.polyOf n c).eval α) ^ 2 = 0 then (1 : ℤ) else -1)) = _
  rw [hconv]
  have hpTab_eq :
      F4tTwoPointLiouvilleLawAux.pTab (F4tTwoPointLiouvilleLawAux.mod6 n) =
        (if n % 6 = 0 then 1 else if n % 6 = 1 then 0 else if n % 6 = 2 then -1
         else if n % 6 = 3 then -2 else if n % 6 = 4 then -1 else 0) := by
    have hlt : n % 6 < 6 := Nat.mod_lt n (by decide)
    generalize hr : n % 6 = r at hlt ⊢
    have hmod : F4tTwoPointLiouvilleLawAux.mod6 n = ⟨r, hlt⟩ := by
      ext; exact hr
    rw [hmod]
    interval_cases r <;> rfl
  rw [← hpTab_eq]
  apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by decide)
  rw [Finset.mul_sum]
  have h9sub :
      (∑ m ∈ Finset.range (n / 2 + 1),
        9 * ∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          F4tTwoPointLiouvilleLawAux.mobSum α (n - 2 * m) a1 b1 *
            F4tTwoPointLiouvilleLawAux.M4 m a2 b2 *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 a1 (F4tTwoPointLiouvilleLawAux.mul4 a2 a2)) *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 b1 (F4tTwoPointLiouvilleLawAux.mul4 b2 b2))) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          F4tTwoPointLiouvilleLawAux.Atilde9 (n - 2 * m) a1 b1 *
            F4tTwoPointLiouvilleLawAux.M4 m a2 b2 *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 a1 (F4tTwoPointLiouvilleLawAux.mul4 a2 a2)) *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 b1 (F4tTwoPointLiouvilleLawAux.mul4 b2 b2)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
    have h9 := F4tTwoPointLiouvilleLawAux.nine_mul_mobSum_eq hcard hα (n - 2 * m) a1 b1
    linear_combination h9 *
      (F4tTwoPointLiouvilleLawAux.M4 m a2 b2 *
        F4tTwoPointLiouvilleLawAux.psi4
          (F4tTwoPointLiouvilleLawAux.mul4 a1 (F4tTwoPointLiouvilleLawAux.mul4 a2 a2)) *
        F4tTwoPointLiouvilleLawAux.psi4
          (F4tTwoPointLiouvilleLawAux.mul4 b1 (F4tTwoPointLiouvilleLawAux.mul4 b2 b2)))
  rw [h9sub]
  have hsplit :
      Finset.range (n / 2 + 1) = insert 0 (insert 1 (Finset.Icc 2 (n / 2))) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
  rw [F4tTwoPointLiouvilleLawAux.nine_mul_m0, F4tTwoPointLiouvilleLawAux.nine_mul_m1]
  have htail :
      (∑ m ∈ Finset.Icc 2 (n / 2),
        ∑ a1 : Fin 4, ∑ b1 : Fin 4, ∑ a2 : Fin 4, ∑ b2 : Fin 4,
          F4tTwoPointLiouvilleLawAux.Atilde9 (n - 2 * m) a1 b1 *
            F4tTwoPointLiouvilleLawAux.M4 m a2 b2 *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 a1 (F4tTwoPointLiouvilleLawAux.mul4 a2 a2)) *
            F4tTwoPointLiouvilleLawAux.psi4
              (F4tTwoPointLiouvilleLawAux.mul4 b1 (F4tTwoPointLiouvilleLawAux.mul4 b2 b2))) =
        F4tTwoPointLiouvilleLawAux.T9 n := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    exact F4tTwoPointLiouvilleLawAux.nine_mul_mge2 hm2
  rw [htail, ← add_assoc]
  exact F4tTwoPointLiouvilleLawAux.B9_formula hn

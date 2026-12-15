import Conjectures.FiveFlow.EightCycleFarkasCertificate.WeightTable

namespace Conjectures.FiveFlow.EightCycleFarkasCertificateAux

open Finset

abbrev K : Type := ZMod 5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def IsPart2 (P : Finset (Finset (Fin 8))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i : Fin 8, ∃ B ∈ P, i ∈ B)

def PartInd (P : Finset (Finset (Fin 8))) (a : Fin 8 → K) : ℤ :=
  if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)

def NZ0 (a : Fin 8 → K) : Prop :=
  (∀ i : Fin 8, a i ≠ (0 : K)) ∧ (∑ i : Fin 8, a i) = (0 : K)

def PrefixCard (a : Fin 8 → K) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).image
    (fun i : Fin 8 => ∑ j : Fin 8, if j.val < i.val then a j else (0 : K))).card

def valOf4 (c : Fin 4) : K := ((c.val + 1 : ℕ) : K)

def to4 (x : K) : Fin 4 := ⟨(x.val - 1) % 4, Nat.mod_lt _ (by decide)⟩

lemma valOf4_ne_zero (c : Fin 4) : valOf4 c ≠ (0 : K) := by
  fin_cases c <;> decide

lemma valOf4_to4 {x : K} (hx : x ≠ (0 : K)) : valOf4 (to4 x) = x := by
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · rfl
  · rfl
  · rfl

lemma to4_valOf4 (c : Fin 4) : to4 (valOf4 c) = c := by
  fin_cases c <;> rfl

def y (a : Fin 8 → K) : ℤ :=
  let u := (a 0)⁻¹
  wTable (to4 (u * a 1)) (to4 (u * a 2)) (to4 (u * a 3))
    (to4 (u * a 4)) (to4 (u * a 5)) (to4 (u * a 6))

def valid6 (c1 c2 c3 c4 c5 c6 : Fin 4) : Bool :=
  (1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
    (c4.val + 1) + (c5.val + 1) + (c6.val + 1)) % 5 != 0

def rayOf6 (c1 c2 c3 c4 c5 c6 : Fin 4) : Fin 8 → K
  | 0 => 1
  | 1 => valOf4 c1
  | 2 => valOf4 c2
  | 3 => valOf4 c3
  | 4 => valOf4 c4
  | 5 => valOf4 c5
  | 6 => valOf4 c6
  | 7 => -(1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5 + valOf4 c6)

lemma y_rayOf6 (c1 c2 c3 c4 c5 c6 : Fin 4) :
    y (rayOf6 c1 c2 c3 c4 c5 c6) = wTable c1 c2 c3 c4 c5 c6 := by
  have h0 : rayOf6 c1 c2 c3 c4 c5 c6 0 = 1 := rfl
  simp only [y, h0, inv_one, one_mul]
  change wTable (to4 (valOf4 c1)) (to4 (valOf4 c2)) (to4 (valOf4 c3))
    (to4 (valOf4 c4)) (to4 (valOf4 c5)) (to4 (valOf4 c6)) = wTable c1 c2 c3 c4 c5 c6
  simp only [to4_valOf4]

lemma rayOf6_nz0 {c1 c2 c3 c4 c5 c6 : Fin 4}
    (hv : valid6 c1 c2 c3 c4 c5 c6 = true) :
    NZ0 (rayOf6 c1 c2 c3 c4 c5 c6) := by
  have hsum : (∑ i : Fin 8, rayOf6 c1 c2 c3 c4 c5 c6 i) = 0 := by
    rw [Fin.sum_univ_eight]
    dsimp [rayOf6]
    ring
  refine ⟨fun i => ?_, hsum⟩
  fin_cases i
  · exact one_ne_zero
  · exact valOf4_ne_zero c1
  · exact valOf4_ne_zero c2
  · exact valOf4_ne_zero c3
  · exact valOf4_ne_zero c4
  · exact valOf4_ne_zero c5
  · exact valOf4_ne_zero c6
  · dsimp [rayOf6]
    intro hneg
    have h0 : (1 : K) + valOf4 c1 + valOf4 c2 + valOf4 c3 +
        valOf4 c4 + valOf4 c5 + valOf4 c6 = 0 := neg_eq_zero.mp hneg
    have hv' : (1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
        (c4.val + 1) + (c5.val + 1) + (c6.val + 1)) % 5 ≠ 0 := by
      simpa [valid6] using hv
    apply hv'
    have hz : ((1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
        (c4.val + 1) + (c5.val + 1) + (c6.val + 1) : ℕ) : K) = 0 := by
      push_cast
      simpa [valOf4] using h0
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact Nat.mod_eq_zero_of_dvd hz

lemma nz0_eq_scale_rayOf6 {a : Fin 8 → K} (ha : NZ0 a) :
    let u := (a 0)⁻¹
    let c1 := to4 (u * a 1)
    let c2 := to4 (u * a 2)
    let c3 := to4 (u * a 3)
    let c4 := to4 (u * a 4)
    let c5 := to4 (u * a 5)
    let c6 := to4 (u * a 6)
    valid6 c1 c2 c3 c4 c5 c6 = true ∧
    ∀ i : Fin 8, u * a i = rayOf6 c1 c2 c3 c4 c5 c6 i := by
  intro u c1 c2 c3 c4 c5 c6
  have ha0 : a 0 ≠ 0 := ha.1 0
  have hu : u ≠ 0 := inv_ne_zero ha0
  have hua : ∀ i : Fin 8, u * a i ≠ 0 := fun i => mul_ne_zero hu (ha.1 i)
  have hsum : (∑ i : Fin 8, u * a i) = 0 := by
    rw [← Finset.mul_sum, ha.2, mul_zero]
  have heq : ∀ i : Fin 8, u * a i = rayOf6 c1 c2 c3 c4 c5 c6 i := by
    intro i
    fin_cases i
    · exact inv_mul_cancel₀ ha0
    · exact (valOf4_to4 (hua 1)).symm
    · exact (valOf4_to4 (hua 2)).symm
    · exact (valOf4_to4 (hua 3)).symm
    · exact (valOf4_to4 (hua 4)).symm
    · exact (valOf4_to4 (hua 5)).symm
    · exact (valOf4_to4 (hua 6)).symm
    · rw [Fin.sum_univ_eight] at hsum
      have h0 : u * a 0 = 1 := inv_mul_cancel₀ ha0
      have h1 := valOf4_to4 (hua 1)
      have h2 := valOf4_to4 (hua 2)
      have h3 := valOf4_to4 (hua 3)
      have h4 := valOf4_to4 (hua 4)
      have h5 := valOf4_to4 (hua 5)
      have h6 := valOf4_to4 (hua 6)
      change u * a 7 = -(1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5 + valOf4 c6)
      rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, h0] at hsum
      exact eq_neg_of_add_eq_zero_right (by linear_combination hsum)
  refine ⟨?_, heq⟩
  have h7nz : rayOf6 c1 c2 c3 c4 c5 c6 7 ≠ 0 := by
    rw [← heq 7]
    exact hua 7
  change -(1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5 + valOf4 c6) ≠ 0 at h7nz
  rw [neg_ne_zero] at h7nz
  have hv' : ((1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
      (c4.val + 1) + (c5.val + 1) + (c6.val + 1) : ℕ) : K) ≠ 0 := by
    push_cast
    simpa [valOf4] using h7nz
  rw [valid6, bne_iff_ne, ne_eq]
  intro hd
  apply hv'
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hd

lemma y_scale {v : K} (hv : v ≠ 0) {a : Fin 8 → K} (_ha0 : a 0 ≠ 0) :
    y (fun i => v * a i) = y a := by
  have hinv : (v * a 0)⁻¹ = (a 0)⁻¹ * v⁻¹ := mul_inv_rev v (a 0)
  have hmul : ∀ i : Fin 8, (v * a 0)⁻¹ * (v * a i) = (a 0)⁻¹ * a i := by
    intro i
    rw [hinv]
    calc (a 0)⁻¹ * v⁻¹ * (v * a i) = (a 0)⁻¹ * (v⁻¹ * v) * a i := by ring
      _ = (a 0)⁻¹ * 1 * a i := by rw [inv_mul_cancel₀ hv]
      _ = (a 0)⁻¹ * a i := by ring
  simp only [y, hmul]

def rot1 : Equiv.Perm (Fin 8) where
  toFun i := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

def rev : Equiv.Perm (Fin 8) where
  toFun i := ⟨7 - i.val, by omega⟩
  invFun i := ⟨7 - i.val, by omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

def dihPerm (r : Bool) (s : Fin 8) : Equiv.Perm (Fin 8) :=
  (if r then rev else Equiv.refl (Fin 8)) * (rot1 ^ s.val)

private def invMod5 (r : Nat) : Nat :=
  match r % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | _ => 4

private def to4Nat (r : Nat) : Fin 4 :=
  ⟨(r % 5 - 1) % 4, Nat.mod_lt _ (by decide)⟩

private def wRot1 (c1 c2 c3 c4 c5 c6 : Fin 4) : ℤ :=
  let x1 := c1.val + 1
  let x2 := c2.val + 1
  let x3 := c3.val + 1
  let x4 := c4.val + 1
  let x5 := c5.val + 1
  let x6 := c6.val + 1
  let x7 := (5 - (1 + x1 + x2 + x3 + x4 + x5 + x6) % 5) % 5
  let u := invMod5 x1
  wTable (to4Nat (u * x2)) (to4Nat (u * x3)) (to4Nat (u * x4))
    (to4Nat (u * x5)) (to4Nat (u * x6)) (to4Nat (u * x7))

private def wRev (c1 c2 c3 c4 c5 c6 : Fin 4) : ℤ :=
  let x1 := c1.val + 1
  let x2 := c2.val + 1
  let x3 := c3.val + 1
  let x4 := c4.val + 1
  let x5 := c5.val + 1
  let x6 := c6.val + 1
  let x7 := (5 - (1 + x1 + x2 + x3 + x4 + x5 + x6) % 5) % 5
  let u := invMod5 x7
  wTable (to4Nat (u * x6)) (to4Nat (u * x5)) (to4Nat (u * x4))
    (to4Nat (u * x3)) (to4Nat (u * x2)) (to4Nat (u * x1))

private lemma val_of_invMod5 {x : K} (hx : x ≠ 0) :
    ((invMod5 x.val : ℕ) : K) = x⁻¹ := by
  have hm : x * ((invMod5 x.val : ℕ) : K) = 1 := by
    fin_cases x
    · exact absurd rfl hx
    · rfl
    · rfl
    · rfl
    · rfl
  exact (inv_eq_of_mul_eq_one_right hm).symm

private lemma to4Nat_eq_to4 (n : ℕ) :
    to4Nat n = to4 (n : K) := by
  have h1 : n % 5 = (n : K).val := (ZMod.val_natCast 5 n).symm
  simp only [to4Nat, to4, h1]

private lemma rot1_check_0 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 0 c2 c3 c4 c5 c6 = true → wTable 0 c2 c3 c4 c5 c6 = wRot1 0 c2 c3 c4 c5 c6 := by
  decide

private lemma rot1_check_1 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 1 c2 c3 c4 c5 c6 = true → wTable 1 c2 c3 c4 c5 c6 = wRot1 1 c2 c3 c4 c5 c6 := by
  decide

private lemma rot1_check_2 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 2 c2 c3 c4 c5 c6 = true → wTable 2 c2 c3 c4 c5 c6 = wRot1 2 c2 c3 c4 c5 c6 := by
  decide

private lemma rot1_check_3 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 3 c2 c3 c4 c5 c6 = true → wTable 3 c2 c3 c4 c5 c6 = wRot1 3 c2 c3 c4 c5 c6 := by
  decide

private lemma rev_check_0 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 0 c2 c3 c4 c5 c6 = true → wTable 0 c2 c3 c4 c5 c6 = wRev 0 c2 c3 c4 c5 c6 := by
  decide

private lemma rev_check_1 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 1 c2 c3 c4 c5 c6 = true → wTable 1 c2 c3 c4 c5 c6 = wRev 1 c2 c3 c4 c5 c6 := by
  decide

private lemma rev_check_2 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 2 c2 c3 c4 c5 c6 = true → wTable 2 c2 c3 c4 c5 c6 = wRev 2 c2 c3 c4 c5 c6 := by
  decide

private lemma rev_check_3 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 3 c2 c3 c4 c5 c6 = true → wTable 3 c2 c3 c4 c5 c6 = wRev 3 c2 c3 c4 c5 c6 := by
  decide

private lemma val_valOf4 (c : Fin 4) : (valOf4 c).val = c.val + 1 := by
  fin_cases c <;> rfl

private lemma ray7_val (c1 c2 c3 c4 c5 c6 : Fin 4) :
    (rayOf6 c1 c2 c3 c4 c5 c6 7).val =
      (5 - (1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
        (c4.val + 1) + (c5.val + 1) + (c6.val + 1)) % 5) % 5 := by
  set s := 1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
    (c4.val + 1) + (c5.val + 1) + (c6.val + 1)
  have hs : (1 + valOf4 c1 + valOf4 c2 + valOf4 c3 +
      valOf4 c4 + valOf4 c5 + valOf4 c6) = (s : K) := by
    simp only [s, valOf4]
    push_cast
    ring
  have hneg : ∀ x : K, (-x).val = (5 - x.val) % 5 := by
    intro x; fin_cases x <;> rfl
  change (-(1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5 + valOf4 c6)).val =
    (5 - s % 5) % 5
  rw [hs, hneg, ZMod.val_natCast]

lemma y_rot1_ray {c1 c2 c3 c4 c5 c6 : Fin 4} (hv : valid6 c1 c2 c3 c4 c5 c6 = true) :
    y (fun i => rayOf6 c1 c2 c3 c4 c5 c6 (rot1 i)) = y (rayOf6 c1 c2 c3 c4 c5 c6) := by
  have hnz := rayOf6_nz0 hv
  rw [y_rayOf6]
  have hchk : wTable c1 c2 c3 c4 c5 c6 = wRot1 c1 c2 c3 c4 c5 c6 := by
    fin_cases c1
    · exact rot1_check_0 c2 c3 c4 c5 c6 hv
    · exact rot1_check_1 c2 c3 c4 c5 c6 hv
    · exact rot1_check_2 c2 c3 c4 c5 c6 hv
    · exact rot1_check_3 c2 c3 c4 c5 c6 hv
  rw [hchk]
  dsimp [y, wRot1]
  have hr1 : rot1 0 = 1 := by decide
  have hr2 : rot1 1 = 2 := by decide
  have hr3 : rot1 2 = 3 := by decide
  have hr4 : rot1 3 = 4 := by decide
  have hr5 : rot1 4 = 5 := by decide
  have hr6 : rot1 5 = 6 := by decide
  have hr7 : rot1 6 = 7 := by decide
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  set r := rayOf6 c1 c2 c3 c4 c5 c6
  have hinv : (r 1)⁻¹ = ((invMod5 (c1.val + 1) : ℕ) : K) := by
    have h1 : (r 1).val = c1.val + 1 := val_valOf4 c1
    rw [← h1, val_of_invMod5 (hnz.1 1)]
  rw [hinv]
  have hstep : ∀ (j : Fin 8) (m : ℕ), (r j).val = m →
      to4 (((invMod5 (c1.val + 1) : ℕ) : K) * r j) = to4Nat (invMod5 (c1.val + 1) * m) := by
    intro j m hm
    have hj : r j = (m : K) := by
      rw [← hm, ZMod.natCast_zmod_val]
    rw [hj, ← Nat.cast_mul, to4Nat_eq_to4]
  rw [hstep 2 _ (val_valOf4 c2), hstep 3 _ (val_valOf4 c3), hstep 4 _ (val_valOf4 c4),
      hstep 5 _ (val_valOf4 c5), hstep 6 _ (val_valOf4 c6), hstep 7 _ (ray7_val c1 c2 c3 c4 c5 c6)]

lemma y_rev_ray {c1 c2 c3 c4 c5 c6 : Fin 4} (hv : valid6 c1 c2 c3 c4 c5 c6 = true) :
    y (fun i => rayOf6 c1 c2 c3 c4 c5 c6 (rev i)) = y (rayOf6 c1 c2 c3 c4 c5 c6) := by
  have hnz := rayOf6_nz0 hv
  rw [y_rayOf6]
  have hchk : wTable c1 c2 c3 c4 c5 c6 = wRev c1 c2 c3 c4 c5 c6 := by
    fin_cases c1
    · exact rev_check_0 c2 c3 c4 c5 c6 hv
    · exact rev_check_1 c2 c3 c4 c5 c6 hv
    · exact rev_check_2 c2 c3 c4 c5 c6 hv
    · exact rev_check_3 c2 c3 c4 c5 c6 hv
  rw [hchk]
  dsimp [y, wRev]
  have hr0 : rev 0 = 7 := by decide
  have hr1 : rev 1 = 6 := by decide
  have hr2 : rev 2 = 5 := by decide
  have hr3 : rev 3 = 4 := by decide
  have hr4 : rev 4 = 3 := by decide
  have hr5 : rev 5 = 2 := by decide
  have hr6 : rev 6 = 1 := by decide
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  set r := rayOf6 c1 c2 c3 c4 c5 c6
  have h7v := ray7_val c1 c2 c3 c4 c5 c6
  have hinv : (r 7)⁻¹ = ((invMod5 (r 7).val : ℕ) : K) := (val_of_invMod5 (hnz.1 7)).symm
  rw [hinv, h7v]
  set x7 := (5 - (1 + (c1.val + 1) + (c2.val + 1) + (c3.val + 1) +
      (c4.val + 1) + (c5.val + 1) + (c6.val + 1)) % 5) % 5
  have hstep : ∀ (j : Fin 8) (m : ℕ), (r j).val = m →
      to4 (((invMod5 x7 : ℕ) : K) * r j) = to4Nat (invMod5 x7 * m) := by
    intro j m hm
    have hj : r j = (m : K) := by rw [← hm, ZMod.natCast_zmod_val]
    rw [hj, ← Nat.cast_mul, to4Nat_eq_to4]
  rw [hstep 6 _ (val_valOf4 c6), hstep 5 _ (val_valOf4 c5), hstep 4 _ (val_valOf4 c4),
      hstep 3 _ (val_valOf4 c3), hstep 2 _ (val_valOf4 c2), hstep 1 _ (val_valOf4 c1)]

lemma nz0_comp_perm {a : Fin 8 → K} (ha : NZ0 a) (σ : Equiv.Perm (Fin 8)) :
    NZ0 (fun i => a (σ i)) := by
  refine ⟨fun i => ha.1 (σ i), ?_⟩
  rw [Equiv.sum_comp σ a, ha.2]

private lemma y_lift_perm {σ : Equiv.Perm (Fin 8)}
    (hray : ∀ c1 c2 c3 c4 c5 c6 : Fin 4, valid6 c1 c2 c3 c4 c5 c6 = true →
      y (fun i => rayOf6 c1 c2 c3 c4 c5 c6 (σ i)) = y (rayOf6 c1 c2 c3 c4 c5 c6))
    {a : Fin 8 → K} (ha : NZ0 a) : y (fun i => a (σ i)) = y a := by
  obtain ⟨hv, heq⟩ := nz0_eq_scale_rayOf6 ha
  set u := (a 0)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (ha.1 0)
  have h1 : y (fun i => a (σ i)) = y (fun i => u * a (σ i)) :=
    (y_scale hu (ha.1 (σ 0))).symm
  have h2 : y a = y (fun i => u * a i) := (y_scale hu (ha.1 0)).symm
  have hf1 : (fun i => u * a (σ i)) = (fun i => rayOf6 (to4 (u * a 1)) (to4 (u * a 2))
      (to4 (u * a 3)) (to4 (u * a 4)) (to4 (u * a 5)) (to4 (u * a 6)) (σ i)) := by
    ext i; exact heq (σ i)
  have hf2 : (fun i => u * a i) = rayOf6 (to4 (u * a 1)) (to4 (u * a 2))
      (to4 (u * a 3)) (to4 (u * a 4)) (to4 (u * a 5)) (to4 (u * a 6)) := by
    ext i; exact heq i
  rw [h1, h2, hf1, hf2]
  exact hray _ _ _ _ _ _ hv

lemma y_rot1 {a : Fin 8 → K} (ha : NZ0 a) : y (fun i => a (rot1 i)) = y a :=
  y_lift_perm (fun _ _ _ _ _ _ hv => y_rot1_ray hv) ha

lemma y_rev {a : Fin 8 → K} (ha : NZ0 a) : y (fun i => a (rev i)) = y a :=
  y_lift_perm (fun _ _ _ _ _ _ hv => y_rev_ray hv) ha

lemma y_dihPerm (r : Bool) (s : Fin 8) {a : Fin 8 → K} (ha : NZ0 a) :
    y (fun i => a (dihPerm r s i)) = y a := by
  have hpow : ∀ (k : ℕ) (b : Fin 8 → K), NZ0 b → y (fun i => b ((rot1 ^ k) i)) = y b := by
    intro k
    induction k with
    | zero => intro b _; simp
    | succ k ih =>
      intro b hb
      have h1 : (fun i => b ((rot1 ^ (k + 1)) i)) = (fun i => (fun j => b (rot1 j)) ((rot1 ^ k) i)) := by
        ext i; rw [pow_succ']; rfl
      rw [h1, ih _ (nz0_comp_perm hb rot1), y_rot1 hb]
  dsimp [dihPerm]
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa [Equiv.Perm.mul_apply] using hpow s.val a ha
  · simp only [↓reduceIte]
    have hm : (fun i => a (rev ((rot1 ^ s.val) i))) =
        (fun i => (fun j => a (rev j)) ((rot1 ^ s.val) i)) := rfl
    rw [hm, hpow s.val _ (nz0_comp_perm ha rev), y_rev ha]

private def prefList (c1 c2 c3 c4 c5 c6 : Fin 4) : List Nat :=
  let s1 := 1
  let s2 := s1 + (c1.val + 1)
  let s3 := s2 + (c2.val + 1)
  let s4 := s3 + (c3.val + 1)
  let s5 := s4 + (c4.val + 1)
  let s6 := s5 + (c5.val + 1)
  let s7 := s6 + (c6.val + 1)
  [0, s1 % 5, s2 % 5, s3 % 5, s4 % 5, s5 % 5, s6 % 5, s7 % 5]

private def prefixCard6 (c1 c2 c3 c4 c5 c6 : Fin 4) : Nat :=
  let ps := prefList c1 c2 c3 c4 c5 c6
  ([0, 1, 2, 3, 4].filter (fun r => ps.contains r)).length

private lemma pref_pos_0 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 0 c2 c3 c4 c5 c6 = true → prefixCard6 0 c2 c3 c4 c5 c6 = 5 →
    (0 : ℤ) < wTable 0 c2 c3 c4 c5 c6 := by
  decide

private lemma pref_pos_1 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 1 c2 c3 c4 c5 c6 = true → prefixCard6 1 c2 c3 c4 c5 c6 = 5 →
    (0 : ℤ) < wTable 1 c2 c3 c4 c5 c6 := by
  decide

private lemma pref_pos_2 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 2 c2 c3 c4 c5 c6 = true → prefixCard6 2 c2 c3 c4 c5 c6 = 5 →
    (0 : ℤ) < wTable 2 c2 c3 c4 c5 c6 := by
  decide

private lemma pref_pos_3 : ∀ c2 c3 c4 c5 c6 : Fin 4,
    valid6 3 c2 c3 c4 c5 c6 = true → prefixCard6 3 c2 c3 c4 c5 c6 = 5 →
    (0 : ℤ) < wTable 3 c2 c3 c4 c5 c6 := by
  decide

private lemma prefixCard_scale {u : K} (hu : u ≠ 0) (a : Fin 8 → K) :
    PrefixCard (fun i => u * a i) = PrefixCard a := by
  dsimp [PrefixCard]
  have hfn : (fun i : Fin 8 => ∑ j : Fin 8, if j.val < i.val then u * a j else (0 : K)) =
      (fun i : Fin 8 => u * ∑ j : Fin 8, if j.val < i.val then a j else (0 : K)) := by
    ext i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hfn]
  have himg : Finset.image (fun i : Fin 8 => u * ∑ j : Fin 8, if j.val < i.val then a j else (0 : K)) univ =
      Finset.image (fun x : K => u * x)
        (Finset.image (fun i : Fin 8 => ∑ j : Fin 8, if j.val < i.val then a j else (0 : K)) univ) := by
    rw [Finset.image_image]; rfl
  rw [himg]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hu)

private def prefSum (c1 c2 c3 c4 c5 c6 : Fin 4) : Fin 8 → K
  | 0 => 0
  | 1 => 1
  | 2 => 1 + valOf4 c1
  | 3 => 1 + valOf4 c1 + valOf4 c2
  | 4 => 1 + valOf4 c1 + valOf4 c2 + valOf4 c3
  | 5 => 1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4
  | 6 => 1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5
  | 7 => 1 + valOf4 c1 + valOf4 c2 + valOf4 c3 + valOf4 c4 + valOf4 c5 + valOf4 c6

private lemma prefSum_eq (c1 c2 c3 c4 c5 c6 : Fin 4) (i : Fin 8) :
    (∑ j : Fin 8, if j.val < i.val then rayOf6 c1 c2 c3 c4 c5 c6 j else (0 : K)) =
      prefSum c1 c2 c3 c4 c5 c6 i := by
  fin_cases i <;>
    simp [Fin.sum_univ_eight, rayOf6, prefSum] <;>
    ring

private lemma prefList_val_eq (c1 c2 c3 c4 c5 c6 : Fin 4) (i : Fin 8) :
    (∑ j : Fin 8, if j.val < i.val then rayOf6 c1 c2 c3 c4 c5 c6 j else (0 : K)).val =
      (prefList c1 c2 c3 c4 c5 c6).getD i.val 0 := by
  rw [prefSum_eq]
  fin_cases i
  · rfl
  · rfl
  all_goals
    dsimp [prefSum, prefList, valOf4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ZMod.val_natCast 5]
    congr 1
    push_cast
    ring

private lemma prefixCard6_eq (c1 c2 c3 c4 c5 c6 : Fin 4) :
    prefixCard6 c1 c2 c3 c4 c5 c6 = PrefixCard (rayOf6 c1 c2 c3 c4 c5 c6) := by
  let f : Fin 8 → K := fun i => ∑ j : Fin 8, if j.val < i.val then rayOf6 c1 c2 c3 c4 c5 c6 j else 0
  let T : Finset K := Finset.univ.image f
  have hcard : PrefixCard (rayOf6 c1 c2 c3 c4 c5 c6) = (T.image ZMod.val).card := by
    change T.card = (T.image ZMod.val).card
    exact (Finset.card_image_of_injective T (ZMod.val_injective (n := 5))).symm
  let L : List Nat := [0, 1, 2, 3, 4]
  have hnodup : L.Nodup := by decide
  have hL : (L.filter (fun r => (prefList c1 c2 c3 c4 c5 c6).contains r)).length =
      (L.toFinset.filter (fun r => (prefList c1 c2 c3 c4 c5 c6).contains r = true)).card := by
    rw [← List.toFinset_card_of_nodup (hnodup.filter _), List.toFinset_filter]
  have hset : L.toFinset.filter (fun r => (prefList c1 c2 c3 c4 c5 c6).contains r = true) = T.image ZMod.val := by
    ext r
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, T]
    constructor
    · rintro ⟨hrL, hrps⟩
      rw [List.contains_eq_mem, decide_eq_true_eq] at hrps
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hrps
      have hlen : (prefList c1 c2 c3 c4 c5 c6).length = 8 := rfl
      have hidx8 : idx < 8 := hlen ▸ hidx_lt
      let i : Fin 8 := ⟨idx, hidx8⟩
      refine ⟨f i, ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      have hget : (prefList c1 c2 c3 c4 c5 c6).getD i.val 0 = r := by
        rw [List.getD_eq_getElem?_getD]
        change (prefList c1 c2 c3 c4 c5 c6)[idx]?.getD 0 = r
        rw [List.getElem?_eq_getElem hidx_lt]
        exact hidx_eq
      exact (prefList_val_eq c1 c2 c3 c4 c5 c6 i).trans hget
    · rintro ⟨z, ⟨i, _, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hlt : (f i).val < 5 := ZMod.val_lt _
        change (f i).val ∈ ([0, 1, 2, 3, 4] : List ℕ)
        interval_cases (f i).val <;> decide
      · rw [List.contains_eq_mem, decide_eq_true_eq, prefList_val_eq]
        have hlen : i.val < (prefList c1 c2 c3 c4 c5 c6).length := by
          change i.val < 8; exact i.isLt
        rw [List.mem_iff_getElem]
        exact ⟨i.val, hlen, by simp [List.getD_eq_getElem?_getD, hlen]⟩
  rw [hcard, ← hset, ← hL]
  rfl

lemma y_pos_of_prefixCard {a : Fin 8 → K} (ha : NZ0 a) (hp : PrefixCard a = 5) :
    (0 : ℤ) < y a := by
  obtain ⟨hv, heq⟩ := nz0_eq_scale_rayOf6 ha
  set u := (a 0)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (ha.1 0)
  have hsc : y a = y (fun i => u * a i) := (y_scale hu (ha.1 0)).symm
  have hpsc : PrefixCard (fun i => u * a i) = 5 := (prefixCard_scale hu a).trans hp
  have hfun : (fun i => u * a i) = rayOf6 (to4 (u * a 1)) (to4 (u * a 2))
      (to4 (u * a 3)) (to4 (u * a 4)) (to4 (u * a 5)) (to4 (u * a 6)) := by
    ext i; exact heq i
  rw [hsc, hfun, y_rayOf6]
  rw [hfun, ← prefixCard6_eq] at hpsc
  generalize hc1 : to4 (u * a 1) = c1
  rw [hc1] at hv hpsc
  fin_cases c1
  · exact pref_pos_0 _ _ _ _ _ hv hpsc
  · exact pref_pos_1 _ _ _ _ _ hv hpsc
  · exact pref_pos_2 _ _ _ _ _ hv hpsc
  · exact pref_pos_3 _ _ _ _ _ hv hpsc

end Conjectures.FiveFlow.EightCycleFarkasCertificateAux

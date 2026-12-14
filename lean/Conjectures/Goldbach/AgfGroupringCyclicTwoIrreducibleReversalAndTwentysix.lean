import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Prime.Basic

namespace RingTwo26
open AddMonoidAlgebra
abbrev A := AddMonoidAlgebra ℤ (ZMod 2)
def U (x : A) := x.coeff 0 + x.coeff 1
def V (x : A) := x.coeff 0 - x.coeff 1
noncomputable def pair (a b : ℤ) : A := single 0 a + single 1 b

lemma expand (x : A) : x = pair (x.coeff 0) (x.coeff 1) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  simp only [pair, coeff_add, coeff_single, Finsupp.add_apply]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hi with rfl | rfl <;> simp

lemma uvPair (a b : ℤ) : U (pair a b) = a + b ∧ V (pair a b) = a - b := by
  simp [U, V, pair]

lemma uvMul (x y : A) : U (x * y) = U x * U y ∧ V (x * y) = V x * V y := by
  rw [expand x, expand y]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp [U, V, pair, add_mul, mul_add, single_mul_single, h]
  constructor <;> ring

lemma extUV {x y : A} (hu : U x = U y) (hv : V x = V y) : x = y := by
  unfold U V at *
  rw [expand x, expand y]
  congr 1 <;> omega

lemma uvOne : U 1 = 1 ∧ V 1 = 1 := by
  simp [U, V, AddMonoidAlgebra.one_def]

lemma units {x : A} (h : IsUnit x) :
    (U x = 1 ∨ U x = -1) ∧ (V x = 1 ∨ V x = -1) := by
  obtain ⟨y, e⟩ := h.exists_right_inv
  have z := uvMul x y
  rw [e, uvOne.1, uvOne.2] at z
  exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one z.1.symm,
    Int.eq_one_or_neg_one_of_mul_eq_one z.2.symm⟩

lemma ofUnits {x : A} (hu : U x = 1 ∨ U x = -1) (hv : V x = 1 ∨ V x = -1) :
    IsUnit x := by
  have e : x * x = 1 := by
    apply extUV
    · rw [(uvMul x x).1, uvOne.1]
      rcases hu with h | h <;> rw [h] <;> decide
    · rw [(uvMul x x).2, uvOne.2]
      rcases hv with h | h <;> rw [h] <;> decide
  exact ⟨⟨x,x,e,e⟩,rfl⟩

lemma parity (x : A) : U x % 2 = V x % 2 := by
  unfold U V
  omega

lemma realize (u v : ℤ) (h : u % 2 = v % 2) : ∃ x : A, U x = u ∧ V x = v := by
  refine ⟨pair ((u+v)/2) ((u-v)/2), ?_⟩
  rw [(uvPair _ _).1, (uvPair _ _).2]
  omega

def Factors (u v : ℤ) : Prop :=
  ∀ a b c d : ℤ, a % 2 = b % 2 → c % 2 = d % 2 → u = a*c → v = b*d →
    ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)) ∨
    ((c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1))

lemma factors {x : A} (h : Irreducible x) : Factors (U x) (V x) := by
  intro a b c d hab hcd hu hv
  obtain ⟨y, ha, hb⟩ := realize a b hab
  obtain ⟨z, hc, hd⟩ := realize c d hcd
  have e : x = y*z := by
    apply extUV
    · rw [(uvMul _ _).1, ha, hc, hu]
    · rw [(uvMul _ _).2, hb, hd, hv]
  rcases h.isUnit_or_isUnit e with h' | h'
  · left
    rw [← ha, ← hb]
    exact units h'
  · right
    rw [← hc, ← hd]
    exact units h'

lemma flipFactors {u v : ℤ} (h : Factors u v) : Factors v u := by
  intro a b c d hab hcd hu hv
  rcases h b a d c hab.symm hcd.symm hv hu with h' | h'
  · exact Or.inl h'.symm
  · exact Or.inr h'.symm

lemma twoDiv {a b : ℤ} (h : a*b = 2) (ha : a % 2 = 1) : a = 1 ∨ a = -1 := by
  have hd : a.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr (show a ∣ (2 : ℤ) from ⟨b, h.symm⟩)
  have := (Nat.dvd_prime Nat.prime_two).mp hd
  omega

lemma irrTwo {x : A} (hu : U x = 2) (hv : V x = 2) : Irreducible x := by
  constructor
  · intro h
    have := (units h).1
    omega
  intro y z e
  rw [e, (uvMul _ _).1] at hu
  rw [e, (uvMul _ _).2] at hv
  have py := parity y
  have pz := parity z
  by_cases hy : U y % 2 = 1
  · exact Or.inl (ofUnits (twoDiv hu hy) (twoDiv hv (by omega)))
  by_cases hz : U z % 2 = 1
  · rw [mul_comm] at hu hv
    exact Or.inr (ofUnits (twoDiv hu hz) (twoDiv hv (by omega)))
  have h1 : U y = 2 * (U y / 2) := by omega
  have h2 : U z = 2 * (U z / 2) := by omega
  rw [h1, h2, mul_mul_mul_comm] at hu
  omega

lemma small {u v : ℤ} (h : Factors u v) (hp : u % 2 = v % 2) :
    u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1 ∨ u = 2 ∨ u = -2 ∨ v = 2 ∨ v = -2 := by
  by_cases ho : u % 2 = 1
  · have := h u 1 1 v (by omega) (by omega) (mul_one _).symm (one_mul _).symm
    omega
  by_cases hu : (u/2) % 2 = 1
  · have := h (u/2) 1 2 v (by omega) (by omega) (by omega) (one_mul _).symm
    omega
  by_cases hv : (v/2) % 2 = 1
  · have := h 1 (v/2) u 2 (by omega) (by omega) (one_mul _).symm (by omega)
    omega
  have := h 2 2 (u/2) (v/2) rfl (by omega) (by omega) (by omega)
  omega

lemma avoid {u v : ℤ} (h : Factors u v) (hp : u % 2 = v % 2) :
    u ≠ 24 ∧ u ≠ 25 ∧ u ≠ 27 ∧ u ≠ 28 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he
  · have := h 3 1 8 v rfl (by omega) (by omega) (one_mul _).symm
    omega
  · have := h 5 1 5 v rfl (by omega) (by omega) (one_mul _).symm
    omega
  · have := h 3 1 9 v rfl (by omega) (by omega) (one_mul _).symm
    omega
  · have := h 7 1 4 v rfl (by omega) (by omega) (one_mul _).symm
    omega

lemma scalar (n : ℤ) : U (single 0 n) = n ∧ V (single 0 n) = n := by
  simp [U, V]

lemma uvAdd (x y : A) : U (x+y) = U x + U y ∧ V (x+y) = V x + V y := by
  simp [U, V]
  constructor <;> ring

end RingTwo26

open RingTwo26

theorem Conjectures.Goldbach.AgfGroupringCyclicTwoIrreducibleReversalAndTwentysix : (by
  classical
  exact
    let R₂ := AddMonoidAlgebra ℤ (ZMod 2)
    ¬ Irreducible (AddMonoidAlgebra.single (0 : ZMod 2) (1 : ℤ) + AddMonoidAlgebra.single 1 1) ∧
    Irreducible (AddMonoidAlgebra.single (0 : ZMod 2) (2 : ℤ)) ∧
    (∀ p : ℕ, p.Prime → Odd p → ¬ Irreducible (AddMonoidAlgebra.single (0 : ZMod 2) (p : ℤ))) ∧
    (¬ ∃ x y : R₂, Irreducible x ∧ Irreducible y ∧
      x + y = AddMonoidAlgebra.single (0 : ZMod 2) (26 : ℤ))) := by
  refine ⟨?_, irrTwo (scalar 2).1 (scalar 2).2, ?_, ?_⟩
  · intro h
    change Irreducible (pair 1 1) at h
    have hf := factors h
    rw [(uvPair _ _).1, (uvPair _ _).2] at hf
    have := hf 1 3 2 0 rfl rfl rfl rfl
    omega
  · intro p hp ho h
    have hf := factors h
    rw [(scalar _).1, (scalar _).2] at hf
    obtain ⟨k, hk⟩ := ho
    have hp2 := hp.two_le
    have := hf p 1 1 p (by omega) (by omega) (mul_one _).symm (one_mul _).symm
    omega
  · rintro ⟨x, y, hx, hy, e⟩
    have hs := small (factors hx) (parity x)
    have ht := avoid (factors hy) (parity y)
    have hr := avoid (flipFactors (factors hy)) (parity y).symm
    have he := uvAdd x y
    rw [e, (scalar _).1, (scalar _).2] at he
    omega

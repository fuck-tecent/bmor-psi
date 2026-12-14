import Mathlib

namespace Conjectures.Goldbach.AgfGroupringCyclicTwoUnitDiffGoldbachEquiv_aux

open AddMonoidAlgebra

abbrev R := AddMonoidAlgebra ℤ (ZMod 2)

noncomputable def pair (a b : ℤ) : R := single 0 a + single 1 b

def U (x : R) := x.coeff 0 + x.coeff 1
def V (x : R) := x.coeff 0 - x.coeff 1

theorem pair_zero (a b : ℤ) : (pair a b).coeff 0 = a := by
  simp [pair]

theorem pair_one (a b : ℤ) : (pair a b).coeff 1 = b := by
  simp [pair]

theorem ext2 {x y : R} (h : x.coeff 0 = y.coeff 0) (k : x.coeff 1 = y.coeff 1) :
    x = y := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) i with rfl | rfl
  · exact h
  · exact k

theorem uv_ext {x y : R} (h : U x = U y) (k : V x = V y) : x = y := by
  unfold U at h
  unfold V at k
  apply ext2 <;> omega

theorem decomp (x : R) : pair (x.coeff 0) (x.coeff 1) = x :=
  ext2 (pair_zero _ _) (pair_one _ _)

theorem mul_uv (x y : R) : U (x*y) = U x * U y ∧ V (x*y) = V x * V y := by
  suffices ∀ a b c d : ℤ, U (pair a b * pair c d) = U (pair a b) * U (pair c d) ∧
      V (pair a b * pair c d) = V (pair a b) * V (pair c d) by
    simpa only [decomp] using this (x.coeff 0) (x.coeff 1) (y.coeff 0) (y.coeff 1)
  intro a b c d
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  simp [U, V, pair, add_mul, mul_add, single_mul_single, two]
  constructor <;> ring

theorem one_uv : U 1 = 1 ∧ V 1 = 1 := by
  simp [U, V, one_def]

theorem unit_u {x : R} (h : IsUnit x) : (U x).natAbs = 1 := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp h
  have t := congrArg Int.natAbs (mul_uv x y).1
  rw [hy, one_uv.1, Int.natAbs_mul] at t
  exact Nat.isUnit_iff.mp (IsUnit.mul_iff.mp (Nat.isUnit_iff.mpr t.symm)).1

theorem square_one {n : ℤ} (h : n.natAbs = 1) : n * n = 1 := by
  rcases Int.natAbs_eq_iff.mp h with h | h <;> simp [h]

theorem uv_unit {x : R} (h : (U x).natAbs = 1) (k : (V x).natAbs = 1) : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨x, uv_ext ?_ ?_⟩
  · rw [(mul_uv x x).1, one_uv.1, square_one h]
  · rw [(mul_uv x x).2, one_uv.2, square_one k]

theorem lift_odd {n : ℕ} (hn : Odd n) {v : ℤ} (hv : v.natAbs = 1) :
    ∃ x : R, U x = n ∧ V x = v := by
  rw [Nat.odd_iff] at hn
  refine ⟨pair ((n + v) / 2) ((n - v) / 2), ?_⟩
  simp only [U, V, pair_zero, pair_one]
  omega

theorem odd_u {x : R} (hv : (V x).natAbs = 1) : Odd (U x).natAbs := by
  rw [Nat.odd_iff]
  unfold V at hv
  unfold U
  omega

theorem criterion {x : R} (hu : 0 < U x) (hv : (V x).natAbs = 1) :
    Irreducible x ↔ Nat.Prime (U x).natAbs := by
  rw [← Nat.irreducible_iff_nat_prime]
  constructor
  · intro hx
    refine ⟨fun h => hx.not_isUnit (uv_unit (Nat.isUnit_iff.mp h) hv), ?_⟩
    intro a b hab
    have ho := odd_u hv
    rw [hab, Nat.odd_mul] at ho
    obtain ⟨r,hr,kr⟩ := lift_odd ho.1 (v := 1) rfl
    obtain ⟨s,hs,ks⟩ := lift_odd ho.2 hv
    have he : x = r * s := by
      apply uv_ext
      · rw [(mul_uv r s).1, hr, hs, ← Nat.cast_mul, ← hab, Int.natAbs_of_nonneg hu.le]
      · rw [(mul_uv r s).2, kr, ks, one_mul]
    rcases hx.isUnit_or_isUnit he with h | h
    · left
      simpa [Nat.isUnit_iff, hr] using unit_u h
    · right
      simpa [Nat.isUnit_iff, hs] using unit_u h
  · intro hp
    refine ⟨fun h => hp.not_isUnit (Nat.isUnit_iff.mpr (unit_u h)), ?_⟩
    intro r s he
    rw [he, (mul_uv r s).2, Int.natAbs_mul] at hv
    have hk := IsUnit.mul_iff.mp (Nat.isUnit_iff.mpr hv)
    have ht : (U x).natAbs = (U r).natAbs * (U s).natAbs := by
      rw [he, (mul_uv r s).1, Int.natAbs_mul]
    rcases hp.isUnit_or_isUnit ht with h | h
    · exact Or.inl (uv_unit (Nat.isUnit_iff.mp h) (Nat.isUnit_iff.mp hk.1))
    · exact Or.inr (uv_unit (Nat.isUnit_iff.mp h) (Nat.isUnit_iff.mp hk.2))

theorem diagonal (x y : R) (m : ℤ) :
    x + y = pair m m ↔ U x + U y = 2 * m ∧ V x + V y = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun z : R => z.coeff 0) h
    have h1 := congrArg (fun z : R => z.coeff 1) h
    simp only [coeff_add, Finsupp.add_apply, pair_zero, pair_one] at h0 h1
    unfold U V
    omega
  · intro h
    unfold U V at h
    apply ext2 <;> simp only [coeff_add, Finsupp.add_apply, pair_zero, pair_one] <;> omega

end Conjectures.Goldbach.AgfGroupringCyclicTwoUnitDiffGoldbachEquiv_aux

open Conjectures.Goldbach.AgfGroupringCyclicTwoUnitDiffGoldbachEquiv_aux

theorem Conjectures.Goldbach.AgfGroupringCyclicTwoUnitDiffGoldbachEquiv : (by
  classical
  exact ∀ m : ℕ, 3 ≤ m →
    ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = 2 * m) ↔
      (∃ x y : AddMonoidAlgebra ℤ (ZMod 2),
        0 < x.coeff 0 + x.coeff 1 ∧ 0 < y.coeff 0 + y.coeff 1 ∧
        (x.coeff 0 - x.coeff 1).natAbs = 1 ∧
        Irreducible x ∧ Irreducible y ∧
        x + y = AddMonoidAlgebra.single (0 : ZMod 2) (m : ℤ) + AddMonoidAlgebra.single 1 (m : ℤ)))) := by
  intro m _
  constructor
  · rintro ⟨p, q, hp, hq, op, oq, he⟩
    obtain ⟨x, ux, vx⟩ := lift_odd op (v := 1) rfl
    obtain ⟨y, uy, vy⟩ := lift_odd oq (v := -1) rfl
    have hx : 0 < U x := by rw [ux]; exact_mod_cast hp.pos
    have hy : 0 < U y := by rw [uy]; exact_mod_cast hq.pos
    have kx : (V x).natAbs = 1 := by rw [vx]; rfl
    have ky : (V y).natAbs = 1 := by rw [vy]; rfl
    refine ⟨x, y, hx, hy, kx, (criterion hx kx).mpr ?_, (criterion hy ky).mpr ?_,
      (diagonal x y m).mpr ?_⟩
    · simpa [ux] using hp
    · simpa [uy] using hq
    · rw [ux, uy, vx, vy]
      omega
  · rintro ⟨x, y, hx, hy, kx, ix, iy, he⟩
    change 0 < U x at hx
    change 0 < U y at hy
    change (V x).natAbs = 1 at kx
    obtain ⟨hu, hv⟩ := (diagonal x y m).mp he
    have ky : (V y).natAbs = 1 := by omega
    exact ⟨(U x).natAbs, (U y).natAbs, (criterion hx kx).mp ix,
      (criterion hy ky).mp iy, odd_u kx, odd_u ky, by omega⟩

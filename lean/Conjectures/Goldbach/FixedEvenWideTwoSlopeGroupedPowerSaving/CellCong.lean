import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.DataDefs

/-! Integer lifting of the common residue and the individual prime residues.
The quotient by the common modulus is formed before reducing modulo the
individual prime, so that these two moduli need not be coprime. -/

open Finset
namespace Slope.Data

variable {p : Data}

private lemma unit_A (hp : p.OK) {u : ℕ} (hu : u ∈ p.U) :
    IsUnit (p.A : ZMod (p.q u)) := by
  have ha := (ZMod.isUnit_iff_coprime _ _).mpr (hp.q_A u hu).symm
  rcases Int.natAbs_eq p.A with h | h
  · rw [h, Int.cast_natCast]
    exact ha
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact ha.neg

private lemma solve {q : ℕ} (x y z : ZMod q) (hx : IsUnit x) :
    x * z = y ↔ y * x⁻¹ = z := by
  constructor
  · intro h
    rw [← h, mul_comm x, mul_assoc, ZMod.mul_inv_of_unit _ hx, mul_one]
  · intro h
    rw [← h, mul_left_comm, ZMod.mul_inv_of_unit _ hx, mul_one]

theorem m0_lt (hp : p.OK) {u : ℕ} (hu : u ∈ p.U) (n : ℕ) : p.m0 u n < p.q u := by
  let : NeZero (p.q u) := ⟨(hp.q_pos u hu).ne'⟩
  exact ZMod.val_lt _

theorem q_iff (hp : p.OK) {u n : ℕ} (hu : u ∈ p.U) (hn : n ∈ p.Y) (m : ℕ) :
    (p.q u : ℤ) ∣ p.val n m ↔ n ∈ p.ys u ∧ p.m0 u n = m % p.q u := by
  let : NeZero (p.q u) := ⟨(hp.q_pos u hu).ne'⟩
  have hb := (ZMod.isUnit_iff_coprime _ _).mpr (hp.q_b u hu).symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, val, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, sub_eq_zero, ys, mem_filter,
    m0, ← ZMod.val_natCast, (ZMod.val_injective _).eq_iff]
  constructor
  · intro h
    have hbn := (IsUnit.mul_iff.mp (h.symm ▸ unit_A hp hu :
      IsUnit ((p.b : ZMod (p.q u)) * n * m))).1
    have hc := (ZMod.isUnit_iff_coprime _ _).mp (IsUnit.mul_iff.mp hbn).2
    exact ⟨⟨hn, hc.symm⟩, (solve _ _ _ hbn).mp h⟩
  · rintro ⟨⟨_, hc⟩, h⟩
    exact (solve _ _ _ (hb.mul ((ZMod.isUnit_iff_coprime _ _).mpr hc.symm))).mpr h

theorem d_mul (hp : p.OK) {u n : ℕ} (hu : u ∈ p.U) (hn : n ∈ p.ys u) :
    (p.q u : ℤ) * p.d u n = p.val n (p.m0 u n) := by
  apply Int.mul_ediv_cancel'
  exact (q_iff hp hu (mem_filter.mp hn).1 _).mpr ⟨hn, (Nat.mod_eq_of_lt (m0_lt hp hu n)).symm⟩

theorem m0_eq (hp : p.OK) {u n y : ℕ} (hu : u ∈ p.U) (hn : n ∈ p.ys u)
    (hy : y ∈ p.ys u) : p.m0 u n = p.m0 u y ↔ Nat.ModEq (p.q u) n y := by
  let : NeZero (p.q u) := ⟨(hp.q_pos u hu).ne'⟩
  have hb := (ZMod.isUnit_iff_coprime _ _).mpr (hp.q_b u hu).symm
  have hbn := hb.mul ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hn).2.symm)
  have hby := hb.mul ((ZMod.isUnit_iff_coprime _ _).mpr (mem_filter.mp hy).2.symm)
  rw [m0, m0, (ZMod.val_injective _).eq_iff, ← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have hi := (unit_A hp hu).mul_left_cancel h
    apply hb.mul_left_cancel
    exact left_inv_eq_right_inv (ZMod.mul_inv_of_unit _ hbn)
      (hi.symm ▸ ZMod.inv_mul_of_unit _ hby)
  · intro h
    rw [h]

theorem res_iff (hp : p.OK) {n s : ℕ} (hs : s ∈ p.ss n) (u k : ℕ) :
    Nat.ModEq s k (p.res u n s) ↔ (s:ℤ) ∣ p.d u n + (p.b:ℤ)*n*k := by
  obtain ⟨hs', hnd⟩ := mem_filter.mp hs
  have hpr := hp.prime s hs'
  let : NeZero s := ⟨hpr.ne_zero⟩
  have hbn := ((ZMod.isUnit_iff_coprime _ _).mpr (hp.s_b s hs').symm).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr ((hpr.coprime_iff_not_dvd).mpr hnd).symm)
  rw [← ZMod.natCast_eq_natCast_iff, res, ZMod.natCast_zmod_val,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ← neg_eq_iff_add_eq_zero]
  exact (eq_comm.trans (solve _ _ _ hbn).symm).trans eq_comm

theorem qs_iff (hp : p.OK) {u n s : ℕ} (hu : u ∈ p.U) (hn : n ∈ p.ys u)
    (hs : s ∈ p.ss n) (k : ℕ) :
    (((p.q u * s : ℕ) : ℤ) ∣ p.val n (p.m0 u n + p.q u*k)) ↔ Nat.ModEq s k (p.res u n s) := by
  have hnz : (p.q u : ℤ) ≠ 0 := by exact_mod_cast (hp.q_pos u hu).ne'
  have heq : p.val n (p.m0 u n + p.q u*k) =
      (p.q u : ℤ) * (p.d u n + (p.b:ℤ)*n*k) := by
    rw [mul_add, d_mul hp hu hn, val, val]
    push_cast
    ring
  rw [Nat.cast_mul, heq, mul_dvd_mul_iff_left hnz, res_iff hp hs]

end Slope.Data

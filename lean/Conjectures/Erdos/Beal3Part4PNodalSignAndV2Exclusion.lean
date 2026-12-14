import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FieldSimp

theorem gauss_power : (∀ (A x : ℤ) (r : ℕ), 0 < A → 2 ≤ r → (x = A ^ r ∨ x = -(A ^ r)) →
  (¬ (x % 8 = 2 ∨ x % 8 = 6)) ∧ padicValNat 2 x.natAbs ≠ 1) := by
  intro A x r _ hr hx
  have habs : x.natAbs = A.natAbs ^ r := by
    rcases hx with rfl | rfl <;> simp
  constructor
  · intro h
    have hx2 : (2 : ℤ) ∣ x := by omega
    have hA : (2 : ℤ) ∣ A := by
      apply Int.prime_two.dvd_of_dvd_pow (n := r)
      rcases hx with rfl | rfl
      · exact hx2
      · exact dvd_neg.mp hx2
    have h4 : (4 : ℤ) ∣ A ^ r :=
      (show (2 : ℤ) ^ 2 ∣ A ^ 2 from pow_dvd_pow_of_dvd hA 2).trans (pow_dvd_pow A hr)
    rcases hx with rfl | rfl <;> omega
  · rw [habs, Nat.padicValNat_def, Nat.multiplicity_pow]
    intro h
    have hd : r ∣ 1 := ⟨_, h.symm⟩
    have hu := Nat.eq_one_of_dvd_one hd
    omega

theorem gauss_orientation : (∀ (r m k p : ℕ) (A B C : ℤ), 1 ≤ r → 1 ≤ m → 1 ≤ k → Odd p →
  0 < A → 0 < B → 0 < C → Int.gcd A (Int.gcd B C) = 1 →
  let casesABC := A ^ (3 * r) + B ^ (4 * m) = C ^ (p * k) ∨
    A ^ (3 * r) + C ^ (p * k) = B ^ (4 * m) ∨ B ^ (4 * m) + C ^ (p * k) = A ^ (3 * r)
  let primitive := fun x y z : ℤ => x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧ x ^ 3 + y ^ 4 = z ^ p
  (casesABC → ∃ x y z : ℤ, primitive x y z ∧ (x = A ^ r ∨ x = -(A ^ r)) ∧
    y = B ^ m ∧ (z = C ^ k ∨ z = -(C ^ k))) ∧
  (2 ≤ r → (∀ x y z, primitive x y z → x % 8 = 2 ∨ x % 8 = 6) → ¬ casesABC)) := by
  intro r m k p A B C _ _ _ hp hA hB hC hg casesABC primitive
  have general (x y z : ℤ) (hx : x = A ^ r ∨ x = -(A ^ r)) (hy : y = B ^ m)
      (hz : z = C ^ k ∨ z = -(C ^ k)) (he : x ^ 3 + y ^ 4 = z ^ p) :
      primitive x y z := by
    have nx : x ≠ 0 := by
      rcases hx with h | h <;> rw [h] <;> simp [pow_ne_zero r hA.ne']
    have ny : y ≠ 0 := by rw [hy]; exact pow_ne_zero _ hB.ne'
    have nz : z ≠ 0 := by
      rcases hz with h | h <;> rw [h] <;> simp [pow_ne_zero k hC.ne']
    have no (q : ℕ) (hq : q.Prime) (qx : (q : ℤ) ∣ x)
        (qy : (q : ℤ) ∣ y) (qz : (q : ℤ) ∣ z) : False := by
      have hqi := Nat.prime_iff_prime_int.mp hq
      have qa : (q : ℤ) ∣ A := by
        apply hqi.dvd_of_dvd_pow (n := r)
        rcases hx with h | h <;> simpa [h] using qx
      have qb : (q : ℤ) ∣ B := hqi.dvd_of_dvd_pow (n := m) (hy ▸ qy)
      have qc : (q : ℤ) ∣ C := by
        apply hqi.dvd_of_dvd_pow (n := k)
        rcases hz with h | h <;> simpa [h] using qz
      rw [Int.gcd_def, Int.natAbs_natCast, Int.gcd_def] at hg
      exact hq.not_dvd_one (hg ▸ Nat.dvd_gcd (Int.natCast_dvd.mp qa)
        (Nat.dvd_gcd (Int.natCast_dvd.mp qb) (Int.natCast_dvd.mp qc)))
    refine ⟨nx, ny, nz, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, he⟩
    · intro q hq ha hb
      have qa := Int.natCast_dvd.mpr ha
      have qb := Int.natCast_dvd.mpr hb
      apply no q hq qa qb
      apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n := p)
      rw [← he]
      exact dvd_add (dvd_pow qa (by decide)) (dvd_pow qb (by decide))
    · intro q hq ha hc
      have qa := Int.natCast_dvd.mpr ha
      have qc := Int.natCast_dvd.mpr hc
      refine no q hq qa ?_ qc
      apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n := 4)
      rw [show y ^ 4 = z ^ p - x ^ 3 from by omega]
      exact dvd_sub (dvd_pow qc hp.pos.ne') (dvd_pow qa (by decide))
    · intro q hq hb hc
      have qb := Int.natCast_dvd.mpr hb
      have qc := Int.natCast_dvd.mpr hc
      refine no q hq ?_ qb qc
      apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (n := 3)
      rw [show x ^ 3 = z ^ p - y ^ 4 from by omega]
      exact dvd_sub (dvd_pow qc hp.pos.ne') (dvd_pow qb (by decide))
  have orient : casesABC → ∃ x y z : ℤ, primitive x y z ∧
      (x = A ^ r ∨ x = -(A ^ r)) ∧ y = B ^ m ∧ (z = C ^ k ∨ z = -(C ^ k)) := by
    have ea : (A ^ r) ^ 3 = A ^ (3 * r) := by rw [← pow_mul, Nat.mul_comm]
    have eb : (B ^ m) ^ 4 = B ^ (4 * m) := by rw [← pow_mul, Nat.mul_comm]
    have ec : (C ^ k) ^ p = C ^ (p * k) := by rw [← pow_mul, Nat.mul_comm]
    rintro (h | h | h)
    · refine ⟨A ^ r, B ^ m, C ^ k, general _ _ _ (.inl rfl) rfl (.inl rfl) ?_,
        .inl rfl, rfl, .inl rfl⟩
      rw [ea, eb, ec, h]
    · refine ⟨-(A ^ r), B ^ m, C ^ k, general _ _ _ (.inr rfl) rfl (.inl rfl) ?_,
        .inr rfl, rfl, .inl rfl⟩
      rw [show (-(A ^ r)) ^ 3 = -((A ^ r) ^ 3) from (show Odd 3 from ⟨1, rfl⟩).neg_pow _,
        ea, eb, ec]
      omega
    · refine ⟨-(A ^ r), B ^ m, -(C ^ k), general _ _ _ (.inr rfl) rfl (.inr rfl) ?_,
        .inr rfl, rfl, .inr rfl⟩
      rw [show (-(A ^ r)) ^ 3 = -((A ^ r) ^ 3) from (show Odd 3 from ⟨1, rfl⟩).neg_pow _,
        hp.neg_pow, ea, eb, ec]
      omega
  refine ⟨orient, ?_⟩
  intro hr hmod h
  obtain ⟨x, y, z, hpr, hx, _, _⟩ := orient h
  exact (gauss_power A x r hA hr hx).1 (hmod x y z hpr)

namespace BealNodalAux

theorem invariants (d x y z : ℤ) (p : ℕ) (h : x^3+y^4=z^p) :
    let A := 3 * d ^ 2 * x
    let B := -2 * d ^ 3 * y ^ 2
    let c₄ := -48 * A
    let c₆ := -864 * B
    let Δ := -16 * (4 * A ^ 3 + 27 * B ^ 2)
    c₄ = -144 * d ^ 2 * x ∧ c₆ = 1728 * d ^ 3 * y ^ 2 ∧ Δ = -1728 * d ^ 6 * z ^ p := by
  dsimp only
  exact ⟨by ring, by ring, by linear_combination (-1728 * d^6) * h⟩

theorem centralizer (K : Type) [Field K] (a : K) (M : Matrix (Fin 2) (Fin 2) K) :
    let J : Matrix (Fin 2) (Fin 2) K := !![a,1; 0,a]
    M * J = J * M → M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧
      M.det = (M 0 0)^2 ∧ IsSquare M.det := by
  intro J h
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 0 0) h
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 0 1) h
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have h10 : M 1 0 = 0 := by linear_combination -h00
  have hd : M 0 0 = M 1 1 := by linear_combination h01
  have hdet : M.det = (M 0 0)^2 := by rw [Matrix.det_fin_two, h10, ← hd]; ring
  exact ⟨h10, hd, hdet, ⟨M 0 0, hdet.trans (pow_two _)⟩⟩

theorem nonsquares : (¬ IsSquare (2 : ZMod 13)) ∧ (¬ IsSquare (7 : ZMod 13)) ∧
    (¬ IsSquare (8 : ZMod 13)) := by
  unfold IsSquare
  decide +kernel

end BealNodalAux

namespace BealNodalAux

theorem valuation (x z : ℤ) (_hx : x ≠ 0) (hz : z ≠ 0) (hg : Int.gcd x z = 1) :
    let v2j : ℤ := 6 + 3 * (padicValNat 2 x.natAbs : ℤ) - 17 * (padicValNat 2 z.natAbs : ℤ)
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ z.natAbs →
      (¬ ℓ ∣ x.natAbs) ∧ (padicValNat ℓ 1728 : ℤ) - 17 * (padicValNat ℓ z.natAbs : ℤ) ≤ -11) ∧
    v2j ≠ -1 ∧ v2j ≠ -17 := by
  intro v2j
  have hcop : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ z.natAbs → ¬ ℓ ∣ x.natAbs := by
    intro l hp hdz hdx
    have hg' : Nat.gcd x.natAbs z.natAbs = 1 := hg
    exact hp.not_dvd_one (hg' ▸ Nat.dvd_gcd hdx hdz)
  refine ⟨?_, ?_⟩
  · intro l hp hdz
    let _ : Fact l.Prime := ⟨hp⟩
    refine ⟨hcop l hp hdz, ?_⟩
    have ha : multiplicity l (1728 : ℕ) ≤ 6 := by
      by_contra h
      have h7 : 7 ≤ multiplicity l (1728 : ℕ) := by omega
      have hd : l^7 ∣ (1728 : ℕ) := (multiplicity_dvd_iff_le (by decide)).2 h7
      by_cases ht : l = 2
      · subst l
        exact (by decide : ¬ (2:ℕ)^7 ∣ 1728) hd
      · have h3 : 3 ≤ l := by have := hp.two_le; omega
        have hpw : (3:ℕ)^7 ≤ l^7 := Nat.pow_le_pow_left h3 _
        have hd' := Nat.le_of_dvd (by decide : 0 < 1728) hd
        norm_num at hpw
        omega
    have hb : 1 ≤ multiplicity l z.natAbs :=
      one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hz) hdz
    simp only [Nat.padicValNat_def]
    omega
  · dsimp only [v2j]
    simp only [Nat.padicValNat_def]
    by_cases hdz : 2 ∣ z.natAbs
    · have hzero : multiplicity 2 x.natAbs = 0 := multiplicity_eq_zero_of_not_dvd
        (hcop 2 Nat.prime_two hdz)
      rw [hzero]
      omega
    · rw [multiplicity_eq_zero_of_not_dvd hdz]
      omega

end BealNodalAux

namespace BealNodal

theorem nodal : (∀ (q : ℕ) [Fact (Nat.Prime q)] (d x y : ZMod q),
  5 ≤ q → d ≠ 0 → x ≠ 0 → y ≠ 0 → x ^ 3 + y ^ 4 = 0 →
  let r := d * y ^ 2 * x⁻¹
  3 * d ^ 2 * x = -3 * r ^ 2 ∧ -2 * d ^ 3 * y ^ 2 = 2 * r ^ 3 ∧
  (∀ U : ZMod q, U ^ 3 + 3 * d ^ 2 * x * U - 2 * d ^ 3 * y ^ 2 = (U - r) ^ 2 * (U + 2 * r)) ∧
  3 * r = (-3 * d) * (x * y⁻¹) ^ 2 ∧ (IsSquare (3 * r) ↔ IsSquare (-3 * d))) := by
  intro q _ d x y _ _ hx hy h r
  have hr2 : r ^ 2 = -(d ^ 2 * x) := by
    dsimp only [r]
    field_simp
    linear_combination h
  have hr3 : r ^ 3 = -(d ^ 3 * y ^ 2) := by
    rw [pow_succ, hr2]
    dsimp only [r]
    field_simp
  have hr : r = -d * (x * y⁻¹) ^ 2 := by
    dsimp only [r]
    field_simp
    linear_combination h
  have hs : 3 * r = (-3 * d) * (x * y⁻¹) ^ 2 := by rw [hr]; ring
  refine ⟨by rw [hr2]; ring, by rw [hr3]; ring, ?_, hs, ?_⟩
  · intro U
    linear_combination 3 * U * hr2 - 2 * hr3
  · rw [hs]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z * (x * y⁻¹)⁻¹, ?_⟩
      rw [mul_mul_mul_comm, ← hz]
      have hx' := mul_ne_zero hx (inv_ne_zero hy)
      field_simp
    · rintro ⟨z, hz⟩
      exact ⟨z * (x * y⁻¹), by rw [hz, mul_mul_mul_comm z (x * y⁻¹), sq]⟩

end BealNodal

theorem Conjectures.Erdos.Beal3Part4PNodalSignAndV2Exclusion : ((∀ (r m k p : ℕ) (A B C : ℤ), 1 ≤ r → 1 ≤ m → 1 ≤ k → Odd p →
  0 < A → 0 < B → 0 < C → Int.gcd A (Int.gcd B C) = 1 →
  let casesABC := A ^ (3 * r) + B ^ (4 * m) = C ^ (p * k) ∨
    A ^ (3 * r) + C ^ (p * k) = B ^ (4 * m) ∨ B ^ (4 * m) + C ^ (p * k) = A ^ (3 * r)
  let primitive := fun x y z : ℤ => x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    Int.gcd x y = 1 ∧ Int.gcd x z = 1 ∧ Int.gcd y z = 1 ∧ x ^ 3 + y ^ 4 = z ^ p
  (casesABC → ∃ x y z : ℤ, primitive x y z ∧ (x = A ^ r ∨ x = -(A ^ r)) ∧
    y = B ^ m ∧ (z = C ^ k ∨ z = -(C ^ k))) ∧
  (2 ≤ r → (∀ x y z, primitive x y z → x % 8 = 2 ∨ x % 8 = 6) → ¬ casesABC)) ∧
(∀ (A x : ℤ) (r : ℕ), 0 < A → 2 ≤ r → (x = A ^ r ∨ x = -(A ^ r)) →
  (¬ (x % 8 = 2 ∨ x % 8 = 6)) ∧ padicValNat 2 x.natAbs ≠ 1) ∧
(∀ (d x y z : ℤ) (p : ℕ), x ^ 3 + y ^ 4 = z ^ p →
  let A := 3 * d ^ 2 * x
  let B := -2 * d ^ 3 * y ^ 2
  let c₄ := -48 * A
  let c₆ := -864 * B
  let Δ := -16 * (4 * A ^ 3 + 27 * B ^ 2)
  c₄ = -144 * d ^ 2 * x ∧ c₆ = 1728 * d ^ 3 * y ^ 2 ∧ Δ = -1728 * d ^ 6 * z ^ p) ∧
(∀ x z : ℤ, x ≠ 0 → z ≠ 0 → Int.gcd x z = 1 →
  let v2j : ℤ := 6 + 3 * (padicValNat 2 x.natAbs : ℤ) - 17 * (padicValNat 2 z.natAbs : ℤ)
  (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ z.natAbs →
    (¬ ℓ ∣ x.natAbs) ∧ (padicValNat ℓ 1728 : ℤ) - 17 * (padicValNat ℓ z.natAbs : ℤ) ≤ -11) ∧
  v2j ≠ -1 ∧ v2j ≠ -17) ∧
(∀ (q : ℕ) [Fact (Nat.Prime q)] (d x y : ZMod q),
  5 ≤ q → d ≠ 0 → x ≠ 0 → y ≠ 0 → x ^ 3 + y ^ 4 = 0 →
  let r := d * y ^ 2 * x⁻¹
  3 * d ^ 2 * x = -3 * r ^ 2 ∧ -2 * d ^ 3 * y ^ 2 = 2 * r ^ 3 ∧
  (∀ U : ZMod q, U ^ 3 + 3 * d ^ 2 * x * U - 2 * d ^ 3 * y ^ 2 = (U - r) ^ 2 * (U + 2 * r)) ∧
  3 * r = (-3 * d) * (x * y⁻¹) ^ 2 ∧ (IsSquare (3 * r) ↔ IsSquare (-3 * d))) ∧
(∀ (K : Type) [Field K] (a : K) (M : Matrix (Fin 2) (Fin 2) K),
  let J : Matrix (Fin 2) (Fin 2) K := !![a,1; 0,a]
  M * J = J * M → M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ M.det = (M 0 0) ^ 2 ∧ IsSquare M.det) ∧
(¬ IsSquare (2 : ZMod 13)) ∧ (¬ IsSquare (7 : ZMod 13)) ∧ (¬ IsSquare (8 : ZMod 13))) := by
  exact ⟨gauss_orientation, gauss_power, BealNodalAux.invariants, BealNodalAux.valuation,
    BealNodal.nodal, BealNodalAux.centralizer, BealNodalAux.nonsquares⟩

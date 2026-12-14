import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

private lemma first_large {x y u v : ℤ} (hp : Nat.Prime (x*y).natAbs)
    (hq : Nat.Prime (u*v).natAbs) (ho : Odd (x+u)) (ha : 5 ≤ |x+u|) :
    y.natAbs = 1 := by
  rw [Int.natAbs_mul] at hp hq
  rw [← Int.natCast_natAbs] at ha
  obtain ⟨t,ht⟩ := ho
  have hx : x.natAbs ≠ 1 := by
    intro h
    have hu : 2 ∣ u.natAbs := by omega
    have he := (Nat.dvd_prime hq).mp (dvd_mul_of_dvd_left hu v.natAbs)
    have hv : v.natAbs ≠ 0 := by
      have := hq.pos
      intro hz
      simp [hz] at this
    have hle := Nat.le_mul_of_pos_right u.natAbs (Nat.pos_of_ne_zero hv)
    omega
  have he := (Nat.dvd_prime hp).mp (dvd_mul_right x.natAbs y.natAbs)
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (show x.natAbs ≠ 0 by
    intro hz
    have := hp.pos
    simp [hz] at this)) (by simpa using (he.resolve_left hx).symm)


theorem Conjectures.Goldbach.AgfMatUpperTriangularDimTwoOddDiagObstruction : (by
  classical
  exact ∀ a b d : ℤ,
    Odd a → Odd d → 5 ≤ |a| → 5 ≤ |d| →
    ¬ ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      X 1 0 = 0 ∧ Y 1 0 = 0 ∧
      X.det.natAbs.Prime ∧ Y.det.natAbs.Prime ∧
      X + Y = Matrix.of ![![a, b], ![0, d]]) := by
  rintro a b d ha hd hA hD X
  obtain ⟨X,Y,hx,hy,hp,hq,he⟩ := X
  rw [Matrix.det_fin_two,hx,mul_zero,sub_zero] at hp
  rw [Matrix.det_fin_two,hy,mul_zero,sub_zero] at hq
  have h1 : X 0 0 + Y 0 0 = a := congrArg (fun M => M 0 0) he
  have h2 : X 1 1 + Y 1 1 = d := congrArg (fun M => M 1 1) he
  have h3 := first_large hp hq (h1.symm ▸ ha) (h1.symm ▸ hA)
  rw [add_comm] at h1
  have h4 := first_large hq hp (h1.symm ▸ ha) (h1.symm ▸ hA)
  rw [← Int.natCast_natAbs] at hD
  omega

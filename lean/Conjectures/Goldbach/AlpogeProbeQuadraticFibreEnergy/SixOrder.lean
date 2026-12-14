import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

/-! Clearing the common denominator uv orders the three positive roots.
Deleting primes dividing the product below separates all six signed roots. -/
namespace ProbeSieve

def badProduct (u v a b c : ℕ) : ℕ :=
  2*u*v*a*b*c*(b-a)*(c-a)*(c-b)*(b+a)*(c+a)*(c+b)

theorem bad_bounds {N u v h : ℕ} (hn : 10 ≤ N) (hb : ValidBase N u v h) :
    let a := (N-h*v)*v
    let b := (N+h*v)*v
    let c := (N+h*u)*u
    a < b ∧ b < c ∧ 0 < badProduct u v a b c ∧ badProduct u v a b c ≤ N^100 := by
  obtain ⟨hv, hvu, hu2, hh, hhu⟩ := hb
  have hu := lt_trans hv hvu
  have hun : u ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) u).trans hu2
  have hhv := Nat.mul_lt_mul_of_pos_left hvu hh
  have hhv0 := Nat.mul_pos hh hv
  let a := (N-h*v)*v
  let b := (N+h*v)*v
  let c := (N+h*u)*u
  have ha : 0 < a := Nat.mul_pos (Nat.sub_pos_of_lt (hhv.trans hhu)) hv
  have hab : a < b := Nat.mul_lt_mul_of_pos_right (by omega) hv
  have hbc : b < c := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add_left hhv N) hv) (Nat.mul_le_mul_left _ hvu.le)
  refine ⟨hab, hbc, ?_, ?_⟩
  · change 0 < badProduct u v a b c
    have hac := hab.trans hbc
    have hb0 := ha.trans hab
    have hc0 := ha.trans hac
    have hba := Nat.sub_pos_of_lt hab
    have hca := Nat.sub_pos_of_lt hac
    have hcb := Nat.sub_pos_of_lt hbc
    unfold badProduct
    positivity
  change badProduct u v a b c ≤ _
  have hc : c ≤ 2*N*N := Nat.mul_le_mul (by omega) hun
  have hh' : 2*c ≤ N^3 := by
    calc
      2*c ≤ 2*(2*N*N) := Nat.mul_le_mul_left 2 hc
      _ = 4 * N^2 := by ring
      _ ≤ N * N^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hn' : N ≤ N^3 := Nat.le_self_pow (by decide : 3 ≠ 0) N
  let R := N^3
  calc
    badProduct u v a b c ≤ R*R*R*R*R*R*R*R*R*R*R*R := by
      unfold badProduct
      gcongr <;> dsimp only [R] <;> omega
    _ = N^36 := by dsimp only [R]; ring
    _ ≤ N^100 := Nat.pow_le_pow_right (by omega) (by decide)

end ProbeSieve

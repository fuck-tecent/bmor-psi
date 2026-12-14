import Mathlib

-- Zhe Wei (nabla), Higgsinos/goldbach 8e970333, SpectralChen/FixedReflection.lean

namespace Conjectures.Goldbach.ZwsMatrixAux

theorem kernel {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a)
    (b : ZMod N) (x y : ℝ) :
    (∑ χ : DirichletCharacter ℂ N,
      χ (-1) * ((x : ℂ) * star (χ a)) * star ((y : ℂ) * star (χ b))) =
    if a = -b then (N.totient : ℂ) * x * y else 0 := by
  classical
  have hs (χ : DirichletCharacter ℂ N) : star (χ a) = χ a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  calc
    _ = (∑ χ : DirichletCharacter ℂ N, χ a⁻¹ * χ (-b)) * x * y := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      have hy : star (y : ℂ) = (y : ℂ) := Complex.conj_ofReal y
      rw [star_mul, star_star, hy, hs, ← neg_one_mul b, map_mul]
      ring
    _ = _ := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      split <;> simp

end Conjectures.Goldbach.ZwsMatrixAux


theorem Conjectures.Goldbach.ZwsMatrix : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N],
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re = (N.totient : ℝ)*R N) := by
  classical
  intro P I R J D N hN W
  have main : (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)) =
      (N.totient : ℂ) * (R N : ℂ) := by
    change _ = (N.totient : ℂ) * (((I N).filter (fun p => p.Prime ∧ P (N-p))).card : ℂ)
    rw [← Finset.sum_boole, Finset.mul_sum]
    dsimp only [W]
    simp only [star_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr, h1, h2, hc⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpr
    have hpos := NeZero.pos N
    have hr : N-p ∈ I N := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by omega, by omega,
        (Nat.coprime_self_sub_left hlt.le).mpr hc⟩
    have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    rw [Finset.sum_comm]
    trans ∑ m ∈ I N, if m = N-p then (N.totient : ℂ) * J m * D p else 0
    · refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hmr, _, _, hmc⟩ := Finset.mem_filter.mp hm
      have hu := (ZMod.isUnit_iff_coprime m N).mpr hmc
      have he : ((m : ZMod N) = -(p : ZMod N)) ↔ m = N-p := by
        have ht : ((N-p : ℕ) : ZMod N) = -(p : ZMod N) := by
          rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub]
        rw [← ht]
        constructor
        · intro h
          simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hmr),
            ZMod.val_natCast_of_lt hrlt] using congrArg ZMod.val h
        · exact fun h => congrArg Nat.cast h
      rw [Conjectures.Goldbach.ZwsMatrixAux.kernel hu (p : ZMod N) (J m) (D p), if_congr he rfl rfl]
    · rw [Finset.sum_ite_eq', if_pos hr]
      by_cases hp' : p.Prime <;> by_cases hP : P (N-p) <;> simp [J, D, hp', hP]
  rw [main]
  simp

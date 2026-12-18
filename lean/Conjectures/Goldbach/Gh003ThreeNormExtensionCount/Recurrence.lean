import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Euler

namespace GHThree
noncomputable section
open PowerSeries

def quad (b c : ℂ) : PowerSeries ℂ := 1 + C b * X + C c * X ^ 2

def pair (b c : ℂ) (n : ℕ) : ℂ × ℂ :=
  Nat.rec (motive := fun _ => ℂ × ℂ) (-2,b)
    (fun _ v => (v.2,-b*v.2-c*v.1)) n

lemma rec_coeff (b c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    coeff k (X * derivative (quad b c) * (quad b c)⁻¹) = (pair b c k).1 := by
  let R := X * derivative (quad b c) * (quad b c)⁻¹ - (1 + 1)
  have h0 : constantCoeff (quad b c) ≠ 0 := by simp [quad]
  have hd : derivative (quad b c) = C b + C (c * 2) * X := by
    unfold quad
    rw [map_add, map_add, derivative_C_mul_X_sq]
    simp
  have he : R + C b * (X * R) + C c * (X * (X * R)) =
      -(1 + 1) - C b * X := by
    calc
      _ = R * quad b c := by unfold quad; ring
      _ = X * derivative (quad b c) - (1 + 1) * quad b c := by
        dsimp [R]
        rw [sub_mul, mul_assoc, PowerSeries.inv_mul_cancel _ h0, mul_one]
      _ = _ := by
        rw [hd, map_mul, map_ofNat]
        unfold quad
        ring
  have hr0 : coeff 0 R = -2 := by
    have h := congrArg (coeff 0) he
    simp at h ⊢
    rw [h]
    ring
  have hr1 : coeff 1 R = b := by
    have h := congrArg (coeff 1) he
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_one_X, coeff_one, hr0] at h
    norm_num at h
    linear_combination h
  have hr (n : ℕ) : coeff (n+2) R = -b * coeff (n+1) R - c * coeff n R := by
    have h := congrArg (coeff (n+2)) he
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_succ_X_mul, coeff_X,
      coeff_one, Nat.succ_ne_zero, Nat.succ.injEq, ↓reduceIte] at h
    linear_combination h
  have hp : ∀ n : ℕ, pair b c n = (coeff n R, coeff (n+1) R) := by
    intro n
    induction n with
    | zero => rw [hr0, hr1]; rfl
    | succ n ih =>
      change ((pair b c n).2, -b * (pair b c n).2 - c * (pair b c n).1) = _
      rw [ih, hr n]
  rw [hp]
  simp [R, show k ≠ 0 by omega]

lemma rec_sum {F : Type} [Field F] [Fintype F] (w : Polynomial F →* ℂ) (b c : ℂ)
    (h1 : Lcoeff w 1 = b) (h2 : Lcoeff w 2 = c) (hz : ∀ n, 3 ≤ n → Lcoeff w n = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ P ∈ irredMonicsDividing F k, (P.natDegree : ℂ) * w P ^ (k / P.natDegree)) =
      (pair b c k).1 := by
  rw [← rec_coeff b c hk]
  symm
  apply log_coeff hk w
  · simp [quad]
  intro n
  match n with
  | 0 => simp [Lcoeff, monicOfVec, quad]
  | 1 => simp [quad, h1]
  | 2 => simp [quad, h2]
  | n+3 => simp [quad, hz _ (by omega : 3 ≤ n + 3)]

end
end GHThree

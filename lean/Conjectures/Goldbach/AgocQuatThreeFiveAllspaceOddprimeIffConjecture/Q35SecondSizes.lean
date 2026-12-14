import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35SecondRaw
import Conjectures.Goldbach.AgocQuatThreeFiveAllspaceOddprimeIffConjecture.Q35FirstBV

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q35.Second
open Finset Filter Q35MaxCore
open scoped Classical
noncomputable section

lemma Xupper (D W T : ℕ) :
    (selbergScale D (W*T^2):ℝ) ≤ 3*(D:ℝ)*(W:ℝ)*(T:ℝ)^2 := by
  simp only [mul_assoc]
  exact_mod_cast scale_right D (W*T^2)

lemma log_bound (D W T : ℕ) (ht : 12*D*W+2 ≤ T) :
    Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2) ≤ 3 * L T := by
  have htr : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hxp : 0 < 4*(selbergScale D (W*T^2):ℝ)+2 := by positivity
  have htu : 12*(D:ℝ)*W+2 ≤ T := by exact_mod_cast ht
  have hx' : 4*(selbergScale D (W*T^2):ℝ)+2 ≤ (2*(T:ℝ))^3 := by
    calc
      _ ≤ (12*(D:ℝ)*W+2)*(T:ℝ)^2 := by linarith only [Xupper D W T,one_le_pow₀ (n := 2) htr]
      _ ≤ (T:ℝ)*(T:ℝ)^2 := mul_le_mul_of_nonneg_right htu (sq_nonneg _)
      _ ≤ _ := by linarith only [show 0 ≤ (T:ℝ)^3 by positivity]
  have h := Real.log_le_log hxp hx'
  rw [Real.log_pow] at h
  simpa [L] using h

lemma floor_half {a b : ℝ} (ha : 1 ≤ a) (hb : 2 * a ≤ b) : a ≤ (⌊b⌋₊:ℝ) := by
  linarith only [ha,hb,Nat.lt_floor_add_one b]

lemma floor_410 {x : ℝ} (hl : 2 ≤ x) {k : ℕ} (hk : 411 ≤ k) :
    x ^ 410 ≤ (⌊x^k⌋₊:ℝ) := by
  have hl' : 1 ≤ x := by linarith
  have hp : 1 ≤ x ^ 410 := one_le_pow₀ hl'
  have h1 : 2 * x ^ 410 ≤ x ^ k := by
    calc
      _ ≤ x * x ^ 410 := mul_le_mul_of_nonneg_right hl (by linarith only [hp])
      _ = x ^ (410+1) := (pow_succ' _ _).symm
      _ ≤ x ^ k := pow_le_pow_right₀ hl' hk
  exact floor_half hp h1

lemma H_lower {T : ℕ} (hl : 2 ≤ L T) : L T ^ 410 ≤ (H T:ℝ) := by
  unfold H
  exact floor_410 hl (by decide : 411 ≤ 1000)

def M (D W A : ℕ) (C : ℝ) :=
  Real.sqrt (5*(W:ℝ)*(C*(D*A)*(3*(D:ℝ)*W)*3^6))

lemma root_error (D W A T : ℕ) (C : ℝ) (hC : 0 < C)
    (hl : 2 ≤ L T) (ht : 12*D*W+2 ≤ T) :
    Real.sqrt ((5*(↑(W*T^2) : ℝ)*(L T^2)^2) *
      (C * (↑(D*A*H T) : ℝ) * (selbergScale D (W*T^2) : ℝ) *
        (Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2)) ^ 6)) ≤
      M D W A C * H T * (T:ℝ)^2 / L T ^ 200 := by
  have hm : 0 ≤ M D W A C := Real.sqrt_nonneg _
  have hlp : 0 < L T := by linarith
  have hx := Xupper D W T
  have hlog : 0 ≤ Real.log (4 * (selbergScale D (W*T^2) : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (selbergScale D (W*T^2))])
  have hlb := log_bound D W T ht
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hs : (M D W A C)^2 = 5*(W:ℝ)*(C*(D*A)*(3*(D:ℝ)*W)*3^6) := by
    unfold M
    exact Real.sq_sqrt (by positivity)
  calc
    _ ≤ 5*(↑(W*T^2):ℝ)*(L T^2)^2 *
        (C * (↑(D*A*H T) : ℝ) * (3*(D:ℝ)*W*(T:ℝ)^2) * (3*L T)^6) *
        (L T^200)^2 := by gcongr
    _ = (M D W A C)^2 * (T:ℝ)^4 * H T * L T ^ 410 := by
      rw [hs]
      push_cast
      ring
    _ ≤ (M D W A C)^2 * (T:ℝ)^4 * H T * H T :=
      mul_le_mul_of_nonneg_left (H_lower hl) (by positivity)
    _ = _ := by ring

lemma power_error (D W T : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hl : 2 ≤ L T) (hp : L T ^ 1000 ≤ (T:ℝ)) :
    (H T:ℝ) * (L T ^ 2 * (K * Real.sqrt (6*((D:ℝ)*↑(W*T^2:ℕ))))) ≤
      (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ)^2 / L T ^ 200 := by
  have hlp : 0 < L T := by linarith
  have ht : L T ^ 202 ≤ (T:ℝ) := (pow_le_pow_right₀ (by linarith : 1 ≤ L T)
    (by decide : 202 ≤ 1000)).trans hp
  have he : 6*((D:ℝ)*↑(W*T^2:ℕ)) = 6*(D:ℝ)*W*(T:ℝ)^2 := by push_cast; ring
  rw [he,Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _),
    le_div_iff₀ (by positivity)]
  calc
    _ = (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ) * L T ^ 202 := by ring
    _ ≤ (K * Real.sqrt (6*(D:ℝ)*W)) * H T * (T:ℝ) * T :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end
end Q35.Second

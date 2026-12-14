import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.FourierPoly
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales

/-! The two error terms at the common scale used for the cluster construction. -/
noncomputable section
namespace FixedCluster
open Finset PrimeMid
variable {X b t : ℕ} {A : Finset ℤ} {C ε δ : ℝ} {f : ℤ → ℝ} {E : Finset ℕ}

private theorem one_le_input (hs : 100 ≤ scale X) : 1 ≤ X := by
  have h : (1:ℝ) ≤ X := by linarith [scale_linear hs]
  exact_mod_cast h

private theorem one_le_level (hs : 100 ≤ scale X) : 1 ≤ lev X := by
  apply Nat.le_floor
  norm_num
  linarith

private theorem sqrt_weight {S : Finset ℕ} {g : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ n ∈ S, |g n| ≤ B) :
    Real.sqrt (∑ n ∈ S, g n ^ 2) ≤ B * Real.sqrt S.card := by
  have hsum : (∑ n ∈ S, g n ^ 2) ≤ B^2 * S.card := by
    calc
      _ ≤ ∑ _n ∈ S, B^2 := by
        refine sum_le_sum fun n hn => ?_
        rw [← sq_abs (g n)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg n hn) _
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB] at this

theorem Transfer.poly_interval_scaled (h : Transfer X) (hs : 100 ≤ scale X)
    (hI : (X:ℝ)^(39/40:ℝ) * ((Nat.log 2 (3*X):ℝ) + 2) ≤ (X:ℝ)^(98/100:ℝ))
    (hb : b < wh X) (ht : t + 2 * X / 5 ≤ 3 * X)
    (hf : Poly (cut X) ((lev X)^2) A C ε f) (hC : C ≤ cut X) (he : ε ≤ 1) :
    |∑ n ∈ starts X (wh X) b, f n * (w (n+t) - model (radius X) (n+t))| ≤
      ((starts X (wh X) b).card : ℝ) / 4 := by
  have hs1 : 1 ≤ scale X := by linarith
  have hs0 : 0 < scale X := by linarith
  have h98 : (X : ℝ)^(98/100:ℝ) = scale X ^ 980 := by
    rw [scale_pow]
    norm_num
  have hcard := starts_many (one_le_input hs) hs hb
  refine (h.poly_interval (L := X/3) (U := 2*X/5) (t := t) (by omega) (wh_pos X) b hf
    (one_le_level hs) hC he).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_assoc (3 * (lev X:ℝ)^6)]
  calc
    _ ≤ 3 * scale X ^ 6 * ((X:ℝ)^(98/100:ℝ)) * 4 := by
      gcongr
      exact lev_le_scale X
    _ = 12 * (scale X)^986 := by
      rw [h98, show (986:ℕ) = 6 + 980 from rfl, pow_add]
      ring
    _ ≤ scale X * (scale X)^986 := by gcongr; linarith
    _ = (scale X)^987 := (pow_succ' _ _).symm
    _ ≤ (scale X)^998 := pow_le_pow_right₀ hs1 (by decide)
    _ ≤ _ := hcard

theorem Transfer.poly_bilinear_scaled (h : Transfer X) (hs : 100 ≤ scale X)
    (hd : 0 < δ) (hd' : 12 ≤ δ * scale X) (hb : b < wh X)
    (hE : E ⊆ Icc X (2*X)) (hE' : (scale X)^998 ≤ (E.card:ℝ))
    (ht : ∀ N ∈ E, ∀ n ∈ starts X (wh X) b, n+t < N)
    (g : ℕ → ℝ) (hg : ∀ n ∈ starts X (wh X) b, |g n| ≤ 3 * (lev X:ℝ)^4)
    (hf : Poly (cut X) ((lev X)^2) A C ε f) (hC : C ≤ cut X) (he : ε ≤ 1) :
    |∑ N ∈ E, ∑ n ∈ starts X (wh X) b,
      g n * f ((N:ℤ) - n) * (w (N-n-t) - model (radius X) (N-n-t))| ≤
      δ * E.card * (starts X (wh X) b).card := by
  let S := starts X (wh X) b
  have hs1 : 1 ≤ scale X := by linarith
  have hs0 : 0 < scale X := by linarith
  have h975 : (X:ℝ) ^ (39/40:ℝ) = scale X ^ 975 := by
    rw [scale_pow]
    norm_num
  have hcard : (scale X)^998 ≤ (S.card : ℝ) := starts_many (one_le_input hs) hs hb
  have hprod : (scale X)^998 ≤ Real.sqrt E.card * Real.sqrt S.card := by
    calc
      _ = Real.sqrt ((scale X)^998) * Real.sqrt ((scale X)^998) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hE') (Real.sqrt_le_sqrt hcard)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcoeff : 3 * (lev X:ℝ)^6 * (X:ℝ)^(39/40:ℝ) * (3 * (lev X:ℝ)^4) ≤
      δ * (Real.sqrt E.card * Real.sqrt S.card) := by
    rw [h975]
    calc
      _ ≤ 3 * scale X ^ 6 * scale X ^ 975 * (3 * scale X ^ 4) := by
        have hlev := lev_le_scale X
        gcongr
      _ = 9 * scale X ^ 985 := by
        rw [show (985:ℕ) = 6 + 975 + 4 from rfl, pow_add, pow_add]
        ring
      _ ≤ (δ * scale X) * scale X ^ 985 := by gcongr; linarith
      _ = δ * scale X ^ 986 := by rw [pow_succ' _ 985, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hs1 (by decide : (986:ℕ) ≤ 998)).trans hprod) hd.le
  have hnorm := sqrt_weight (show 0 ≤ 3 * (lev X:ℝ)^4 by positivity) hg
  refine (h.poly_bilinear hE ht g hf (one_le_level hs) hC he).trans ?_
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  calc
    _ = (3 * (lev X:ℝ)^6 * (X:ℝ)^(39/40:ℝ) * (3 * (lev X:ℝ)^4)) *
          (Real.sqrt E.card * Real.sqrt S.card) := by unfold S; ring
    _ ≤ δ * (Real.sqrt E.card * Real.sqrt S.card) * (Real.sqrt E.card * Real.sqrt S.card) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = δ * E.card * S.card := by
      rw [mul_assoc δ, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]

end FixedCluster

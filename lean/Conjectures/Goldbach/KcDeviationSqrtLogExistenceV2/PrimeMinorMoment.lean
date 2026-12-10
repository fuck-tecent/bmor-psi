import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.MinorMoment

open Finset MeasureTheory

noncomputable section

namespace KcSqrtLogArcs

def psi (H x : ℝ) (a q : ℕ) : ℝ := q + H*|(q : ℝ)*(2*x)-a|

theorem mem_major_psi {H x : ℝ} {a q : ℕ} (hH : 0 < H)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : 1 ≤ q) (ha : a ≤ 2*q) :
    x ∈ major H (psi H x a q) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpos : 0 ≤ H*|(q : ℝ)*(2*x)-a| := mul_nonneg hH.le (abs_nonneg _)
  apply mem_major (a := a) (q := 2*q) hx (by omega) _ ha
  · push_cast
    have he : x - (a : ℝ)/(2*q) = ((q:ℝ)*(2*x)-a)/(2*q) := by field_simp
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*(q:ℝ))]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    dsimp only [psi]
    field_simp
    nlinarith [mul_nonneg (abs_nonneg ((q:ℝ)*2*x-a)) hH.le]
  · dsimp only [psi]; push_cast; linarith

def primes (Y : ℝ) : Finset ℕ := (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter Nat.Prime

def primeSum (Y : ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  ∑ r ∈ primes Y, Complex.exp (((2*Real.pi*(2*(r:ℝ)^d*x) : ℝ) : ℂ)*Complex.I)

theorem continuous_primeSum (Y : ℝ) (d : ℕ) : Continuous (primeSum Y d) := by
  unfold primeSum
  fun_prop

theorem prime_minor_moment {Y P Z A δ θ : ℝ} {d s : ℕ}
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hs : 3 ≤ θ*s)
    (happrox : ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ a q : ℕ, 1 ≤ q ∧ a ≤ 2*q ∧
      (Z < psi (Y^d) x a q → ‖primeSum Y d x‖ ≤ A*δ) ∧
      (psi (Y^d) x a q ≤ Z → ‖primeSum Y d x‖ ≤ A*(psi (Y^d) x a q ^ (-θ) + δ))) :
    (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s) ≤
      (2*A*δ)^s + 512*(2*A)^s*P^(2-θ*s)/Y^d := by
  have hH := pow_pos hY d
  apply minor_moment_of_pointwise hH hP (by positivity) (by positivity) hs s _ (continuous_primeSum Y d)
  intro x hx
  obtain ⟨a, q, hq, ha, hfar, hnear⟩ := happrox x hx.1
  set ψ := psi (Y^d) x a q
  have hmem : x ∈ major (Y^d) ψ := mem_major_psi hH hx.1 hq ha
  have hψP : P < ψ := lt_of_not_ge fun h => hx.2 (major_mono hH h hmem)
  by_cases hz : Z < ψ
  · left
    exact pow_le_pow_left₀ (norm_nonneg _) ((hfar hz).trans (by nlinarith [mul_nonneg hA hδ])) _
  have h := hnear (le_of_not_gt hz)
  by_cases hsmall : ψ^(-θ) ≤ δ
  · left
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (by nlinarith [mul_le_mul_of_nonneg_left hsmall hA])) _
  right
  refine ⟨ψ, hψP.le, le_of_not_gt hz, hmem, ?_⟩
  have hbound : ‖primeSum Y d x‖ ≤ (2*A)*ψ^(-θ) :=
    h.trans (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hA])
  have hp := pow_le_pow_left₀ (norm_nonneg _) hbound s
  rw [mul_pow, ← Real.rpow_natCast (ψ^(-θ)), ← Real.rpow_mul (hP.trans hψP).le, neg_mul] at hp
  exact hp

end KcSqrtLogArcs

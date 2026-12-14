import Mathlib
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellFinish
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.SetupEq
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.SetupOK

/-!
The pointwise estimate uses two applications of Cauchy-Schwarz. In the
first, complete the progression variable with a triangular weight. Its
Fourier coefficients control the total error of replacing a smooth phase
by the value on a short interval. In the second, complete the inner
square before partitioning the row parameter. The remaining bilinear
estimate uses the second and fourth additive energies of reciprocal
sets, projected to smaller moduli and then averaged by divisor counting.

Throughout, X is the 60000th root of x. The proof works for an arbitrary
subset of the n interval and keeps the four bounded weights independent.
-/

open Finset
noncomputable section
namespace Slope

open Filter

private theorem pair_count {X : ℝ} (hX : 1000000 ≤ X) (N : ℕ)
    (F : ℕ → ℕ → ℝ)
    (h : ∀ a ∈ dir X N, ∀ b ∈ (dir X N).erase a, F a b ≤ X^50999) :
    (∑ a ∈ dir X N, ∑ b ∈ (dir X N).erase a, F a b) ≤ 4 * X^9000 * X^59999 := by
  have hx : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1000000).trans hX
  have hcard : ((dir X N).card:ℝ) ≤ 2*X^9000 :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (dy_card (by positivity))
  have hb (a : ℕ) (ha : a ∈ dir X N) :
      (∑ b ∈ (dir X N).erase a, F a b) ≤ 2*X^9000 * X^50999 := by
    refine (sum_le_card_nsmul _ _ _ (h a ha)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr card_erase_le).trans hcard) (by positivity)
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  calc
    _ ≤ 2*X^9000 * (2*X^9000 * X^50999) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4*X^9000 * (X^9000 * X^50999) := by ring
    _ = _ := by rw [← pow_add]

private theorem window_aux {X R P A B M x : ℝ} (hR : 0 < R) (hRX : R ≤ X)
    (hP : 0 < P) (hA : 0 ≤ A) (hp : P*A*X = x) (hB : P*B = x*X)
    (hl : x/R ≤ P*M) (hu : P*M ≤ R*x) : A ≤ M ∧ M ≤ B := by
  have hx : 0 ≤ x := hp ▸ mul_nonneg (mul_nonneg hP.le hA) (hR.le.trans hRX)
  constructor
  · refine le_of_mul_le_mul_left (le_trans ?_ hl) hP
    rw [le_div_iff₀ hR]
    exact (mul_le_mul_of_nonneg_left hRX (mul_nonneg hP.le hA)).trans_eq hp
  · refine le_of_mul_le_mul_left (hu.trans ?_) hP
    rw [hB, mul_comm x]
    exact mul_le_mul_of_nonneg_right hRX hx

private theorem length_window {X R M : ℝ} (hX : 1000000 ≤ X) (hR : 1 ≤ R)
    (hRX : R ≤ X) (hl : X^60000/R ≤ X^20000*M) (hu : X^20000*M ≤ R*X^60000) :
    X^39999 ≤ M ∧ M ≤ X^40001 := by
  have hx : 0 < X := (by norm_num : (0:ℝ) < 1000000).trans_le hX
  refine window_aux (by linarith) hRX (pow_pos hx _) (pow_nonneg hx.le _) ?_ ?_ hl hu
  · rw [← pow_add, ← pow_succ]
  · rw [← pow_add, ← pow_succ]

private theorem fixed_power {x : ℕ} (t : ℝ) (k : ℕ) (ht : t = (1/60000:ℝ) * k) :
    (x:ℝ)^t = ((x:ℝ)^(1/60000:ℝ))^k := by
  rw [ht, Real.rpow_mul_natCast (by positivity)]

end Slope
end

open Slope Filter

theorem Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving : (by
  classical
  exact
    let dy := fun Y : ℝ => (Finset.Icc 1 ⌊2*Y⌋₊).filter (fun n : ℕ => Y < (n : ℝ))
    ∀ R : ℝ, 1 ≤ R → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ M : ℝ,
    let N := 2*x
    let P := (x : ℝ)^(1/3 : ℝ)
    let Q := (x : ℝ)^(6641/20000 : ℝ)
    let T := (x : ℝ)^(21/125 : ℝ)
    let B := (x : ℝ)^(3/20 : ℝ)
    (x : ℝ)/R ≤ P*M → P*M ≤ R*x →
    ∀ (g α β : ℕ → ℕ → ℕ → ℂ) (l : ℕ → ℕ → ℂ),
      (∀ a b j, ‖g a b j‖ ≤ 1 ∧ ‖α a b j‖ ≤ 1 ∧ ‖β a b j‖ ≤ 1) →
      (∀ b s, ‖l b s‖ ≤ 1) →
      let S := (dy B).filter (fun a => a.Prime ∧ Nat.Coprime a N)
      let E := fun a b : ℕ =>
        let A : ℤ := (N : ℤ)*((b : ℤ)-a)
        ∑ q ∈ (dy Q).filter (fun q => a ∣ q),
          ∑ s ∈ (dy T).filter (fun s => s.Prime ∧ Nat.Coprime s N ∧
              Int.gcd ((q*s : ℕ) : ℤ) ((b : ℤ)*A) = 1),
            ∑ n ∈ (dy P).filter (fun n => (x : ℝ)^(1/50 : ℝ) ≤ (n.minFac : ℝ)),
              ∑ m ∈ dy M,
                g a b q*l b s*α a b n*β a b m*
                  ((if ((q*s : ℕ) : ℤ) ∣ (b : ℤ)*n*m-A then 1 else 0) -
                    (if (q : ℤ) ∣ (b : ℤ)*n*m-A then (s : ℂ)⁻¹ else 0))
      (∑ a ∈ S, ∑ b ∈ S.erase a, ‖E a b‖) ≤ C * B * (x : ℝ)^(1-δ)) := by
  classical
  intro dy₀ R hR
  refine ⟨4, 1/60000, by norm_num, by norm_num, ?_⟩
  have ht : Tendsto (fun x : ℕ => (x:ℝ)^(1/60000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/60000)).comp tendsto_natCast_atTop_atTop
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp
    ((ht.eventually (eventually_ge_atTop (1000000:ℝ))).and
      ((ht.eventually (eventually_ge_atTop R)).and (ht.eventually tau_eventually)))
  refine ⟨max x₀ 2, le_max_right _ _, ?_⟩
  intro x hx M N P Q T B hlo hhi g α β l hg hl
  let X := (x:ℝ)^(1/60000:ℝ)
  obtain ⟨hX, hRX, hτ⟩ := h₀ x ((le_max_left _ _).trans hx)
  have hx' : (x:ℝ) = X^60000 :=
    (Real.rpow_one _).symm.trans (fixed_power (x := x) 1 60000 (by norm_num))
  have hN : (N:ℝ) = 2*X^60000 := by unfold N; rw [Nat.cast_mul, Nat.cast_ofNat, hx']
  have hP : P = X^20000 := fixed_power (x := x) _ _ (by norm_num)
  have hQ : Q = X^19923 := fixed_power (x := x) _ _ (by norm_num)
  have hT : T = X^10080 := fixed_power (x := x) _ _ (by norm_num)
  have hB : B = X^9000 := fixed_power (x := x) _ _ (by norm_num)
  have hδ := fixed_power (x := x) (1 - 1/60000) 59999 (by norm_num)
  rw [hP, hx'] at hlo hhi
  obtain ⟨hM,hM'⟩ := length_window hX hR hRX hlo hhi
  rw [hP, hQ, hT, hB, hδ]
  let Y := (Slope.dy (X^20000)).filter fun n => (x:ℝ)^(1/50:ℝ) ≤ (n.minFac:ℝ)
  refine pair_count hX N (fun a b => ‖original X M N a b Y (g a b) (l b) (α a b) (β a b)‖) ?_
  intro a ha b hb
  rw [total_eq hX ha]
  exact Slope.Data.total_bound (setup_ok hX hτ hM hM' hN ha hb (filter_subset _ _)
    (g a b) (l b) (α a b) (β a b) (fun j => (hg a b j).1) (hl b)
    (fun j => (hg a b j).2.1) (fun j => (hg a b j).2.2))

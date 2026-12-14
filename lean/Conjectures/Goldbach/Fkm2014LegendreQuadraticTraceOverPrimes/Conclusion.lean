import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Trace
import Conjectures.Goldbach.Fkm2014LegendreQuadraticTraceOverPrimes.Exponents
import Conjectures.Goldbach.VinogradovThreePrimes

namespace Fkm2014
open Finset OAI.Problem337

private lemma trace_identity (p X : ℕ) [Fact p.Prime] (a : ℤ) :
    |∑ n ∈ Icc 1 X, ArithmeticFunction.vonMangoldt n *
      ((jacobiSym ((n:ℤ)*((n:ℤ)+a)) p : ℤ) : ℝ)| =
    ‖Vaughan.weightedSum (Ioc 0 X) (weight p a) ArithmeticFunction.vonMangoldt‖ := by
  simp_rw [jacobi_eq, Vaughan.positive_interval]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  unfold Vaughan.weightedSum weight
  push_cast
  rfl

private lemma weighted_trivial {p : ℕ} [Fact p.Prime] (X : ℕ) (a : ℤ) :
    ‖Vaughan.weightedSum (Ioc 0 X) (weight p a) ArithmeticFunction.vonMangoldt‖ ≤
      (Real.log 4+4)*(X:ℝ) := by
  unfold Vaughan.weightedSum
  have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hψ
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun n => ArithmeticFunction.vonMangoldt n) ?_).trans ?_)
  · intro n _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_weight a n)
  · refine (sum_le_sum_of_subset_of_nonneg (t := Icc 0 X) ?_
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans hψ
    intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp hn).2⟩

def LargeBound (δ D : ℝ) : Prop :=
  ∀ (p X : ℕ) [Fact p.Prime], 3≤p → 1<X → X≤p → (p:ℝ)^(3/4:ℝ)≤X →
  ∀ a : ℤ, a.natAbs.Coprime p →
    ‖Vaughan.weightedSum (Ioc 0 X) (weight p a) ArithmeticFunction.vonMangoldt‖ ≤
      D*((p:ℝ)^δ)^5*scale p X

lemma finish (bound : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 < D ∧ LargeBound δ D) :
  ∀ (η : ℝ), 0 < η → η < (1 : ℝ) / 24 →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p X : ℕ) (h : ℤ),
      Nat.Prime p → 3 ≤ p → Nat.Coprime h.natAbs p →
      1 ≤ X → X ≤ p →
      |∑ n ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt n *
            ((jacobiSym ((n : ℤ) * ((n : ℤ) + h)) p : ℤ) : ℝ)| ≤
        C * (X : ℝ) * ((1 + (p : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 12)) *
          ((p : ℝ) ^ (-(η / 2))) := by
  intro η _ hη
  let δ := (1/24-η)/10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨D,hD,hh⟩ := bound δ hδ
  let C := max D (Real.log 4+4)
  have hDC : D ≤ C := le_max_left ..
  have hDC' : Real.log 4+4 ≤ C := le_max_right ..
  have hC : 0<C := hD.trans_le hDC
  refine ⟨C,hC,?_⟩
  intro p X h hp hp3 ha hX hXp
  let _ : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hp0 : 0 < (p:ℝ) := by positivity
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx0 : 0 < (X:ℝ) := zero_lt_one.trans_le hx1
  have ht := scale_nonneg hp0.le hx0.le
  have hy : 1 ≤ ((p:ℝ)^δ)^5 := one_le_pow₀ (Real.one_le_rpow hp1 hδ.le)
  rw [trace_identity]
  calc
    _ ≤ C*((p:ℝ)^δ)^5*scale p X := by
      by_cases hsmall : (X:ℝ) ≤ (p:ℝ)^(3/4:ℝ)
      · refine (weighted_trivial X h).trans ?_
        apply mul_le_mul (hDC'.trans (le_mul_of_one_le_right hC.le hy))
          (small_scale hp0 hx0 hsmall) hx0.le (by positivity)
      · have hone : (1:ℝ) ≤ (p:ℝ)^(3/4:ℝ) := Real.one_le_rpow hp1 (by norm_num)
        have hX' : 1<X := by exact_mod_cast hone.trans_lt (lt_of_not_ge hsmall)
        exact (hh p X hp3 hX' hXp (le_of_not_ge hsmall) h ha).trans (by gcongr)
    _ = C*(((p:ℝ)^δ)^5*scale p X) := by ring
    _ ≤ C*((X:ℝ)*(1+(p:ℝ)/X)^(1/12:ℝ)*(p:ℝ)^(-(η/2))) :=
      mul_le_mul_of_nonneg_left (scale_conclude hp0 hx0 (by dsimp [δ]; ring)) hC.le
    _ = _ := by ring

end Fkm2014

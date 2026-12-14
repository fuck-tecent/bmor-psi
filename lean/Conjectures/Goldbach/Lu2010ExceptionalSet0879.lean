import Mathlib
import Main
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet
open Finset
namespace ExceptionalTransfer
noncomputable def bad (X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 2 X).filter (fun k : ℕ => 2 ∣ k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=k)
open scoped Classical in
lemma transfer
    (H : ∃ C : ℝ, 0<C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((Icc 4 X).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n)).card:ℝ)
        ≤ C*Real.sqrt X*Real.log X^4) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 4≤X → (bad X).card ≤ C*(X:ℝ)^(879/1000:ℝ) := by
  classical
  obtain ⟨C,hC,N,H⟩ := H
  refine ⟨65536*C+(N:ℝ)+1, by positivity, ?_⟩
  intro X hX
  have hx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hp : (0:ℝ)<X := by linarith
  have hpow : 1≤(X:ℝ)^(879/1000:ℝ) := Real.one_le_rpow hx (by norm_num)
  by_cases hNX : N≤X
  · have he : bad X = (Icc 4 X).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) := by
      ext n
      simp only [bad,mem_filter,mem_Ioc,mem_Icc,even_iff_two_dvd]
      constructor
      · rintro ⟨⟨hn,hXn⟩,he,hbad⟩
        exact ⟨⟨by omega,hXn⟩,he,hbad⟩
      · rintro ⟨⟨hn,hXn⟩,he,hbad⟩
        exact ⟨⟨by omega,hXn⟩,he,hbad⟩
    rw [he]
    have hl := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/16)
    have hlog : Real.log (X:ℝ)^4 ≤ (16*(X:ℝ)^(1/16:ℝ))^4 := by
      apply pow_le_pow_left₀ (Real.log_nonneg hx)
      convert hl using 1 <;> ring
    have heq : Real.sqrt (X:ℝ)*(16*(X:ℝ)^(1/16:ℝ))^4 =
        65536*(X:ℝ)^(3/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,mul_pow, ← Real.rpow_mul_natCast hp.le]
      rw [show (1/16:ℝ)*(4:ℕ)=1/4 by norm_num]
      rw [show (X:ℝ)^(1/2:ℝ)*(16^4*(X:ℝ)^(1/4:ℝ))=
        16^4*((X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/4:ℝ)) by ring, ←Real.rpow_add hp]
      norm_num
    have hm := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3/4:ℝ)≤879/1000)
    calc
      _ ≤ C*Real.sqrt X*Real.log X^4 := H X hNX
      _ ≤ C*Real.sqrt X*(16*(X:ℝ)^(1/16:ℝ))^4 := by gcongr
      _ = 65536*C*(X:ℝ)^(3/4:ℝ) := by rw [mul_assoc,heq]; ring
      _ ≤ 65536*C*(X:ℝ)^(879/1000:ℝ) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)
  · have hc : (bad X).card ≤ X := by
      exact (card_filter_le ..).trans (by simp [Nat.card_Ioc])
    have hcn : ((bad X).card:ℝ) ≤ N := by exact_mod_cast (hc.trans (by omega : X≤N))
    have hm : (N:ℝ) ≤ (65536*C+(N:ℝ)+1)*(X:ℝ)^(879/1000:ℝ) := by
      have hcoef : (N:ℝ) ≤ 65536*C+(N:ℝ)+1 := by linarith
      exact hcoef.trans (le_mul_of_one_le_right (by positivity) hpow)
    exact hcn.trans hm
end ExceptionalTransfer

theorem Conjectures.Goldbach.Lu2010ExceptionalSet0879 : (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (X : ℕ), 4 ≤ X →
    (((Finset.Ioc 2 X).filter (fun k : ℕ =>
        2 ∣ k ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
      C * ((X : ℝ) ^ ((879 : ℝ) / 1000))) := by
  classical
  obtain ⟨C,hC,H⟩ := ExceptionalTransfer.transfer
    (GoldbachSquareRootLog.goldbach_exception_count LFunction_eq_zero_re)
  refine ⟨C,hC,?_⟩
  intro X hX
  convert H X hX using 1
  congr 1
  congr 1
  ext k
  simp [ExceptionalTransfer.bad]

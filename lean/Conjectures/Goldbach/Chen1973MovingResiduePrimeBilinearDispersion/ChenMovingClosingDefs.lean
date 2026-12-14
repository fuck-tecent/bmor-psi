import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenTerminalGeometry
open Finset Filter
open scoped Classical
namespace ChenMoving

noncomputable def finalBand (X : ℕ) : Finset ℕ :=
  (Ico ⌈(X:ℝ)^(1/10:ℝ)⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊).filter (fun p => p.Prime ∧ p.Coprime X)

noncomputable def finalBlock (X j : ℕ) : Finset ℕ :=
  (finalBand X).filter (fun p => Nat.log 2 p = j)

noncomputable def finalLevel (X : ℕ) (B : ℝ) : ℕ :=
  ⌊(X:ℝ)^(1/2:ℝ)/(Real.log (X:ℝ))^B⌋₊

noncomputable def finalDiff (X d p : ℕ) (β : ℕ → ℝ) : ℝ :=
  (∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ d ∣ X-p*m), β m) -
    (1/(d.totient:ℝ)) * ∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ (p*m).Coprime d), β m

noncomputable def finalMass (X Q : ℕ) (S : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 Q).filter (fun d => d.Coprime X), |∑ p ∈ S, finalDiff X d p β|

theorem finalMass_expand (X Q : ℕ) (S : Finset ℕ) (β : ℕ → ℝ) : finalMass X Q S β =
  ∑ d ∈ (Icc 1 Q).filter (fun d => d.Coprime X),
    |(∑ p ∈ S, ∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ d ∣ X-p*m), β m) -
      (1/(d.totient:ℝ)) * ∑ p ∈ S, ∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ (p*m).Coprime d), β m| := by
  simp only [finalMass,finalDiff,sum_sub_distrib,mul_sum]

theorem mem_finalBand_le {p X : ℕ} (hX : 1≤X) (hp:p∈finalBand X) : p≤X := by
  have ha := (mem_Ico.mp (mem_filter.mp hp).1).2
  have upper : ⌈(X:ℝ)^(1/3:ℝ)⌉₊ ≤ X := Nat.ceil_le.mpr (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ)≤X) (by norm_num : (1/3:ℝ)≤1))
  omega

theorem finalMass_blocks (X Q : ℕ) (hX : 1≤X) (β : ℕ→ℝ) :
    finalMass X Q (finalBand X) β ≤ ∑ j ∈ range (Nat.log 2 X+1), finalMass X Q (finalBlock X j) β := by
  unfold finalMass
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_prime_dyadic_blocks X (finalBand X) (fun _ hp => mem_finalBand_le hX hp) (fun p => finalDiff X d p β)]
  exact abs_sum_le_sum_abs ..

end ChenMoving

import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkErrors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkBound
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma three_add {u v w z : ℂ} {A B C : ℝ}
    (ha : ‖u-v‖ ≤ A) (hb : ‖v-w‖ ≤ B) (hc : ‖z-w‖ ≤ C) :
    ‖u-z‖ ≤ A+B+C := by
  rw [show u-z = ((u-v)+(v-w))-(z-w) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

private lemma three_combine {A D a b C : ℝ} (hA : 0 ≤ A) (h : a ≤ b) :
    A*(24*D) + A*(a+C) + A*(384*D) ≤ A*(b+C+408*D) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left h C) (408*D)) hA)
  ring

/-- S3 relative to the dispersion scale. The three errors are the nonzero
frequency, the Poisson truncation, and the omitted pairs including the diagonal. -/
theorem smoothThree_le (hspec : SpectralInput) (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y B : ℝ} {M N Q R S W K : ℕ} {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 3 ≤ N → 0 < W → 1 ≤ K →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ t ∈ bulkT R S, t ∉ T → splitWeight R S w t = 0) →
      (∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p) →
      (∀ t ∈ bulkT R S, t.divisors.card ≤ K) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K) →
      0 ≤ B → (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ B) →
      ‖smoothThree I (splitWeight R S w) M Q R S - zero3full I (splitWeight R S w) M Q R S‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q*B^2 * (x^(-(margin/40)) +
          C*(K:ℝ)^2*(Q:ℝ)^3*((R*S:ℕ):ℝ)^4/(M:ℝ)^2*(48/Y)^P +
          408*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  obtain ⟨C,hC,h⟩ := bulk3_le hspec P
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hbulk
  intro margin Y B M N Q R S W K I T w sc hn hW hK hi hT hz hrough hd hτ hB hw
  have b : BulkRange I N Q R S :=
    ⟨fun i h => mem_Icc.mpr ⟨(hi i h).2.1.le,(hi i h).2.2⟩,fun i h => (hi i h).1,
      sc.q_lt, sc.rs_lt, sc.eTwo.tpos⟩
  have hcut : Y*Q*((R*S:ℕ):ℝ)^2 < ((truncationTwo Y M Q R S + 1:ℕ):ℝ)*M := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ (by exact_mod_cast sc.eTwo.hm : (0:ℝ) < M)).mp
      (Nat.lt_floor_add_one _)
  have hd' (t : ℕ) (ht : t ∈ bulkT R S) : (t.divisors.card:ℝ) ≤ K :=
    Nat.cast_le.mpr (hd t ht)
  have hb (t : ℕ) (ht : t ∈ bulkT R S) : ‖splitWeight R S w t‖ ≤ K*B :=
    (norm_splitWeight_le w sc.eTwo.hs (b.ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1)
      hB hw).trans (mul_le_mul_of_nonneg_right (hd' _ ht) hB)
  have h₁ := three_exception_le b hn sc.eTwo.hq hW hK hT hz hrough hd hτ hB hb
  have h₂ := hbulk b sc.eTwo le_rfl hcut (Nat.cast_nonneg K) hB hd' hw
  have h₃ := three_diagonal_le (M := M) (W := W) b sc.eTwo.hn.le sc.eTwo.hq hK hB hb
  refine (three_add h₁ h₂ h₃).trans ?_
  rw [mul_assoc 24, mul_assoc 384, mul_assoc 408]
  exact three_combine (by positivity) sc.saving

end TwinSwitch.Disp

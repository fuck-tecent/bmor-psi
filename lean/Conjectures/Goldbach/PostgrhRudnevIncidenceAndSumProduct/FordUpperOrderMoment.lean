import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperOrderEnvelope

namespace Conjectures.Goldbach.Ford.Order

open Finset Real MeasureTheory Erdos859Verification Filter

theorem marked_integral {k v : ℕ} (hv : 0 < v) (i : Fin (k+1)) :
    ∫ x in unitCube (k+1), marked v i x ≤ (4 / ((v:ℝ)*log 2)) * fordDeficitMoment k v := by
  let C : ℝ := 2 / ((v:ℝ) * log 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoord (y : Fin k → ℝ) :
      ∫ t in Set.Icc (0:ℝ) 1, marked v i (i.insertNth t y) ≤ C * peakWeight v y := by
    let A := peak (height v y)
    let B := lastAt (height v y) (topLevel (height v y)-1)
    have hb (t : ℝ) : marked v i (i.insertNth t y) ≤
        peakWeight v y * (kernel v A t + kernel v B t) := by
      have hh := peak_after_mark (height v y) (height v (i.insertNth t y)) ((v:ℝ)*t) (height_insert i t y)
      unfold marked
      simp only [Fin.insertNth_apply_same]
      apply mul_le_mul (peakWeight_insert_le i t y) _ (kernel_nonneg ..) (peakWeight_nonneg y)
      rcases hh with h | h
      · rw [h]; exact le_add_of_nonneg_right (kernel_nonneg ..)
      · rw [h]; exact le_add_of_nonneg_left (kernel_nonneg ..)
    calc
      _ ≤ ∫ t in Set.Icc (0:ℝ) 1, peakWeight v y * (kernel v A t + kernel v B t) :=
        setIntegral_mono_of_nonneg (fun t _ => marked_nonneg i _) (fun t _ => hb t)
          (((kernel_integrable_interval v A).add (kernel_integrable_interval v B)).const_mul _)
      _ = peakWeight v y * ((∫ t in Set.Icc (0:ℝ) 1, kernel v A t) + (∫ t in Set.Icc (0:ℝ) 1, kernel v B t)) := by
        rw [integral_const_mul, integral_add (kernel_integrable_interval v A) (kernel_integrable_interval v B)]
      _ ≤ peakWeight v y * (1 / ((v:ℝ)*log 2) + 1 / ((v:ℝ)*log 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (integral_kernel_bound hv A) (integral_kernel_bound hv B)) (peakWeight_nonneg y)
      _ = C * peakWeight v y := by dsimp [C]; ring
  rw [cube_integral_split i _ (marked_integrable i)]
  calc
    _ ≤ ∫ y in unitCube k, C * (2 * exp (log 2 * fordCubeDeficit v y)) :=
      setIntegral_mono_of_nonneg (fun y _ => integral_nonneg (fun t => marked_nonneg i _))
        (fun y hy => (hcoord y).trans (mul_le_mul_of_nonneg_left (peakWeight_le_deficit hy) hC))
        (((fordDeficit_exp_integrable k v).const_mul 2).const_mul C)
    _ = _ := by rw [integral_const_mul, integral_const_mul]; unfold fordDeficitMoment; dsimp [C]; ring

theorem envelope_recurrence {k v : ℕ} (hv : 0 < v) :
    fordUnitEnvelopeMoment (k+1) v ≤ 2 * fordDeficitMoment (k+1) v +
        ((k:ℝ)+1) * (4 / ((v:ℝ)*log 2)) * fordDeficitMoment k v := by
  have hi : IntegrableOn (fun x : Fin (k+1) → ℝ => ∑ i, marked v i x) (unitCube (k+1)) :=
    integrable_finsetSum _ (fun i _ => marked_integrable i)
  have hbase : (∫ x in unitCube (k+1), peakWeight v x) ≤ 2 * fordDeficitMoment (k+1) v := by
    unfold fordDeficitMoment
    rw [← integral_const_mul]
    exact setIntegral_mono_of_nonneg (fun x _ => peakWeight_nonneg x) (fun _ => peakWeight_le_deficit) ((fordDeficit_exp_integrable (k+1) v).const_mul 2)
  unfold fordUnitEnvelopeMoment
  calc
    _ ≤ ∫ x in unitCube (k+1), peakWeight v x + ∑ i, marked v i x :=
      setIntegral_mono_of_nonneg (fun _ _ => fordSubsetEnvelope_nonneg _) (fun x _ => envelope_le_peak v x) (peakWeight_integrable.add hi)
    _ = (∫ x in unitCube (k+1), peakWeight v x) + ∑ i, ∫ x in unitCube (k+1), marked v i x := by
      rw [integral_add peakWeight_integrable hi, integral_finsetSum _ (fun i _ => marked_integrable i)]
    _ ≤ 2 * fordDeficitMoment (k+1) v + ∑ _i : Fin (k+1), 4 / ((v:ℝ)*log 2) * fordDeficitMoment k v :=
      by exact add_le_add hbase (sum_le_sum (fun i _ => marked_integral hv i))
    _ = _ := by simp; ring

end Conjectures.Goldbach.Ford.Order

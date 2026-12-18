import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesShared
import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart1

open Polynomial FqMonicThree.TracePolynomial FqMonicThree.Jet
open scoped BigOperators Classical

namespace FHayes

theorem coprime_congr_dvd (F a m : Poly) (hd : m ∣ F - a) :
    IsCoprime F m ↔ IsCoprime a m := by
  obtain ⟨q, hq⟩ := hd
  have he : F = a + m * q := by linear_combination hq
  rw [he]
  exact IsCoprime.add_mul_left_left_iff

theorem lamFake_nonneg_of_monic (n : ℕ) (F : Poly) (hm : F.Monic) :
    0 ≤ lamFake n F := by
  unfold lamFake
  rw [vonM3_eq F hm]
  split_ifs <;> positivity

theorem lamFake_le_mangoldt (n : ℕ) (F : Poly) (hm : F.Monic) :
    lamFake n F ≤ 3 * (polyMangoldt K F : ℝ) := by
  unfold lamFake
  rw [vonM3_eq F hm]
  split_ifs
  · exact le_rfl
  · positivity

theorem noncoprime_ap_bounds (n : ℕ) (hn : 0 < n) (m a : Poly)
    (hm : m.Monic) (ha : ¬ IsCoprime a m) :
    0 ≤ (∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F) ∧
    (∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F) ≤
      3 * (m.natDegree : ℝ) := by
  classical
  let S := (monicSet3 n).filter (fun F => m ∣ F - a)
  let T := (monicDegreePolys K n).filter (fun F => ¬ IsCoprime F m)
  have hmonic (F : Poly) (hF : F ∈ S) : F.Monic := by
    have hF' := (Finset.mem_filter.mp hF).1
    rw [monicSet3_eq] at hF'
    exact ((mem_monicDegreePolys_iff K n F).mp hF').1
  have hST : S ⊆ T := by
    intro F hF
    obtain ⟨hF, hd⟩ := Finset.mem_filter.mp hF
    rw [monicSet3_eq] at hF
    exact Finset.mem_filter.mpr ⟨hF, fun hc => ha ((coprime_congr_dvd F a m hd).mp hc)⟩
  change (0 ≤ ∑ F ∈ S, lamFake n F) ∧ (∑ F ∈ S, lamFake n F) ≤ _
  constructor
  · exact Finset.sum_nonneg fun F hF => lamFake_nonneg_of_monic n F (hmonic F hF)
  · have hmass : (∑ F ∈ T, (polyMangoldt K F : ℝ)) ≤ m.natDegree := by
      exact_mod_cast nonunit_lambda_mass K m hm.ne_zero n hn
    calc
      (∑ F ∈ S, lamFake n F) ≤ ∑ F ∈ S, 3 * (polyMangoldt K F : ℝ) :=
        Finset.sum_le_sum fun F hF => lamFake_le_mangoldt n F (hmonic F hF)
      _ ≤ ∑ F ∈ T, 3 * (polyMangoldt K F : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => by positivity)
      _ = 3 * ∑ F ∈ T, (polyMangoldt K F : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 3 * (m.natDegree : ℝ) := mul_le_mul_of_nonneg_left hmass (by norm_num)

end FHayes

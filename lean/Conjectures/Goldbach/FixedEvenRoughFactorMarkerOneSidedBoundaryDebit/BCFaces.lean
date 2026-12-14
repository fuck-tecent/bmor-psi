import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCSymmetry
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCSegment
open MeasureTheory Filter Finset Real
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {d k j : ℕ}

lemma face_raw (A : Finset (Fin (k+1))) (b : ℝ) (w : Fin k → ℝ) :
    target (face A ν b) w =
      (∏ i, MarkerConst.rho (lift w i)) * (if (∑ i ∈ A, lift w i) ≤ b then 1 else 0) := by
  by_cases hm : w ∈ region (face A ν b)
  · have hi := (face_iff.mp hm).2.2
    rw [target,Set.indicator_of_mem hm,ite_eq_left hi,mul_one,←prod_inv_distrib]
    apply prod_congr rfl
    intro i _
    exact (ite_eq_left (t:=(lift w i)⁻¹) (e:=0)
      (show lift w i ∈ Set.Icc MarkerConst.ν 1 from ⟨hm.1 i,upper_coord ν_pos hm i⟩)).symm
  rw [target,Set.indicator_of_notMem hm]
  split
  · rename_i h
    have hh : ¬∀ i, ν ≤ lift w i := fun hg => hm (face_iff.mpr ⟨hg,lift_sum _,h⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hh
    have hz : MarkerConst.rho (lift w i) = 0 := by
      rw [MarkerConst.rho,ite_eq_right (fun hf => hi hf.1)]
    rw [prod_eq_zero (mem_univ i) hz,zero_mul]
  rw [mul_zero]

lemma mass_raw (A : Finset (Fin (k+1))) (b : ℝ) :
    mass (face A ν b) = (∫ w : Fin k → ℝ, MarkerConst.mass w *
      (if ∑ i ∈ A, lift w i ≤ b then MarkerConst.rho (1-MarkerConst.totalVar w) else 0)) /
        ((k+1).factorial : ℝ) := by
  have hm : MeasurableSet (region (face A ν b)) := region_closed.measurableSet
  rw [mass,← integral_indicator hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  change target (face A ν b) w = _
  rw [face_raw,Fin.prod_univ_castSucc]
  simp only [lift_last,lift_cast,MarkerConst.mass,MarkerConst.totalVar]
  split <;> simp

def first (j k : ℕ) : Finset (Fin (j+k+1)) :=
  univ.image (fun i : Fin j => (Fin.castAdd k i).castSucc)

lemma first_inj (j k : ℕ) :
    Function.Injective (fun i : Fin j => (Fin.castAdd k i).castSucc) := by
  intro i h he
  exact Fin.ext (congrArg (fun u : Fin (j+k+1) => u.val) he)

lemma first_card (j k : ℕ) : (first j k).card = j := by
  rw [first,card_image_of_injective _ (first_inj j k),card_univ,Fintype.card_fin]

lemma first_sum (j k : ℕ) (w : Fin (j+k) → ℝ) :
    ∑ i ∈ first j k, lift w i = MarkerConst.takeSum j k w := by
  rw [first,sum_image (first_inj j k).injOn]
  simp [lift_cast,MarkerConst.takeSum]

lemma first_integral (j k : ℕ) (b : ℝ) :
    mass (face (first j k) ν b) =
      (∫ w, MarkerConst.segment j k b w) / ((j+k+1).factorial:ℝ) := by
  simp only [mass_raw,first_sum,MarkerConst.segment]

lemma unmarked (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    block k 0 b = MarkerConst.term (k+1) 0 b := by
  have hf : (0:ℝ)<(k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [block_sym (j:=0) (∅:Finset (Fin (k+1))) rfl,mass_raw]
  simp only [sum_empty,hb,ite_true,Nat.choose_zero_right,Nat.cast_one,one_mul,MarkerConst.term]
  change MarkerConst.kernel k 1 / _ = _
  rw [MarkerConst.kernel_formula k le_rfl,MarkerConst.F,div_one,mul_div_cancel_left₀ _ hf.ne']

lemma oversized (k j : ℕ) {b : ℝ} (hb : b < 1) (hj : k+1 ≤ j) :
    block k j b = MarkerConst.term (k+1) j b := by
  rw [MarkerConst.term,ite_eq_right (by omega : j ≠ 0),ite_eq_left hj]
  unfold block
  apply sum_eq_zero
  intro A hA
  have he : A = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin,(mem_powersetCard.mp hA).2]
    exact hj)
  have hh : region (face A ν b) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hf := (face_iff.mp hw).2.2
    rw [he,lift_sum] at hf
    exact not_le_of_gt hb hf
  simp [mass,hh]

lemma proper (j k : ℕ) (b : ℝ) :
    block (j+1+k) (j+1) b = MarkerConst.term (j+1+k+1) (j+1) b := by
  rw [block_sym (first (j+1) k) (first_card _ _) b,first_integral,MarkerConst.grouped]
  have he : ((j+1+k+1).choose (j+1):ℝ) * (j+1).factorial * (k+1).factorial =
      (↑(j+1+k+1).factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (show j+1 ≤ j+1+k+1 by omega)
    rw [show j+1+k+1 - (j+1) = k+1 by omega] at hh
    exact_mod_cast hh
  have hf : (0:ℝ)<(j+1+k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [←mul_div_assoc,←mul_assoc,←mul_assoc,he,mul_div_cancel_left₀ _ hf.ne']

theorem block_eq (k j : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b < 1) :
    block k j b = MarkerConst.term (k+1) j b := by
  rcases j with _|j
  · exact unmarked k hb
  by_cases h : k+1 ≤ j+1
  · exact oversized k _ hu h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  rw [hm]
  exact proper j m b

end Marker
end

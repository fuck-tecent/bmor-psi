import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedSparseProgressionCorrection
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowWindowTiling

open Finset
open scoped BigOperators
noncomputable section
namespace StepWindowSparseMasks

open StepWindowWindowTiling
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem sparse_energy (a : ℤ →₀ ℂ) (S : Finset ℤ) (d H : ℕ) (M : ℝ) (hd : 0 < d)
    (hM : 0 ≤ M) (hS : ∀ n, n ∉ S → a n = 0) (ha : ∀ n ∈ S, ‖a n‖ ≤ M) :
    energy a d H ≤ (H : ℝ)^2*(S.card : ℝ)*M^2 := by
  classical
  let T := S.biUnion (fun n => (Finset.range H).image fun j : ℕ => n-(d : ℤ)*(j : ℤ))
  have hsum : (∑' s : ℤ, ‖window a d H s‖^2) = ∑ s ∈ T, ‖window a d H s‖^2 := by
    refine tsum_eq_sum fun s hs => ?_
    have hz : window a d H s = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply hS
      intro hn
      exact hs (Finset.mem_biUnion.mpr ⟨_,hn,Finset.mem_image.mpr ⟨j,hj,by abel⟩⟩)
    simp [hz]
  unfold energy
  rw [hsum]
  have hh := Conjectures.Goldbach.StepWindowOwnedSparseProgressionCorrection S a d H M hd hM hS ha
  change (∑ s ∈ T, ‖window a d H s‖^2) ≤ (H : ℝ)*(min H S.card : ℝ)*(S.card : ℝ)*M^2 at hh
  have hmin : min (H : ℝ) (S.card : ℝ) ≤ (H : ℝ) := min_le_left _ _
  refine hh.trans ?_
  have p1 : (H : ℝ)*(min H S.card : ℝ) ≤ (H : ℝ)*(H : ℝ) :=
    mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg H)
  have p2 : (H : ℝ)*(min H S.card : ℝ)*(S.card : ℝ) ≤ (H : ℝ)*(H : ℝ)*(S.card : ℝ) :=
    mul_le_mul_of_nonneg_right p1 (Nat.cast_nonneg S.card)
  exact (mul_le_mul_of_nonneg_right p2 (sq_nonneg M)).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
private theorem energy_add_coeff (a b : ℤ →₀ ℂ) (d h : ℕ) :
    energy (a+b) d h ≤ 2*(energy a d h+energy b d h) := by
  let A (s : ℤ) := ‖window a d h s‖^2
  let B (s : ℤ) := ‖window b d h s‖^2
  have ha : Summable A := summable_window a d h
  have hb : Summable B := summable_window b d h
  have hp (s : ℤ) : ‖window (a+b) d h s‖^2 ≤ 2*(A s+B s) := by
    have hh : window (a+b) d h s = window a d h s+window b d h s := by
      simp only [window,Finsupp.add_apply,Finset.sum_add_distrib]
    rw [hh]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by dsimp only [A,B]; nlinarith only [sq_nonneg (‖window a d h s‖-‖window b d h s‖)])
  unfold energy
  calc
    _ ≤ ∑' s : ℤ, 2*(A s+B s) :=
      (summable_window (a+b) d h).tsum_le_tsum hp ((ha.add hb).mul_left 2)
    _ = _ := by rw [tsum_mul_left,ha.tsum_add hb]

set_option maxHeartbeats 3000000 in
private theorem energy_neg (a : ℤ →₀ ℂ) (d h : ℕ) :
    energy (-a) d h = energy a d h := by
  simp only [energy, window, Finsupp.neg_apply, Finset.sum_neg_distrib, norm_neg]

set_option maxHeartbeats 3000000 in
private theorem unit_shift (d : ℕ) (s : ℤ) (j : ℕ) :
    ((s+(d : ℤ)*(j : ℤ) : ℤ) : ZMod d) = (s : ZMod d) := by push_cast; simp

set_option maxHeartbeats 3000000 in
def weightedResidual (d : ℕ) (v ρ : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  v.filter (fun n => Squarefree (Int.natAbs n)) -
    ((d : ℂ)/(d.totient : ℂ)) • ρ.filter (fun n : ℤ => IsUnit (n : ZMod d))

set_option maxHeartbeats 3000000 in
theorem masks (d H : ℕ) (v ρ : ℤ →₀ ℂ) (squares nonunits : Finset ℤ) (M E : ℝ)
    (hd : 0 < d) (hM : 0 ≤ M) (hv : ∀ n, ‖v n‖ ≤ M)
    (hsq : ∀ n, ¬ Squarefree n.natAbs → v n ≠ 0 → n ∈ squares)
    (hnu : ∀ n : ℤ, ¬ IsUnit (n : ZMod d) → v n ≠ 0 → n ∈ nonunits)
    (hcenter :
      (∑' s : ℤ, if IsUnit (s : ZMod d) then
        ‖∑ j ∈ Finset.range H,
          (v (s+(d : ℤ)*(j : ℤ)) - ((d : ℂ)/(d.totient : ℂ))*(ρ (s+(d : ℤ)*(j : ℤ))))‖^2
        else 0) ≤ E) :
    energy (weightedResidual d v ρ) d H ≤
      4*E+4*(H : ℝ)^2*(squares.card : ℝ)*M^2 +
        2*(H : ℝ)^2*(nonunits.card : ℝ)*M^2 := by
  classical
  let U := (v-((d : ℂ)/(d.totient : ℂ)) • ρ).filter (fun n : ℤ => IsUnit (n : ZMod d))
  let A := v.filter (fun n : ℤ => ¬ Squarefree n.natAbs ∧ IsUnit (n : ZMod d))
  let B := v.filter (fun n : ℤ => Squarefree n.natAbs ∧ ¬ IsUnit (n : ZMod d))
  have hU : energy U d H ≤ E := by
    have e (s : ℤ) : ‖window U d H s‖^2 = if IsUnit (s : ZMod d) then
        ‖∑ j ∈ Finset.range H,
          (v (s+(d : ℤ)*(j : ℤ)) - ((d : ℂ)/(d.totient : ℂ))*(ρ (s+(d : ℤ)*(j : ℤ))))‖^2
        else 0 := by
      dsimp only [window,U]
      simp_rw [Finsupp.filter_apply, unit_shift, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hs : IsUnit (s : ZMod d) <;> simp [hs]
    unfold energy
    simp_rw [e]
    exact hcenter
  have heA (n : ℤ) (hn : n ∉ squares) : A n = 0 := by
    by_cases h : ¬ Squarefree n.natAbs ∧ IsUnit (n : ZMod d)
    · simp only [A,Finsupp.filter_apply,ite_eq_left h,show v n=0 from not_not.mp fun hv => hn (hsq n h.1 hv)]
    · simp only [A,Finsupp.filter_apply,ite_eq_right h]
  have heB (n : ℤ) (hn : n ∉ nonunits) : B n = 0 := by
    by_cases h : Squarefree n.natAbs ∧ ¬ IsUnit (n : ZMod d)
    · simp only [B,Finsupp.filter_apply,ite_eq_left h,show v n=0 from not_not.mp fun hv => hn (hnu n h.2 hv)]
    · simp only [B,Finsupp.filter_apply,ite_eq_right h]
  have hAa (n : ℤ) : ‖A n‖ ≤ M := by
    by_cases h : ¬ Squarefree n.natAbs ∧ IsUnit (n : ZMod d)
    · simpa only [A,Finsupp.filter_apply,ite_eq_left h] using hv n
    · simpa only [A,Finsupp.filter_apply,ite_eq_right h,norm_zero] using hM
  have hBa (n : ℤ) : ‖B n‖ ≤ M := by
    by_cases h : Squarefree n.natAbs ∧ ¬ IsUnit (n : ZMod d)
    · simpa only [B,Finsupp.filter_apply,ite_eq_left h] using hv n
    · simpa only [B,Finsupp.filter_apply,ite_eq_right h,norm_zero] using hM
  have hA := sparse_energy A squares d H M hd hM heA (fun n _ => hAa n)
  have hB := sparse_energy B nonunits d H M hd hM heB (fun n _ => hBa n)
  have hsplit : weightedResidual d v ρ = (U+-A)+B := by
    ext n
    simp only [weightedResidual,U,A,B,Finsupp.filter_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,Finsupp.add_apply,Finsupp.neg_apply,smul_eq_mul]
    by_cases h1 : Squarefree n.natAbs <;> by_cases h2 : IsUnit (n : ZMod d) <;>
      simp only [h1,h2,true_and,false_and,and_false,not_true_eq_false,not_false_eq_true,
        if_true,if_false,mul_zero,sub_zero,add_zero,neg_zero] <;> abel
  rw [hsplit]
  have h2 := energy_add_coeff (U+-A) B d H
  have h1 := energy_add_coeff U (-A) d H
  rw [energy_neg] at h1
  linarith only [h2,h1,hU,hA,hB]

end StepWindowSparseMasks
end

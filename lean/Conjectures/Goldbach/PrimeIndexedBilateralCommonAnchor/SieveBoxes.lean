import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveModel
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WeightedBox
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockFactors
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveWeights

open Finset

namespace BilateralAnchor

def atomEdges (a b : ℤ) : Fin 6 → ℤ := ![a, a, b, b, b, b]

/-- Coordinates are ordered as the two copies of each box variable. -/
theorem atom_pad (a b l u : ℤ) (F : (Fin 6 → ℤ) → ℝ) :
    (∑ x ∈ atomRect (atomEdges a l) (atomEdges b u), F x) =
      ∑ v ∈ (Icc a b ×ˢ Icc a b), ∑ w ∈ (Icc l u ×ˢ Icc l u),
        ∑ z ∈ (Icc l u ×ˢ Icc l u), F ![v.1, v.2, w.1, w.2, z.1, z.2] := by
  let X := Icc a b
  let J := Icc l u
  trans ∑ t ∈ (X ×ˢ X) ×ˢ ((J ×ˢ J) ×ˢ (J ×ˢ J)),
    F ![t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2]
  · refine sum_bij' (fun x _ => ((x 0, x 1), (x 2, x 3), (x 4, x 5)))
      (fun t _ => ![t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2])
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have h := (mem_atomRect _ _ _).mp hx
      simp only [mem_product]
      exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩, ⟨h 4, h 5⟩⟩
    · intro t ht
      simp only [mem_product] at ht
      obtain ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩ := ht
      rw [mem_atomRect]
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
      · exact h₅
    · intro x _
      funext i
      fin_cases i <;> rfl
    · intro t _
      rfl
    · intro x _
      congr 1
      funext i
      fin_cases i <;> rfl
  · simp only [X, J, sum_product]

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- The first twelve rows split into four left, four right, and four centre weights. -/
def atomPadWeight (t : ℤ) (M N P : ℤ → ℝ) (j : Fin 20) (v : ℤ) : ℝ :=
  if j.val < 4 then M (t+v) else if j.val < 8 then N (t+v) else P (t+v)

set_option maxHeartbeats 2000000 in
private theorem atom_pad_long (t : ℤ) (M N P : ℤ → ℝ) (a b c : ℤ × ℤ) :
    boxR (boxL (boxLeft M t)) b c * boxL (boxR (boxRight N t)) c a *
      boxR (boxL (boxCentre P t)) a b =
      ∏ j ∈ cubeRows ∅, atomPadWeight t M N P j
        (∑ i, boxCoeffs j i * ![a.1,a.2,b.1,b.2,c.1,c.2] i) := by
  have hr : cubeRows ∅ = {0,1,2,3,4,5,6,7,8,9,10,11} := by decide +kernel
  rw [hr]
  norm_num [atomPadWeight, boxLeft, boxRight, boxCentre, boxR, boxL, Fin.sum_univ_succ,
    boxCoeffs, sub_eq_add_neg, add_assoc]
  ac_rfl

set_option maxHeartbeats 1500000 in
private theorem atom_pad_steps (k : ℤ → ℝ) (a b c : ℤ × ℤ) :
    boxK (boxK (boxK (boxStep k))) a b c =
      ∏ j : Fin 8, k (atomStep j ![a.1,a.2,b.1,b.2,c.1,c.2]) := by
  norm_num [boxK, boxStep, atomStep, Fin.prod_univ_succ, Fin.sum_univ_succ, boxCoeffs]
  ac_rfl

/-- Restricting each copy of the step test is equivalent to imposing eight
additional interval conditions on the summation domain. -/
theorem atom_pad_restrict (L U : Fin 6 → ℤ) (l u : ℤ) (F : (Fin 6 → ℤ) → ℝ)
    (g : ℤ → ℝ) :
    (∑ x ∈ atomRect L U, F x * ∏ j : Fin 8,
      (if atomStep j x ∈ Icc l u then g (atomStep j x) else 0)) =
    ∑ x ∈ atomRegion L U l u, F x * ∏ j : Fin 8, g (atomStep j x) := by
  rw [atomRegion, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ j, atomStep j x ∈ Icc l u
  · rw [ite_eq_left h]
    exact congrArg (F x * ·) (prod_congr rfl fun j _ => ite_eq_left (h j))
  · rw [ite_eq_right h]
    obtain ⟨j,hj⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]

/-- Reindex the final Cauchy-Schwarz box and absorb each step cutoff into
the lattice region. The remaining integrand has all twenty linear forms. -/
theorem atom_pad_cube (a b c d l u t : ℤ) (M N P g : ℤ → ℝ) :
    weightedBoxSum (Icc a b ×ˢ Icc a b) (Icc c d ×ˢ Icc c d) (Icc c d ×ˢ Icc c d)
      (boxR (boxL (boxLeft M t))) (boxL (boxR (boxRight N t)))
      (boxR (boxL (boxCentre P t)))
      (boxK (boxK (boxK (boxStep (fun v => if v ∈ Icc l u then g v else 0))))) =
    ∑ x ∈ atomRegion (atomEdges a c) (atomEdges b d) l u,
      (∏ j ∈ cubeRows ∅, atomPadWeight t M N P j (∑ i, boxCoeffs j i * x i)) *
      ∏ j : Fin 8, g (atomStep j x) := by
  rw [← atom_pad_restrict _ _ l u
    (fun x => ∏ j ∈ cubeRows ∅, atomPadWeight t M N P j (∑ i, boxCoeffs j i * x i)) g,
    atom_pad, weightedBoxSum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun z _ => ?_
  rw [atom_pad_long, atom_pad_steps]

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem atom_pad_left (a b l u : ℤ) (A : ℤ → ℤ → ℝ) :
    let X := Icc a b
    let J := Icc l u
    boxMass J J A * ((X.card : ℝ)^2 * (J.card : ℝ)^2) =
      ∑ x ∈ atomRect (atomEdges a l) (atomEdges b u), A (x 2) (x 4) := by
  intro X J
  rw [atom_pad]
  change boxMass J J A * ((X.card : ℝ)^2 * (J.card : ℝ)^2) =
    ∑ _v ∈ X ×ˢ X, ∑ w ∈ J ×ˢ J, ∑ z ∈ J ×ˢ J, A w.1 z.1
  rw [sum_const, card_product]
  simp only [boxMass, sum_product, sum_const, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  ring

theorem atom_pad_right (a b l u : ℤ) (B : ℤ → ℤ → ℝ) :
    let X := Icc a b
    let J := Icc l u
    boxMass J (X ×ˢ X) (boxR B) * (J.card : ℝ)^3 =
      ∑ x ∈ atomRect (atomEdges a l) (atomEdges b u), B (x 4) (x 0) * B (x 4) (x 1) := by
  intro X J
  rw [atom_pad]
  change boxMass J (X ×ˢ X) (boxR B) * (J.card : ℝ)^3 =
    ∑ v ∈ X ×ˢ X, ∑ _w ∈ J ×ˢ J, ∑ z ∈ J ×ˢ J, boxR B z.1 v
  unfold boxMass
  rw [sum_comm (s := J) (t := X ×ˢ X)]
  simp only [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

theorem atom_pad_centre (a b l u : ℤ) (D : ℤ → ℤ → ℝ) :
    let X := Icc a b
    let J := Icc l u
    boxMass (X ×ˢ X) (J ×ˢ J) (boxR (boxL D)) * (J.card : ℝ)^2 =
      ∑ x ∈ atomRect (atomEdges a l) (atomEdges b u),
        D (x 0) (x 2) * D (x 1) (x 2) * D (x 0) (x 3) * D (x 1) (x 3) := by
  intro X J
  rw [atom_pad]
  change boxMass (X ×ˢ X) (J ×ˢ J) (boxR (boxL D)) * (J.card : ℝ)^2 =
    ∑ v ∈ X ×ˢ X, ∑ w ∈ J ×ˢ J, ∑ _z ∈ J ×ˢ J,
        D v.1 w.1 * D v.2 w.1 * D v.1 w.2 * D v.2 w.2
  simp only [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
  rw [mul_comm, sq]
  simp only [boxMass, boxR, boxL, mul_assoc]

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomCubeShift (m s t u : ℤ) (j : Fin 20) : ℤ :=
  if j.val < 4 then m+u else if j.val < 8 then s+u else if j.val < 12 then t+u else 0

theorem atomCubeShift_step (m s t u : ℤ) (j : Fin 20) (hj : 12 ≤ j.val) :
    atomCubeShift m s t u j = 0 := by
  simp [atomCubeShift, show ¬ j.val < 4 by omega, show ¬ j.val < 8 by omega, not_lt.mpr hj]

/-- The even number of vertices allows the selected vertices to carry
the larger cutoff while retaining the sign indexed by their cardinality. -/
theorem atom_cube_steps (z : ℝ) (P : ℕ) (x : Fin 6 → ℤ) :
    (∏ j : Fin 8, (atomStepWeight z (atomStep j x) - atomStepWeight P (atomStep j x))) =
      ∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card *
        ∏ j : Fin 8, atomStepWeight (atomChoice z P V j) (atomStep j x) := by
  let f (j : Fin 8) := atomStepWeight P (atomStep j x)
  let g (j : Fin 8) := atomStepWeight z (atomStep j x)
  have he : (∏ j : Fin 8, (g j - f j)) = ∏ j : Fin 8, (f j - g j) := by
    calc
      _ = ∏ j : Fin 8, -(f j - g j) := by simp only [neg_sub]
      _ = _ := by rw [prod_neg, card_univ, Fintype.card_fin]; norm_num
  rw [he, prod_sub f g univ]
  refine sum_congr rfl fun V _ => ?_
  rw [mul_assoc]
  congr 1
  rw [← prod_sdiff (subset_univ V) (f := fun j => atomStepWeight (atomChoice z P V j) (atomStep j x))]
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun j hj => by simp [f, atomChoice, (mem_sdiff.mp hj).2]
  · exact prod_congr rfl fun j hj => by simp [g, atomChoice, hj]

theorem atom_cube_sum (R z : ℝ) (P n : ℕ) (m s t u : ℤ) (K : Finset (Fin 6 → ℤ)) :
    (∑ x ∈ K,
      (∏ j ∈ cubeRows ∅, atomPadWeight u (fun v => atomWeight R z n (m+v))
        (fun v => atomWeight R z n (s+v)) (fun v => atomWeight R z n (t+v)) j
        (∑ i, boxCoeffs j i * x i)) *
      ∏ j : Fin 8, (atomStepWeight z (atomStep j x) - atomStepWeight P (atomStep j x))) =
    ∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card *
      atomIntSum R z n (atomCubeShift m s t u) (cubeRows ∅) (atomChoice z P V) K := by
  have he (x : Fin 6 → ℤ) :
      (∏ j ∈ cubeRows ∅, atomPadWeight u (fun v => atomWeight R z n (m+v))
        (fun v => atomWeight R z n (s+v)) (fun v => atomWeight R z n (t+v)) j
        (∑ i, boxCoeffs j i * x i)) =
      ∏ j ∈ cubeRows ∅, atomWeight R z n (atomCubeShift m s t u j + ∑ i, boxCoeffs j i * x i) := by
    refine prod_congr rfl fun j hj => ?_
    have h12 : j.val < 12 := by simpa [cubeRows] using hj
    unfold atomPadWeight atomCubeShift
    split_ifs <;> simp_all only [add_assoc]
  simp_rw [he, atom_cube_steps, atomIntSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun V _ => sum_congr rfl fun x _ => ?_
  exact mul_left_comm _ _ _

theorem atom_cube_box (R z : ℝ) (P n : ℕ) (m s t u a b c d l h : ℤ) :
    weightedBoxSum (Icc a b ×ˢ Icc a b) (Icc c d ×ˢ Icc c d) (Icc c d ×ˢ Icc c d)
      (boxR (boxL (boxLeft (fun v => atomWeight R z n (m+v)) u)))
      (boxL (boxR (boxRight (fun v => atomWeight R z n (s+v)) u)))
      (boxR (boxL (boxCentre (fun v => atomWeight R z n (t+v)) u)))
      (boxK (boxK (boxK (boxStep (fun v => if v ∈ Icc l h then
        atomStepWeight z v - atomStepWeight P v else 0))))) =
    ∑ V ∈ (univ : Finset (Fin 8)).powerset, (-1 : ℝ)^V.card *
      atomIntSum R z n (atomCubeShift m s t u) (cubeRows ∅) (atomChoice z P V)
        (atomRegion (atomEdges a c) (atomEdges b d) l h) := by
  rw [atom_pad_cube a b c d l h u _ _ _ (fun v => atomStepWeight z v - atomStepWeight P v)]
  exact atom_cube_sum R z P n m s t u _

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem atomStepWeight_zero (v : ℤ) : atomStepWeight 0 v = 1 := by
  have he : atomPrimes 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨h, ht⟩ := mem_atomPrimes.mp hp
    exact (show (0 : ℝ) < p by exact_mod_cast h.pos).not_ge ht
  simp [atomStepWeight, atomNorm, he]

theorem atomIntSum_zero_steps (R z : ℝ) (n : ℕ) (b : Fin 20 → ℤ) (F : Finset (Fin 20))
    (K : Finset (Fin 6 → ℤ)) :
    atomIntSum R z n b F (fun _ => 0) K =
      ∑ x ∈ K, ∏ j ∈ F, atomWeight R z n (b j + ∑ i, boxCoeffs j i * x i) := by
  simp only [atomIntSum, atomStepWeight_zero, prod_const_one, mul_one]

theorem atom_mass_left (R z : ℝ) (n : ℕ) (m s t u a b c d : ℤ) :
    boxMass (Icc c d) (Icc c d) (boxLeft (fun v => atomWeight R z n (m+v)) u) *
      (((Icc a b).card : ℝ)^2 * ((Icc c d).card : ℝ)^2) =
    atomIntSum R z n (atomCubeShift m s t u) {0} (fun _ => 0)
      (atomRect (atomEdges a c) (atomEdges b d)) := by
  rw [atom_pad_left a b c d, atomIntSum_zero_steps]
  refine sum_congr rfl fun x _ => ?_
  norm_num [boxLeft, atomCubeShift, Fin.sum_univ_succ, boxCoeffs, sub_eq_add_neg, add_assoc]

theorem atom_mass_right (R z : ℝ) (n : ℕ) (m s t u a b c d : ℤ) :
    boxMass (Icc c d) (Icc a b ×ˢ Icc a b)
      (boxR (boxRight (fun v => atomWeight R z n (s+v)) u)) * ((Icc c d).card : ℝ)^3 =
    atomIntSum R z n (atomCubeShift m s t u) {4,6} (fun _ => 0)
      (atomRect (atomEdges a c) (atomEdges b d)) := by
  rw [atom_pad_right a b c d, atomIntSum_zero_steps]
  refine sum_congr rfl fun x _ => ?_
  norm_num [boxRight, atomCubeShift, Fin.sum_univ_succ, boxCoeffs, add_assoc]

set_option maxHeartbeats 600000 in
theorem atom_mass_centre (R z : ℝ) (n : ℕ) (m s t u a b c d : ℤ) :
    boxMass (Icc a b ×ˢ Icc a b) (Icc c d ×ˢ Icc c d)
      (boxR (boxL (boxCentre (fun v => atomWeight R z n (t+v)) u))) * ((Icc c d).card : ℝ)^2 =
    atomIntSum R z n (atomCubeShift m s t u) {8,9,10,11} (fun _ => 0)
      (atomRect (atomEdges a c) (atomEdges b d)) := by
  rw [atom_pad_centre a b c d, atomIntSum_zero_steps]
  refine sum_congr rfl fun x _ => ?_
  norm_num [boxCentre, atomCubeShift, Fin.sum_univ_succ, boxCoeffs, sub_eq_add_neg, add_assoc]
  ring

end BilateralAnchor

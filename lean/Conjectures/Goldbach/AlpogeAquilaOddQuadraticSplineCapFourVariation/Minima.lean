import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Marking

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def above {n : ℕ} (c : ℝ) : Set (Fin n → ℝ) := {x | ∀ i, c ≤ x i}

theorem above_measurable (n : ℕ) (c : ℝ) : MeasurableSet (above (n := n) c) := by
  have he : above (n := n) c = ⋂ i, {x : Fin n → ℝ | c ≤ x i} := by ext x; simp [above]
  rw [he]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

def minSite {n : ℕ} (c d : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | c ≤ x i ∧ x i < d ∧ ∀ j, x i ≤ x j}

theorem minSite_measurable {n : ℕ} (c d : ℝ) (i : Fin n) : MeasurableSet (minSite c d i) := by
  have he : minSite c d i = {x : Fin n → ℝ | c ≤ x i} ∩
      ({x : Fin n → ℝ | x i < d} ∩ ⋂ j, {x : Fin n → ℝ | x i ≤ x j}) := by
    ext x
    simp [minSite]
  rw [he]
  exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
    ((measurableSet_lt (measurable_pi_apply i) measurable_const).inter
      (MeasurableSet.iInter (fun j ↦ measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))))

theorem minSite_equivariant {n : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞}
    (hf : symmetric F) (c d : ℝ) : equivariant (fun i ↦ (minSite c d i).indicator F) := by
  intro e i x
  have he : x ∘ e ∈ minSite c d i ↔ x ∈ minSite c d (e i) := by
    change (_ ∧ _ ∧ ∀ j, x (e i) ≤ x (e j)) ↔ (_ ∧ _ ∧ ∀ j, x (e i) ≤ x j)
    constructor
    · rintro ⟨hl,hu,hm⟩
      exact ⟨hl,hu,fun j ↦ by simpa using hm (e.symm j)⟩
    · rintro ⟨hl,hu,hm⟩
      exact ⟨hl,hu,fun j ↦ hm (e j)⟩
  by_cases h : x ∈ minSite c d (e i)
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (he.mpr h), hf e x]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt he.mp h)]

theorem minSite_cover {n : ℕ} [Nonempty (Fin n)] (c d : ℝ) (F : (Fin n → ℝ) → ℝ≥0∞)
    (x : Fin n → ℝ) :
    (above c).indicator F x ≤ (above d).indicator F x +
      ∑ i, (minSite c d i).indicator F x := by
  by_cases h : x ∈ above c
  · rw [Set.indicator_of_mem h]
    by_cases hd : x ∈ above d
    · rw [Set.indicator_of_mem hd]
      exact le_self_add
    · rw [Set.indicator_of_notMem hd, zero_add]
      obtain ⟨i, hi⟩ := Finite.exists_min x
      have hd' : x i < d := by
        by_contra! hh
        exact hd (fun j ↦ hh.trans (hi j))
      have hm : x ∈ minSite c d i := ⟨h i, hd',hi⟩
      exact (Set.indicator_of_mem hm F).symm.le.trans (Finset.single_le_sum (f := fun j ↦ (minSite c d j).indicator F x)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  · rw [Set.indicator_of_notMem h]
    exact zero_le

theorem minSite_cons {k : ℕ} (c d a : ℝ) (v : Fin (k+1) → ℝ) :
    Fin.cons a v ∈ minSite (n := k+2) c d 0 ↔ a ∈ Ico c d ∧ v ∈ above a := by
  change (c ≤ (Fin.cons a v : Fin (k+2) → ℝ) 0 ∧ (Fin.cons a v : Fin (k+2) → ℝ) 0 < d ∧ ∀ j : Fin (k+2), (Fin.cons a v : Fin (k+2) → ℝ) 0 ≤ (Fin.cons a v : Fin (k+2) → ℝ) j) ↔ _
  rw [Fin.forall_fin_succ]
  simp [above, Set.mem_Ico, and_assoc]

theorem rank_floor_raise {k : ℕ} (R c d : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) (hs : symmetric F) :
    rankMass R ((above c).indicator F) ≤ rankMass R ((above d).indicator F) +
      ∫⁻ a in Ioo 0 R, (Ico c d).indicator
        (fun a ↦ ENNReal.ofReal a⁻¹ *
          rankMass (R-a) ((above a).indicator (fun v ↦ F (Fin.cons a v)))) a := by
  let G := fun i : Fin (k+2) ↦ (minSite c d i).indicator F
  have hG (i) : Measurable (G i) := hm.indicator (minSite_measurable _ _ _)
  calc
    _ ≤ rankMass R (fun x ↦ (above d).indicator F x + ∑ i, G i x) :=
      rankMass_mono _ (minSite_cover _ _ _)
    _ = rankMass R ((above d).indicator F) + (↑(k+2) : ℝ≥0∞) * rankMass R (G 0) := by
      rw [rankMass_add R (hm.indicator (above_measurable _ _)), rank_mark_sum R hG (minSite_equivariant hs c d)]
    _ = _ := by
      rw [rank_head_integral R (hG 0)]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro a _
      dsimp only
      by_cases ha : a ∈ Ico c d
      · rw [Set.indicator_of_mem ha]
        congr 2
        funext v
        by_cases hv : v ∈ above a
        · exact (Set.indicator_of_mem ((minSite_cons _ _ _ _).mpr ⟨ha,hv⟩) _).trans
            (Set.indicator_of_mem hv (fun v ↦ F (Fin.cons a v))).symm
        · have hn : Fin.cons a v ∉ minSite (n := k+2) c d 0 :=
            fun h ↦ hv ((minSite_cons _ _ _ _).mp h).2
          exact (Set.indicator_of_notMem hn _).trans (Set.indicator_of_notMem hv _).symm
      · rw [Set.indicator_of_notMem ha]
        have hzero (v : Fin (k+1) → ℝ) : G 0 (Fin.cons a v) = 0 := by
          apply Set.indicator_of_notMem
          intro h
          exact ha ((minSite_cons _ _ _ _).mp h).1
        simp only [hzero, rankMass_zero, mul_zero]

def floorMass (k : ℕ) (c R : ℝ) (f : ℝ → ℝ) :=
  rankMass (k := k) R ((above c).indicator (fun x ↦ ENNReal.ofReal |diff f x|))

theorem floorMass_raise (k : ℕ) (R c d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    floorMass (k+1) c R f ≤ floorMass (k+1) d R f +
      ∫⁻ a in Ioo 0 R, (Ico c d).indicator
        (fun a ↦ ENNReal.ofReal a⁻¹ * floorMass k a (R-a) (stepDiff a f)) a := by
  let F := fun x : Fin (k+2) → ℝ ↦ ENNReal.ofReal |diff f x|
  have hs : symmetric F := by
    intro e x
    simp only [F, diff_reindex e x f]
  simpa only [floorMass, F, diff_cons] using
    rank_floor_raise R c d (F := F) (ENNReal.measurable_ofReal.comp (diff_measurable hf).abs) hs

theorem floorMass_unrestricted (k : ℕ) (R : ℝ) (f : ℝ → ℝ) :
    floorMass k 0 R f = absMass k R f := by
  apply setLIntegral_congr_fun (simplex_measurable _ _)
  intro u hu
  have h : coord R u ∈ above 0 := fun i ↦ (coord_pos hu i).le
  simp only [divided, Set.indicator_of_mem h]

end AquilaSpline

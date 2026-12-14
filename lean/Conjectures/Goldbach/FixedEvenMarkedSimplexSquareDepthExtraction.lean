import Mathlib

open MeasureTheory Finset
open scoped ENNReal

private noncomputable def markedMass (u : ℝ) {d : ℕ} (v : Fin d → ℝ) :=
  (∑ E ∈ (Finset.univ : Finset (Fin d)).powerset,
    (-1 : ℝ)^E.card * (max (1 - (∑ j ∈ E, v j)/u) 0)^3)^2

private noncomputable def extendSimplex (y : ℝ) {k : ℕ} (w : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.snoc w (y - ∑ j, w j)

private noncomputable def simplexMass (U : ℝ) {d : ℕ} (v : Fin d → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < v i then ENNReal.ofReal (markedMass U v) * ENNReal.ofReal (1 / ∏ i, v i) else 0

private theorem massRemoval {d : ℕ} {u : ℝ} {v : Fin (d+1) → ℝ}
    (hu : 0 < u) (hv : ∀ i, 0 < v i) (i : Fin (d+1)) (hi : u < v i) :
    markedMass u v = markedMass u (v ∘ i.succAbove) := by
  let e := i.succAboveEmb
  let R := (univ : Finset (Fin d)).powerset.map (Finset.mapEmbedding e).toEmbedding
  unfold markedMass
  congr 1
  rw [← sum_subset (s₁ := R) (s₂ := (univ : Finset (Fin (d+1))).powerset)
    (fun s _ => mem_powerset.mpr (subset_univ _)) ?_]
  · unfold R
    rw [sum_map]
    apply sum_congr rfl
    intro E _
    change (-1:ℝ)^(E.map e).card * max (1 - (∑ j ∈ E.map e, v j)/u) 0 ^ 3 = _
    rw [card_map,sum_map]
    rfl
  · intro S _ hS
    have hm : i ∈ S := by
      by_contra h
      apply hS
      let A := univ.filter (fun j => i.succAbove j ∈ S)
      refine mem_map.mpr ⟨A,mem_powerset.mpr (subset_univ _), ?_⟩
      change A.map e = S
      ext x
      rw [mem_map]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact (mem_filter.mp hj).2
      · intro hx
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show x ≠ i by rintro rfl;exact h hx)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have hs := hi.le.trans (single_le_sum (f := v) (fun j _ => (hv j).le) hm)
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div hu).mpr hs))]
    ring

private theorem massRemoval' {d : ℕ} {u : ℝ} {v : Fin (d+1) → ℝ}
    (hu : 0 < u) (i : Fin (d+1)) (hi : u < v i) :
    simplexMass u v = ENNReal.ofReal (1/v i) * simplexMass u (v ∘ i.succAbove) := by
  have hvi := hu.trans hi
  unfold simplexMass
  by_cases h : ∀ j, 0 < (v ∘ i.succAbove) j
  · rw [if_pos (i.forall_iff_succAbove.mpr ⟨hvi,h⟩),if_pos h,massRemoval hu (i.forall_iff_succAbove.mpr ⟨hvi,h⟩) i hi,i.prod_univ_succAbove v]
    rw [one_div,mul_inv,ENNReal.ofReal_mul (by positivity),one_div,one_div]
    exact mul_left_comm _ _ _
  · rw [if_neg (show ¬ ∀ i, 0 < v i from fun hh => h (i.forall_iff_succAbove.mp hh).2),if_neg h,mul_zero]

private theorem splitSimplex {k : ℕ} (y : ℝ) (i : Fin (k+2)) :
    ∃ T : (Fin (k+1) → ℝ) → ℝ × (Fin k → ℝ), MeasurePreserving T ∧
      ∀ w, (extendSimplex y w i = (T w).1) ∧
        extendSimplex y w ∘ i.succAbove = extendSimplex (y - (T w).1) (T w).2 := by
  induction i using Fin.lastCases with
  | cast j =>
    refine ⟨MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j,volume_preserving_piFinSuccAbove _ _,?_⟩
    intro w
    change extendSimplex y w j.castSucc = w j ∧
      extendSimplex y w ∘ j.castSucc.succAbove = extendSimplex (y-w j) (fun a => w (j.succAbove a))
    refine ⟨by simp [extendSimplex],?_⟩
    funext t
    induction t using Fin.lastCases with
    | cast a => simp [extendSimplex]
    | last =>
      simp only [Function.comp_apply,extendSimplex,Fin.snoc_last,Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _),
        Fin.succ_last,Fin.snoc_last]
      rw [j.sum_univ_succAbove w]
      ring
  | last =>
    have hs : MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => (p.1,y-(∑ j, p.1 j)-p.2)) := by
      refine (MeasurePreserving.id (volume : Measure (Fin k → ℝ))).skew_product (μc:=volume) (μd:=volume)
        (g := fun z : Fin k → ℝ => fun x : ℝ => y - (∑ j, z j) - x) ?_ ?_
      · unfold Function.uncurry;fun_prop
      · exact Filter.Eventually.of_forall fun z => (volume.measurePreserving_sub_left (y-∑ j, z j)).map_eq
    have hsplit := volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last k)
    have hsw : MeasurePreserving (Prod.swap : ℝ × (Fin k → ℝ) → (Fin k → ℝ) × ℝ) :=
      Measure.measurePreserving_swap (μ:=volume) (ν:=volume)
    have hsw' : MeasurePreserving (Prod.swap : (Fin k → ℝ) × ℝ → ℝ × (Fin k → ℝ)) :=
      Measure.measurePreserving_swap (μ:=volume) (ν:=volume)
    refine ⟨_,hsw'.comp (hs.comp (hsw.comp hsplit)),?_⟩
    intro w
    let b := y - (∑ j, w ((Fin.last k).succAbove j)) - w (Fin.last k)
    change extendSimplex y w (Fin.last _) = b ∧
      extendSimplex y w ∘ (Fin.last _).succAbove = extendSimplex (y-b) (fun j => w ((Fin.last k).succAbove j))
    constructor
    · simp only [extendSimplex,Fin.snoc_last,b]
      rw [(Fin.last k).sum_univ_succAbove w]
      ring
    · funext t
      induction t using Fin.lastCases with
      | cast a => simp [extendSimplex]
      | last => simp [extendSimplex,b];ring


private theorem measurableSimplexMass {d : ℕ} (U : ℝ) :
    Measurable (fun v : Fin d → ℝ => simplexMass U v) := by
  have hs : MeasurableSet {v : Fin d → ℝ | ∀ i, 0 < v i} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  unfold simplexMass markedMass
  apply Measurable.ite hs _ measurable_const
  fun_prop

private theorem measurableExtend {d : ℕ} :
    Measurable (fun p : ℝ × (Fin d → ℝ) => extendSimplex p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  induction j using Fin.lastCases with
  | cast i => simp only [extendSimplex,Fin.snoc_castSucc];fun_prop
  | last => simp only [extendSimplex,Fin.snoc_last];fun_prop

set_option maxHeartbeats 700000 in
theorem Conjectures.Goldbach.FixedEvenMarkedSimplexSquareDepthExtraction : (by
  classical
  exact ∀ (k : ℕ) (y U l r : ℝ), 0 < U → U < l → l ≤ r → r ≤ y →
    let H := fun (d : ℕ) (v : Fin d → ℝ) =>
      (∑ E ∈ (Finset.univ : Finset (Fin d)).powerset,
        (-1 : ℝ)^E.card * (max (1 - (∑ j ∈ E, v j)/U) 0)^3)^2
    let A := fun (d : ℕ) (Y : ℝ) (g : (Fin (d+1) → ℝ) → ENNReal) =>
      (MeasureTheory.lintegral MeasureTheory.volume (fun w : Fin d → ℝ =>
        let v := Fin.snoc w (Y - ∑ j, w j)
        if ∀ j, 0 < v j then g v * ENNReal.ofReal (1 / ∏ j, v j) else 0)) /
          ((d+1).factorial : ENNReal)
    A (k+1) y (fun v =>
      ENNReal.ofReal (H (k+2) v) *
        (∑ j : Fin (k+2), if l ≤ v j ∧ v j < r then (1 : ENNReal) else 0)) =
    MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ico l r))
      (fun t : ℝ => ENNReal.ofReal (1/t) *
        A k (y-t) (fun v => ENNReal.ofReal (H (k+1) v)))) := by
  classical
  intro k y U l r hU hUl hlr hry H A
  let F := fun p : ℝ × (Fin k → ℝ) =>
    (Set.Ico l r).indicator (fun t : ℝ => ENNReal.ofReal (1/t) *
      simplexMass U (extendSimplex (y-t) p.2)) p.1
  have hF : Measurable F := by
    have he : Measurable (fun p : ℝ × (Fin k → ℝ) => extendSimplex (y-p.1) p.2) :=
      (measurableExtend (d:=k)).comp (show Measurable (fun p : ℝ × (Fin k → ℝ) => (y-p.1,p.2)) by fun_prop)
    unfold F
    simp only [Set.indicator]
    apply Measurable.ite (measurableSet_Ico.preimage measurable_fst) _ measurable_const
    exact Measurable.mul (by fun_prop) ((measurableSimplexMass U).comp he)
  let g := fun (i : Fin (k+2)) (w : Fin (k+1) → ℝ) =>
    let v := extendSimplex y w
    if l ≤ v i ∧ v i < r then simplexMass U v else 0
  have hg (i) : Measurable (g i) ∧ (∫⁻ w, g i w) = ∫⁻ p, F p := by
    obtain ⟨T,hT,he⟩ := splitSimplex y i
    have heq : g i = F ∘ T := by
      funext w
      have hh := (he w).1
      by_cases h : l ≤ extendSimplex y w i ∧ extendSimplex y w i < r
      · have hw : (T w).1 ∈ Set.Ico l r := hh ▸ h
        change (if l ≤ extendSimplex y w i ∧ extendSimplex y w i < r then _ else _) = F (T w)
        unfold F
        rw [if_pos h,Set.indicator_of_mem hw,massRemoval' hU i (hUl.trans_le h.1),hh,(he w).2]
      · have hw : (T w).1 ∉ Set.Ico l r := hh ▸ h
        change (if l ≤ extendSimplex y w i ∧ extendSimplex y w i < r then _ else _) = F (T w)
        unfold F
        rw [if_neg h,Set.indicator_of_notMem hw]
    rw [heq]
    refine ⟨hF.comp hT.measurable,?_⟩
    exact (lintegral_map hF hT.measurable).symm.trans (by rw [hT.map_eq])
  have lhs : A (k+1) y (fun v =>
      ENNReal.ofReal (H (k+2) v) * (∑ j : Fin (k+2), if l ≤ v j ∧ v j < r then (1 : ENNReal) else 0)) =
        (∑ i, ∫⁻ w, g i w) / (((k+2).factorial : ℕ) : ENNReal) := by
    unfold A
    rw [← lintegral_finsetSum _ (fun i _ => (hg i).1)]
    congr 1
    apply lintegral_congr
    intro w
    let v := extendSimplex y w
    change (if ∀ i, 0 < v i then ENNReal.ofReal (markedMass U v) *
      (∑ j, if l ≤ v j ∧ v j < r then (1 : ENNReal) else 0) * ENNReal.ofReal (1/∏ j, v j)
      else 0) = ∑ i, g i w
    by_cases h : ∀ i, 0 < v i
    · rw [if_pos h,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change _ = if l ≤ v i ∧ v i < r then simplexMass U v else 0
      by_cases hi : l ≤ v i ∧ v i < r <;> simp [hi,simplexMass,h]
    · rw [if_neg h]
      symm
      refine sum_eq_zero fun i _ => ?_
      change (if l ≤ v i ∧ v i < r then simplexMass U v else 0) = 0
      simp [simplexMass,h]
  have hInt : (∫⁻ p, F p) =
      ∫⁻ t in Set.Ico l r, ENNReal.ofReal (1/t) *
        ∫⁻ w : Fin k → ℝ, simplexMass U (extendSimplex (y-t) w) := by
    change (∫⁻ p, F p ∂(volume.prod volume)) = _
    rw [lintegral_prod F hF.aemeasurable,← lintegral_indicator measurableSet_Ico]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Set.Ico l r
    · simp only [F,Set.indicator_of_mem ht]
      apply lintegral_const_mul
      exact (measurableSimplexMass U).comp ((measurableExtend (d:=k)).comp (show Measurable (fun w : Fin k → ℝ => (y-t,w)) by fun_prop))
    · simp [F,Set.indicator_of_notMem ht]
  rw [lhs]
  simp_rw [fun i => (hg i).2]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ (k+1),Nat.cast_mul]
  have h1 : ((k+1+1 : ℕ) : ENNReal) ≠ 0 := by positivity
  have h2 : ((k+1+1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h3 : ((k+1).factorial : ENNReal) ≠ 0 := by positivity
  have h4 : ((k+1).factorial : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [div_eq_mul_inv,ENNReal.mul_inv (by simp) (by simp),mul_mul_mul_comm,
    ENNReal.mul_inv_cancel h1 h2,one_mul,hInt,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h3)]
  apply lintegral_congr
  intro t
  rw [mul_assoc]
  rfl

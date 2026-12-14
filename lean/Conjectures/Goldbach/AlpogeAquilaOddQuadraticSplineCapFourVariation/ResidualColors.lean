import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Minima
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Exclusions
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ColorTheory

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def partWeight {n : ℕ} (c : ℝ) (b : ℝ≥0∞) (x : Fin n → ℝ) := ∏ i, floorWeight c b (x i)

theorem partWeight_measurable (n : ℕ) (c : ℝ) (b : ℝ≥0∞) : Measurable (partWeight (n := n) c b) := by
  unfold partWeight
  exact Finset.measurable_prod _ fun i _ ↦ (floorWeight_measurable c b).comp (measurable_pi_apply i)

theorem partWeight_eq_above {n : ℕ} (c : ℝ) (b : ℝ≥0∞) (x : Fin n → ℝ) :
    partWeight c b x = (above c).indicator (fun _ ↦ b^n) x := by
  classical
  by_cases h : x ∈ above c
  · rw [Set.indicator_of_mem h]
    have hi (i) : x i ∈ Ici c := h i
    simp only [partWeight, floorWeight, Set.indicator_of_mem (hi _), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [Set.indicator_of_notMem h]
    change ¬∀ i, c ≤ x i at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply Finset.prod_eq_zero (mem_univ i)
    simp [floorWeight,not_le.mpr hi]

theorem rankMass_on {k : ℕ} (R : ℝ) {F G : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (h : ∀ x, (∀ i, 0 < x i) → (∑ i, x i) = R → F x ≤ G x) : rankMass R F ≤ rankMass R G := by
  apply setLIntegral_mono' (simplex_measurable _ _)
  intro u hu
  exact mul_le_mul_right (h _ (coord_pos hu) (coord_sum R u)) _

def highSite {n : ℕ} (U : ℝ) (i : Fin n) := {x : Fin n → ℝ | U < x i}

theorem highSite_measurable {n : ℕ} (U : ℝ) (i : Fin n) : MeasurableSet (highSite U i) :=
  measurableSet_lt measurable_const (measurable_pi_apply i)

theorem highSite_unique {n : ℕ} {U R : ℝ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = R) (hU : R ≤ 2*U) {i j : Fin n} (hi : x ∈ highSite U i)
    (hj : x ∈ highSite U j) : i = j := by
  by_contra hne
  have hp := sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ ({i,j} : Finset _)) (fun k _ _ ↦ hx k)
  simp only [sum_insert (by simpa using hne : i ∉ ({j} : Finset _)), sum_singleton,hs] at hp
  change U < x i at hi
  change U < x j at hj
  linarith

theorem marked_exclusion {k : ℕ} {E : Set (Fin (k+1) → ℝ)} (S : Fin (k+1) → Set (Fin (k+1) → ℝ))
    {F : (Fin (k+1) → ℝ) → ℝ≥0∞} {R : ℝ} (hm : Measurable F) (hE : MeasurableSet E)
    (hdis : ∀ x, (∀ j, 0 < x j) → ∑ j, x j = R → ∀ i, x ∈ S i → x ∉ E)
    (huniq : ∀ x, (∀ j, 0 < x j) → ∑ j, x j = R → ∀ i j, x ∈ S i → x ∈ S j → i = j) :
    rankMass R (E.indicator F) + rankMass R (fun x ↦ ∑ i, (S i).indicator F x) ≤ rankMass R F := by
  classical
  rw [← rankMass_add R (hm.indicator hE)]
  apply rankMass_on
  intro x hx hs
  by_cases hh : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hh
    rw [Set.indicator_of_notMem (hdis x hx hs i hi), zero_add, Finset.sum_eq_single i,
      Set.indicator_of_mem hi]
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj ↦ hji (huniq x hx hs j i hj hi)) _
    · simp
  · have hh' (i) : x ∉ S i := fun h ↦ hh ⟨i,h⟩
    simp only [Set.indicator_of_notMem (hh' _), Finset.sum_const_zero, add_zero]
    by_cases he : x ∈ E <;> simp [he]

theorem high_exclusion {k : ℕ} {c L U R : ℝ} (b : ℝ≥0∞) (hR : R = L+U) (hLU : L ≤ U) :
    rankMass (k := k) R ({x | hasCentralSubset x L U}.indicator (partWeight c b)) +
      rankMass (k := k) R (fun x ↦ ∑ i, (highSite U i).indicator (partWeight c b) x) ≤
        listTerm k (floorWeight c b) R := by
  apply marked_exclusion (highSite U) (partWeight_measurable _ _ _) (hasCentralSubset_measurable _ _)
  · intro x hx hs i hi
    exact no_subset_large (hs.trans hR) (fun j ↦ (hx j).le) i hi
  · intro x hx hs i j hi hj
    exact highSite_unique (fun t ↦ (hx t).le) hs (by linarith) hi hj

theorem high_integral {k : ℕ} {R U c : ℝ} (hU : 0 ≤ U) (hc : c ≤ U) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    rankMass (k := k+1) R (fun x ↦ ∑ i, (highSite U i).indicator (partWeight c b) x) =
      ∫⁻ a in Ioo U R, ENNReal.ofReal a⁻¹ * (b * listTerm k (floorWeight c b) (R-a)) := by
  let G := fun (i : Fin (k+2)) ↦ (highSite U i).indicator (partWeight c b)
  have hmeas (i) : Measurable (G i) := (partWeight_measurable _ _ _).indicator (highSite_measurable _ _)
  have hs : equivariant G := by
    intro e i x
    by_cases h : U < x (e i)
    · simp [G, highSite, h, Function.comp_apply, partWeight, ← Equiv.prod_comp e (fun j ↦ floorWeight c b (x j))]
    · simp [G, highSite, h, Function.comp_apply]
  change rankMass R (fun x ↦ ∑ i, G i x) = _
  rw [rank_mark_sum R hmeas hs, rank_head_integral R (hmeas 0)]
  let H := fun a ↦ ENNReal.ofReal a⁻¹ * (b * listTerm k (floorWeight c b) (R-a))
  have hset : Ioi U ∩ Ioo 0 R = Ioo U R := by
    ext x
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hU.trans_lt h.1,h.2⟩⟩
  change _ = ∫⁻ a in Ioo U R, H a
  rw [← hset, ← setLIntegral_indicator measurableSet_Ioi H]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  by_cases h : U < a
  · rw [Set.indicator_of_mem (show a ∈ Ioi U from h)]
    have he : (fun v ↦ G 0 (Fin.cons a v)) = fun v ↦ b * partWeight (n := k+1) c b v := by
      funext v
      simp [G,highSite,h,partWeight,Fin.prod_univ_succ,floorWeight,hc.trans h.le]
    dsimp only
    rw [he,rankMass_const_mul _ _ hb]
    rfl
  · rw [Set.indicator_of_notMem (show a ∉ Ioi U from h)]
    have he : (fun v ↦ G 0 (Fin.cons a v)) = fun _ : Fin (k+1) → ℝ ↦ 0 := by
      funext v
      simp [G,highSite,h]
    dsimp only
    rw [he,rankMass_zero,mul_zero]

def smallTotal {n : ℕ} (U : ℝ) (i : Fin n) (x : Fin n → ℝ) :=
  ∑ j, if j ≠ i ∧ x j ≤ U-x i then x j else 0

def shortSite {n : ℕ} (L U : ℝ) (i : Fin n) :=
  {x : Fin n → ℝ | U/2 < x i ∧ x i < L ∧ (∀ j, j ≠ i → x j < x i) ∧ smallTotal U i x < L-x i}

theorem smallTotal_eq {n : ℕ} (U : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    smallTotal U i x = ∑ j ∈ (univ.erase i).filter (fun j ↦ x j ≤ U-x i), x j := by
  rw [smallTotal, ← Finset.sum_filter]
  congr 1
  ext j
  simp

theorem smallTotal_measurable {n : ℕ} (U : ℝ) (i : Fin n) : Measurable (smallTotal U i) := by
  unfold smallTotal
  apply Finset.measurable_sum
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · simp only [hj,ne_eq,not_false_eq_true,true_and]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) (measurable_const.sub (measurable_pi_apply _)))
      (measurable_pi_apply _) measurable_const

theorem smallTotal_reindex {n : ℕ} (U : ℝ) (i : Fin n) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    smallTotal U i (x ∘ e) = smallTotal U (e i) x := by
  have hn (j : Fin n) : (e j ≠ e i) ↔ j ≠ i := e.injective.ne_iff
  simpa only [smallTotal,Function.comp_apply,hn] using
    Equiv.sum_comp e (fun j ↦ if j ≠ e i ∧ x j ≤ U-x (e i) then x j else 0)

theorem shortSite_measurable {n : ℕ} (L U : ℝ) (i : Fin n) : MeasurableSet (shortSite L U i) := by
  have he : shortSite L U i = {x | U/2 < x i} ∩ ({x | x i < L} ∩
      ((⋂ j : {j : Fin n // j ≠ i}, {x | x j < x i}) ∩ {x | smallTotal U i x < L-x i})) := by
    ext x
    simp only [shortSite,Set.mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall]
  rw [he]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    ((MeasurableSet.iInter fun j : {j : Fin n // j ≠ i} ↦ measurableSet_lt (measurable_pi_apply j.1) (measurable_pi_apply i)).inter
    (measurableSet_lt (smallTotal_measurable _ _) (measurable_const.sub (measurable_pi_apply _)))))

theorem shortSite_reindex {n : ℕ} (L U : ℝ) (i : Fin n) (x : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    (x ∘ e) ∈ shortSite L U i ↔ x ∈ shortSite L U (e i) := by
  simp only [shortSite,Set.mem_ofPred_eq,Function.comp_apply,smallTotal_reindex]
  have he : (∀ j, j ≠ i → x (e j) < x (e i)) ↔ (∀ j, j ≠ e i → x j < x (e i)) := by
    constructor
    · intro h j hj
      obtain ⟨w,rfl⟩ := e.surjective j
      exact h w (fun hw ↦ hj (congrArg e hw))
    · intro h j hj
      exact h (e j) (fun hs ↦ hj (e.injective hs))
  rw [he]

theorem both_exclusion {k : ℕ} {c L U R : ℝ} (b : ℝ≥0∞) (hR : R = L+U) (hLU : L ≤ U) :
    rankMass (k := k) R ({x | hasCentralSubset x L U}.indicator (partWeight c b)) +
      (rankMass (k := k) R (fun x ↦ ∑ i, (highSite U i).indicator (partWeight c b) x) +
       rankMass (k := k) R (fun x ↦ ∑ i, (shortSite L U i).indicator (partWeight c b) x)) ≤
        listTerm k (floorWeight c b) R := by
  let S := fun i : Fin (k+1) ↦ highSite U i ∪ shortSite L U i
  have hn (x : Fin (k+1) → ℝ) (hx : ∀ j, 0 < x j) (hs : ∑ j, x j = R) (i) (hi : x ∈ S i) :
      ¬hasCentralSubset x L U := by
    rcases hi with hi | hi
    · exact no_subset_large (hs.trans hR) (fun j ↦ (hx j).le) i hi
    · exact no_subset_small_total (hs.trans hR) (fun j ↦ (hx j).le) i (by rw [← smallTotal_eq]; exact hi.2.2.2)
  have hu (x : Fin (k+1) → ℝ) (hx : ∀ j, 0 < x j) (hs : ∑ j, x j = R) (i j) (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    by_contra hne
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hne (highSite_unique (fun t ↦ (hx t).le) hs (by linarith) hi hj)
    · exact (not_lt_of_ge (le_of_lt (show U < x i from hi))) ((hj.2.2.1 i hne).trans_le (hj.2.1.le.trans hLU))
    · exact (not_lt_of_ge (le_of_lt (show U < x j from hj))) ((hi.2.2.1 j (Ne.symm hne)).trans_le (hi.2.1.le.trans hLU))
    · exact (not_lt_of_ge (hi.2.2.1 j (Ne.symm hne)).le) (hj.2.2.1 i hne)
  have he (i : Fin (k+1)) (x) : (S i).indicator (partWeight c b) x =
      (highSite U i).indicator (partWeight c b) x + (shortSite L U i).indicator (partWeight c b) x := by
    by_cases h : x ∈ highSite U i
    · have hn' : x ∉ shortSite L U i := fun q ↦ (not_lt_of_ge (q.2.1.le.trans hLU)) h
      simp [S, h, hn']
    · by_cases hs : x ∈ shortSite L U i <;> simp [S,h,hs]
  have H := marked_exclusion S (partWeight_measurable _ c b) (hasCentralSubset_measurable L U) hn hu
  change _ ≤ rankMass R (partWeight c b)
  simpa only [he, Finset.sum_add_distrib, rankMass_add _ (Finset.measurable_sum _ (fun i _ ↦
    (partWeight_measurable _ _ _).indicator (highSite_measurable U i)))] using H

def residualSite {n : ℕ} (L U a : ℝ) := {v : Fin n → ℝ |
  (∀ j, v j < a) ∧ (∑ j, if v j ≤ U-a then v j else 0) < L-a}

theorem short_cons {k : ℕ} (L U a : ℝ) (v : Fin (k+1) → ℝ) :
    Fin.cons a v ∈ shortSite L U 0 ↔ a ∈ Set.Ioo (U/2) L ∧ v ∈ residualSite L U a := by
  simp only [shortSite,smallTotal,residualSite,Set.mem_ofPred_eq, Fin.cons_zero, Fin.sum_univ_succ,
    Fin.cons_succ,Fin.forall_fin_succ,ne_eq,not_true_eq_false,false_and,ite_false,zero_add,
    Fin.succ_ne_zero,not_false_eq_true,true_and,forall_false,forall_const,Set.mem_Ioo,and_assoc]

theorem short_integral {k : ℕ} {R L U c : ℝ} (hU : 0 ≤ U) (hL : L ≤ R) (hc : c ≤ U/2)
    {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    rankMass (k := k+1) R (fun x ↦ ∑ i, (shortSite L U i).indicator (partWeight c b) x) =
      ∫⁻ a in Set.Ioo (U/2) L, ENNReal.ofReal a⁻¹ * (b * rankMass (k := k) (R-a)
        ((residualSite L U a).indicator (partWeight c b))) := by
  let G := fun (i : Fin (k+2)) ↦ (shortSite L U i).indicator (partWeight c b)
  have hmeas (i) : Measurable (G i) := (partWeight_measurable _ _ _).indicator (shortSite_measurable _ _ _)
  have hs : equivariant G := by
    intro e i x
    by_cases h : x ∈ shortSite L U (e i)
    · rw [show G i (x ∘ e) = partWeight c b (x ∘ e) from Set.indicator_of_mem ((shortSite_reindex L U i x e).mpr h) _,
        show G (e i) x = partWeight c b x from Set.indicator_of_mem h _]
      exact Equiv.prod_comp e (fun j ↦ floorWeight c b (x j))
    · rw [show G i (x ∘ e) = 0 from Set.indicator_of_notMem (fun q ↦ h ((shortSite_reindex L U i x e).mp q)) _,
        show G (e i) x = 0 from Set.indicator_of_notMem h _]
  change rankMass R (fun x ↦ ∑ i, G i x) = _
  rw [rank_mark_sum R hmeas hs, rank_head_integral R (hmeas 0)]
  let H := fun a ↦ ENNReal.ofReal a⁻¹ * (b * rankMass (k := k) (R-a) ((residualSite L U a).indicator (partWeight c b)))
  have hset : Set.Ioo (U/2) L ∩ Set.Ioo 0 R = Set.Ioo (U/2) L := by
    apply Set.inter_eq_left.mpr
    intro x h
    exact ⟨by linarith [h.1], h.2.trans_le hL⟩
  change _ = ∫⁻ a in Set.Ioo (U/2) L, H a
  rw [← hset, ← setLIntegral_indicator measurableSet_Ioo H]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  by_cases h : a ∈ Set.Ioo (U/2) L
  · rw [Set.indicator_of_mem h]
    have he : (fun v ↦ G 0 (Fin.cons a v)) = fun v : Fin (k+1) → ℝ ↦ b * (residualSite L U a).indicator (partWeight c b) v := by
      funext v
      by_cases hv : v ∈ residualSite L U a
      · rw [show G 0 (Fin.cons a v) = partWeight c b (Fin.cons a v) from Set.indicator_of_mem ((short_cons L U a v).mpr ⟨h,hv⟩) _,
          Set.indicator_of_mem hv]
        simp [partWeight,Fin.prod_univ_succ,floorWeight,hc.trans h.1.le]
      · rw [show G 0 (Fin.cons a v) = 0 from Set.indicator_of_notMem (fun q ↦ hv ((short_cons _ _ _ _).mp q).2) _,
          Set.indicator_of_notMem hv,mul_zero]
    dsimp only
    rw [he,rankMass_const_mul _ _ hb]
  · rw [Set.indicator_of_notMem h]
    have he : (fun v ↦ G 0 (Fin.cons a v)) = fun _ : Fin (k+1) → ℝ ↦ 0 := by
      funext v
      exact Set.indicator_of_notMem (fun q ↦ h ((short_cons _ _ _ _).mp q).1) _
    dsimp only
    rw [he,rankMass_zero,mul_zero]

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

def smallJump (c d : ℝ) (b : ℝ≥0∞) := (Iic d).indicator (floorWeight c b)

def mediumJump (d a : ℝ) (b : ℝ≥0∞) := (Ioo d a).indicator (fun _ ↦ b)

theorem smallJump_measurable (c d : ℝ) (b : ℝ≥0∞) : Measurable (smallJump c d b) :=
  (floorWeight_measurable c b).indicator measurableSet_Iic

theorem mediumJump_measurable (d a : ℝ) (b : ℝ≥0∞) : Measurable (mediumJump d a b) :=
  measurable_const.indicator measurableSet_Ioo

def binaryGate (s : ℕ) (l : ℝ) (p : (ℝ × ℕ) × ℕ) := by
  classical
  exact if (0 < p.1.1 ∧ p.1.1 < l) ∧ Odd (p.1.2+p.2+s) then (1:ℝ≥0∞) else 0

theorem binaryGate_measurable (s : ℕ) (l : ℝ) : Measurable (binaryGate s l) := by
  have hL : Measurable (fun p : (ℝ × ℕ) × ℕ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hN : Measurable (fun p : (ℝ × ℕ) × ℕ ↦ p.1.2+p.2+s) :=
    ((measurable_snd.comp measurable_fst).add measurable_snd).add_const _
  have hO : MeasurableSet {i : ℕ | Odd i} := MeasurableSet.of_discrete
  exact Measurable.ite (((measurableSet_lt (measurable_const (a := (0 : ℝ))) hL).inter
    (measurableSet_lt hL (measurable_const (a := l)))).inter (hN hO)) measurable_const measurable_const

def colorSmallTotal : ((ℝ × ℕ) × ℕ) →+ ℝ :=
  (AddMonoidHom.fst ℝ ℕ).comp (AddMonoidHom.fst (ℝ × ℕ) ℕ)

def colorSize : ((ℝ × ℕ) × ℕ) →+ ℕ :=
  (AddMonoidHom.snd ℝ ℕ).comp (AddMonoidHom.fst (ℝ × ℕ) ℕ) + AddMonoidHom.snd (ℝ × ℕ) ℕ

theorem binarySummary_size {n : ℕ} (χ : Fin n → Bool) (v : Fin n → ℝ) :
    (∑ i, splitState (χ i) (v i)).1.2+(∑ i, splitState (χ i) (v i)).2 = n := by
  change colorSize (∑ i, splitState (χ i) (v i)) = n
  have he (i : Fin n) : colorSize (splitState (χ i) (v i)) = 1 := by cases h : χ i <;> simp [splitState,colorSize]
  rw [map_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one,Nat.cast_id]

theorem binarySummary_small {n : ℕ} (d : ℝ) (v : Fin n → ℝ) :
    (∑ i, splitState (decide (d < v i)) (v i)).1.1 = ∑ i, if v i ≤ d then v i else 0 := by
  change colorSmallTotal (∑ i, splitState (decide (d < v i)) (v i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d < v i
  · simp [h,splitState,colorSmallTotal,not_le.mpr h]
  · simp [h,splitState,colorSmallTotal,le_of_not_gt h]

theorem nonzero_split {c d a x : ℝ} {b : ℝ≥0∞} (hc : c ≤ d) (hda : d < a) (j : Bool)
    (h : splitWeight (smallJump c d b) (mediumJump d a b) j x ≠ 0) :
    j = decide (d < x) ∧ x < a ∧
      splitWeight (smallJump c d b) (mediumJump d a b) j x = floorWeight c b x := by
  cases j
  · have hx : x ∈ Iic d := by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
    have hn : ¬ d < x := not_lt_of_ge hx
    exact ⟨by simp [hn],lt_of_le_of_lt hx hda,Set.indicator_of_mem hx _⟩
  · change (Ioo d a).indicator (fun _ ↦ b) x ≠ 0 at h
    have hx : x ∈ Ioo d a := by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
    have hm : x ∈ Ici c := hc.trans hx.1.le
    refine ⟨by simp [hx.1],hx.2,?_⟩
    change (Ioo d a).indicator (fun _ ↦ b) x = (Ici c).indicator (fun _ ↦ b) x
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hm]

theorem product_split {n : ℕ} {c d a : ℝ} {b : ℝ≥0∞} (hc : c ≤ d) (hda : d < a)
    (χ : Fin n → Bool) (v : Fin n → ℝ)
    (hp : (∏ i, splitWeight (smallJump c d b) (mediumJump d a b) (χ i) (v i)) ≠ 0) :
    χ = (fun i ↦ decide (d < v i)) ∧ (∀ i, v i < a) ∧
      (∏ i, splitWeight (smallJump c d b) (mediumJump d a b) (χ i) (v i)) = partWeight c b v := by
  have hn (i : Fin n) := nonzero_split hc hda (χ i) (x := v i) (b := b)
    (fun h ↦ hp (Finset.prod_eq_zero (mem_univ i) h))
  exact ⟨funext (fun i ↦ (hn i).1),fun i ↦ (hn i).2.1,Finset.prod_congr rfl (fun i _ ↦ (hn i).2.2)⟩

theorem zero_color_word {n : ℕ} {c d a : ℝ} {b : ℝ≥0∞} (hc : c ≤ d) (hda : d < a)
    (H : (ℝ × ℕ) × ℕ → ℝ≥0∞) (v : Fin n → ℝ) {χ : Fin n → Bool} (hm : χ ≠ fun i ↦ decide (d < v i)) :
    wordValue (splitWeight (smallJump c d b) (mediumJump d a b)) splitState H χ v = 0 := by
  have hz : (∏ i, splitWeight (smallJump c d b) (mediumJump d a b) (χ i) (v i)) = 0 := by
    by_contra hn
    exact hm (product_split hc hda χ v hn).1
  simp only [wordValue,hz,zero_mul]

theorem residual_word {n s : ℕ} {c L U a : ℝ} {b : ℝ≥0∞} (hc : c ≤ U-a) (hda : U-a < a)
    (v : Fin n → ℝ) :
    withColor (splitWeight (smallJump c (U-a) b) (mediumJump (U-a) a b)) splitState (binaryGate s (L-a)) true v ≤
      if Odd (n+s) then (residualSite L U a).indicator (partWeight c b) v else 0 := by
  classical
  let χ : Fin n → Bool := fun i ↦ decide (U-a < v i)
  rw [withColor,Finset.sum_eq_single χ]
  · by_cases hcount : wordCount true χ = 0
    · rw [ite_eq_left hcount]
      exact zero_le
    rw [ite_eq_right hcount]
    let p := ∑ i, splitState (χ i) (v i)
    let w := splitWeight (smallJump c (U-a) b) (mediumJump (U-a) a b)
    change (∏ i, w (χ i) (v i))*binaryGate s (L-a) p ≤ _
    by_cases hw : (∏ i, w (χ i) (v i)) = 0
    · rw [hw,zero_mul]
      exact zero_le
    obtain ⟨_,hsmall,hprod⟩ := product_split hc hda χ v hw
    have hsize : p.1.2+p.2 = n := binarySummary_size χ v
    have hsum : p.1.1 = ∑ i, if v i ≤ U-a then v i else 0 := binarySummary_small _ _
    by_cases hgate : (0 < p.1.1 ∧ p.1.1 < L-a) ∧ Odd (p.1.2+p.2+s)
    · have hs : Odd (n+s) := by simpa only [hsize] using hgate.2
      have hm : v ∈ residualSite L U a := ⟨hsmall,hsum ▸ hgate.1.2⟩
      rw [binaryGate,ite_eq_left hgate,mul_one,ite_eq_left hs,Set.indicator_of_mem hm]
      exact hprod.le
    · rw [binaryGate,ite_eq_right hgate,mul_zero]
      exact zero_le
  · intro j _ hj
    rw [zero_color_word hc hda _ _ hj]
    simp
  · simp

def shortResidual (m : ℕ) (c R L U : ℝ) (b : ℝ≥0∞) (a : ℝ) :=
  ∑' k, if Odd (k+1+m) then rankMass (k := k) (R-a) ((residualSite L U a).indicator (partWeight c b)) else 0

theorem binary_below_short (s : ℕ) {c R L U a : ℝ} {b : ℝ≥0∞} (hc : c ≤ U-a) (hda : U-a < a) :
    (∑' i, ∫⁻ z, listTerm i (smallJump c (U-a) b) z *
      ∑' j, listTerm j (mediumJump (U-a) a b) (R-a-z) * binaryGate s (L-a) ((z,i+1),j+1))
      ≤ shortResidual s c R L U b a := by
  have he := binaryFiber (R-a) (smallJump_measurable c (U-a) b) (mediumJump_measurable (U-a) a b)
    (binaryGate_measurable s (L-a))
  apply (le_add_self (b := ∑' j, listTerm j (mediumJump (U-a) a b) (R-a) * binaryGate s (L-a) ((0,0),j+1))).trans
  rw [← he]
  apply tsum_le_tsum
  intro k
  dsimp only
  by_cases h : Odd (k+1+s)
  · rw [ite_eq_left h]
    exact rankMass_mono _ (fun v ↦ by simpa only [ite_eq_left h] using residual_word (s := s) hc hda v (L := L) (b := b))
  · rw [ite_eq_right h,← rankMass_zero (k := k) (R := R-a)]
    exact rankMass_mono _ (fun v ↦ by simpa only [ite_eq_right h] using residual_word (s := s) hc hda v (L := L) (b := b))

end HardFloor
end AquilaSpline

end
end

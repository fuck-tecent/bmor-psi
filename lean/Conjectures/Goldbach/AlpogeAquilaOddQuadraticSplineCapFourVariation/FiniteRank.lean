import Mathlib

section

noncomputable section

open Finset MeasureTheory Set

namespace AquilaSpline

def simplex (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ (∑ i, u i) < R}

def coord {k : ℕ} (R : ℝ) (u : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc u (R - ∑ i, u i)

def diff {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (u : ι → ℝ) : ℝ :=
  ∑ J ∈ (univ : Finset ι).powerset, (-1 : ℝ) ^ J.card * f (∑ i ∈ J, u i)

def density {k : ℕ} (R : ℝ) (f : ℝ → ℝ) (u : Fin k → ℝ) : ℝ :=
  |diff f (coord R u)| / ((Nat.factorial (k + 1) : ℝ) * ∏ i, coord R u i)

def variation (R : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ u in simplex k R, density R f u

theorem coord_sum {k : ℕ} (R : ℝ) (u : Fin k → ℝ) : ∑ i, coord R u i = R := by
  simp [coord, Fin.sum_snoc]

theorem coord_pos {k : ℕ} {R : ℝ} {u : Fin k → ℝ} (hu : u ∈ simplex k R)
    (i : Fin (k + 1)) : 0 < coord R u i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [coord] using sub_pos.mpr hu.2
  · simpa [coord] using hu.1 j

theorem simplex_measurable (k : ℕ) (R : ℝ) : MeasurableSet (simplex k R) := by
  have h : simplex k R = (⋂ i : Fin k, {u : Fin k → ℝ | 0 < u i}) ∩
      {u : Fin k → ℝ | ∑ i, u i < R} := by
    ext u
    simp [simplex]
  rw [h]
  exact (MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (measurableSet_lt (by fun_prop) measurable_const)

theorem coord_component {k : ℕ} (R : ℝ) (i : Fin (k + 1)) :
    Continuous (fun u : Fin k → ℝ ↦ coord R u i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [coord, Fin.snoc_last]
    fun_prop
  · simp only [coord, Fin.snoc_castSucc]
    fun_prop

theorem density_measurable {k : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (R : ℝ) :
    Measurable (density (k := k) R f) := by
  have h (i : Fin (k + 1)) := (coord_component (k := k) R i).measurable
  unfold density diff
  fun_prop

theorem diff_even {ι : Type*} [Fintype ι] (he : Even (Fintype.card ι))
    {u : ι → ℝ} (hu : ∑ i, u i = 1) {f : ℝ → ℝ} (hf : ∀ x, f (1 - x) = -f x) :
    diff f u = 0 := by
  classical
  let F := fun J : Finset ι ↦ (-1 : ℝ)^J.card * f (∑ i ∈ J, u i)
  have hp (J : Finset ι) : (-1 : ℝ)^Jᶜ.card = (-1 : ℝ)^J.card := by
    rw [neg_one_pow_congr]
    rw [Finset.card_compl, Nat.even_sub J.card_le_univ, iff_iff_eq]
    simp [he]
  have hs (J : Finset ι) : ∑ i ∈ Jᶜ, u i = 1 - ∑ i ∈ J, u i := by
    linarith [J.sum_compl_add_sum u]
  have hF (J : Finset ι) : F Jᶜ = -F J := by
    dsimp only [F]
    rw [hp, hs, hf, mul_neg]
  let e : Finset ι ≃ Finset ι := Function.Involutive.toPerm compl compl_involutive
  have h := e.sum_comp F
  change (∑ J : Finset ι, F Jᶜ) = ∑ J : Finset ι, F J at h
  simp only [hF, Finset.sum_neg_distrib] at h
  change (∑ J ∈ (univ : Finset ι).powerset, F J) = 0
  rw [Finset.powerset_univ]
  linarith

theorem even_density {k : ℕ} (hk : Even (k + 1)) {f : ℝ → ℝ}
    (hf : ∀ x, f (1 - x) = -f x) (u : Fin k → ℝ) : density 1 f u = 0 := by
  have he : Even (Fintype.card (Fin (k + 1))) := by simpa using hk
  simp [density, diff_even he (coord_sum 1 u) hf]

theorem even_variation {k : ℕ} (hk : Even (k + 1)) {f : ℝ → ℝ}
    (hf : ∀ x, f (1 - x) = -f x) : variation 1 f k = 0 := by
  simp [variation, even_density hk hf]

theorem prime_density {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) (u : Fin 0 → ℝ) :
    density 1 f u = 0 := by
  have hs : (univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  have hc : coord 1 u 0 = 1 := by
    change coord 1 u (Fin.last 0) = 1
    rw [coord, Fin.snoc_last]
    simp
  simp only [density, diff, hs]
  simp [hc, h0, h1]

end AquilaSpline

end
end

section

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def stepDiff (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x + a)

theorem diff_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (u : κ → ℝ) (f : ℝ → ℝ) :
    diff f (u ∘ e) = diff f u := by
  classical
  simp only [diff, Finset.powerset_univ]
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  simp [Equiv.finsetCongr_apply]

private theorem powerset_map_embed {ι κ : Type*} (e : ι ↪ κ) (s : Finset ι) :
    (s.map e).powerset = s.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  classical
  ext t
  constructor
  · intro ht
    rw [Finset.mem_powerset] at ht
    let a := s.filter (fun i ↦ e i ∈ t)
    refine mem_map.mpr ⟨a, Finset.mem_powerset.mpr (filter_subset _ _), ?_⟩
    change a.map e = t
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp (ht hj)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨hi, hj⟩, rfl⟩
  · intro ht
    obtain ⟨a, ha, rfl⟩ := mem_map.mp ht
    exact Finset.mem_powerset.mpr (map_subset_map.mpr (Finset.mem_powerset.mp ha))

theorem diff_cons {n : ℕ} (a : ℝ) (u : Fin n → ℝ) (f : ℝ → ℝ) :
    diff f (Fin.cons a u) = diff (stepDiff a f) u := by
  classical
  let e := Fin.succEmb n
  have hu : (univ : Finset (Fin (n+1))) = insert 0 (univ.map e) := by
    rw [Fin.univ_succ, Finset.cons_eq_insert]
    rfl
  have h0 (s : Finset (Fin n)) : 0 ∉ s.map e := by simp [e, Finset.mem_map]
  unfold diff
  rw [hu, Finset.sum_powerset_insert (h0 _), powerset_map_embed]
  simp only [Finset.sum_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    Finset.card_map, Finset.card_insert_of_notMem (h0 _), Finset.sum_insert (h0 _),
    Fin.cons_zero, e]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp [stepDiff, pow_succ, add_comm]
  ring

def exchange {k : ℕ} (R : ℝ) (i : Fin k) (u : Fin k → ℝ) : Fin k → ℝ :=
  Function.update u i (R - ∑ j, u j)

theorem sum_exchange {n : ℕ} (R : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    ∑ j, exchange R i u j = R - u i := by
  rw [i.sum_univ_succAbove]
  simp [exchange, i.sum_univ_succAbove u]
  ring

theorem exchange_preserving {n : ℕ} (R : ℝ) (i : Fin (n+1)) :
    MeasurePreserving (exchange R i) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ i
  have hswap : MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → _) volume volume :=
    Measure.measurePreserving_swap
  have hback : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → _) volume volume :=
    Measure.measurePreserving_swap
  have hsum : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ ∑ j, p.1 j) :=
    Finset.measurable_sum Finset.univ (fun j _ ↦ (measurable_pi_apply j).comp measurable_fst)
  have hm : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ (R - ∑ j, p.1 j) - p.2) :=
    (measurable_const.sub hsum).sub measurable_snd
  have hmp : MeasurePreserving
      (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, (R - ∑ j, p.1 j) - p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product (g := fun v a ↦ (R - ∑ j, v j) - a)
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ)) hm
      (ae_of_all _ fun v ↦ (volume.measurePreserving_sub_left (R - ∑ j, v j)).map_eq)
  convert (he.symm e).comp (hback.comp (hmp.comp (hswap.comp he))) using 1
  unfold Function.comp
  funext u
  change exchange R i u = i.insertNth ((R - ∑ j, u (i.succAbove j)) - u i) (i.removeNth u)
  rw [Fin.insertNth_removeNth, exchange, i.sum_univ_succAbove u]
  congr 1
  ring

theorem exchange_mem {n : ℕ} (R : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    exchange R i u ∈ simplex (n+1) R ↔ u ∈ simplex (n+1) R := by
  change ( (∀ j, 0 < exchange R i u j) ∧ (∑ j, exchange R i u j) < R ) ↔ _
  rw [sum_exchange]
  constructor
  · rintro ⟨h1, h2⟩
    have hi := h1 i
    simp [exchange] at hi
    refine ⟨fun j ↦ ?_, hi⟩
    by_cases hj : j = i
    · subst j
      linarith
    · simpa [exchange, hj] using h1 j
  · rintro ⟨h1, h2⟩
    refine ⟨fun j ↦ ?_, by linarith [h1 i]⟩
    by_cases hj : j = i
    · subst j
      simpa [exchange] using sub_pos.mpr h2
    · simpa [exchange, hj] using h1 j

theorem coord_exchange {n : ℕ} (R : ℝ) (i : Fin (n+1)) (u : Fin (n+1) → ℝ) :
    coord R (exchange R i u) =
      coord R u ∘ Equiv.swap i.castSucc (Fin.last (n+1)) := by
  classical
  funext j
  refine Fin.lastCases ?_ (fun l ↦ ?_) j
  · simp [coord, sum_exchange]
  · by_cases hl : l = i
    · subst l
      simp [coord, exchange]
    · have hne : l.castSucc ≠ i.castSucc := by simpa using hl
      simp [coord, exchange, hl,
        Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last l)]

end AquilaSpline

end
end

section

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def symmetric {n : ℕ} {α : Type*} (F : (Fin n → ℝ) → α) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) (u : Fin n → ℝ), F (u ∘ e) = F u

def slice {k : ℕ} (R : ℝ) (F : (Fin (k+1) → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u in simplex k R, F (coord R u)

theorem coord_measurable {k : ℕ} (R : ℝ) :
    Measurable (coord (k := k) R) :=
  Measurable.of_eval fun i ↦ (coord_component R i).measurable

theorem slice_exchange {k : ℕ} (R : ℝ) (i : Fin (k+1))
    {F : (Fin (k+2) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    slice R (fun x ↦ F (x ∘ Equiv.swap i.castSucc (Fin.last (k+1)))) = slice R F := by
  have hp := (exchange_preserving R i).restrict_preimage (simplex_measurable (k+1) R)
  have hpre : exchange R i ⁻¹' simplex (k+1) R = simplex (k+1) R :=
    Set.ext (exchange_mem R i)
  rw [hpre] at hp
  simpa only [slice, Function.comp_apply, ← coord_exchange] using
    hp.lintegral_comp (hF.comp (coord_measurable R))

theorem slice_mark {k : ℕ} (R : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) (hs : symmetric F) (i : Fin (k+2)) :
    slice R (fun x ↦ ENNReal.ofReal (x i) * F x) =
      slice R (fun x ↦ ENNReal.ofReal (x (Fin.last (k+1))) * F x) := by
  refine Fin.lastCases rfl (fun j ↦ ?_) i
  let e := Equiv.swap j.castSucc (Fin.last (k+1))
  have he (x : Fin (k+2) → ℝ) : (x ∘ e) (Fin.last (k+1)) = x j.castSucc := by simp [e]
  have h := slice_exchange R j (F := fun x ↦ ENNReal.ofReal (x (Fin.last (k+1))) * F x)
    ((ENNReal.measurable_ofReal.comp (measurable_pi_apply _)).mul hm)
  change (slice R (fun x ↦ ENNReal.ofReal ((x ∘ e) (Fin.last (k+1))) * F (x ∘ e))) = _ at h
  have hF (x : Fin (k+2) → ℝ) : F (x ∘ e) = F x := hs e x
  simpa only [he, hF] using h

theorem slice_sum_mark {k : ℕ} (R : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) (hs : symmetric F) :
    ENNReal.ofReal R * slice R F =
      (↑(k+2) : ℝ≥0∞) * slice R (fun x ↦ ENNReal.ofReal (x 0) * F x) := by
  rw [slice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ u in simplex (k+1) R,
        ∑ j, ENNReal.ofReal (coord R u j) * F (coord R u) := by
      apply setLIntegral_congr_fun (simplex_measurable _ _)
      intro u hu
      dsimp only
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (coord_pos hu i).le),
        coord_sum]
    _ = ∑ j : Fin (k+2), slice R (fun x ↦ ENNReal.ofReal (x j) * F x) :=
      lintegral_finsetSum _ (fun i _ ↦
        (ENNReal.measurable_ofReal.comp (coord_component R i).measurable).mul
          (hm.comp (coord_measurable R)))
    _ = _ := by
      have h (i : Fin (k+2)) := (slice_mark R hm hs i).trans (slice_mark R hm hs 0).symm
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem coord_cons {k : ℕ} (R a : ℝ) (u : Fin k → ℝ) :
    coord R (Fin.cons a u) = Fin.cons a (coord (R-a) u) := by
  simp only [coord, Fin.sum_cons, Fin.cons_snoc_eq_snoc_cons, sub_sub]

theorem cons_mem {k : ℕ} (R a : ℝ) (u : Fin k → ℝ) :
    Fin.cons a u ∈ simplex (k+1) R ↔ a ∈ Ioo 0 R ∧ u ∈ simplex k (R-a) := by
  change ((∀ i, 0 < (Fin.cons a u : Fin (k+1) → ℝ) i) ∧ (∑ i, (Fin.cons a u : Fin (k+1) → ℝ) i) < R) ↔ _
  rw [Fin.forall_fin_succ, Fin.sum_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, simplex, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨ha, hu⟩, hR⟩
    have hn : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ ↦ (hu i).le)
    exact ⟨⟨ha, by linarith⟩, hu, by linarith⟩
  · rintro ⟨ha, hu, hR⟩
    exact ⟨⟨ha.1, hu⟩, by linarith⟩

theorem slice_fubini {k : ℕ} (R : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) :
    slice R F = ∫⁻ a in Ioo 0 R, slice (R-a) (fun x ↦ F (Fin.cons a x)) := by
  let G := (simplex (k+1) R).indicator (fun u ↦ F (coord R u))
  have hG : Measurable G := (hm.comp (coord_measurable R)).indicator (simplex_measurable _ _)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) ↦ ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  have hinv (p : ℝ × (Fin k → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    change (0 : Fin (k+1)).insertNth (α := fun _ ↦ ℝ) p.1 p.2 = _
    exact Fin.insertNth_zero _ _
  calc
    _ = ∫⁻ u, G u := (lintegral_indicator (simplex_measurable _ _) _).symm
    _ = ∫⁻ p : ℝ × (Fin k → ℝ), G (e.symm p) := ((he.symm e).lintegral_comp hG).symm
    _ = ∫⁻ a : ℝ, ∫⁻ u : Fin k → ℝ, G (Fin.cons a u) := by
      rw [show (volume : Measure (ℝ × (Fin k → ℝ))) = volume.prod volume from rfl,
        lintegral_prod (fun p : ℝ × (Fin k → ℝ) ↦ G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
      simp only [hinv]
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ Ioo 0 R
      · rw [Set.indicator_of_mem ha, slice, ← lintegral_indicator (simplex_measurable _ _)]
        apply lintegral_congr
        intro u
        by_cases hu : u ∈ simplex k (R-a)
        · simp [G, (cons_mem _ _ _).mpr ⟨ha,hu⟩, hu, coord_cons]
        · have h : Fin.cons a u ∉ simplex (k+1) R := fun h ↦ hu ((cons_mem _ _ _).mp h).2
          simp [G, h, hu]
      · have h (u : Fin k → ℝ) : Fin.cons a u ∉ simplex (k+1) R :=
          fun h ↦ ha ((cons_mem _ _ _).mp h).1
        simp [G, ha, h]

end AquilaSpline

end
end

section

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def divided {n : ℕ} (F : (Fin n → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((n.factorial : ℝ) * ∏ i, x i)) * F x

def rankMass {k : ℕ} (R : ℝ) (F : (Fin (k+1) → ℝ) → ℝ≥0∞) :=
  slice R (divided F)

theorem divided_measurable {n : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞}
    (h : Measurable F) : Measurable (divided F) := by
  unfold divided
  fun_prop

theorem divided_symmetric {n : ℕ} {F : (Fin n → ℝ) → ℝ≥0∞}
    (h : symmetric F) : symmetric (divided F) := by
  intro e u
  rw [divided, divided, h e u]
  simp only [Function.comp_apply, Equiv.prod_comp e u]

theorem divided_cons {k : ℕ} (F : (Fin (k+2) → ℝ) → ℝ≥0∞) {a : ℝ}
    (ha : 0 < a) {x : Fin (k+1) → ℝ} (hx : ∀ i, 0 < x i) :
    (↑(k+2) : ℝ≥0∞) * (ENNReal.ofReal a * divided F (Fin.cons a x)) =
      divided (fun v ↦ F (Fin.cons a v)) x := by
  have hprod : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx i
  have hcoeff : ((k+2 : ℕ) : ℝ) * (a *
      (1 / (((k+2).factorial : ℝ) * ∏ i, (Fin.cons a x : Fin (k+2) → ℝ) i))) =
      1 / (((k+1).factorial : ℝ) * ∏ i, x i) := by
    rw [Fin.prod_cons, Nat.factorial_succ]
    push_cast
    have hh : (0 : ℝ) < ((k+1).factorial : ℝ) := by positivity
    field_simp
    ring
  have h := congrArg ENNReal.ofReal hcoeff
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le, ENNReal.ofReal_natCast] at h
  simpa only [divided, ← mul_assoc] using congrArg (fun t ↦ t * F (Fin.cons a x)) h

theorem rank_recurrence {k : ℕ} (R : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) (hs : symmetric F) :
    ENNReal.ofReal R * rankMass R F =
      ∫⁻ a in Ioo 0 R, rankMass (R-a) (fun v ↦ F (Fin.cons a v)) := by
  change ENNReal.ofReal R * slice R (divided F) = _
  rw [slice_sum_mark R (divided_measurable hm) (divided_symmetric hs),
      slice_fubini R (F := fun x ↦ ENNReal.ofReal (x 0) * divided F x) ((ENNReal.measurable_ofReal.comp (measurable_pi_apply 0)).mul
        (divided_measurable hm)), ← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  dsimp only
  rw [slice, ← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_congr_fun (simplex_measurable _ _)
  intro u hu
  dsimp only
  rw [Fin.cons_zero]
  exact divided_cons F ha.1 (coord_pos hu)

def absMass (k : ℕ) (R : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  rankMass (k := k) R (fun x ↦ ENNReal.ofReal |diff f x|)

theorem diff_measurable {n : ℕ} {f : ℝ → ℝ} (hm : Measurable f) :
    Measurable (diff (ι := Fin n) f) := by
  unfold diff
  fun_prop

theorem absMass_recurrence (k : ℕ) (R : ℝ) {f : ℝ → ℝ} (hm : Measurable f) :
    ENNReal.ofReal R * absMass (k+1) R f =
      ∫⁻ a in Ioo 0 R, absMass k (R-a) (stepDiff a f) := by
  have hs : symmetric (fun x : Fin (k+2) → ℝ ↦ ENNReal.ofReal |diff f x|) := by
    intro e x
    dsimp only
    rw [diff_reindex e x f]
  have h := rank_recurrence R (F := fun x : Fin (k+2) → ℝ ↦ ENNReal.ofReal |diff f x|)
    (ENNReal.measurable_ofReal.comp (diff_measurable hm).abs) hs
  simpa only [absMass, diff_cons] using h

theorem absMass_eq_lintegral (k : ℕ) (R : ℝ) (f : ℝ → ℝ) :
    absMass k R f = ∫⁻ u in simplex k R, ENNReal.ofReal (density R f u) := by
  apply setLIntegral_congr_fun (simplex_measurable _ _)
  intro u hu
  have hprod := Finset.prod_pos (s := univ) fun i _ ↦ coord_pos hu i
  change ENNReal.ofReal (1 / (((k+1).factorial : ℝ) * ∏ i, coord R u i)) *
    ENNReal.ofReal |diff f (coord R u)| = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold density
  ring

theorem density_nonneg {k : ℕ} {R : ℝ} (f : ℝ → ℝ) {u : Fin k → ℝ} (hu : u ∈ simplex k R) :
    0 ≤ density R f u := by
  unfold density
  exact div_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ (coord_pos hu i).le))

theorem finite_iff_integrable (k : ℕ) (R : ℝ) {f : ℝ → ℝ} (hm : Measurable f) :
    absMass k R f < ⊤ ↔ IntegrableOn (density R f) (simplex k R) := by
  have hn := ae_restrict_of_forall_mem (μ := volume) (simplex_measurable k R)
    (fun u hu ↦ density_nonneg f hu)
  rw [absMass_eq_lintegral, IntegrableOn, Integrable, hasFiniteIntegral_iff_ofReal hn]
  simp [(density_measurable hm R).aestronglyMeasurable]

theorem variation_eq_mass (k : ℕ) (R : ℝ) {f : ℝ → ℝ} (hm : Measurable f) :
    variation R f k = (absMass k R f).toReal := by
  rw [variation, absMass_eq_lintegral, integral_eq_lintegral_of_nonneg_ae]
  · exact ae_restrict_of_forall_mem (simplex_measurable _ _) (fun _ hu ↦ density_nonneg f hu)
  · exact (density_measurable hm R).aestronglyMeasurable

end AquilaSpline

end
end

section

noncomputable section

open Finset Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem diff_single (f : ℝ → ℝ) (u : Fin 1 → ℝ) :
    diff f u = f 0 - f (u 0) := by
  have hs : (univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  rw [diff, hs]
  simp [sub_eq_add_neg]

theorem absMass_zero {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    absMass 0 R f = ENNReal.ofReal (|f 0 - f R| / R) := by
  have hs : simplex 0 R = Set.univ := by
    ext u
    simp [simplex, hR]
  have hc (u : Fin 0 → ℝ) : coord R u 0 = R := by
    change coord R u (Fin.last 0) = R
    rw [coord, Fin.snoc_last]
    simp
  rw [absMass_eq_lintegral, hs]
  have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  simp [density, diff_single, hc, hv]

def intervalLip (R L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |f x - f y| ≤ L * |x - y|

theorem step_intervalLip {R a L : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a)
    (hf : intervalLip R L f) : intervalLip (R-a) (2*L) (stepDiff a f) := by
  intro x hx y hy
  have hxy := hf x ⟨hx.1, by linarith [hx.2]⟩ y ⟨hy.1, by linarith [hy.2]⟩
  have hxy' := hf (x+a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (y+a) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [show x+a-(y+a)=x-y by ring] at hxy'
  unfold stepDiff
  rw [show f x - f (x+a) - (f y - f (y+a)) =
    (f x-f y) - (f (x+a)-f (y+a)) by ring]
  calc
    _ ≤ |f x-f y| + |f (x+a)-f (y+a)| := abs_sub _ _
    _ ≤ _ := by linarith

theorem absMass_le_lip (k : ℕ) {R L : ℝ} {f : ℝ → ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hm : Measurable f) (hf : intervalLip R L f) :
    absMass k R f ≤ ENNReal.ofReal (2^k*L) := by
  induction k generalizing f R L with
  | zero =>
    rw [absMass_zero hR]
    apply ENNReal.ofReal_le_ofReal
    simp only [pow_zero, one_mul]
    apply (div_le_iff₀ hR).mpr
    simpa [abs_of_pos hR] using hf 0 ⟨le_rfl, hR.le⟩ R ⟨hR.le, le_rfl⟩
  | succ k ih =>
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hR)
      ENNReal.ofReal_ne_top).mp
    rw [absMass_recurrence k R hm]
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioo 0 R, ENNReal.ofReal (2^k*(2*L)) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro a ha
        exact ih (sub_pos.mpr ha.2) (by positivity) (hm.sub (hm.comp (measurable_id.add measurable_const)))
          (step_intervalLip ha.1.le hf)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
        congr 2
        ring

theorem density_integrable_of_contDiff (k : ℕ) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : IntegrableOn (density R f) (simplex k R) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0 : ℝ) R) isCompact_Icc
  have hlip : intervalLip R L f := fun x hx y hy ↦ by
    simpa only [Real.dist_eq] using hL.dist_le_mul x hx y hy
  exact (finite_iff_integrable k R hf.continuous.measurable).mp
    ((absMass_le_lip k hR L.coe_nonneg hf.continuous.measurable hlip).trans_lt ENNReal.ofReal_lt_top)

end AquilaSpline

end
end

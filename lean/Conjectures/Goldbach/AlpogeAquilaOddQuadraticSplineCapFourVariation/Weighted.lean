import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FiniteRank

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem slice_const_mul {k : ℕ} (R : ℝ) (F : (Fin (k+1) → ℝ) → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    slice R (fun x ↦ c * F x) = c * slice R F := by
  exact lintegral_const_mul' _ _ hc

theorem rankMass_const_mul {k : ℕ} (R : ℝ) (F : (Fin (k+1) → ℝ) → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    rankMass R (fun x ↦ c * F x) = c * rankMass R F := by
  unfold rankMass
  rw [← slice_const_mul R (divided F) hc]
  congr 1
  funext x
  simp only [divided, mul_left_comm c]

theorem coord_joint_measurable (k : ℕ) :
    Measurable (fun p : ℝ × (Fin k → ℝ) ↦ coord p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [coord, Fin.snoc_last]
    fun_prop
  · simp only [coord, Fin.snoc_castSucc]
    fun_prop

theorem slice_measurable {k : ℕ} {F : (Fin (k+1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun R ↦ slice R F) := by
  let s := {p : ℝ × (Fin k → ℝ) | p.2 ∈ simplex k p.1}
  have hs : MeasurableSet s := by
    have he : s = (⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 < p.2 i}) ∩
        {p : ℝ × (Fin k → ℝ) | ∑ i, p.2 i < p.1} := by
      ext p
      simp [s, simplex]
    rw [he]
    refine MeasurableSet.inter (MeasurableSet.iInter (fun i ↦ ?_)) ?_
    · exact measurableSet_lt (measurable_const (a := (0:ℝ))) ((measurable_pi_apply i).comp
        (measurable_snd (α := ℝ) (β := Fin k → ℝ)))
    · exact measurableSet_lt (by fun_prop) measurable_fst
  let G := s.indicator (fun p : ℝ × (Fin k → ℝ) ↦ F (coord p.1 p.2))
  have hm : Measurable G := (hF.comp (coord_joint_measurable k)).indicator hs
  have he (R : ℝ) : slice R F = ∫⁻ u, G (R,u) := by
    rw [slice, ← lintegral_indicator (simplex_measurable _ _)]
    rfl
  simpa only [he] using hm.lintegral_prod_right'

def listTerm (k : ℕ) (b : ℝ → ℝ≥0∞) (R : ℝ) :=
  rankMass (k := k) R (fun x ↦ ∏ i, b (x i))

theorem listTerm_measurable (k : ℕ) {b : ℝ → ℝ≥0∞} (hb : Measurable b) :
    Measurable (listTerm k b) :=
  slice_measurable (divided_measurable (by fun_prop))

theorem listTerm_recurrence (k : ℕ) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hfin : ∀ x, b x ≠ ⊤) (R : ℝ) :
    ENNReal.ofReal R * listTerm (k+1) b R =
      ∫⁻ a in Ioo 0 R, b a * listTerm k b (R-a) := by
  let F := fun x : Fin (k+2) → ℝ ↦ ∏ i, b (x i)
  have hs : symmetric F := fun e u ↦ Equiv.prod_comp e (fun i ↦ b (u i))
  rw [listTerm, rank_recurrence R (F := F) (by dsimp [F]; fun_prop) hs]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a _
  have he (v : Fin (k+1) → ℝ) : F (Fin.cons a v) = b a * ∏ i, b (v i) := by
    dsimp only [F]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp only [he, listTerm, rankMass_const_mul _ _ (hfin a)]

theorem listTerm_zero {R : ℝ} (hR : 0 < R) (b : ℝ → ℝ≥0∞) :
    listTerm 0 b R = ENNReal.ofReal R⁻¹ * b R := by
  have hs : simplex 0 R = Set.univ := by
    ext u
    simp [simplex, hR]
  have hc (u : Fin 0 → ℝ) : coord R u 0 = R := by
    change coord R u (Fin.last 0) = R
    rw [coord, Fin.snoc_last]
    simp
  have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 :=
    Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
  simp [listTerm, rankMass, slice, divided, hs, hc, hv]

def listSum (b : ℝ → ℝ≥0∞) (R : ℝ) := ∑' k, listTerm k b R

theorem listSum_measurable {b : ℝ → ℝ≥0∞} (hb : Measurable b) :
    Measurable (listSum b) := by
  exact Measurable.tsum (fun k ↦ listTerm_measurable k hb)

theorem listTerm_base_mul {R : ℝ} (hR : 0 < R) (b : ℝ → ℝ≥0∞) :
    ENNReal.ofReal R * listTerm 0 b R = b R := by
  rw [listTerm_zero hR, ← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne',
    ENNReal.ofReal_one, one_mul]

theorem first_list_term (c : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    c * (∑' k, f k) = c * f 0 + ∑' k, c * f (k+1) := by
  calc
    _ = ∑' k, c * f k := (ENNReal.tsum_mul_left (a := c) (f := f)).symm
    _ = _ := tsum_eq_zero_add' (f := fun k ↦ c * f k) CompleteLattice.summable

theorem listSum_integral {b : ℝ → ℝ≥0∞} (hb : Measurable b) (R : ℝ) :
    (∑' k, ∫⁻ a in Ioo 0 R, b a * listTerm k b (R-a)) =
      ∫⁻ a in Ioo 0 R, b a * listSum b (R-a) := by
  rw [← lintegral_tsum]
  · exact lintegral_congr (fun a ↦ ENNReal.tsum_mul_left)
  · intro k
    exact (hb.mul ((listTerm_measurable k hb).comp (measurable_const.sub measurable_id))).aemeasurable

theorem listSum_recurrence {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (hfin : ∀ x, b x ≠ ⊤) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal R * listSum b R = b R +
      ∫⁻ a in Ioo 0 R, b a * listSum b (R-a) := by
  calc
    _ = ENNReal.ofReal R * listTerm 0 b R + ∑' k, ENNReal.ofReal R * listTerm (k+1) b R :=
      first_list_term _ (fun k ↦ listTerm k b R)
    _ = _ := by rw [listTerm_base_mul hR, ← listSum_integral hb]; simp only [listTerm_recurrence _ hb hfin]

def floorWeight (c : ℝ) (a : ℝ≥0∞) (x : ℝ) :=
  (Ici c).indicator (fun _ ↦ a) x

theorem floorWeight_measurable (c : ℝ) (a : ℝ≥0∞) : Measurable (floorWeight c a) :=
  measurable_const.indicator measurableSet_Ici

theorem floorWeight_finite (c : ℝ) {a : ℝ≥0∞} (ha : a ≠ ⊤) (x : ℝ) : floorWeight c a x ≠ ⊤ := by
  by_cases h : c ≤ x <;> simp [floorWeight, h, ha]

theorem listTerm_of_below (k : ℕ) {c R : ℝ} (hsmall : R < (k+1 : ℕ)*c) {b : ℝ → ℝ≥0∞}
    (hb : ∀ x < c, b x = 0) : listTerm k b R = 0 := by
  change (∫⁻ u in simplex k R, divided _ (coord R u)) = 0
  calc
    _ = ∫⁻ _ : Fin k → ℝ in simplex k R, (0 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun (simplex_measurable _ _)
      intro u _
      have hex : ∃ i, coord R u i < c := by
        by_contra! hall
        have hle := Finset.sum_le_sum (s := univ) (fun i _ ↦ hall i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, coord_sum] at hle
        exact (not_le_of_gt hsmall) hle
      obtain ⟨i, hi⟩ := hex
      have hz : (∏ i, b (coord R u i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hb _ hi)
      simp only [divided, hz, mul_zero]
    _ = 0 := by simp

end AquilaSpline

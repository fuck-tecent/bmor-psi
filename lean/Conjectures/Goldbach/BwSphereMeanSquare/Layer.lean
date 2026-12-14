import Conjectures.Goldbach.BwSphereMeanSquare.Point

namespace Sphere
open MeasureTheory Finset Real
noncomputable section

def Control (a b E : ℝ) (u : ℕ → ℝ) (g : ℝ → ℝ) :=
  ∀ l r : ℝ, a ≤ l → r ≤ b → l ≤ r →
    |(∑ p ∈ pts l r, u p) - ∫ x in Set.Icc l r, g x| ≤ E

lemma layer_id {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 4) (y : ℝ) :
    c * y = ∫ t in Set.Ioc (0:ℝ) 4, if t ≤ c then y else 0 := by
  change c*y = ∫ t in Set.Ioc (0:ℝ) 4, Set.indicator {t | t ≤ c} (fun _ => y) t
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4),
    intervalIntegral.integral_indicator hc,intervalIntegral.integral_const]
  simp

lemma layer_int {c : ℝ} (y : ℝ) :
    IntegrableOn (fun t : ℝ => if t ≤ c then y else 0) (Set.Ioc (0:ℝ) 4) := by
  exact (integrableOn_const (C:=y) measure_Ioc_lt_top.ne).indicator measurableSet_Iic

lemma product_int (l r : ℝ) (g f : ℝ → ℝ) (hg : IntegrableOn g (Set.Icc l r))
    (hf : Measurable f) :
    Integrable (Function.uncurry fun x t => if t ≤ f x then g x else 0)
      ((volume.restrict (Set.Icc l r)).prod (volume.restrict (Set.Ioc (0:ℝ) 4))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 4)) := Real.isFiniteMeasure_restrict_Ioc _ _
  exact (Integrable.comp_fst hg _).indicator (measurableSet_le measurable_snd (hf.comp measurable_fst))

lemma layer_est {l r E : ℝ} (hl : 0 ≤ l) (hr : l ≤ r)
    (u : ℕ → ℝ) (g f : ℝ → ℝ) (hg : IntegrableOn g (Set.Icc l r))
    (hf : Measurable f) (hb : ∀ x ∈ Set.Icc l r, f x ∈ Set.Icc (0:ℝ) 4)
    (hs : ∀ t ∈ Set.Ioc (0:ℝ) 4,
      |(∑ p ∈ pts l r, if t ≤ f p then u p else 0) -
        ∫ x in Set.Icc l r, if t ≤ f x then g x else 0| ≤ E) :
    |(∑ p ∈ pts l r, f p * u p) - ∫ x in Set.Icc l r, f x * g x| ≤ 4*E := by
  have hi := product_int l r g f hg hf
  have eq1 : (∑ p ∈ pts l r, f p * u p) =
      ∫ t in Set.Ioc (0:ℝ) 4, ∑ p ∈ pts l r, if t ≤ f p then u p else 0 := by
    rw [integral_finsetSum _ (fun _ _ => layer_int _)]
    exact sum_congr rfl fun p hp => layer_id (hb _ ((mem_pts (hl.trans hr)).mp hp)) _
  have eq2 : (∫ x in Set.Icc l r, f x * g x) =
      ∫ t in Set.Ioc (0:ℝ) 4, ∫ x in Set.Icc l r, if t ≤ f x then g x else 0 := by
    rw [← integral_integral_swap hi]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => layer_id (hb x hx) _
  have hu : Integrable (fun t => ∑ p ∈ pts l r, if t ≤ f p then u p else 0)
      (volume.restrict (Set.Ioc (0:ℝ) 4)) :=
    integrable_finsetSum (pts l r) (fun p _ => layer_int (c:=f p) (u p))
  have hv : Integrable (fun t => ∫ x in Set.Icc l r, if t ≤ f x then g x else 0)
      (volume.restrict (Set.Ioc (0:ℝ) 4)) := hi.integral_prod_right
  rw [eq1,eq2,← integral_sub hu hv,
    ← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
    (fun t ht => by rw [Real.norm_eq_abs]; exact hs t ht)).trans
  rw [Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 4)]
  linarith

lemma Control.mul {a b E : ℝ} {u : ℕ → ℝ} {g : ℝ → ℝ}
    (h : Control a b E u g) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hg : ContinuousOn g (Set.Icc a b)) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc (0:ℝ) 4)
    (hs : ∀ t : ℝ, 0 < t → ∀ l r : ℝ, a ≤ l → r ≤ b → l ≤ r →
      ∃ L R : ℝ, l ≤ L ∧ R ≤ r ∧
        ∀ x, (x ∈ Set.Icc l r ∧ t ≤ f x) ↔ x ∈ Set.Icc L R) :
    Control a b (4*E) (fun p => f p * u p) (fun x => f x * g x) := by
  intro l r hl hr hlr
  have sub : Set.Icc l r ⊆ Set.Icc a b := Set.Icc_subset_Icc hl hr
  have hl0 := ha.trans hl
  refine layer_est hl0 hlr u g f ((hg.mono sub).integrableOn_compact isCompact_Icc) hf
    (fun x hx => hb x (sub hx)) ?_
  intro t ht
  obtain ⟨L,R,hL,hR,hq⟩ := hs t ht.1 l r hl hr hlr
  have hse : Set.Icc l r ∩ {x | t ≤ f x} = Set.Icc L R := Set.ext hq
  have hi : (∫ x in Set.Icc l r, if t ≤ f x then g x else 0) = ∫ x in Set.Icc L R, g x := by
    change (∫ x in Set.Icc l r, {x | t ≤ f x}.indicator g x) = _
    rw [setIntegral_indicator (measurableSet_le measurable_const hf),hse]
  rw [hi,← sum_filter]
  by_cases hv : L ≤ R
  · have hft : (pts l r).filter (fun p : ℕ => t ≤ f p) = pts L R := by
      ext p
      rw [mem_filter,mem_pts (hl0.trans hlr),mem_pts ((hl0.trans hL).trans hv)]
      exact hq p
    rw [hft]
    exact h L R (hl.trans hL) (hR.trans hr) hv
  have hem : (pts l r).filter (fun p : ℕ => t ≤ f p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    rw [mem_filter,mem_pts (hl0.trans hlr)] at hp
    exact hv (le_trans ((hq p).mp hp).1 ((hq p).mp hp).2)
  simpa [hem,Set.Icc_eq_empty_of_lt (lt_of_not_ge hv)] using he
end
end Sphere

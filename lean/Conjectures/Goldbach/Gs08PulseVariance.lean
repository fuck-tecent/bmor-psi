import Conjectures.Goldbach.Gs08JointMass
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory

private theorem missAux (X : ℝ → ℝ) (m d r : ℝ) (hm : 0 < m) (hd : 0 < d) (hr : 0 < r)
    (hx : Measurable X)
    (hi : IntegrableOn (fun t => (X t-m)^2) (Set.Icc (0:ℝ) 1))
    (hv : (∫ t in Set.Icc (0:ℝ) 1, (X t-m)^2) ≤ m + m^2/(2*d*r)) :
    (volume {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ X t = 0}).toReal ≤ 1/m+1/(2*d*r) := by
  let s := {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ X t = 0}
  have hs : MeasurableSet s := measurableSet_Icc.inter (measurableSet_eq_fun hx measurable_const)
  have hsub : s ⊆ Set.Icc (0:ℝ) 1 := fun _ h => h.1
  have h := setIntegral_mono_set hi (Filter.Eventually.of_forall (fun t => sq_nonneg (X t-m)))
    (Filter.Eventually.of_forall (show ∀ t, t ∈ s → t ∈ Set.Icc (0:ℝ) 1 from fun _ => @hsub _))
  have e : (∫ t in s, (X t-m)^2) = (volume s).toReal * m^2 := by
    rw [setIntegral_congr_fun hs (show Set.EqOn (fun t => (X t-m)^2) (fun _ => m^2) s by
      intro t ht; simp [show X t = 0 from ht.2]), setIntegral_const, smul_eq_mul]
    rfl
  rw [e] at h
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
  exact (h.trans hv).trans_eq (by field_simp)
private theorem pulseLocal : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ d : ℝ, 0 < d → d < 1/2 → ∀ a ∈ Set.Ico (0:ℝ) 1, ∀ p : ℕ, 0 < p → (∫ t in (Set.Icc (0:ℝ) 1), I p a d t) = 2*d) := by
  intro H I d hd hd' a ha p hp
  let E : Set ℝ := {x | ∃ z : ℤ, |x-z| ≤ d}
  let f := E.indicator (fun _ => (1:ℝ))
  have me : MeasurableSet E := by
    rw [show E = ⋃ z : ℤ, {x : ℝ | |x-z| ≤ d} by ext; simp [E] ]
    exact MeasurableSet.iUnion fun z => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have per : Function.Periodic f 1 := by
    intro x
    have eq : x+1 ∈ E ↔ x ∈ E := by
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z-1, ?_⟩
        rw [Int.cast_sub, Int.cast_one, show x-(z-1:ℝ) = x+1-z by ring]
        exact hz
      · rintro ⟨z, hz⟩
        refine ⟨z+1, ?_⟩
        rw [Int.cast_add, Int.cast_one, show x+1-(z+1:ℝ) = x-z by ring]
        exact hz
    unfold f
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem (eq.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt eq.mp h), Set.indicator_of_notMem h]
  have fi (x y : ℝ) : IntervalIntegrable f volume x y := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).indicator me
  have base : (∫ x in (-d)..(-d+1), f x) = 2*d := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
    have se : Set.Icc (-d) (-d+1) ∩ E = Set.Icc (-d) d ∪ {-d+1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, E, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨l,u⟩,z,hz⟩
        rw [abs_le] at hz
        have lz : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℝ) < z by linarith)
        have uz : z ≤ 1 := by exact_mod_cast (show (z:ℝ) ≤ 1 by linarith)
        rcases show z = 0 ∨ z = 1 by omega with rfl|rfl
        · simp at hz; exact Or.inl ⟨l, hz.2⟩
        · simp only [Int.cast_one] at hz; right; linarith
      · rintro (⟨l,u⟩|rfl)
        · exact ⟨⟨l, by linarith⟩, 0, by simpa [abs_le] using And.intro l u⟩
        · exact ⟨⟨by linarith, le_rfl⟩, 1, by rw [abs_le, Int.cast_one]; constructor <;> linarith⟩
    unfold f
    rw [setIntegral_indicator me, se, setIntegral_const]
    have dis : Disjoint (Set.Icc (-d) d) ({-d+1} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      intro h
      linarith [h.2]
    rw [Measure.real, measure_union dis (measurableSet_singleton _), measure_singleton, add_zero,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := per.intervalIntegral_add_zsmul_eq (p:ℤ) (-a) fi
  rw [per.intervalIntegral_add_eq (-a) (-d), base] at h
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one]
  change (∫ x in (0:ℝ)..1, f (p*x-a)) = _
  rw [intervalIntegral.integral_comp_mul_sub f hp', mul_zero, zero_sub, mul_one,
    show (p:ℝ)-a = -a+p by ring, h, smul_eq_mul, inv_mul_cancel_left₀ hp']

private theorem missVar (S : Finset ℕ) (Y : ℕ → ℝ → ℝ) (d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hi : ∀ p ∈ S, IntegrableOn (Y p) (Set.Icc (0:ℝ) 1))
    (hii : ∀ p ∈ S, ∀ q ∈ S, IntegrableOn (fun t => Y p t * Y q t) (Set.Icc (0:ℝ) 1))
    (hm : ∀ p ∈ S, (∫ t in Set.Icc (0:ℝ) 1, Y p t) = 2*d)
    (hb : ∀ p ∈ S, ∀ q ∈ S, (∫ t in Set.Icc (0:ℝ) 1, Y p t * Y q t) ≤
      2*d*(2*d+1/r) + (if q = p then 2*d else 0)) :
    let X := fun t => ∑ p ∈ S, Y p t
    let m := 2*d*S.card
    IntegrableOn (fun t => (X t-m)^2) (Set.Icc (0:ℝ) 1) ∧
    (∫ t in Set.Icc (0:ℝ) 1, (X t-m)^2) ≤ m + m^2/(2*d*r) := by
  intro X m
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have ix : Integrable X μ := integrable_finsetSum _ hi
  have ij (p : ℕ) (hp : p ∈ S) : Integrable (fun t => ∑ q ∈ S, Y p t * Y q t) μ :=
    integrable_finsetSum _ (hii p hp)
  have xx : Integrable (fun t => X t ^ 2) μ := by
    simp only [X, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ ij
  have im : Integrable (fun _ => m^2) μ := integrableOn_const measure_Icc_lt_top.ne
  have mx : (∫ t, X t ∂μ) = m := by
    unfold X
    rw [integral_finsetSum _ hi, Finset.sum_congr rfl hm]
    simp [m, mul_comm]
  have mm : (∫ _t, m^2 ∂μ) = m^2 := by simp [μ, Measure.real]
  have eq : (fun t => (X t-m)^2) = fun t => X t^2 - (2*m)*X t + m^2 := by
    funext t; ring
  rw [eq]
  have i2 := ix.const_mul (2*m)
  refine ⟨(xx.sub i2).add im, ?_⟩
  change (∫ t, X t^2 - (2*m)*X t + m^2 ∂μ) ≤ _
  have isub : Integrable (fun t => X t^2 - (2*m)*X t) μ := xx.sub i2
  rw [integral_add isub im, integral_sub xx i2, integral_const_mul, mx, mm]
  have bound : (∫ t, X t^2 ∂μ) ≤ S.card * ((S.card:ℝ) * (2*d*(2*d+1/r)) + 2*d) := by
    simp only [X, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ ij]
    refine (Finset.sum_le_sum (g := fun _ => (S.card:ℝ) * (2*d*(2*d+1/r)) + 2*d) ?_).trans_eq (by simp [mul_add])
    intro p hp
    rw [integral_finsetSum _ (hii p hp)]
    exact (Finset.sum_le_sum (hb p hp)).trans_eq (by simp [Finset.sum_add_distrib, hp])
  refine (add_le_add_left (sub_le_sub_right bound _) _).trans_eq ?_
  unfold m
  field_simp
  ring

theorem Conjectures.Goldbach.Gs08PulseVariance : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ S : Finset ℕ, ∀ a : ℕ → ℝ, ∀ d : ℝ, let X := fun t : ℝ => ∑ p ∈ S, I p (a p) d t; (∀ p ∈ S, 0 < p ∧ a p ∈ Set.Ico (0:ℝ) 1) → 0 < d → d < 1/2 → ∀ r : ℝ, 0 < r → (∀ p ∈ S, r ≤ p) → (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q) → let m := 2*d*S.card; (∫ t in (Set.Icc (0:ℝ) 1), (X t-m)^2) ≤ m + m^2/(2*d*r)) := by
  intro H I S a d X ha hd hu r hr hpr cop m
  let Y := fun p : ℕ => I p (a p) d
  have meas (p : ℕ) : Measurable (Y p) := by
    have me : MeasurableSet {t | H p (a p) d t} := by
      rw [show {t | H p (a p) d t} = ⋃ z : ℤ, {t : ℝ | |(p:ℝ)*t-a p-z| ≤ d} by
        ext; simp [H] ]
      exact MeasurableSet.iUnion fun z => (isClosed_le (by fun_prop) continuous_const).measurableSet
    exact measurable_const.indicator me
  have yb (p : ℕ) (t : ℝ) : Y p t = 0 ∨ Y p t = 1 := by
    unfold Y I; split <;> simp
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have one : Integrable (fun _ => (1:ℝ)) μ := integrableOn_const measure_Icc_lt_top.ne
  have hi (p : ℕ) (_hp : p ∈ S) : Integrable (Y p) μ := by
    refine one.mono' (meas p).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rcases yb p t with h|h <;> simp [h]
  have hii (p : ℕ) (_hp : p ∈ S) (q : ℕ) (_hq : q ∈ S) :
      Integrable (fun t => Y p t * Y q t) μ := by
    refine one.mono' ((meas p).mul (meas q)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rcases yb p t with h|h <;> rcases yb q t with g|g <;> simp [h,g]
  have mass (p : ℕ) (hp : p ∈ S) : (∫ t, Y p t ∂μ) = 2*d :=
    pulseLocal d hd hu (a p) (ha p hp).2 p (ha p hp).1
  have hv := missVar S Y d r hd hr hi hii mass (by
    intro p hp q hq
    by_cases e : q = p
    · subst q
      have eq : (fun t => Y p t * Y p t) = Y p := by
        funext t; rcases yb p t with h|h <;> simp [h]
      rw [eq, if_pos rfl, mass p hp]
      exact le_add_of_nonneg_left (by positivity)
    · rw [if_neg e, add_zero]
      refine (Conjectures.Goldbach.Gs08JointMass d hd hu p q (ha p hp).1 (cop p hp q hq (Ne.symm e)) (a p) (ha p hp).2 (a q)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add_right (one_div_le_one_div_of_le hr (hpr p hp)) _) (by positivity))
  exact hv.2

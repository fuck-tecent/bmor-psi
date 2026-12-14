import Mathlib

namespace GranWindow
open MeasureTheory

private lemma aeWindow (X : ℝ) (H : ℕ) (F : ℕ → ℝ) (hx : 0 ≤ X) :
    ∀ᵐ z ∂(volume.restrict (Set.Icc X (2*X))),
      (1 / (H : ℝ)) * (∑ n ∈ Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊, F n) =
      (1 / (H : ℝ)) * (∑ i ∈ Finset.Icc 1 H, F (⌊z⌋₊ + i)) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (Set.countable_range (fun n : ℕ => (n : ℝ))).ae_notMem _] with z hz hne
  have pos : 0 ≤ z := hx.trans hz.1
  have hz' : (⌊z⌋₊ : ℝ) < z :=
    lt_of_le_of_ne (Nat.floor_le pos) (fun e => hne ⟨⌊z⌋₊,e⟩)
  have ce : ⌈z⌉₊ = ⌊z⌋₊ + 1 := by
    apply (Nat.ceil_eq_iff (by omega)).mpr
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨hz', (Nat.lt_floor_add_one z).le⟩
  rw [ce, max_eq_right (by omega : 1 ≤ ⌊z⌋₊ + 1), Nat.floor_add_natCast pos]
  congr 1
  symm
  apply Finset.sum_bij (fun i _ => ⌊z⌋₊ + i)
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i _ j _ e
    exact Nat.add_left_cancel e
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j-⌊z⌋₊,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _
    rfl

end GranWindow

namespace GranDiscrete

private lemma avg_range {H : ℕ} {F : ℕ → ℝ} (hH : 10 ≤ H)
    (hF : ∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) (n : ℕ) :
    0 ≤ (1 / (H : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun i => F (n+i)) ∧
      (1 / (H : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun i => F (n+i)) ≤ 1 := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hF _).1)
  have u : (∑ i ∈ Finset.Icc 1 H, F (n+i)) ≤ (H:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.Icc 1 H, (1:ℝ) := Finset.sum_le_sum fun i _ => (hF _).2
      _ = _ := by simp [Nat.card_Icc]
  exact le_trans (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1 / (H:ℝ)))
    (by rw [div_mul_cancel₀ _ hp.ne'])

private lemma shiftOne (F : ℕ → ℝ) (a b i : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Finset.Icc a b, F (n+(i+1))) - (∑ n ∈ Finset.Icc a b, F (n+i)) =
      F (b+(i+1)) - F (a+i) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      show b+1+i=b+(i+1) by omega]
    linarith

private lemma shiftBound {F : ℕ → ℝ} (hF : ∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1)
    (a b i : ℕ) :
    |(∑ n ∈ Finset.Icc a b, F (n+i)) - ∑ n ∈ Finset.Icc a b, F n| ≤ (i:ℝ) := by
  by_cases hab : a ≤ b
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,abs_le]
      rw [abs_le] at ih
      have e := shiftOne F a b i hab
      have x := hF (b+(i+1))
      have y := hF (a+i)
      constructor <;> linarith
  simp [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab)]

private lemma sumIndex (H : ℕ) :
    (∑ i ∈ Finset.Icc 1 H, (i:ℝ)) = (H:ℝ)*((H:ℝ)+1)/2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.cast_succ]
    ring

private lemma avg_error {H : ℕ} {F : ℕ → ℝ} (hH : 10 ≤ H)
    (hF : ∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) (a b : ℕ) :
    |(∑ n ∈ Finset.Icc a b, (1 / (H : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun i => F (n+i))) -
      ∑ n ∈ Finset.Icc a b, F n| ≤ ((H : ℝ)+1)/2 := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let S := ∑ n ∈ Finset.Icc a b, F n
  let B (i : ℕ) := ∑ n ∈ Finset.Icc a b, F (n+i)
  have t : |∑ i ∈ Finset.Icc 1 H, (B i-S)| ≤ (H:ℝ)*((H:ℝ)+1)/2 := by
    rw [← sumIndex]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    exact Finset.sum_le_sum fun i _ => shiftBound hF a b i
  rw [← Finset.mul_sum,Finset.sum_comm]
  change |(1/(H:ℝ))*(∑ i ∈ Finset.Icc 1 H, B i)-S| ≤ _
  have e : (1/(H:ℝ))*(∑ i ∈ Finset.Icc 1 H, B i)-S =
      (1/(H:ℝ))*(∑ i ∈ Finset.Icc 1 H, (B i-S)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1/(H:ℝ))]
  apply le_trans (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 1/(H:ℝ)))
  exact le_of_eq (by field_simp)

end GranDiscrete

namespace GranWindow

open MeasureTheory

private lemma stepIntegral (X : ℝ) (hX : 10 ≤ X) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n ∧ G n ≤ 1) :
    |intervalIntegral (fun z : ℝ => G ⌊z⌋₊) X (2*X) volume -
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊, G n| ≤ 2 := by
  let f (z : ℝ) := G ⌊z⌋₊
  have b (z : ℝ) : ‖f z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hG _).1]
    exact (hG _).2
  have int (a c : ℝ) : IntervalIntegrable f volume a c := by
    have m : Measurable f := (measurable_of_countable G).comp measurable_id.nat_floor
    exact (intervalIntegrable_const (c := (1:ℝ))).mono_fun' m.aestronglyMeasurable
      (Filter.Eventually.of_forall b)
  have cell (k : ℕ) : (∫ z in (k:ℝ)..↑(k+1 : ℕ), f z) = G k := by
    rw [Nat.cast_add_one]
    have e : (∫ z in (k:ℝ)..(k:ℝ)+1, f z) = ∫ _z in (k:ℝ)..(k:ℝ)+1, G k := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [Set.uIoc_of_le (by linarith),← Measure.restrict_congr_set Ico_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
      exact congrArg G ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hz.1)).mpr hz)
    rw [e,intervalIntegral.integral_const,smul_eq_mul]
    ring
  let L := ⌈X⌉₊
  let U := ⌊2*X⌋₊ + 1
  have x : 0 ≤ X := by linarith
  have ll : X ≤ (L:ℝ) := Nat.le_ceil X
  have lu : (L:ℝ) < X + 1 := Nat.ceil_lt_add_one x
  have ul : 2*X < (U:ℝ) := by rw [show U = _ + 1 from rfl,Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have uu : (U:ℝ) ≤ 2*X + 1 := by
    unfold U
    rw [Nat.cast_add_one]
    exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ 2*X)) _
  have le : L ≤ U := by exact_mod_cast (by linarith : (L:ℝ) ≤ (U:ℝ))
  have eq : (∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊, G n) =
      ∫ z in (L:ℝ)..(U:ℝ), f z := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      ← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := (↑·)) le (fun k _ => int _ _)]
    exact Finset.sum_congr rfl fun k _ => (cell k).symm
  have endBound (a c : ℝ) (ac : a ≤ c) (ca : c ≤ a+1) :
      |∫ z in a..c, f z| ≤ 1 := by
    have v := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := c) (f := f) (fun z _ => b z)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ac)] at v
    linarith
  rw [eq]
  change |(∫ z in X..2*X, f z) - ∫ z in (L:ℝ)..(U:ℝ), f z| ≤ 2
  have head := intervalIntegral.integral_add_adjacent_intervals (int X L) (int L U)
  have tail := intervalIntegral.integral_add_adjacent_intervals (int X (2*X)) (int (2*X) U)
  obtain ⟨a,b'⟩ := abs_le.mp (endBound X L ll lu.le)
  obtain ⟨c,d⟩ := abs_le.mp (endBound (2*X) U ul.le uu)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end GranWindow


private lemma windowRounding : (by
  classical
  exact ∀ (X : ℝ) (H : ℕ) (F : ℕ → ℝ),
    10 ≤ H → (H : ℝ) ≤ X → (∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) →
    let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let C : ℝ → ℝ := fun z => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊) F
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), C z = A ⌊z⌋₊) ∧
    |(1 / X) * intervalIntegral (fun z : ℝ => A ⌊z⌋₊)
        X (2 * X) MeasureTheory.volume - D| ≤ ((H : ℝ) + 5) / (2 * X) ∧
    (∀ d : ℝ, 0 ≤ d → d ≤ 1 →
      |(1 / X) * intervalIntegral (fun z : ℝ => (A ⌊z⌋₊ - d) ^ 2)
          X (2 * X) MeasureTheory.volume -
        (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)
          (fun n => (A n - d) ^ 2)| ≤ 2 / X)) := by
  intro X H F hH hx hF
  let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
    Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
  have xr : 10 ≤ X := le_trans (by exact_mod_cast hH : (10 : ℝ) ≤ H) hx
  have xp : 0 < X := by linarith
  have ab : ∀ n, 0 ≤ A n ∧ A n ≤ 1 := GranDiscrete.avg_range hH hF
  refine ⟨GranWindow.aeWindow X H F xp.le, ?_, ?_⟩
  · let s := Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊
    let I := intervalIntegral (fun z : ℝ => A ⌊z⌋₊) X (2*X) MeasureTheory.volume
    have a : |I - ∑ n ∈ s, A n| ≤ 2 := GranWindow.stepIntegral X xr A ab
    have b : |(∑ n ∈ s, A n) - ∑ n ∈ s, F n| ≤ ((H:ℝ)+1)/2 :=
      GranDiscrete.avg_error hH hF _ _
    have u : |I - ∑ n ∈ s, F n| ≤ 2 + ((H:ℝ)+1)/2 :=
      (abs_sub_le I (∑ n ∈ s, A n) (∑ n ∈ s, F n)).trans (add_le_add a b)
    change |1 / X * I - 1 / X * ∑ n ∈ s, F n| ≤ ((H:ℝ)+5)/(2*X)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
    exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1 / X)).trans
      (le_of_eq (by ring))
  · intro d hd hu
    let G : ℕ → ℝ := fun n => (A n - d)^2
    have gb : ∀ n, 0 ≤ G n ∧ G n ≤ 1 := by
      intro n
      unfold G
      have h := ab n
      have hl : 0 ≤ 1 + (A n - d) := by linarith
      have hr : 0 ≤ 1 - (A n - d) := by linarith
      exact ⟨sq_nonneg _, by nlinarith [mul_nonneg hl hr]⟩
    have u := GranWindow.stepIntegral X xr G gb
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
    exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1 / X)).trans
      (le_of_eq (by ring))

namespace GranAdapter
open MeasureTheory

private lemma boundedSteps (X : ℝ) (hx : 0 < X) (A : ℕ → ℝ) (ab : ∀ n, 0 ≤ A n ∧ A n ≤ 1)
    (Z : ℝ → ℂ) (zc : ContinuousOn Z (Set.Icc X (2*X)))
    (D : ℝ) (zb : ∀ z : ℝ, ‖Z z‖ ≤ D) :
    IntervalIntegrable (fun z : ℝ => A ⌊z⌋₊) volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => (A ⌊z⌋₊)^2) volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖^2) volume X (2 * X) := by
  have m : Measurable (fun z : ℝ => A ⌊z⌋₊) :=
    (measurable_of_countable A).comp measurable_id.nat_floor
  have c (z : ℝ) : ‖A ⌊z⌋₊‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ab _).1]
    exact (ab _).2
  refine ⟨(intervalIntegrable_const (c := (1:ℝ))).mono_fun' m.aestronglyMeasurable
    (Filter.Eventually.of_forall c), ?_, ?_⟩
  · apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (m.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (c z) 2).trans (by norm_num)
  · have mc : Measurable (fun z : ℝ => (A ⌊z⌋₊ : ℂ)) := Complex.continuous_ofReal.measurable.comp m
    apply (intervalIntegrable_const (c := (1+D)^2)).mono_fun'
    · rw [Set.uIoc_of_le (by linarith : X ≤ 2*X)]
      have mz := (zc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        (μ:=volume) measurableSet_Ioc
      exact (mc.aestronglyMeasurable.sub mz).norm.pow 2
    · filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_real]
      exact add_le_add (c z) (zb z)

end GranAdapter





namespace GranAdapter

private lemma normBound (X t : ℝ) (H : ℕ) (F : ℕ → ℝ) (hH : 10 ≤ H)
    (hX : (H : ℝ) ≤ X) (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    ∀ z : ℝ, ‖Z z‖ ≤ D := by
  intro D Z z
  have hp : 0 < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have xp : 0 < X := hp.trans_le hX
  have cc : max 1 ⌈X⌉₊ = ⌈X⌉₊ := max_eq_right (Nat.ceil_pos.mpr xp)
  let g (u : ℝ) := Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I)
  have bound : ‖intervalIntegral g z (z+H) MeasureTheory.volume‖ ≤ (H:ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := z)
      (b := z+H) (C := 1) (fun u _ => (Complex.norm_exp_ofReal_mul_I _).le)
    rwa [add_sub_cancel_left,abs_of_pos hp,one_mul] at h
  unfold Z D
  rw [cc,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hp),
    abs_of_pos (one_div_pos.mpr xp)]
  refine le_trans (mul_le_of_le_one_left (by positivity) ?_) ?_
  · exact (mul_le_mul_of_nonneg_left bound (one_div_pos.mpr hp).le).trans
      (by rw [one_div,inv_mul_cancel₀ hp.ne'])
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr xp).le
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hF i).1,
    Complex.norm_exp_ofReal_mul_I,mul_one]

end GranAdapter


namespace GranAdapter

private lemma continuousZ (X t : ℝ) (H : ℕ) (F : ℕ → ℝ) (_hH : 10 ≤ H) (_hX : (H : ℝ) ≤ X) :
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    ContinuousOn Z (Set.Icc X (2*X)) := by
  let f : ℝ → ℂ := fun u => Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I)
  have hf (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b := by
    have hm : Measurable f := by unfold f;fun_prop
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    simp [f,Complex.norm_exp]
  have hp := intervalIntegral.continuous_primitive hf 0
  dsimp only
  apply Continuous.continuousOn
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  have eq : (fun z : ℝ => intervalIntegral f z (z + (H:ℝ)) MeasureTheory.volume) =
      (fun z : ℝ => intervalIntegral f 0 (z + (H:ℝ)) MeasureTheory.volume -
        intervalIntegral f 0 z MeasureTheory.volume) := by
    funext z
    exact (intervalIntegral.integral_interval_sub_left (hf 0 _) (hf 0 _)).symm
  rw [eq]
  exact (hp.comp (continuous_id.add continuous_const)).sub hp

end GranAdapter



private lemma windowAdapter : (by
  classical
  exact ∀ (X b t : ℝ) (H : ℕ) (F : ℕ → ℝ),
    10 ≤ H → (H : ℝ) ≤ X → 0 ≤ b →
    (∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) →
    let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    let C : ℝ → ℝ := fun z => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊) F
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), C z = A ⌊z⌋₊) →
    intervalIntegral (fun z : ℝ =>
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊)
        (fun n : ℕ => (F n : ℂ)) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b * X →
    IntervalIntegrable (fun z : ℝ => A ⌊z⌋₊) MeasureTheory.volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => (A ⌊z⌋₊) ^ 2) MeasureTheory.volume X (2 * X) ∧
    IntervalIntegrable (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖ ^ 2)
      MeasureTheory.volume X (2 * X) ∧
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), ‖Z z‖ ≤ D) ∧
    (1 / X) * intervalIntegral (fun z : ℝ => ‖(A ⌊z⌋₊ : ℂ) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b) := by
  intro X b t H F hH hX _ hF A D Z C hae hv
  have xp : 0 < X := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega) : (0:ℝ) < H) hX
  have za : ContinuousOn Z (Set.Icc X (2*X)) := GranAdapter.continuousZ X t H F hH hX
  have zb : ∀ z : ℝ, ‖Z z‖ ≤ D := GranAdapter.normBound X t H F hH hX hF
  obtain ⟨ha,hs,hz⟩ := GranAdapter.boundedSteps X xp A (GranDiscrete.avg_range hH hF) Z za D zb
  refine ⟨ha,hs,hz,Filter.Eventually.of_forall zb,?_⟩
  rw [one_div, inv_mul_le_iff₀ xp, mul_comm X b]
  refine le_trans (le_of_eq ?_) hv
  apply intervalIntegral.integral_congr_ae_restrict
  rw [Set.uIoc_of_le (by linarith : X ≤ 2*X),
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  filter_upwards [hae] with z hz
  rw [← hz]
  simp only [C, Complex.ofReal_mul, Complex.ofReal_sum]

private lemma granPoint (A D t : ℝ) (Z : ℂ) (hD : 0 ≤ D) (ht : 0 < t) (hZ : ‖Z‖ ≤ D) :
    A^2 ≤ (D+t)*D + (1+D/t)*‖(A:ℂ)-Z‖^2 := by
  have bound : |A| ≤ ‖(A:ℂ)-Z‖ + D := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact (norm_le_norm_sub_add (A:ℂ) Z).trans (add_le_add_right hZ _)
  calc
    A^2 = |A|^2 := (sq_abs _).symm
    _ ≤ (‖(A:ℂ)-Z‖ + D)^2 := pow_le_pow_left₀ (abs_nonneg _) bound 2
    _ ≤ _ := by
      have u := mul_nonneg hD (sq_nonneg (‖(A:ℂ)-Z‖-t))
      field_simp
      nlinarith


private lemma varianceComparison : (by
  classical
  exact ∀ (X D b e : ℝ) (A : ℝ → ℝ) (Z : ℝ → ℂ),
    0 < X → 0 ≤ D → 0 ≤ b → 0 ≤ e →
    IntervalIntegrable A MeasureTheory.volume X (2 * X) →
    IntervalIntegrable (fun z : ℝ => A z ^ 2) MeasureTheory.volume X (2 * X) →
    IntervalIntegrable (fun z : ℝ => ‖(A z : ℂ) - Z z‖ ^ 2)
      MeasureTheory.volume X (2 * X) →
    (∀ᵐ z ∂(MeasureTheory.volume.restrict (Set.Icc X (2 * X))), ‖Z z‖ ≤ D) →
    (1 / X) * intervalIntegral (fun z : ℝ => ‖(A z : ℂ) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b →
    |(1 / X) * intervalIntegral A X (2 * X) MeasureTheory.volume - D| ≤ e →
    (1 / X) * intervalIntegral (fun z : ℝ => (A z - D) ^ 2)
      X (2 * X) MeasureTheory.volume ≤ 2 * D * Real.sqrt b + b + 2 * D * e) := by
  intro X D b e A Z hX hD hb _ iA iS iE hZ hE hA
  have c (r : ℝ) : (1 / X) * ((2 * X - X) * r) = r := by
    field_simp
    ring
  have bound (t : ℝ) (ht : 0 < t) :
      (1 / X) * intervalIntegral (fun z => A z ^ 2) X (2 * X) MeasureTheory.volume ≤
        (D+t)*D+(1+D/t)*b := by
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : X ≤ 2*X) iS
      ((intervalIntegrable_const (c:=(D+t)*D)).add (iE.const_mul (1+D/t)))
      (hZ.mono (fun z hz => granPoint (A z) D t (Z z) hD ht hz))
    change _ ≤ intervalIntegral (fun z => (D+t)*D + (1+D/t)*‖(A z:ℂ)-Z z‖^2)
      X (2*X) MeasureTheory.volume at h
    rw [intervalIntegral.integral_add intervalIntegrable_const (iE.const_mul _),
      intervalIntegral.integral_const_mul (1+D/t),intervalIntegral.integral_const,smul_eq_mul] at h
    have v := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/X)
    rw [mul_add,c,mul_left_comm (1/X)] at v
    exact v.trans (add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _)
  have second : (1 / X) * intervalIntegral (fun z => A z ^ 2) X (2 * X) MeasureTheory.volume ≤
      D^2 + 2*D*Real.sqrt b + b := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let t := Real.sqrt b + δ/(D+1)
    have ht : 0 < t := by unfold t;positivity
    apply (bound t ht).trans
    have hq : b/t ≤ Real.sqrt b := by
      rw [div_le_iff₀ ht]
      unfold t
      nlinarith [Real.sq_sqrt hb,mul_nonneg (Real.sqrt_nonneg b)
        (show 0 ≤ δ/(D+1) by positivity)]
    have hr : D*(δ/(D+1)) ≤ δ := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < D+1)]
      nlinarith
    rw [add_mul (1:ℝ),one_mul,div_mul_eq_mul_div, mul_div_assoc]
    have hd := mul_le_mul_of_nonneg_left hq hD
    unfold t at *
    linarith
  have eq : (fun z => (A z-D)^2) = (fun z => (A z^2 - (2*D)*A z)+D^2) := by
    funext z;ring
  rw [eq,intervalIntegral.integral_add (iS.sub (iA.const_mul (2*D))) intervalIntegrable_const,
    intervalIntegral.integral_sub iS (iA.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,mul_add,c,mul_sub,mul_left_comm (1/X) (2*D)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp hA).1 hD]

private lemma granShift (X D d : ℝ) (A : ℝ → ℝ) (hX : 0 < X)
    (iA : IntervalIntegrable A MeasureTheory.volume X (2*X))
    (iS : IntervalIntegrable (fun z => A z ^ 2) MeasureTheory.volume X (2*X)) :
    (1/X) * intervalIntegral (fun z => (A z-d)^2) X (2*X) MeasureTheory.volume ≤
      2*((1/X) * intervalIntegral (fun z => (A z-D)^2) X (2*X) MeasureTheory.volume)
        + 2*(D-d)^2 := by
  have i (c : ℝ) : IntervalIntegrable (fun z => (A z-c)^2) MeasureTheory.volume X (2*X) := by
    rw [show (fun z => (A z-c)^2) = (fun z => A z^2 - 2*c*A z + c^2) by funext z;ring]
    exact (iS.sub (iA.const_mul (2*c))).add intervalIntegrable_const
  have cmp : intervalIntegral (fun z => (A z-d)^2) X (2*X) MeasureTheory.volume ≤
      intervalIntegral (fun z => 2*(A z-D)^2 + 2*(D-d)^2) X (2*X) MeasureTheory.volume := by
    apply intervalIntegral.integral_mono_on (by linarith : X ≤ 2*X) (i d)
      (((i D).const_mul 2).add intervalIntegrable_const)
    intro z _
    nlinarith [sq_nonneg (A z-D-(D-d))]
  rw [intervalIntegral.integral_add ((i D).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at cmp
  apply (mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ 1/X)).trans
  apply le_of_eq
  field_simp
  ring


theorem Conjectures.Goldbach.GranvilleDiscreteVarianceBound : (by
  classical
  exact ∀ (X b t d : ℝ) (H : ℕ) (F : ℕ → ℝ),
    0 ≤ d → d ≤ 1 →
    10 ≤ H → (H : ℝ) ≤ X → 0 ≤ b →
    (∀ n : ℕ, 0 ≤ F n ∧ F n ≤ 1) →
    let A : ℕ → ℝ := fun n => (1 / (H : ℝ)) *
      Finset.sum (Finset.Icc 1 H) (fun i => F (n + i))
    let D : ℝ := (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) F
    let Z : ℝ → ℂ := fun z =>
      (((1 / (H : ℝ) : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
        Complex.exp (((t * Real.log u : ℝ) : ℂ) * Complex.I))
          z (z + (H : ℝ)) MeasureTheory.volume) *
      (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
        (F n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))
    intervalIntegral (fun z : ℝ =>
      ‖((1 / (H : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈z⌉₊) ⌊z + (H : ℝ)⌋₊)
        (fun n : ℕ => (F n : ℂ)) - Z z‖ ^ 2)
      X (2 * X) MeasureTheory.volume ≤ b * X →
    (1 / X) * Finset.sum (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊)
      (fun n => (A n - d) ^ 2) ≤
      4 * D * Real.sqrt b + 2 * b + 2 * D * ((H : ℝ) + 5) / X +
        2 * (D - d) ^ 2 + 2 / X) := by
  intro X b t d H F hd du hH hX hb hF A D Z hv
  have xp : 0 < X := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega) : (0:ℝ) < H) hX
  have dp : 0 ≤ D := mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => (hF n).1)
  obtain ⟨hae,hmean,hsum⟩ := windowRounding X H F hH hX hF
  obtain ⟨iA,iS,iE,hZ,hE⟩ := windowAdapter X b t H F hH hX hb hF hae hv
  let W := fun z : ℝ => A ⌊z⌋₊
  let e := ((H : ℝ)+5)/(2*X)
  have hc := varianceComparison X D b e W Z xp dp hb (by unfold e; positivity)
    iA iS iE hZ hE hmean
  have hsh := granShift X D d W xp iA iS
  let I := fun a : ℝ => (1/X) * intervalIntegral (fun z => (W z-a)^2)
    X (2*X) MeasureTheory.volume
  have bound : I d ≤ 2 * (2 * D * Real.sqrt b + b + 2 * D * e) + 2 * (D-d)^2 := by
    exact hsh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) _)
  let S := (1/X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊, (A n-d)^2
  have err : -(2/X) ≤ I d - S := (abs_le.mp (hsum d hd du)).1
  have comb : S ≤ 2 * (2 * D * Real.sqrt b + b + 2 * D * e) + 2 * (D-d)^2 + 2/X :=
    by linarith only [bound,err]
  exact comb.trans (le_of_eq (by unfold e; ring))

import Mathlib
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace RatioBox
structure Mass {α : Type} [MeasureSpace α] (f : α → ℝ) (R : ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  int : Integrable f
  bound : (∫ x, f x) ≤ R

variable {α : Type} [MeasureSpace α] {f g : α → ℝ} {R S : ℝ}
lemma Mass.nn (h : Mass f R) : 0 ≤ R := (integral_nonneg h.pos).trans h.bound
lemma Mass.add (hf : Mass f R) (hg : Mass g S) : Mass (fun x => f x + g x) (R+S) := by
  refine ⟨fun x => add_nonneg (hf.pos x) (hg.pos x), hf.int.add hg.int, ?_⟩
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.bound hg.bound
lemma Mass.rate (hf : Mass f R) (h : R ≤ S) : Mass f S :=
  ⟨hf.pos,hf.int,hf.bound.trans h⟩
lemma Mass.mul {c : ℝ} (hf : Mass f R) (hc : 0 ≤ c) : Mass (fun x => c * f x) (c*R) := by
  refine ⟨fun x => mul_nonneg hc (hf.pos x), hf.int.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound hc
lemma Mass.prod {F G : ℝ → ℝ} {a b : ℝ} (hf : Mass F a) (hg : Mass G b) :
    Mass (fun p : ℝ × ℝ => F p.1 * G p.2) (a*b) := by
  refine ⟨fun p => mul_nonneg (hf.pos _) (hg.pos _),hf.int.mul_prod hg.int,?_⟩
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod_mul]
  exact mul_le_mul hf.bound hg.bound (integral_nonneg hg.pos) hf.nn
lemma Mass.conv {F G : ℝ → ℝ} {a b : ℝ} (hf : Mass F a) (hg : Mass G b) :
    Mass (fun p : ℝ × ℝ => F p.2 * G (p.1-p.2)) (a*b) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.prodComm |>.trans (MeasurableEquiv.shearSubRight ℝ)
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := measurePreserving_prod_sub_swap volume volume
  have h := hf.prod hg
  refine ⟨fun p => mul_nonneg (hf.pos _) (hg.pos _),he.integrable_comp_of_integrable h.int, ?_⟩
  exact le_trans (le_of_eq (he.integral_comp' (fun p => F p.1 * G p.2))) h.bound
lemma Mass.shear {F G : ℝ → ℝ} {a b : ℝ} (hf : Mass F a) (hg : Mass G b) :
    Mass (fun p : ℝ × ℝ => F p.1 * G (p.1-p.2)) (a*b) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (p.1,p.1-p.2)
      invFun := fun p => (p.1,p.1-p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have he : MeasurePreserving e (volume : Measure (ℝ × ℝ)) volume := by
    exact (measurePreserving_prod_add volume volume).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have h := hf.prod hg
  refine ⟨fun p => mul_nonneg (hf.pos _) (hg.pos _),he.integrable_comp_of_integrable h.int, ?_⟩
  exact le_trans (le_of_eq (he.integral_comp' (fun p => F p.1 * G p.2))) h.bound

end RatioBox
open RatioBox
namespace RatioBox
def shell (s x : ℝ) := Real.exp (-|x-s|)
def cfg (k : ℤ) := 2 * Real.exp 1 * Real.exp (|(k:ℝ)| * (-1/2))
lemma cfg_pos (k : ℤ) : 0 < cfg k := by unfold cfg; positivity
lemma cfg_sum : Summable cfg := by
  have h : Summable (fun n : ℕ => Real.exp ((n:ℝ) * (-1/2))) :=
    Real.summable_exp_nat_mul_iff.mpr (by norm_num)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [cfg] using h.mul_left (2 * Real.exp 1)

lemma shellMass (s H : ℝ) (Y : ℝ → ℝ) (hH : 0 ≤ H) (hY : ∀ x, 0 ≤ Y x)
    (hI : LocallyIntegrable Y volume)
    (h : ∀ k : ℤ, (∫ x in Icc (s+k) (s+k+1), Y x) ≤ H * (1+|(k:ℝ)|)) :
    Mass (fun x => shell s x * Y x) (H * ∑' k, cfg k) := by
  let F := fun x => shell s x * Y x
  let D := fun k : ℤ => Ioc (s+k) (s+k+1)
  have hp : ∀ x, 0 ≤ F x := fun x => mul_nonneg (Real.exp_pos _).le (hY x)
  have hy : ∀ k, IntegrableOn Y (D k) :=
    fun k => (hI.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF : ∀ k, IntegrableOn F (D k) := by
    intro k
    apply (hy k).mono' ((show Continuous (shell s) by unfold shell; fun_prop).aestronglyMeasurable.mul (hy k).aestronglyMeasurable)
    filter_upwards with x
    change ‖F x‖ ≤ Y x
    rw [Real.norm_of_nonneg (hp x)]
    exact mul_le_of_le_one_left (hY x) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  have hle : ∀ k : ℤ, (∫ x in D k, F x) ≤ H * cfg k := by
    intro k
    calc
      _ ≤ ∫ x in D k, Real.exp (1-|(k:ℝ)|) * Y x := by
        apply integral_mono_ae (hF k) ((hy k).const_mul _)
        filter_upwards [ae_restrict_mem (show MeasurableSet (D k) from measurableSet_Ioc)] with x hx
        apply mul_le_mul_of_nonneg_right _ (hY x)
        apply Real.exp_le_exp.mpr
        obtain ⟨hx1,hx2⟩ := hx
        change s + (k:ℝ) < x at hx1
        change x ≤ s + (k:ℝ) + 1 at hx2
        cases le_total (k:ℝ) 0 with
        | inl hneg => rw [abs_of_nonpos hneg]; linarith [neg_le_abs (x-s)]
        | inr hpos => rw [abs_of_nonneg hpos]; linarith [le_abs_self (x-s)]
      _ ≤ Real.exp (1-|(k:ℝ)|) * (H*(1+|(k:ℝ)|)) := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa [D,integral_Icc_eq_integral_Ioc] using h k
      _ ≤ _ := by
        have h1 : 1 + |(k:ℝ)| ≤ 2*Real.exp (|(k:ℝ)|/2) := by linarith [Real.add_one_le_exp (|(k:ℝ)|/2)]
        apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hH) (Real.exp_pos _).le)
        unfold cfg
        calc
          _ = H * (2 * (Real.exp (1-|(k:ℝ)|) * Real.exp (|(k:ℝ)|/2))) := by ring
          _ = H * (2 * Real.exp 1 * Real.exp (|(k:ℝ)| * (-1/2))) := by rw [← Real.exp_add, show 1-|(k:ℝ)|+|(k:ℝ)|/2 = 1 + |(k:ℝ)| * (-1/2) by ring,Real.exp_add]; ring
        exact le_rfl
  have hsum := Summable.of_nonneg_of_le (fun k => integral_nonneg (μ := volume.restrict (D k)) hp) hle (cfg_sum.mul_left H)
  have hu : (⋃ k, D k) = univ := iUnion_Ioc_add_intCast s
  have i := integrableOn_iUnion_of_summable_integral_norm hF
    (by simp_rw [show ∀ x, ‖F x‖ = F x from fun x => Real.norm_of_nonneg (hp x)]; exact hsum)
  refine ⟨hp,by simpa [hu] using i,?_⟩
  have ht := integral_iUnion (s := D) (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_intCast s) i
  rw [hu,setIntegral_univ] at ht
  exact ht.trans_le ((hsum.tsum_le_tsum hle (cfg_sum.mul_left H)).trans_eq (tsum_mul_left))
end RatioBox
namespace RatioBox
def nearHalf (L : ℝ) := (Icc (0:ℝ) 1).indicator (fun x => 1 / (1/L+x))
def near (L x : ℝ) := nearHalf L x + nearHalf L (-x)
lemma nearMass {L : ℝ} (hL : 3 ≤ L) : Mass (near L) (4*Real.log L) := by
  have hp : 0 < L := by linarith
  have he : 0 < 1/L := by positivity
  have hn : ∀ x, 0 ≤ nearHalf L x := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [nearHalf,Set.indicator_of_mem hx]
      exact one_div_nonneg.mpr (add_nonneg he.le hx.1)
    · simp [nearHalf,hx]
  have hi : Integrable (nearHalf L) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun x hx => (add_pos_of_pos_of_nonneg he hx.1).ne')
  have hmass : (∫ x, nearHalf L x) ≤ 2 * Real.log L := by
    unfold nearHalf
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => 1 / x) (1/L), add_zero,
      integral_one_div_of_pos he (by positivity)]
    rw [show (1/L+1)/(1/L) = L+1 by field_simp; ring]
    rw [two_mul, ← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h1 : Mass (nearHalf L) (2*Real.log L) := ⟨hn,hi,hmass⟩
  have h2 : Mass (fun x => nearHalf L (-x)) (2*Real.log L) :=
    ⟨fun x => hn _, hi.comp_neg, (integral_neg_eq_self (nearHalf L) volume).trans_le hmass⟩
  exact (h1.add h2).rate (by linarith)

lemma nearBound {L : ℝ} (hL : 3 ≤ L) (x : ℝ) :
    1 + 1 / (1 / L + |x|) ≤ 2 + near L x := by
  have hp : 0 < L := by linarith
  by_cases hx : |x| ≤ 1
  · rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx ⊢
      have h1 : x ∈ Icc (0:ℝ) 1 := ⟨h,hx⟩
      have h2 : 0 ≤ nearHalf L (-x) := by
        by_cases hneg : -x ∈ Icc (0:ℝ) 1
        · rw [nearHalf,indicator_of_mem hneg]; exact one_div_nonneg.mpr (add_nonneg (by positivity) hneg.1)
        simp [nearHalf,hneg]
      unfold near
      rw [show nearHalf L x = 1 / (1/L + x) from indicator_of_mem h1 (fun x => 1/(1/L+x))]
      linarith
    · rw [abs_of_nonpos h] at hx ⊢
      have h1 : -x ∈ Icc (0:ℝ) 1 := ⟨by linarith,hx⟩
      have h2 : 0 ≤ nearHalf L x := by
        by_cases hneg : x ∈ Icc (0:ℝ) 1
        · rw [nearHalf,indicator_of_mem hneg]; exact one_div_nonneg.mpr (add_nonneg (by positivity) hneg.1)
        simp [nearHalf,hneg]
      unfold near
      rw [show nearHalf L (-x) = 1 / (1/L + -x) from indicator_of_mem h1 (fun x => 1/(1/L+x))]
      linarith
  have h1 := (nearMass hL).pos x
  have h2 : 1 ≤ 1 / L + |x| := by linarith [show (0:ℝ) ≤ 1/L by positivity]
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h2]
end RatioBox
namespace RatioBox
lemma sectionBound (T : ℝ) (f : ℝ → ℝ → ℂ) (h : Measurable (Function.uncurry f))
    (P : ℝ × ℝ → ℝ) (R r : ℝ) (hr : 0 ≤ r) (hP : Mass P R)
    (hb : ∀ u x, ‖f x (u-x)‖ ≤ P (u,x))
    (ht : ∀ u x, ¬(|x| ≤ T ∧ |u-x| ≤ T) → ‖f x (u-x)‖ ≤ r * P (u,x)) :
    let full := fun u : ℝ => ∫ x : ℝ, f x (u-x)
    let cut := fun u : ℝ => ∫ x in {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T}, f x (u-x)
    let err := fun u : ℝ => full u - cut u
    Integrable full ∧ Integrable err ∧ (∫ u, ‖err u‖) ≤ r * R := by
  intro full cut err
  let Z := fun q : ℝ × ℝ => f q.2 (q.1-q.2)
  let S := {q : ℝ × ℝ | |q.2| ≤ T ∧ |q.1-q.2| ≤ T}
  have hs : MeasurableSet S := (measurableSet_le measurable_snd.abs measurable_const).inter
    (measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const)
  have hi : Integrable Z ((volume : Measure ℝ).prod volume) := hP.int.mono'
    (h.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    (Eventually.of_forall fun q => hb q.1 q.2)
  have hc : Integrable cut := by
    have hh := (hi.indicator hs).integral_prod_left
    have he : cut = (fun u => ∫ x, S.indicator Z (u,x)) := by
      funext u
      have hsu : MeasurableSet {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T} :=
        (measurableSet_le measurable_id.abs measurable_const).inter
          (measurableSet_le (measurable_const.sub measurable_id).abs measurable_const)
      unfold cut
      rw [← integral_indicator hsu]
      rfl
    exact he.symm ▸ hh
  have he : Integrable err := hi.integral_prod_left.sub hc
  refine ⟨hi.integral_prod_left,he,?_⟩
  have hpp : Integrable P ((volume : Measure ℝ).prod volume) := hP.int
  apply le_trans _ (mul_le_mul_of_nonneg_left hP.bound hr)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hpp,
    ← integral_const_mul]
  apply integral_mono_ae he.norm (hpp.integral_prod_left.const_mul _)
  filter_upwards [hi.prod_right_ae,hpp.prod_right_ae] with u hu hpu
  let s := {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T}
  have hsu : MeasurableSet s :=
    (measurableSet_le measurable_id.abs measurable_const).inter
      (measurableSet_le (measurable_const.sub measurable_id).abs measurable_const)
  change ‖(∫ x, Z (u,x)) - ∫ x in s, Z (u,x)‖ ≤ r * ∫ x, P (u,x)
  rw [← integral_indicator hsu, ← integral_sub hu (hu.indicator hsu), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hpu.const_mul _)
  filter_upwards with x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,sub_self,norm_zero]
    exact mul_nonneg hr (hP.pos _)
  rw [indicator_of_notMem hx, sub_zero]
  exact ht u x hx
end RatioBox
namespace RatioBox
def D (T x : ℝ) := shell 0 x + shell T x + shell (-T) x
def V (B : ℝ) := Real.exp (B+1)
def wt (B c x : ℝ) := Real.exp (-c * Real.exp (-B) * Real.exp |x|)
lemma dpos (T x) : 0 ≤ D T x := by unfold D shell; positivity
lemma dcap (T x) : D T x ≤ 3 := by
  have h (s : ℝ) : shell s x ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  unfold D
  linarith [h 0,h T,h (-T)]
lemma wle {B c : ℝ} (hc : 1/2 ≤ c) (T x : ℝ) : wt B c x ≤ V B * D T x := by
  have hh : |x| - B ≤ c * Real.exp (-B) * Real.exp |x| := by
    have h0 : 1/2 ≤ c := hc
    have hd : Real.exp (-1) ≤ c := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
        (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1)).trans hc
    have he := Real.add_one_le_exp (|x|-B-1)
    rw [show |x|-B-1 = -1 + -B + |x| by ring,Real.exp_add, Real.exp_add] at he
    exact (show |x|-B ≤ Real.exp (-1)*Real.exp (-B)*Real.exp |x| by linarith).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le) (Real.exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (show shell 0 x ≤ D T x by
    unfold D
    exact (le_add_of_nonneg_right (show 0 ≤ shell T x from (Real.exp_pos _).le)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)) (show 0 ≤ V B from (Real.exp_pos _).le))
  unfold wt V shell
  rw [sub_zero,← Real.exp_add,Real.exp_le_exp]
  linarith
lemma wtail {L B c γ : ℝ} (hL : 3 ≤ L) (hB : 0 ≤ B) (hc : 1/2 ≤ c) (hg : γ ≤ 8*c)
    (x : ℝ) (hx : B+Real.log (8 * Real.log L) < |x|) :
    wt B c x ≤ L ^ (-γ) * (V B * D (B+Real.log (8*Real.log L)) x) := by
  let T := B + Real.log (8*Real.log L)
  have hp : 0 < L := by linarith
  have he : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hw : Real.exp (-B) * Real.exp |x| = 8 * Real.log L * Real.exp (|x|-T) := by
    rw [← Real.exp_add,show -B+|x| = Real.log (8*Real.log L) + (|x|-T) by unfold T; ring,
      Real.exp_add,Real.exp_log (by linarith)]
  have hs : Real.exp (-(|x|-T)) ≤ D T x := by
    have h0 : 0 ≤ shell 0 x := (Real.exp_pos _).le
    have h1 : 0 ≤ shell T x := (Real.exp_pos _).le
    have h2 : 0 ≤ shell (-T) x := (Real.exp_pos _).le
    change T < |x| at hx
    unfold D
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx ⊢
      have : Real.exp (-(x-T)) = shell T x := by unfold shell; rw [abs_of_pos (by linarith : 0 < x-T)]
      linarith
    · rw [abs_of_nonpos h] at hx ⊢
      have : Real.exp (-(-x-T)) = shell (-T) x := by unfold shell; rw [abs_of_neg (by linarith : x- -T<0)]; ring_nf
      linarith
  have hv : 1 ≤ V B := Real.one_le_exp_iff.mpr (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.trans (le_mul_of_one_le_left (dpos T x) hv)) (Real.rpow_nonneg hp.le _))
  unfold wt
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp,mul_assoc,hw]
  have hpos : 1 ≤ 8*c*Real.log L := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (|x|-T)) (show 0 ≤ 8*c*Real.log L by linarith)
  have h2 := mul_le_mul_of_nonneg_right hpos (sub_nonneg.mpr hx.le)
  have h3 := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ Real.log L)
  change T < |x| at hx
  change 1*(|x|-T) ≤ _ at h2
  linarith
end RatioBox
namespace RatioBox
def cM := 3 * ∑' k, cfg k
def cY (B C : ℝ) := cM * (C * (15+B))
lemma cm_nonneg : 0 ≤ cM := mul_nonneg (by norm_num) (tsum_nonneg (fun k => (cfg_pos k).le))

lemma dMass (T : ℝ) : Mass (D T) cM := by
  have atom (s : ℝ) : Mass (shell s) (∑' k, cfg k) := by
    have h := shellMass s 1 (fun _ => 1) zero_le_one (fun _ => zero_le_one)
      (locallyIntegrable_const _) (by
        intro k
        simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul,Real.volume_real_Icc_of_le
          (show s + (k:ℝ) ≤ s + k + 1 by linarith)]
        linarith [abs_nonneg (k:ℝ)])
    simpa using h
  exact (((atom 0).add (atom T)).add (atom (-T))).rate (by unfold cM; linarith)

lemma ydMass {L B C : ℝ} (hL : 3 ≤ L) (hB : 0 ≤ B) (hC : 0 < C)
    (Y : ℝ → ℝ) (hy : ∀ x, 0 ≤ Y x) (hi : LocallyIntegrable Y volume)
    (h : ∀ t : ℝ, (∫ x in Icc t (t+1), Y x) ≤ C*(L+Real.log (3+|t|))*Real.log L) :
    let T := B+Real.log (8*Real.log L)
    Mass (fun x => D T x * Y x) (cY B C * L * Real.log L) := by
  intro T
  have hp : 0 < L := by linarith
  have he : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hp]
  have hT : 0 ≤ T := add_nonneg hB (Real.log_nonneg (by linarith))
  have ht : T ≤ B + 8*L := by unfold T; linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 8*Real.log L)]
  let H := C * (15+B) * L * Real.log L
  have h0 : 0 ≤ H := by unfold H; positivity
  have atom (s : ℝ) (hs : |s| ≤ T) : Mass (fun x => shell s x * Y x) (H*∑' k, cfg k) := by
    apply shellMass s H Y h0 hy hi
    intro k
    apply (h (s+k)).trans
    have ha : 1 ≤ (15+B)*L := by nlinarith
    have hb : L+Real.log (3+|s+k|) ≤ (15+B)*L*(1+|(k:ℝ)|) := by
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 3+|s+(k:ℝ)|)
      have aa := abs_add_le s (k:ℝ)
      nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (k:ℝ))]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC.le)
      (by linarith : 0 ≤ Real.log L))
    unfold H
    exact le_of_eq (by ring)
  have a := ((atom 0 (by simpa using hT)).add (atom T (by simp [abs_of_nonneg hT]))).add
    (atom (-T) (by simp [abs_of_nonneg hT]))
  simp only [D, add_mul]
  exact a.rate (by unfold H cY cM; exact le_of_eq (by ring))
end RatioBox
namespace RatioBox

lemma pairWt {B c γ L : ℝ} (hL : 3 ≤ L) (hB : 0 ≤ B) (hc : 1/2 ≤ c) (hg : γ ≤ 8*c)
    (x y : ℝ) :
    let T := B+Real.log (8*Real.log L)
    let W := V B ^2 * (D T x * D T y)
    wt B c x * wt B c y ≤ W ∧ (¬ (|x| ≤ T ∧ |y| ≤ T) →
      wt B c x * wt B c y ≤ L ^ (-γ) * W) := by
  intro T W
  have he : W = (V B * D T x) * (V B * D T y) := by unfold W; ring
  have hp (x : ℝ) : 0 ≤ wt B c x := (Real.exp_pos _).le
  have hq (x : ℝ) := wle (B := B) hc T x
  have hn (x : ℝ) := (hp x).trans (hq x)
  rw [he]
  refine ⟨mul_le_mul (hq x) (hq y) (hp _) (hn _),?_⟩
  intro h
  by_cases hx : |x| ≤ T
  · have hy : T < |y| := lt_of_not_ge (fun hy => h ⟨hx,hy⟩)
    exact (mul_le_mul (hq x) (wtail hL hB hc hg y hy) (hp _) (hn _)).trans_eq (by unfold T; ring)
  · exact (mul_le_mul (wtail hL hB hc hg x (lt_of_not_ge hx)) (hq y)
      (hp y) ((hp x).trans (wtail hL hB hc hg x (lt_of_not_ge hx)))).trans_eq (by unfold T; ring)

def edge (Y : ℝ → ℝ) (L T : ℝ) (q : ℝ × ℝ) :=
  let x := q.2
  let y := q.1-q.2
  let U := fun x => D T x * Y x
  2*(U x * D T y + D T x * U y) + 3*(near L q.1 * U x + near L q.1 * U y)
lemma edgeBound {L : ℝ} (hL : 3 ≤ L) (Y : ℝ → ℝ) (hy : ∀ x, 0 ≤ Y x) (T u x : ℝ) :
    D T x * D T (u-x) * (1 + 1/(1/L+|x+(u-x)|)) * (Y x+Y (u-x)) ≤ edge Y L T (u,x) := by
  rw [show x+(u-x) = u by ring]
  have hx := dpos T x
  have hy' := dpos T (u-x)
  have hn := (nearMass hL).pos u
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (nearBound hL u) (mul_nonneg hx hy')) (add_nonneg (hy _) (hy _)))
  have a := mul_le_mul_of_nonneg_left (dcap T (u-x)) (mul_nonneg hn (mul_nonneg hx (hy x)))
  have b := mul_le_mul_of_nonneg_left (dcap T x) (mul_nonneg hn (mul_nonneg hy' (hy (u-x))))
  unfold edge
  dsimp only
  linarith only [a,b]
lemma edgeMass {L T P Q : ℝ} (hL : 3 ≤ L) (Y : ℝ → ℝ)
    (hD : Mass (D T) Q) (hU : Mass (fun x => D T x * Y x) (P*L*Real.log L)) :
    Mass (edge Y L T) ((4*P*Q+24*P)*L*(Real.log L)^2) := by
  have hN := nearMass hL
  have h1 := ((hU.conv hD).add (hD.conv hU)).mul (by norm_num : (0:ℝ) ≤ 2)
  have h2 := ((hN.prod hU).add (hN.shear hU)).mul (by norm_num : (0:ℝ) ≤ 3)
  apply (h1.add h2).rate
  have hp : 0 < L := by linarith
  have he : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9])
  have hh := mul_le_mul_of_nonneg_right he (mul_nonneg hU.nn hD.nn)
  linarith only [hh]
end RatioBox
namespace RatioBox
lemma transfer {B L c γ K : ℝ} (hL : 3 ≤ L) (hB : 0 ≤ B) (hc : 1/2 ≤ c) (hg : γ ≤ 8*c)
    (T : ℝ) (ht : T = B+Real.log (8*Real.log L))
    (f : ℝ → ℝ → ℂ) (hm : Measurable (Function.uncurry f))
    (r : ℝ → ℝ → ℝ) (p : ℝ × ℝ → ℝ) (hP : Mass p K)
    (hr : ∀ x y, 0 ≤ r x y)
    (hf : ∀ x y, ‖f x y‖ ≤ wt B c x * wt B c y * r x y)
    (hw : ∀ u x, V B ^2 * (D T x * D T (u-x)) * r x (u-x) ≤ p (u,x)) :
    let full := fun u : ℝ => ∫ x : ℝ, f x (u-x)
    let cut := fun u : ℝ => ∫ x in {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T}, f x (u-x)
    let err := fun u : ℝ => full u - cut u
    Integrable full ∧ Integrable err ∧ (∫ u, ‖err u‖) ≤ L ^ (-γ) * K := by
  subst T
  have hp : 0 ≤ L ^ (-γ) := Real.rpow_nonneg (by linarith) _
  apply sectionBound _ f hm p K _ hp hP
  · intro u x
    exact (hf _ _).trans ((mul_le_mul_of_nonneg_right (pairWt hL hB hc hg x (u-x)).1
      (hr _ _)).trans (hw u x))
  intro u x hx
  apply le_trans ((hf _ _).trans (mul_le_mul_of_nonneg_right ((pairWt hL hB hc hg x (u-x)).2 hx)
    (hr _ _)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw u x) hp
end RatioBox
end

open RatioBox

theorem Conjectures.Goldbach.FixedEvenRatiosAntidiagonalBoxTail : (by
  classical
  exact ∀ B C : ℝ, 0 ≤ B → 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ (L : ℝ) (Y : ℝ → ℝ) (A M E : ℝ → ℝ → ℂ),
    3 ≤ L → (∀ x, 0 ≤ Y x) → MeasureTheory.LocallyIntegrable Y MeasureTheory.volume →
    let e := Real.log L
    let T := B + Real.log (8*e)
    let b := Real.exp (-B)
    (∀ t : ℝ, (∫ x in Set.Icc t (t+1), Y x) ≤ C * (L + Real.log (3+|t|)) * e) →
    (∀ f ∈ ({A,M,E} : Finset (ℝ → ℝ → ℂ)), Measurable (Function.uncurry f)) →
    let w := fun (c x : ℝ) => Real.exp (-c*b*Real.exp |x|)
    (∀ x y : ℝ,
      ‖A x y‖ ≤ C*w 0.53 x*w 0.53 y*Y x*Y y ∧
      ‖M x y‖ ≤ C*L^2*e^2*w 0.52 x*w 0.52 y ∧
      ‖E x y‖ ≤ C*L*w 0.52 x*w 0.52 y*(1+1/(1/L+|x+y|))*(Y x+Y y)) →
    let full := fun (f : ℝ → ℝ → ℂ) (u : ℝ) => ∫ x : ℝ, f x (u-x)
    let cut := fun (f : ℝ → ℝ → ℂ) (u : ℝ) =>
      ∫ x in {x : ℝ | |x| ≤ T ∧ |u-x| ≤ T}, f x (u-x)
    let err := fun (f : ℝ → ℝ → ℂ) (u : ℝ) => full f u - cut f u
    (∀ f ∈ ({A,M,E} : Finset (ℝ → ℝ → ℂ)),
      MeasureTheory.Integrable (full f) ∧ MeasureTheory.Integrable (err f)) ∧
    (∫ u : ℝ, ‖err A u‖) ≤ K*L^2*e^2*Real.rpow L (-4.24) ∧
    (∫ u : ℝ, (‖err M u‖ + ‖err E u‖)) ≤ K*L^2*e^2*Real.rpow L (-4.08)) := by
  classical
  intro B C hB hC
  let V0 := V B
  let Y0 := cY B C
  let KA := C * V0^2 * Y0^2
  let KM := C * V0^2 * cM^2
  let KE := C * V0^2 * (4*Y0*cM+24*Y0)
  let K := 1 + |KA| + |KM + KE|
  refine ⟨K,by unfold K; positivity,?_⟩
  intro L Y A M E hL hY hi e T b hloc hm w hb
  have hp : 0 < L := by linarith
  have he : 0 ≤ e := Real.log_nonneg (by linarith)
  have hU : Mass (fun x => D T x * Y x) (Y0*L*e) := ydMass hL hB hC Y hY hi hloc
  have hD := dMass T
  have hv : 0 ≤ C * V0^2 := mul_nonneg hC.le (sq_nonneg _)
  have ha := transfer (c := 0.53) (γ := 4.24) hL hB (by norm_num) (by norm_num)
    T rfl A (hm A (by simp)) (fun x y => C*Y x*Y y) _
    ((hU.conv hU).mul hv)
    (fun x y => mul_nonneg (mul_nonneg hC.le (hY _)) (hY _))
    (fun x y => (hb x y).1.trans_eq (by change C*w 0.53 x*w 0.53 y*Y x*Y y  = w 0.53 x*w 0.53 y*(C*Y x*Y y); ring))
    (fun u x => by dsimp [V0]; exact le_of_eq (by ring))
  have hh := transfer (c := 0.52) (γ := 4.08) hL hB (by norm_num) (by norm_num)
    T rfl M (hm M (by simp)) (fun _ _ => C*L^2*e^2) _
    ((hD.conv hD).mul (show 0 ≤ C*L^2*e^2*V0^2 by positivity))
    (fun _ _ => by positivity)
    (fun x y => (hb x y).2.1.trans_eq (by change C*L^2*e^2*w 0.52 x*w 0.52 y  = w 0.52 x*w 0.52 y*(C*L^2*e^2);ring))
    (fun u x => by dsimp [V0];exact le_of_eq (by ring))
  have hz := transfer (c := 0.52) (γ := 4.08) hL hB (by norm_num) (by norm_num)
    T rfl E (hm E (by simp)) (fun x y => C*L*(1+1/(1/L+|x+y|))*(Y x+Y y)) _
    ((edgeMass hL Y hD hU).mul (show 0 ≤ C*L*V0^2 by positivity))
    (fun x y => mul_nonneg (by positivity) (add_nonneg (hY _) (hY _)))
    (fun x y => (hb x y).2.2.trans_eq (by
      change C*L*w 0.52 x*w 0.52 y*(1+1/(1/L+|x+y|))*(Y x+Y y) =
        w 0.52 x*w 0.52 y*(C*L*(1+1/(1/L+|x+y|))*(Y x+Y y))
      ring))
    (fun u x => by
      apply le_trans _ (mul_le_mul_of_nonneg_left (edgeBound hL Y hY T u x)
        (show 0 ≤ C*L*V0^2 by positivity))
      dsimp [V0];exact le_of_eq (by ring))
  intro full cut err
  have ae : Integrable (err A) := ha.2.1
  have me : Integrable (err M) := hh.2.1
  have ee : Integrable (err E) := hz.2.1
  refine ⟨?_,?_,?_⟩
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨ha.1,ae⟩
    · exact ⟨hh.1,me⟩
    · exact ⟨hz.1,ee⟩
  · apply ha.2.2.trans
    have hka : KA ≤ K := by unfold K; linarith [le_abs_self KA,abs_nonneg (KM+KE)]
    calc
      _ = KA * L^2 * e^2 * L^(-(4.24:ℝ)) := by unfold KA;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hka (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hp.le _)
  · rw [integral_add me.norm ee.norm]
    apply (add_le_add hh.2.2 hz.2.2).trans
    have hkm : KM + KE ≤ K := by unfold K; linarith [le_abs_self (KM+KE),abs_nonneg KA]
    calc
      _ = (KM+KE) * L^2 * e^2 * L^(-(4.08:ℝ)) := by unfold KM KE e;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkm (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hp.le _)

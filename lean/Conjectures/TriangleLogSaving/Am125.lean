import Mathlib
noncomputable section
namespace Phase125
open MeasureTheory Set Filter Topology
open scoped Classical

abbrev U := Icc (0:ℝ) 1
abbrev T := U ×ˢ U

def e (x : ℝ) := Complex.exp (Complex.I*x)
def idx (n : ℕ) (x : ℝ) := ⌊x*n⌋₊
def z (n : ℕ) (x : ℝ) := (idx n x:ℝ)/n

def R (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = p.2 then 0 else 4*(1-Real.cos (f p.1-f p.2))/(p.1-p.2)^2

def D (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  4*(1-Real.cos (f (z n p.1)-f (z n p.2))) / (4/(n:ℝ)^2 + (z n p.1-z n p.2)^2)

lemma idx_meas (n : ℕ) : Measurable (idx n) :=
  (measurable_id.mul_const (n:ℝ)).nat_floor

lemma z_mem {x : ℝ} (hx : x ∈ U) (n : ℕ) : z n x ∈ U := by
  by_cases hn : n=0
  · simp [z,hn,U]
  have hp : 0 < (n:ℝ) := by positivity
  exact ⟨by unfold z; positivity,((div_le_iff₀ hp).mpr
    (Nat.floor_le (mul_nonneg hx.1 hp.le))).trans hx.2⟩

lemma z_lim {x : ℝ} (hx : x ∈ U) : Tendsto (fun n => z n x) atTop (𝓝 x) := by
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (x:=x) (f:=(atTop:Filter ℕ)) |>.sub hh
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by positivity
    rw [z,idx,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (x*n)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by positivity
    exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hx.1 hp.le))

lemma step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) {n : ℕ} (hn : 0 < n) :
    (∫ x in U, F (idx n x)) = (1/(n:ℝ)) • (∑ j ∈ Finset.range n, F j) := by
  have hp : 0 < (n:ℝ) := by positivity
  let t : ℕ → ℝ := fun j => (j:ℝ)/n
  have h (j : ℕ) : ∀ᵐ x : ℝ, x ∈ uIoc (t j) (t (j+1)) → F (idx n x) = F j := by
    have hl : t j ≤ t (j+1) := by unfold t;gcongr;omega
    have hb : ∀ᵐ x : ℝ, x ≠ t (j+1) := by simp [ae_iff]
    filter_upwards [hb] with x hne hx
    rw [uIoc_of_le hl] at hx
    have hx1 := (div_lt_iff₀ hp).mp hx.1
    have hx2 := (lt_div_iff₀ hp).mp (lt_of_le_of_ne hx.2 hne)
    rw [Nat.cast_add,Nat.cast_one] at hx2
    exact congrArg F ((Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hx1.le)).mpr ⟨hx1.le,hx2⟩)
  have hi (j : ℕ) (_ : j < n) :
      IntervalIntegrable (fun x => F (idx n x)) volume (t j) (t (j+1)) := by
    refine (intervalIntegrable_const (c:=F j)).congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mpr (by
      filter_upwards [h j] with x ha hx; exact (ha hx).symm)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=t) hi
  have ht : t n = 1 := div_self hp.ne'
  have hz : t 0 = 0 := by simp [t]
  rw [ht,hz,intervalIntegral.integral_of_le zero_le_one] at hs
  rw [show U = Icc (0:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,← hs,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_congr_ae (g:=fun _ => F j) (h j),intervalIntegral.integral_const]
  congr 1
  simp only [t,Nat.cast_add,Nat.cast_one]
  ring


lemma ft {f : ℝ → ℝ} (hf : ContinuousOn f U) {x : ℝ} (hx : x ∈ U) :
    Tendsto (fun n => f (z n x)) atTop (𝓝 (f x)) :=
  (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨z_lim hx,Eventually.of_forall (z_mem hx)⟩)

lemma A_lim {f : ℝ → ℝ} (hf : ContinuousOn f U) :
    Tendsto (fun n : ℕ => ‖∑ j ∈ Finset.range n, e (f ((j:ℝ)/n))‖^2/(n:ℝ)^2)
      atTop (𝓝 (‖∫ x in U, e (f x)‖^2)) := by
  have hc : Continuous e := by unfold e;fun_prop
  let F : ℕ → ℝ → ℂ := fun n x => e (f (z n x))
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (fun j : ℕ => e (f ((j:ℝ)/n)))).comp (idx_meas n)
  have hi : IntegrableOn (fun _ => (1:ℝ)) U := integrableOn_const
      isCompact_Icc.measure_lt_top.ne
  have hlim : Tendsto (fun n => ∫ x in U, F n x) atTop (𝓝 (∫ x in U, e (f x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hF n).aestronglyMeasurable) hi ?_ ?_
    · intro n
      filter_upwards with x
      simp [F,e,Complex.norm_exp]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hc.continuousAt.tendsto.comp (ft hf hx)
  apply (hlim.norm.pow 2).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ‖∫ x in U, F n x‖^2 = _
  rw [show (∫ x in U, F n x) = _ from step (fun j : ℕ => e (f ((j:ℝ)/n))) hn,
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
  ring

lemma meas (f : ℝ → ℝ) (n : ℕ) : Measurable (D f n) := by
  have ha : Measurable (fun x => f (z n x)) :=
    (measurable_of_countable (fun j : ℕ => f ((j:ℝ)/n))).comp (idx_meas n)
  have hb : Measurable (z n) :=
    (measurable_of_countable (fun j : ℕ => (j:ℝ)/n)).comp (idx_meas n)
  have hc : Measurable (fun p : ℝ × ℝ => f (z n p.1)) := ha.comp measurable_fst
  have hd : Measurable (fun p : ℝ × ℝ => f (z n p.2)) := ha.comp measurable_snd
  have hn := Real.continuous_cos.measurable.comp (hc.sub hd)
  exact (measurable_const.mul (measurable_const.sub hn)).div
    (measurable_const.add (((hb.comp measurable_fst).sub (hb.comp measurable_snd)).pow_const 2))

lemma d_lim {f : ℝ → ℝ} (hf : ContinuousOn f U) {p : ℝ × ℝ} (hp : p ∈ T) :
    Tendsto (fun n => D f n p) atTop (𝓝 (R f p)) := by
  by_cases he : p.1=p.2
  · simp [R,D,he]
  have hd : Tendsto (fun n : ℕ => 4/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simp only [sq];exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
  have h₁ := Real.continuous_cos.continuousAt.tendsto.comp ((ft hf hp.1).sub (ft hf hp.2))
  have h₂ := hd.add (((z_lim hp.1).sub (z_lim hp.2)).pow 2)
  rw [zero_add] at h₂
  rw [R,ite_eq_right he]
  exact ((h₁.const_sub 1).const_mul 4).div h₂ (pow_ne_zero 2 (sub_ne_zero.mpr he))


lemma R_nonneg (f : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ R f p := by
  unfold R
  split
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)

lemma cos_const {f : ℝ → ℝ} (hf : ContinuousOn f U)
    (he : ∀ y ∈ U, Real.cos (f y-f 0)=1) : ∀ x ∈ U, f x=f 0 := by
  have h0 : (0:ℝ) ∈ U := ⟨le_rfl,zero_le_one⟩
  intro x hx
  by_contra hnx
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hnx)
  let r := min |f x-f 0| Real.pi
  have hr : 0 < r := lt_min hpos Real.pi_pos
  have hc : ContinuousOn (fun t => |f t-f 0|) U := (hf.sub continuousOn_const).abs
  obtain ⟨y,hy,hyr⟩ := isPreconnected_Icc.intermediate_value h0 hx hc
    (show r ∈ Icc |f 0-f 0| |f x-f 0| from
      ⟨by simp only [sub_self,abs_zero];exact hr.le,min_le_left _ _⟩)
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right _ _) hr
  change Real.cos r < Real.cos 0 at hh
  change |f y-f 0|=r at hyr
  rw [← hyr, Real.cos_abs, Real.cos_zero] at hh
  exact hh.ne (he y hy)

lemma cosine_all {f : ℝ → ℝ} (hf : ContinuousOn f U)
    (h : R f =ᵐ[volume.restrict T] 0) :
    EqOn (fun p : ℝ × ℝ => Real.cos (f p.1 - f p.2)) (fun _ => (1:ℝ)) T := by
  let F : ℝ × ℝ → ℝ := fun p => Real.cos (f p.1 - f p.2)
  have hF : ContinuousOn F T :=
    Real.continuous_cos.comp_continuousOn
      ((hf.comp continuous_fst.continuousOn (show MapsTo Prod.fst T U from fun _ hx => hx.1)).sub
      (hf.comp continuous_snd.continuousOn (show MapsTo Prod.snd T U from fun _ hx => hx.2)))
  have hae : F =ᵐ[volume.restrict T] (fun _ => (1:ℝ)) := by
    filter_upwards [h] with p hp
    change R f p = 0 at hp
    by_cases he : p.1=p.2
    · simp [F,he]
    rw [R,ite_eq_right he,div_eq_zero_iff] at hp
    have hu := hp.resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr he))
    dsimp [F]
    linarith
  have hd : T ⊆ closure (interior T) := by
    unfold T U
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc zero_ne_one]
  exact Measure.eqOn_of_ae_eq hae hF continuousOn_const hd

lemma iff_zero {f : ℝ → ℝ} (hf : ContinuousOn f U) (hi : IntegrableOn (R f) T) :
    (∫ p in T, R f p) = 0 ↔ ∀ x ∈ U, f x = f 0 := by
  have h0 : (0:ℝ) ∈ U := ⟨le_rfl,zero_le_one⟩
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (R_nonneg f)) hi]
  constructor
  · intro h
    have he := cosine_all hf h
    apply cos_const hf
    intro y hy
    have hb : (y,(0:ℝ)) ∈ T := ⟨hy,h0⟩
    have hy0 := @he (y,0) hb
    exact hy0
  · intro h
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    simp [R,h p.1 hp.1,h p.2 hp.2]


lemma cos_bound (x : ℝ) : 4*(1-Real.cos x) ≤ 2*x^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x/2)) 2
  rw [sq_abs,sq_abs] at h
  have hs := Real.sin_sq_add_cos_sq (x/2)
  have he := Real.cos_two_mul (x/2)
  rw [show 2 * (x/2)=x by ring] at he
  linarith

lemma D_bound {f : ℝ → ℝ} {L : ℝ}
    (hl : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ L*|x-y|) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ T) :
    ‖D f n p‖ ≤ 2*L^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hl _ (z_mem hp.1 n) _ (z_mem hp.2 n)) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  have h0 : 0 ≤ D f n p := div_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (by positivity)
  rw [Real.norm_of_nonneg h0,D]
  by_cases hz : n=0
  · simp [z,hz,sq_nonneg]
  have h1 : 0 < 4/(n:ℝ)^2 + (z n p.1-z n p.2)^2 := by positivity
  apply (div_le_iff₀ h1).2
  rw [mul_add]
  exact (cos_bound _).trans ((by linarith : 2*(f (z n p.1)-f (z n p.2))^2 ≤
    2*L^2*(z n p.1-z n p.2)^2).trans (le_add_of_nonneg_left (by positivity)))

def weight (f : ℝ → ℝ) (n j k : ℕ) :=
  4*(1-Real.cos (f ((j:ℝ)/n)-f ((k:ℝ)/n))) / (4 + ((j:ℝ)-k)^2)

lemma mass {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hi : IntegrableOn (D f n) T) :
    (∫ p in T, D f n p) = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, weight f n j k := by
  have hm := setIntegral_prod (μ:=volume) (ν:=volume) (s:=U) (t:=U) (D f n) hi
  have hz (x y : ℝ) : D f n (x,y) = (n:ℝ)^2 * weight f n (idx n x) (idx n y) := by
    unfold D weight z
    dsimp only
    rw [← sub_div,div_pow,← add_div,div_div_eq_mul_div]
    ring
  refine hm.trans ?_
  simp_rw [hz]
  let F := fun j k : ℕ => (n:ℝ)^2 * weight f n j k
  have h1 (x : ℝ) :
      (∫ y in U, (n:ℝ)^2 * weight f n (idx n x) (idx n y)) =
        (1/(n:ℝ)) • ∑ k ∈ Finset.range n, F (idx n x) k :=
    step (F (idx n x)) hn
  simp_rw [h1]
  rw [step (fun j => (1/(n:ℝ)) • ∑ k ∈ Finset.range n, F j k) hn]
  simp only [F,smul_eq_mul,← Finset.mul_sum]
  have ht : (n:ℝ) ≠ 0 := by positivity
  field_simp


lemma big_lim {f : ℝ → ℝ} {L : ℝ} (hf : ContinuousOn f U)
    (hl : ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ L*|x-y|) :
    IntegrableOn (R f) T ∧ Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, weight f n j k) atTop
      (𝓝 (∫ p in T, R f p)) := by
  have hm : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have ht : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have hc : IntegrableOn (fun _ => 2*L^2) T := integrableOn_const ht.measure_lt_top.ne
  have hF (n : ℕ) : AEStronglyMeasurable (D f n) (volume.restrict T) :=
    (meas f n).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂volume.restrict T, ‖D f n p‖ ≤ 2*L^2 := by
    filter_upwards [ae_restrict_mem hm] with p hp
    exact D_bound hl n hp
  have he : ∀ᵐ p ∂volume.restrict T, Tendsto (fun n => D f n p) atTop (𝓝 (R f p)) := by
    filter_upwards [ae_restrict_mem hm] with p hp
    exact d_lim hf hp
  constructor
  · refine Integrable.mono' hc (aestronglyMeasurable_of_tendsto_ae atTop hF he) ?_
    filter_upwards [ae_restrict_mem hm] with p hp
    exact le_of_tendsto (d_lim hf hp).norm (Eventually.of_forall fun n => D_bound hl n hp)
  · apply (tendsto_integral_of_dominated_convergence _ hF hc hb he).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mass hn (Integrable.mono' hc (hF n) (hb n))

lemma main (f : ℝ → ℝ) (hl : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ U, ∀ y ∈ U, |f x-f y| ≤ L*|x-y|) :
    IntegrableOn (R f) T ∧
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, weight f n j k)
      atTop (𝓝 (∫ p in T, R f p)) ∧
    Tendsto (fun n : ℕ => ‖∑ j ∈ Finset.range n, e (f ((j:ℝ)/n))‖^2/(n:ℝ)^2)
      atTop (𝓝 (‖∫ x in U, e (f x)‖^2)) ∧
    ((∫ p in T, R f p) = 0 ↔ ∀ x ∈ U, f x = f 0) := by
  obtain ⟨L,hL,h⟩ := hl
  have hf : LipschitzOnWith ⟨L,hL⟩ f U := by
    refine LipschitzOnWith.of_dist_le_mul (K:=⟨L,hL⟩) ?_
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    exact h x hx y hy
  obtain ⟨hi,hd⟩ := big_lim hf.continuousOn h
  exact ⟨hi,hd,A_lim hf.continuousOn,iff_zero hf.continuousOn hi⟩


end Phase125
end


theorem Conjectures.TriangleLogSaving.Am125 :
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ f : ℝ → ℝ, (∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
 ∀ y ∈ Set.Icc (0:ℝ) 1, |f x-f y| ≤ L*|x-y|) →
 let I := Set.Icc (0:ℝ) 1
 let R := fun p : ℝ × ℝ => if p.1 = p.2 then 0 else
   4*(1-Real.cos (f p.1-f p.2))/(p.1-p.2)^2
 let W := fun (n j : ℕ) => f ((j:ℝ)/n)
 let A := fun n : ℕ => ‖∑ j ∈ Finset.range n, e (W n j)‖^2/(n:ℝ)^2
 let D := fun n : ℕ => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
   4*(1-Real.cos (W n j-W n k))/(4+((j:ℝ)-k)^2)
 IntegrableOn R (I ×ˢ I) ∧
 Filter.Tendsto D Filter.atTop (nhds (∫ p in I ×ˢ I, R p)) ∧
 Filter.Tendsto A Filter.atTop (nhds (‖∫ x in I, e (f x)‖^2)) ∧
 ((∫ p in I ×ˢ I, R p) = 0 ↔ ∀ x ∈ I, f x = f 0) := by
  exact Phase125.main


import Conjectures.Tfc.UniversalUniqueness.NightPath

-- Initial comparison at the end of the parameter path.
noncomputable section
open Filter Set Topology MeasureTheory
namespace Variational

namespace Fold

open TfcTf000 HalfspacePolarization PolarizationOrbit PolarizationAlgebra P2Mass
open Spectral079 (coreMeasure)
open Spectral079.Chart
open scoped InnerProductSpace
open Metric

variable {a : Parameters} {n : ℕ} {u : Space a.N → ℝ} {f : E}
  {e : Space a.N} {s : ℝ}

def inside (n : ℕ) := ball (0 : Space n) 1
def density (n : ℕ) (f : E) : Space n → ℝ := (inside n).indicator fun x => f (coord x)

def ordered (f : E) (e : Space n) (s : ℝ) :=
  ∀ x ∈ inside n, x ∈ side e s → f (coord x) ≤ f (coord (reflection e s x))

lemma inward (he : ‖e‖ = 1) (hs : 0 < s) {x : Space a.N} (hx : x ∈ side e s) :
    ‖reflection e s x‖ < ‖x‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_neg.mp
  have q := cross_distance_sq_gap he s 0 x
  simp only [zero_sub,norm_neg,inner_zero_right] at q
  rw [q]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos hs)) (sub_pos.mpr hx)

lemma within (he : ‖e‖ = 1) (hs : 0 < s) {x : Space a.N} (i : x ∈ inside a.N)
    (hx : x ∈ side e s) : reflection e s x ∈ inside a.N :=
  mem_ball_zero_iff.mpr ((inward he hs hx).trans (mem_ball_zero_iff.mp i))

lemma mass (n : ℕ) (h : ∀ r, 0 < f r) :
    Integrable (density n f) (lebesgue n) ∧ 0 < ∫ x, density n f x ∂lebesgue n := by
  let g : Space n → ℝ := fun x => f (coord x)
  have I : Integrable g (coreMeasure n 1) :=
    Integrable.of_bound (f.continuous.comp coord_cont).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have U : ∀ᵐ x ∂coreMeasure n 1, 0 ≤ g x := Eventually.of_forall fun _ => (h _).le
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr I,?_⟩
  unfold density inside
  rw [integral_indicator measurableSet_ball]
  apply (integral_nonneg_of_ae U).lt_of_ne'
  intro H
  have z := (integral_eq_zero_iff_of_nonneg_ae U I).mp H
  have : (ae (coreMeasure n 1)).NeBot := ae_neBot.mpr (Spectral079.core_pos one_pos)
  obtain ⟨x,v⟩ := z.exists
  exact (h (coord x)).ne' v

def row (a : Parameters) (u : Space a.N → ℝ) (x : Space a.N) :=
  ∫ y, rieszKernel a.N a.alpha (x-y) * u y ∂lebesgue a.N

lemma cut_row (a : Parameters) (f : E) (x : Space a.N) :
    (fun y => rieszKernel a.N a.alpha (x-y) * density a.N f y) =
    (inside a.N).indicator (fun y => rieszKernel a.N a.alpha (x-y)*f (coord y)) := by
  funext y
  by_cases h : y ∈ inside a.N <;> simp [density,h]

lemma row_density (a : Parameters) (f : E) (x : Space a.N) :
    row a (density a.N f) x = V a f x := by
  rw [row,cut_row,inside,integral_indicator measurableSet_ball]
  rfl

lemma row_int (ha : a.IsAdmissible) (f : E) (x : Space a.N) :
    Integrable (fun y => rieszKernel a.N a.alpha (x-y) * density a.N f y) (lebesgue a.N) := by
  rw [cut_row]
  exact (integrable_indicator_iff measurableSet_ball).mpr (Vint ha x f)

lemma sample (ha : a.IsAdmissible) (he : ‖e‖ = 1) {U : E →L[ℝ] E}
    (S : Samples a e U) (f : E) {x : Space a.N} (i : x ∈ inside a.N) :
    V a f x = U f (coord x) := by
  have q := conv_eval ha he S one_pos f i
  simp only [index,inv_one,one_smul,Real.one_rpow,one_mul] at q
  exact q

lemma strict (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hs : 0 < s)
    (h : ∀ r, 0 < f r) (b : ordered f e s) {x : Space a.N} (hx : x ∈ side e s) :
    V a f x < V a f (reflection e s x) := by
  obtain ⟨i,m⟩ := mass a.N h
  rw [← row_density,← row_density]
  refine riesz_potential_reflection_strict ha i m he hs hx ?_ ?_ (row_int ha f _) (row_int ha f _)
  · filter_upwards with y
    simp [density,Set.indicator,inside,coord,reflection]
  filter_upwards with y hy
  unfold density
  by_cases j : y ∈ inside a.N
  · rw [indicator_of_mem j,indicator_of_mem (within he hs j hy)]
    exact b y j hy
  rw [indicator_of_notMem j]
  exact indicator_nonneg (fun _ _ => (h _).le) _

lemma gain (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    {x : Space a.N} {g : Space a.N → ℝ}
    (I : Integrable g (lebesgue a.N)) (h0 : ∀ y, 0 ≤ g y)
    (h : ∀ y ∈ side e s, y ≠ x →
      (rieszKernel a.N a.alpha (x-y) - rieszKernel a.N a.alpha (reflection e s x-y)) *
        (density a.N f y - density a.N f (reflection e s y)) ≤ g y) :
    V a f x - V a f (reflection e s x) ≤ ∫ y, g y ∂lebesgue a.N := by
  have hn := ha.1
  let : NeZero a.N := ⟨by omega⟩
  let r := reflection e s
  let G := reflectionGain a (density a.N f) e s x
  obtain ⟨hg,hG⟩ := reflectionGain_integrable_and_integral (params:=a)
    (n:=e) (t:=s) (row_int ha f x) (row_int ha f (r x))
  have M := reflection_measurePreserving e s
  have ig := M.integrable_comp_of_integrable I
  have hp : ∀ᵐ y ∂lebesgue a.N, y ∈ side e s → -G y ≤ g y := by
    filter_upwards [(volume : Measure (Space a.N)).ae_ne x] with y Y S
    unfold G reflectionGain
    rw [←mul_neg,neg_sub]
    exact h y S Y
  have hle : ∀ᵐ y ∂lebesgue a.N, -G y ≤ g y + g (r y) := by
    filter_upwards [hp,M.quasiMeasurePreserving.ae hp,ReflectionMass.ae_height_ne he s]
      with y Y Z E
    rcases lt_or_gt_of_ne E with j|j
    · have v : r y ∈ side e s := by
        change s < ⟪e,reflection e s y⟫_ℝ
        rw [reflection_height he]
        linarith
      have w : G (r y) = G y := by
        unfold G r
        rw [reflectionGain_eq_pairDifference,reflectionGain_eq_pairDifference,reflection_involutive,add_comm]
      rw [← w]
      exact (Z v).trans (le_add_of_nonneg_left (h0 _))
    exact (Y j).trans (le_add_of_nonneg_right (h0 _))
  have H := integral_mono_ae hg.neg (I.add ig) hle
  simp only [Pi.neg_apply,Pi.add_apply] at H
  rw [integral_neg,hG,integral_add I ig,Function.comp_def,
    M.integral_comp (reflection_measurableEmbedding e s) g] at H
  rw [← row_density,← row_density]
  change -(2*(row a (density a.N f) (reflection e s x) - row a (density a.N f) x)) ≤
    (∫ y, g y ∂lebesgue a.N) + (∫ y, g y ∂lebesgue a.N) at H
  linarith

def bad (f : E) (e : Space n) (s : ℝ) :=
  side e s ∩ {x | f (coord (reflection e s x)) < f (coord x)}
def mask (f : E) (e : Space n) (s : ℝ) : Space n → ℝ :=
  (bad f e s).indicator (fun _ => 1)

lemma mask_bound (f : E) (e : Space n) (s : ℝ) (x : Space n) :
    0 ≤ mask f e s x ∧ |mask f e s x| ≤ 1 := by
  by_cases h : x ∈ bad f e s
  · simp [mask,h]
  simp [mask,h]

lemma mask_meas (f : E) (e : Space n) (s : ℝ) : Measurable (mask f e s) :=
  measurable_const.indicator ((side_measurable e s).inter
    (isOpen_lt (f.continuous.comp (coord_cont.comp (reflection_continuous e s)))
      (f.continuous.comp coord_cont)).measurableSet)

def maskRow (a : Parameters) (f : E) (e : Space a.N) (s : ℝ) (x : Space a.N) :=
  ∫ y, rieszKernel a.N a.alpha (x-y) * mask f e s y ∂coreMeasure a.N 1

lemma small_row (ha : a.IsAdmissible) {q : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ y ∂coreMeasure a.N 1, ∀ᶠ i in atTop, y ∉ bad f e (q i)) :
    ∃ i, ∀ x ∈ inside a.N, maskRow a f e (q i) x ≤ c := by
  let g := fun i => mask f e (q i)
  have J (i) : Measurable (g i) ∧ ∀ x ∈ closedBall (0 : Space a.N) 1, |g i x| ≤ 1 :=
    ⟨mask_meas .., fun x _ => (mask_bound ..).2⟩
  have km : ∃ (σ : ℕ → ℕ) (w : Space a.N → ℝ), StrictMono σ ∧
      ContinuousOn w (closedBall 0 1) ∧
      TendstoUniformlyOn (fun i => maskRow a f e (q (σ i))) w atTop (closedBall 0 1) := by
    unfold maskRow
    rw [core_closed ha.1]
    exact (Conjectures.Tfc.V2K3 a.N a.alpha ha.1 ha.alpha_pos ha.alpha_lt_N g 1 one_pos J).1
  obtain ⟨σ,w,d,_,U⟩ := km
  obtain ⟨i,j⟩ := (Metric.tendstoUniformlyOn_iff.mp U c hc).exists
  refine ⟨σ i, fun x X => ?_⟩
  have b := ball_subset_closedBall (show x ∈ ball (0 : Space a.N) 1 from X)
  let K := fun y => rieszKernel a.N a.alpha (x-y)
  have I : Integrable K (coreMeasure a.N 1) := Vrow ha x
  have Q : Tendsto (fun i => maskRow a f e (q i) x) atTop (𝓝 0) := by
    have u : Tendsto (fun i => ∫ y, K y * g i y ∂coreMeasure a.N 1) atTop
        (𝓝 (∫ _ : Space a.N, (0:ℝ) ∂coreMeasure a.N 1)) := by
      refine tendsto_integral_of_dominated_convergence K
        (fun i => I.aestronglyMeasurable.mul (J i).1.aestronglyMeasurable) I ?_ ?_
      · intro i
        filter_upwards with y
        have p : 0 ≤ K y := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg p]
        exact mul_le_of_le_one_right p (mask_bound ..).2
      filter_upwards [h] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun i t => by simp [g,mask,t])
    rw [integral_zero] at u
    exact u
  have W := tendsto_nhds_unique (U.tendsto_at b) (Q.comp d.tendsto_atTop)
  specialize j x b
  rw [W,dist_zero_left,Real.norm_eq_abs] at j
  exact (le_abs_self _).trans j.le

lemma sparse (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hs : 0 < s)
    (h : ∀ r, 0 < f r) {c : ℝ} (hc : 0 < c)
    (D : ∀ x ∈ inside a.N, ∀ y ∈ inside a.N, f (coord y) < f (coord x) →
      c * (f (coord x) - f (coord y)) ≤ V a f x - V a f y)
    (H : ∀ x ∈ inside a.N, maskRow a f e s x ≤ c/2) :
    ordered f e s := by
  let r := reflection e s
  let d := fun x => f (coord x) - f (coord (r x))
  let W := d '' (inside a.N ∩ side e s)
  let M := sSup W
  have ub : BddAbove W := by
    refine ⟨‖f‖,?_⟩
    rintro _ ⟨y,_,rfl⟩
    exact (sub_le_self _ (h _).le).trans ((le_abs_self _).trans (f.norm_coe_le_norm _))
  have B (y) (i : y ∈ inside a.N) (j : y ∈ side e s) : d y ≤ M :=
    le_csSup ub ⟨y,⟨i,j⟩,rfl⟩
  intro x X Y
  by_contra! t
  have p : 0 < M := (sub_pos.mpr t).trans_le (B x X Y)
  apply (half_lt_self p).not_ge
  apply csSup_le (show W.Nonempty from ⟨_,x,⟨X,Y⟩,rfl⟩)
  rintro _ ⟨u,⟨i,j⟩,rfl⟩
  rcases le_or_gt (f (coord u)) (f (coord (r u))) with o|o
  · exact (sub_nonpos.mpr o).trans (half_pos p).le
  let K := fun y => rieszKernel a.N a.alpha (u-y)
  have k (y) : 0 ≤ K y := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _
  let g : Space a.N → ℝ := fun y => M * (K y * mask f e s y)
  let G := (inside a.N).indicator g
  have I : Integrable G (lebesgue a.N) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    have A : Integrable K (coreMeasure a.N 1) := Vrow ha u
    apply Integrable.const_mul
    apply A.mono' (A.aestronglyMeasurable.mul (mask_meas f e s).aestronglyMeasurable)
    filter_upwards with y
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (k _)]
    exact mul_le_of_le_one_right (k _) (mask_bound ..).2
  have P (y) : 0 ≤ G y := indicator_nonneg (fun _ _ =>
    mul_nonneg p.le (mul_nonneg (k _) (mask_bound ..).1)) y
  have Q : (∫ y, G y ∂lebesgue a.N) ≤ M * (c/2) := by
    unfold G g inside
    rw [integral_indicator measurableSet_ball,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H u i) p.le
  have A : V a f u - V a f (r u) ≤ M * (c/2) := by
    refine (gain (s:=s) (f:=f) ha he I P ?_).trans Q
    intro y yS ne
    have var := riesz_cross_lt_same ha he j yS ne.symm
    rw [kernel_reflection_left]
    by_cases i' : y ∈ inside a.N
    · have v := within he hs i' yS
      unfold density
      rw [indicator_of_mem i',indicator_of_mem v]
      rcases le_or_gt (f (coord y)) (f (coord (r y))) with t'|t'
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr var.le)
          (sub_nonpos.mpr t')).trans (P _)
      have m : y ∈ bad f e s := ⟨yS,t'⟩
      apply (mul_le_mul (sub_le_self _ (k (r y))) (B y i' yS)
        (sub_nonneg.mpr t'.le) (k y)).trans_eq
      unfold G g mask
      rw [indicator_of_mem i',indicator_of_mem m,mul_one,mul_comm]
    have z : 0 ≤ density a.N f (reflection e s y) :=
      indicator_nonneg (fun _ _ => (h _).le) _
    have z' : density a.N f y = 0 := indicator_of_notMem i' _
    rw [z']
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr var.le)
      (sub_nonpos.mpr z)).trans (P _)
  apply (mul_le_mul_iff_right₀ hc).mp
  exact (D u i (r u) (within he hs i j) o).trans
    (A.trans_eq (by ring))

lemma near (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hs : 0 < s)
    (h : ∀ r, 0 < f r) {c : ℝ} (hc : 0 < c)
    (D : ∀ x ∈ inside a.N, ∀ y ∈ inside a.N, f (coord y) < f (coord x) →
      c * (f (coord x) - f (coord y)) ≤ V a f x - V a f y)
    (L : ∀ᵐ x ∂coreMeasure a.N 1, ∀ᶠ u in 𝓝 s, x ∉ bad f e u) :
    ∀ᶠ u in 𝓝 s, ordered f e u := by
  apply eventually_iff_seq_eventually.mpr
  intro q Q
  by_contra! B
  have B' (i : ℕ) : ∃ j ≥ i, ¬ ordered f e (q j) := by
    by_contra! H
    exact B (eventually_atTop.2 ⟨i,fun j o => not_not_intro (H j o)⟩)
  choose z H Z using B'
  have Y := Q.comp (tendsto_atTop_mono H tendsto_id)
  have L' : ∀ᶠ i in atTop, 0 < q (z i) := Y.eventually (lt_mem_nhds hs)
  obtain ⟨b,Hb⟩ := eventually_atTop.1 L'
  obtain ⟨k,t⟩ := small_row (q:=fun k => q (z (b+k))) ha (half_pos hc)
    (L.mono fun _ i => (Y.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k b)
      tendsto_id)).eventually i)
  exact Z (b+k) (sparse ha he (Hb _ (Nat.le_add_right b k)) h hc D t)

lemma slide (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    (h : ∀ r, 0 < f r) {c : ℝ} (hc : 0 < c)
    (D : ∀ x ∈ inside a.N, ∀ y ∈ inside a.N, f (coord y) ≤ f (coord x) →
      c * (f (coord x) - f (coord y)) ≤ V a f x - V a f y)
    (s : ℝ) (hs : 0 < s) : ordered f e s := by
  have start : ordered f e 1 := by
    intro x i j
    have k := real_inner_le_norm e x
    rw [he,one_mul] at k
    exact ((mem_ball_zero_iff.mp i).not_ge (le_trans (le_of_lt j) k)).elim
  have H (x) : Continuous fun u => f (coord (reflection e u x)) := by
    apply f.continuous.comp
    apply coord_cont.comp
    unfold reflection
    fun_prop
  have localize (t : ℝ) (p : 0 < t) : ∀ᶠ u in 𝓝 t, ordered f e t ↔ ordered f e u := by
    by_cases b : ordered f e t
    · have L : ∀ᵐ x ∂coreMeasure a.N 1, ∀ᶠ u in 𝓝 t, x ∉ bad f e u := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (ReflectionMass.ae_height_ne he t)] with x i j
        rcases lt_or_gt_of_ne j with k|k
        · filter_upwards [lt_mem_nhds k] with u v using fun r => (le_of_lt v).not_gt r.1
        have a' := strict ha he p h b (x:=x) k
        have q : f (coord x) < f (coord (reflection e t x)) := by
          by_contra! w
          have z := D x i _ (within he p i k) w
          exact (sub_neg.mpr a').not_ge ((mul_nonneg hc.le (sub_nonneg.mpr w)).trans z)
        filter_upwards [(H x).continuousAt.preimage_mem_nhds (lt_mem_nhds q)] with u v
          using fun r => (show f (coord x) < f (coord (reflection e u x)) from v).not_gt r.2
      exact (near ha he p h hc (fun _ i _ j k => D _ i _ j k.le) L).mono
        fun _ v => iff_of_true b v
    apply Eventually.mono _ fun _ v => iff_of_false b v
    unfold ordered at b
    push Not at b
    obtain ⟨x,i,j,k⟩ := b
    filter_upwards [gt_mem_nhds (show t < ⟪e,x⟫_ℝ from j),
      (H x).continuousAt.preimage_mem_nhds (gt_mem_nhds k)] with u v w
      using fun r => (r x i v).not_gt w
  exact (isPreconnected_Ioi (a:=(0:ℝ))).induction₂'
    (fun t u => ordered f e t ↔ ordered f e u)
    (fun t p => ((localize t p).mono fun _ v => ⟨v,v.symm⟩).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ i j => i.trans j) (mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)) (mem_Ioi.mpr hs) |>.mp start

variable {m w : ℝ}

lemma lower_secant (p : ∀ r, 0 < f r) (h : ∀ r, 0 < ell m w (f r)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, f y ≤ f x →
      c * (f x - f y) ≤ F m w (f x) - F m w (f y) := by
  have j : range f ⊆ Ioi (0:ℝ) := by
    rintro _ ⟨x,rfl⟩
    exact p x
  obtain ⟨z,⟨u,rfl⟩,q⟩ := (isCompact_range f.continuous).exists_isMinOn
    (Set.range_nonempty f) ((ell_cont m w).mono j)
  refine ⟨_,h u,fun x y i => ?_⟩
  rcases i.eq_or_lt with i|i
  · rw [i,sub_self,sub_self,mul_zero]
  have R : Icc (f y) (f x) ⊆ range f := intermediate_value_univ y x f.continuous
  obtain ⟨v,e,g⟩ := exists_hasDerivAt_eq_slope (F m w) (ell m w) i
    (fun t ht => (force_deriv m w (show 0 < t from j (R ht))).continuousAt.continuousWithinAt)
    (fun t ht => force_deriv m w ((p y).trans ht.1))
  have a : ell m w (f u) ≤ ell m w v := q (R (Ioo_subset_Icc_self e))
  rw [g] at a
  exact (le_div_iff₀ (sub_pos.mpr i)).mp a

lemma moving (ha : a.IsAdmissible) (he : ‖e‖ = 1)
    {U : E →L[ℝ] E} (s : Samples a e U) (h : ∀ r, 0 < f r) {c : ℝ} (hc : 0 < c)
    (D : ∀ r t, f t ≤ f r → c * (f r - f t) ≤ U f r - U f t) :
    StrictAnti f := by
  have g : ∀ x ∈ inside a.N, ∀ y ∈ inside a.N, f (coord y) ≤ f (coord x) →
      c * (f (coord x) - f (coord y)) ≤ V a f x - V a f y := by
    intro x i y j t
    rw [sample ha he s _ i,sample ha he s _ j]
    exact D _ _ t
  intro x y l
  have l' : (x:ℝ) < (y:ℝ) := l
  let v := ((x:ℝ)+(y:ℝ))/2
  have vp : 0 < v := by unfold v; linarith [x.property.1]
  have b : ray e y ∈ side e v := by
    change v < ⟪e,(y:ℝ) • e⟫_ℝ
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    unfold v
    linarith
  have i := strict ha he vp h (slide ha he h hc g v vp) b
  have k : reflection e v (ray e y) = ray e x := by
    rw [reflection_apply he,ray,ray,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    unfold v
    module
  rw [k,← s,← s] at i
  by_contra! H
  exact (sub_neg.mpr i).not_ge ((mul_nonneg hc.le (sub_nonneg.mpr H)).trans (D y x H))

end Fold

open TfcTf000 (Parameters)
open Spectral079.Chart (E Samples)

theorem strict_flow {a : Parameters} {e : TfcTf000.Space a.N} {U : E →L[ℝ] E}
    {f : E} {m n l : ℝ} (ha : a.IsAdmissible) (he : ‖e‖ = 1) (s : Samples a e U)
    (hp : ∀ r, 0 < f r) (hℓ : ∀ r, 0 < ell m n (f r))
    (hl : 0 < l) (L : ∀ r, F m n (f r) = l * U f r) : StrictAnti f := by
  obtain ⟨c,d,D⟩ := Fold.lower_secant hp hℓ
  apply Fold.moving ha he s hp (div_pos d hl)
  intro r t i
  apply (mul_le_mul_iff_right₀ hl).mp
  rw [← mul_assoc,mul_div_cancel₀ _ hl.ne',mul_sub l,← L,← L]
  exact D _ _ i

end Variational
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology ContactSecant ContactScale
namespace Contact
variable {a : TfcTf000.Parameters} {e : Space a.N} {m n t : ℝ}
  {M : E →L[ℝ] ℝ} {U : E →L[ℝ] E} {f : E}

theorem sec_half (ha : a.IsAdmissible) (he : ‖e‖ = 1) (hU : Samples a e U)
    (av : Averages a.N M) (hf : ∀ r, 1/2 ≤ f r) (eq : makeF m n f = (t • U) f) :
    (shrink ha he hU av t).Secants f (makeH m n f) (makeL m n f) := by
  let s := shrink ha he hU av t
  let u (i : ℕ) := s.r i f
  let c := secant (F m n) (contF m n) f
  let k := secant (ell m n) (contL m n) f
  have hc : c f = makeF m n f := ContinuousMap.ext fun r => average_same _ _
  have hk : k f = makeL m n f := ContinuousMap.ext fun r => average_same _ _
  rw [hc.symm] at eq
  have hu (i : ℕ) (r) : 1/2 ≤ u i r := hf _
  refine ⟨c ∘ u,k ∘ u,?_,?_,?_,?_⟩
  · rw [←eq]
    exact (c.continuous.tendsto _).comp (s.cont f)
  · rw [←hk]
    exact (k.continuous.tendsto _).comp (s.cont f)
  · intro i
    ext r
    change H m n (clip (u i r)) - H m n (clip (f r)) = _
    rw [clip,clip,max_eq_right (hu i r),max_eq_right (hf r)]
    exact average_sub_half (contF m n) (fun _ => derivH m n) (hf r) (hu i r)
  · intro i
    rw [←eq,hc]
    ext r
    change F m n (clip (u i r)) - F m n (clip (f r)) = _
    rw [clip,clip,max_eq_right (hu i r),max_eq_right (hf r)]
    exact average_sub_half (contL m n) (fun _ => derivF m n) (hf r) (hu i r)

lemma positive_near {d : E} (hd : ∀ x, 0 < d x) :
    ∀ᶠ y in 𝓝 d, ∀ x, 0 < y x := by
  obtain ⟨z,_,l⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty d.continuous.continuousOn
  filter_upwards [Metric.ball_mem_nhds d (hd z)] with y hy x
  have h := (ContinuousMap.dist_apply_le_dist (f:=y) (g:=d) x).trans_lt (Metric.mem_ball.mp hy)
  rw [Real.dist_eq,abs_lt] at h
  have v : d z ≤ d x := l (Set.mem_univ x)
  linarith only [h.1,v]

namespace View
variable (v : View a) {p : Continue.T}

def weight (_v : View a) (z : Continue.T × E) := makeL (low a z.1) (high a z.1) z.2

lemma flow (hf : ∀ r, 1/2 ≤ f r) (hd : ∀ r, 0 < v.weight (p,f) r)
    (ht : 0 < v.lam p f) (eq : v.residual p f = 0) :
    StrictAnti f := by
  have H : makeF (low a p) (high a p) f = v.lam p f • v.U f := sub_eq_zero.mp eq
  apply Variational.strict_flow (m:=low a p) (n:=high a p) v.ha v.he v.hU
    (fun r => (by norm_num : (0:ℝ) < 1/2).trans_le (hf r)) _ ht
  · intro r
    rw [force_real]
    have h := DFunLike.congr_fun H r
    change F _ _ (clip (f r)) = _ at h
    rwa [clip,max_eq_right (hf r)] at h
  · intro r
    rw [ell_real]
    have h := hd r
    change 0 < ell _ _ (clip (f r)) at h
    rwa [clip,max_eq_right (hf r)] at h

lemma weight_pos (hg : v.good p f) : ∀ r, 0 < v.weight (p,f) r := by
  intro r
  have h := (v.state hg).floor r
  unfold weight
  rw [makeL_apply _ _ h]
  exact ContactCompact.ell_pos (v.lowP p) (v.lowL p) (v.highL p) h

lemma strict (hg : v.good p f) : StrictAnti f :=
  v.flow (p:=p) (fun r => (by norm_num : (1:ℝ)/2 ≤ 1).trans ((v.state hg).floor r))
    (v.weight_pos hg) ((v.state hg).pos v.ha) (v.state hg).zero

lemma restore (hf : ∀ r, 1/2 ≤ f r) (hd : ∀ r, 0 < v.weight (p,f) r)
    (hb : 0 < energy v.M v.U f) (ht : 0 < v.lam p f) (eq : v.residual p f = 0) :
    ∀ r, 1 ≤ f r := by
  have ha := v.flow hf hd ht eq
  have he : makeF (low a p) (high a p) f = (v.lam p f • v.U) f := sub_eq_zero.mp eq
  have err := Shrink.edge _ (positive v.av) (symmetric_smul v.ha v.he v.hU v.av _)
    ha.antitone (sec_half v.ha v.he v.hU v.av hf he)
  have b : (a.N:ℝ)*v.M (makeH (low a p) (high a p) f) =
    ((a.N:ℝ)+a.alpha)/2 * v.M (f * (v.lam p f • v.U) f) := generic_balance v.ha hb.ne'
  rw [b,sub_self,eq_comm,mul_eq_zero] at err
  have q := sub_eq_zero.mp (err.resolve_left (area_pos v.ha.1).ne')
  rw [←he] at q
  change H _ _ (clip (f 1)) = f 1 * F _ _ (clip (f 1)) at q
  rw [clip,max_eq_right (hf 1)] at q
  have h1 := touch (v.lowL p) (v.highL p) ((by norm_num : (0:ℝ) < 1/2).trans_le (hf 1)) q
  exact fun r => h1 ▸ ha.antitone (show r ≤ 1 from r.property.2)

end View
end Contact
end

noncomputable section
open Filter Topology Set Spectral079
namespace ContactCoercive

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L J K : H →L[ℝ] H} {ε : ℝ}

theorem of_right_inverse (hs : L.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (L x))
    (R : H →L[ℝ] H) (hr : ∀ x, L (R x) = x) :
    ∀ x, (‖R‖+1)⁻¹ * ‖x‖^2 ≤ inner ℝ x (L x) := by
  let C := ‖R‖ + 1
  have hC : 0 < C := by unfold C; positivity
  intro x
  have hu : inner ℝ (R x) x ≤ C * ‖x‖^2 := by
    rw [real_inner_comm]
    exact (Gal.upper R x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  have he : inner ℝ (R x) (L x) = inner ℝ x x := by
    rw [← hs.apply_clm,hr]
  have h := hp (C • x - R x)
  simp only [map_sub,map_smul,hr,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,he,real_inner_self_eq_norm_sq] at h
  change C⁻¹ * ‖x‖^2 ≤ _
  rw [inv_mul_le_iff₀ hC]
  apply le_of_mul_le_mul_left _ hC
  linarith only [hu,h]

theorem perturb (he : ∀ x, ε * ‖x‖^2 ≤ inner ℝ x (L x)) (J : H →L[ℝ] H) :
    ∀ x, (ε - ‖L-J‖) * ‖x‖^2 ≤ inner ℝ x (J x) := by
  intro x
  have h : inner ℝ x ((L-J) x) ≤ ‖L-J‖ * ‖x‖^2 := Gal.upper (L-J) x
  rw [sub_apply,inner_sub_right] at h
  rw [sub_mul]
  linarith only [he x,h]

variable [CompleteSpace H]

theorem coercive (hs : L.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (L x))
    (hc : IsCompactOperator K) (hparam : ∀ x, J (L x) + K x = x)
    (hk : ∀ x, L x = 0 → x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε * ‖x‖^2 ≤ inner ℝ x (L x) := by
  obtain ⟨U,hU⟩ := invert_of_closed L hs (compact_closed L J K hc hparam hk) hk
  refine ⟨(‖U.symm.toContinuousLinearMap‖+1)⁻¹,by positivity,
    of_right_inverse hs hp U.symm.toContinuousLinearMap ?_⟩
  intro x
  rw [← hU]
  exact U.apply_symm_apply x

section Limits
variable {ι : Type*} {l : Filter ι} {A : ι → H →L[ℝ] H}

theorem nearby_filter (hA : Tendsto A l (𝓝 L)) (hs : L.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (L x))
    (hc : IsCompactOperator K) (hparam : ∀ x, J (L x) + K x = x)
    (hk : ∀ x, L x = 0 → x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in l, ∀ x, δ * ‖x‖^2 ≤ inner ℝ x (A q x) := by
  obtain ⟨ε,hε,he⟩ := coercive hs hp hc hparam hk
  refine ⟨ε/2,half_pos hε,?_⟩
  have ht := hA.const_sub L
  rw [sub_self] at ht
  have hn := ht.norm
  rw [norm_zero] at hn
  filter_upwards [hn.eventually_lt_const (half_pos hε)] with q hq
  intro x
  exact (mul_le_mul_of_nonneg_right (show ε/2 ≤ ε - ‖L-A q‖ by linarith only [hq])
    (sq_nonneg _)).trans (perturb he _ x)

theorem stable_filter (hA : Tendsto A l (𝓝 L)) (hs : L.toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (L x))
    (hc : IsCompactOperator K) (hparam : ∀ x, J (L x) + K x = x)
    (hk : ∀ x, L x = 0 → x = 0) :
    ∀ᶠ q in l, ∀ x, 0 ≤ inner ℝ x (A q x) := by
  obtain ⟨δ,hd,hh⟩ := nearby_filter hA hs hp hc hparam hk
  exact hh.mono fun q hq x => (mul_nonneg hd.le (sq_nonneg _)).trans (hq x)

end Limits

variable {P : Type*} [TopologicalSpace P] {A : P → H →L[ℝ] H} {p : P}

theorem nearby (hA : ContinuousAt A p) (hs : (A p).toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (A p x))
    (hc : IsCompactOperator K) (hparam : ∀ x, J (A p x) + K x = x)
    (hk : ∀ x, A p x = 0 → x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ x, δ * ‖x‖^2 ≤ inner ℝ x (A q x) :=
  nearby_filter hA.tendsto hs hp hc hparam hk

theorem stable (hA : ContinuousAt A p) (hs : (A p).toLinearMap.IsSymmetric)
    (hp : ∀ x, 0 ≤ inner ℝ x (A p x))
    (hc : IsCompactOperator K) (hparam : ∀ x, J (A p x) + K x = x)
    (hk : ∀ x, A p x = 0 → x = 0) :
    ∀ᶠ q in 𝓝 p, ∀ x, 0 ≤ inner ℝ x (A q x) :=
  stable_filter hA.tendsto hs hp hc hparam hk

omit [CompleteSpace H] in
theorem closed (hA : Continuous A) :
    IsClosed {q | ∀ x, 0 ≤ inner ℝ x (A q x)} := by
  rw [ofPred_forall]
  apply isClosed_iInter
  intro x
  exact isClosed_le continuous_const
    (continuous_const.inner (hA.clm_apply continuous_const))

omit [CompleteSpace H] in
theorem limit_nonneg {ι : Type*} {l : Filter ι} [l.NeBot] {B : ι → H →L[ℝ] H}
    (hB : Tendsto B l (𝓝 L)) (hp : ∀ᶠ i in l, ∀ x, 0 ≤ inner ℝ x (B i x)) :
    ∀ x, 0 ≤ inner ℝ x (L x) :=
  (closed (A:=fun M : H →L[ℝ] H => M) continuous_id).mem_of_tendsto hB hp

theorem clopen (hA : Continuous A)
    (hr : ∀ p, (∀ x, 0 ≤ inner ℝ x (A p x)) →
      (A p).toLinearMap.IsSymmetric ∧ (∀ x, A p x = 0 → x = 0) ∧
      ∃ J K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ x, J (A p x) + K x = x) :
    IsClopen {p | ∀ x, 0 ≤ inner ℝ x (A p x)} := by
  have ho : IsOpen {p | ∀ x, 0 ≤ inner ℝ x (A p x)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨hs,hk,J,K,hc,hh⟩ := hr p hp
    exact stable hA.continuousAt hs hp hc hh hk
  exact ⟨closed hA,ho⟩

theorem propagate [PreconnectedSpace P] (hA : Continuous A)
    (hr : ∀ p, (∀ x, 0 ≤ inner ℝ x (A p x)) →
      (A p).toLinearMap.IsSymmetric ∧ (∀ x, A p x = 0 → x = 0) ∧
      ∃ J K : H →L[ℝ] H, IsCompactOperator K ∧ ∀ x, J (A p x) + K x = x)
    (hp : ∀ x, 0 ≤ inner ℝ x (A p x)) :
    ∀ q x, 0 ≤ inner ℝ x (A q x) := by
  have h := (clopen hA hr).eq_univ ⟨p,hp⟩
  exact fun q => Set.eq_univ_iff_forall.mp h q

end ContactCoercive
end

noncomputable section
open MeasureTheory Filter Topology Set Metric Spectral079 Spectral079.Chart ContactBody

namespace ContactQuadratic
variable {N : ℕ}

theorem multiplier (N : ℕ) (D : E) :
    ∃ W : Gal.H N 1 →L[ℝ] Gal.H N 1, W.toLinearMap.IsSymmetric ∧
      ∀ x, ∀ᵐ y ∂coreMeasure N 1, (W x).val y = D (coord y) * x.val y :=
  mul_radial (μ:=coreMeasure N 1)
    (D.continuous.comp coord_cont).aestronglyMeasurable
    (Eventually.of_forall fun y => D.norm_coe_le_norm (coord y))
    ⟨extend D, Eventually.of_forall fun y => (extend_norm D y).symm⟩

def mult (N : ℕ) (D : E) : Gal.H N 1 →L[ℝ] Gal.H N 1 := (multiplier N D).choose

theorem mult_symm (N : ℕ) (D : E) : (mult N D).toLinearMap.IsSymmetric :=
  (multiplier N D).choose_spec.1

theorem mult_ae (N : ℕ) (D : E) (x : Gal.H N 1) :
    ∀ᵐ y ∂coreMeasure N 1, (mult N D x).val y = D (coord y) * x.val y :=
  (multiplier N D).choose_spec.2 x

theorem mult_dist (N : ℕ) (D F : E) : dist (mult N D) (mult N F) ≤ dist D F := by
  refine (dist_eq_norm (mult N D) (mult N F)).le.trans ?_
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← Real.norm_of_nonneg (norm_nonneg (D-F)),← norm_smul]
  change ‖(mult N D x).val - (mult N F x).val‖ ≤ ‖‖D-F‖ • x.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mult_ae N D x, mult_ae N F x,
    Lp.coeFn_sub (mult N D x).val (mult N F x).val, Lp.coeFn_smul ‖D-F‖ x.val]
    with y hd hf hs hm
  rw [hs,hm,Pi.sub_apply,Pi.smul_apply,hd,hf,← sub_mul,norm_mul,norm_smul,
    Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((D-F).norm_coe_le_norm _) (norm_nonneg _)

theorem continuous_mult (N : ℕ) : Continuous (mult N) := by
  have h : LipschitzWith 1 (mult N) := LipschitzWith.of_dist_le_mul
    (fun D F => by simpa only [NNReal.coe_one,one_mul] using mult_dist N D F)
  exact h.continuous

theorem lift_eq (N : ℕ) (V : E) : lift N V = mult N V (lift N 1) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lift_ae N V, lift_ae N 1, mult_ae N V (lift N 1)] with y hv ho hm
  rw [hv,hm,ho,ContinuousMap.one_apply,mul_one]

theorem continuous_lift (N : ℕ) : Continuous (lift N) := by
  rw [show lift N = fun V => mult N V (lift N 1) from funext (lift_eq N)]
  exact (continuous_mult N).clm_apply continuous_const

section Rank
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def rank (v : H) : H →L[ℝ] H := (innerSL ℝ v).smulRight v

theorem rank_apply (v x : H) : rank v x = (inner ℝ v x) • v := rfl

theorem continuous_rank : Continuous (rank (H:=H)) := by
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  exact ((ContinuousLinearMap.smulRightL ℝ H H).continuous.comp I.continuous).clm_apply continuous_id

theorem rank_symm (v : H) : (rank v).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (rank v x) y = inner ℝ x (rank v y)
  rw [rank_apply,rank_apply,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x v, mul_comm]

theorem rank_compact (v : H) : IsCompactOperator (rank v) := by
  have hd : IsCompactOperator (innerSL ℝ v) := by
    refine ⟨closedBall (0:ℝ) 1,isCompact_closedBall _ _,?_⟩
    apply (innerSL ℝ v).continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact closedBall_mem_nhds _ zero_lt_one
  exact hd.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

theorem rank_form (B : H →L[ℝ] H) (v x : H) (κ : ℝ) :
    inner ℝ x ((B + κ • rank v) x) = inner ℝ x (B x) + κ*(inner ℝ v x)^2 := by
  rw [add_apply,smul_apply,rank_apply,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm x v,sq]
end Rank

def operator (T : Gal.H N 1 →L[ℝ] Gal.H N 1) (D V : E) (t κ : ℝ) :
    Gal.H N 1 →L[ℝ] Gal.H N 1 :=
  mult N D - t • T + κ • rank (lift N V)

theorem operator_apply (T : Gal.H N 1 →L[ℝ] Gal.H N 1) (D V : E) (t κ : ℝ)
    (x : Gal.H N 1) :
    operator T D V t κ x =
      mult N D x - t • T x + (κ * inner ℝ (lift N V) x) • lift N V := by
  rw [mul_smul]
  rfl

variable {P : Type*} [TopologicalSpace P] {D V : P → E} {t κ : P → ℝ}

theorem combine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ι : Type*} {l : Filter ι} {a b : ι → X} {t κ : ι → ℝ}
    {d v : X} {u k : ℝ} (T : X)
    (ha : Tendsto a l (𝓝 d)) (hb : Tendsto b l (𝓝 v))
    (ht : Tendsto t l (𝓝 u)) (hk : Tendsto κ l (𝓝 k)) :
    Tendsto (fun i => a i - t i • T + κ i • b i) l (𝓝 (d - u • T + k • v)) :=
  (ha.sub (ht.smul tendsto_const_nhds)).add (hk.smul hb)

theorem continuous_operator (T : Gal.H N 1 →L[ℝ] Gal.H N 1)
    (hD : Continuous D) (hV : Continuous V) (ht : Continuous t) (hk : Continuous κ) :
    Continuous (fun p => operator T (D p) (V p) (t p) (κ p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact combine T (((continuous_mult N).comp hD).tendsto p)
    ((continuous_rank.comp ((continuous_lift N).comp hV)).tendsto p) (ht.tendsto p) (hk.tendsto p)

variable {T : Gal.H N 1 →L[ℝ] Gal.H N 1}

theorem symmetric (hT : T.toLinearMap.IsSymmetric) (D V : E) (t κ : ℝ) :
    (operator T D V t κ).toLinearMap.IsSymmetric :=
  ((mult_symm N D).sub (hT.smul (c:=t) rfl)).add ((rank_symm _).smul (c:=κ) rfl)

theorem parametrix (hT : IsCompactOperator T) {D : E}
    (hD : ∀ r, 0 < D r) (V : E) (t κ : ℝ) :
    ∃ J K : Gal.H N 1 →L[ℝ] Gal.H N 1,
      IsCompactOperator K ∧ ∀ x, J (operator T D V t κ x) + K x = x := by
  let F : E := ⟨fun r => (D r)⁻¹, D.continuous.inv₀ (fun r => (hD r).ne')⟩
  let J := mult N F
  have hj (x : Gal.H N 1) : J (mult N D x) = x := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [mult_ae N F (mult N D x),mult_ae N D x] with y hf hd
    rw [show J = mult N F from rfl,hf,hd]
    exact inv_mul_cancel_left₀ (hD _).ne' _
  let R := t • T - κ • rank (lift N V)
  have hc : IsCompactOperator R := (hT.smul t).sub ((rank_compact _).smul κ)
  refine ⟨J,J.comp R,hc.clm_comp J,?_⟩
  intro x
  change J (operator T D V t κ x) + J (R x) = x
  rw [←map_add]
  have hb : operator T D V t κ x + R x = mult N D x := by
    change mult N D x - t • T x + κ • rank (lift N V) x +
      (t • T x - κ • rank (lift N V) x) = _
    abel
  rw [hb,hj]

theorem lift_moment (N : ℕ) (V : E) (x : Gal.H N 1) :
    inner ℝ (lift N V) x = ∫ y, V (coord y) * x.val y ∂coreMeasure N 1 := by
  change inner ℝ (lift N V).val x.val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae N V] with y hy
  rw [Real.inner_apply,hy]

theorem operator_ae (T : Gal.H N 1 →L[ℝ] Gal.H N 1) (D V : E) (t κ : ℝ)
    (x : Gal.H N 1) :
    ∀ᵐ y ∂coreMeasure N 1, (operator T D V t κ x).val y =
      D (coord y) * x.val y - t * (T x).val y +
        κ * (∫ z, V (coord z) * x.val z ∂coreMeasure N 1) * V (coord y) := by
  let c := κ * inner ℝ (lift N V) x
  rw [operator_apply, ← lift_moment]
  filter_upwards [mult_ae N D x, lift_ae N V, Lp.coeFn_smul t (T x).val,
    Lp.coeFn_smul c (lift N V).val, Lp.coeFn_sub (mult N D x).val (t • (T x).val),
    Lp.coeFn_add ((mult N D x).val - t • (T x).val) (c • (lift N V).val)]
    with y hd hv ht hc hs ha
  change ((mult N D x).val - t • (T x).val + c • (lift N V).val) y = _
  rw [ha,Pi.add_apply,hs,Pi.sub_apply,ht,hc,Pi.smul_apply,Pi.smul_apply,hd,hv]
  rfl

theorem form (T : Gal.H N 1 →L[ℝ] Gal.H N 1) (D V : E) (t κ : ℝ)
    (x : Gal.H N 1) :
    inner ℝ x (operator T D V t κ x) =
      inner ℝ x ((mult N D - t • T) x) +
        κ * (∫ y, V (coord y) * x.val y ∂coreMeasure N 1)^2 := by
  rw [← lift_moment]
  exact rank_form _ _ _ _

section Filter
variable {ι : Type*} {l : Filter ι} {D V : ι → E} {t κ : ι → ℝ} {d v : E} {u k : ℝ}

theorem tendsto_operator (T : Gal.H N 1 →L[ℝ] Gal.H N 1)
    (hD : Tendsto D l (𝓝 d)) (hV : Tendsto V l (𝓝 v))
    (ht : Tendsto t l (𝓝 u)) (hk : Tendsto κ l (𝓝 k)) :
    Tendsto (fun p => operator T (D p) (V p) (t p) (κ p)) l (𝓝 (operator T d v u k)) :=
  combine T (((continuous_mult N).tendsto d).comp hD)
    ((continuous_rank.tendsto _).comp (((continuous_lift N).tendsto v).comp hV)) ht hk

theorem stable_filter (hTs : T.toLinearMap.IsSymmetric) (hTc : IsCompactOperator T)
    (hD : Tendsto D l (𝓝 d)) (hV : Tendsto V l (𝓝 v))
    (ht : Tendsto t l (𝓝 u)) (hk : Tendsto κ l (𝓝 k))
    (hpos : ∀ r, 0 < d r) (hp : ∀ x, 0 ≤ inner ℝ x (operator T d v u k x))
    (hker : ∀ x, operator T d v u k x = 0 → x = 0) :
    ∀ᶠ p in l, ∀ x, 0 ≤ inner ℝ x (operator T (D p) (V p) (t p) (κ p) x) := by
  obtain ⟨J,K,hc,hh⟩ := parametrix hTc hpos v u k
  exact ContactCoercive.stable_filter (tendsto_operator T hD hV ht hk)
    (symmetric hTs _ _ _ _) hp hc hh hker

end Filter

theorem stable {p : P} (hTs : T.toLinearMap.IsSymmetric) (hTc : IsCompactOperator T)
    (hD : ContinuousAt D p) (hV : ContinuousAt V p)
    (ht : ContinuousAt t p) (hk : ContinuousAt κ p)
    (hpos : ∀ r, 0 < D p r)
    (hp : ∀ x, 0 ≤ inner ℝ x (operator T (D p) (V p) (t p) (κ p) x))
    (hker : ∀ x, operator T (D p) (V p) (t p) (κ p) x = 0 → x = 0) :
    ∀ᶠ q in 𝓝 p, ∀ x, 0 ≤ inner ℝ x (operator T (D q) (V q) (t q) (κ q) x) :=
  stable_filter hTs hTc hD.tendsto hV.tendsto ht.tendsto hk.tendsto hpos hp hker

theorem closed (T : Gal.H N 1 →L[ℝ] Gal.H N 1)
    (hD : Continuous D) (hV : Continuous V) (ht : Continuous t) (hk : Continuous κ) :
    IsClosed {p | ∀ x, 0 ≤ inner ℝ x (operator T (D p) (V p) (t p) (κ p) x)} :=
  ContactCoercive.closed (continuous_operator T hD hV ht hk)

variable {α : ℝ} {U : E →L[ℝ] E} {M : E →L[ℝ] ℝ}

theorem bulk_scaled (hT : Acts 1 (TfcTf000.rieszKernel N α) T) (D : E) (t : ℝ) :
    Scaled (extend D) α t (mult N D - t • T) := by
  intro f
  filter_upwards [mult_ae N D f,hT f,
    Lp.coeFn_sub (mult N D f).val (t • (T f).val),Lp.coeFn_smul t (T f).val]
    with x hd ht hs hc
  change ((mult N D f).val - t • (T f).val) x = _
  rw [hs,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hd,ht,extend_norm]
  rfl

theorem form_eq (hT : Acts 1 (TfcTf000.rieszKernel N α) T)
    (D V : E) (t κ : ℝ) (x : Gal.H N 1) :
    inner ℝ x (operator T D V t κ x) =
      quadratic N α t D x + κ * (∫ y, V (coord y) * x.val y ∂coreMeasure N 1)^2 := by
  rw [form,quadratic_eq (bulk_scaled hT D t)]

theorem lift_add_smul (N : ℕ) (f g : E) (c : ℝ) :
    lift N f + c • lift N g = lift N (f + c • g) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [lift_ae N f,lift_ae N g,lift_ae N (f+c • g),
    Lp.coeFn_add (lift N f).val (c • (lift N g).val),Lp.coeFn_smul c (lift N g).val]
    with x hf hg hfg ha hs
  change ((lift N f).val + c • (lift N g).val) x = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hf, hg, hfg]
  rfl

theorem link (hT : Acts 1 (TfcTf000.rieszKernel N α) T)
    (hs : ContactBody.Samples N α U) (av : Averages N M)
    (h D : E) (t κ : ℝ) (f : E) :
    operator T D ((t • U) h) t κ (lift N f) =
      lift N (Contact.derivative M (t • U) h D κ f) := by
  let v := (t • U) h
  have hm : inner ℝ (lift N v) (lift N f) = Contact.moment M v f := by
    rw [lift_pair]
    exact (av (v*f)).symm
  rw [operator_apply, Contact.apply_derivative]
  change (mult N D - t • T) (lift N f) + (κ * inner ℝ (lift N v) (lift N f)) • lift N v = _
  rw [ContactBody.intertwine (bulk_scaled hT D t) hs, hm, lift_add_smul]
  rfl

end ContactQuadratic
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology ContactSecant
open ContactBody (lift lift_ae)
open Variational (GoodMN eta factorMN interaction diag cost Hilbert)
open ContactQuadratic (operator mult)

namespace Contact
variable {a : TfcTf000.Parameters} {N : ℕ} {f : E} {p : Continue.T}
lemma lift_smul (N : ℕ) (c : ℝ) (f : E) : lift N (c • f) = c • lift N f := by
  simpa only [ContactBody.lift_zero,zero_add] using
    (ContactQuadratic.lift_add_smul N 0 f c).symm

lemma lift_diag (m n : ℝ) (hf : ∀ r, 1 ≤ f r) (x : Hilbert N) :
    diag m n (lift N f) x = inner ℝ x (mult N (makeL m n f) x) := by
  apply Variational.diag_eq
  intro y
  filter_upwards [ContactQuadratic.mult_ae N (makeL m n f) y,lift_ae N f] with u h h'
  rw [h,h',ell_real,makeL_apply m n (hf (coord u))]

namespace View
variable (v : View a)
def force (z : Continue.T × E) := (v.lam z.1 z.2 • v.U) z.2
def action (z : Continue.T × E) :=
  operator v.T (v.weight z) (v.force z) (v.lam z.1 z.2) (v.kap z.1 z.2)
def semi (z : Continue.T × E) := ∀ y, 0 ≤ inner ℝ y (v.action z y)
def costF (z : Continue.T × E) := v.M (makeH (low a z.1) (high a z.1) z.2)

lemma acts : Spectral079.Acts 1 (TfcTf000.rieszKernel a.N a.alpha) v.T := v.hT
lemma field : ContactBody.Samples a.N a.alpha v.U :=
  ContactBody.samples_of_chart v.ha v.he v.hU

lemma scale_eq (p : Continue.T) (hf : ∀ r, 1 ≤ f r) :
    factorMN a (low a p) (high a p) v.T (lift a.N f) = v.lam p f := by
  rw [factorMN,profile_cost v.av hf,profile_energy v.ha v.he v.hT v.hU v.av]
  simp only [lam,scale,energy,zeta,div_eq_mul_inv,mul_inv]
  ring

lemma form (p : Continue.T) (hf : ∀ r, 1 ≤ f r) (x : Hilbert a.N) :
    inner ℝ x (v.action (p,f) x) =
      diag (low a p) (high a p) (lift a.N f) x - v.lam p f * interaction v.T x +
        v.kap p f * (inner ℝ x (v.lam p f • v.T (lift a.N f)))^2 := by
  have e : lift a.N (v.force (p,f)) = v.lam p f • v.T (lift a.N f) := by
    rw [interaction_lift v.ha v.he v.hT v.hU]
    exact lift_smul _ _ _
  change inner ℝ x ((mult a.N (v.weight (p,f)) - v.lam p f • v.T +
    v.kap p f • ContactQuadratic.rank (lift a.N (v.force (p,f)))) x) = _
  rw [ContactQuadratic.rank_form,e,real_inner_comm (v.lam p f • v.T _),
    Variational.form_sub,lift_diag _ _ hf]
  rfl

lemma good_iff : v.good p f ↔
    (∀ r, 1 ≤ f r) ∧ 0 < v.costF (p,f) ∧ 0 < energy v.M v.U f ∧
      v.residual p f = 0 ∧ v.semi (p,f) := by
  constructor
  · intro g
    have s := v.state g
    obtain ⟨hf,w,hw,_,_,_,q⟩ := g
    have e := var_lift hw
    subst w
    rw [v.scale_eq p hf,profile_cost v.av hf] at q
    refine ⟨hf,s.cost,s.inter,s.zero,fun x => ?_⟩
    rw [v.form p hf]
    exact q x
  rintro ⟨hf,hc,hb,eq,q⟩
  refine ⟨hf,lift a.N f,lift_ae _ _,?_,?_,?_,?_⟩
  · rw [profile_cost v.av hf]; exact hc
  · rw [profile_energy v.ha v.he v.hT v.hU v.av]; exact hb
  · intro r
    have e : makeF (low a p) (high a p) f = v.lam p f • v.U f := sub_eq_zero.mp eq
    rw [force_real,← makeF_apply _ _ (hf r),e,v.scale_eq p hf]
    rfl
  · intro x
    rw [v.scale_eq p hf,profile_cost v.av hf]
    have k := q x
    rw [v.form p hf] at k
    exact k

lemma uncorrected (hg : v.good p f) (hp : p ≠ 1) :
    let D := v.weight (p,f)
    let B := mult a.N D - v.lam p f • v.T
    Function.Injective B ∧
    ∃ W : E ≃L[ℝ] E, (∀ g, W g = D*g-(v.lam p f • v.U) g) ∧
      ∀ g, B (lift a.N g) = lift a.N (W g) := by
  intro D B
  have s := v.state hg
  have eq (r) : v.lam p f * v.U f r = ContactBody.law (low a p) (high a p) (f r^(low a p-1)) := by
    change (scale v.M v.U (zeta a) (low a p) (high a p) f • v.U) f r = _
    rw [←s.force,makeF_law (v.lowL p) (high a p) (s.floor r)]
    rfl
  have tang := s.tangent
  rw [diag_eq (v.lowL p) (high a p) s.floor] at tang
  obtain ⟨A,act,_,_,⟨J,j⟩,W,w,hw,_⟩ := ContactBody.direct v.ha.1 v.ha.alpha_pos
    (lt_min v.h2 v.ha.alpha_lt_N) (v.lowS hp) (v.lowL p) (v.highL p) (v.highU p)
    (s.pos v.ha) v.field (compact_T v.ha v.he v.hU) s.floor (v.strict hg) eq tang
  have d : D = ContactBody.diagonal (low a p) (high a p) f s.floor := diag_eq (v.lowL p) _ s.floor
  have b : B = A := by
    apply ContinuousLinearMap.ext
    intro x
    have h := ContactQuadratic.bulk_scaled v.acts D (v.lam p f) x
    change ∀ᵐ y ∂coreMeasure a.N 1, (B x).val y = ContactBody.extend D ‖y‖ * x.val y -
      v.lam p f * Osc.field a.alpha 1 x.val y at h
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h,act x] with y hy hz
    rw [hy,hz,d]; rfl
  rw [b]
  refine ⟨fun x y e => J.injective ((j x).trans (e.trans (j y).symm)),W,?_,hw⟩
  intro g
  rw [w,d]; rfl

lemma trivial (hg : v.good p f) (hp : p ≠ 1) (ha : v.approx p f) :
    ∀ x, v.action (p,f) x = 0 → x = 0 := by
  obtain ⟨hi,W,w,hw⟩ := v.uncorrected hg hp
  have h := v.regular' hg (v.strict hg) (fun _ => ha)
  intro x hx
  let V := v.force (p,f)
  let c := v.kap p f * inner ℝ (lift a.N V) x
  let B := mult a.N (v.weight (p,f)) - v.lam p f • v.T
  have bz : B x + c • lift a.N V = 0 := by
    unfold action at hx
    rw [ContactQuadratic.operator_apply] at hx
    exact hx
  let g := W.symm ((-c) • V)
  have e : x = lift a.N g := by
    apply hi
    rw [hw,show W g = (-c) • V from W.apply_symm_apply _,lift_smul]
    exact (eq_neg_of_add_eq_zero_left bz).trans (neg_smul c (lift a.N V)).symm
  rw [e] at hx ⊢
  have link : v.action (p,f) (lift a.N g) = lift a.N (v.linear p f g) :=
    ContactQuadratic.link v.acts v.field v.av f (v.weight (p,f)) (v.lam p f) (v.kap p f) g
  have z := ContactBody.lift_injective v.ha.1
    (link.symm.trans (hx.trans (ContactBody.lift_zero a.N).symm))
  rw [h.1 (z.trans (map_zero (v.linear p f)).symm),ContactBody.lift_zero]

end View
end Contact
end

noncomputable section
open Spectral079 Spectral079.Chart ContactSecant TfcTf000 MeasureTheory Filter Topology

namespace ContactPeak

def power (p : ℝ) (h : E) : E :=
  ⟨fun r => clip (h r) ^ p, (continuous_const.max h.continuous).rpow_const
    (fun _ => Or.inl (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne')⟩

lemma power_apply (p : ℝ) {h : E} {r : Segment} (hh : 1 ≤ h r) :
    power p h r = h r ^ p := by
  change clip (h r) ^ p = _
  rw [clip_eq hh]

variable {a : Parameters} {e : Spectral079.Space a.N} {M : E →L[ℝ] ℝ} {U : E →L[ℝ] E}
  {m₀ n₀ m n t N b x : ℝ} {h : E}

private lemma exponents (ha : a.IsAdmissible)
    (hn : 2*(a.N:ℝ)/((a.N:ℝ)+a.alpha) < n₀) :
    1 < n₀ ∧ (a.N:ℝ) < ((a.N:ℝ)+a.alpha)/2 * n₀ := by
  have p := ha.alpha_pos.trans ha.alpha_lt_N
  have q := add_pos p ha.alpha_pos
  have z := (div_lt_iff₀ q).mp hn
  exact ⟨lt_trans ((lt_div_iff₀ q).mpr (by linarith [ha.alpha_lt_N])) hn, by linarith⟩

private lemma absorb {c : ℝ} (hp : 1 < n₀) (hc : 0 < c) (hN : 0 ≤ N) :
    ∃ K : ℝ, ∀ x n : ℝ, 1 ≤ x → n₀ ≤ n → N*x ≤ c*x^n + K := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).eventually (eventually_ge_atTop (N/c)))
  refine ⟨N*max R 0,fun x n hx hn => ?_⟩
  have hx0 := zero_lt_one.trans_le hx
  rcases le_total x R with h|h
  · exact (mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) hN).trans
      (le_add_of_nonneg_left (mul_nonneg hc.le (Real.rpow_nonneg hx0.le _)))
  have z := (div_le_iff₀' hc).mp ((hR x h).trans
    (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_right hn 1)))
  have y := mul_le_mul_of_nonneg_right z hx0.le
  rw [mul_assoc,Real.rpow_sub_one hx0.ne',div_mul_cancel₀ _ hx0.ne'] at y
  exact y.trans (le_add_of_nonneg_right (mul_nonneg hN (le_max_right _ _)))

private lemma scalar (hN : 0 ≤ N) (hb : 0 ≤ b) (hgap : N < b*n₀)
    (hm₀ : m₀ < 1) (hn₀ : 1 < n₀) (hm : 0 ≤ m) (hm' : m ≤ m₀)
    (hn : n₀ ≤ n) (hn' : n ≤ 2) (hx : 1 ≤ x) :
    (1-m₀)*(b*n₀-N)*x^n - N*x ≤ (n-m)*(b*(x*F m n x)-N*H m n x) := by
  have hx0 := zero_lt_one.trans_le hx
  have hl := hm'.trans_lt hm₀
  have hg := hn₀.trans_le hn
  have A : (1-m₀)*(b*n₀-N) ≤ (1-m)*(b*n-N) :=
    mul_le_mul (sub_le_sub_left hm' _) (sub_le_sub_right (mul_le_mul_of_nonneg_left hn hb) _)
      (sub_nonneg.mpr hgap.le) (sub_nonneg.mpr hl.le)
  have B : (n-1)*(N-b*m) ≤ N := by
    linarith only [mul_nonneg (sub_nonneg.mpr hg.le) (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right hn' hN]
  have C : (n-1)*(N-b*m)*x^m ≤ N*x :=
    (mul_le_mul_of_nonneg_right B (Real.rpow_nonneg hx0.le _)).trans
      (mul_le_mul_of_nonneg_left (by simpa using Real.rpow_le_rpow_of_exponent_le hx hl.le) hN)
  have e : (n-m)*(b*(x*F m n x)-N*H m n x) =
      (1-m)*(b*n-N)*x^n - (n-1)*(N-b*m)*x^m := by
    have hnz := (sub_pos.mpr (hl.trans hg)).ne'
    rw [F,H,Real.rpow_sub_one hx0.ne',Real.rpow_sub_one hx0.ne']
    field_simp
    ring
  rw [e]
  exact sub_le_sub (mul_le_mul_of_nonneg_right A (Real.rpow_nonneg hx0.le _)) C

lemma balance {c b : ℝ} (hbal : c*M (makeH m n h) = b*M (h*(t • U) h)) :
    c*M (makeH m n h) = b*t*M (h*U h) := by
  rw [hbal,smul_apply,mul_smul_comm,map_smul,smul_eq_mul,mul_assoc]

theorem massBound (U : E →L[ℝ] E) (ha : a.IsAdmissible) (av : Averages a.N M)
    (hm₀ : m₀ < 1) (hn₀ : 2*(a.N:ℝ)/((a.N:ℝ)+a.alpha) < n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n t : ℝ) (h : E), 0 ≤ m → m ≤ m₀ → n₀ ≤ n → n ≤ 2 →
      (∀ r, 1 ≤ h r) → makeF m n h = (t • U) h →
      (a.N:ℝ)*M (makeH m n h) = ((a.N:ℝ)+a.alpha)/2*t*M (h*U h) → M (power n h) ≤ C := by
  let N := (a.N:ℝ)
  let b := (N+a.alpha)/2
  let c := (1-m₀)*(b*n₀-N)
  obtain ⟨hn1,hgap⟩ := exponents ha hn₀
  have hN : 0 < N := ha.alpha_pos.trans ha.alpha_lt_N
  have hb : 0 < b := half_pos (add_pos hN ha.alpha_pos)
  have hc : 0 < c := mul_pos (sub_pos.mpr hm₀) (sub_pos.mpr hgap)
  obtain ⟨K,hK⟩ := absorb hn1 (half_pos hc) hN.le
  refine ⟨max 0 (K * M 1 / (c/2)),le_max_left _ _,?_⟩
  intro m n t h hm hm' hn hn' hh eq bal
  let G := b • (h * makeF m n h) - N • makeH m n h
  have zero : M G = 0 := by
    dsimp only [G]
    rw [eq,smul_apply,mul_smul_comm,map_sub,map_smul,map_smul,
      map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,←mul_assoc]
    exact sub_eq_zero.mpr bal.symm
  have cmp (r : Segment) : ((c/2) • power n h) r ≤ ((n-m) • G + K • (1:E)) r := by
    have d : c*(h r)^n-N*h r ≤ (n-m)*G r := by
      dsimp only [G,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
        ContinuousMap.mul_apply,smul_eq_mul]
      rw [makeH_apply m n (hh r),makeF_apply m n (hh r)]
      exact scalar hN.le hb.le hgap hm₀ hn1 hm hm' hn hn' (hh r)
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,power_apply n (hh r)]
    linarith only [d,hK (h r) n (hh r) hn]
  have main : M ((c/2) • power n h) ≤ M ((n-m) • G + K • (1:E)) := by
    rw [av,av]
    exact integral_mono (Ji _ _) (Ji _ _) (fun x => cmp (coord x))
  rw [map_smul,map_add,map_smul,map_smul,zero,smul_zero,zero_add,smul_eq_mul,smul_eq_mul] at main
  exact le_trans ((le_div_iff₀' (half_pos hc)).mpr main) (le_max_right _ _)

variable {γ p : ℝ}

private lemma choosePower (ha : a.IsAdmissible)
    (hn : 2*(a.N:ℝ)/((a.N:ℝ)+a.alpha) < n₀) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ 2-n₀ < γ ∧
      ((a.N:ℝ)-a.alpha)*(n₀/(n₀-γ)) < (a.N:ℝ) := by
  obtain ⟨h₀,gap⟩ := exponents ha hn
  have hp := zero_lt_one.trans h₀
  have hN := ha.alpha_pos.trans ha.alpha_lt_N
  have h : max 0 (2-n₀) < min 1 (a.alpha*n₀/(a.N:ℝ)) := by
    refine max_lt (lt_min zero_lt_one (div_pos (mul_pos ha.alpha_pos hp) hN))
      (lt_min (by linarith) ((lt_div_iff₀ hN).mpr ?_))
    linarith only [gap]
  obtain ⟨γ,h₁,h₂⟩ := exists_between h
  obtain ⟨g₀,g₂⟩ := max_lt_iff.mp h₁
  obtain ⟨g₁,g₃⟩ := lt_min_iff.mp h₂
  refine ⟨γ,g₀,g₁,g₂,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (g₁.trans h₀))]
  linarith only [(lt_div_iff₀ hN).mp g₃]

private lemma kernel_power (ha : a.IsAdmissible)
    (hp : ((a.N:ℝ)-a.alpha)*p < (a.N:ℝ)) :
    Integrable (fun y => rieszKernel a.N a.alpha (0-y) ^ p) (coreMeasure a.N 1) := by
  have dim : 1 ≤ Module.finrank ℝ (TfcTf000.Space a.N) := by simpa [TfcTf000.Space] using ha.1
  have hsing : ((a.N:ℝ)-a.alpha)*p < (Module.finrank ℝ (TfcTf000.Space a.N):ℝ) := by
    simpa [TfcTf000.Space] using hp
  have meas : Measurable (fun y => rieszKernel a.N a.alpha (0-y) ^ p) :=
    ((rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)).pow measurable_const
  apply integrableOn_ball_of_norm_le_rpow dim hsing (C := rieszConstant a.N a.alpha ^ p)
    ?_ meas.aestronglyMeasurable
  filter_upwards with y
  have hk := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N (0-y)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hk _),
    rieszKernel_eq_norm_rpow ha.alpha_lt_N]
  dsimp
  rw [zero_sub,norm_neg,Real.mul_rpow (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
    (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  exact le_of_eq (by rw [← neg_sub (a.N:ℝ) a.alpha,neg_mul])

private lemma product {k X : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ x) (hX : x ≤ X)
    (hg : 0 < γ) (hg' : γ < 1) (hn₀ : 1 < n₀) (hn : n₀ ≤ n) :
    k*x ≤ X^(1-γ)*(k^(n₀/(n₀-γ)) + x^n) := by
  have h₀ := zero_lt_one.trans hn₀
  have xp := zero_lt_one.trans_le hx
  have hpq : Real.HolderConjugate (n₀/(n₀-γ)) (n₀/γ) := by
    refine ⟨?_,div_pos h₀ (sub_pos.mpr (hg'.trans hn₀)),div_pos h₀ hg⟩
    rw [inv_div,inv_div,←add_div,sub_add_cancel,div_self h₀.ne',inv_one]
  have y := Real.young_inequality_of_nonneg hk (Real.rpow_nonneg xp.le γ) hpq
  rw [←Real.rpow_mul xp.le,mul_div_cancel₀ _ hg.ne'] at y
  calc
    k*x = x^(1-γ)*(k*x^γ) := by
      rw [mul_left_comm,← Real.rpow_add xp,sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow xp.le hX (sub_nonneg.mpr hg'.le))
      (y.trans (add_le_add (div_le_self (Real.rpow_nonneg hk _) hpq.lt.le)
        ((div_le_self (Real.rpow_nonneg xp.le _) hpq.symm.lt.le).trans
          (Real.rpow_le_rpow_of_exponent_le hx hn))))
      (mul_nonneg hk (Real.rpow_nonneg xp.le _)) (Real.rpow_nonneg (xp.le.trans hX) _)

def kernelMoment (a : Parameters) (p : ℝ) :=
  ∫ y, rieszKernel a.N a.alpha (0-y) ^ p ∂coreMeasure a.N 1

lemma central (ha : a.IsAdmissible) (hs : Samples a e U) (av : Averages a.N M)
    (hg : 0 < γ) (hg' : γ < 1) (hn₀ : 1 < n₀)
    (hp : ((a.N:ℝ)-a.alpha)*(n₀/(n₀-γ)) < (a.N:ℝ))
    (hn : n₀ ≤ n) (hh : ∀ r, 1 ≤ h r) (anti : Antitone h) :
    U h 0 ≤ h 0 ^ (1-γ) * (kernelMoment a (n₀/(n₀-γ)) + M (power n h)) := by
  have hk := kernel_power ha hp
  have hy := Ji a.N (power n h)
  have hr : ray e 0 = 0 := zero_smul ℝ e
  rw [hs,hr,V,kernelMoment,av,←integral_add hk hy,←integral_const_mul]
  refine integral_mono (Vint ha 0 h) ((hk.add hy).const_mul _) ?_
  intro y
  simp only [power_apply n (hh (coord y))]
  exact product (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (hh _)
    (anti (show (0:Segment) ≤ coord y from (coord y).property.1)) hg hg' hn₀ hn

lemma force (hm₀ : m₀ < 1) (hn₀ : 1 < n₀) (hm : 0 ≤ m) (hm' : m ≤ m₀)
    (hn : n₀ ≤ n) (hx : 1 ≤ x) : (1-m₀)*x^(n₀-1) ≤ F m n x := by
  have hg := hn₀.trans_le hn
  have hl := hm'.trans_lt hm₀
  have d := sub_pos.mpr (hl.trans hg)
  have hp := zero_lt_one.trans_le hx
  have c : 1-m₀ ≤ n*(1-m)/(n-m) := by
    rw [le_div_iff₀ d,mul_comm n]
    exact mul_le_mul (sub_le_sub_left hm' _) (sub_le_self _ hm) d.le (sub_nonneg.mpr hl.le)
  calc
    _ ≤ n*(1-m)/(n-m)*x^(n-1) :=
      mul_le_mul c (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_right hn 1))
        (Real.rpow_nonneg hp.le _) ((sub_nonneg.mpr hm₀.le).trans c)
    _ ≤ _ := by
      rw [F,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hg.le)) (Real.rpow_nonneg hp.le _))) d.le

theorem peakBound (ha : a.IsAdmissible) (hs : Samples a e U) (av : Averages a.N M)
    (hm₀ : m₀ < 1) (hn₀ : 2*(a.N:ℝ)/((a.N:ℝ)+a.alpha) < n₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (m n t : ℝ) (h : E), 0 ≤ m → m ≤ m₀ → n₀ ≤ n → n ≤ 2 →
      0 < t → t ≤ T → Antitone h → (∀ r, 1 ≤ h r) → makeF m n h = (t • U) h →
      (a.N:ℝ)*M (makeH m n h) = ((a.N:ℝ)+a.alpha)/2*t*M (h*U h) → ‖h‖ ≤ R := by
  have hn1 := (exponents ha hn₀).1
  obtain ⟨γ,hg,hg',gap,hp⟩ := choosePower ha hn₀
  obtain ⟨C,hC,bd⟩ := massBound U ha av hm₀ hn₀
  let B := |kernelMoment a (n₀/(n₀-γ))| + C
  let d := n₀-1-(1-γ)
  have hd : 0 < d := by dsimp [d]; linarith only [gap]
  have hb : 0 ≤ B := add_nonneg (abs_nonneg _) hC
  have hc := sub_pos.mpr hm₀
  have hR := div_nonneg (mul_nonneg hT hb) hc.le
  let R := (T*B/(1-m₀))^d⁻¹
  have r0 : 0 ≤ R := Real.rpow_nonneg hR _
  refine ⟨R,r0,?_⟩
  intro m n t h hm hm' hn hn' ht ht' anti hh eq bal
  have x₀ := zero_lt_one.trans_le (hh 0)
  have upper : U h 0 ≤ h 0 ^ (1-γ) * B :=
    (central ha hs av hg hg' hn1 hp hn hh anti).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _)
        (bd m n t h hm hm' hn hn' hh eq bal)) (Real.rpow_nonneg x₀.le _))
  have key : (1-m₀)*h 0^(n₀-1) ≤ T*(h 0^(1-γ)*B) := by
    apply (force hm₀ hn1 hm hm' hn (hh 0)).trans
    rw [←makeF_apply m n (hh 0),eq,smul_apply,ContinuousMap.smul_apply,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left upper ht.le).trans
      (mul_le_mul_of_nonneg_right ht' (mul_nonneg (Real.rpow_nonneg x₀.le _) hb))
  have peak : h 0 ≤ R := by
    rw [← Real.rpow_le_rpow_iff x₀.le r0 hd]
    dsimp only [R]
    rw [Real.rpow_inv_rpow hR hd.ne',show d = n₀-1-(1-γ) from rfl,
      Real.rpow_sub x₀,div_le_div_iff₀ (Real.rpow_pos_of_pos x₀ _) hc]
    linarith only [key]
  apply (ContinuousMap.norm_le _ r0).mpr
  intro r
  rw [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le (hh r))]
  exact (anti (show (0:Segment) ≤ r from r.property.1)).trans peak

end ContactPeak
end

noncomputable section
open Spectral079 Spectral079.Chart MeasureTheory Filter Topology ContactSecant
open ContactBody (lift lift_ae)
open Variational (GoodMN eta)
namespace Contact.View
variable {a : TfcTf000.Parameters} (v : View a) {f : E} {p : Continue.T}

lemma mean_pos (hf : ∀ r, 0 < f r) : 0 < v.M f := by
  obtain ⟨r,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  have ho : 0 < v.M 1 := by
    simpa using ContactAnchor.square_pos (a:=a) (h:=(1:E)) v.av (fun _ => le_rfl)
  have b := ContactScale.positive v.av (f - f r • (1:E)) (by
    intro x
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr (h (Set.mem_univ _)))
  rw [map_sub,map_smul,smul_eq_mul] at b
  exact (mul_pos (hf r) ho).trans_le (sub_nonneg.mp b)

lemma cost_pos (p : Continue.T) (hf : ∀ r, 1 ≤ f r) : 0 < v.costF (p,f) := by
  apply v.mean_pos
  intro r
  rw [makeH_apply _ _ (hf r),H]
  have h := zero_lt_one.trans_le (hf r)
  exact div_pos (add_pos (mul_pos (sub_pos.mpr (v.highL p)) (Real.rpow_pos_of_pos h _))
    (mul_pos (sub_pos.mpr (v.lowL p)) (Real.rpow_pos_of_pos h _)))
      (sub_pos.mpr ((v.lowL p).trans (v.highL p)))

lemma strictU (hf : ∀ r, 1 ≤ f r) (s : Segment) : 0 < v.U f s := by
  have hn : ∀ r, 0 ≤ f r := fun r => zero_le_one.trans (hf r)
  apply (ContactAnchor.nonneg v.ha v.hU hn s).lt_of_ne
  intro hz
  have z := ContactAnchor.zero_of_touch v.ha v.hU hn hz.symm
  have h := hf s
  rw [z,ContinuousMap.zero_apply] at h
  exact one_ne_zero (le_antisymm h zero_le_one)

lemma ene_pos (hf : ∀ r, 1 ≤ f r) : 0 < energy v.M v.U f :=
  v.mean_pos fun r => mul_pos (zero_lt_one.trans_le (hf r)) (v.strictU hf r)

lemma bound (hg : v.good p f) : v.lam p f ≤ 1 / v.U 1 1 := by
  have s := v.state hg
  have h1 := s.edge v.ha v.he v.hU v.av (v.lowL p) (v.highL p) (v.strict hg)
  have h : v.lam p f * v.U f 1 = 1 := by
    change (scale v.M v.U (zeta a) (low a p) (high a p) f • v.U) f 1 = _
    rw [←s.force, makeF_law (v.lowL p) (high a p) (s.floor 1),h1,Real.one_rpow]
    exact law_unity (v.lowL p) (v.highL p)
  have g := ContactAnchor.nonneg v.ha v.hU (f:=f-1) (fun r => sub_nonneg.mpr (s.floor r)) 1
  rw [map_sub,ContinuousMap.sub_apply] at g
  exact (le_div_iff₀ (v.strictU (f:=1) (fun _ => le_rfl) 1)).mpr
    ((mul_le_mul_of_nonneg_left (sub_nonneg.mp g) (s.pos v.ha).le).trans_eq h)

lemma uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ p f, v.good p f → ‖f‖ ≤ C := by
  have hq : 2*(a.N:ℝ)/((a.N:ℝ)+a.alpha) < a.q/a.p := by
    rw [lt_div_iff₀ v.ha.p_pos,div_mul_eq_mul_div]
    exact v.ha.2.2.2.2
  have hT := (one_div_pos.mpr (v.strictU (f:=1) (fun _ => le_rfl) 1)).le
  obtain ⟨C,hc,h⟩ := ContactPeak.peakBound v.ha v.hU v.av
    ((div_lt_one v.ha.p_pos).mpr v.hp) hq hT
  refine ⟨C,hc,fun p f hg => ?_⟩
  have s := v.state hg
  exact h _ _ _ _ (v.lowP p) (v.lowUpper p) (v.highFloor p) (v.highU p)
    (s.pos v.ha) (v.bound hg) (v.strict hg).antitone s.floor s.force
      (ContactPeak.balance (generic_balance v.ha s.inter.ne'))

abbrev Z := Continue.T × E

lemma weight_cont (z : Z) : ContinuousAt v.weight z :=
  continuousAt_makeL (low_c a).continuousAt (high_c a).continuousAt (v.sep z.1) z.2

lemma cost_cont (z : Z) : ContinuousAt v.costF z :=
  v.M.continuous.continuousAt.comp
    (continuousAt_makeH (low_c a).continuousAt (high_c a).continuousAt (v.sep z.1) z.2)

lemma energy_c : Continuous (fun z : Z => energy v.M v.U z.2) :=
  (energy_cont _ _).comp continuous_snd

lemma lam_cont (z : Z) (h : 0 < energy v.M v.U z.2) :
    ContinuousAt (fun z : Z => v.lam z.1 z.2) z :=
  scale_cont (low_c a).continuousAt (high_c a).continuousAt (v.sep z.1) h.ne' _

lemma kap_cont (z : Z) (h : 0 < v.costF z) :
    ContinuousAt (fun z : Z => v.kap z.1 z.2) z :=
  continuousAt_const.div (v.cost_cont z) h.ne'

lemma force_cont (z : Z) (h : 0 < energy v.M v.U z.2) : ContinuousAt v.force z :=
  (v.lam_cont z h).smul (v.U.continuous.continuousAt.comp continuousAt_snd)

lemma action_cont (z : Z) (hf : ∀ r, 1 ≤ z.2 r) : ContinuousAt v.action z := by
  have he := v.ene_pos hf
  exact ContactQuadratic.tendsto_operator v.T (v.weight_cont z).tendsto
    (v.force_cont z he).tendsto (v.lam_cont z he).tendsto (v.kap_cont z (v.cost_pos z.1 hf)).tendsto

lemma closed : IsClosed {z : Z | v.good z.1 z.2} := by
  apply isClosed_iff_forall_filter.mpr
  intro z l hl hL hz
  have g : ∀ᶠ y : Z in l, v.good y.1 y.2 := le_principal_iff.mp hL
  have hf : ∀ r, 1 ≤ z.2 r := by
    intro r
    have e : Continuous (fun y : Z => y.2 r) := continuous_eval.comp (continuous_snd.prodMk continuous_const)
    exact ge_of_tendsto ((e.tendsto z).mono_left hz) (g.mono fun y h => (v.state h).floor r)
  have hp := v.ene_pos hf
  have c : ContinuousAt (fun y : Z => v.residual y.1 y.2) z :=
    G_cont (low_c a).continuousAt (high_c a).continuousAt (v.sep z.1) hp.ne' (zeta a)
  apply v.good_iff.mpr
  refine ⟨hf,v.cost_pos z.1 hf,hp,?_,?_⟩
  · exact tendsto_nhds_unique (c.tendsto.mono_left hz)
      (tendsto_const_nhds.congr' (g.mono fun y h => (v.state h).zero.symm))
  · exact ContactCoercive.limit_nonneg ((v.action_cont z hf).tendsto.mono_left hz)
      (g.mono fun y h => (v.good_iff.mp h).2.2.2.2)

lemma compact : IsCompact {z : Z | v.good z.1 z.2} := by
  let L := 1 / v.U 1 1
  let I := Set.Icc (0:ℝ) L
  let P := Continue.T × I
  let m (p : P) := low a p.1
  let n (p : P) := high a p.1
  let t (p : P) : ℝ := p.2
  obtain ⟨C,_,hC⟩ := v.uniform
  have c := ContactCompact.graph (m:=m) (n:=n) (t:=t) ((low_c a).comp continuous_fst)
    ((high_c a).comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    (fun i => v.lowP i.1) (fun i => v.lowL i.1) (fun i => v.highL i.1)
    (compact_T v.ha v.he v.hU) C
  let project (y : P × E) : Z := (y.1.1,y.2)
  have cont : Continuous project := continuous_fst.fst.prodMk continuous_snd
  apply (c.image cont).of_isClosed_subset v.closed
  intro z g
  have s := v.state (show v.good z.1 z.2 from g)
  let l : I := ⟨v.lam z.1 z.2,(s.pos v.ha).le,v.bound g⟩
  refine ⟨((z.1,l),z.2), ⟨fun r => ⟨s.floor r,?_⟩,s.force⟩,rfl⟩
  exact (le_abs_self _).trans ((z.2.norm_coe_le_norm _).trans (hC _ _ g))

lemma neighborhood (hg : v.good p f) (hp : p ≠ 1) (ap : v.approx p f) :
    ∀ᶠ z : Z in 𝓝 (p,f), v.residual z.1 z.2 = 0 → v.good z.1 z.2 := by
  have s := v.state hg
  have c := v.weight_cont (p,f)
  have o := v.lam_cont (p,f) s.inter
  have k := v.kap_cont (p,f) s.cost
  have y := v.force_cont (p,f) s.inter
  have a1 : ∀ᶠ z : Z in 𝓝 (p,f), 0 < energy v.M v.U z.2 :=
    (v.energy_c.tendsto (p,f)).eventually (lt_mem_nhds s.inter)
  have a2 := o.tendsto.eventually (lt_mem_nhds (s.pos v.ha))
  have a3 := c.tendsto.eventually (positive_near (v.weight_pos hg))
  have a4 : ∀ᶠ z : Z in 𝓝 (p,f), ∀ r, 1/2 ≤ z.2 r :=
    (continuous_snd.tendsto (p,f)).eventually (eventually_half s.floor)
  have a5 := ContactQuadratic.stable v.sym v.comp c y o k (v.weight_pos hg)
    (v.good_iff.mp hg).2.2.2.2 (v.trivial hg hp ap)
  filter_upwards [a1,a2,a3,a4,a5] with z he ht hd hf hs h
  have b := v.restore hf hd he ht h
  exact v.good_iff.mpr ⟨b,v.cost_pos _ b,he,h,hs⟩

theorem path_unique (app : ∀ p f, v.good p f → p ≠ 1 → v.approx p f) :
    ∀ p f g, v.good p f → v.good p g → f = g :=
  v.unique v.compact (fun _ _ h e => v.neighborhood h e (app _ _ h e)) (fun _ _ h => v.strict h) app

end Contact.View
end

noncomputable section

open Filter Set Metric Topology MeasureTheory TfcTf000
open Spectral079 (coreMeasure radial)
open Spectral079.Gal
open Spectral079.Chart (Segment)
namespace Rows

variable {a : Parameters} {c : ℕ → ℝ} {r s β : ℝ} {e : Space a.N}

def beta (a : Parameters) := ((a.N : ℝ)-a.alpha)/2
lemma bp (ha : a.IsAdmissible) : 0 < beta a := half_pos (sub_pos.mpr ha.alpha_lt_N)
lemma power (a : Parameters) : -(2*beta a) = a.alpha - (a.N : ℝ) := by unfold beta; ring

def cut (β : ℝ) (c : ℕ → ℝ) (m : ℕ) (r s : ℝ) : ℝ :=
  Mesh.trunc β c (min r s) (max r s) m

def K (a : Parameters) (e : Space a.N) (r : ℝ) (y : Space a.N) :=
  meanK a.alpha (r • e) y

structure Channels (a : Parameters) (c : ℕ → ℝ) : Prop where
  first : 0 < c 0
  nn : ∀ j, 0 ≤ c j
  sums : ∀ (e : Space a.N), ‖e‖ = 1 → ∀ (r : ℝ), 0 ≤ r →
    ∀ y : Space a.N, 0 < ‖y‖ → ‖y‖ ≠ r →
    HasSum (term (beta a) c (min r ‖y‖) (max r ‖y‖)) (K a e r y)

theorem generate (ha : a.IsAdmissible) (u : a.alpha < 2) : ∃ c, Channels a c := by
  have H := ha.alpha_lt_N
  obtain ⟨c,hc,hc',h⟩ := TF079Angular.angular_expansion a.N a.alpha ha.1 ha.alpha_pos (lt_min u H)
  let A := ((sph a.N).real univ)⁻¹ * rieszConstant a.N a.alpha
  have hp := mass_pos ha.1
  have hA : 0 < A := mul_pos (inv_pos.mpr hp) (rieszConstant_pos ha.alpha_pos H)
  refine ⟨fun j => A*c j,mul_pos hA hc,fun j => mul_nonneg hA.le (hc' j),?_⟩
  intro e he r hr y hy hne
  let l := min r ‖y‖
  let m := max r ‖y‖
  have hm : 0 < m := hy.trans_le (le_max_right _ _)
  have hl : 0 ≤ l := le_min hr hy.le
  have hlm : l < m := by
    rcases lt_or_gt_of_ne hne with j | j
    · exact (min_le_right _ _).trans_lt (j.trans_le (le_max_left _ _))
    · exact (min_le_left _ _).trans_lt (j.trans_le (le_max_right _ _))
  let g := fun θ : TF079Angular.S a.N => ‖e - (l/m) • (θ : Space a.N)‖ ^ (a.alpha-(a.N:ℝ))
  have hk (θ : TF079Angular.S a.N) :
      rieszKernel a.N a.alpha (r • e - ‖y‖ • (θ : Space a.N)) =
      (rieszConstant a.N a.alpha * m^(-(2*beta a))) * g θ := by
    have hn : ‖r • e - ‖y‖ • (θ : Space a.N)‖ =
        m * ‖e-(l/m) • (θ : Space a.N)‖ := by
      rcases hr.eq_or_lt with h|h
      · simp [m,l,← h,norm_smul,he]
      exact angle_norm h hy he (theta_norm θ)
    simp only [rieszKernel_eq_norm_rpow H,hn,Real.mul_rpow hm.le (norm_nonneg _),power,mul_assoc,g]
  have hs : K a e r y = (A*m^(-(2*beta a))) * ∫ θ, g θ ∂TF079Angular.σ a.N := by
    unfold K meanK Spectral079.Gal.average
    simp_rw [hk]
    rw [integral_const_mul]
    change _ = (((sph a.N).real univ)⁻¹ * rieszConstant a.N a.alpha * _) * (∫ θ, g θ ∂sph a.N)
    ring
  rw [hs]
  have S := (h e he (l/m) ⟨div_nonneg hl hm.le,(div_lt_one hm).mpr hlm⟩).mul_left
    (A*m^(-(2*beta a)))
  have Q : term (beta a) (fun j => A*c j) l m =
      fun j => A*m^(-(2*beta a)) * (c j * (l/m)^(2*j)) := by
    funext j
    unfold term
    ring
  rw [Q]
  exact S

theorem mean_integral (ha : a.IsAdmissible) (e : Space a.N) (r : ℝ) :
    Integrable (K a e r) (coreMeasure a.N 1) ∧
    (∫ y, K a e r y ∂coreMeasure a.N 1) = Spectral079.Chart.V a 1 (r • e) := by
  let g := fun _ : Space a.N => (1:ℝ)
  have I : MemLp g 2 (coreMeasure a.N 1) := memLp_const 1
  let f : H a.N 1 := ⟨I.toLp _,fun _ => 1,I.coeFn_toLp⟩
  have E : ∀ᵐ y ∂coreMeasure a.N 1, f.val y = 1 := I.coeFn_toLp
  let k := fun y => rieszKernel a.N a.alpha (r • e - y)
  have D : ∀ᵐ y ∂coreMeasure a.N 1, k y * f.val y = k y := by
    filter_upwards [E] with y i
    rw [i,mul_one]
  have K' : ∀ᵐ y ∂coreMeasure a.N 1, K a e r y * f.val y = K a e r y := by
    filter_upwards [E] with y i
    rw [i,mul_one]
  have J : Integrable (fun y => k y * f.val y) (coreMeasure a.N 1) :=
    (Spectral079.Chart.Vrow ha _).congr (EventuallyEq.symm D)
  obtain ⟨L,Q⟩ := mean_row (α:=a.alpha) (z:=r • e) ha.1 f J
  refine ⟨L.congr K',?_⟩
  rw [← integral_congr_ae K']
  apply Q.trans
  unfold Spectral079.Chart.V
  simp only [ContinuousMap.one_apply,mul_one]
  exact integral_congr_ae D

lemma positive {β : ℝ} (hc : ∀ j, 0 ≤ c j) (hr : 0 ≤ r) (hs : 0 < s) (j : ℕ) :
    0 ≤ term β c (min r s) (max r s) j :=
  mul_nonneg (mul_nonneg (hc j) (Real.rpow_nonneg (hs.le.trans (le_max_right ..)) _))
    (pow_nonneg (div_nonneg (le_min hr hs.le) (hs.le.trans (le_max_right ..))) _)

lemma below (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1) (hr : 0 ≤ r) :
    ∀ᵐ y ∂coreMeasure a.N 1,
      Below (fun i => cut (beta a) c i r ‖y‖) (K a e r y) := by
  filter_upwards [norm_ne ha.1 1 0,norm_ne ha.1 1 r] with y j k
  have hy := lt_of_le_of_ne (norm_nonneg y) (Ne.symm j)
  have S := h.sums e he r hr y hy k
  have p := positive (β:=beta a) h.nn hr hy
  refine ⟨fun i => ⟨Finset.sum_nonneg (s:=Finset.range (i+1)) (fun j _ => p j), ?_⟩,?_⟩
  · rw [← S.tsum_eq]
    exact S.summable.sum_le_tsum (Finset.range (i+1)) (fun j _ => p j)
  exact S.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

variable {N : ℕ}

def major (β : ℝ) (c : ℕ → ℝ) (m : ℕ) (x : Space N) :=
  (∑ j ∈ Finset.range (m+1), c j) * (‖x‖/2)^(-(2*β))

lemma major_int (ha : a.IsAdmissible) (c : ℕ → ℝ) (m : ℕ) :
    Integrable (major (beta a) c m) (coreMeasure a.N 1) := by
  have hd : 1 ≤ Module.finrank ℝ (Space a.N) := by simpa [Space] using ha.1
  have hi : (a.N:ℝ) - a.alpha < (Module.finrank ℝ (Space a.N) : ℝ) := by
    simpa [Space] using (sub_lt_self (a.N:ℝ) ha.alpha_pos)
  have h : Integrable (fun x : Space a.N => ‖x‖^(-(2*beta a))) (coreMeasure a.N 1) := by
    apply integrableOn_ball_of_norm_le_rpow hd hi (C:=1) ?_
      ((measurable_norm.pow_const _).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),power,neg_sub,one_mul]
  unfold major
  simp_rw [Real.div_rpow (norm_nonneg _) (show (0:ℝ) ≤ 2 by norm_num)]
  exact (h.div_const _).const_mul _

lemma bound {x : Space N} {t : ℝ} (b : 0 < β) (hc : ∀ i, 0 ≤ c i) (m : ℕ)
    (hr : 0 ≤ r) (hx : 0 < ‖x‖) (ht : ‖x‖/2 ≤ t) :
    ‖cut β c m r t‖ ≤ major β c m x := by
  have p := (half_pos hx).trans_le ht
  have q := p.trans_le (le_max_right r t)
  have k : 0 ≤ min r t / max r t := div_nonneg (le_min hr p.le) q.le
  have v : min r t / max r t ≤ 1 :=
    (div_le_one q).mpr ((min_le_right _ _).trans (le_max_right ..))
  unfold cut Mesh.trunc major
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _ => positive hc hr p i)),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_of_le_one_right (mul_nonneg (hc _) (Real.rpow_nonneg q.le _))
    (pow_le_one₀ k v)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hx) (ht.trans (le_max_right ..)) (neg_nonpos.mpr (by positivity))) (hc _))

lemma cut_meas (β : ℝ) (c : ℕ → ℝ) (m : ℕ) (r : ℝ) {p : ℝ → ℝ} (h : Measurable p) :
    Measurable (fun x : Space N => cut β c m r (p ‖x‖)) := by
  unfold cut Mesh.trunc term
  fun_prop

lemma cut_lim (β : ℝ) (c : ℕ → ℝ) (m : ℕ) {X : Type*} {u : Filter X}
    {f g : X → ℝ} (hf : Tendsto f u (𝓝 r)) (hg : Tendsto g u (𝓝 s)) (hs : 0 < s) :
    Tendsto (fun i => cut β c m (f i) (g i)) u (𝓝 (cut β c m r s)) := by
  have H := hf.max hg
  have q := (hs.trans_le (le_max_right r s)).ne'
  unfold cut Mesh.trunc term
  apply tendsto_finsetSum
  intro j _
  exact
    ((H.rpow_const (Or.inl q)).const_mul (c j)).mul (((hf.min hg).div H q).pow _)

lemma cut_int (ha : a.IsAdmissible) (h : Channels a c) (m : ℕ) (hr : 0 ≤ r) :
    Integrable (fun y => cut (beta a) c m r ‖y‖) (coreMeasure a.N 1) := by
  apply (major_int ha c m).mono'
    (cut_meas _ _ _ _ measurable_id).aestronglyMeasurable
  filter_upwards [norm_ne ha.1 1 0] with x h'
  exact bound (bp ha) h.nn m hr (lt_of_le_of_ne (norm_nonneg x) h'.symm) (half_le_self (norm_nonneg x))

def row (a : Parameters) (c : ℕ → ℝ) (m : ℕ) (r : Segment) :=
  ∫ y, cut (beta a) c m r ‖y‖ ∂coreMeasure a.N 1

lemma row_cont (ha : a.IsAdmissible) (h : Channels a c) (m : ℕ) : Continuous (row a c m) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  refine tendsto_integral_filter_of_dominated_convergence (major (beta a) c m)
    (Eventually.of_forall fun i => (cut_int ha h m i.property.1).aestronglyMeasurable) ?_
    (major_int ha c m) ?_
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [norm_ne ha.1 1 0] with x hx
    exact bound (bp ha) h.nn m i.property.1 (lt_of_le_of_ne (norm_nonneg x) hx.symm)
      (half_le_self (norm_nonneg x))
  filter_upwards [norm_ne ha.1 1 0] with x hx
  exact cut_lim _ _ _ (continuous_subtype_val.tendsto r) tendsto_const_nhds
    (lt_of_le_of_ne (norm_nonneg x) hx.symm)

lemma row_mono (ha : a.IsAdmissible) (h : Channels a c) : Monotone (row a c) := by
  intro i j p r
  apply integral_mono_ae (cut_int ha h i r.property.1) (cut_int ha h j r.property.1)
  filter_upwards [norm_ne ha.1 1 0] with x hx
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ p))
  exact fun k _ _ => positive h.nn r.property.1 (lt_of_le_of_ne (norm_nonneg x) hx.symm) k

lemma dini (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1) :
    TendstoUniformly (row a c)
      (fun r : Segment => Spectral079.Chart.V a 1 ((r:ℝ) • e)) atTop := by
  apply Monotone.tendstoUniformly_of_forall_tendsto (row_cont ha h) (row_mono ha h)
    ((Spectral079.Chart.Vcont ha 1).comp_continuous (Spectral079.Chart.ray_cont e)
      (Spectral079.Chart.ray_closed he))
  intro r
  obtain ⟨I,J⟩ := mean_integral ha e r
  rw [Function.comp_apply,Spectral079.Chart.ray,← J]
  exact (integrate_below (fun i => cut_int ha h i r.property.1) I (below ha h he r.property.1)).2

lemma trunc_error (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in atTop, ∀ r : Segment,
      (∫ y, |K a e r y - cut (beta a) c m r ‖y‖| ∂coreMeasure a.N 1) < ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp (dini ha h he) ε pos] with m H r
  obtain ⟨I,J⟩ := mean_integral ha e r
  have D := H r
  rw [Real.dist_eq,← J] at D
  rw [row,← integral_sub I (cut_int ha h m r.property.1)] at D
  refine lt_of_le_of_lt ?_ D
  apply le_trans _ (le_abs_self _)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [below ha h he r.property.1] with y i
  exact abs_of_nonneg (sub_nonneg.mpr (i.1 m).2)

def Fits (δ : ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ ∀ t ∈ Icc (0:ℝ) 1, t/2 ≤ p t ∧ dist (p t) t ≤ δ

lemma sampled_int (ha : a.IsAdmissible) (h : Channels a c)
    {δ : ℝ} {p : ℝ → ℝ} (fit : Fits δ p) (m : ℕ) (hr : 0 ≤ r) :
    Integrable (fun y => cut (beta a) c m r (p ‖y‖)) (coreMeasure a.N 1) := by
  refine (major_int ha c m).mono' (cut_meas _ _ _ _ fit.1).aestronglyMeasurable ?_
  filter_upwards [norm_ne ha.1 1 0,ae_restrict_mem measurableSet_ball] with y i j
  exact bound (bp ha) h.nn m hr (lt_of_le_of_ne (norm_nonneg _) i.symm)
    (fit.2 _ ⟨norm_nonneg _,(mem_ball_zero_iff.mp j).le⟩).1

lemma close_seq {x : ℝ} {f g d : ℕ → ℝ} (h : Tendsto f atTop (𝓝 x))
    (D : Tendsto d atTop (𝓝 0)) (L : ∀ i, dist (g i) (f i) ≤ d i) :
    Tendsto g atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have H := (tendsto_iff_dist_tendsto_zero.mp h)
  have A := D.add H
  rw [add_zero] at A
  exact squeeze_zero (fun _ => dist_nonneg) (fun i =>
    (dist_triangle _ _ _).trans (add_le_add_left (L i) _)) A

lemma sampled_tends (ha : a.IsAdmissible) (h : Channels a c) (m : ℕ)
    {p : ℕ → ℝ → ℝ} {d r t : ℕ → ℝ} {x : ℝ}
    (fit : ∀ i, Fits (d i) (p i)) (D : Tendsto d atTop (𝓝 0))
    (R : Tendsto r atTop (𝓝 x)) (T : Tendsto t atTop (𝓝 x))
    (br : ∀ i, 0 ≤ r i) (bt : ∀ i, 0 ≤ t i) :
    Tendsto (fun i => ∫ y, |cut (beta a) c m (t i) (p i ‖y‖) -
        cut (beta a) c m (r i) ‖y‖| ∂coreMeasure a.N 1) atTop (𝓝 0) := by
  let w : Space a.N → ℝ := major (beta a) c m
  have W : Integrable w (coreMeasure a.N 1) := major_int ha c m
  rw [← integral_zero (μ:=coreMeasure a.N 1) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun y => w y + w y)
    (fun i => ((sampled_int ha h (fit i) m (bt i)).sub
      (cut_int ha h m (br i))).abs.aestronglyMeasurable) (W.add W) ?_ ?_
  · intro i
    filter_upwards [norm_ne ha.1 1 0,ae_restrict_mem measurableSet_ball] with y j k
    have Y := lt_of_le_of_ne (norm_nonneg y) j.symm
    have p' := ((fit i).2 _ ⟨Y.le,(mem_ball_zero_iff.mp k).le⟩).1
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (bound (bp ha) h.nn m (bt i) Y p')
      (bound (bp ha) h.nn m (br i) Y (half_le_self Y.le)))
  filter_upwards [norm_ne ha.1 1 0,ae_restrict_mem measurableSet_ball] with y j k
  have Y := lt_of_le_of_ne (norm_nonneg y) j.symm
  have P : Tendsto (fun i => p i ‖y‖) atTop (𝓝 ‖y‖) :=
    close_seq tendsto_const_nhds D (fun i => ((fit i).2 _ ⟨Y.le,(mem_ball_zero_iff.mp k).le⟩).2)
  simpa only [sub_self,abs_zero] using
    ((cut_lim (beta a) c m T P Y).sub (cut_lim (beta a) c m R tendsto_const_nhds Y)).abs

lemma sampled_error (ha : a.IsAdmissible) (h : Channels a c) (m : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℝ → ℝ), Fits δ p →
      ∀ r : Segment, ∀ t : ℝ, 0 ≤ t → dist t (r:ℝ) ≤ δ →
        (∫ y, |cut (beta a) c m t (p ‖y‖) - cut (beta a) c m r ‖y‖| ∂coreMeasure a.N 1) < ε := by
  by_contra! H
  choose p P r t T B Q using fun i => H _ (Mesh.step_pos i)
  obtain ⟨x,_,σ,S,R⟩ := isCompact_univ.tendsto_subseq (x:=r) (fun _ => mem_univ _)
  have R' : Tendsto (fun i => (r (σ i) : ℝ)) atTop (𝓝 (x:ℝ)) :=
    (continuous_subtype_val.tendsto x).comp R
  have D := Mesh.step_zero.comp S.tendsto_atTop
  have T' := close_seq (g:=t ∘ σ) R' D (fun i => B (σ i))
  have L := sampled_tends ha h m (p:=p ∘ σ) (fun i => P (σ i)) D R' T'
    (fun i => (r (σ i)).property.1) (fun i => T (σ i))
  obtain ⟨i,l⟩ := (L.eventually (gt_mem_nhds pos)).exists
  exact (Q (σ i)).not_gt l

theorem uniform (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℝ → ℝ), Fits δ p →
      ∀ r : Segment, ∀ t : ℝ, 0 ≤ t → dist t (r:ℝ) ≤ δ →
      (∫ y, |K a e r y - cut (beta a) c m t (p ‖y‖)| ∂coreMeasure a.N 1) < ε := by
  filter_upwards [trunc_error ha h he (half_pos pos)] with m J
  obtain ⟨δ,d,G⟩ := sampled_error ha h m (half_pos pos)
  refine ⟨δ,d,fun p H r t T L => ?_⟩
  have A := (mean_integral ha e r).1
  have B := cut_int ha h m r.property.1
  have C := sampled_int ha h H m T
  have I := (A.sub B).abs
  have Z := (C.sub B).abs
  have b := add_lt_add (J r) (G p H r t T L)
  rw [add_halves] at b
  apply lt_of_le_of_lt _ b
  simp only [Pi.sub_apply] at I Z
  rw [← integral_add I Z]
  apply integral_mono_ae (A.sub C).abs (I.add Z)
  filter_upwards with y
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [abs_sub_comm (cut (beta a) c m t (p ‖y‖))]
  exact abs_sub_le _ _ _

namespace Geo

open Spectral079.Gal.Mesh

variable {d : ℝ} {m i : ℕ}

lemma stop (d : ℝ) (m : ℕ) (t : ℝ) : ∃ i : ℕ, t ≤ rad 1 d m i ∨ m ≤ i := ⟨m,Or.inr le_rfl⟩

noncomputable def index (d : ℝ) (m : ℕ) (t : ℝ) := Nat.find (stop d m t)
def sample (d : ℝ) (m : ℕ) (t : ℝ) := rad 1 d m (index d m t)

lemma cap (d : ℝ) (m : ℕ) (t : ℝ) : index d m t ≤ m :=
  Nat.find_min' (stop d m t) (Or.inr le_rfl)

lemma sorted (d : ℝ) (m : ℕ) : Monotone (index d m) := by
  intro x y h
  apply Nat.find_min' (stop d m x)
  exact (Nat.find_spec (stop d m y)).imp_left h.trans

lemma sample_meas (p : 0 < d) (m : ℕ) : Measurable (sample d m) :=
  ((increasing one_pos p m).monotone.comp (sorted d m)).measurable

lemma bounds (p : 0 < d) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    0 < sample d m t ∧ sample d m t < 1 ∧
    t ≤ sample d m t * Real.exp d ∧ sample d m t ≤ rad 1 d m 0 + t * Real.exp d := by
  let i := index d m t
  have I : i ≤ m := cap d m t
  have E : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr p.le
  have M := increasing one_pos p m
  have B : rad 1 d m i < 1 := (M (Nat.lt_succ_of_le I)).trans_eq (last ..)
  have H : 0 < rad 1 d m i := pos one_pos ..
  refine ⟨H,B,?_,?_⟩
  · change t ≤ rad 1 d m i * Real.exp d
    rcases (show t ≤ rad 1 d m i ∨ m ≤ i from Nat.find_spec (stop d m t)) with L|L
    · exact L.trans (le_mul_of_one_le_right H.le E)
    rw [← succ,le_antisymm I L,last]
    exact h.2
  change rad 1 d m i ≤ _
  by_cases hi : i = 0
  · rw [hi]
    exact le_add_of_nonneg_right (mul_nonneg h.1 (Real.exp_pos d).le)
  have y : ¬ (t ≤ rad 1 d m (i-1) ∨ m ≤ i-1) :=
    Nat.find_min (stop d m t) (show i-1 < i by omega)
  have L : rad 1 d m (i-1) ≤ t := (lt_of_not_ge fun b => y (.inl b)).le
  apply le_add_of_nonneg_of_le (pos one_pos ..).le
  have A := mul_le_mul_of_nonneg_right L (Real.exp_pos d).le
  rw [← succ,show i - 1 + 1 = i by omega] at A
  exact A

lemma fits {δ : ℝ} (p : 0 < d) (D : Real.exp d ≤ 2)
    (L : rad 1 d m 0 + (Real.exp d - 1) ≤ δ) : Fits δ (sample d m) := by
  refine ⟨sample_meas p _,fun t h => ?_⟩
  obtain ⟨A,B,C,E⟩ := bounds (m:=m) p h
  have F := sub_nonneg.mpr (Real.one_le_exp_iff.mpr p.le)
  refine ⟨(div_le_iff₀ two_pos).mpr (C.trans (mul_le_mul_of_nonneg_left D A.le)),?_⟩
  rw [Real.dist_eq,abs_le]
  constructor
  · have j := mul_le_of_le_one_left F B.le
    linarith [pos one_pos d m 0]
  have j := mul_le_of_le_one_left F h.2
  linarith

lemma eventually_fits {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n in atTop, Fits δ (sample (step n) (size n)) := by
  have E : Tendsto (fun i => Real.exp (step i)) atTop (𝓝 1) :=
    by simpa only [Real.exp_zero] using step_zero.rexp
  have D := (first_zero 1).add (E.sub_const 1)
  rw [sub_self,add_zero] at D
  filter_upwards [E.eventually (gt_mem_nhds one_lt_two),D.eventually (gt_mem_nhds h)]
    with i v w
  exact fits (step_pos i) (le_of_lt v) (le_of_lt w)

theorem uniform_rows (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop,
      let p := sample (step n) (size n)
      (∀ r : Segment, (∫ y, |K a e r y - cut (beta a) c M (p r) (p ‖y‖)|
        ∂coreMeasure a.N 1) < ε) ∧
      (∀ r : Segment, (∫ y, |K a e r y - cut (beta a) c M r (p ‖y‖)|
        ∂coreMeasure a.N 1) < ε) := by
  filter_upwards [uniform ha h he pos] with M H
  obtain ⟨δ,d,J⟩ := H
  filter_upwards [eventually_fits d] with n p
  exact ⟨fun r => J _ p r _ (le_trans (div_nonneg r.property.1 two_pos.le) (p.2 _ r.property).1)
    (p.2 _ r.property).2, fun r => J _ p r _ r.property.1 (by rw [dist_self]; exact d.le)⟩

def coefficient (β d : ℝ) (m : ℕ) (c : ℕ → ℝ) (j : ℕ) :=
  c j * Real.exp (2*β*d*((m:ℝ)+1))

lemma channel_le (d β : ℝ) (c : ℕ → ℝ) (m i k j : ℕ) (h : i ≤ k) :
    (q β d 0)^i * (q β d 0)^k *
      (coefficient β d m c j * (q β d j)^Nat.dist i k) =
    term β c (rad 1 d m i) (rad 1 d m k) j := by
  have hr : rad 1 d m i / rad 1 d m k = Real.exp (d * ((i:ℝ)-(k:ℝ))) := by
    rw [rad,rad,one_mul,one_mul,← Real.exp_sub]
    congr 1
    ring
  have hp (t : ℝ) (n : ℕ) : Real.exp t ^ n = Real.exp ((n:ℝ)*t) := (Real.exp_nat_mul t n).symm
  have hv (t b : ℝ) : Real.exp t ^ b = Real.exp (t*b) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [term,hr,rad,one_mul,hv,hp]
  simp only [q,coefficient,hp,Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
  push_cast
  have E (x y z t : ℝ) : Real.exp x * Real.exp y * (c j * Real.exp z * Real.exp t) =
      c j * Real.exp (x+y+z+t) := by
    rw [Real.exp_add,Real.exp_add,Real.exp_add]
    ring
  rw [E,mul_assoc (c j),← Real.exp_add]
  congr 2
  ring

lemma channel (d β : ℝ) (c : ℕ → ℝ) (m i k j : ℕ) :
    (q β d 0)^i * (q β d 0)^k *
      (coefficient β d m c j * (q β d j)^Nat.dist i k) =
    term β c (rad 1 d m (min i k)) (rad 1 d m (max i k)) j := by
  rcases le_total i k with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact channel_le d β c m i k j h
  rw [min_eq_right h,max_eq_left h,mul_comm ((q β d 0)^i),Nat.dist_comm]
  exact channel_le d β c m k i j h

lemma entry (hd : 0 < d) (β : ℝ) (c : ℕ → ℝ) (m M i k : ℕ) :
    cut β c M (rad 1 d m i) (rad 1 d m k) =
    (q β d 0)^i * (q β d 0)^k *
      ∑ j ∈ Finset.range (M+1), coefficient β d m c j * (q β d j)^Nat.dist i k := by
  have H := (increasing one_pos hd m).monotone
  unfold cut Mesh.trunc
  rw [← H.map_min,← H.map_max,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (channel d β c m i k j).symm

end Geo
end Rows
end

noncomputable section

open Filter Set Metric Topology MeasureTheory TfcTf000
open Spectral079 (coreMeasure)
open Spectral079.Gal.Mesh (rad step step_pos size increasing last)
open Spectral079.Chart (Segment coord coord_cont)
namespace Rows.Geo

variable {d : ℝ} {m N : ℕ}

lemma radius_lt (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) : rad 1 d m i.val < 1 :=
  ((increasing one_pos hd m) i.isLt).trans_eq (last ..)

def node (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) : Segment :=
  ⟨rad 1 d m i.val,(Spectral079.Gal.Mesh.pos one_pos d m i.val).le,(radius_lt hd m i).le⟩

def pick (d : ℝ) (m : ℕ) (t : Segment) : Fin (m+1) :=
  ⟨index d m t,Nat.lt_succ_of_le (cap d m t)⟩

theorem node_pos (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) : 0 < (node hd m i : ℝ) :=
  Spectral079.Gal.Mesh.pos one_pos d m i.val

theorem node_lt (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) : (node hd m i : ℝ) < 1 :=
  radius_lt hd m i

theorem strictMono_node (hd : 0 < d) (m : ℕ) : StrictMono (node hd m) :=
  fun i j h => (increasing one_pos hd m) (show i.val < j.val from h)

theorem mono_pick (d : ℝ) (m : ℕ) : Monotone (pick d m) :=
  fun _ _ h => sorted d m (show (_:ℝ) ≤ _ from h)

theorem measurable_pick (d : ℝ) (m : ℕ) : Measurable (pick d m) :=
  (mono_pick d m).measurable

theorem pick_iff (d : ℝ) (m : ℕ) (i : Fin (m+1)) (t : Segment) :
    pick d m t = i ↔
      ((t:ℝ) ≤ rad 1 d m i.val ∨ i.val = m) ∧ ∀ j < i.val, rad 1 d m j < (t:ℝ) := by
  constructor
  · intro H
    subst i
    refine ⟨(Nat.find_spec (stop d m t)).imp_right (fun h => le_antisymm (cap d m _) h),?_⟩
    exact fun j l => lt_of_not_ge (fun g => Nat.find_min (stop d m t) l (.inl g))
  rintro ⟨b,h⟩
  apply Fin.ext
  have A := i.isLt
  refine le_antisymm (Nat.find_min' (stop d m t) (b.imp_right (fun u => u.ge))) ?_
  by_contra! l
  rcases (show (t:ℝ) ≤ rad 1 d m (pick d m t).val ∨ m ≤ (pick d m t).val
    from Nat.find_spec (stop d m t)) with g|g
  · exact (h _ l).not_ge g
  omega

theorem pick_node (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) : pick d m (node hd m i) = i :=
  (pick_iff d m i _).mpr ⟨Or.inl le_rfl,fun _ l => increasing one_pos hd m l⟩

theorem interval (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ t : Segment, (t:ℝ) ∈ Ioo u v → pick d m t = i := by
  let b := if i.val = 0 then 0 else rad 1 d m (i.val-1)
  have h : 0 ≤ b ∧ b < (node hd m i : ℝ) := by
    unfold b
    split
    · exact ⟨le_rfl,node_pos hd m i⟩
    · exact ⟨(Spectral079.Gal.Mesh.pos one_pos ..).le,
        increasing one_pos hd m (show i.val-1 < i.val by omega)⟩
  obtain ⟨u,b',v⟩ := exists_between h.2
  refine ⟨u,_,h.1.trans_lt b',v,node_lt hd m i,fun t h' => (pick_iff d m i t).mpr ?_⟩
  refine ⟨Or.inl h'.2.le,fun j l => ?_⟩
  have w : rad 1 d m j ≤ b := by
    unfold b
    rw [ite_eq_right (show i.val ≠ 0 by omega)]
    exact (increasing one_pos hd m).monotone (by omega)
  exact (w.trans_lt b').trans h'.1

def weight (N : ℕ) {m : ℕ} (p : Segment → Fin (m+1)) (i : Fin (m+1)) :=
  (coreMeasure N 1).real {x | p (coord x) = i}

lemma weight_positive (hn : 1 ≤ N) {p : Segment → Fin (m+1)} (i : Fin (m+1))
    (I : ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧
      ∀ t : Segment, (t:ℝ) ∈ Ioo u v → p t = i) :
    0 < weight N p i := by
  obtain ⟨u,v,h,j,k,B⟩ := I
  let : NeZero N := ⟨by omega⟩
  let A := {x : Space N | ‖x‖ ∈ Ioo u v}
  have U : IsOpen A := isOpen_Ioo.preimage continuous_norm
  obtain ⟨r,x,y⟩ := exists_between j
  obtain ⟨z,E⟩ := exists_norm_eq (Space N) (h.trans x).le
  have O : A.Nonempty := ⟨z,by change ‖z‖ ∈ Ioo _ _; rw [E]; exact ⟨x,y⟩⟩
  have Q : 0 < (coreMeasure N 1) A := by
    have C : A ⊆ ball (0:Space N) 1 :=
      fun _ b => mem_ball_zero_iff.mpr (b.2.trans k)
    rw [coreMeasure,Measure.restrict_apply U.measurableSet,inter_eq_self_of_subset_left C]
    exact U.measure_pos volume O
  have L : A ⊆ {x : Space N | p (coord x) = i} := by
    intro z l
    apply B
    change min ‖z‖ 1 ∈ Ioo _ _
    rw [min_eq_left (l.2.trans k).le]
    exact l
  exact ENNReal.toReal_pos (Q.trans_le (measure_mono L)).ne' (measure_ne_top _ _)

theorem weight_pos (hn : 1 ≤ N) (hd : 0 < d) (m : ℕ) (i : Fin (m+1)) :
    0 < weight N (pick d m) i := weight_positive hn i (interval hd m i)

lemma rep (hd : 0 < d) (m : ℕ) (t : Segment) :
    (node hd m (pick d m t) : ℝ) = sample d m t := rfl

lemma rep_ae (N : ℕ) (hd : 0 < d) (m : ℕ) :
    ∀ᵐ y ∂coreMeasure N 1,
      (node hd m (pick d m (coord y)) : ℝ) = sample d m ‖y‖ := by
  filter_upwards [ae_restrict_mem measurableSet_ball] with y i
  rw [rep,coord]
  exact congrArg (sample d m) (min_eq_left (mem_ball_zero_iff.mp i).le)

theorem geometric_rows {a : Parameters} {c : ℕ → ℝ} {e : Space a.N}
    (ha : a.IsAdmissible) (h : Channels a c) (he : ‖e‖ = 1)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop,
      let r := node (step_pos n) (size n)
      let p := pick (step n) (size n)
      (∀ t : Segment, (∫ y, |K a e t y - cut (beta a) c M (r (p t)) (r (p (coord y)))|
        ∂coreMeasure a.N 1) < ε) ∧
      (∀ t : Segment, (∫ y, |K a e t y - cut (beta a) c M t (r (p (coord y)))|
        ∂coreMeasure a.N 1) < ε) := by
  filter_upwards [uniform_rows ha h he pos] with M H
  filter_upwards [H] with n J
  constructor
  · intro t
    refine lt_of_eq_of_lt ?_ (J.1 t)
    apply integral_congr_ae
    filter_upwards [rep_ae a.N (step_pos n) (size n)] with y v
    rw [v,rep]
  intro t
  refine lt_of_eq_of_lt ?_ (J.2 t)
  apply integral_congr_ae
  filter_upwards [rep_ae a.N (step_pos n) (size n)] with y v
  rw [v]

theorem sample_fine {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : Segment,
      dist (node (step_pos n) (size n) (pick (step n) (size n) t)) t ≤ δ := by
  filter_upwards [eventually_fits h] with n K t
  exact (K.2 _ t.property).2

end Rows.Geo
end

noncomputable section
open Spectral079 Spectral079.Chart TF079Planar ContactShell Filter Topology Finset
namespace Contact.Raw

variable {d k : ℕ}
def row (q a : Vals k) (D x : Fin d → ℝ) (i : Fin d) :=
  D i * x i - ∑ j, coef q a i.castSucc j.castSucc * x j

def matrix (q a : Vals k) (D : Fin d → ℝ) : Form (Fin d → ℝ) where
  toFun x := column (row q a D x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change block q a D (x+y) z = block q a D x z + block q a D y z
    simp only [block, Pi.add_apply,mul_add,sum_add_distrib]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intros; ring
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change block q a D (c • x) z = c * block q a D x z
    simp only [block,Pi.smul_apply,smul_eq_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc c, mul_sub, mul_sum]
    congr 2
    · ring
    · apply sum_congr rfl; intros;ring

lemma symmetric (q a : Vals k) (D x y : Fin d → ℝ) :
    matrix q a D x y = matrix q a D y x := by
  change block q a D x y = block q a D y x
  simp only [block,sub_mul,sum_sub_distrib,sum_mul]
  congr 1
  · apply sum_congr rfl; intros;ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [coef_symm]
    ring

lemma col_eq (x y : Fin d → ℝ) (h : ∀ z, column x z = column y z) : x = y := by
  ext i
  simpa [column,Pi.single_apply] using h (Pi.single i 1)

structure Model (D : E) (δ : ℝ) where
  d : ℕ
  k : ℕ
  q : Vals k
  a : Vals k
  hq : ∀ j, 0 ≤ q j
  hp : 0 < q 0
  hl : ∀ j, q j < 1
  hs : ∀ j, j ≠ 0 → q j < q 0
  ha : ∀ j, 0 ≤ a j
  h0 : 0 < a 0
  r : Fin d → Segment
  inc : StrictMono r
  nonempty : Nonempty (Fin d)
  w : Fin d → ℝ
  pos : ∀ i, 0 < w i
  H : (Fin d → ℝ) → E
  interior : ∀ z i, H z (r i) = ∑ j, coef q a i.castSucc j.castSucc * w j * z j
  edge : ∀ z, H z 1 = ∑ i : Fin d, coef q a i.castSucc (Fin.last d) * w i * z i
  plane : ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ z, φ z = 0 →
    0 ≤ ∑ i, w i * z i * ((D (r i)+2*δ)*z i-H z (r i))

namespace Model
variable {D h : E} {m δ C K : ℝ} (b : Model D δ)
def diag (i : Fin b.d) := (D (b.r i)+2*δ)/b.w i
def B := matrix b.q b.a b.diag
def R (z : Fin b.d → ℝ) (j : Fin b.d) := (D (b.r j)+2*δ)*z j - b.H z (b.r j)
def mass (z : Fin b.d → ℝ) : Fin b.d → ℝ := fun i => b.w i * z i
def toD : (Fin b.d → ℝ) →ₗ[ℝ] (Fin b.d → ℝ) where
  toFun x i := x i / b.w i
  map_add' x y := by ext i;simp [add_div]
  map_smul' c x := by ext i;simp [mul_div_assoc]

lemma back (x : Fin b.d → ℝ) : b.mass (b.toD x) = x := by
  ext i
  exact mul_div_cancel₀ (x i) (b.pos i).ne'

lemma calc_row (z x : Fin b.d → ℝ) : b.B (b.mass z) x = column (b.R z) x := by
  change column (row b.q b.a b.diag (b.mass z)) x = _
  have h : row b.q b.a b.diag (b.mass z) = b.R z := by
    ext i
    simp only [row,mass,diag,R,b.interior,←mul_assoc,div_mul_cancel₀ _ (b.pos i).ne']
  rw [h]

lemma calc_edge (z : Fin b.d → ℝ) : face b.q b.a (b.mass z) = b.H z 1 := by
  simp only [b.edge,face,mass,mul_assoc]

lemma applyB (z : Fin b.d → ℝ) :
    b.B (b.mass z) (b.mass z) = ∑ i, b.w i * z i * b.R z i := by
  rw [b.calc_row]
  change (∑ i,b.R z i*b.mass z i) = _
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

def Bound (C K : ℝ) : Prop := (∀ z, ‖z‖ ≤ C*‖b.R z‖) ∧ (∀ z, |b.H z 1| ≤ K*‖z‖)

theorem indexed (hz : ∃ z, ∀ i, 0 < z i ∧ b.R z i < 0) : IndexOne b.B := by
  obtain ⟨φ,p⟩ := b.plane
  have hn (x) (hx : (φ.comp b.toD) x = 0) : 0 ≤ b.B x x := by
    have q := b.applyB (b.toD x)
    rw [back] at q
    rw [q]
    exact p _ hx
  obtain ⟨z,neg⟩ := hz
  apply (RankOne.tangent (symmetric _ _ _) hn _).1
  refine ⟨b.mass z,?_⟩
  change b.B (b.mass z) (b.mass z) < 0
  rw [b.applyB]
  let _ := b.nonempty
  exact sum_neg (fun i _ => mul_neg_of_pos_of_neg (mul_pos (b.pos i) (neg i).1) (neg i).2)
    univ_nonempty

lemma nonsing (st : b.Bound C K) (x : Fin b.d → ℝ) (n : Null b.B x) : x = 0 := by
  have hz : b.R (b.toD x) = 0 := by
    apply col_eq
    intro y
    rw [← b.calc_row,back,n]
    simp [column]
  have e := st.1 (b.toD x)
  rw [hz,norm_zero,mul_zero] at e
  have t := norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
  have q := (b.back x).symm
  rw [t] at q
  exact q.trans (by ext i; simp [mass])

theorem stability (hk : 0 ≤ K) (st : b.Bound C K) (x f : Fin b.d → ℝ)
    (eq : ∀ z, b.B x z = column f z) : |face b.q b.a x| ≤ K*C*‖f‖ := by
  have e : b.R (b.toD x) = f := by
    apply col_eq
    intro y
    rw [← b.calc_row,back,eq]
  have q := st.1 (b.toD x)
  rw [e] at q
  have a := b.calc_edge (b.toD x)
  rw [back] at a
  rw [a,mul_assoc]
  exact (st.2 _).trans (mul_le_mul_of_nonneg_left q hk)

def grid (hm : m < 1) (hf : ∀ r, 1 ≤ h r) (ha : StrictAnti h)
    (hz : ∃ z, ∀ i, 0 < z i ∧ b.R z i < 0) (st : b.Bound C K) : ContactShell.Grid :=
  let w := grid_weights hm (ha.comp_strictMono b.inc) (fun i => hf (b.r i))
  let e := solveForm b.B (b.nonsing st) (column (fun i => coef b.q b.a i.castSucc (Fin.last b.d)))
  ⟨b.d,b.k,b.q,b.a,b.diag,e.choose,fun i => (h (b.r i))^(m-1),b.B,b.hq,b.hp,b.hl,b.hs,
    b.ha,b.h0,b.indexed hz,b.nonsing st,fun _ _ => rfl,symmetric _ _ _,e.choose_spec,w.1,w.2.1,w.2.2⟩
end Model
end Contact.Raw
end

noncomputable section
open Spectral079 Spectral079.Chart TF079Planar ContactShell Filter Topology Finset
namespace Contact.Raw
variable {D h : E} {m n A K : ℝ} {T : E →L[ℝ] E} {δ : ℕ → ℝ}

lemma diff_neg (hm : 0 < m) (hl : m < 1) (hn : 1 < n) (hu : n ≤ 2)
    {x : ℝ} (hx : 0 < x) : jet m n x - law m n x < 0 := by
  rw [jet,law,← sub_div]
  apply div_neg_of_neg_of_pos _ (sub_pos.mpr (hl.trans hn))
  convert add_neg_of_neg_of_nonpos
    (mul_neg_of_neg_of_pos (sub_neg.mpr (hl.trans one_lt_two))
      (mul_pos (mul_pos hm (sub_pos.mpr hn)) hx))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
      (mul_pos (mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hl))
        (Real.rpow_pos_of_pos hx (expo m n))).le) using 1
  ring

def Tests (T : E →L[ℝ] E) (D : E) (b : ∀ i, Model D (δ i)) : Prop :=
  ∀ v : E, Tendsto (fun i => ‖(b i).R (fun j => v ((b i).r j)) -
    (fun j => (D*v-T v) ((b i).r j))‖) atTop (𝓝 0) ∧
    Tendsto (fun i => (b i).H (fun j => v ((b i).r j)) 1) atTop (𝓝 (T v 1))

theorem negative (b : ∀ i, Model D (δ i)) (tests : Tests T D b)
    (hf : ∀ r, 1 ≤ h r) (ht : ∀ r, (D*h-T h) r < 0) :
    ∀ᶠ i in atTop, ∃ z, ∀ j, 0 < z j ∧ (b i).R z j < 0 := by
  obtain ⟨r,_,l⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (D*h-T h).continuous.continuousOn
  filter_upwards [(tests h).1.eventually (gt_mem_nhds (neg_pos.mpr (ht r)))] with i hi
  let z : Fin (b i).d → ℝ := fun j => h ((b i).r j)
  refine ⟨z,fun j => ⟨zero_lt_one.trans_le (hf _),?_⟩⟩
  have q := norm_le_pi_norm ((b i).R z - (fun j => (D*h-T h) ((b i).r j))) j
  rw [Real.norm_eq_abs,Pi.sub_apply] at q
  have a := (le_abs_self _).trans_lt (q.trans_lt hi)
  have u : (D*h-T h) ((b i).r j) ≤ (D*h-T h) r := l (Set.mem_univ _)
  linarith only [a,u]

theorem result (b : ∀ i, Model D (δ i)) (tests : Tests T D b) (hk : 0 ≤ K)
    (st : ∀ᶠ i in atTop, (b i).Bound A K)
    (hl : m < 1) (hf : ∀ r, 1 ≤ h r) (ha : StrictAnti h)
    (ht : ∀ r, (D*h-T h) r < 0) : Approximation T D h m := by
  obtain ⟨o,hb⟩ := eventually_atTop.1 (st.and (negative b tests hf ht))
  let g (i : ℕ) := (b (i+o)).grid hl hf ha (hb (i+o) (Nat.le_add_left ..)).2
    (hb (i+o) (Nat.le_add_left ..)).1
  refine ⟨g,fun i => (b (i+o)).r,K*A,?_,fun _ _ => rfl,?_⟩
  · exact Eventually.of_forall fun i => (b (i+o)).stability hk (hb _ (Nat.le_add_left ..)).1
  intro v
  let z (i : ℕ) := fun j => v ((b (i+o)).r j)
  let y (i : ℕ) := (b (i+o)).mass (z i)
  let e (i : ℕ) := (fun j => (D*v-T v) ((b (i+o)).r j)) - (b (i+o)).R (z i)
  refine ⟨y,e,Eventually.of_forall fun i x => ?_,?_,?_⟩
  · change (b (i+o)).B ((b (i+o)).mass (z i)) x =
      column ((fun j => (D*v-T v) ((b (i+o)).r j)) - e i) x
    unfold e
    rw [sub_sub_cancel]
    exact (b (i+o)).calc_row (z i) x
  · apply ((tests v).1.comp (tendsto_add_atTop_nat o)).congr
    intro i
    exact norm_sub_rev _ _
  · apply ((tests v).2.comp (tendsto_add_atTop_nat o)).congr
    intro i
    exact ((b (i+o)).calc_edge (z i)).symm

end Contact.Raw
end

theorem Conjectures.Tfc.NightInitial : (
by
  classical
  exact
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (L J K : H →L[ℝ] H), L.toLinearMap.IsSymmetric →
    (∀ x, 0 ≤ inner ℝ x (L x)) → IsCompactOperator K →
    (∀ x, J (L x) + K x = x) → (∀ x, L x = 0 → x = 0) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε * ‖x‖^2 ≤ inner ℝ x (L x)
) := by
  intro H _ _ _ L J K hs hp hc hparam hk
  exact ContactCoercive.coercive hs hp hc hparam hk

import Conjectures.Tfc.Tf046SmoothTests.Centered
import Conjectures.Tfc.Tf027.AlphaZeroStrictShape

section
open MeasureTheory Set Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.OriginalSymmetry TfcTf000.RadialBoundary
noncomputable section
namespace TF046Ann

def scale {N : ℕ} (q : ℝ) (u : Profile N) :=
  ((∫ x, (u x)^2)/(∫ x, (u x)^q))^(1/(q-2))

def length {N : ℕ} (q : ℝ) (u : Profile N) :=
  ((scale q u)^2*(∫ x, (u x)^2))^(1/(N:ℝ))

def ρ {N : ℕ} (p q : ℝ) (u : Profile N) (x : Space N) :=
  (scale q u * u (length q u • x))^p

def R (N : ℕ) := ((volume (Metric.ball (0 : Space N) 1)).toReal)^(-1/(N:ℝ))

theorem norm_eq {N : ℕ} {p q a : ℝ} {u : Profile N} (hu : ∀ x, 0 < u x) (x : Space N) :
    normalizedProfile (zeroParameters N p q a) u x = scale q u * u (length q u • x) := by
  simp only [normalizedProfile, P2Mass.amplitude, dilate, inv_inv, normalizingRadius,
    normalizingAmplitude, zeroParameters, localLq, absPow, massL2, lebesgue,
    scale, length, abs_of_pos (hu _), one_div]
  rfl

theorem radius_eq (N : ℕ) : unitRadius N = R N := by
  have h := (unitVolume_pos N).le
  change (1/unitVolume N)^((N:ℝ)⁻¹) = unitVolume N^(-1/(N:ℝ))
  rw [neg_div, one_div, Real.inv_rpow h, Real.rpow_neg h, one_div]

theorem point {ι : Type*} {l : Filter ι} {N : ℕ} {f : ι → Profile N}
    (hN : 2 ≤ N) (hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N))
    (h : Tendsto (fun i => massL2 (f i - ballTrial N)) l (𝓝 0))
    {a b e : ℝ} (ha : 0 ≤ a) (hb : a < b) (he : 0 < e) :
    ∀ᶠ i in l, ∃ x, a < ‖x‖ ∧ ‖x‖ < b ∧ |f i x - ballTrial N x| < e := by
  let s := {x : Space N | a < ‖x‖ ∧ ‖x‖ < b}
  have hs : IsOpen s :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0 ≤ (a+b)/2 by linarith)
  have hn : s.Nonempty := ⟨x,by change a < ‖x‖ ∧ ‖x‖ < b; constructor <;> linarith⟩
  have hfin : volume s ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (show s ⊆ Metric.ball (0 : Space N) b from
      fun y hy => by simpa only [Metric.mem_ball,dist_zero_right] using hy.2)) measure_ball_lt_top)
  have hpos : 0 < volume.real s := ENNReal.toReal_pos (hs.measure_pos volume hn).ne' hfin
  filter_upwards [hf, h.eventually (gt_mem_nhds (show 0 < volume.real s * e^2 by positivity))]
    with i hi hi'
  by_contra! hbad
  have hInt : Integrable (fun x => |f i x - ballTrial N x|^2) volume := by
    simp only [sq_abs]
    exact (hi.sub (ballIndicator_memLp N 2 (unitRadius N))).integrable_sq
  have hbound : ∫ x, s.indicator (fun _ => e^2) x ∂volume ≤ massL2 (f i - ballTrial N) := by
    apply integral_mono ((integrableOn_const hfin).integrable_indicator hs.measurableSet) hInt
    intro y
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
      exact pow_le_pow_left₀ he.le (hbad y hy.1 hy.2) _
    · rw [indicator_of_notMem hy]
      exact sq_nonneg _
  rw [integral_indicator_const _ hs.measurableSet, smul_eq_mul] at hbound
  exact hi'.not_ge hbound

theorem annuli {ι : Type*} {l : Filter ι} {N : ℕ} {p q δ e : ℝ} {a : ι → ℝ}
    {u : ι → Profile N} (hN : 2 ≤ N) (hp : 1 < p) (hq : 2*p < q)
    (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (a i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i)))
    (hc : ∀ᶠ i in l, ∀ x y, ‖x‖ ≤ ‖y‖ → u i y ≤ u i x)
    (hup : ∀ᶠ i in l, ∀ x, 0 < u i x)
    (hδ : 0 < δ) (hd : δ < R N/4) (he : 0 < e) :
    ∀ᶠ i in l, (∀ x, ‖x‖ ≤ R N-δ → 1-e < ρ p q (u i) x) ∧
      (∀ x, R N+δ ≤ ‖x‖ → |ρ p q (u i) x| < e) := by
  let f : ι → Profile N := fun i x => normalizedProfile (zeroParameters N p q (a i)) (u i) x
  have hf : ∀ᶠ i in l, MemLp (f i) 2 (lebesgue N) := by
    filter_upwards [hu] with i hi
    exact (normalizedProfile_admissible hi.isAdmissible
      hi.isPohozaevCompetitor.1 hi.isPohozaevCompetitor.2.1).1
  have hL : Tendsto (fun i => massL2 (f i - ballTrial N)) l (𝓝 0) :=
    ground_normalized_ball_massL2_tendsto (by omega : 1 ≤ N) hp hq ha hpos hu hw
  have hp0 : 0 < p := by linarith
  obtain ⟨d,hd0,hsmall⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 p (.inr hp0.le)) e he
  obtain ⟨c,hc0,hout⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 0 p (.inr hp0.le)) e he
  filter_upwards [hu,hc,hup,
      point hN hf hL (by linarith : 0 ≤ R N-δ) (by linarith : R N-δ < R N) hd0,
      point hN hf hL (by linarith : 0 ≤ R N) (by linarith : R N < R N+δ) hc0]
    with i hi hmon hplus hinner houter
  have hs := normalizingAmplitude_pos hi.isAdmissible hi.isPohozaevCompetitor.1
    hi.isPohozaevCompetitor.2.1
  have hfpos (x : Space N) : 0 < f i x := mul_pos hs (hplus _)
  have hfmon (x y : Space N) (hxy : ‖x‖ ≤ ‖y‖) : f i y ≤ f i x := by
    have heq (r : ℝ) : ‖r • x‖ ≤ ‖r • y‖ := by
      rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (hmon _ _ (heq _)) hs.le
  have hr (x : Space N) : ρ p q (u i) x = f i x ^ p := by
    unfold ρ f
    rw [norm_eq hplus]
  constructor
  · intro x hx
    obtain ⟨y,hy,hy',hdist⟩ := hinner
    have hin : y ∈ Metric.ball (0 : Space N) (unitRadius N) := by
      simpa only [Metric.mem_ball,dist_zero_right,radius_eq] using hy'
    rw [ballTrial,ballIndicator,indicator_of_mem hin] at hdist
    have hnear := hsmall (show dist (f i y) (1:ℝ) < d by rwa [Real.dist_eq])
    rw [Real.dist_eq, Real.one_rpow] at hnear
    rw [hr]
    exact lt_of_lt_of_le (by linarith only [(abs_lt.mp hnear).1] : 1-e < f i y ^ p)
      (Real.rpow_le_rpow (hfpos y).le (hfmon x y (hx.trans hy.le)) hp0.le)
  · intro x hx
    obtain ⟨y,hy,hy',hdist⟩ := houter
    have houtside : y ∉ Metric.ball (0 : Space N) (unitRadius N) := by
      simpa only [Metric.mem_ball,dist_zero_right,radius_eq] using not_lt.mpr hy.le
    rw [ballTrial,ballIndicator,indicator_of_notMem houtside] at hdist
    have hnear := hout (show dist (f i y) (0:ℝ) < c by rwa [Real.dist_eq])
    rw [Real.dist_eq, Real.zero_rpow hp0.ne', sub_zero] at hnear
    rw [hr,abs_of_pos (Real.rpow_pos_of_pos (hfpos x) p)]
    exact lt_of_le_of_lt (Real.rpow_le_rpow (hfpos x).le (hfmon y x (hy'.le.trans hx)) hp0.le)
      (lt_of_le_of_lt (le_abs_self _) hnear)

end TF046Ann
end
end

section
open Set Filter Topology Real
noncomputable section
namespace TF046Ann

def θ (N : ℕ) (p q a : ℝ) := (q*((N:ℝ)+a)-2*(N:ℝ)*p)/((N:ℝ)*p*(q-2))
def κ (p q : ℝ) := (1+(2-2/p)*(q/p-2)/2)⁻¹
def W (N : ℕ) (p q a C v : ℝ) :=
  (C*(θ N p q a*(2/p-1)*v^(2/p-2)+(1-θ N p q a)*(q/p-1)*v^(q/p-2)))⁻¹

def wext (N : ℕ) (p q : ℝ) (z : ℝ × ℝ × ℝ) :=
  z.2.2^(2-2/p)/(z.2.1*(θ N p q z.1*(2/p-1)+
    (1-θ N p q z.1)*(q/p-1)*z.2.2^(q/p-2/p)))

theorem W_eq {N : ℕ} {p q a C v : ℝ} (hv : 0 < v) :
    W N p q a C v = wext N p q (a,C,v) := by
  have h0 : v^(2-2/p) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
  have h1 : v^(2/p-2)*v^(2-2/p) = 1 := by
    rw [← Real.rpow_add hv, show 2/p-2+(2-2/p)=0 by ring, Real.rpow_zero]
  have h2 : v^(q/p-2)*v^(2-2/p) = v^(q/p-2/p) := by
    rw [← Real.rpow_add hv, show q/p-2+(2-2/p)=q/p-2/p by ring]
  dsimp only [W,wext]
  rw [← one_div, ← mul_div_mul_right _ _ h0, one_mul, mul_assoc C, add_mul,
    mul_assoc _ (v^(2/p-2)), mul_assoc _ (v^(q/p-2)), h1, h2, mul_one]

theorem transfer {N : ℕ} {p q e : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp' : p < 2)
    (hq : 2*p < q) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ a C v : ℝ, |a| < d → |C-1| < d → 0 < v →
      (|v-1| < d → |W N p q a C v - κ p q| < e) ∧
      (|v| < d → |W N p q a C v| < e) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q-2 := by linarith
  have h1 : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have h2 : 0 < q/p-2/p := sub_pos.mpr ((div_lt_div_iff_of_pos_right hp0).mpr (by linarith))
  have h3 : 0 < q/p-2 := sub_pos.mpr ((lt_div_iff₀ hp0).mpr hq)
  have h4 : 0 < 2/p-1 := sub_pos.mpr ((lt_div_iff₀ hp0).mpr (by linarith))
  have hθ : 0 < θ N p q 0 := by
    unfold θ
    apply div_pos _ (by positivity)
    linarith only [mul_lt_mul_of_pos_left hq hn]
  have hid : θ N p q 0*(2/p-1)+(1-θ N p q 0)*(q/p-1) =
      1+(2-2/p)*(q/p-2)/2 := by
    unfold θ
    field_simp
    ring
  have hcont (b : ℝ) (hd : θ N p q 0*(2/p-1)+
      (1-θ N p q 0)*(q/p-1)*b^(q/p-2/p) ≠ 0) :
      ContinuousAt (wext N p q) (0,1,b) := by
    unfold wext
    apply ContinuousAt.div
    · exact continuousAt_snd.snd.rpow_const (Or.inr h1.le)
    · have hh : ContinuousAt (fun z : ℝ × ℝ × ℝ => θ N p q z.1) (0,1,b) := by
        unfold θ
        fun_prop
      exact continuousAt_snd.fst.mul ((hh.mul continuousAt_const).add
        (((continuousAt_const.sub hh).mul continuousAt_const).mul
          (continuousAt_snd.snd.rpow_const (Or.inr h2.le))))
    · exact mul_ne_zero one_ne_zero hd
  have hc1 := hcont 1 (by rw [Real.one_rpow,mul_one,hid]; positivity)
  have hc0 := hcont 0 (by rw [Real.zero_rpow h2.ne',mul_zero,add_zero]; positivity)
  have heq1 : wext N p q (0,1,1) = κ p q := by
    dsimp only [wext,κ]
    rw [Real.one_rpow, Real.one_rpow, mul_one, one_mul, hid, one_div]
  have heq0 : wext N p q (0,1,0) = 0 := by
    dsimp only [wext]
    rw [Real.zero_rpow h1.ne',zero_div]
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp hc1 e he
  obtain ⟨c,hc,hc'⟩ := Metric.continuousAt_iff.mp hc0 e he
  refine ⟨min d c, lt_min hd hc, ?_⟩
  intro a C v ha hC hv
  rw [W_eq hv]
  constructor
  · intro h
    have hi := hd' (x := (a,C,v)) (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨lt_of_lt_of_le ha (min_le_left _ _), lt_of_lt_of_le hC (min_le_left _ _),
        lt_of_lt_of_le h (min_le_left _ _)⟩)
    rwa [heq1,Real.dist_eq] at hi
  · intro h
    have hi := hc' (x := (a,C,v)) (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨lt_of_lt_of_le ha (min_le_right _ _), lt_of_lt_of_le hC (min_le_right _ _),
        lt_of_lt_of_le h (min_le_right _ _)⟩)
    rwa [heq0,Real.dist_eq,sub_zero] at hi

end TF046Ann
end
end

section

open MeasureTheory Set Filter Topology Real TF046 TF046M
noncomputable section
namespace TF046P

def theta (N : ℕ) (p q a : ℝ) := (q*((N : ℝ)+a)-2*(N : ℝ)*p)/((N : ℝ)*p*(q-2))
def slope (N : ℕ) (p q a : ℝ) := theta N p q a * (2/p - 2) + (1-theta N p q a) * (q/p - 2)
def envelope (N : ℕ) (m : ℝ) := (1 / volume.real (Metric.closedBall (0 : X N) 1)) ^ (1/m:ℝ)

theorem one_le_peak {N : ℕ} {v : X N → ℝ} {m n : ℝ} (hmn : m < n)
    (hp : ∀ x, 0 < v x) (hmon : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hm : (∫ x, (v x)^m) = 1) (hn : (∫ x, (v x)^n) = 1) : 1 ≤ v 0 := by
  have ht : (∫ x, (v x)^n) ≤ ∫ x, (v x)^m * (v 0)^(n-m) := by
    apply integral_mono (integrable_of_integral_eq_one hn) ((integrable_of_integral_eq_one hm).mul_const _)
    intro x
    change (v x)^n ≤ (v x)^m * (v 0)^(n-m)
    calc
      _ = (v x)^m * (v x)^(n-m) := by rw [← Real.rpow_add (hp _), add_sub_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp x).le
        (hmon 0 x (by simp)) (sub_pos.mpr hmn).le) (Real.rpow_pos_of_pos (hp x) m).le
  rw [integral_mul_const, hm, hn, one_mul] at ht
  by_contra! hc
  exact (not_lt_of_ge ht) (Real.rpow_lt_one (hp 0).le hc (sub_pos.mpr hmn))

theorem envelope_bound {N : ℕ} {v : X N → ℝ} {m : ℝ} (hm : 0 < m)
    (hp : ∀ x, 0 < v x) (hmon : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hunit : (∫ x, (v x)^m) = 1) {x : X N} (hx : 1 ≤ ‖x‖) :
    v x ≤ envelope N m * ‖x‖^(-((N:ℝ)/m)) := by
  let B := volume.real (Metric.closedBall (0 : X N) 1)
  have hb : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hi : Integrable (fun x => (v x)^m) volume := integrable_of_integral_eq_one hunit
  have hmom : (v x)^m*‖x‖^N ≤ 1/B := by
    rw [le_div_iff₀ hb,mul_assoc,mul_comm ((v x)^m)]
    have hball : ‖x‖^N * B = volume.real (Metric.closedBall (0 : X N) ‖x‖) := by
      rw [Measure.addHaar_real_closedBall' _ _ (norm_nonneg x),finrank_euclideanSpace_fin]
    rw [hball]
    calc
      _ = ∫ _y in Metric.closedBall (0 : X N) ‖x‖, (v x)^m := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ y in Metric.closedBall (0 : X N) ‖x‖, (v y)^m := by
        apply setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
            hi.integrableOn measurableSet_closedBall
        intro y hy
        exact Real.rpow_le_rpow (hp _).le (hmon y x (mem_closedBall_zero_iff.mp hy)) hm.le
      _ ≤ ∫ y, (v y)^m := setIntegral_le_integral hi (.of_forall fun y => (Real.rpow_pos_of_pos (hp y) _).le)
      _ = 1 := hunit
  have hpx := hp x
  have hxp : 0 < ‖x‖ := by linarith
  have ht := Real.rpow_le_rpow (by positivity) hmom (show 0 ≤ 1/m by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpx.le,
      mul_one_div_cancel hm.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hxp.le,
      mul_one_div] at ht
  rw [Real.rpow_neg hxp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ht

theorem potential_le {N : ℕ} {v : X N → ℝ} {a m : ℝ}
    (hN : 2 ≤ N) (ha : 0 < a) (han : a < (N:ℝ)) (had : a < (N:ℝ)/m)
    (hm : 0 < m) (hp : ∀ x, 0 < v x) (hmon : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hunit : (∫ x, (v x)^m) = 1) (hM : 1 ≤ v 0) :
    (∫ x, riesz N a (0-x) * v x) ≤ v 0 * nearCost N ((N:ℝ)/m) 1 (envelope N m) a := by
  let d := (N:ℝ)/m
  let B := envelope N m
  have hb : 0 ≤ B := by unfold B envelope; positivity
  have h0 := hp 0
  obtain ⟨hint, hv⟩ := major_data (A := v 0) (B := v 0 * B) hN ha had (le_refl (0:ℝ))
  have he : (∫ x, major N a d (v 0) (v 0 * B) 0 x) =
      v 0 * nearCost N d 1 B a := by
    rw [hv, add_zero, div_self ha.ne']
    unfold nearCost d
    ring
  change _ ≤ v 0 * nearCost N d 1 B a
  rw [← he]
  by_cases hi : Integrable (fun x => riesz N a (0-x) * v x) volume
  · apply integral_mono hi hint
    intro x
    change riesz N a (0-x) * v x ≤ major N a d (v 0) (v 0 * B) 0 x
    rw [TF046S.riesz_sym, sub_zero, major_eq]
    have hk := TF046S.riesz_pos ha han x
    split
    · rw [Real.rpow_zero, mul_one, mul_comm (v 0)]
      exact mul_le_mul_of_nonneg_left (hmon 0 x (by simp)) hk
    · rename_i hx
      have hxb : v x ≤ B * ‖x‖^(-d) := envelope_bound hm hp hmon hunit (le_of_not_gt hx)
      calc
        _ ≤ riesz N a x * (B * ‖x‖^(-d)) := mul_le_mul_of_nonneg_left hxb hk
        _ ≤ v 0 * (riesz N a x * (B * ‖x‖^(-d))) := le_mul_of_one_le_left (by positivity) hM
        _ = _ := by ring
  · rw [integral_undef hi]
    exact integral_nonneg (major_nn ha han h0.le (mul_nonneg h0.le hb))

theorem tangent {M : ℝ} (hM : 0 < M) (s : ℝ) :
    M * (1 + (s-2) * Real.log M) ≤ M^(s-1) := by
  calc
    _ ≤ M * (Real.exp (Real.log M * (s-2))) := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      rw [mul_comm (s-2), add_comm]
      exact Real.add_one_le_exp _
    _ = M^(s-1) := by
      rw [← Real.rpow_def_of_pos hM, mul_comm, ← Real.rpow_add_one hM.ne']
      ring_nf

theorem scalar {M m n θ C U : ℝ} (hM : 0 < M) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hC : 0 < C) (hΛ : 0 < θ*(m-2)+(1-θ)*(n-2))
    (hu : C * (θ * M^(m-1) + (1-θ) * M^(n-1)) ≤ M * U) :
    M ≤ Real.exp ((U - C) / (C * (θ*(m-2)+(1-θ)*(n-2)))) := by
  apply (Real.log_le_iff_le_exp hM).mp
  rw [le_div_iff₀ (mul_pos hC hΛ), le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ hM
  calc
    _ = C * (θ * (M * (1 + (m-2)*Real.log M)) +
        (1-θ) * (M * (1 + (n-2)*Real.log M))) := by ring
    _ ≤ C * (θ * M^(m-1) + (1-θ) * M^(n-1)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (tangent hM m) hθ)
        (mul_le_mul_of_nonneg_left (tangent hM n) (sub_nonneg.mpr hθ'))) hC.le
    _ ≤ _ := hu

theorem slope_zero {N : ℕ} {p q : ℝ} (hN : 2 ≤ N) (hp : 1 < p)
    (hq : 2*p < q) : 0 < slope N p q 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q - 2 := by linarith
  have he : slope N p q 0 = (2-2/p)*(q/p-2)/2 := by
    unfold slope theta
    field_simp
    ring
  rw [he]
  have hm : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hnn : 2 < q/p := (lt_div_iff₀ hp0).mpr hq
  exact div_pos (mul_pos (sub_pos.mpr hm) (sub_pos.mpr hnn)) (by norm_num)

theorem peak {ι : Type*} {l : Filter ι} {N : ℕ} {p q : ℝ} {a C : ι → ℝ} {v : ι → X N → ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2*p < q)
    (ha : Tendsto a l (𝓝 0)) (hC : Tendsto C l (𝓝 1))
    (h : ∀ᶠ i in l, 0 < a i ∧ (∀ x, 0 < v i x) ∧ (∀ x y, ‖x‖ ≤ ‖y‖ → v i y ≤ v i x) ∧
      (∫ x, (v i x)^(2/p)) = 1 ∧ (∫ x, (v i x)^(q/p)) = 1 ∧
      (∫ x, riesz N (a i) (0-x) * v i x) = C i * (theta N p q (a i) * (v i 0)^(2/p-1) +
        (1-theta N p q (a i)) * (v i 0)^(q/p-1))) :
    Tendsto (fun i => v i 0) l (𝓝 1) := by
  let d := (N:ℝ)/(2/p)
  let B := envelope N (2/p)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hm : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hq' : 2 < q/p := (lt_div_iff₀ hp0).mpr hq
  have hL : 0 < slope N p q 0 := slope_zero hN hp hq
  have hLs : Tendsto (fun i => slope N p q (a i)) l (𝓝 (slope N p q 0)) := by
    have hc : ContinuousAt (slope N p q) 0 := by
      unfold slope theta
      fun_prop
    exact hc.tendsto.comp ha
  have hU : Tendsto (fun i => nearCost N d 1 B (a i)) l (𝓝 1) := by
    have hct : ContinuousAt (fun t : ℝ => 1 + B * (t/(d-t))) 0 := by
      fun_prop (disch := simp [hd.ne'])
    have hs : Tendsto (nearCost N d 1 B) (𝓝 0) (𝓝 1) := by
      unfold nearCost
      simpa using (mass_at_zero hN).mul hct.tendsto
    exact hs.comp ha
  have hcap : Tendsto (fun i => Real.exp ((nearCost N d 1 B (a i) - C i) /
      (C i * slope N p q (a i)))) l (𝓝 1) := by
    simpa using ((hU.sub hC).div (hC.mul hLs) (by positivity)).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1:ℝ))) hcap ?_ ?_
  · filter_upwards [h] with i hi
    exact one_le_peak (hm.trans hq') hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2.1
  · filter_upwards [h, ha.eventually (gt_mem_nhds hn), ha.eventually (gt_mem_nhds hd),
      ha.eventually (gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))),
      hC.eventually (lt_mem_nhds zero_lt_one), hLs.eventually (lt_mem_nhds hL)]
      with i hi han had hab hci hli
    obtain ⟨hai,hp',hmon,h1,h2,he⟩ := hi
    obtain ⟨ht,hθ,hθ'⟩ := theta_range hn hp hq hai hab
    have hM := one_le_peak (hm.trans hq') hp' hmon h1 h2
    apply scalar (m := 2/p) (n := q/p) (θ := theta N p q (a i)) (hp' 0)
      (ht.le.trans hθ) hθ' hci hli
    rw [← he]
    exact potential_le hN hai han had (by positivity) hp' hmon h1 hM

end TF046P
end
end

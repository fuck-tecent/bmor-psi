import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltMass

noncomputable section
open MeasureTheory Set Filter
namespace Shift20
namespace Density

private abbrev small := Icc (-(1/20:ℝ)) (1/20)
private abbrev wide := Icc (-14:ℝ) 14
private def avg (f : ℝ → ℝ) (y : ℝ) := ∫ t in small, f (y+t)
private def corr (f : ℝ → ℝ) (x : ℝ) := ∫ t in wide, f x * f (x+t)

private lemma avg_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (avg f) :=
  TiltData.int_cont (f := fun y t => f (y+t)) (hf.comp (continuous_fst.add continuous_snd)) _ _

private lemma corr_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (corr f) :=
  TiltData.int_cont (f := fun y t => f y * f (y+t))
    ((hf.comp continuous_fst).mul (hf.comp (continuous_fst.add continuous_snd))) _ _

private lemma swap (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (a b c d : ℝ) :
    (∫ x in Icc a b, ∫ t in Icc c d, f x t) =
      ∫ t in Icc c d, ∫ x in Icc a b, f x t := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma translate (f : ℝ → ℝ) (x u v : ℝ) (huv : u ≤ v) :
    (∫ t in Icc u v, f (x+t)) = ∫ t in Icc (x+u) (x+v), f t := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huv,
    ← intervalIntegral.integral_of_le (add_le_add_right huv x)]
  exact intervalIntegral.integral_comp_add_left f x

private lemma sq_avg {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) (y : ℝ) :
    (avg f y)^2 ≤ avg (corr f) y := by
  rw [sq]
  unfold avg
  rw [← integral_mul_const]
  refine setIntegral_mono_on ((hf.comp (continuous_const.add continuous_id)).mul
    continuous_const).integrableOn_Icc
    ((corr_cont hf).comp (continuous_const.add continuous_id)).integrableOn_Icc
    measurableSet_Icc ?_
  intro t ht
  unfold corr wide
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (hn _)
  unfold small at ht ⊢
  rw [translate f _ _ _ (by norm_num),translate f _ _ _ (by norm_num)]
  apply setIntegral_mono_set hf.integrableOn_Icc (Eventually.of_forall hn)
  apply Eventually.of_forall
  exact Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.1])

private lemma avg_mass {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {a b : ℝ} (ha : 615/100 ≤ a) (hab : a < b) (hb : b ≤ 624/100)
    {K : ℕ} (hk : (100:ℝ) ≤ K) {S : Set ℝ} (hs : S ⊆ Icc (-b*K) (-a*K)) :
    (∫ y in S, avg f y) ≤ ∫ t in box K, f t := by
  have hk' : 0 < (K:ℝ) := by linarith
  have hab' : -b*K ≤ -a*K := mul_le_mul_of_nonneg_right (neg_le_neg hab.le) hk'.le
  have hv : 0 ≤ ∫ t in box K, f t := integral_nonneg hn
  calc
    _ ≤ ∫ y in Icc (-b*K) (-a*K), avg f y := by
      refine setIntegral_mono_set (avg_cont hf).integrableOn_Icc ?_ (Eventually.of_forall hs)
      exact Eventually.of_forall fun _ => integral_nonneg fun _ => hn _
    _ = ∫ t in small, ∫ y in Icc (-b*K) (-a*K), f (y+t) :=
      swap (fun y t => f (y+t)) (hf.comp (continuous_fst.add continuous_snd)) _ _ _ _
    _ ≤ ∫ _t in small, ∫ y in box K, f y := by
      refine setIntegral_mono_on (TiltData.int_cont (f := fun t y => f (y+t))
        (hf.comp (continuous_snd.add continuous_fst)) _ _).integrableOn_Icc
        continuous_const.integrableOn_Icc measurableSet_Icc ?_
      intro t ht
      simp_rw [add_comm _ t]
      rw [translate f _ _ _ hab']
      refine setIntegral_mono_set hf.integrableOn_Icc (Eventually.of_forall hn)
        (Eventually.of_forall ?_)
      apply Icc_subset_Icc
      · nlinarith [ht.1,mul_le_mul_of_nonneg_right hb hk'.le]
      · nlinarith [ht.2,mul_le_mul_of_nonneg_right ha hk'.le]
    _ ≤ _ := by
      rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by norm_num)]
      linarith

private lemma avg_lower {U V : ℝ → ℝ} (hu : Continuous U) (hv : Continuous V)
    (hn : ∀ t, 0 ≤ V t) {a b c : ℝ}
    (ha : 615/100 ≤ a) (hab : a < b) (hb : b ≤ 624/100)
    {K : ℕ} (hk : (100:ℝ) ≤ K) {S : Set ℝ} (hm : MeasurableSet S)
    (hs : S ⊆ Icc (-b*K) (-a*K))
    (hf : ∀ t ∈ box K, ‖Shift18.F K t‖^2 ≤ 16 * U t + V t)
    (hS : c * K * Real.log K ≤ ∫ y in S, innerMass K y)
    (hV : (∫ t in box K, V t) ≤ (c/2)*K*Real.log K) :
    c/32 * K * Real.log K ≤ ∫ y in S, avg U y := by
  have hI : Continuous (innerMass K) := TiltData.energy_cont K _ _
  have hiu : IntegrableOn (fun y => 16 * avg U y) S :=
    (continuous_const.mul (avg_cont hu)).integrableOn_Icc.mono_set hs
  have hiv : IntegrableOn (avg V) S := (avg_cont hv).integrableOn_Icc.mono_set hs
  have hh : (∫ y in S, innerMass K y) ≤
      16 * (∫ y in S, avg U y) + ∫ y in S, avg V y := by
    rw [← integral_const_mul,← integral_add hiu hiv]
    refine setIntegral_mono_on (hI.integrableOn_Icc.mono_set hs) (hiu.add hiv) hm ?_
    intro y hy
    have h₁ : IntegrableOn (fun t => 16 * U (y+t)) small :=
      (continuous_const.mul (hu.comp (continuous_const.add continuous_id))).integrableOn_Icc
    have h₂ : IntegrableOn (fun t => V (y+t)) small :=
      (hv.comp (continuous_const.add continuous_id)).integrableOn_Icc
    simp only [avg,innerMass]
    rw [← integral_const_mul,← integral_add h₁ h₂]
    refine setIntegral_mono_on
      (((TiltData.F_cont K).comp (continuous_const.add continuous_id)).norm.pow 2).integrableOn_Icc
      (h₁.add h₂) measurableSet_Icc ?_
    intro t ht
    refine hf _ ⟨?_,?_⟩
    · nlinarith [ht.1,(hs hy).1,mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ K)]
    · nlinarith [ht.2,(hs hy).2,mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ K)]
  linarith [avg_mass hv hn ha hab hb hk hs]

private lemma avg_upper {U : ℝ → ℝ} (hu : Continuous U) (hn : ∀ t, 0 ≤ U t)
    {a b : ℝ} (ha : 615/100 ≤ a) (hab : a < b) (hb : b ≤ 624/100)
    {K : ℕ} (hk : (100:ℝ) ≤ K) {S : Set ℝ} (hs : S ⊆ Icc (-b*K) (-a*K))
    (A : ℝ) :
    2*A*(∫ y in S, avg U y) ≤
      (∫ h in Icc (-14:ℝ) 14, ∫ t in box K, U t * U (t+h)) + volume.real S * A^2 := by
  have hc : Continuous (corr U) := corr_cont hu
  have hc' : ∀ x, 0 ≤ corr U x := fun x => integral_nonneg fun t => mul_nonneg (hn x) (hn _)
  have hcint : IntegrableOn (avg (corr U)) S := (avg_cont hc).integrableOn_Icc.mono_set hs
  have hint : IntegrableOn (fun _ => A^2) S := continuous_const.integrableOn_Icc.mono_set hs
  have he : (∫ x in box K, corr U x) = ∫ h in wide, ∫ x in box K, U x * U (x+h) :=
    swap (fun x h => U x * U (x+h))
      ((hu.comp continuous_fst).mul (hu.comp (continuous_fst.add continuous_snd))) _ _ _ _
  rw [← he, ← integral_const_mul]
  refine le_trans ?_ (add_le_add (avg_mass hc hc' ha hab hb hk hs) le_rfl)
  rw [← smul_eq_mul (volume.real S) (A^2),← setIntegral_const,← integral_add hcint hint]
  refine integral_mono ((continuous_const.mul (avg_cont hu)).integrableOn_Icc.mono_set hs)
    (hcint.add hint) (fun y => ?_)
  change 2 * A * avg U y ≤ avg (corr U) y + A^2
  nlinarith [sq_avg hu hn y,sq_nonneg (A - avg U y)]

private lemma estimate {K L b C ε J Q M : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hb : 0 < b)
    (hC : C / b^2 ≤ L^(ε/2))
    (hlo : b*K*L ≤ J) (hhi : ∀ A : ℝ, 2*A*J ≤ Q + M * A^2)
    (hQ : Q ≤ C*K*L^(2 + ε/2)) : K/L^ε ≤ M := by
  let A := b * L * L^ε
  let W := b^2 * K * L^2 * L^ε
  have hA : 0 < A := by unfold A; positivity
  have hx : W + W ≤ Q + M * A^2 := by
    have he : W + W = 2 * A * (b*K*L) := by unfold W A; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans (hhi A)
  have hw : Q ≤ W := by
    refine hQ.trans ?_
    have he : L^ε = L^(ε/2) * L^(ε/2) := by
      rw [← Real.rpow_add hL,show ε/2+ε/2 = ε by ring]
    have he₂ : L^(2:ℝ) = L^2 := Real.rpow_two _
    unfold W
    rw [Real.rpow_add hL,he₂,he]
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hC)
      (by positivity : 0 ≤ K*L^2*L^(ε/2))
    linarith only [h]
  apply le_of_mul_le_mul_right _ (show 0 < A^2 by positivity)
  have he : K / L^ε * A^2 = W := by
    unfold A W
    field_simp
  rw [he]
  linarith only [hx,hw]

end Density

theorem good_of (ht : Tilt) (hl : LowMoments) : Reach := by
  intro a b ε ha hab hb he
  obtain ⟨c,hc,hT⟩ := ht a b ha hab hb
  obtain ⟨C,_,hL⟩ := hl (ε/2) (c/2) (by positivity) (by positivity)
  have hK : Tendsto (fun K : ℕ => (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun K : ℕ => (Real.log K)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp (Real.tendsto_log_atTop.comp hK)
  filter_upwards [hT,hL,hK.eventually (eventually_ge_atTop 100),
    he'.eventually (eventually_ge_atTop (C/(c/32)^2))] with K hT' hL' hk hlarge
  obtain ⟨S,hm,hs,hS,hgood⟩ := hT'
  obtain ⟨U,V,hU,hV,hun,hvn,hf,hv,hu⟩ := hL'
  refine ⟨S,hm,hs,?_,hgood⟩
  exact Density.estimate (by linarith : 0 < (K:ℝ))
    (Real.log_pos (show (1:ℝ) < K by linarith)) (by positivity : 0 < c/32) hlarge
    (Density.avg_lower hU hV hvn ha hab hb hk hm hs hf hS hv)
    (Density.avg_upper hU hun ha hab hb hk hs) hu

end Shift20

import Conjectures.Tfc.Tf055.Prior041Midpoint
import Conjectures.Tfc.Tf039.AlphaZeroCriticalUpperLimit
import Conjectures.Tfc.Tf055.Prior45Cost
import Conjectures.Tfc.Tf055.Prior45Compact

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Fatou (Apache-2.0).
section UnitConjecturesTfcTf045Fatou
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

lemma sumFatou {A B : ℕ → Profile N} {u : ℕ → ℝ} {b : ℝ}
    (hi : ∀ i, Integrable (A i) volume) (hj : ∀ i, Integrable (B i) volume)
    (ha : ∀ i, ∀ᵐ x ∂volume, 0≤A i x) (hb : ∀ i, ∀ᵐ x ∂volume, 0≤B i x)
    (ta : ∀ᵐ x ∂volume,Tendsto (fun i => A i x) atTop (𝓝 (f x)))
    (tb : ∀ᵐ x ∂volume,Tendsto (fun i => B i x) atTop (𝓝 (g x)))
    (tu : Tendsto u atTop (𝓝 b))
    (hc : ∀ᶠ i in atTop, (∫ x,A i x)+(∫ x,B i x)≤u i) :
    Integrable f volume ∧ Integrable g volume ∧ (∫ x,f x)+(∫ x,g x) ≤ b := by
  have pf : ∀ᵐ x ∂volume,0≤f x := by
    filter_upwards [ta,ae_all_iff.mpr ha] with x h p using ge_of_tendsto h (.of_forall p)
  have pg : ∀ᵐ x ∂volume,0≤g x := by
    filter_upwards [tb,ae_all_iff.mpr hb] with x h p using ge_of_tendsto h (.of_forall p)
  have hf := aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).aestronglyMeasurable) ta
  have hg := aestronglyMeasurable_of_tendsto_ae _ (fun i => (hj i).aestronglyMeasurable) tb
  let F (i : ℕ) (x : Space N) := ENNReal.ofReal (A i x+B i x)
  have hF (i) : AEMeasurable (F i) volume :=
    ((hi i).add (hj i)).aemeasurable.ennreal_ofReal
  have l : (∫⁻ x, ENNReal.ofReal (f x+g x)) ≤ ENNReal.ofReal b := by
    have he : (∫⁻ x, ENNReal.ofReal (f x+g x)) = ∫⁻ x, liminf (fun i => F i x) atTop := by
      apply lintegral_congr_ae
      filter_upwards [ta,tb] with x h k using (ENNReal.tendsto_ofReal (h.add k)).liminf_eq.symm
    rw [he,← (ENNReal.tendsto_ofReal tu).liminf_eq]
    apply (lintegral_liminf_le' (u:=atTop) hF).trans
    refine liminf_le_liminf ?_
    filter_upwards [hc] with i h
    have h0 : ∀ᵐ x ∂volume, 0≤A i x+B i x := by
      filter_upwards [ha i,hb i] with x p q using add_nonneg p q
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (f:=fun x=>A i x+B i x) ((hi i).add (hj i)) h0,integral_add (hi i) (hj i)]
    exact ENNReal.ofReal_le_ofReal h
  have h0 : ∀ᵐ x ∂volume,0≤f x+g x := by
    filter_upwards [pf,pg] with x p q using add_nonneg p q
  have int : Integrable (fun x=>f x+g x) volume :=
    ⟨hf.add hg,(hasFiniteIntegral_iff_ofReal h0).mpr (l.trans_lt ENNReal.ofReal_lt_top)⟩
  have hif := int.mono' hf (by
    filter_upwards [pf,pg] with x p q
    rw [Real.norm_of_nonneg p]
    exact le_add_of_nonneg_right q)
  have hig := int.mono' hg (by
    filter_upwards [pf,pg] with x p q
    rw [Real.norm_of_nonneg q]
    exact le_add_of_nonneg_left p)
  have hbp : 0≤b := by
    apply ge_of_tendsto tu
    filter_upwards [hc] with i h using
      (add_nonneg (integral_nonneg_of_ae (ha i)) (integral_nonneg_of_ae (hb i))).trans h
  rw [←ofReal_integral_eq_lintegral_ofReal int h0,integral_add hif hig] at l
  exact ⟨hif,hig,(ENNReal.ofReal_le_ofReal_iff hbp).mp l⟩
end TF45
end
end UnitConjecturesTfcTf045Fatou

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Upper (Apache-2.0).
section UnitConjecturesTfcTf045Upper
/- Signed first variation from Tf039.AlphaZeroCriticalIdentity. We apply Fatou
to both nonnegative terms at once, allowing zero and positive orders to mix. -/
namespace TF45
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
private lemma extendZero {a : ℕ → ℝ} {F : ℝ → ℝ} {b : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (h : ∀ i, 0≤a i)
    (ht : Tendsto F (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun i => if a i=0 then b else F (a i)) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε he
  filter_upwards [Metric.tendsto_nhds.mp ha δ hd] with i hi
  split_ifs with hz
  · simpa using he
  · exact hδ ((h i).lt_of_ne (Ne.symm hz)) hi

private lemma criticalSplit {N : ℕ} {g : Profile N} (hg : massL2 g = 1) :
    criticalForm g = firstCoefficient N - (1/sphereCoefficient N)/2 * nearTranslationIntegral 0 g +
      (1/sphereCoefficient N)*farCorrelationIntegral 0 g := by
  rw [criticalForm,hg,mul_one]
  ring

set_option maxHeartbeats 800000 in
theorem upper {N : ℕ} {γ B : ℝ} {a : ℕ→ℝ} {f : ℕ→Profile N} {h : Profile N}
    {V : ℕ→Profile N} {W : Profile N} {L : ℕ→ℝ} {l : ℝ}
    (hn : 1≤N) (hg : 0<γ) (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ i, MemLp (f i) 2 volume ∧ massL2 (f i)=1) (hh : MemLp h 2 volume)
    (hm : massL2 h=1) (hs : Tendsto (fun i=>massL2 (f i-h)) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x=>(1+‖x‖)^γ*f i x^2) volume)
    (hb : ∀ i,(∫ x,(1+‖x‖)^γ*f i x^2)≤B)
    (hd : ∀ i, 0≤a i ∧ a i<(N:ℝ))
    (hv : ∀ᵐ x ∂volume, Tendsto (fun i=>V i x) atTop (𝓝 (W x)))
    (hp : ∀ᵐ x ∂volume, Tendsto (fun i=>f i x) atTop (𝓝 (h x)))
    (hnn : ∀ i, ∀ᵐ x ∂volume, 0≤V i x)
    (hI : ∀ i, Integrable (fun x => V i x*f i x^2) volume)
    (hl : Tendsto L atTop (𝓝 l))
    (hz : ∀ i, a i=0 → FiniteNearForm (f i) ∧ (∫ x,V i x*f i x^2) ≤ L i+criticalForm (f i))
    (ht : ∀ i, 0<a i → Integrable (pairIntegrand (rieszKernel N (a i)) (f i) (f i))
      (volume.prod volume) ∧ (∫ x,V i x*f i x^2) ≤ L i+
        (pairEnergy (rieszKernel N (a i)) (f i) (f i)-massL2 (f i))/a i) :
    FiniteNearForm h ∧ Integrable (fun x=>W x*h x^2) volume ∧
      (∫ x,W x*h x^2) ≤ l+criticalForm h := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let k := 1/sphereCoefficient N
  let r (i : ℕ) := if a i=0 then k else rieszConstant N (a i)/a i
  let s (i : ℕ) := if a i=0 then firstCoefficient N else (kernelMassFactor N (a i)-1)/a i
  have hk : 0 < k := one_div_pos.mpr (sphereCoefficient_pos hn)
  have hr : Tendsto r atTop (𝓝 k) :=
    extendZero ha (fun i => (hd i).1) (rieszConstant_div_alpha_tendsto hn)
  have hsr : Tendsto s atTop (𝓝 (firstCoefficient N)) :=
    extendZero ha (fun i => (hd i).1) (kernelMassFactor_first_order hn)
  let G (i : ℕ) (z : Space N) := (r i/2)*(criticalNearKernel N (a i) z * translationError (f i) z)
  let g (z : Space N) := (k/2)*(criticalNearKernel N 0 z * translationError h z)
  have ig (i) : Integrable (G i) volume := by
    apply Integrable.const_mul
    rcases (hd i).1.eq_or_lt with e|e
    · rw [←e]
      exact (hz i e.symm).1
    exact nearTranslation_integrable hn e (hd i).2 (hf i).1
  have ng (i) : ∀ᵐ x ∂volume, 0 ≤ G i x := by
    have pr : 0 ≤ r i := by
      unfold r
      split_ifs with e
      · exact hk.le
      have pp := (hd i).1.lt_of_ne (Ne.symm e)
      exact (div_pos (rieszConstant_pos pp (hd i).2) pp).le
    exact Eventually.of_forall fun x => mul_nonneg (div_nonneg pr two_pos.le) (criticalNearIntegrand_nonneg _ _ _)
  have tg : ∀ᵐ x ∂volume, Tendsto (fun i=>G i x) atTop (𝓝 (g x)) := by
    filter_upwards [(volume : Measure (Space N)).ae_ne 0] with z hne
    exact (hr.div_const 2).mul ((criticalNearKernel_tendsto ha hne).mul
      (translationError_tendsto_of_unit_density_limit (Eventually.of_forall hf) hh hm hs z))
  have tv : ∀ᵐ x ∂volume, Tendsto (fun i=>V i x*f i x^2) atTop (𝓝 (W x*h x^2)) := by
    filter_upwards [hv,hp] with x e e' using e.mul (e'.pow 2)
  have nv (i) : ∀ᵐ x ∂volume, 0 ≤ V i x*f i x^2 :=
    (hnn i).mono fun x e => mul_nonneg e (sq_nonneg _)
  have tf := farLimit hn hg ha hf hh hm hs hi hb
  have bd (i) : (∫ x,V i x*f i x^2)+(∫ x,G i x) ≤ L i+s i+r i*farCorrelationIntegral (a i) (f i) := by
    unfold G
    rw [integral_const_mul]
    change _ + r i / 2 * nearTranslationIntegral (a i) (f i) ≤ _
    rcases (hd i).1.eq_or_lt with e|e
    · have hz' := (hz i e.symm).2
      rw [criticalSplit (hf i).2] at hz'
      simp only [s,r,←e,ite_true,k]
      linarith only [hz']
    · obtain ⟨hints,hup⟩ := ht i e
      rw [(pairEnergy_first_order_identity hn e (hd i).2 (hf i).1 hints).2,
        (hf i).2,mul_one] at hup
      simp only [s,r,ite_eq_right e.ne']
      rw [show rieszConstant N (a i)/(2*a i) = rieszConstant N (a i)/a i/2 by ring] at hup
      linarith only [hup]
  obtain ⟨iv,ig',hup⟩ := sumFatou hI ig nv ng tv tg ((hl.add hsr).add (hr.mul tf))
    (Eventually.of_forall bd)
  have fin : FiniteNearForm h :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (half_pos hk).ne') _).mp ig'
  unfold g at hup
  rw [integral_const_mul] at hup
  change _ + k/2*nearTranslationIntegral 0 h ≤ _ at hup
  refine ⟨fin,iv,?_⟩
  rw [criticalSplit hm]
  unfold k at hup
  linarith only [hup]
end TF45
end UnitConjecturesTfcTf045Upper

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Recover (Apache-2.0).
section UnitConjecturesTfcTf045Recover
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

variable {α l : ℕ → ℝ} {W h : ℕ → Profile N} {V : Profile N} {γ c L : ℝ}

structure Strong (h : ℕ → Profile N) (f : Profile N) : Prop where
  mem : MemLp f 2 volume
  unit : massL2 f=1
  lim : Tendsto (fun i => massL2 (h i-f)) atTop (𝓝 0)
  point : ∀ᵐ x ∂volume,Tendsto (fun i => h i x) atTop (𝓝 (f x))

theorem recover (hn : 1≤N) (hg : 0<γ) (hc : 0<c)
    (ha : Tendsto α atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 L))
    (hw : ∀ i, ∀ᵐ x ∂volume,c*(1+‖x‖)^γ ≤ W i x)
    (hv : ∀ᵐ x ∂volume,Tendsto (fun i => W i x) atTop (𝓝 (V x)))
    (ht : ∀ i, Test (α i) (l i) (W i) (h i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Profile N, Strong (h ∘ φ) f ∧
      FiniteNearForm f ∧ Integrable (fun x => V x*f x^2) volume ∧
      (∫ x,V x*f x^2) ≤ L+criticalForm f := by
  obtain ⟨B,ε,hb⟩ := testBounds hn hg hc ha hl hw ht
  obtain ⟨ψ,hψ,he⟩ := extraction_of_frequently_atTop hb.frequently
  have hi i := (weightedMoment hc (hw i) (ht i).hf (ht i).hi).1
  obtain ⟨χ,hχ,f,hf,hu,hs,hp⟩ := compactUnit hn hg ε (ha.comp hψ.tendsto_atTop)
    (h:=h ∘ ψ) (fun i => (ht (ψ i)).hf) (fun i => (ht (ψ i)).hu)
    (fun i => hi _) (fun i => (he i).1) (fun i => (he i).2)
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  refine ⟨φ,hφ,f,⟨hf,hu,hs,hp⟩,?_⟩
  refine upper (V:=W ∘ φ) (f:=h ∘ φ) hn hg (ha.comp hφ.tendsto_atTop)
    (fun i => ⟨(ht (φ i)).hf,(ht (φ i)).hu⟩) hf hu hs (fun i => hi (φ i))
    (fun i => (he (χ i)).1) (fun i => ⟨(ht (φ i)).ha,(ht (φ i)).hn⟩)
    ?_ hp ?_ (fun i => (ht (φ i)).hi) (hl.comp hφ.tendsto_atTop)
    (fun i => (ht (φ i)).hz) (fun i => (ht (φ i)).ht)
  · filter_upwards [hv] with x hx using hx.comp hφ.tendsto_atTop
  · intro i
    filter_upwards [hw (φ i)] with x hx using le_trans (by positivity) hx
end TF45
end
end UnitConjecturesTfcTf045Recover

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.CollisionOrth (Apache-2.0).
section UnitConjecturesTfcTf045CollisionOrth
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem strongPair {h : Profile N} {d : ℕ→Profile N} (hf : MemLp f 2 volume)
    (hd : ∀ i,MemLp (d i) 2 volume) (hh : Strong d h) :
    Tendsto (fun i => ∫ x,f x*d i x) atTop (𝓝 (∫ x,f x*h x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh' := (hh.lim.const_mul (massL2 f)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hh'
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh'
  rw [Real.norm_eq_abs,← integral_sub (f:=fun x=>f x*d i x) (g:=fun x=>f x*h x) (hf.integrable_mul (hd i)) (hf.integrable_mul hh.mem)]
  simp only [←mul_sub]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Weak.square_pair_bound hf ((hd i).sub hh.mem)

private lemma quad {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    (∫ x,(a*f x+b*g x)^2 ∂μ)=a^2*(∫ x,f x^2 ∂μ)+2*a*b*(∫ x,f x*g x ∂μ)+b^2*(∫ x,g x^2 ∂μ) := by
  have h1 := hf.integrable_sq.const_mul (a^2)
  have h2 : Integrable (fun x=>2*a*b*(f x*g x)) μ := (hf.integrable_mul hg).const_mul (2*a*b)
  have h3 := hg.integrable_sq.const_mul (b^2)
  have e : (fun x=>(a*f x+b*g x)^2) = fun x=>a^2*f x^2+2*a*b*(f x*g x)+b^2*g x^2 := by
    funext x
    ring
  rw [e,integral_add (f:=fun x=>a^2*f x^2+2*a*b*(f x*g x)) (h1.add h2) h3,
    integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul]

theorem massPoly (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : ℝ) :
    massL2 (fun x=>a*f x+b*g x) =
    a^2*massL2 f+2*a*b*(∫ x,f x*g x)+b^2*massL2 g := by
  simpa only [massL2,sq_abs,lebesgue] using quad hf hg a b

theorem collisionOrth {h : Profile N} {d : ℕ→Profile N} {t : ℕ→ℝ}
    (hf : MemLp f 2 volume) (hu : massL2 f=1) (hd : ∀ i, MemLp (d i) 2 volume)
    (hu' : ∀ i,massL2 (d i)=1) (ht : ∀ i,0<t i) (ht' : Tendsto t atTop (𝓝 0))
    (hg : ∀ i,massL2 (fun x=>f x-t i*d i x)=1) (hh : Strong d h) : (∫ x,f x*h x)=0 := by
  apply tendsto_nhds_unique (strongPair hf hd hh)
  have tl := ht'.div_const 2
  rw [zero_div] at tl
  apply tl.congr
  intro i
  have e := massPoly hf (hd i) 1 (-(t i))
  simp only [one_mul,neg_mul,←sub_eq_add_neg,hg,hu,hu'] at e
  apply mul_left_cancel₀ (ht i).ne'
  linarith
end TF45
end
end UnitConjecturesTfcTf045CollisionOrth

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Low (Apache-2.0).
section UnitConjecturesTfcTf045Low
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

def NonnegOn (f W : Profile N) : Prop :=
  ∀ h : Profile N, MemLp h 2 volume → massL2 h=1 → (∫ x,f x*h x)=0 →
    FiniteNearForm h → Integrable (fun x=>W x*h x^2) volume →
    criticalForm h ≤ ∫ x,W x*h x^2

def Below (a ε : ℝ) (V : ℝ→ℝ) (f : Profile N) : Prop :=
  ∀ h:Profile N, MemLp h 2 volume → massL2 h=1 →
    (∃ F:ℝ→ℝ,∀ᵐ x ∂volume,h x=F ‖x‖) → Integrable (fun x=>V ‖x‖*h x^2) volume →
    (∫ x,f x*h x)=0 → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) →
    pairEnergy (rieszKernel N a) h h ≤ (1+a*ε)*(1+a*∫ x,V ‖x‖*h x^2)

lemma shiftInt {W h : Profile N} (hh : MemLp h 2 volume) (hm : massL2 h=1)
    (hi : Integrable (fun x=>W x*h x^2) volume) (C : ℝ) :
    Integrable (fun x=>(W x+C)*h x^2) volume ∧
    (∫ x,(W x+C)*h x^2)=(∫ x,W x*h x^2)+C := by
  simp only [add_mul]
  refine ⟨hi.add (hh.integrable_sq.const_mul C),?_⟩
  rw [integral_add hi (hh.integrable_sq.const_mul C),integral_const_mul]
  simp only [massL2,sq_abs,lebesgue] at hm
  rw [hm,mul_one]

lemma below {W : Profile N} {γ c C ε : ℝ} {α : ℕ→ℝ} {V : ℕ→ℝ→ℝ}
    (hn : 1≤N) (hg : 0<γ) (hc : 0<c) (hf : MemLp f 2 volume) (hnn : NonnegOn f W)
    (ha : Tendsto α atTop (𝓝 0)) (hp : ∀ i,0<α i)
    (hv : ∀ i,∀ᵐ x:Space N ∂volume,c*(1+‖x‖)^γ-C ≤ V i ‖x‖)
    (hw : ∀ᵐ x ∂volume,Tendsto (fun i=>V i ‖x‖) atTop (𝓝 (W x))) (he : 0<ε) :
    ∀ᶠ i in atTop, Below (α i) ε (V i) f := by
  by_contra h
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hb : ∀ᶠ i in atTop, α i<N ∧ α i*C<1/2 :=
    (ha.eventually (gt_mem_nhds hn')).and ((ha.mul_const C).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)*C<1/2)))
  obtain ⟨φ,hφ,hb'⟩ := extraction_of_frequently_atTop ((not_eventually.mp h).and_eventually hb)
  have hh (i) := (hb' i).1
  unfold Below at hh
  push Not at hh
  choose H hH hu _ hr ho hi hD using hh
  have ht (i) : Test (α (φ i)) (C-ε/2) (fun x => V (φ i) ‖x‖+C) (H i) := by
    have ha' := hp (φ i)
    have hz := shiftInt (W:=fun x=>V (φ i) ‖x‖) (hH i) (hu i) (hr i) C
    refine ⟨ha'.le,(hb' i).2.1,hH i,hu i,hz.1,fun h0 => (ha'.ne' h0).elim,
      fun _ => ⟨hi i,?_⟩⟩
    rw [hz.2,hu i]
    have hn0 : 0≤∫ x,(V (φ i) ‖x‖+C)*H i x^2 := by
      apply integral_nonneg_of_ae
      filter_upwards [hv (φ i)] with x hx
      exact mul_nonneg (by linarith [show 0<c*(1+‖x‖)^γ by positivity]) (sq_nonneg _)
    rw [hz.2] at hn0
    have h1 : 1/2 ≤ 1+α (φ i)*(∫ x,V (φ i) ‖x‖*H i x^2) := by
      nlinarith [(hb' i).2.2,mul_nonneg ha'.le hn0]
    rw [←sub_le_iff_le_add',le_div_iff₀ ha']
    nlinarith only [hD i,mul_le_mul_of_nonneg_left h1 (mul_pos ha' he).le]
  obtain ⟨ψ,_,u,hs,hnr,hI,hlim⟩ := recover hn hg hc (ha.comp hφ.tendsto_atTop)
    tendsto_const_nhds (fun i => by
      filter_upwards [hv (φ i)] with x hx using sub_le_iff_le_add.mp hx)
    (V:=fun x=>W x+C) (by filter_upwards [hw] with x hx using
      (hx.comp hφ.tendsto_atTop).add_const C) ht
  have hd : (∫ x,f x*u x)=0 := tendsto_nhds_unique
    (strongPair hf (fun i => hH (ψ i)) hs) (tendsto_const_nhds.congr (fun i => (ho (ψ i)).symm))
  have hI' : Integrable (fun x => W x*u x^2) volume := by
    refine (hI.sub (hs.mem.integrable_sq.const_mul C)).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply,add_mul,add_sub_cancel_right]
  rw [(shiftInt hs.mem hs.unit hI' C).2] at hlim
  linarith [hnn _ hs.mem hs.unit hd hnr hI']
end TF45
end
end UnitConjecturesTfcTf045Low

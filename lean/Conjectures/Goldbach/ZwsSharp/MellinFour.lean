import Conjectures.Goldbach.ZwsSharp.MellinDecay
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinWeighted, MellinDominated, MellinMeasurable, MellinConvergence, MellinFour. Grouped and scoped for this proof. -/
/- MellinWeighted.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter

lemma split_powers (x : ℝ) (hx : 0 < x) :
    x^(1/8:ℝ)*x^(1/8:ℝ) = x^(-(3/4:ℝ))*x := by
  rw [← Real.rpow_add hx,← Real.rpow_add_one hx.ne']
  norm_num

theorem weighted_zeta {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
      ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ) ≤ C * envelope (s,t) := by
  obtain ⟨A,hA,hf'⟩ := hf.bound
  obtain ⟨B,hB,hg'⟩ := hg.bound
  obtain ⟨D,hD,ht⟩ := ratio_vertical
  refine ⟨D*(A*B),by positivity,?_⟩
  filter_upwards [ht] with N hn
  intro s t
  have hp := height_pos s t
  apply le_of_mul_le_mul_right _ hp
  rw [norm_mul,norm_mul]
  calc
    _ = ‖f s‖*‖g t‖*(‖LZ N s t‖*height s t)*height s t^(1/8:ℝ) := by ring
    _ ≤ ‖f s‖*‖g t‖*(D*height s t^(1/8:ℝ)*(‖line s‖^2 * ‖line t‖^2))*
          height s t^(1/8:ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn s t)
        (by positivity)) (by positivity)
    _ = D*((‖f s‖*‖line s‖^2)*(‖g t‖*‖line t‖^2))*
          (height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by ring
    _ ≤ D*(A*B)*(height s t^(1/8:ℝ)*height s t^(1/8:ℝ)) := by
      gcongr
      · exact hf' s
      · exact hg' t
    _ = _ := by rw [split_powers _ hp,← mul_assoc]; rfl

lemma forced_growth : ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ r : ℕ, Squarefree r → r.Coprime N →
    ∀ s t : ℝ, ‖forcedResidue N r (shift N s) (shift N t)‖ ≤
      (residueCost * Real.sqrt smallPrimeConstant) * height s t^(1/8:ℝ) := by
  filter_upwards [single_growth,eventually_gt_atTop 1] with N hh hn
  intro he r hr hc s t
  have hs := (shift_pos hn s).le
  have ht := (shift_pos hn t).le
  have h := forced_norm he hr hc hs ht
  have h₀ : 0 ≤ smallPrimeConstant := by
    unfold smallPrimeConstant
    exact Finset.prod_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr.ne_zero
  have h' := h.trans (Real.sqrt_le_sqrt (div_le_self h₀ hr'))
  have hp := (hh s t).1
  have hk : (Kernel.single (shift N s) (shift N t)).Valid := ⟨hs,ht⟩
  rw [forcedResidue,norm_mul,norm_mul,residueCost,mul_right_comm _ (Real.sqrt _),
    mul_right_comm partCost]
  refine mul_le_mul ?_ h' (norm_nonneg _) ?_
  · exact mul_le_mul hp (Kernel.tail_norm hk _) (norm_nonneg _) ((norm_nonneg _).trans hp)
  · exact mul_nonneg ((norm_nonneg _).trans hp) tailConstant_pos.le

end SpectralChen.Mellin
end
end


/- MellinDominated.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory Real
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Four := Plane × Plane
abbrev planar : Measure Plane := volume.prod volume
abbrev fourfold : Measure Four := planar.prod planar

def twice (f : Plane → ℂ) := contour (fun s => contour (fun t => f (s,t)))
def four (f : Four → ℂ) := twice (fun p => twice (fun q => f (p,q)))
def scale₂ := (2*(π:ℂ))*(2*(π:ℂ))

lemma twice_eq {f : Plane → ℂ} (hf : Integrable f planar) :
    twice f = (∫ p, f p ∂planar) / scale₂ := by
  rw [twice,contour,integral_prod f hf,scale₂]
  simp only [contour,integral_div,div_div]

lemma four_eq {f : Four → ℂ} (hf : Integrable f fourfold) :
    four f = (∫ p, f p ∂fourfold) / (scale₂*scale₂) := by
  have he : (fun p => twice (fun q => f (p,q))) =ᵐ[planar]
      fun p => (∫ q, f (p,q) ∂planar)/scale₂ := by
    filter_upwards [hf.prod_right_ae] with p hp
    exact twice_eq hp
  have hi := (hf.integral_prod_left.div_const scale₂).congr he.symm
  rw [four,twice_eq hi,integral_congr_ae he,integral_div,integral_prod f hf,div_div]

variable {ι α : Type*} [MeasurableSpace α] {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

theorem normalized_dct {μ : Measure α} {F : ι → α → ℂ} {f : α → ℂ}
    {bound : α → ℝ} (hb : Integrable bound μ)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (he : ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ bound p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p)))
    (A : (α → ℂ) → ℂ) (d : ℂ)
    (hA : ∀ g, Integrable g μ → A g = (∫ p, g p ∂μ)/d) :
    Tendsto (fun i => A (F i)) l (𝓝 (A f)) := by
  have he' : ∀ᶠ i in l, ∀ᵐ p ∂μ, ‖F i p‖ ≤ bound p :=
    he.mono (fun _ h => .of_forall h)
  have hl' : ∀ᵐ p ∂μ, Tendsto (fun i => F i p) l (𝓝 (f p)) := .of_forall hl
  have ht := tendsto_integral_filter_of_dominated_convergence bound (.of_forall hm) he' hb hl'
  have hm' : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae l hm hl'
  have hf : Integrable f μ := hb.mono' hm' (.of_forall fun p =>
    le_of_tendsto (hl p).norm (he.mono fun _ hi => hi p))
  rw [hA f hf]
  apply (ht.div_const d).congr'
  filter_upwards [he'] with i he
  exact (hA _ (hb.mono' (hm i) he)).symm

theorem twice_dct {F : ι → Plane → ℂ} {f : Plane → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) planar)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * envelope p)
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => twice (F i)) l (𝓝 (twice f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct (envelope_integrable.const_mul C) hm hC hl twice scale₂
    (fun _ => twice_eq)

theorem four_dct {F : ι → Four → ℂ} {f : Four → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (F i) fourfold)
    (he : ∃ C : ℝ, ∀ᶠ i in l, ∀ p, ‖F i p‖ ≤ C * (envelope p.1 * envelope p.2))
    (hl : ∀ p, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto (fun i => four (F i)) l (𝓝 (four f)) := by
  obtain ⟨C,hC⟩ := he
  exact normalized_dct ((envelope_integrable.mul_prod envelope_integrable).const_mul C)
    hm hC hl four (scale₂*scale₂) (fun _ => four_eq)

lemma twice_mul (c : ℂ) (f : Plane → ℂ) : twice (fun p => c*f p) = c*twice f := by
  simp_rw [twice,contour_mul c]

lemma four_mul (c : ℂ) (f : Four → ℂ) : four (fun p => c*f p) = c*four f := by
  simp_rw [four,twice_mul c]

lemma four_split (f g : Plane → ℂ) :
    four (fun p => f p.1*g p.2) = twice f * twice g := by
  rw [four]
  simp_rw [twice_mul]
  rw [mul_comm,← twice_mul]
  congr 1
  funext p
  exact mul_comm _ _

end SpectralChen.Mellin
end
end


/- MellinMeasurable.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory

def M₀ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₀ N (shift N p.1) (shift N p.2)

def M₁ (N : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*K₁ N (shift N p.1) (shift N p.2)/singularSeries N

def MStar (N r : ℕ) (p : Plane) :=
  (Real.log N:ℂ)*KStar N r (shift N p.1) (shift N p.2)/singularSeries N

def M₂ (N : ℕ) (p : Four) := (Real.log N:ℂ)^2 *
  K₂ N (shift N p.1.1) (shift N p.1.2) (shift N p.2.1) (shift N p.2.2)/singularSeries N

lemma measurable_M₀ (N : ℕ) : StronglyMeasurable (M₀ N) := by
  have h : StronglyMeasurable (fun p : Plane => ∏' q, raw₀ N (shift N p.1) (shift N p.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₀ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₀ Bp B phase shift line
    split <;> fun_prop (disch := simp [q.prop.ne_zero])
  exact stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)

lemma measurable_M₁ (N : ℕ) : StronglyMeasurable (M₁ N) := by
  have h : StronglyMeasurable (fun p : Plane => K₁ N (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => raw₁ N (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₁ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_MStar (N r : ℕ) : StronglyMeasurable (MStar N r) := by
  have h : StronglyMeasurable (fun p : Plane => KStar N r (shift N p.1) (shift N p.2)) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Plane) => rawStar N r (shift N p.1) (shift N p.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    by_cases hr : q.val ∣ r <;> by_cases hn : q.val ∣ N <;>
      simp only [rawStar,raw₁,hr,hn,ite_true,ite_false,Bp,B,phase,shift,line] <;> fun_prop
  exact (stronglyMeasurable_const.mul h).mul (stronglyMeasurable_const
    (b := (singularSeries N : ℂ)⁻¹))

lemma measurable_M₂ (N : ℕ) : StronglyMeasurable (M₂ N) := by
  have h : StronglyMeasurable (fun p : Four => ∏' q, raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) := by
    refine StronglyMeasurable.tprod (L := SummationFilter.unconditional Nat.Primes)
      (f := fun q (p : Four) => raw₂ N (shift N p.1.1)
      (shift N p.1.2) (shift N p.2.1) (shift N p.2.2) q) ?_
    intro q
    apply Continuous.stronglyMeasurable
    unfold raw₂ Bp B phase shift line
    split <;> fun_prop
  exact (stronglyMeasurable_const.mul (stronglyMeasurable_const.mul h)).mul
    (stronglyMeasurable_const (b := (singularSeries N : ℂ)⁻¹))

def weight (f g : ℝ → ℂ) (p : Plane) := f p.1*g p.2

theorem weight_measurable {f g : ℝ → ℂ} (hf : Decay f) (hg : Decay g) :
    AEStronglyMeasurable (weight f g) planar :=
  (hf.integrable.mul_prod hg.integrable).aestronglyMeasurable

end SpectralChen.Mellin
end
end


/- MellinConvergence.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {n r : ι → ℕ}
  {f g u v : ℝ → ℂ} {m k : ℂ}

lemma weighted_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    {M : ι → Plane → ℂ} (hm : ∀ i, StronglyMeasurable (M i))
    (hb : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in l, ∀ s t : ℝ, ∃ z : ℂ,
      M i (s,t) = LZ (n i) s t * z ∧ ‖z‖ ≤ D * (height s t)^(1/8:ℝ))
    {a : Plane → ℂ} (hl : ∀ p, Tendsto (fun i => M i p) l (𝓝 (a p))) :
    Tendsto (fun i => twice (fun p => weight f g p * M i p)) l
      (𝓝 (twice (fun p => weight f g p * a p))) := by
  obtain ⟨C,_,hc⟩ := weighted_zeta hf hg
  obtain ⟨D,hd,hb'⟩ := hb
  apply twice_dct
  · exact fun i => (weight_measurable hf hg).mul (hm i).aestronglyMeasurable
  · refine ⟨D*C,?_⟩
    filter_upwards [h.eventually hc,hb'] with i hi hi'
    rintro ⟨s,t⟩
    obtain ⟨z,hz,hz'⟩ := hi' s t
    rw [hz,← mul_assoc,norm_mul]
    apply (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans
    rw [mul_left_comm,mul_assoc D C]
    exact mul_le_mul_of_nonneg_left (hi s t) hd
  · exact fun p => (hl p).const_mul _

lemma pull_two (c : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) := by
  rw [← show twice (fun p => weight f g p * F p) =
    contour (fun s => contour (fun t => f s * g t * F (s,t))) from rfl,← twice_mul]
  exact congrArg twice (funext fun _ => mul_left_comm _ _ _)

theorem I₀_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m) (h : Tendsto n l atTop) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₀ f g (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₀ (n i)) (fun _ => measurable_M₀ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1)] with i hi hn
      intro s t
      refine ⟨_,?_,(hi s t).2.2⟩
      rw [M₀,K₀_eq (by omega) (shift_pos hn s) (shift_pos hn t),LZ]
      ring) (fun p => K₀_limit h p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_two (f := f) (g := g) (Real.log (n i)) (fun p => K₀ (n i) (shift (n i) p.1) (shift (n i) p.2)))

lemma pull_div (c d : ℂ) (F : Plane → ℂ) :
    twice (fun p => weight f g p * (c * F p/d)) =
      c * contour (fun s => contour (fun t => f s * g t * F (s,t))) / d := by
  rw [mul_div_right_comm,← pull_two (f := f) (g := g) _ F]
  apply congrArg twice
  funext p
  ring

theorem I₁_limit (hf : Decay f) (hg : Decay g) (hp : Pair f g m)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ) * I₁ f g (n i)/singularSeries (n i)) l (𝓝 m) := by
  have hh := weighted_limit hf hg h (M := fun i => M₁ (n i)) (fun _ => measurable_M₁ _)
    (a := fun p => form p.1 p.2) (by
      refine ⟨residueCost,residueCost_pos.le,?_⟩
      filter_upwards [h.eventually single_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,(hi s t).2.1⟩
      rw [M₁,K₁_eq (by omega) he' (shift_pos hn s) (shift_pos hn t),LZ,
        ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => K₁_limit h he p.1 p.2)
  rw [show twice (fun p => weight f g p * form p.1 p.2) = m from hp.eval] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i)) (fun p => K₁ (n i) (shift (n i) p.1) (shift (n i) p.2)))

theorem IStar_limit (hf : Decay f) (hg : Decay g) (h : Tendsto n l atTop)
    (hr : Tendsto r l atTop)
    (he : ∀ᶠ i in l, 2 ∣ n i ∧ Squarefree (r i) ∧ (r i).Coprime (n i)) :
    Tendsto (fun i => (Real.log (n i):ℂ) * IStar f g (n i) (r i)/singularSeries (n i))
      l (𝓝 0) := by
  have hh := weighted_limit hf hg h (M := fun i => MStar (n i) (r i))
    (fun _ => measurable_MStar _ _) (a := fun _ => 0) (by
      refine ⟨_,mul_nonneg residueCost_pos.le (Real.sqrt_nonneg smallPrimeConstant),?_⟩
      filter_upwards [h.eventually forced_growth,h.eventually (eventually_gt_atTop 1),he]
        with i hi hn he'
      intro s t
      refine ⟨_,?_,hi he'.1 _ he'.2.1 he'.2.2 s t⟩
      rw [MStar,KStar,(forced_product (by omega) he'.1 he'.2.1.ne_zero he'.2.2
        (shift_pos hn s) (shift_pos hn t)).tprod_eq,LZ,← mul_assoc _ _ (singularSeries _ : ℂ),
        mul_div_cancel_right₀ _ (series_ne _)]
      ring) (fun p => KStar_limit h hr he p.1 p.2)
  rw [show twice (fun p => weight f g p * 0) = 0 by simp [twice,contour]] at hh
  exact hh.congr (fun i => pull_div (f := f) (g := g) (Real.log (n i)) (singularSeries (n i))
    (fun p => KStar (n i) (r i) (shift (n i) p.1) (shift (n i) p.2)))

end SpectralChen.Mellin
end
end


/- MellinFour.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

def twiceWeight (f g u v : ℝ → ℂ) (p : Four) :=
  weight f g p.1 * weight u v p.2

lemma M₂_weight {f g u v : ℝ → ℂ} (hf : Decay f) (hg : Decay g) (hu : Decay u) (hv : Decay v) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, 2 ∣ N → ∀ p : Four,
      ‖twiceWeight f g u v p * M₂ N p‖ ≤ C * (envelope p.1 * envelope p.2) := by
  obtain ⟨A,ha,ha'⟩ := weighted_zeta hf hg
  obtain ⟨B,hb,hb'⟩ := weighted_zeta hu hv
  refine ⟨residueCost*(A*B),?_⟩
  filter_upwards [ha',hb',double_growth,eventually_gt_atTop 1] with N haN hbN hr hn
  rintro he ⟨⟨s,t⟩,a,b⟩
  let k := Kernel.double (shift N s) (shift N t) (shift N a) (shift N b)
  have heq : twiceWeight f g u v ((s,t),(a,b)) * M₂ N ((s,t),(a,b)) =
      k.residue N * ((f s*g t*LZ N s t)*(u a*v b*LZ N a b)) := by
    change f s*g t*(u a*v b) * ((Real.log N:ℂ)^2 *
      K₂ N (shift N s) (shift N t) (shift N a) (shift N b)/singularSeries N) = _
    rw [K₂_eq (by omega) he (shift_pos hn s) (shift_pos hn t) (shift_pos hn a) (shift_pos hn b),
      ← mul_assoc _ _ (singularSeries _ : ℂ),mul_div_cancel_right₀ _ (series_ne _)]
    unfold k LZ
    ring
  rw [heq,norm_mul,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (hr s t a b) (by positivity))
  rw [Real.mul_rpow (height_pos _ _).le (height_pos _ _).le]
  have h := mul_le_mul (haN s t) (hbN a b)
    (by have := height_pos a b; positivity) ((by have := height_pos s t; positivity :
      0 ≤ ‖f s*g t*LZ N s t‖ * height s t^(1/8:ℝ)).trans (haN s t))
  apply le_trans _ ((mul_le_mul_of_nonneg_left h residueCost_pos.le).trans ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem I₂_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n : ι → ℕ} {f g u v : ℝ → ℂ} {m k : ℂ} (hf : Decay f) (hg : Decay g)
    (hu : Decay u) (hv : Decay v) (hp : Pair f g m) (hq : Pair u v k)
    (h : Tendsto n l atTop) (he : ∀ᶠ i in l, 2 ∣ n i) :
    Tendsto (fun i => (Real.log (n i):ℂ)^2 * I₂ f g u v (n i)/singularSeries (n i))
      l (𝓝 (m*k)) := by
  let F := fun i p => twiceWeight f g u v p * M₂ (n i) p
  let P := fun p : Plane => weight f g p * form p.1 p.2
  let Q := fun p : Plane => weight u v p * form p.1 p.2
  have hh : Tendsto (fun i => four (F i)) l (𝓝 (four (fun p => P p.1*Q p.2))) := by
    apply four_dct
    · intro i
      exact ((weight_measurable hf hg).comp_fst.mul
        (weight_measurable hu hv).comp_snd).mul (measurable_M₂ _).aestronglyMeasurable
    · obtain ⟨C,hC⟩ := M₂_weight hf hg hu hv
      exact ⟨C,(he.and (h.eventually hC)).mono fun _ hi => hi.2 hi.1⟩
    · intro p
      have ht := (K₂_limit h he p.1.1 p.1.2 p.2.1 p.2.2).const_mul (twiceWeight f g u v p)
      rw [show P p.1*Q p.2 = twiceWeight f g u v p *
        (form p.1.1 p.1.2 * form p.2.1 p.2.2) by unfold P Q twiceWeight; ring]
      exact ht
  rw [four_split P Q,show twice P = m from hp.eval,show twice Q = k from hq.eval] at hh
  apply hh.congr
  intro i
  let G := fun p : Four => twiceWeight f g u v p * K₂ (n i)
    (shift (n i) p.1.1) (shift (n i) p.1.2) (shift (n i) p.2.1) (shift (n i) p.2.2)
  change four (F i) = (Real.log (n i):ℂ)^2 * four G / singularSeries (n i)
  rw [mul_div_right_comm,← four_mul]
  apply congrArg four
  funext p
  unfold F G M₂
  ring

end SpectralChen.Mellin
end
end

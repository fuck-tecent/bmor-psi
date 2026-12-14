import Conjectures.Goldbach.ZwsSharp.SamplingAE
import Conjectures.Goldbach.ZwsSharp.SamplingBound
import Conjectures.Goldbach.ZwsSharp.SamplingTracks
import Conjectures.Goldbach.ZwsSharp.ShapeBoxSquares
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: ShapeBoxTail, ShapeBoxEstimate, ShapeBox, ShapeBoxLayers, ShapeBoxAssembly, SamplingTheorem. Grouped and scoped for this proof. -/
/- ShapeBoxTail.lean -/
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def remainder (i N L : ℕ) (F : Form) (m : ℕ) :=
  sample i F N m - approximation i N L F m

private theorem weighted_sum {f g : ℕ → ℝ}
    (hf : ∀ m ∈ center N, |f m| ≤ C / L + if Bad i N m then budget i C else 0)
    (hc : 1 ≤ C)
    (hg : ∀ m ∈ center N, 0 ≤ g m ∧ g m ≤ W^3) :
    (∑ m ∈ center N, |f m| * g m) ≤
      (C/L) * (∑ m ∈ center N, g m) + budget i C * ((badSet i N).card * W^3) := by
  have hn := (zero_le_one.trans hc).trans (budget_ge i hc)
  refine (sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hf m hm) (hg m hm).1).trans ?_
  simp only [add_mul,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (sum_le_sum fun m hm => (hg m (mem_filter.mp hm).1).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; rfl)

theorem frame_eight (h : Frame N Z W) : (1+log N)^8 ≤ Z^2 := by
  rw [show 8 = 4*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h.hsum 2

theorem size_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    size N (remainder i N L F) ≤ (C+budget i C) * N / Z^3 := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun _ => 1)
    (fun _ _ => ⟨zero_le_one,one_le_pow₀ h.wone⟩)
  simp only [mul_one,sum_const,nsmul_eq_mul] at ht
  have hs : ((center N).card:ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card (show center N ⊆ range N from filter_subset _ _)).trans_eq
      (card_range N))
  exact ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hs (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (small_set h hr) (hn.trans (budget_ge _ hb)))).trans_eq (by ring))

theorem shifted_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    shifted N (remainder i N L F) ≤ (C+budget i C) * N / Z := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have hs : center N ⊆ Icc 1 N := fun m hm => mem_Icc.mpr
    ⟨(center_gt_one (by omega) hm).le,(mem_center.mp hm).1.le⟩
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun m => tau (N-m)^3)
    (fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs (reflect_center hm))
      exact ⟨pow_nonneg (tau_nonneg _) _,pow_le_pow_left₀ (tau_nonneg _) (h.ht _ h₁ h₂) _⟩)
  have hu : (∑ m ∈ center N, tau (N-m)^3) ≤ N * Z^2 := by
    refine (reflect_sum N (fun _ m => tau m ^ 3)).le.trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => pow_nonneg (tau_nonneg _) _)).trans ?_
    exact (tau_moment N 3).trans (mul_le_mul_of_nonneg_left (frame_eight h) (Nat.cast_nonneg _))
  have hv := (small_set h hr).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz
    (le_self_pow₀ h.zone (by decide : (3:ℕ) ≠ 0)))
  refine ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hu (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _) (by positivity))
    (mul_le_mul_of_nonneg_left hv (hn.trans (budget_ge _ hb)))).trans_eq ?_)
  field_simp

theorem remainder_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q) :
    weightedError S (remainder i N L F) 2 ≤ 3 * (C+budget i C) * N / Z := by
  have hz := h.zpos
  refine (weighted_le (by omega) S _).trans ?_
  refine (add_le_add (shifted_bound hN h hr hl hf hc) (mul_le_mul
    (mul_le_mul_of_nonneg_left (size_bound hN h hr hl hf hc) (by norm_num : (0:ℝ) ≤ 2))
    (frame_eight h) (by positivity) ?_)).trans_eq ?_
  · have hn := zero_le_one.trans hc.pos
    have := hn.trans (budget_ge i hc.pos)
    positivity
  field_simp
  ring

end SpectralChen.ShapeBox
end
end


/- ShapeBoxEstimate.lean -/
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real Filter
open scoped Classical Topology

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def allowance (i : ℕ) (C : ℝ) (F : Form) :=
  |F [1]| + 1 + 3*(C+budget i C)

theorem allowance_pos (hf : Control F (i+1) C) : 0 < allowance i C F := by
  have hn := zero_le_one.trans hf.pos
  have := hn.trans (budget_ge i hf.pos)
  unfold allowance
  positivity

theorem box_sum (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q)
    (he : ∀ f, IsBox N (δ i) (budget i C) f → weightedError S f 2 ≤ (N:ℝ) / Z^5) :
    weightedError S (sample i F N) 2 ≤ allowance i C F * N / Z := by
  let L := ⌊Z^3⌋₊ + 1
  have hz := h.zpos
  have hl : Z^3 ≤ (L:ℝ) := by
    rw [show L = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hl' : ((L+1:ℕ):ℝ) ≤ Z^4 := by
    simp only [L,Nat.cast_add,Nat.cast_one]
    have hb : 1 ≤ Z^3 := one_le_pow₀ h.zone
    have ha := mul_le_mul_of_nonneg_left h.hz (pow_pos hz 3).le
    linarith only [Nat.floor_le (pow_pos hz 3).le,hb,ha]
  have h₁ : weightedError S (total i N L F) 2 ≤ (N:ℝ) / Z := by
    refine (weighted_family S _ (range (L+1)) (fun k => piece i N L k F)
      (fun m hm => total_eq i L F (by omega) hm) 2).trans ?_
    refine (sum_le_sum fun k _ => he _ (piece_shape (by omega) hc k L)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    refine (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (N:ℝ)/Z^5)).trans_eq ?_
    field_simp
  have h₂ := he _ (prime_box hN i (hc.pos.trans (budget_ge _ hc.pos)))
  have h₃ := h₂.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hz
    (le_self_pow₀ h.zone (by decide : (5:ℕ) ≠ 0)))
  have h₄ := remainder_bound hN h hr hl hf hc S
  have h₅ := weighted_add S (fun m => F [1] * single 0 N m) (total i N L F)
  rw [weighted_smul] at h₅
  have h₆ := h₅.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) h₁)
  have h₇ := weighted_add S (approximation i N L F) (remainder i N L F)
  have hid : (fun m => approximation i N L F m + remainder i N L F m) = sample i F N := by
    funext m
    rw [remainder,add_sub_cancel]
  rw [hid] at h₇
  exact h₇.trans ((add_le_add h₆ h₄).trans_eq (by unfold allowance; ring))

theorem estimate (h : Uniform) (i : ℕ) (hf : Stable F) {c : ℝ}
    (hm : ∀ᶠ N in evenInfinity, size N (sample i F N) ≤ c * volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ c) ∧
      Tendsto (normError (error (sample i F) r E)) evenInfinity (𝓝 0) := by
  obtain ⟨b,hb⟩ := hf.bound (i+1)
  obtain ⟨D,S,ht,he⟩ := h 50 2 (δ i) (budget i b) (δ_pos i) (hb.pos.trans (budget_ge _ hb.pos))
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (sample i F N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
  have hpow := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp hl
  apply bounded_zero ((tendsto_const_nhds (x:=2 * allowance i b F)).div_atTop hpow)
  filter_upwards [he.filter_mono hi,(frame_eventually (δ_pos i) 10 (by decide)).filter_mono hi,
    eventually_even_ge 1024] with N hN hh hn
  have hs := box_sum hn hh (frame_square i hh) hf hb (S N)
    (by rw [← pow_mul]; exact hN)
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (singularSeries_lower N)) (by positivity)
  change |weightedError (S N) (sample i F N) 2 / H N| ≤ 2 * allowance i b F / log N^8
  have hv := H_pos (show 2 ≤ N by omega)
  rw [abs_of_nonneg (by unfold weightedError; positivity)]
  refine (div_le_div₀ (by have := allowance_pos hb; positivity) hs (by positivity) hu).trans_eq ?_
  field_simp

end SpectralChen.ShapeBox
end
end


/- ShapeBox.lean -/
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes Filter Finset Real
open scoped Classical Topology

structure Masses : Prop where
  bSq : ∀ i, Tendsto (mass (bTest i)) evenInfinity (𝓝 (shapeSections.bSq i))
  vSq : ∀ i, Tendsto (mass (vTest i)) evenInfinity (𝓝 (shapeSections.vSq i))
  cost : ∀ i, Tendsto (mass (costTest i)) evenInfinity (𝓝 (shapeSections.paid i))
  high : ∀ i, Tendsto (mass (highTest i)) evenInfinity (𝓝 (shapeSections.high i))
  linear : ∀ i, ∃ x, Tendsto (mass (gTest i)) evenInfinity (𝓝 x)

theorem size_le {f : Sample} {x : ℝ} (hm : Tendsto (mass f) evenInfinity (𝓝 x))
    (hp : ∀ N m, 0 ≤ f N m) :
    ∀ᶠ N in evenInfinity, size N (f N) ≤ (x+1)*volume N := by
  filter_upwards [hm.eventually (gt_mem_nhds (show x < x+1 by linarith)),eventually_even_ge 2]
    with N hN hn
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold volume
    positivity
  simp only [size,abs_of_nonneg (hp _ _)]
  exact ((div_lt_iff₀ hv).mp hN).le

theorem distribution (h : Uniform) {F : Form} (hf : Stable F)
    {i : ℕ} {x : ℝ} {f : Sample} (he : sample i F = f)
    (hp : ∀ N m, 0 ≤ f N m) (hm : Tendsto (mass f) evenInfinity (𝓝 x)) :
    Distribution f x := by
  subst f
  obtain ⟨r,E,hr,ha,he⟩ := estimate h i hf (size_le hm hp)
  exact ⟨hm,r,E,x+1,hr,ha,he⟩

theorem prime_distribution (h : Uniform)
    (hm : Tendsto (mass primes) evenInfinity (𝓝 1)) : Distribution primes 1 := by
  have hp (N m) : 0 ≤ primes N m := by
    unfold primes primeWeight
    split <;> norm_num
  have hf : ∀ᶠ N in evenInfinity, IsFamily N (δ 0) 1 0 (primes N) := by
    filter_upwards [eventually_even_ge 1024] with N hN
    refine ⟨{0},fun _ => single 0 N,by simp,fun _ _ => prime_box hN 0 le_rfl,?_⟩
    intro m hm'
    have hmem : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨by
      have := center_gt_one (by omega) hm'
      omega,(mem_center.mp hm').1.le⟩
    simp [primes,primeWeight,single,hmem]
  obtain ⟨r,E,hr,ha,he⟩ := h.estimate primes (δ_pos 0) le_rfl hf (size_le hm hp)
  exact ⟨hm,r,E,1+1,hr,ha,he⟩

theorem progressions (h : Uniform) (hp : Distribution primes 1)
    (hm : Masses) : ProgressionEstimates := by
  have hs (N) : 1 ≤ (reflectedWaves N).s := Wave.ratio_ge
  refine ⟨hp,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · apply distribution h stable_B.square (i:=i) rfl _ (hm.bSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_V.square (i:=i) rfl _ (hm.vSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_paid (sample_paid i) _ (hm.cost i)
    intro N m
    unfold costTest restrictTo
    split
    · exact add_nonneg ((reflectedWaves N).G_nonneg _ (hs N)) ((reflectedWaves N).G₂_nonneg _)
    exact le_rfl
  · apply distribution h stable_high (sample_high i) _ (hm.high i)
    intro N m
    unfold highTest restrictTo
    split_ifs <;> positivity
  obtain ⟨x,hx⟩ := hm.linear i
  refine ⟨x,distribution h stable_linear (sample_linear i) ?_ hx⟩
  intro N m
  unfold gTest restrictTo
  split
  · exact (reflectedWaves N).G_nonneg _ (hs N)
  exact le_rfl

end SpectralChen.ShapeBox
end
end


/- ShapeBoxLayers.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter Finset MeasureTheory
open scoped Classical Topology

theorem center_pool {N n : ℕ} (hn : 5 ≤ N) :
    pool n N 1 = (center N).filter (fun m =>
      m.primeFactorsList.Nodup ∧ m.primeFactorsList.length = n+1) := by
  ext m
  simp only [pool,mem_filter,mem_Icc,mul_one,one_mul,mem_center]
  constructor
  · rintro ⟨_,hd,hl,hc,h₁,h₂⟩
    exact ⟨⟨by omega,h₁,h₂,hc⟩,hd,hl⟩
  rintro ⟨⟨hm,h₁,h₂,hc⟩,hd,hl⟩
  exact ⟨⟨by omega,by omega⟩,hd,hl,hc,h₁,h₂⟩

def finiteLimit (F : Form) (j : ℕ) :=
  ∑ n ∈ range (j+1), ∫ r, layerFunction F j n r ∂cube n

theorem add_layers (F : Form) (j : ℕ) {N : ℕ} (hn : 5 ≤ N) :
    mass (sample j F) N = ∑ n ∈ range (j+1), layerMean F j n N := by
  have he : normFactor N 1 = (Matrix.volume N)⁻¹ := by
    simp [normFactor,Matrix.volume]
  simp only [layerMean,center_pool hn,sum_filter,← mul_sum]
  rw [Matrix.mass,he,div_eq_inv_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  by_cases hc : compactRow j N m
  · have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one hn hm))
    have hl := hc.2.1
    rw [sum_eq_single_of_mem (m.primeFactorsList.length-1) (mem_range.mpr (by omega))]
    · simp [hc.1,Nat.sub_add_cancel hp]
    intro k _ hk
    simp [show m.primeFactorsList.length ≠ k+1 by omega]
  simp [sample,restrictTo,hc]

theorem LayerLaw.limit (h : LayerLaw) {F : Form} (hf : Stable F) (j : ℕ) :
    Tendsto (mass (sample j F)) evenInfinity (𝓝 (finiteLimit F j)) := by
  have ht : Tendsto (fun N => ∑ n ∈ range (j+1), layerMean F j n N)
      atTop (𝓝 (finiteLimit F j)) :=
    tendsto_finsetSum _ (fun n hn => (h F hf j n (Nat.le_of_lt_succ (mem_range.mp hn))).2)
  refine (ht.mono_left (show evenInfinity ≤ (atTop : Filter ℕ) from inf_le_left)).congr' ?_
  filter_upwards [eventually_even_ge 5] with N hN
  exact (add_layers F j hN).symm

theorem section_eq (j : ℕ) (F : Form) (hi : Integrable (liftShape 1 F) law) :
    sectionMean j (liftShape 1 F) = finiteLimit F j := by
  have hp := hi.indicator (measurable_compactSet j)
  rw [sectionMean,← integral_indicator (measurable_compactSet j)]
  unfold law at hp ⊢
  rw [integral_sum_measure hp]
  have he (n : ℕ) :
      (∫ w, (compactSet j).indicator (liftShape 1 F) w ∂(cube n).map (Prod.mk n)) =
        ∫ r, layerFunction F j n r ∂cube n := by
    have hm : MeasurableEmbedding (Prod.mk n : Stream → Shape.Sample) :=
      MeasurableEmbedding.prodMk_left n MeasurableEmbedding.id
    rw [hm.integral_map]
    rfl
  simp_rw [he]
  refine tsum_eq_sum (s:=range (j+1)) ?_
  intro n hn
  have ht : ¬ n ≤ j := by rw [mem_range] at hn; omega
  simp [layerFunction,compactSet,ht]

theorem prime_layer (h : LayerLaw) :
    Tendsto (mass primes) evenInfinity (𝓝 1) := by
  have hs : finiteLimit (fun _ => 1) 0 = 1 := by
    norm_num [finiteLimit,layerFunction,compactSet,Shape.lengths,liftShape,Shape.residual,cube]
  rw [← hs]
  refine (h.limit (Stable.const 1) 0).congr' ?_
  filter_upwards [eventually_even_ge 1024] with N hN
  apply congrArg (· / Matrix.volume N)
  apply sum_congr rfl
  intro m hm
  have he : compactRow 0 N m ↔ m.Prime := by
    refine ⟨fun hc => prime_iff_length.mpr ?_,primes_compact hN hm⟩
    have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr
      (center_gt_one (by omega) hm))
    have := hc.2.1
    omega
  simp [sample,restrictTo,primes,primeWeight,he]

end SpectralChen.Sampling
end
end


/- ShapeBoxAssembly.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter MeasureTheory
open scoped Classical Topology

theorem square_lift (F : Form) :
    (fun w => wave F w ^ 2) = liftShape 1 (fun l => F l ^ 2) := by
  ext w
  rw [wave,div_pow,Real.sq_sqrt (residual_nonneg zero_lt_one w),div_eq_inv_mul,liftShape]

theorem cost_form : paid = rowShape := by
  funext l
  simp only [paid,linear,rowShape]
  split
  · rw [← gain_eq,charge,penalty,gain,root]
    ring
  ring

theorem square_mass (h : LayerLaw) {F : Form} (hf : Stable F) (hi : MemLp (wave F) 2 law)
    (j : ℕ) :
    Tendsto (Matrix.mass (sample j (fun l => F l ^ 2))) evenInfinity
      (𝓝 (sectionMean j (fun w => wave F w ^ 2))) := by
  have hp := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  rw [square_lift] at hp ⊢
  rw [section_eq _ _ hp]
  exact h.limit hf.square j

theorem LayerLaw.masses (h : LayerLaw) : Masses := by
  constructor
  · exact square_mass h stable_B mem_B
  · exact square_mass h stable_V mem_V
  · intro j
    have hi := rowCost_integrable
    rw [Shape.rowCost_eq,← cost_form] at hi
    change Tendsto (Matrix.mass (costTest j)) evenInfinity (𝓝 (sectionMean j rowCost))
    rw [Shape.rowCost_eq,← cost_form,section_eq _ _ hi,← sample_paid]
    exact h.limit stable_paid j
  · intro j
    have hi := longCost_integrable
    rw [longCost_eq] at hi
    change Tendsto (Matrix.mass (highTest j)) evenInfinity (𝓝 (sectionMean j longCost))
    rw [longCost_eq,section_eq _ _ hi,← sample_high]
    exact h.limit stable_high j
  · intro j
    rw [← sample_linear]
    exact ⟨_,h.limit stable_linear j⟩

theorem LayerLaw.primes (h : LayerLaw) (hu : Boxes.Uniform) :
    Distribution Matrix.primes 1 :=
  prime_distribution hu (prime_layer h)

theorem LayerLaw.progressions (h : LayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  ShapeBox.progressions hu (h.primes hu) h.masses

theorem ExtraLayerLaw.progressions (h : ExtraLayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  (layers_of_extra h).progressions hu

end SpectralChen.Sampling
end
end


/- SamplingTheorem.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Shape ShapeBox
open scoped Topology Classical

theorem extra_layers : ExtraLayerLaw := by
  intro F hf j n hj
  have hl := path_limit hf hj
  obtain ⟨B,hB⟩ := observations_bounded hf j n hj
  have hm (N : ℕ) : AEStronglyMeasurable (observation F j n N) (cube (n+1)) :=
    (readout_integrable n N 1 _).1.aestronglyMeasurable
  have hi : Integrable (fun _ => B) (cube (n+1)) := integrable_const _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,?_⟩
  · filter_upwards [hl] with r hr
    exact le_of_tendsto hr.norm (hB.mono (fun _ hb => hb r))
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) (Eventually.of_forall hm)
    (hB.mono (fun _ hb => Eventually.of_forall hb)) hi hl
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact exact_mean n hN one_pos _

theorem layers : LayerLaw := layers_of_extra extra_layers

end SpectralChen.Sampling
end
end

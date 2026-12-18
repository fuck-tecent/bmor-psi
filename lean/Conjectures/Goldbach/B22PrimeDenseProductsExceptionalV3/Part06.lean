import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part05

namespace B22V3Proof

/- Source unit HighBins.lean -/
section UnitHighBins
noncomputable section
namespace B22V2
open Finset Filter
open scoped Classical

def freqBin (n B i : ℕ) := (highTurns n B).filter (fun k => Nat.log 2 (turnSize k) = i)
def qBin (P : Finset ℕ) (j : ℕ) := P.filter (fun q => Nat.log 2 q = j)

lemma qBin_sub {P : Finset ℕ} {n : ℕ} (hP : P ⊆ Icc 1 (B₂ n)) (j : ℕ) :
    qBin P j ⊆ Icc 1 (binCap n j) :=
  fun _ hq => mem_Icc.mpr ⟨(mem_Icc.mp (hP (mem_filter.mp hq).1)).1,
    (bin_bound (hP (mem_filter.mp hq).1) (mem_filter.mp hq).2).1⟩

lemma freqBin_data {n B i : ℕ} {k : GateFreq n} (hk : k ∈ freqBin n B i) :
    H n*logs n^B ≤ (turnSize k:ℝ) ∧ 1 ≤ turnSize k ∧
      (2:ℝ)^i ≤ turnSize k ∧ (turnSize k:ℝ) ≤ 2*(2:ℝ)^i := by
  have h := not_le.mp (mem_filter.mp (mem_filter.mp hk).1).2
  have h' := logs_pos n
  have hp : 1 ≤ turnSize k := by
    exact_mod_cast (show (0:ℝ) < turnSize k from lt_of_le_of_lt (by positivity) h)
  exact ⟨h.le,hp,bin_both hp (mem_filter.mp hk).2⟩

lemma high_bin {F : ℝ → ℂ} (hF : ContPeriod F) {n G B : ℕ} (hn : 1 ≤ n) (hg : G ≤ n)
    (hh : (H n:ℝ)*B₂ n/n ≤ 1/logs n^B) (i j : ℕ) :
    turnPrice F G n (freqBin n B i) (qBin (Icc 1 (B₂ n)) j) ≤
      1000/logs n^B * unitMass (fun t => ‖F t‖) := by
  have hl := logs_pos n
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu := hF.norm.unit_nonneg
  rcases (freqBin n B i).eq_empty_or_nonempty with h | h
  · simp only [h,turnPrice,sum_empty,sum_const_zero]
    positivity
  obtain ⟨k₀,hk₀⟩ := h
  have hi := (freqBin_data hk₀).1.trans (freqBin_data hk₀).2.2.2
  have ha : (H n:ℝ) ≤ 2*(2:ℝ)^i :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (logs_ge _) (n := B))).trans hi
  have hb : (H n:ℝ)*binCap n j/n ≤ 1/logs n^B :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (binCap_le n j))
      (Nat.cast_nonneg _)) hp.le).trans hh
  have hP : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have he := high_price (Nat.cast_nonneg (H n)) (by positivity : (0:ℝ)<2^i)
    hP (Nat.cast_nonneg (binCap n j)) hp (pow_pos hl B) hi (binCap_twice n j) hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hu)
  have hs : qBin (Icc 1 (B₂ n)) j ⊆ Icc 1 (B₂ n) := filter_subset _ _
  apply price_packing (X := 1/(2:ℝ)^i) (Y := 1/(2:ℝ)^i * (7*H n/(2:ℝ)^j))
      (R := 4*(2:ℝ)^i/n) hF hn hs (qBin_sub (fun _ h => h) j) (by positivity)
      _ (by positivity) _ (by positivity)
  · intro q hq
    have hq' := (bin_both (mem_Icc.mp (hs hq)).1 (mem_filter.mp hq).2).1
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hq') (by positivity)
  · intro q hq k hk
    refine (add_le_add (turn_bound hn k) (width_basic (mem_Icc.mp (hs hq)).1 n)).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(freqBin_data hk).2.2.2]) hp.le
  · intro k hk
    obtain ⟨_,hk',hl',_⟩ := freqBin_data hk
    exact (swing_high hg k hk').trans (one_div_le_one_div_of_le (by positivity) hl')

end B22V2
end
end UnitHighBins

/- Source unit HighDone.lean -/
section UnitHighDone
noncomputable section
namespace B22V2
open Finset
open scoped Classical

lemma price_by_q {n : ℕ} (hn : 1 ≤ n) {P : Finset ℕ} (hs : P ⊆ Icc 1 (B₂ n))
    (F : ℝ → ℂ) (G : ℕ) (D : Finset (GateFreq n)) :
    turnPrice F G n D P = ∑ j ∈ logRange n, turnPrice F G n D (qBin P j) := by
  have hm : ∀ q ∈ P, Nat.log 2 q ∈ logRange n := fun q hq => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_Icc.mp (hs hq)).2.trans (B₂_small hn))))
  exact (sum_fiberwise_of_maps_to hm _).symm

lemma price_by_turn (F : ℝ → ℂ) (G n B : ℕ) (P : Finset ℕ) :
    turnPrice F G n (highTurns n B) P =
      ∑ i ∈ logRange n, turnPrice F G n (freqBin n B i) P := by
  have hm (k : GateFreq n) (_ : k ∈ highTurns n B) : Nat.log 2 (turnSize k) ∈ logRange n :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (turn_size_le k)))
  unfold turnPrice
  rw [sum_comm (s := logRange n)]
  exact sum_congr rfl fun _ _ => (sum_fiberwise_of_maps_to hm _).symm

lemma sum_log_bound {n : ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, f i ≤ C) :
    (∑ i ∈ logRange n, f i) ≤ 2*logs n*C := by
  refine (sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (logRange_size _) hc

theorem price_high {F : ℝ → ℂ} (hF : ContPeriod F) {n G B : ℕ} (hn : 1 ≤ n) (hg : G ≤ n)
    (hh : (H n:ℝ)*B₂ n/n ≤ 1/logs n^B) :
    turnPrice F G n (highTurns n B) (Icc 1 (B₂ n)) ≤
      4000*logs n^2/logs n^B * unitMass (fun t => ‖F t‖) := by
  rw [price_by_turn]
  have hl := logs_pos n
  have hu := hF.norm.unit_nonneg
  let C := 1000/logs n^B * unitMass (fun t => ‖F t‖)
  have hc : 0 ≤ C := by unfold C; positivity
  have hh' (i : ℕ) : turnPrice F G n (freqBin n B i) (Icc 1 (B₂ n)) ≤ 2*logs n*C := by
    rw [price_by_q hn (fun _ h => h)]
    exact sum_log_bound hc (high_bin hF hn hg hh i)
  exact (sum_log_bound (by positivity) hh').trans (le_of_eq (by unfold C; ring))

end B22V2
end
end UnitHighDone

/- Source unit Smooth38Fourier.lean -/
section UnitSmooth38Fourier
/- Connect the pointwise Fourier integral on L¹ ∩ L² with the L² isometry.
   We test against compact smooth functions, using the distribution pairing. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory SchwartzMap FourierTransform
open scoped ContDiff

abbrev Hilbert := Lp (α := ℝ) ℂ 2
def energy (f : ℝ → ℂ) := ∫ x, ‖f x‖^2

lemma lp_energy (F : Hilbert) : energy F = ‖F‖^2 := by
  simpa only [energy, real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) F F).symm

lemma integrable_energy {f : ℝ → ℂ} (hf : MemLp f 2) : Integrable fun x => ‖f x‖^2 :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

lemma lp_pair (F : Hilbert) (g : 𝓢(ℝ, ℂ)) :
    (∫ t, 𝓕 g t * F t) = ∫ y, g y * (𝓕 F : Hilbert) y := by
  have he := congrArg (fun T : 𝓢'(ℝ, ℂ) => T g) (Lp.fourier_toTemperedDistribution_eq F)
  simpa only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,
    smul_eq_mul] using he

lemma mem_pair {f : ℝ → ℂ} (h : MemLp f 2) (g : 𝓢(ℝ, ℂ)) :
    (∫ t, 𝓕 g t * f t) = ∫ y, g y * (𝓕 (h.toLp f) : Hilbert) y := by
  rw [← lp_pair]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with t ht
  rw [ht]

lemma point_pair {f : ℝ → ℂ} (h : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ t, 𝓕 g t * f t) = ∫ y, g y * (𝓕 f) y := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable h

lemma point_eq_lp {f : ℝ → ℂ} (h : Integrable f) (hf : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hf.toLp f) : Hilbert) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner h
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num)) ?_
  intro a ha hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ a) := hs.comp_left rfl
  have ha' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ a) := Complex.ofRealCLM.contDiff.comp ha
  let g := hs'.toSchwartzMap ha'
  simp_rw [Complex.real_smul]
  exact (point_pair h g).symm.trans (mem_pair hf g)

lemma mem_energy {f : ℝ → ℂ} (hf : MemLp f 2) :
    energy (𝓕 (hf.toLp f) : Hilbert) = energy f := by
  rw [lp_energy,Lp.norm_fourier_eq,← lp_energy]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht]

theorem point_plancherel {f : ℝ → ℂ} (h : Integrable f) (hf : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ energy (𝓕 f) = energy f := by
  have he := point_eq_lp h hf
  refine ⟨(Lp.memLp (𝓕 (hf.toLp f) : Hilbert)).ae_eq he.symm, ?_⟩
  rw [← mem_energy hf]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end B22Smooth
end
end UnitSmooth38Fourier

/- Source unit Smooth54Weight.lean -/
section UnitSmooth54Weight
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set B22Gamma

def fall (T t : ℝ) := 1 / (1 + |t|/T)^2
lemma fall_pos {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 < fall T t := by unfold fall; positivity
lemma fall_cont {T : ℝ} (hT : 0 < T) : Continuous (fall T) := by
  unfold fall
  exact continuous_const.div ((continuous_const.add
    (continuous_id.abs.div_const _)).pow 2) (fun t => by change (1+|t|/T)^2 ≠ 0; positivity)

end B22Smooth
end
end UnitSmooth54Weight

/- Source unit Smooth54Transform.lean -/
section UnitSmooth54Transform
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set Filter B22Gamma
open scoped Topology


def lOne (T V : ℝ) (X : ℝ → ℂ) := ∫ t in -V..V, fall T t * ‖X t‖

variable {X Y : ℝ → ℂ} {T t u B C a b V : ℝ}

lemma lOne_nn (hT : 0 < T) (hV : 0 ≤ V) (X : ℝ → ℂ) : 0 ≤ lOne T V X :=
  intervalIntegral.integral_nonneg (neg_le_self hV)
    (fun t _ => mul_nonneg (fall_pos hT t).le (norm_nonneg (X t)))

end B22Smooth
end
end UnitSmooth54Transform

/- Source unit Smooth54Decay.lean -/
section UnitSmooth54Decay
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set Filter B22Gamma
open scoped Topology ContDiff

def phase (w y : ℝ) : ℂ := Complex.exp (-(w:ℂ)*y*Complex.I)
def dy (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := fderiv ℝ F p ((0,1) : ℝ × ℝ)

structure Regular (F : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  left : ∀ l, (fun y => F (l,y)) =ᶠ[𝓝 (-1)] fun _ => 0
  right : ∀ l, (fun y => F (l,y)) =ᶠ[𝓝 2] fun _ => 0

variable {F : ℝ × ℝ → ℂ}

lemma phase_unit (w y : ℝ) : ‖phase w y‖ = 1 := by
  simpa [phase] using Complex.norm_exp_ofReal_mul_I (-w*y)

lemma phase_deriv (w y : ℝ) :
    HasDerivAt (phase w) (phase w y * (-(w:ℂ)*Complex.I)) y := by
  unfold phase
  simpa using ((((hasDerivAt_id' y).ofReal_comp).const_mul
    (-(w:ℂ))).mul_const Complex.I).cexp

lemma Regular.slice_hasDerivAt (h : Regular F) (l y : ℝ) :
    HasDerivAt (fun x => F (l,x)) (dy F (l,y)) y := by
  exact ((h.smooth.differentiable (by simp)) (l,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y l).prodMk (hasDerivAt_id' y))

lemma Regular.dy (h : Regular F) : Regular (B22Smooth.dy F) := by
  have hm : ContDiff ℝ ∞ (fderiv ℝ F) := h.smooth.fderiv_right (by simp)
  have hd (l : ℝ) : (fun y => B22Smooth.dy F (l,y)) =
      deriv (fun y => F (l,y)) := funext fun y => (h.slice_hasDerivAt l y).deriv.symm
  refine ⟨hm.clm_apply contDiff_const, fun l => ?_, fun l => ?_⟩
  · rw [hd]
    simpa only [deriv_const'] using (h.left l).deriv
  · rw [hd]
    simpa only [deriv_const'] using (h.right l).deriv

lemma Regular.bound (h : Regular F) :
    ∃ B : ℝ, 0 < B ∧ ∀ l ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 2, ‖F (l,y)‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 2) h.smooth.continuous.continuousOn
  exact ⟨|B|+1, by positivity, fun l hl y hy => (hB _ ⟨hl,hy⟩).trans
    ((le_abs_self B).trans (le_add_of_nonneg_right (by norm_num)))⟩

end B22Smooth
end
end UnitSmooth54Decay

/- Source unit Smooth54Scale.lean -/
section UnitSmooth54Scale
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set Filter B22Gamma
open scoped Topology ContDiff

/-- Zero extension of any smooth compact cutoff in the stated interval.
    No plateau assumption is needed for the oscillatory bound. -/
structure Cutoff (W : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ W
  outside : ∀ x, x < 1/2 ∨ 5 < x → W x = 0

def Phi (W : ℝ → ℂ) (s t : ℝ) :=
  ∫ x in Ioi (0:ℝ), W x * Complex.exp ((↑(2*Real.pi*s*x : ℝ):ℂ)*Complex.I) *
    power x t / (x:ℂ)

def logPhi (W : ℝ → ℂ) (l t s : ℝ) :=
  ∫ y in (-1:ℝ)..2, W (Real.exp y) * phase t y *
    Complex.exp ((↑(l*Real.exp y*s : ℝ):ℂ)*Complex.I)

variable {W : ℝ → ℂ} {l : ℝ}

lemma exp_left : Real.exp (-1) < 1/2 := by
  rw [Real.exp_neg,← one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]

lemma exp_right : 5 < Real.exp 2 := by
  have h : (3:ℝ)/2 ≤ Real.exp (1/2) := by linarith [Real.add_one_le_exp ((1:ℝ)/2)]
  have h₁ : (9:ℝ)/4 ≤ Real.exp 1 := by
    rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
    nlinarith
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith

lemma Cutoff.log_outside (h : Cutoff W) {y : ℝ} (hy : y ∉ Ioc (-1:ℝ) 2) :
    W (Real.exp y) = 0 := by
  apply h.outside
  by_cases ha : -1 < y
  · exact Or.inr (exp_right.trans (Real.exp_lt_exp.mpr (lt_of_not_ge fun hb => hy ⟨ha,hb⟩)))
  · exact Or.inl ((Real.exp_le_exp.mpr (le_of_not_gt ha)).trans_lt exp_left)

lemma power_exp (t y : ℝ) : power (Real.exp y) t = phase t y := by
  rw [power,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.exp_pos _).ne'),← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,phase]
  congr 1
  ring

lemma Cutoff.log_formula (h : Cutoff W) (l t τ : ℝ) :
    Phi W (l*τ) t = logPhi W l t (2*Real.pi*τ) := by
  unfold Phi logPhi
  rw [← integral_comp_exp,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [h.log_outside hy,zero_mul,zero_mul])]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Complex.real_smul,power_exp,show 2*Real.pi*(l*τ)*Real.exp y =
    l*Real.exp y*(2*Real.pi*τ) by ring]
  have hx := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
  field_simp

end B22Smooth
end
end UnitSmooth54Scale

/- Source unit Smooth37.lean -/
section UnitSmooth37
/- Fourier normalization in cycles. Our test function uses exp(2π y);
   Mathlib's Schwartz transform then has frequency t, without rescaling t. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory SchwartzMap FourierTransform Set B22Gamma
open scoped ContDiff

def turn : ℝ := 2*Real.pi
lemma turn_pos : 0 < turn := by unfold turn; positivity

def test (W : ℝ → ℂ) (s y : ℝ) :=
  W (Real.exp (turn*y)) * Complex.exp ((↑(turn*s*Real.exp (turn*y) : ℝ):ℂ)*Complex.I)

variable {W : ℝ → ℂ}

lemma Cutoff.test_compact (h : Cutoff W) (s : ℝ) : HasCompactSupport (test W s) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1/turn) (b := 2/turn)) ?_
  intro y hy
  have hz : turn*y ∉ Ioc (-1:ℝ) 2 := by
    intro hz
    exact hy ⟨(div_le_iff₀' turn_pos).mpr hz.1.le,(le_div_iff₀' turn_pos).mpr hz.2⟩
  rw [test,h.log_outside hz,zero_mul]

lemma Cutoff.test_smooth (h : Cutoff W) (s : ℝ) : ContDiff ℝ ∞ (test W s) := by
  have hc : ContDiff ℝ ∞ fun y => Real.exp (turn*y) := by fun_prop
  have hf : ContDiff ℝ ∞ fun y => turn*s*Real.exp (turn*y) := by fun_prop
  exact (h.smooth.comp hc).mul (((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const).cexp)

def Cutoff.schwartz (h : Cutoff W) (s : ℝ) : 𝓢(ℝ,ℂ) :=
  (h.test_compact s).toSchwartzMap (h.test_smooth s)

lemma Cutoff.phi_eq (h : Cutoff W) (s t : ℝ) :
    Phi W s t = (turn:ℂ) * 𝓕 (h.schwartz s) t := by
  let G := fun y : ℝ => W (Real.exp y) * phase t y *
    Complex.exp ((↑(turn*s*Real.exp y : ℝ):ℂ)*Complex.I)
  have hG : Phi W s t = ∫ y, G y := by
    unfold Phi G
    rw [← integral_comp_exp]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [Complex.real_smul,power_exp]
    have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
    unfold turn
    field_simp
  have he : 𝓕 (h.schwartz s) t = ∫ y, G (turn*y) := by
    change 𝓕 (test W s) t = _
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only [smul_eq_mul,test,G]
    have hi : Complex.exp (↑(-2 * Real.pi * y * t)*Complex.I) = phase t (turn*y) := by
      unfold phase turn
      push_cast
      congr 1
      ring
    rw [hi]
    ring
  rw [hG,he,Measure.integral_comp_mul_left G,abs_of_pos (inv_pos.mpr turn_pos),
    Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr turn_pos.ne')]

lemma Cutoff.phi_integrable (h : Cutoff W) (s : ℝ) : Integrable (Phi W s) := by
  simp_rw [funext (h.phi_eq s)]
  exact (𝓕 (h.schwartz s)).integrable.const_mul _

lemma Cutoff.inverse (h : Cutoff W) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    (turn:ℂ)⁻¹ * (∫ t, Phi W s t * ((x:ℂ) ^ ((t:ℂ)*Complex.I))) =
      W x * Complex.exp (↑(turn*s*x)*Complex.I) := by
  let z := Real.log x / turn
  have hz : turn*z = Real.log x := mul_div_cancel₀ _ turn_pos.ne'
  let g := h.schwartz s
  have hv : (∫ t, Phi W s t * ((x:ℂ) ^ ((t:ℂ)*Complex.I))) =
      (turn:ℂ) * (𝓕⁻ (𝓕 g)) z := by
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only [smul_eq_mul]
    rw [h.phi_eq,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    have hc : (↑(-2*Real.pi*t*-z):ℂ) * Complex.I = ↑(Real.log x) * (↑t*Complex.I) := by
      rw [← hz]
      unfold turn
      push_cast
      ring
    rw [hc]
    unfold g
    ring
  rw [hv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr turn_pos.ne'),fourierInv_fourier_eq]
  change test W s z = _
  rw [test,hz,Real.exp_log hx]

/-- Formula (37) for x = product / N. -/
theorem review_37 (h : Cutoff W) (hW : ∀ x ∈ Icc (1:ℝ) 4, W x = 1)
    {N n product : ℝ} (hN : 0 < N) (hn : 0 < n) (h₁ : N ≤ product)
    (h₂ : product ≤ 4*N) (τ : ℝ) :
    Complex.exp (↑(2*Real.pi*τ*product/n)*Complex.I) =
      (turn:ℂ)⁻¹ * (∫ t, Phi W (N/n*τ) t * ((↑(product/N):ℂ) ^ ((t:ℂ)*Complex.I))) := by
  have hx : product/N ∈ Icc (1:ℝ) 4 :=
    ⟨(le_div_iff₀ hN).mpr (by simpa using h₁),(div_le_iff₀ hN).mpr h₂⟩
  have he : turn*(N/n*τ)*(product/N) = 2*Real.pi*τ*product/n := by
    unfold turn
    field_simp
  rw [h.inverse _ (lt_of_lt_of_le zero_lt_one hx.1),hW _ hx,one_mul,he]

end B22Smooth
end
end UnitSmooth37

/- Source unit Smooth38Tail.lean -/
section UnitSmooth38Tail
/- Uniform nonstationary decay with a moving frequency.
   The auxiliary parameter covers the signed ratio 2πs/t. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set Filter
open scoped ContDiff Topology

def slope (l : ℝ) := Real.cos (Real.pi*l)/10
def den (p : ℝ × ℝ) := 1-slope p.1*Real.exp p.2
def divide (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) := F p * (↑(den p)⁻¹:ℂ)

structure Supported (F : ℝ × ℝ → ℂ) : Prop extends Regular F where
  far : ∀ l y, 5 < Real.exp y → F (l,y) = 0

variable {F : ℝ × ℝ → ℂ}

lemma slope_cover {s t : ℝ} (ht : t ≠ 0) (hs : 100 * |s| ≤ |t|) :
    ∃ l ∈ Icc (0:ℝ) 1, t*slope l = turn*s := by
  let z := 10*turn*s/t
  have hz : |z| ≤ 1 := by
    have hp := turn_pos
    rw [show z = _ from rfl,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 10*turn),
      div_le_iff₀ (abs_pos.mpr ht),one_mul]
    have hh : 10*turn ≤ 100 := by unfold turn; linarith [Real.pi_lt_four]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg s)).trans hs
  refine ⟨Real.arccos z / Real.pi,⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).mpr (by simpa using Real.arccos_le_pi z)⟩,?_⟩
  rw [slope,mul_div_cancel₀ _ Real.pi_pos.ne',
    Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2]
  unfold z
  field_simp

lemma den_pos {p : ℝ × ℝ} (hp : Real.exp p.2 ≤ 5) : 0 < den p := by
  have hs : slope p.1 ≤ 1/10 := by unfold slope; linarith [Real.cos_le_one (Real.pi*p.1)]
  unfold den
  have hu := mul_le_mul hs hp (Real.exp_pos _).le (by norm_num)
  linarith

lemma Supported.cancel (h : Supported F) (l y : ℝ) :
    divide F (l,y) * (den (l,y) : ℂ) = F (l,y) := by
  unfold divide
  by_cases hy : 5 < Real.exp y
  · simp [h.far _ _ hy]
  · have hd := Complex.ofReal_ne_zero.mpr
      (den_pos (p := (l,y)) (le_of_not_gt hy)).ne'
    simp [hd]

lemma Supported.divide (h : Supported F) : Supported (B22Smooth.divide F) := by
  have hd : ContDiff ℝ ∞ den := by unfold den slope; fun_prop
  have hc (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (B22Smooth.divide F) p := by
    by_cases hp : 5 < Real.exp p.2
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(Real.continuous_exp.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds hp)] with q hq
      simp only [B22Smooth.divide,h.far q.1 q.2 hq,zero_mul]
    · exact h.smooth.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (hd.contDiffAt.inv (den_pos (le_of_not_gt hp)).ne'))
  refine ⟨⟨contDiff_iff_contDiffAt.mpr hc,fun l => ?_,fun l => ?_⟩,fun l y hy => ?_⟩
  · filter_upwards [h.left l] with y hy
    simp only [B22Smooth.divide,show F (l,y) = 0 from hy,zero_mul]
  · filter_upwards [h.right l] with y hy
    simp only [B22Smooth.divide,show F (l,y) = 0 from hy,zero_mul]
  · rw [B22Smooth.divide,h.far l y hy,zero_mul]

lemma Supported.dy (h : Supported F) : Supported (B22Smooth.dy F) := by
  refine ⟨h.toRegular.dy,fun l y hy => ?_⟩
  have he : (fun x => F (l,x)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Real.continuous_exp.continuousAt.eventually (lt_mem_nhds hy)] with x hx
    exact h.far l x hx
  rw [← (h.slice_hasDerivAt l y).deriv,he.deriv_eq,deriv_const]

def wave (l t y : ℝ) := phase t (y - slope l*Real.exp y)
def packet (F : ℝ × ℝ → ℂ) (l t : ℝ) :=
  ∫ y in (-1:ℝ)..2, F (l,y) * wave l t y

lemma wave_deriv (l t y : ℝ) : HasDerivAt (wave l t)
    (wave l t y * (-(t:ℂ)*Complex.I) * ↑(den (l,y))) y := by
  rw [mul_comm _ (↑(den (l,y)):ℂ),← Complex.real_smul]
  exact (phase_deriv t (y - slope l * Real.exp y)).scomp y
    ((hasDerivAt_id' y).sub ((Real.hasDerivAt_exp y).const_mul (slope l)))

lemma Supported.ibp (h : Supported F) (l t : ℝ) :
    packet (B22Smooth.dy (B22Smooth.divide F)) l t =
      packet F l t * ((t:ℂ)*Complex.I) := by
  let G := B22Smooth.divide F
  let a := fun y => G (l,y) * wave l t y
  let b := fun y => B22Smooth.dy G (l,y) * wave l t y
  let c := fun y => F (l,y) * wave l t y
  have hw : Continuous (wave l t) := by unfold wave phase; fun_prop
  have hb : Continuous b :=
    (h.divide.dy.smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul hw
  have hc : Continuous c :=
    (h.smooth.continuous.comp (continuous_const.prodMk continuous_id)).mul hw
  have he : Continuous (fun y => c y * ((t:ℂ)*Complex.I)) := hc.mul continuous_const
  have hd (y : ℝ) : HasDerivAt a (b y - c y * ((t:ℂ)*Complex.I)) y := by
    convert (h.divide.slice_hasDerivAt l y).mul (wave_deriv l t y) using 1
    unfold b c G
    rw [← h.cancel l y]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 2) (f := a)
    (f' := fun y => b y - c y * ((t:ℂ)*Complex.I))
    (fun y _ => hd y) ((hb.sub he).intervalIntegrable _ _)
  have h₁ : a (-1) = 0 := by unfold a; rw [show G (l,-1) = 0 from (h.divide.left l).eq_of_nhds,zero_mul]
  have h₂ : a 2 = 0 := by unfold a; rw [show G (l,2) = 0 from (h.divide.right l).eq_of_nhds,zero_mul]
  rw [h₁,h₂,sub_zero,intervalIntegral.integral_sub (hb.intervalIntegrable _ _)
    (he.intervalIntegrable _ _),intervalIntegral.integral_mul_const,sub_eq_zero] at hi
  exact hi

theorem Supported.packet_le (h : Supported F) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l ∈ Icc (0:ℝ) 1, ∀ t, ‖packet F l t‖ * |t|^j ≤ C := by
  induction j generalizing F with
  | zero =>
    obtain ⟨B,hB,hb⟩ := h.bound
    refine ⟨B*3,by positivity,fun l hl t => ?_⟩
    rw [packet,pow_zero,mul_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans (by norm_num)
    intro y hy
    have he := uIoc_subset_uIcc hy
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2)] at he
    rw [norm_mul,wave,phase_unit,mul_one]
    exact hb l hl y he
  | succ j ih =>
    obtain ⟨C,hC,hc⟩ := ih h.divide.dy
    refine ⟨C,hC,fun l hl t => ?_⟩
    have hi := hc l hl t
    rw [h.ibp,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      mul_one,mul_assoc,← pow_succ'] at hi
    exact hi

end B22Smooth
end
end UnitSmooth38Tail

/- Source unit Smooth38Decay.lean -/
section UnitSmooth38Decay
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set Filter
open scoped ContDiff Topology

def initial (W : ℝ → ℂ) (p : ℝ × ℝ) := W (Real.exp p.2)

variable {W : ℝ → ℂ}

lemma Cutoff.initial (h : Cutoff W) : Supported (B22Smooth.initial W) := by
  refine ⟨⟨h.smooth.comp contDiff_snd.exp,fun l => ?_,fun l => ?_⟩,fun l y hy =>
    h.outside _ (Or.inr hy)⟩
  · filter_upwards [Real.continuous_exp.continuousAt.eventually (gt_mem_nhds exp_left)] with y hy
    exact h.outside _ (Or.inl hy)
  · filter_upwards [Real.continuous_exp.continuousAt.eventually (lt_mem_nhds exp_right)] with y hy
    exact h.outside _ (Or.inr hy)

lemma Cutoff.packet_eq (h : Cutoff W) (l s t : ℝ) (hl : t*slope l = turn*s) :
    Phi W s t = packet (B22Smooth.initial W) l t := by
  have he := h.log_formula 1 t s
  rw [one_mul] at he
  rw [he,packet,logPhi]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [B22Smooth.initial,wave,phase]
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  have hr : 1 * Real.exp y * (2*Real.pi*s) = t*slope l * Real.exp y := by
    rw [hl,turn]; ring
  rw [hr]
  push_cast
  ring

/-- The nonstationary tail after (38), including either sign and all powers. -/
theorem review_tail (h : Cutoff W) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, t ≠ 0 → 100*|s| ≤ |t| →
      ‖Phi W s t‖ ≤ C / |t|^j := by
  obtain ⟨C,hC,hc⟩ := h.initial.packet_le j
  refine ⟨C,hC,fun s t ht hs => ?_⟩
  obtain ⟨l,hl,he⟩ := slope_cover ht hs
  rw [h.packet_eq l s t he,le_div_iff₀ (by positivity)]
  exact hc l hl t

end B22Smooth
end
end UnitSmooth38Decay

/- Source unit Smooth38Lift.lean -/
section UnitSmooth38Lift
/- Exact change of measure and the L² constant. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory SchwartzMap FourierTransform Set

def sqWeight (W : ℝ → ℂ) (x : ℝ) : ℝ := ‖W x‖^2/x
def lifted (W : ℝ → ℂ) (F : Hilbert) (x : ℝ) :=
  W x * F (Real.log x/turn) / (x:ℂ)

def weighted (W : ℝ → ℂ) (F : Hilbert) (y : ℝ) :=
  sqWeight W (Real.exp y) * ‖F (y/turn)‖^2

variable {W : ℝ → ℂ} {M : ℝ}

lemma Cutoff.ceiling (h : Cutoff W) :
    ∃ M : ℝ, 0 < M ∧ ∀ x > 0, sqWeight W x ≤ M := by
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc ((1:ℝ)/2) 5) h.smooth.continuous.continuousOn
  refine ⟨2*B^2+1,by positivity,fun x hx => ?_⟩
  by_cases hi : x ∈ Icc (1/2:ℝ) 5
  · refine (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hi.1).trans ?_
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hb x hi) 2]
  · have hz : x < 1/2 ∨ 5 < x := by simpa only [mem_Icc,not_and_or,not_le] using hi
    simp only [sqWeight,h.outside x hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_div]
    positivity

lemma Cutoff.lift_meas (h : Cutoff W) (F : Hilbert) :
    StronglyMeasurable (lifted W F) := by
  have hw := h.smooth.continuous.measurable
  have hf : Measurable fun x : ℝ => F (Real.log x/turn) :=
    (Lp.stronglyMeasurable F).measurable.comp (Real.measurable_log.div_const _)
  exact ((hw.mul hf).div Complex.continuous_ofReal.measurable).stronglyMeasurable

lemma Cutoff.lift_zero (h : Cutoff W) (F : Hilbert) {x : ℝ} (hx : x ∉ Icc (1/2:ℝ) 5) :
    lifted W F x = 0 := by
  have hz : x < 1/2 ∨ 5 < x := by simpa only [mem_Icc,not_and_or,not_le] using hx
  rw [lifted,h.outside x hz,zero_mul,zero_div]

lemma Cutoff.nonpos (h : Cutoff W) (F : Hilbert) {x : ℝ} (hx : x ∉ Ioi (0:ℝ)) :
    lifted W F x = 0 :=
  h.lift_zero _ (fun hu => hx ((show (0:ℝ) < 1/2 by norm_num).trans_le hu.1))

lemma lifted_log (W : ℝ → ℂ) (F : Hilbert) (y : ℝ) :
    Real.exp y • ‖lifted W F (Real.exp y)‖^2 = weighted W F y := by
  rw [smul_eq_mul,lifted,Real.log_exp,norm_div,norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le,weighted,sqWeight]
  field_simp

lemma weighted_le (hM : ∀ x > 0, sqWeight W x ≤ M) (F : Hilbert) (y : ℝ) :
    weighted W F y ≤ M * ‖F (y/turn)‖^2 :=
  mul_le_mul_of_nonneg_right (hM _ (Real.exp_pos _)) (sq_nonneg _)

lemma Cutoff.weighted_int (h : Cutoff W) (hM : ∀ x > 0, sqWeight W x ≤ M)
    (F : Hilbert) : Integrable (weighted W F) := by
  have hF := (integrable_energy (Lp.memLp F)).comp_div turn_pos.ne'
  have he : weighted W F = fun y => Real.exp y • ‖lifted W F (Real.exp y)‖^2 :=
    funext fun y => (lifted_log W F y).symm
  apply (hF.const_mul M).mono'
  · rw [he]
    exact (Real.continuous_exp.stronglyMeasurable.smul
      (((h.lift_meas F).comp_measurable Real.continuous_exp.measurable).norm.measurable.pow_const 2).stronglyMeasurable).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weighted W F y by
      unfold weighted sqWeight; positivity)]
    exact weighted_le hM F y

lemma Cutoff.lift_mem (h : Cutoff W) (F : Hilbert) : MemLp (lifted W F) 2 := by
  obtain ⟨M,_,hm⟩ := h.ceiling
  rw [memLp_two_iff_integrable_sq_norm (h.lift_meas F).aestronglyMeasurable]
  have hi : IntegrableOn (fun x => ‖lifted W F x‖^2) (Ioi (0:ℝ)) := by
    rw [← integrable_comp_exp]
    simp_rw [lifted_log]
    exact h.weighted_int hm F
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [h.nonpos F hx])

lemma Cutoff.lift_int (h : Cutoff W) (F : Hilbert) : Integrable (lifted W F) :=
  (((h.lift_mem F).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
    (k := Icc ((1:ℝ)/2) 5)).integrable_of_forall_notMem_eq_zero (fun _ hx => h.lift_zero F hx)

lemma Cutoff.lift_exact (h : Cutoff W) (F : Hilbert) :
    energy (lifted W F) = ∫ y, weighted W F y := by
  unfold energy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (fun x hx => by simp [h.nonpos F hx]),← integral_comp_exp]
  simp_rw [lifted_log]

theorem Cutoff.lift_bound (h : Cutoff W) (hM : ∀ x > 0, sqWeight W x ≤ M)
    (F : Hilbert) : energy (lifted W F) ≤ M * (turn * energy F) := by
  have hF := (integrable_energy (Lp.memLp F)).comp_div turn_pos.ne'
  rw [h.lift_exact]
  refine (integral_mono (h.weighted_int hM F) (hF.const_mul M) (weighted_le hM F)).trans
    (le_of_eq ?_)
  rw [integral_const_mul,Measure.integral_comp_div (fun y => ‖F y‖^2),abs_of_pos turn_pos]
  rfl

end B22Smooth
end
end UnitSmooth38Lift

/- Source unit Smooth38Done.lean -/
section UnitSmooth38Done
/- Formula (38) for arbitrary L² input, without an L¹ assumption.
   The inner integral exists for every s, not just almost every s. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory SchwartzMap FourierTransform Set

def output (W f : ℝ → ℂ) (s : ℝ) :=
  (turn:ℂ)⁻¹ * ∫ t, Phi W s t * f t

variable {W f : ℝ → ℂ} {M l : ℝ}

lemma Cutoff.inner_integrable (h : Cutoff W) (hf : MemLp f 2) (s : ℝ) :
    Integrable fun t => Phi W s t * f t := by
  simp_rw [h.phi_eq]
  exact (((𝓕 (h.schwartz s)).memLp 2).const_mul (turn:ℂ)).integrable_mul hf

lemma Cutoff.inner_eq (h : Cutoff W) (hf : MemLp f 2) (s : ℝ) :
    output W f s = ∫ y, test W s y * (𝓕 (hf.toLp f) : Hilbert) y := by
  unfold output
  simp_rw [h.phi_eq,mul_assoc (turn:ℂ)]
  rw [integral_const_mul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr turn_pos.ne'),
    mem_pair hf]
  rfl

lemma Cutoff.outer_eq (h : Cutoff W) (F : Hilbert) (s : ℝ) :
    𝓕 (lifted W F) (-s) = (turn:ℂ) * (∫ y, test W s y * F y) := by
  have hi : 𝓕 (lifted W F) (-s) = ∫ y, test W s (y/turn) * F (y/turn) := by
    rw [Real.fourier_real_eq_integral_exp_smul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
        (fun x hx => by simp [h.nonpos F hx]),← integral_comp_exp]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only [smul_eq_mul]
    rw [Complex.real_smul,test,mul_div_cancel₀ _ turn_pos.ne',lifted,Real.log_exp,
      show -2*Real.pi*Real.exp y * -s = turn*s*Real.exp y by unfold turn; ring]
    have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'
    field_simp
  rw [hi,Measure.integral_comp_div (fun y => test W s y * F y),
    abs_of_pos turn_pos,Complex.real_smul]

lemma Cutoff.output_eq (h : Cutoff W) (hf : MemLp f 2) (s : ℝ) :
    output W f s = (turn:ℂ)⁻¹ * 𝓕 (lifted W (𝓕 (hf.toLp f))) (-s) := by
  rw [h.inner_eq hf,h.outer_eq,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr turn_pos.ne')]

lemma energy_scale (g : ℝ → ℂ) (hl : 0 < l) :
    energy (fun τ => (turn:ℂ)⁻¹ * g (-(l*τ))) = turn⁻¹^2 * (l⁻¹ * energy g) := by
  unfold energy
  simp_rw [norm_mul,norm_inv,Complex.norm_of_nonneg turn_pos.le,mul_pow,← neg_mul]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => ‖g y‖^2),
    abs_inv,abs_neg,abs_of_pos hl,smul_eq_mul]

lemma Cutoff.output_int (h : Cutoff W) (hf : MemLp f 2) (hl : 0 < l) :
    Integrable fun τ => ‖output W f (l*τ)‖^2 := by
  have hm := (point_plancherel (h.lift_int (𝓕 (hf.toLp f))) (h.lift_mem _)).1
  simp_rw [h.output_eq hf,norm_mul,mul_pow,← neg_mul]
  exact ((integrable_energy hm).comp_mul_left' (neg_ne_zero.mpr hl.ne')).const_mul _

theorem Cutoff.output_exact (h : Cutoff W) (hf : MemLp f 2) (hl : 0 < l) :
    energy (fun τ => output W f (l*τ)) =
      turn⁻¹^2 * (l⁻¹ * ∫ y, weighted W (𝓕 (hf.toLp f)) y) := by
  simp_rw [h.output_eq hf]
  rw [energy_scale _ hl,(point_plancherel (h.lift_int _) (h.lift_mem _)).2,h.lift_exact]

theorem Cutoff.output_le (h : Cutoff W) (hM : ∀ x > 0, sqWeight W x ≤ M)
    (hf : MemLp f 2) (hl : 0 < l) :
    energy (fun τ => output W f (l*τ)) ≤ M / (turn*l) * energy f := by
  rw [h.output_exact hf hl,← h.lift_exact]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.lift_bound hM _)
    (by positivity : 0 ≤ l⁻¹)) (sq_nonneg _)).trans (le_of_eq ?_)
  rw [mem_energy hf]
  have hp := turn_pos
  field_simp

/-- The literal operator bound, including well-defined inner and outer integrals. -/
theorem review_38 (h : Cutoff W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℂ) (l : ℝ), MemLp f 2 → 0 < l →
      (∀ τ, Integrable fun t => Phi W (l*τ) t * f t) ∧
      Integrable (fun τ => ‖output W f (l*τ)‖^2) ∧
      (∫ τ, ‖(turn:ℂ)⁻¹ * ∫ t, Phi W (l*τ) t * f t‖^2) ≤
        C / l * (∫ t, ‖f t‖^2) := by
  obtain ⟨M,hM,hm⟩ := h.ceiling
  refine ⟨M/turn,div_pos hM turn_pos,fun f l hf hl =>
    ⟨fun τ => h.inner_integrable hf (l*τ),h.output_int hf hl,?_⟩⟩
  rw [show M/turn/l = M/(turn*l) by ring]
  exact h.output_le hm hf hl

end B22Smooth
end
end UnitSmooth38Done

/- Source unit Smooth40Major.lean -/
section UnitSmooth40Major
/- Tail of the original compact kernel. Scaling the integrable majorant
   preserves V^(1-j) for every V > 0. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set B22Gamma

lemma Cutoff.phi_cont {W : ℝ → ℂ} (h : Cutoff W) :
    Continuous (fun p : ℝ × ℝ => Phi W p.1 p.2) := by
  have he (p : ℝ × ℝ) : Phi W p.1 p.2 = logPhi W 1 p.2 (turn*p.1) := by
    simpa only [one_mul,turn] using h.log_formula 1 p.2 p.1
  simp_rw [he]
  apply cont_param (f := fun (p : ℝ × ℝ) y =>
    W (Real.exp y) * phase p.2 y * Complex.exp ((↑(1*Real.exp y*(turn*p.1) : ℝ):ℂ)*Complex.I))
  have hc := h.smooth.continuous
  unfold phase
  fun_prop

def major (V A t : ℝ) := (2*A/V) * (1+(t/V)^2)⁻¹

lemma major_int {V : ℝ} (hV : 0 < V) (A : ℝ) : Integrable (major V A) :=
  (integrable_inv_one_add_sq.comp_div hV.ne').const_mul _

lemma major_mass {V : ℝ} (hV : 0 < V) (A : ℝ) : (∫ t, major V A t) = turn*A := by
  unfold major turn
  rw [integral_const_mul,Measure.integral_comp_div (fun y : ℝ => (1+y^2)⁻¹),
    integral_univ_inv_one_add_sq,smul_eq_mul,abs_of_pos hV]
  field_simp

lemma major_dom {V C t : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (ht : V ≤ |t|) (k : ℕ) :
    C / |t|^(k+2) ≤ major V (C / V^(k+1)) t := by
  have hp := hV.trans_le ht
  have hk : V^k ≤ |t|^k := pow_le_pow_left₀ hV.le ht k
  have hh : V^2 ≤ t^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hV.le ht 2
  have hi : V^k*(V^2+t^2) ≤ |t|^k*(2*t^2) :=
    mul_le_mul hk (by linarith) (by positivity) (by positivity)
  have he : 1+(t/V)^2 = (V^2+t^2)/V^2 := by field_simp
  have hp' : 0 < t^2 := by rw [← sq_abs]; positivity
  rw [major,he,pow_add,pow_succ V k,sq_abs]
  field_simp
  rw [div_le_iff₀ hp']
  nlinarith only [mul_le_mul_of_nonneg_left hi hC]

variable {W : ℝ → ℂ}

/-- A uniform scalar majorant for all frequencies, with the 2π factor included
    in its mass. -/
theorem uniform_major (h : Cutoff W) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ V > 0, ∀ s, 100*|s| ≤ V →
      ∀ t ∈ (Icc (-V) V)ᶜ, ‖Phi W s t‖ ≤ major V (C/V^(k+1)) t := by
  obtain ⟨C,hC,hc⟩ := review_tail h (k+2)
  refine ⟨C,hC,fun V hV s hs t ht => ?_⟩
  have hp : V < |t| := lt_of_not_ge fun hle => ht (abs_le.mp hle)
  exact (hc s t (abs_pos.mp (hV.trans hp)) (hs.trans hp.le)).trans
    (major_dom hV hC.le hp.le k)

end B22Smooth
end
end UnitSmooth40Major

/- Source unit Smooth40Vector.lean -/
section UnitSmooth40Vector
/- Uniform tail estimate for an arbitrary Banach space. In particular
   no factor depending on the number of characters can enter here. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {W : ℝ → ℂ} {F : ℝ → E} {s l V T M A : ℝ}

def outside (V : ℝ) := (Icc (-V) V)ᶜ
lemma outside_meas (V : ℝ) : MeasurableSet (outside V) := measurableSet_Icc.compl

def tail (W : ℝ → ℂ) (F : ℝ → E) (V s : ℝ) :=
  (turn:ℂ)⁻¹ • ∫ t in outside V, Phi W s t • F t

lemma Cutoff.joint_int (h : Cutoff W) (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (s : ℝ) :
    Integrable (fun t => Phi W s t • F t) := by
  have hm : Continuous (Phi W s) := h.phi_cont.comp (f := fun t : ℝ => (s,t)) (by fun_prop)
  apply ((h.phi_integrable s).norm.mul_const M).mono' ((hm.smul hc).aestronglyMeasurable)
  refine ae_of_all _ fun t => ?_
  change ‖Phi W s t • F t‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)

def Majorizes (W : ℝ → ℂ) (V A : ℝ) :=
  ∀ s, 100*|s| ≤ V → ∀ t ∈ outside V, ‖Phi W s t‖ ≤ major V A t

lemma Majorizes.ae (h : Majorizes W V A) (hb : ∀ t, ‖F t‖ ≤ M)
    (hs : 100*|s| ≤ V) :
    ∀ᵐ t ∂volume.restrict (outside V), ‖Phi W s t • F t‖ ≤ major V A t * M := by
  filter_upwards [ae_restrict_mem (outside_meas V)] with t ht
  rw [norm_smul]
  exact mul_le_mul (h _ hs t ht) (hb t) (norm_nonneg _)
    ((norm_nonneg _).trans (h _ hs t ht))

lemma Majorizes.point (h : Majorizes W V A) (hV : 0 < V) (hA : 0 ≤ A)
    (hb : ∀ t, ‖F t‖ ≤ M) (hs : 100*|s| ≤ V) :
    ‖tail W F V s‖ ≤ A * M := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hi := (major_int hV A).mul_const M
  have hp : 0 ≤ᵐ[volume] (fun t => major V A t * M) :=
    ae_of_all _ fun t => by unfold major; positivity
  have hu := (norm_integral_le_of_norm_le hi.integrableOn
    (h.ae hb hs)).trans (setIntegral_le_integral hi hp)
  rw [integral_mul_const,major_mass hV] at hu
  rw [tail,norm_smul,norm_inv,Complex.norm_of_nonneg turn_pos.le,
    inv_mul_le_iff₀ turn_pos,← mul_assoc]
  exact hu

lemma scale_in_band (hT : 100*T ≤ V) (hl : |l| ≤ 1) {τ : ℝ} (hτ : τ ∈ Icc (-T) T) :
    100*|l*τ| ≤ V := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg τ) hl).trans
    (abs_le.mpr hτ)) (by norm_num : (0:ℝ) ≤ 100)).trans hT

lemma Majorizes.cont (h : Majorizes W V A) (hV : 0 < V) (hw : Cutoff W)
    (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (hT : 100*T ≤ V) (hl : |l| ≤ 1) :
    ContinuousOn (fun τ => tail W F V (l*τ)) (Icc (-T) T) := by
  have hm (τ : ℝ) : Continuous (Phi W (l*τ)) :=
    hw.phi_cont.comp (f := fun t : ℝ => (l*τ,t)) (by fun_prop)
  have hf (t : ℝ) : Continuous (fun τ => Phi W (l*τ) t) :=
    hw.phi_cont.comp (f := fun τ : ℝ => (l*τ,t)) (by fun_prop)
  unfold tail
  refine continuousOn_const.smul (continuousOn_of_dominated
    (F := fun τ t => Phi W (l*τ) t • F t)
    (fun τ _ => ((hm τ).smul hc).aestronglyMeasurable)
    (fun τ hτ => h.ae hb (scale_in_band hT hl hτ))
    ((major_int hV A).mul_const M).integrableOn ?_)
  exact ae_of_all _ fun t => ((hf t).smul continuous_const).continuousOn

lemma Majorizes.bound (h : Majorizes W V A) (hV : 0 < V) (hA : 0 ≤ A) (hw : Cutoff W)
    (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (hT : 100*T ≤ V) (ht : 0 ≤ T)
    (hl : |l| ≤ 1) :
    (∫ τ in Icc (-T) T, ‖tail W F V (l*τ)‖^2) ≤ 2*T*(A*M)^2 := by
  have hi := ((h.cont hV hw hc hb hT hl).norm.pow 2).integrableOn_Icc (μ := volume)
  refine (setIntegral_mono_on hi (integrableOn_const (C := (A*M)^2) (by simp))
    measurableSet_Icc (fun τ hτ => pow_le_pow_left₀ (norm_nonneg _)
      (h.point hV hA hb (scale_in_band hT hl hτ)) 2)).trans (le_of_eq ?_)
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
  ring

/-- Dimension-free after summing all coordinates. -/
theorem review_vector (h : Cutoff W) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V T l M : ℝ), 0 < V → 100*T ≤ V → 0 ≤ T → |l| ≤ 1 →
      ∀ (F : ℝ → E), Continuous F → (∀ t, ‖F t‖ ≤ M) →
        (∫ τ in Icc (-T) T, ‖tail W F V (l*τ)‖^2) ≤
          2*T*(C/V^(k+1)*M)^2 := by
  obtain ⟨C,hC,hm⟩ := uniform_major h k
  refine ⟨C,hC,fun V T l M hV hT ht hl F hc hb => ?_⟩
  have he : Majorizes W V (C/V^(k+1)) := hm V hV
  exact he.bound hV (by positivity) h hc hb hT ht hl

end B22Smooth
end
end UnitSmooth40Vector

/- Source unit Smooth40Split.lean -/
section UnitSmooth40Split
/- Truncate before using (38), then recover the full vector.
   No global L² hypothesis on the original bounded polynomial. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set

variable {ι : Type*} [Fintype ι]
variable {W f : ℝ → ℂ} {F : ℝ → EuclideanSpace ℂ ι} {V T A M l s : ℝ}

def clip (V : ℝ) (f : ℝ → ℂ) := (Icc (-V) V).indicator f
def coord (F : ℝ → EuclideanSpace ℂ ι) (i : ι) (t : ℝ) := F t i

omit [Fintype ι] in
lemma coord_cont (hc : Continuous F) (i : ι) : Continuous (coord F i) :=
  (EuclideanSpace.proj i).continuous.comp hc

lemma clip_mem (V : ℝ) (hf : Continuous f) : MemLp (clip V f) 2 := by
  rw [clip,memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
    memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact (hf.norm.pow 2).integrableOn_Icc

lemma clip_energy (V : ℝ) (f : ℝ → ℂ) :
    energy (clip V f) = ∫ t in Icc (-V) V, ‖f t‖^2 := by
  rw [energy,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ Icc (-V) V <;> simp [clip,ht]

lemma Cutoff.clip_eq (V s : ℝ) (W f : ℝ → ℂ) :
    output W (clip V f) s = (turn:ℂ)⁻¹ * (∫ t in Icc (-V) V, Phi W s t * f t) := by
  rw [output,← integral_indicator measurableSet_Icc]
  unfold clip
  simp_rw [indicator_mul_right]

lemma Cutoff.full_coord (h : Cutoff W) (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (s : ℝ) (i : ι) :
    output W (coord F i) s = (turn:ℂ)⁻¹ * (∫ t, Phi W s t • F t) i := by
  have he := (EuclideanSpace.proj i (𝕜 := ℂ)).integral_comp_comm (h.joint_int hc hb s)
  rw [output]
  exact congrArg ((turn:ℂ)⁻¹ * ·) he

lemma Cutoff.split (h : Cutoff W) (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M)
    (V s : ℝ) (i : ι) :
    output W (coord F i) s =
      output W (clip V (coord F i)) s + tail W F V s i := by
  have hi := h.joint_int hc hb s
  let P := EuclideanSpace.proj i (𝕜 := ℂ)
  have he : (∫ t in Icc (-V) V, Phi W s t * coord F i t) =
      P (∫ t in Icc (-V) V, Phi W s t • F t) := P.integral_comp_comm hi.integrableOn
  rw [h.full_coord hc hb,clip_eq,he]
  change (turn:ℂ)⁻¹ * P (∫ t, Phi W s t • F t) = _ + P (tail W F V s)
  rw [← integral_add_compl (s := Icc (-V) V) measurableSet_Icc hi,
    map_add,mul_add,tail,map_smul,smul_eq_mul]
  rfl

lemma pair_sq (z w : ℂ) : ‖z+w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

def rows (W : ℝ → ℂ) (F : ℝ → EuclideanSpace ℂ ι) (s : ℝ) :=
  ∑ i, ‖output W (coord F i) s‖^2
def kept (W : ℝ → ℂ) (F : ℝ → EuclideanSpace ℂ ι) (V s : ℝ) :=
  ∑ i, ‖output W (clip V (coord F i)) s‖^2

lemma Cutoff.split_sq (h : Cutoff W) (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (V s : ℝ) :
    rows W F s ≤ 2*kept W F V s + 2*‖tail W F V s‖^2 := by
  rw [rows,kept,EuclideanSpace.norm_sq_eq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.split hc hb V]
  exact pair_sq _ _

lemma Cutoff.kept_int (h : Cutoff W) (hc : Continuous F) (hl : 0 < l) (V : ℝ) :
    Integrable fun τ => kept W F V (l*τ) :=
  integrable_finsetSum _ fun i _ => h.output_int (clip_mem V (coord_cont hc i)) hl

lemma Cutoff.kept_le (h : Cutoff W) (hm : ∀ x > 0, sqWeight W x ≤ M)
    (hc : Continuous F) (hl : 0 < l) (V : ℝ) :
    (∫ τ, kept W F V (l*τ)) ≤ M / (turn*l) * ∫ t in Icc (-V) V, ‖F t‖^2 := by
  have hi (i : ι) : IntegrableOn (fun t => ‖F t i‖^2) (Icc (-V) V) :=
    ((coord_cont hc i).norm.pow 2).integrableOn_Icc
  unfold kept
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => h.output_int (clip_mem V (coord_cont hc i)) hl),
    integral_finsetSum _ (fun i _ => hi i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := h.output_le hm (clip_mem V (coord_cont hc i)) hl
  rw [clip_energy] at he
  exact he

end B22Smooth
end
end UnitSmooth40Split

/- Source unit Smooth40Done.lean -/
section UnitSmooth40Done
/- Coordinate sum in the original, untruncated output.
   Both constants precede the dimension and all scale parameters. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set

variable {ι : Type*} [Fintype ι]
variable {W f : ℝ → ℂ} {F : ℝ → EuclideanSpace ℂ ι} {V T A M l : ℝ}

lemma Cutoff.clip_cont (h : Cutoff W) (hf : Continuous f) (hV : 0 < V) :
    Continuous (output W (clip V f)) := by
  have he (s : ℝ) : output W (clip V f) s =
      (turn:ℂ)⁻¹ * ∫ t in -V..V, Phi W s t * f t := by
    rw [clip_eq,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (neg_le_self hV.le)]
  rw [funext he]
  exact continuous_const.mul (B22Gamma.cont_param (f := fun s t => Phi W s t * f t)
    (h.phi_cont.mul (hf.comp continuous_snd)))

lemma Majorizes.rows_int (ha : Majorizes W V A) (h : Cutoff W) (hV : 0 < V)
    (hc : Continuous F) (hb : ∀ t, ‖F t‖ ≤ M) (hT : 100*T ≤ V) (hl : |l| ≤ 1) :
    IntegrableOn (fun τ => rows W F (l*τ)) (Icc (-T) T) := by
  have hu := ha.cont hV h hc hb hT hl
  have hi (i : ι) : ContinuousOn (fun τ => output W (coord F i) (l*τ)) (Icc (-T) T) := by
    simp_rw [h.split hc hb V]
    exact (((h.clip_cont (coord_cont hc i) hV).comp (continuous_const.mul continuous_id)).continuousOn).add
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hu)
  exact integrable_finsetSum _ (fun i _ => ((hi i).norm.pow 2).integrableOn_Icc)

theorem review_truncation (h : Cutoff W) (k : ℕ) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ (V T l M : ℝ), 0 < V → 100*T ≤ V → 0 ≤ T →
      l ∈ Ioc (0:ℝ) 1 → ∀ {ι : Type*} [Fintype ι] (F : ℝ → EuclideanSpace ℂ ι),
        Continuous F → (∀ t, ‖F t‖ ≤ M) →
        IntegrableOn (fun τ => rows W F (l*τ)) (Icc (-T) T) ∧
        (∫ τ in Icc (-T) T, rows W F (l*τ)) ≤
          D/l * (∫ t in Icc (-V) V, ‖F t‖^2) + 4*T*(C/V^(k+1)*M)^2 := by
  obtain ⟨B,hB,hm⟩ := h.ceiling
  obtain ⟨C,hC,hu⟩ := uniform_major h k
  have hp := turn_pos
  refine ⟨2*B/turn,C,by positivity,hC,?_⟩
  intro V T l M hV hT ht hl ι _ F hc hb
  have hl' : |l| ≤ 1 := by rw [abs_of_pos hl.1]; exact hl.2
  have ha : Majorizes W V (C/V^(k+1)) := hu V hV
  have hr := ha.rows_int h hV hc hb hT hl'
  refine ⟨hr,?_⟩
  have hi := h.kept_int hc hl.1 V
  have hj : IntegrableOn (fun τ => ‖tail W F V (l*τ)‖^2) (Icc (-T) T) :=
    ((ha.cont hV h hc hb hT hl').norm.pow 2).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume] (fun τ => kept W F V (l*τ)) := ae_of_all _ fun τ => by
    unfold kept
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx := (setIntegral_le_integral (s := Icc (-T) T) hi hn).trans
    (h.kept_le hm hc hl.1 V)
  have hy := ha.bound hV (by positivity) h hc hb hT ht hl'
  refine (integral_mono hr (((hi.const_mul 2).integrableOn).add (hj.const_mul 2))
    (fun τ => h.split_sq hc hb V (l*τ))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hi.const_mul 2).integrableOn) (hj.const_mul 2),
    integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))).trans (le_of_eq ?_)
  ring

end B22Smooth
end
end UnitSmooth40Done

/- Source unit Smooth54Done.lean -/
section UnitSmooth54Done
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory Set B22Gamma

def K (W Z : ℝ → ℂ) (l r t u a b : ℝ) :=
  ∫ τ in a..b, B22Gamma.oscillation (2*Real.pi*τ) * Phi W (l*τ) t * Phi Z (r*τ) u

variable {W Z : ℝ → ℂ} {l r a b T : ℝ}

lemma convert_band
    (hs : ∀ τ ∈ Icc a b, T ≤ |τ| ∧ |τ| ≤ 2*T) :
    ∀ s ∈ Icc (2*Real.pi*a) (2*Real.pi*b), T ≤ |s| ∧ |s| ≤ 16*T := by
  intro s h
  have hp : 0 < 2*Real.pi := by positivity
  have he := hs (s/(2*Real.pi))
    ⟨(le_div_iff₀' hp).mpr h.1,(div_le_iff₀' hp).mpr h.2⟩
  have hf : |s| = (2*Real.pi) * |s/(2*Real.pi)| := by
    rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  rw [hf]
  constructor
  · exact he.1.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))
  · refine (mul_le_mul (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8) he.2
      (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

end B22Smooth
end
end UnitSmooth54Done

/- Source unit RealVdcWeight.lean -/
section UnitRealVdcWeight
/- A real-variable integration estimate. Only the elementary rational function
   reg = -w/(T+w^2) and integration by parts are used from the earlier proof. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Gamma

def slopeMass (T : ℝ) (w d : ℝ → ℝ) (x : ℝ) := |d x| / (T+(w x)^2)

variable {T a b : ℝ} {w d : ℝ → ℝ}

lemma slopeMass_cont (hT : 0 < T) (hw : Continuous w) (hd : Continuous d) :
    Continuous (slopeMass T w d) :=
  hd.abs.div (continuous_const.add (hw.pow 2)) (fun x => (show 0 < T+(w x)^2 by positivity).ne')

lemma slope_mass_signed (hT : 0 < T) (hw : ∀ x, HasDerivAt w (d x) x) (hd : Continuous d) :
    |∫ x in a..b, d x / (T+(w x)^2)| ≤ Real.pi / √T := by
  have hp := Real.sqrt_pos_of_pos hT
  have hh := Real.sq_sqrt hT.le
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hf (x : ℝ) : HasDerivAt (fun y => Real.arctan (w y/√T) / √T)
      (d x/(T+(w x)^2)) x := by
    have h := ((Real.hasDerivAt_arctan (w x/√T)).comp x ((hw x).div_const (√T))).div_const (√T)
    convert h using 1
    dsimp
    field_simp
    rw [hh]
  have he := hd.div (continuous_const.add (hc.pow 2) : Continuous fun x => T+(w x)^2)
    (fun x => (show 0 < T+(w x)^2 by positivity).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (he.intervalIntegrable _ _),← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith [Real.arctan_lt_pi_div_two (w a/√T),
    Real.neg_pi_div_two_lt_arctan (w a/√T), Real.arctan_lt_pi_div_two (w b/√T),
    Real.neg_pi_div_two_lt_arctan (w b/√T)]

theorem slope_mass (hT : 0 < T) (hw : ∀ x, HasDerivAt w (d x) x) (hd : Continuous d)
    (hs : (∀ x, 0 ≤ d x) ∨ (∀ x, d x ≤ 0)) :
    (∫ x in a..b, slopeMass T w d x) ≤ Real.pi / √T := by
  have hm := slope_mass_signed (a := a) (b := b) hT hw hd
  unfold slopeMass
  rcases hs with h|h
  · simp_rw [fun x => abs_of_nonneg (h x)]
    exact (le_abs_self _).trans hm
  · simp_rw [fun x => abs_of_nonpos (h x),neg_div]
    rw [intervalIntegral.integral_neg]
    exact (neg_le_abs _).trans hm

lemma reg_comp (hT : 0 < T) {x : ℝ} (hw : HasDerivAt w (d x) x) :
    HasDerivAt (fun y => reg T (w y)) (regD T (w x) * d x) x := by
  have h : HasDerivAt (reg T) (regD T (w x)) (w x) := by
    simpa using reg_deriv hT 0 (w x)
  exact h.comp x hw

end B22Real
end
end UnitRealVdcWeight

/- Source unit RealVdcParts.lean -/
section UnitRealVdcParts
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Gamma

variable {T M B a b : ℝ} {w d : ℝ → ℝ} {F Z R : ℝ → ℂ}
def error (T : ℝ) (w d : ℝ → ℝ) (F Z R : ℝ → ℂ) (x : ℝ) :=
  ((regD T (w x) * d x : ℝ):ℂ) * Z x + (reg T (w x):ℂ) * R x -
  ((T/(T+(w x)^2):ℝ):ℂ) * F x

lemma error_cont (hT : 0 < T) (hw : Continuous w) (hd : Continuous d)
    (hf : Continuous F) (hz : Continuous Z) (hr : Continuous R) :
    Continuous (error T w d F Z R) := by
  have h : Continuous fun x => T+(w x)^2 := continuous_const.add (hw.pow 2)
  have hn (x : ℝ) : T+(w x)^2 ≠ 0 := (show 0 < T+(w x)^2 by positivity).ne'
  have hg : Continuous fun x => reg T (w x) := hw.neg.div h hn
  have hk : Continuous fun x => regD T (w x) :=
    ((hw.pow 2).sub continuous_const).div (h.pow 2) (fun x => pow_ne_zero 2 (hn x))
  exact (((Complex.continuous_ofReal.comp (hk.mul hd)).mul hz).add
    ((Complex.continuous_ofReal.comp hg).mul hr)).sub
    ((Complex.continuous_ofReal.comp (continuous_const.div h hn)).mul hf)

lemma weighted_deriv (hT : 0 < T) {x : ℝ}
    (hw : HasDerivAt w (d x) x)
    (hz : HasDerivAt Z (-(w x:ℂ)*F x+R x) x) :
    HasDerivAt (fun y => (reg T (w y):ℂ) * Z y) (1*F x + error T w d F Z R x) x := by
  convert (reg_comp hT hw).ofReal_comp.mul hz using 1
  have he : (reg T (w x):ℂ)* (-(w x:ℂ)) = 1 - ((T/(T+(w x)^2):ℝ):ℂ) := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub]
    congr 1
    unfold reg
    field_simp
    ring
  unfold error
  rw [mul_add (reg T (w x):ℂ),← mul_assoc (reg T (w x):ℂ) _ (F x),he]
  ring

lemma weighted_end (hT : 0 < T) {x : ℝ} (hz : ‖Z x‖ ≤ M) (w : ℝ → ℝ) :
    ‖(reg T (w x):ℂ) * Z x‖ ≤ M/√T := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (reg_bound hT _) hz (norm_nonneg _) (by positivity)).trans
    (by rw [one_div,inv_mul_eq_div])

lemma weighted_error (hT : 0 < T) {x : ℝ}
    (hz : ‖Z x‖ ≤ M) (hr : ‖R x‖ ≤ B) (hf : T*‖F x‖ ≤ M*|d x|) (w : ℝ → ℝ) :
    ‖error T w d F Z R x‖ ≤ 2*M * slopeMass T w d x + B/√T := by
  have hp : 0 < T+(w x)^2 := by positivity
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (regD_bound hT (w x))
    (abs_nonneg (d x))) hz (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (reg_bound hT (w x)) hr (norm_nonneg _) (by positivity)
  have h3 := div_le_div_of_nonneg_right hf hp.le
  unfold error
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hT hp)]
  refine (add_le_add (add_le_add h1 h2) (show T/(T+w x^2)*‖F x‖ ≤ M*|d x|/(T+w x^2) by
      rw [div_mul_eq_mul_div]; exact h3)).trans (le_of_eq ?_)
  unfold slopeMass
  ring

end B22Real
end
end UnitRealVdcParts

/- Source unit RealVdc.lean -/
section UnitRealVdc
/- A one-variable differential identity with an allowed remainder.
   w may be increasing or decreasing, and may have a zero in the interval. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Gamma

theorem real_ibp {T M B a b : ℝ} {w d : ℝ → ℝ} {F Z R : ℝ → ℂ}
    (hT : 0 < T) (hab : a ≤ b) (hm : 0 ≤ M)
    (hw : ∀ x, HasDerivAt w (d x) x) (hd : Continuous d)
    (hs : (∀ x, 0 ≤ d x) ∨ (∀ x, d x ≤ 0))
    (hf : Continuous F) (hr : Continuous R)
    (hz : ∀ x, HasDerivAt Z (-(w x:ℂ)*F x+R x) x)
    (hZ : ∀ x ∈ Icc a b, ‖Z x‖ ≤ M) (hR : ∀ x ∈ Icc a b, ‖R x‖ ≤ B)
    (hF : ∀ x ∈ Icc a b, T*‖F x‖ ≤ M*|d x|) :
    ‖∫ x in a..b, F x‖ ≤ (10*M+(b-a)*B)/√T := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun x => (hz x).continuousAt
  have hmc := slopeMass_cont hT hwc hd
  have h := ibp_bound hab hf (error_cont hT hwc hd hf hzc hr)
    (g := fun x => 2*M * slopeMass T w d x + B/√T)
    ((continuous_const.mul hmc).add continuous_const)
    (fun x => weighted_deriv hT (hw x) (hz x))
    (fun x hx => weighted_error hT (hZ x hx) (hR x hx) (hF x hx) w)
  have hI : Continuous (fun x => 2*M*slopeMass T w d x) := continuous_const.mul hmc
  rw [norm_one,one_mul,intervalIntegral.integral_add
    (hI.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at h
  refine h.trans ((add_le_add (add_le_add (weighted_end hT (hZ b (right_mem_Icc.mpr hab)) w)
    (weighted_end hT (hZ a (left_mem_Icc.mpr hab)) w))
    (add_le_add (mul_le_mul_of_nonneg_left (slope_mass hT hw hd hs) (by positivity)) le_rfl)).trans ?_)
  have hp := Real.sqrt_pos_of_pos hT
  field_simp
  nlinarith [Real.pi_lt_four]

end B22Real
end
end UnitRealVdc

/- Source unit RealRay.lean -/
section UnitRealRay
/- The original compact Fourier–Mellin kernel in angular coordinates.
   Multiplication by x and differentiation preserves the cutoff class. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set Filter B22Smooth
open scoped ContDiff Topology

def euler (W : ℝ → ℂ) (x : ℝ) := (x:ℂ)*deriv W x
def path (l t s y : ℝ) := Complex.exp ((↑(l*s*Real.exp y-t*y : ℝ):ℂ)*Complex.I)
def ray (W : ℝ → ℂ) (l t s y : ℝ) := W (Real.exp y) * path l t s y
def focus (W : ℝ → ℂ) (l t s : ℝ) := ∫ y in (-1:ℝ)..2, ray W l t s y

variable {W : ℝ → ℂ}
lemma euler_cut (hw : Cutoff W) : Cutoff (euler W) := by
  have hd : ContDiff ℝ ∞ (deriv W) := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ W) := hw.smooth.fderiv_right (by simp)
    exact hf.clm_apply contDiff_const
  refine ⟨(Complex.ofRealCLM.contDiff).mul hd,fun x hx => ?_⟩
  have he : W =ᶠ[𝓝 x] fun _ => 0 := by
    rcases hx with h|h
    · filter_upwards [gt_mem_nhds h] with y hy using hw.outside y (Or.inl hy)
    · filter_upwards [lt_mem_nhds h] with y hy using hw.outside y (Or.inr hy)
  unfold euler
  rw [he.deriv.eq_of_nhds]
  simp

lemma path_norm (l t s y : ℝ) : ‖path l t s y‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

lemma ray_norm (W : ℝ → ℂ) (l t s y : ℝ) : ‖ray W l t s y‖ = ‖W (Real.exp y)‖ := by
  rw [ray,norm_mul,path_norm,mul_one]

lemma ray_cont (hw : Cutoff W) (l t s : ℝ) : Continuous (ray W l t s) :=
  (hw.smooth.continuous.comp Real.continuous_exp).mul (by unfold path; fun_prop)

lemma focus_phi (hw : Cutoff W) (l t τ : ℝ) :
    Phi W (l*τ) t = focus W l t (turn*τ) := by
  rw [hw.log_formula,focus,logPhi]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [ray,path,phase,turn]
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma y_deriv (hw : Cutoff W) (l t s y : ℝ) :
    HasDerivAt (ray W l t s) (ray (euler W) l t s y +
      ray W l t s y*((↑(l*s*Real.exp y-t : ℝ):ℂ)*Complex.I)) y := by
  have hW := ((hw.smooth.differentiable (by simp)) (Real.exp y)).hasDerivAt
  have hA := hW.scomp y (Real.hasDerivAt_exp y)
  have hB : HasDerivAt (path l t s)
      (path l t s y*((↑(l*s*Real.exp y-t : ℝ):ℂ)*Complex.I)) y := by
    have h := ((Real.hasDerivAt_exp y).const_mul (l*s)).sub ((hasDerivAt_id' y).const_mul t)
    simpa only [path,mul_one,Pi.sub_apply] using! (h.ofReal_comp.mul_const Complex.I).cexp
  convert hA.mul hB using 1 <;> first | rfl | simp only [ray,euler,Function.comp_apply,Complex.real_smul,mul_assoc]

lemma weighted_y_deriv (hw : Cutoff W) (l t s y : ℝ) :
    HasDerivAt (fun x => Complex.I*ray W l t s x)
      (-(↑(l*s*Real.exp y-t : ℝ):ℂ)*ray W l t s y + Complex.I*ray (euler W) l t s y) y := by
  convert (y_deriv hw l t s y).const_mul Complex.I using 1
  ring_nf
  rw [Complex.I_sq]
  ring

end B22Real
end
end UnitRealRay

/- Source unit RealInner.lean -/
section UnitRealInner
/- A uniform bound for a single compact Mellin kernel.
   The phase y ↦ l*s*exp(y)-t*y has monotone derivative in both signs. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth

variable {W : ℝ → ℂ}

lemma weight_bound (h : Cutoff W) :
    ∃ A : ℝ, 0 < A ∧ ∀ y ∈ Icc (-1:ℝ) 2, ‖W (Real.exp y)‖ ≤ A := by
  obtain ⟨A,ha⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (h.smooth.continuous.comp Real.continuous_exp).continuousOn
  exact ⟨|A|+1,by positivity,fun y hy => (ha y hy).trans
    ((le_abs_self A).trans (le_add_of_nonneg_right (by norm_num)))⟩

lemma support_bound (h : Cutoff W) {A y : ℝ} (ha : 0 < A) (hy : ‖W (Real.exp y)‖ ≤ A) :
    ‖W (Real.exp y)‖ ≤ 2*A*Real.exp y := by
  rcases lt_or_ge (Real.exp y) (1/2) with h₁|h₁
  · rw [h.outside _ (Or.inl h₁),norm_zero]
    positivity
  · exact hy.trans (by nlinarith)

theorem inner (h : Cutoff W) :
    ∃ C : ℝ, 0 < C ∧ ∀ l t s : ℝ, 0 < l → 0 < |s| →
      ‖focus W l t s‖ ≤ C/√(l*|s|) := by
  obtain ⟨A,ha,hA⟩ := weight_bound h
  obtain ⟨B,hb,hB⟩ := weight_bound (euler_cut h)
  refine ⟨10*(2*A)+(2-(-1))*B,by positivity,fun l t s hl hs => ?_⟩
  have hw (y : ℝ) : HasDerivAt (fun z => l*s*Real.exp z-t) (l*s*Real.exp y) y :=
    ((Real.hasDerivAt_exp y).const_mul (l*s)).sub_const t
  refine real_ibp (M := 2*A) (B := B) (by positivity) (by norm_num)
    (by positivity) hw (continuous_const.mul Real.continuous_exp) ?_
    (ray_cont h l t s) (continuous_const.mul (ray_cont (euler_cut h) l t s))
    (weighted_y_deriv h l t s) ?_ ?_ ?_
  · rcases le_total 0 (l*s) with h₁|h₁
    · exact Or.inl fun y => mul_nonneg h₁ (Real.exp_pos _).le
    · exact Or.inr fun y => mul_nonpos_of_nonpos_of_nonneg h₁ (Real.exp_pos _).le
  · intro y hy
    rw [norm_mul,Complex.norm_I,one_mul,ray_norm]
    exact (hA y hy).trans (by linarith)
  · intro y hy
    rw [Pi.mul_apply,norm_mul,Complex.norm_I,one_mul,ray_norm]
    exact hB y hy
  · intro y hy
    rw [ray_norm,abs_mul,abs_mul,abs_of_pos hl,abs_of_pos (Real.exp_pos y)]
    exact (mul_le_mul_of_nonneg_left (support_bound h ha (hA y hy))
      (by positivity : 0 ≤ l*|s|)).trans (le_of_eq (by ring))

end B22Real
end
end UnitRealInner

/- Source unit RealInnerTail.lean -/
section UnitRealInnerTail
/- The pointwise square-root saving carries a full quadratic tail. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth

lemma triple_tail {T l t s : ℝ} (hT : 1 ≤ T) (hl : l ∈ Ioc (0:ℝ) 1)
    (hs : |s| ≤ 16*T) (ht : 1600*T < |t|) :
    100*|l*(s/turn)| ≤ |t| ∧ (1+|t|/T)^2*√(l*|s|) ≤ 4*|t|^3 := by
  have hp := turn_pos
  have hu : 1 ≤ turn := by unfold turn; linarith [Real.pi_gt_three]
  have ht' : 1 ≤ |t| := by linarith
  have hl' : l*|s| ≤ |s| := mul_le_of_le_one_left (abs_nonneg _) hl.2
  have hb : |t|/T ≤ |t| := div_le_self (abs_nonneg _) hT
  constructor
  · rw [abs_mul,abs_div,abs_of_pos hl.1,abs_of_pos hp,←mul_div_assoc]
    have := (div_le_self (mul_nonneg hl.1.le (abs_nonneg s)) hu).trans hl'
    linarith
  · have hg : √(l*|s|) ≤ |t| := by
      rw [Real.sqrt_le_iff]
      exact ⟨abs_nonneg _,by nlinarith⟩
    have hd : 0 < T := by linarith
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t|/T)
      (show 1+|t|/T ≤ 2*|t| by linarith) 2) hg (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)

theorem inner_tail {W : ℝ → ℂ} (h : Cutoff W) :
    ∃ C : ℝ, 0 < C ∧ ∀ T l t s : ℝ, 1 ≤ T → l ∈ Ioc (0:ℝ) 1 → T ≤ |s| → |s| ≤ 16*T →
      ‖focus W l t s‖ ≤ C * fall T t / √(l*|s|) := by
  obtain ⟨A,hA,ha⟩ := inner h
  obtain ⟨B,hB,hb⟩ := review_tail h 3
  refine ⟨A*1601^2+4*B,by positivity,fun T l t s hT hl hs hu => ?_⟩
  have ht : 0 < T := by linarith
  have hp := ht.trans_le hs
  have hl' := hl.1
  have hd : 0 < √(l*|s|) := by positivity
  rw [fall,mul_one_div,le_div_iff₀ hd,le_div_iff₀ (by positivity),mul_assoc]
  rcases le_or_gt |t| (1600*T) with he|he
  · have hf : 1+|t|/T ≤ 1601 := by
      have hx := (div_le_iff₀ ht).mpr he
      linarith
    refine (mul_le_mul (ha l t s hl' hp) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hf 2) hd.le) (by positivity) (by positivity)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    linarith
  · have hy : 0 < |t| := by linarith
    obtain ⟨hg,hk⟩ := triple_tail hT hl hu he
    have hz := hb _ _ (abs_pos.mp hy) hg
    rw [focus_phi h,mul_div_cancel₀ _ turn_pos.ne'] at hz
    rw [mul_comm (√(l*|s|))]
    refine (mul_le_mul hz hk (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm,div_mul_cancel₀ _ (pow_pos hy 3).ne']
    linarith

end B22Real
end
end UnitRealInnerTail

/- Source unit RealEvolution.lean -/
section UnitRealEvolution
/- Differentiate in the angular arc variable and transfer that derivative
   onto the compact cutoff. This produces one Euler derivative per factor. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set Filter B22Smooth

def speed (W : ℝ → ℂ) (l t s y : ℝ) :=
    ray W l t s y * ((↑(l*Real.exp y : ℝ):ℂ)*Complex.I)
def motion (W : ℝ → ℂ) (l t s : ℝ) := ∫ y in (-1:ℝ)..2, speed W l t s y

variable {W : ℝ → ℂ}
lemma speed_cont (h : Cutoff W) (l t s : ℝ) : Continuous (speed W l t s) :=
  (ray_cont h l t s).mul (by fun_prop)

lemma s_deriv (W : ℝ → ℂ) (l t s y : ℝ) :
    HasDerivAt (fun z => ray W l t z y) (speed W l t s y) s := by
  have hd := (((hasDerivAt_id' s).const_mul l).mul_const (Real.exp y)).sub_const (t*y)
  simpa only [ray,speed,path,mul_one,mul_assoc] using!
    ((hd.ofReal_comp.mul_const Complex.I).cexp.const_mul (W (Real.exp y)))

theorem focus_deriv (h : Cutoff W) (l t s : ℝ) :
    HasDerivAt (focus W l t) (motion W l t s) s := by
  have hab : (-1:ℝ) ≤ 2 := by norm_num
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1:ℝ) 2)) (F := ray W l t) (F' := speed W l t)
    (bound := fun y => ‖speed W l t s y‖) (x₀ := s) (s := univ) (by simp)
    (Eventually.of_forall fun z => (ray_cont h l t z).aestronglyMeasurable)
    ((ray_cont h l t s).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (speed_cont h l t s).aestronglyMeasurable
    (ae_of_all _ fun y z _ => by simp only [speed,norm_mul,ray_norm,le_refl])
    (((speed_cont h l t s).norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun y z _ => s_deriv W l t z y)
  unfold focus motion
  simp_rw [intervalIntegral.integral_of_le hab]
  exact hi.2

lemma focus_cont (h : Cutoff W) (l t : ℝ) : Continuous (focus W l t) :=
  continuous_iff_continuousAt.mpr fun s => (focus_deriv h l t s).continuousAt

theorem evolution (h : Cutoff W) (l t s : ℝ) :
    (s:ℂ)*motion W l t s = (t:ℂ)*Complex.I*focus W l t s - focus (euler W) l t s := by
  have hd (y : ℝ) : HasDerivAt (ray W l t s)
      (ray (euler W) l t s y + (s:ℂ)*speed W l t s y -
        (t:ℂ)*Complex.I*ray W l t s y) y := by
    convert y_deriv h l t s y using 1
    unfold speed
    push_cast
    ring
  have hc := ray_cont (euler_cut h) l t s
  have hm : Continuous (fun y => (s:ℂ)*speed W l t s y) :=
    continuous_const.mul (speed_cont h l t s)
  have hf : Continuous (fun y => (t:ℂ)*Complex.I*ray W l t s y) :=
    continuous_const.mul (ray_cont h l t s)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 2) (f := ray W l t s)
    (f' := fun y => ray (euler W) l t s y + (s:ℂ)*speed W l t s y -
        (t:ℂ)*Complex.I*ray W l t s y)
    (fun y _ => hd y) (((hc.add hm).sub hf).intervalIntegrable _ _)
  have h1 : ray W l t s (-1) = 0 := by rw [ray,h.outside _ (Or.inl exp_left),zero_mul]
  have h2 : ray W l t s 2 = 0 := by rw [ray,h.outside _ (Or.inr exp_right),zero_mul]
  have ha : Continuous (fun y => ray (euler W) l t s y + (s:ℂ)*speed W l t s y) :=
    hc.add hm
  rw [h1,h2,sub_zero,intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sub_eq_zero] at hi
  exact eq_sub_of_add_eq' hi

end B22Real
end
end UnitRealEvolution

/- Source unit RealTarget.lean -/
section UnitRealTarget
/- The target contributes a linear term in the angular variable.
   Both Mellin coordinates occur with the same sign, and the two amplitudes
   may be different. No special-function transform enters this identity. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth B22Gamma

def coupled (W Z : ℝ → ℂ) (l r t u s : ℝ) :=
    B22Gamma.oscillation s * focus W l t s * focus Z r u s
def residual (W Z : ℝ → ℂ) (l r t u s : ℝ) :=
    Complex.I * (coupled (euler W) Z l r t u s + coupled W (euler Z) l r t u s -
      coupled W Z l r t u s)

variable {W Z : ℝ → ℂ}

lemma coupled_cont (h : Cutoff W) (k : Cutoff Z) (l r t u : ℝ) :
    Continuous (coupled W Z l r t u) :=
  ((show Continuous B22Gamma.oscillation by unfold B22Gamma.oscillation; fun_prop).mul
     (focus_cont h l t)).mul (focus_cont k r u)

lemma residual_cont (h : Cutoff W) (k : Cutoff Z) (l r t u : ℝ) :
    Continuous (residual W Z l r t u) :=
  continuous_const.mul (((coupled_cont (euler_cut h) k l r t u).add
    (coupled_cont h (euler_cut k) l r t u)).sub (coupled_cont h k l r t u))

lemma coupled_deriv (h : Cutoff W) (k : Cutoff Z) (l r t u s : ℝ) :
    HasDerivAt (fun x : ℝ => (x:ℂ)*coupled W Z l r t u x)
      (coupled W Z l r t u s - (↑(s-(t+u):ℝ):ℂ)*Complex.I*coupled W Z l r t u s -
        (coupled (euler W) Z l r t u s + coupled W (euler Z) l r t u s)) s := by
  have ho : HasDerivAt B22Gamma.oscillation (B22Gamma.oscillation s * -Complex.I) s := by
    change HasDerivAt (fun y : ℝ => Complex.exp (-(y:ℂ)*Complex.I)) _ s
    simpa [B22Gamma.oscillation] using ((hasDerivAt_id' s).ofReal_comp.neg.mul_const Complex.I).cexp
  have hp := (hasDerivAt_id' s).ofReal_comp.mul
    ((ho.mul (focus_deriv h l t s)).mul (focus_deriv k r u s))
  convert hp using 1
  · rfl
  simp only [coupled,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -(B22Gamma.oscillation s * focus Z r u s) * (evolution h l t s) -
    (B22Gamma.oscillation s * focus W l t s) * (evolution k r u s)

theorem coupled_weighted (h : Cutoff W) (k : Cutoff Z) (l r t u s : ℝ) :
    HasDerivAt (fun x : ℝ => -Complex.I*((x:ℂ)*coupled W Z l r t u x))
      (-(↑(s-(t+u):ℝ):ℂ)*coupled W Z l r t u s + residual W Z l r t u s) s := by
  convert (coupled_deriv h k l r t u s).const_mul (-Complex.I) using 1
  unfold residual
  ring_nf
  rw [Complex.I_sq]
  ring

end B22Real
end
end UnitRealTarget

/- Source unit RealEnvelope.lean -/
section UnitRealEnvelope
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth

def Envelope (W : ℝ → ℂ) (C : ℝ) : Prop :=
    ∀ T l t s : ℝ, 1 ≤ T → l ∈ Ioc (0:ℝ) 1 → T ≤ |s| → |s| ≤ 16*T →
      ‖focus W l t s‖ ≤ C * fall T t / √(l*|s|)
def cost (A B T l r t u : ℝ) := (A*fall T t)*(B*fall T u)/√(l*r)

variable {W Z : ℝ → ℂ} {A B T l r t u s : ℝ}

lemma Envelope.mono (h : Envelope W A) (hab : A ≤ B) : Envelope W B := by
  intro T l t s ht hl hu hv
  exact (h T l t s ht hl hu hv).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (fall_pos (by linarith : 0 < T) _).le) (by positivity))

lemma combined (h : Cutoff W) :
    ∃ A : ℝ, 0 < A ∧ Envelope W A ∧ Envelope (euler W) A := by
  obtain ⟨A,ha,hA⟩ := inner_tail h
  obtain ⟨B,hb,hB⟩ := inner_tail (euler_cut h)
  exact ⟨A+B,by positivity,Envelope.mono hA (by linarith),Envelope.mono hB (by linarith)⟩

lemma cost_pos (ha : 0 < A) (hb : 0 < B) (ht : 1 ≤ T)
    (hl : l ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1) (t u : ℝ) :
    0 < cost A B T l r t u := by
  have h : 0 < T := by linarith
  exact div_pos (mul_pos (mul_pos ha (fall_pos h t)) (mul_pos hb (fall_pos h u)))
    (Real.sqrt_pos_of_pos (mul_pos hl.1 hr.1))

lemma sqrt_pair (hl : 0 < l) (hr : 0 < r) (s : ℝ) :
    √(l*|s|)*√(r*|s|) = √(l*r)*|s| := by
  rw [Real.sqrt_mul hl.le,Real.sqrt_mul hr.le,Real.sqrt_mul hl.le,
    mul_mul_mul_comm,Real.mul_self_sqrt (abs_nonneg _)]

lemma coupled_bound (h : Envelope W A) (k : Envelope Z B)
    (ht : 1 ≤ T) (hl : l ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : T ≤ |s|) (hu : |s| ≤ 16*T) (t u : ℝ) :
    ‖coupled W Z l r t u s‖ ≤ cost A B T l r t u / |s| := by
  have hx := h _ _ t _ ht hl hs hu
  have hy := k _ _ u _ ht hr hs hu
  rw [coupled,norm_mul,norm_mul,B22Gamma.oscillation_norm,one_mul]
  refine (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)).trans (le_of_eq ?_)
  rw [div_mul_div_comm,sqrt_pair hl.1 hr.1,cost]
  ring

lemma residual_bound (h : Envelope W A) (h' : Envelope (euler W) A)
    (k : Envelope Z B) (k' : Envelope (euler Z) B)
    (ht : 1 ≤ T) (hl : l ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : T ≤ |s|) (hu : |s| ≤ 16*T) (t u : ℝ) :
    ‖residual W Z l r t u s‖ ≤ 3 * cost A B T l r t u / |s| := by
  rw [residual,norm_mul,Complex.norm_I,one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (coupled_bound h' k ht hl hr hs hu t u)
      (coupled_bound h k' ht hl hr hs hu t u))) (coupled_bound h k ht hl hr hs hu t u)).trans ?_)
  exact le_of_eq (by ring)

end B22Real
end
end UnitRealEnvelope

/- Source unit RealProduct.lean -/
section UnitRealProduct
/- Second application of the real integration bound, now in s.
   The interval may be any subinterval in the positive or negative band. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth

theorem angular {W Z : ℝ → ℂ} (h : Cutoff W) (k : Cutoff Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ T a b l r t u : ℝ, 1 ≤ T → a ≤ b →
      (∀ s ∈ Icc a b, T ≤ |s| ∧ |s| ≤ 16*T) → l ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) 1 →
      ‖∫ s in a..b, coupled W Z l r t u s‖ ≤
        C/√(l*r*T) * fall T t * fall T u := by
  obtain ⟨A,hA,ha,ha'⟩ := combined h
  obtain ⟨B,hB,hb,hb'⟩ := combined k
  refine ⟨106*A*B,by positivity,fun T a b l r t u ht hab hs hl hr => ?_⟩
  let M := cost A B T l r t u
  have hm : 0 < M := cost_pos hA hB ht hl hr t u
  have hT : 0 < T := by linarith
  have he (s : ℝ) (hh : s ∈ Icc a b) : |s| * ‖coupled W Z l r t u s‖ ≤ M := by
    have hp := hT.trans_le (hs s hh).1
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (coupled_bound ha hb ht hl hr (hs s hh).1 (hs s hh).2 t u)
  have hd (s : ℝ) : HasDerivAt (fun x => x-(t+u)) 1 s :=
    (hasDerivAt_id' s).sub_const _
  have hi : ‖∫ s in a..b, coupled W Z l r t u s‖ ≤ (10*M+(b-a)*(3*M/T))/√T := by
    refine real_ibp (w := fun x => x-(t+u)) (d := fun _ => 1)
      (R := residual W Z l r t u) hT hab hm.le hd continuous_const
      (Or.inl (fun _ => zero_le_one)) (coupled_cont h k l r t u) (residual_cont h k l r t u)
      (coupled_weighted h k l r t u) ?_ ?_ ?_
    · intro s hx
      rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact he s hx
    · intro s hx
      exact (residual_bound ha ha' hb hb' ht hl hr (hs s hx).1 (hs s hx).2 t u).trans
        (div_le_div_of_nonneg_left (by positivity) hT (hs s hx).1)
    · intro s hx
      rw [abs_one,mul_one]
      exact (mul_le_mul_of_nonneg_right (hs s hx).1 (norm_nonneg _)).trans (he s hx)
  have hw : b-a ≤ 32*T := by
    linarith [(hs a (left_mem_Icc.mpr hab)).2,(hs b (right_mem_Icc.mpr hab)).2,
      neg_le_abs a,le_abs_self b]
  refine hi.trans ((div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hw (by positivity))) (by positivity)).trans (le_of_eq ?_))
  unfold M cost
  rw [Real.sqrt_mul (mul_pos hl.1 hr.1).le]
  have hu := Real.sqrt_pos_of_pos (mul_pos hl.1 hr.1)
  field_simp
  ring

end B22Real
end
end UnitRealProduct

/- Source unit RealPair.lean -/
section UnitRealPair
/- Formula (54) sharpened by a square root in each independent scale.
   K and convert_band are simply the original definition and change of units. -/
noncomputable section
namespace B22Real
open Complex Real MeasureTheory Set B22Smooth

variable {W Z : ℝ → ℂ}
lemma to_angular (h : Cutoff W) (k : Cutoff Z) (l r t u a b : ℝ) :
    ‖K W Z l r t u a b‖ =
      turn⁻¹ * ‖∫ s in turn*a..turn*b, coupled W Z l r t u s‖ := by
  have he : K W Z l r t u a b = ∫ τ in a..b, coupled W Z l r t u (turn*τ) := by
    unfold K coupled
    simp_rw [focus_phi h,focus_phi k]
    rfl
  rw [he,intervalIntegral.integral_comp_mul_left (coupled W Z l r t u) turn_pos.ne',
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr turn_pos)]

theorem sqrt_pair_bound (h : Cutoff W) (k : Cutoff Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ T a b l r t u : ℝ, 1 ≤ T → a ≤ b →
      (∀ τ ∈ Icc a b, T ≤ |τ| ∧ |τ| ≤ 2*T) → l ∈ Ioc (0:ℝ) 1 → r ∈ Ioc (0:ℝ) 1 →
      ‖K W Z l r t u a b‖ ≤ C/√(l*r*T) * fall T t * fall T u := by
  obtain ⟨C,hC,hg⟩ := angular h k
  have hp := turn_pos
  refine ⟨turn⁻¹*C,by positivity,fun T a b l r t u ht hab hs hl hr => ?_⟩
  rw [to_angular h k]
  refine (mul_le_mul_of_nonneg_left (hg _ _ _ _ _ t u ht
    (mul_le_mul_of_nonneg_left hab hp.le) (convert_band hs) hl hr) (by positivity :
    0 ≤ turn⁻¹)).trans (le_of_eq ?_)
  ring

end B22Real
end
end UnitRealPair

/- Source unit Smooth56Limit.lean -/
section UnitSmooth56Limit
/- Remove the finite frequency window inside the target integral.
   The inputs need only be bounded and continuous. -/
noncomputable section
namespace B22Smooth
open MeasureTheory Set Filter B22Gamma
open scoped Topology

variable {W Z X Y : ℝ → ℂ} {T V l r M N a b : ℝ}

lemma Cutoff.scalar_split (h : Cutoff W) (hc : Continuous X) (hb : ∀ t, ‖X t‖ ≤ M)
    (V s : ℝ) :
    output W X s = output W (clip V X) s + tail W X V s := by
  have hi : Integrable (fun t => Phi W s t * X t) := h.joint_int hc hb s
  rw [Cutoff.clip_eq,output,← integral_add_compl (s := Icc (-V) V) measurableSet_Icc hi,
    mul_add]
  rfl

lemma Cutoff.clip_tendsto (h : Cutoff W) (hc : Continuous X) (hb : ∀ t, ‖X t‖ ≤ M)
    (s : ℝ) :
    Tendsto (fun V => output W (clip V X) s) atTop (𝓝 (output W X s)) := by
  have hi : Integrable (fun t => Phi W s t * X t) := h.joint_int hc hb s
  refine (tendsto_const_nhds.mul
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with V hV
  rw [id_eq,Cutoff.clip_eq,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (neg_le_self hV)]

lemma Cutoff.clip_uniform (h : Cutoff W) (hc : Continuous X) (hb : ∀ t, ‖X t‖ ≤ M)
    (hl : |l| ≤ 1) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V ≥ 100*T, ∀ s ∈ Icc (-T) T,
      ‖output W (clip V X) (l*s)‖ ≤ B := by
  obtain ⟨C,hC,hu⟩ := uniform_major h 0
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hp : 0 < 100*T := by positivity
  have hmaj (V : ℝ) (hv : 0 < V) : Majorizes W V (C/V) := by simpa only [Majorizes,B22Smooth.outside,Nat.zero_add,pow_one] using hu V hv
  have ho : ContinuousOn (fun s => output W X (l*s)) (Icc (-T) T) := by
    simp_rw [h.scalar_split hc hb (100*T)]
    exact ((h.clip_cont hc hp).comp (continuous_const.mul continuous_id)).continuousOn.add
      ((hmaj _ hp).cont hp h hc hb le_rfl hl)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ho
  refine ⟨|B|+C/(100*T)*M,by positivity,fun V hV s hs => ?_⟩
  have hv := hp.trans_le hV
  have hh := (hmaj V hv).point hv (by positivity) hb (scale_in_band hV hl hs)
  have he := h.scalar_split hc hb V (l*s)
  rw [eq_sub_of_add_eq he.symm]
  refine (norm_sub_le _ _).trans (add_le_add ((hB s hs).trans (le_abs_self B)) ?_)
  exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le hp hV) hm)

def target (W Z X Y : ℝ → ℂ) (l r a b : ℝ) :=
  ∫ s in a..b, B22Gamma.oscillation (turn*s) * output W X (l*s) * output Z Y (r*s)

theorem target_tendsto (h : Cutoff W) (g : Cutoff Z)
    (hx : Continuous X) (hy : Continuous Y) (hb : ∀ t, ‖X t‖ ≤ M) (hd : ∀ u, ‖Y u‖ ≤ N)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) (hT : 0 < T) (hab : a ≤ b)
    (hs : ∀ s ∈ Icc a b, |s| ≤ 2*T) :
    Tendsto (fun V => target W Z (clip V X) (clip V Y) l r a b) atTop
      (𝓝 (target W Z X Y l r a b)) := by
  obtain ⟨B,hB,hb'⟩ := h.clip_uniform hx hb hl (show 0 < 2*T by positivity)
  obtain ⟨C,_,hd'⟩ := g.clip_uniform hy hd hr (show 0 < 2*T by positivity)
  let F := fun V s => B22Gamma.oscillation (turn*s) * output W (clip V X) (l*s) *
    output Z (clip V Y) (r*s)
  let f := fun s => B22Gamma.oscillation (turn*s) * output W X (l*s) * output Z Y (r*s)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := f) (fun _ => B*C)
  · filter_upwards [eventually_gt_atTop 0] with V hV
    have ho : Continuous (fun s => B22Gamma.oscillation (turn*s)) := by
      unfold B22Gamma.oscillation; fun_prop
    exact ((ho.mul ((h.clip_cont hx hV).comp (continuous_const.mul continuous_id))).mul
      ((g.clip_cont hy hV).comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (100*(2*T))] with V hV
    refine ae_of_all _ fun s hss => ?_
    have hsi : s ∈ Icc a b := by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hss
    have hj := abs_le.mp (hs s hsi)
    unfold F
    rw [norm_mul,norm_mul,oscillation_norm,one_mul]
    exact mul_le_mul (hb' V hV s hj) (hd' V hV s hj) (norm_nonneg _) hB
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun s _ =>
      (tendsto_const_nhds.mul (h.clip_tendsto hx hb _)).mul (g.clip_tendsto hy hd _)

end B22Smooth
end
end UnitSmooth56Limit

/- Source unit Smooth55Weight.lean -/
section UnitSmooth55Weight
/- Transfer a mean bound growing at most linearly with the radius to
   the integrable weight used on each side of (55). -/
noncomputable section
namespace B22Smooth
open Real MeasureTheory Set Filter
open scoped Topology

variable {T D d : ℝ} {f : ℝ → ℝ}

def LinearMean (f : ℝ → ℝ) (T D : ℝ) :=
  ∀ d : ℝ, 1 ≤ d → (∫ t in Icc (-(d*T)) (d*T), f t) ≤ d*D

lemma fall_one (hT : 0 < T) (t : ℝ) : fall T t ≤ 1 := by
  unfold fall
  exact div_le_self zero_le_one (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

lemma fall_outer (hT : 0 < T) (hd : 0 < d) {t : ℝ} (h : t ∉ Icc (-(d*T)) (d*T)) :
    fall T t ≤ 1/d^2 := by
  have hu : d ≤ |t|/T := (le_div_iff₀ hT).mpr
    (le_of_not_ge fun hs => h (abs_le.mp hs))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ hd.le (by linarith) 2)

lemma fall_integrable (hT : 0 < T) (hc : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {M : ℝ} (hb : ∀ t, f t ≤ M) : Integrable (fun t => fall T t * f t) := by
  apply ((integrable_inv_one_add_sq.comp_div hT.ne').mul_const M).mono'
    (((fall_cont hT).mul hc).aestronglyMeasurable)
  refine ae_of_all _ fun t => ?_
  change ‖fall T t * f t‖ ≤ (1+(t/T)^2)⁻¹*M
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (fall_pos hT _).le (hn _))]
  refine mul_le_mul ?_ (hb t) (hn _) (by positivity)
  rw [fall,← one_div (1+(t/T)^2)]
  apply one_div_le_one_div_of_le (by positivity)
  have hp : 0 ≤ |t|/T := by positivity
  nlinarith [show (|t|/T)^2 = (t/T)^2 by simp [div_pow]]

def radius (f : ℝ → ℝ) (T d : ℝ) :=
  ∫ t in Icc (-(d*T)) (d*T), fall T t * f t

lemma LinearMean.step (h : LinearMean f T D) (hT : 0 < T) (hc : Continuous f)
    (hn : ∀ t, 0 ≤ f t) (hd : 1 ≤ d) :
    radius f T (2*d) ≤ radius f T d + (2*D)/d := by
  let S := Icc (-(d*T)) (d*T)
  let U := Icc (-(2*d*T)) (2*d*T)
  have hp : 0 < d := by linarith
  have hs : S ⊆ U := Icc_subset_Icc (by nlinarith) (by nlinarith)
  have sm : MeasurableSet S := measurableSet_Icc
  let g := fun t => fall T t * f t
  have hg : Continuous g := (fall_cont hT).mul hc
  have hi : IntegrableOn (S.indicator g) U := hg.integrableOn_Icc.indicator sm
  have hj : IntegrableOn (fun t => 1/d^2 * f t) U := (continuous_const.mul hc).integrableOn_Icc
  have he (t : ℝ) : g t ≤ S.indicator g t + 1/d^2*f t := by
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hn _))
    · rw [indicator_of_notMem ht,zero_add]
      exact mul_le_mul_of_nonneg_right (fall_outer hT hp ht) (hn _)
  have hu : IntegrableOn g U := hg.integrableOn_Icc
  unfold radius
  refine (integral_mono hu (hi.add hj) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,setIntegral_indicator sm,inter_eq_right.mpr hs]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (h (2*d) (by linarith))
    (by positivity : (0:ℝ) ≤ 1/d^2)).trans (le_of_eq (by field_simp)))

lemma LinearMean.dyadic (h : LinearMean f T D) (hT : 0 < T) (hc : Continuous f)
    (hn : ∀ t, 0 ≤ f t) (m : ℕ) :
    radius f T (2^m) ≤ 5*D-4*D/(2:ℝ)^m := by
  induction m with
  | zero =>
    rw [pow_zero,radius]
    have hg : Continuous (fun t => fall T t * f t) := (fall_cont hT).mul hc
    refine (integral_mono hg.integrableOn_Icc hc.integrableOn_Icc
      (fun t => mul_le_of_le_one_left (hn t) (fall_one hT t))).trans ?_
    exact (h 1 le_rfl).trans (le_of_eq (by ring))
  | succ m ih =>
    rw [pow_succ']
    refine (h.step hT hc hn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans ?_
    refine (add_le_add ih le_rfl).trans (le_of_eq ?_)
    field_simp
    ring

theorem LinearMean.weighted (h : LinearMean f T D) (hT : 0 < T) (hc : Continuous f)
    (hn : ∀ t, 0 ≤ f t) {M : ℝ} (hb : ∀ t, f t ≤ M) (hD : 0 ≤ D) :
    (∫ t, fall T t * f t) ≤ 5*D := by
  have hi := fall_integrable hT hc hn hb
  have hu := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hT
  have hd : Tendsto (fun m : ℕ => -((2:ℝ)^m*T)) atTop atBot := tendsto_neg_atTop_atBot.comp hu
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi hd hu)
  filter_upwards with m
  rw [intervalIntegral.integral_of_le (neg_le_self (by positivity)),← integral_Icc_eq_integral_Ioc]
  exact (h.dyadic hT hc hn m).trans (sub_le_self _ (by positivity))

end B22Smooth
end
end UnitSmooth55Weight

/- Source unit Smooth56Kernel.lean -/
section UnitSmooth56Kernel
/- Apply (54) inside the two Mellin integrals and keep both frequency weights. -/
noncomputable section
namespace B22Smooth
open Real MeasureTheory Set Filter B22Gamma
open scoped Topology

variable {W Z X Y : ℝ → ℂ} {T V l r M N a b C : ℝ}

def normed (X : ℝ → ℂ) (t : ℝ) := (turn:ℂ)⁻¹ * X t
def weightedMass (T : ℝ) (X : ℝ → ℂ) := ∫ t, fall T t * ‖X t‖
def amplitude (W X : ℝ → ℂ) (l s t : ℝ) := Phi W (l*s) t * normed X t

lemma normed_bound (X : ℝ → ℂ) (t : ℝ) : ‖normed X t‖ ≤ ‖X t‖ := by
  rw [normed,norm_mul,norm_inv,Complex.norm_of_nonneg turn_pos.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by unfold turn; linarith [Real.pi_gt_three]))

lemma Cutoff.amp_cont (h : Cutoff W) (hc : Continuous X) (l : ℝ) :
    Continuous (fun p : ℝ × ℝ => amplitude W X l p.1 p.2) := by
  have he : Continuous (fun p : ℝ × ℝ => Phi W (l*p.1) p.2) :=
    h.phi_cont.comp (f := fun p : ℝ × ℝ => (l*p.1,p.2)) (by fun_prop)
  exact he.mul (continuous_const.mul (hc.comp continuous_snd))

lemma clip_amp (hV : 0 < V) (W X : ℝ → ℂ) (l s : ℝ) :
    output W (clip V X) (l*s) = ∫ t in -V..V, amplitude W X l s t := by
  rw [Cutoff.clip_eq,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hV.le),← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [amplitude,normed]
  ring

theorem exchange (h : Cutoff W) (g : Cutoff Z)
    (hx : Continuous X) (hy : Continuous Y) (hV : 0 < V) (l r a b : ℝ) :
    target W Z (clip V X) (clip V Y) l r a b =
      ∫ t in -V..V, ∫ u in -V..V, K W Z l r t u a b * (normed X t * normed Y u) := by
  unfold target
  simp_rw [clip_amp hV]
  have ho : Continuous (fun s => B22Gamma.oscillation (turn*s)) := by
    unfold B22Gamma.oscillation; fun_prop
  rw [swap_product (F := amplitude W X l) (G := amplitude Z Y r)
    ho (h.amp_cont hx l) (g.amp_cont hy r)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine intervalIntegral.integral_congr fun u _ => ?_
  dsimp only [K,turn]
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun s _ => ?_
  dsimp only [amplitude]
  ring

lemma weighted_nn (X : ℝ → ℂ) (hT : 0 < T) : 0 ≤ weightedMass T X :=
  integral_nonneg (fun _ => mul_nonneg (fall_pos hT _).le (norm_nonneg _))

lemma lOne_le (hx : Continuous X) (hb : ∀ t, ‖X t‖ ≤ M) (hV : 0 < V) (hT : 0 < T) :
    lOne T V X ≤ weightedMass T X := by
  rw [lOne,intervalIntegral.integral_of_le (neg_le_self hV.le)]
  exact setIntegral_le_integral (fall_integrable hT hx.norm (fun _ => norm_nonneg _) hb)
    (ae_of_all _ fun t => mul_nonneg (fall_pos hT t).le (norm_nonneg _))

lemma exchange_bound (h : Cutoff W) (g : Cutoff Z) (hx : Continuous X) (hy : Continuous Y)
    (hV : 0 < V) (hT : 0 < T)
    (hk : ∀ t u, ‖K W Z l r t u a b‖ ≤ C * fall T t * fall T u) :
    ‖target W Z (clip V X) (clip V Y) l r a b‖ ≤ C * (lOne T V X * lOne T V Y) := by
  rw [exchange h g hx hy hV]
  let H := fun t u => C * ((fall T t * ‖X t‖) * (fall T u * ‖Y u‖))
  have hc := fall_cont hT
  have hg : Continuous (fun p : ℝ × ℝ => H p.1 p.2) :=
    continuous_const.mul (((hc.comp continuous_fst).mul (hx.comp continuous_fst).norm).mul
      ((hc.comp continuous_snd).mul (hy.comp continuous_snd).norm))
  refine (double_estimate (neg_le_self hV.le) hg (fun t u => ?_)).trans ?_
  · rw [norm_mul,norm_mul]
    have hn := mul_le_mul (normed_bound X t) (normed_bound Y u) (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul (hk t u) hn (by positivity)
      ((norm_nonneg _).trans (hk t u))).trans (le_of_eq (by unfold H; ring))
  · unfold H lOne
    simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    exact le_of_eq (by ring)

end B22Smooth
end
end UnitSmooth56Kernel

/- Source unit Smooth55Poly.lean -/
section UnitSmooth55Poly
/- Mean estimate (36) at modulus one and the sharp cubic divisor second moment. -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory B22Gamma B22V2

def dpoly (a : ℕ → ℂ) (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.Icc 1 m, a j * imaginaryPower j t

def dmass (a : ℕ → ℂ) (m : ℕ) :=
  ∑ j ∈ Finset.Icc 1 m, ‖a j‖

def product (a b : ℕ → ℂ) (m k : ℕ) (N t : ℝ) :=
  power N t * (dpoly a m t * dpoly b k t)

lemma dpoly_cont (a : ℕ → ℂ) (m : ℕ) : Continuous (dpoly a m) := by
  unfold dpoly
  exact continuous_finsetSum _ fun j hj => continuous_const.mul
    (continuous_iPower (Finset.mem_Icc.mp hj).1)

lemma dpoly_bound (a : ℕ → ℂ) (m : ℕ) (t : ℝ) : ‖dpoly a m t‖ ≤ dmass a m := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul,iPower_norm (Finset.mem_Icc.mp hj).1,mul_one]

variable {n m k : ℕ} {a b : ℕ → ℂ} {A B N L T C d : ℝ}

lemma product_cont (a b : ℕ → ℂ) (m k : ℕ) (hN : 0 < N) :
    Continuous (product a b m k N) :=
  (continuous_power hN).mul ((dpoly_cont a m).mul (dpoly_cont b k))

lemma product_norm (a b : ℕ → ℂ) (m k : ℕ) (hN : 0 < N) (t : ℝ) :
    ‖product a b m k N t‖ = ‖dpoly a m t * dpoly b k t‖ := by
  rw [product,norm_mul,power_unit hN,one_mul]

lemma product_bound (a b : ℕ → ℂ) (m k : ℕ) (hN : 0 < N) (t : ℝ) :
    ‖product a b m k N t‖ ≤ dmass a m * dmass b k := by
  rw [product_norm _ _ _ _ hN,norm_mul]
  exact mul_le_mul (dpoly_bound _ _ _) (dpoly_bound _ _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (dpoly_bound _ _ t))

/-- Coefficients may be masked to any subset, or multiplied by phases. -/
structure Piece (a : ℕ → ℂ) (m n : ℕ) (A C : ℝ) : Prop where
  positive : 0 < A
  nonneg : 0 ≤ C
  extent : (m:ℝ) ≤ 2*A
  small : m ≤ n
  mag : ∀ j ∈ Finset.Icc 1 m, ‖a j‖ ≤ C*tau 2 j

lemma Piece.energy (h : Piece a m n A C) :
    (∑ j ∈ Finset.Icc 1 m, ‖a j‖^2) ≤ C^2 * (2*A*logs n^3) := by
  have hu : (∑ j ∈ Finset.Icc 1 m, ‖a j‖^2) ≤ C^2*(∑ j ∈ Finset.Icc 1 m, tau 4 j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.mag j hj) 2).trans ?_
    rw [mul_pow,sq (tau 2 j)]
    exact mul_le_mul_of_nonneg_left (tau_pointwise 2 2 j) (sq_nonneg C)
  refine hu.trans (mul_le_mul_of_nonneg_left ((tau_sum 3 m).trans ?_) (sq_nonneg _))
  have hm := logs_pos m
  exact mul_le_mul h.extent (pow_le_pow_left₀ hm.le (logs_mono h.small) _)
    (by positivity) (by linarith [h.positive])

lemma Piece.mean (h : Piece a m n A C) (hT : 0 < T) (hd : 1 ≤ d) :
    (∫ t in -(d*T)..(d*T), ‖dpoly a m t‖^2) ≤
      4*Real.pi^3*d*C^2*logs n^3 * (A*(A+T)) := by
  have hp := h.positive
  have hd' : 0 < d := by linarith
  have hl := logs_pos n
  have he : (m:ℝ)+d*T ≤ 2*d*(A+T) := by nlinarith [h.extent]
  refine (mean_sieve a m (mul_pos hd' hT)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.pi^3))
    h.energy (by positivity) (by positivity)).trans (le_of_eq ?_)
  ring

lemma product_mean (ha : Piece a m n A 1) (hb : Piece b k n B (logs n))
    (hT : 0 < T) (hN : 0 < N) :
    LinearMean (fun t => ‖product a b m k N t‖) T
      (4*Real.pi^3*logs n^4*√(A*(A+T)*(B*(B+T)))) := by
  intro d hd
  have hp := ha.positive
  have hq := hb.positive
  have hd' : 0 < d := by linarith
  have hl := logs_pos n
  simp_rw [product_norm a b m k hN,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (mul_pos hd' hT).le)]
  refine (cauchy_piece (mul_pos hd' hT) (dpoly_cont a m) (dpoly_cont b k)).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt (ha.mean hT hd)) (Real.sqrt_le_sqrt (hb.mean hT hd))
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity)]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  rw [show d*(4*Real.pi^3*logs n^4*√(A*(A+T)*(B*(B+T)))) *
        (d*(4*Real.pi^3*logs n^4*√(A*(A+T)*(B*(B+T))))) =
        (d*(4*Real.pi^3*logs n^4))^2 * (√(A*(A+T)*(B*(B+T))))^2 by ring,
      Real.sq_sqrt (by positivity)]
  ring

theorem review_55 (ha : Piece a m n A 1) (hb : Piece b k n B (logs n))
    (hT : 0 < T) (hN : 0 < N) :
    (∫ t, fall T t * ‖product a b m k N t‖) ≤
      20*Real.pi^3*logs n^4*√(A*(A+T)*(B*(B+T))) := by
  refine ((product_mean ha hb hT hN).weighted hT (product_cont _ _ _ _ hN).norm
    (fun _ => norm_nonneg _) (product_bound _ _ _ _ hN) (by positivity)).trans (le_of_eq ?_)
  ring

end B22Smooth
end
end UnitSmooth55Poly

/- Source unit Smooth55Geometry.lean -/
section UnitSmooth55Geometry
noncomputable section
namespace B22Smooth
open Real MeasureTheory B22V2

variable {n m k : ℕ} {a b : ℕ → ℂ} {A B N T R : ℝ}

lemma root_size (hA : 0 < A) (hB : 0 < B) (hN : 0 < N) (hT : 0 < T)
    (hR : 0 < R) (hr : R ≤ 2*A) (ht : T ≤ B) (hn : A*B ≤ N) :
    √(A*(A+T)*(B*(B+T))) ≤ 2*N*√(1+T/R) := by
  have hu : A+T ≤ 2*A*(1+T/R) := by
    have hq := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ T/R)
    rw [mul_div_cancel₀ _ hR.ne'] at hq
    nlinarith
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left hu hA.le)
    (mul_le_mul_of_nonneg_left (by linarith : B+T ≤ 2*B) hB.le) (by positivity) (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,hx.trans ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  have hh := pow_le_pow_left₀ (by positivity) hn 2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^2)) (by positivity : 0 ≤ 1+T/R))
  ring

def sideCost (n : ℕ) (T R : ℝ) := 40*Real.pi^3*logs n^4*n*√(1+T/R)

lemma side_nonneg (n : ℕ) (T R : ℝ) : 0 ≤ sideCost n T R := by unfold sideCost; positivity

theorem review_55_size (ha : Piece a m n A 1) (hb : Piece b k n B (logs n))
    (hT : 0 < T) (hR : 0 < R) (hr : R ≤ 2*A) (ht : T ≤ B) (hn : A*B ≤ n) :
    (∫ t, fall T t * ‖product a b m k (A*B) t‖) ≤ sideCost n T R := by
  have hp := mul_pos ha.positive hb.positive
  refine (review_55 ha hb hT hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (root_size ha.positive hb.positive
    (hp.trans_le hn) hT hR hr ht hn) (by positivity : 0 ≤ 20*Real.pi^3*logs n^4)).trans
    (le_of_eq ?_)
  unfold sideCost
  ring

end B22Smooth
end
end UnitSmooth55Geometry

/- Source unit Smooth56Box.lean -/
section UnitSmooth56Box
/- A genuine smooth plateau and the finite exponential polynomial of (34). -/
noncomputable section
namespace B22Smooth
open Real Complex MeasureTheory B22Gamma B22V2 Set
open scoped ContDiff

theorem plateau :
    ∃ W : ℝ → ℂ, Cutoff W ∧ ∀ x ∈ Icc (1:ℝ) 4, W x = 1 := by
  let f : ContDiffBump ((5:ℝ)/2) := ⟨3/2,7/4,by norm_num,by norm_num⟩
  refine ⟨fun x => (f x:ℂ),⟨Complex.ofRealCLM.contDiff.comp f.contDiff,?_⟩,?_⟩
  · intro x hx
    have he : f x = 0 := by
      apply f.zero_of_le_dist
      rw [Real.dist_eq]
      change 7/4 ≤ |x-5/2|
      rcases hx with ha|hb
      · linarith [neg_le_abs (x-5/2)]
      · linarith [le_abs_self (x-5/2)]
    simp [he]
  · intro x hx
    have he : f x = 1 := by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change -(3/2) ≤ x-5/2 ∧ x-5/2 ≤ 3/2
      constructor <;> linarith [hx.1,hx.2]
    simp [he]

structure Band (n : ℕ) where
  a : ℕ → ℂ
  b : ℕ → ℂ
  m : ℕ
  k : ℕ
  A : ℝ
  B : ℝ
  short : Piece a m n A 1
  long : Piece b k n B (logs n)
  low_a : ∀ i ∈ Finset.Icc 1 m, a i ≠ 0 → A ≤ (i:ℝ)
  low_b : ∀ j ∈ Finset.Icc 1 k, b j ≠ 0 → B ≤ (j:ℝ)
  upper : A * B ≤ n

lemma join_power {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    power N t * (imaginaryPower i t * imaginaryPower j t) =
      (↑((i:ℝ)*j/N):ℂ) ^ ((t:ℂ)*Complex.I) := by
  have h₁ : 0 < (i:ℝ) := by exact_mod_cast hi
  have h₂ : 0 < (j:ℝ) := by exact_mod_cast hj
  have h₃ := div_pos (mul_pos h₁ h₂) hN
  rw [power,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne'),
    ← Complex.ofReal_log hN.le,iPower_exp hi,iPower_exp hj,← Complex.exp_add,← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h₃.ne'),← Complex.ofReal_log h₃.le,
    Real.log_div (mul_pos h₁ h₂).ne' hN.ne',Real.log_mul h₁.ne' h₂.ne']
  push_cast
  congr 1
  ring

namespace Band
variable {n : ℕ} (P : Band n) {W : ℝ → ℂ}

def len := P.A*P.B
def scale := P.len / n
def spectrum := product P.a P.b P.m P.k P.len
def physical (τ : ℝ) := ∑ i ∈ Finset.Icc 1 P.m, ∑ j ∈ Finset.Icc 1 P.k,
  P.a i * P.b j * B22V2.E (τ*((i:ℝ)*j)/n)
def atom (i j : ℕ) (t : ℝ) := P.a i * P.b j *
  (power P.len t * (imaginaryPower i t * imaginaryPower j t))

lemma positive : 0 < P.len := mul_pos P.short.positive P.long.positive
include P in
lemma npos : 0 < (n:ℝ) := P.positive.trans_le P.upper
lemma lengths : P.scale ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos P.positive P.npos,(div_le_one P.npos).mpr P.upper⟩
lemma cont : Continuous P.spectrum := product_cont _ _ _ _ P.positive
lemma bounded (t : ℝ) : ‖P.spectrum t‖ ≤ dmass P.a P.m * dmass P.b P.k :=
  product_bound _ _ _ _ P.positive t

lemma spectrum_eq (t : ℝ) :
    P.spectrum t = ∑ i ∈ Finset.Icc 1 P.m, ∑ j ∈ Finset.Icc 1 P.k, P.atom i j t := by
  unfold spectrum product dpoly atom
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma atom_int (h : Cutoff W) (s : ℝ) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 P.m) (hj : j ∈ Finset.Icc 1 P.k) :
    Integrable fun t => Phi W s t * P.atom i j t := by
  have h₁ := (Finset.mem_Icc.mp hi).1
  have h₂ := (Finset.mem_Icc.mp hj).1
  have hc : Continuous (P.atom i j) :=
    continuous_const.mul ((continuous_power P.positive).mul
      ((continuous_iPower h₁).mul (continuous_iPower h₂)))
  apply h.joint_int hc (M := ‖P.a i * P.b j‖)
  intro t
  simp [atom,power_unit P.positive,iPower_norm h₁,iPower_norm h₂]

lemma atom_eq (h : Cutoff W) (hW : ∀ x ∈ Icc (1:ℝ) 4, W x = 1)
    (τ : ℝ) {i j : ℕ} (hi : i ∈ Finset.Icc 1 P.m) (hj : j ∈ Finset.Icc 1 P.k) :
    output W (P.atom i j) (P.scale*τ) =
      P.a i * P.b j * B22V2.E (τ*((i:ℝ)*j)/n) := by
  by_cases hi' : P.a i = 0
  · simp [output,atom,hi']
  by_cases hj' : P.b j = 0
  · simp [output,atom,hj']
  have hiu := (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2).trans P.short.extent
  have hju := (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans P.long.extent
  have h₁ : P.len ≤ (i:ℝ)*j :=
    mul_le_mul (P.low_a _ hi hi') (P.low_b _ hj hj') P.long.positive.le (by positivity)
  have h₂ : (i:ℝ)*j ≤ 4*P.len :=
    (mul_le_mul hiu hju (by positivity) (by linarith [P.short.positive])).trans
      (le_of_eq (by unfold len; ring))
  have he := review_37 h hW P.positive P.npos h₁ h₂ τ
  have hf : B22V2.E (τ*((i:ℝ)*j)/n) = Complex.exp (↑(2*Real.pi*τ*((i:ℝ)*j)/n)*Complex.I) := by
    unfold B22V2.E
    rw [show 2*Real.pi*(τ*((i:ℝ)*j)/n) = 2*Real.pi*τ*((i:ℝ)*j)/n by ring]
  rw [hf,he]
  unfold output atom scale
  simp_rw [join_power (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 P.positive,
    mul_left_comm (Phi W _ _) (P.a i * P.b j) _,integral_const_mul]
  ring

theorem recover (h : Cutoff W) (hW : ∀ x ∈ Icc (1:ℝ) 4, W x = 1) (τ : ℝ) :
    output W P.spectrum (P.scale*τ) = P.physical τ := by
  have hi (i : ℕ) (hi : i ∈ Finset.Icc 1 P.m) (j : ℕ) (hj : j ∈ Finset.Icc 1 P.k) :=
    P.atom_int h (P.scale*τ) hi hj
  unfold output physical
  simp_rw [P.spectrum_eq,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hi i hi')),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (hi i hi'),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => P.atom_eq h hW τ hi' hj

end Band
end B22Smooth
end
end UnitSmooth56Box

/- Source unit Smooth56Done.lean -/
section UnitSmooth56Done
noncomputable section
namespace B22Smooth
open Real MeasureTheory Set B22V2

variable {n : ℕ} {T R a b : ℝ}

def arc (P Q : Band n) (a b : ℝ) :=
  (n:ℂ)⁻¹ * ∫ τ in a..b, B22V2.E (-τ) * P.physical τ * Q.physical τ

lemma arc_eq {W : ℝ → ℂ} (h : Cutoff W) (hW : ∀ x ∈ Icc (1:ℝ) 4, W x = 1)
    (P Q : Band n) (a b : ℝ) :
    ‖arc P Q a b‖ =
      (n:ℝ)⁻¹ * ‖target W W P.spectrum Q.spectrum P.scale Q.scale a b‖ := by
  have he (τ : ℝ) : B22V2.E (-τ) = B22Gamma.oscillation (turn*τ) := by
    simp [B22V2.E,B22Gamma.oscillation,turn]
  rw [arc,norm_mul,norm_inv,Complex.norm_natCast,target]
  simp_rw [he,P.recover h hW,Q.recover h hW]

lemma cost_identity (D : ℕ) (C : ℝ) (hn : 0 < (n:ℝ)) (ht : 0 < T) (hr : 0 < R) :
    (n:ℝ)⁻¹ * (C * logs n^(2*D) / √T * (sideCost n T R * sideCost n T R)) =
      (C * (40*Real.pi^3)^2)*n*logs n^(2*D+8)*(1/√T + √T/R) := by
  rw [← sq,sideCost,mul_pow,Real.sq_sqrt (by positivity),pow_add]
  have he : 1/√T + √T/R = (1+T/R)/√T := by
    rw [eq_div_iff (by positivity : √T ≠ 0),add_mul,
      div_mul_cancel₀ _ (by positivity : √T ≠ 0),div_mul_eq_mul_div,
      Real.mul_self_sqrt ht.le]
  rw [he]
  field_simp

end B22Smooth
end
end UnitSmooth56Done

/- Source unit Smooth56Height.lean -/
section UnitSmooth56Height
noncomputable section
namespace B22Smooth
open Real MeasureTheory B22V2 Filter Set

variable {n D J : ℕ} {T a b : ℝ}

def overhead : ℝ := 32/Real.log 2
lemma overhead_pos : 0 < overhead := div_pos (by norm_num) (Real.log_pos (by norm_num))

lemma height_sqrt {T : ℝ} (hn : 1 ≤ n) (hT : T ≤ H n) :
    √T / (n:ℝ)^(1/4:ℝ) ≤ overhead * logs n / (n:ℝ)^(1/12:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := logs_pos n
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 256*(n:ℝ)^(1/3:ℝ)*(2/Real.log 2 * logs n)^2 =
      (overhead*logs n*(n:ℝ)^(1/6:ℝ))^2 := by
    rw [mul_pow (overhead*logs n),← Real.rpow_mul_natCast hp.le,show (1/6:ℝ)*((2:ℕ):ℝ) = 1/3 by norm_num]
    unfold overhead
    ring
  have hu := Real.sqrt_le_sqrt (hT.trans ((height_bound hn).trans hs.le))
  have hc := overhead_pos
  rw [Real.sqrt_sq (by positivity)] at hu
  refine (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)^(1/4:ℝ))).trans
    (le_of_eq ?_)
  rw [mul_div_assoc,← Real.rpow_sub hp,show (1/6:ℝ)-1/4 = -(1/12) by norm_num,
    Real.rpow_neg hp.le,← div_eq_mul_inv]

lemma height_sum (hn : 1 ≤ n) (hT : T ≤ H n) (ht : logs n^(2*J) ≤ T) :
    1/√T + √T / (n:ℝ)^(1/4:ℝ) ≤ (1+overhead)*logs n*
      (1/logs n^J + 1/(n:ℝ)^(1/12:ℝ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := logs_pos n
  have hc := overhead_pos
  have hh : logs n^J ≤ √T := by
    rw [Nat.mul_comm,pow_mul] at ht
    exact le_trans (Real.sqrt_sq (by positivity : 0 ≤ logs n^J)).symm.le (Real.sqrt_le_sqrt ht)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (one_div_le_one_div_of_le (by positivity) hh).trans ?_
    apply le_mul_of_one_le_left (by positivity)
    nlinarith [logs_ge n]
  · refine (height_sqrt hn hT).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hl.le) (by positivity)

end B22Smooth
end
end UnitSmooth56Height

/- Source unit DirectWeight.lean -/
section UnitDirectWeight
/- The two inner sums in (43) require their cross terms. Use the
   product of the two divisor majorants as a Cauchy weight. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2
open scoped Classical

def weight (k l : ℕ) := divCount l * divCount (k/l)
def ratio (k l : ℕ) := divCount l / divCount (k/l)

lemma weight_nn (k l : ℕ) : 0 ≤ weight k l :=
  mul_nonneg (divCount_nonneg _) (divCount_nonneg _)

lemma ratio_nn (k l : ℕ) : 0 ≤ ratio k l :=
  div_nonneg (divCount_nonneg _) (divCount_nonneg _)

theorem total_weight (h : ℕ) :
    (∑ k ∈ h.divisors, ∑ l ∈ k.divisors, weight k l) = tau 5 h := by
  rw [tau_succ 4 h]
  exact sum_congr rfl fun k _ => by simp only [tau_add 2 2 k, tau_two, weight]

lemma divpos {h k l : ℕ} (hk : k ∈ h.divisors) (hl : l ∈ k.divisors) :
    0 < k/l :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hk)
    (Nat.dvd_of_mem_divisors hl)) (Nat.pos_of_mem_divisors hl)

lemma weighted_cauchy {h : ℕ} {B : ℝ} {f : ℕ → ℕ → ℂ} {g : ℕ → ℕ → ℝ}
    (hg : ∀ k l, 0 ≤ g k l)
    (hf : ∀ k ∈ h.divisors, ∀ l ∈ k.divisors,
      ‖f k l‖^2 ≤ (divCount l*B)^2 * g k l) :
    ‖∑ k ∈ h.divisors, ∑ l ∈ k.divisors, f k l‖^2 ≤ tau 5 h * B^2 *
      ∑ k ∈ h.divisors, ∑ l ∈ k.divisors, ratio k l * g k l := by
  rw [mul_assoc,←total_weight]
  simp_rw [mul_sum _ _ (B^2), sum_sigma' h.divisors (fun k => k.divisors)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => weight_nn _ _)
    (fun _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (ratio_nn _ _) (hg _ _))) ?_
  rintro ⟨k,l⟩ hm
  obtain ⟨hk,hl⟩ := mem_sigma.mp hm
  have hd := divCount_pos (divpos hk hl)
  refine (hf _ hk _ hl).trans (le_of_eq ?_)
  dsimp [weight,ratio]
  field_simp

def charge (N h : ℕ) (B : ℝ) := logs N^2 / h * tau 5 h * B^2

lemma charge_nn (N h : ℕ) (B : ℝ) : 0 ≤ charge N h B :=
  mul_nonneg (mul_nonneg (by positivity) (tau_nonneg _ _)) (sq_nonneg _)

theorem weighted_freq {a : ℕ → ℂ} (b : ℕ → ℂ) {N r h : ℕ} [NeZero r] [NeZero h]
    {ξ : X r} (hξ : ξ.IsPrimitive) (hd : r*h ≤ N) {V B : ℝ}
    (hs : ShortControl a N r h ξ V B)
    {t : ℝ} (ht : t ∈ Set.Icc (-V) V) :
    ‖freqCoord a b N (r*h) (DirichletCharacter.changeLevel (dvd_mul_right r h) ξ) t‖^2 ≤
      charge N h B * ∑ k ∈ h.divisors, ∑ l ∈ k.divisors, ratio k l * longTerm b N k l r ξ t := by
  rw [frequency_lift a b N hξ,norm_mul,mul_pow,charge,mul_assoc _ (tau 5 h),
    mul_assoc (logs N^2 / h)]
  simp_rw [mul_sum _ _ (liftPhase h _ ξ t)]
  refine mul_le_mul (gauss_ratio hξ hd) ?_ (sq_nonneg _) (by positivity)
  refine weighted_cauchy (g := fun k l => longTerm b N k l r ξ t)
    (fun _ _ => sq_nonneg _) ?_
  intro k hk l hl
  rw [norm_mul]
  have he := mul_le_of_le_one_left (norm_nonneg (partProduct a b N k l ξ (-t)))
    (liftPhase_le h (Nat.pos_of_mem_divisors hk) ξ t)
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [partProduct,norm_mul,mul_pow,longTerm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hs k hk l hl t ht) 2) (sq_nonneg _)

end B22Direct
end
end UnitDirectWeight

/- Source unit DirectSieve.lean -/
section UnitDirectSieve
/- Keep Q²V/(Wh) in (47). The factor 1/h here is additional
   to the one from the normalized Gauss sum. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory
open scoped Classical

lemma adjusted_height {h k l R Q : ℕ} (hh : 0 < h) (hk : k ∈ h.divisors)
    (hR : R*h ≤ Q) {V W : ℝ} (hv : 0 < V) (hw : 0 < W) :
    (R:ℝ)^2*V/(W/((k/l:ℕ):ℝ)) ≤ (Q:ℝ)^2*V/W/h := by
  have hd : k/l ≤ h :=
    (Nat.div_le_self _ _).trans (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hk))
  have hd' : ((k/l:ℕ):ℝ) ≤ h := by exact_mod_cast hd
  have hq : (R:ℝ)*h ≤ Q := by exact_mod_cast hR
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < h),div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hw.le
  rw [mul_right_comm _ V, mul_right_comm _ V]
  refine mul_le_mul_of_nonneg_right ?_ hv.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd'
    (sq_nonneg (R:ℝ))) (Nat.cast_nonneg h)).trans ?_
  rw [mul_assoc,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hq _

def longCharge (N Q h : ℕ) (V W : ℝ) :=
  4*Real.pi^3 * (1+(Q:ℝ)^2*V/W/h) * logs N^7

lemma sieve_ratio {b : ℕ → ℂ} {N h k l R Q : ℕ} {V W : ℝ}
    (hb : SupportedDir b N 2 (logs N) W) (hv : 0 < V)
    (hh : 0 < h) (hk : k ∈ h.divisors) (hl : l ∈ k.divisors) (hR : R*h ≤ Q) :
    ratio k l * (∑ r ∈ Icc 1 R, ∑ ξ ∈ primList r, ∫ t in -V..V, longTerm b N k l r ξ t) ≤
      longCharge N Q h V W * weight k l := by
  have hd := divpos hk hl
  have hf := adjusted_height (l := l) hh hk hR hv hb.U0
  have hw := hb.U0
  have hL := logs_pos N
  have hdv := divCount_pos hd
  refine (mul_le_mul_of_nonneg_left ((hb.extract hd 1).hybrid hv R)
    (ratio_nn k l)).trans ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hf 1) (by positivity : 0 ≤ 4*Real.pi^3))
    (sq_nonneg (logs N * divCount (k/l)))) (pow_nonneg hL.le (2*2+1))
  refine (mul_le_mul_of_nonneg_left he (ratio_nn k l)).trans (le_of_eq ?_)
  unfold longCharge ratio weight
  field_simp

def budget (b : ℕ → ℂ) (N h : ℕ) (V : ℝ) (r : ℕ) (ξ : X r) :=
  ∑ k ∈ h.divisors, ∑ l ∈ k.divisors, ratio k l * ∫ t in -V..V, longTerm b N k l r ξ t

lemma budget_nn (b : ℕ → ℂ) (N h : ℕ) {V : ℝ} (hv : 0 ≤ V) (r : ℕ) (ξ : X r) :
    0 ≤ budget b N h V r ξ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (ratio_nn _ _)
    (intervalIntegral.integral_nonneg (neg_le_self hv) fun _ _ => sq_nonneg _)

theorem weighted_long {b : ℕ → ℂ} {N h R Q : ℕ} {V W : ℝ}
    (hb : SupportedDir b N 2 (logs N) W) (hv : 0 < V)
    (hh : 0 < h) (hR : R*h ≤ Q) :
    (∑ r ∈ Icc 1 R, ∑ ξ ∈ primList r, budget b N h V r ξ) ≤
      longCharge N Q h V W * tau 5 h := by
  unfold budget
  rw [nested_comm (Icc 1 R) primList h.divisors (fun k => k.divisors)
      (fun r ξ k l => ratio k l * ∫ t in -V..V, longTerm b N k l r ξ t),←total_weight]
  simp_rw [mul_sum _ _ (longCharge N Q h V W)]
  refine sum_le_sum fun k hk => sum_le_sum fun l hl => ?_
  simp_rw [←mul_sum]
  exact sieve_ratio hb hv hh hk hl hR

end B22Direct
end
end UnitDirectSieve

/- Source unit DirectMoment.lean -/
section UnitDirectMoment
/- Two different harmonic weights occur after the primitive sieve. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2

lemma reciprocal_squares (m : ℕ) :
    (∑ j ∈ Icc 1 m, (1:ℝ)/(j:ℝ)^2) ≤ 2 := by
  suffices (∑ j ∈ Icc 1 m, (1:ℝ)/(j:ℝ)^2) ≤ 2-1/(m:ℝ) from
    this.trans (sub_le_self _ (by positivity))
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases m.eq_zero_or_pos with h | h
    · subst m
      norm_num
    rw [Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    linarith

theorem tau_squared_den (k n : ℕ) :
    (∑ x ∈ Icc 1 n, tau k x / (x:ℝ)^2) ≤ 2 ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [tau_zero,ite_div,zero_div,sum_ite_eq',Nat.cast_one,pow_zero]
    split <;> norm_num
  | succ k ih =>
    simp only [tau_succ,sum_div]
    rw [div_swap n (fun x d => tau k d / (x:ℝ)^2),pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih n) (by norm_num))
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal_squares (n/d))
      (div_nonneg (tau_nonneg k d) (sq_nonneg _)))
    rw [mul_sum]
    exact sum_le_sum fun j _ => by rw [Nat.cast_mul,mul_pow,div_mul_div_comm,mul_one]

theorem weights_first (m : ℕ) :
    (∑ h ∈ Icc 1 m, tau 5 h ^ 2 / h) ≤ logs m ^ 25 := by
  refine le_trans (sum_le_sum fun h _ => ?_) (tau_harm 25 m)
  rw [sq]
  exact div_le_div_of_nonneg_right (tau_pointwise 5 5 h) (Nat.cast_nonneg _)

theorem weights_second (m : ℕ) :
    (∑ h ∈ Icc 1 m, tau 5 h ^ 2 / (h:ℝ)^2) ≤ 2 ^ 25 := by
  refine le_trans (sum_le_sum fun h _ => ?_) (tau_squared_den 25 m)
  rw [sq (tau 5 h)]
  exact div_le_div_of_nonneg_right (tau_pointwise 5 5 h) (sq_nonneg _)

end B22Direct
end
end UnitDirectMoment

/- Source unit DirectAverage.lean -/
section UnitDirectAverage
/- A choice-uniform replacement for (43)–(48), with a smaller
   loss in both regimes of the large sieve. -/
noncomputable section
namespace B22Direct
open Finset B22Finite B22V2 MeasureTheory
open scoped Classical

variable {a b : ℕ → ℂ} {N Q : ℕ} {V W B : ℝ} {S : (q : ℕ) → Finset (X q)}

theorem weighted_lift (b : ℕ → ℂ) {r h : ℕ} [NeZero r] [NeZero h]
    {ξ : X r} (hξ : ξ.IsPrimitive) (hd : r*h ≤ N)
    (hs : ShortControl a N r h ξ V B) (hV : 0 ≤ V) :
    freqInt a b N V (r*h) (DirichletCharacter.changeLevel (dvd_mul_right r h) ξ) ≤
      charge N h B * budget b N h V r ξ := by
  let Z := fun k l t => ratio k l * longTerm b N k l r ξ t
  have hc (k l : ℕ) : Continuous (Z k l) :=
    continuous_const.mul (longTerm_cont _ _ _ _ _ _)
  have he (k : ℕ) := integral_sum_cont k.divisors (Z k) (a := -V) (b := V) (hc k)
  let F := fun k t => ∑ l ∈ k.divisors, Z k l t
  have hf (k : ℕ) : Continuous (F k) := continuous_finsetSum _ fun l _ => hc k l
  have hi := integral_sum_cont h.divisors F (a := -V) (b := V) hf
  have hn : Continuous (fun t => charge N h B * ∑ k ∈ h.divisors, F k t) :=
    continuous_const.mul (continuous_finsetSum h.divisors fun k _ => hf k)
  suffices budget b N h V r ξ = ∫ t in -V..V, ∑ k ∈ h.divisors, F k t by
    rw [this,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (neg_le_self hV)
      (((continuous_coord _ _ _ _ _).norm.pow 2).intervalIntegrable _ _)
      (hn.intervalIntegrable _ _) (fun _ ht => weighted_freq b hξ hd hs ht)
  rw [←hi]
  refine sum_congr rfl fun k _ => ?_
  rw [show (∫ t in -V..V, F k t) = _ from (he k).symm]
  exact sum_congr rfl fun _ _ => (intervalIntegral.integral_const_mul _ _).symm

def parcel (b : ℕ → ℂ) (N : ℕ) (V B : ℝ) (r h : ℕ) :=
  charge N h B * ∑ ξ ∈ primList r, budget b N h V r ξ

lemma parcel_cover (hs : OnChoice S a N Q V B) (hQ : Q ≤ N) (hv : 0 ≤ V)
    (q : ℕ) (hq : q ∈ Icc 1 Q) :
    (∑ χ ∈ S q, freqInt a b N V q χ) ≤ ∑ r ∈ q.divisors, parcel b N V B r (q/r) := by
  unfold parcel
  simp_rw [mul_sum]
  obtain ⟨hp,hq⟩ := mem_Icc.mp hq
  refine cover_level hp _ _ (fun r ξ => charge N (q/r) B * budget b N (q/r) V r ξ)
    (fun _ _ => mul_nonneg (charge_nn _ _ _) (budget_nn _ _ _ hv _ _)) ?_
  intro r hr ξ hξ hm
  have hr' := Nat.pos_of_mem_divisors hr
  obtain ⟨h,rfl⟩ := Nat.dvd_of_mem_divisors hr
  have hh := Nat.pos_of_mul_pos_left hp
  let _ : NeZero r := ⟨hr'.ne'⟩
  let _ : NeZero h := ⟨hh.ne'⟩
  have ht := hs r h hr' hh hq ξ hξ hm
  rw [Nat.mul_div_cancel_left _ hr',liftChar_mul]
  exact weighted_lift b (mem_filter.mp hξ).2 (hq.trans hQ) ht hv

def average (N Q : ℕ) (V W B : ℝ) :=
  4*Real.pi^3 * logs N^9 * B^2 * (logs N^25 + (Q:ℝ)^2*V/W * 2^25)

theorem weighted_average (hb : SupportedDir b N 2 (logs N) W)
    (hs : OnChoice S a N Q V B) (hQ : Q ≤ N) (hv : 0 < V) :
    (∑ q ∈ Icc 1 Q, ∑ χ ∈ S q, freqInt a b N V q χ) ≤ average N Q V W B := by
  have hw := hb.U0
  have hL := logs_pos N
  let D := 4*Real.pi^3 * logs N^9 * B^2
  let H := (Q:ℝ)^2*V/W
  refine (sum_le_sum (parcel_cover hs hQ hv.le)).trans ?_
  rw [lift_div_swap]
  have he (h : ℕ) (hh : h ∈ Icc 1 Q) :
      (∑ r ∈ Icc 1 (Q/h), parcel b N V B r h) ≤
      D * (tau 5 h^2/h + H * (tau 5 h^2/(h:ℝ)^2)) := by
    unfold parcel
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (weighted_long hb hv (mem_Icc.mp hh).1 (Nat.div_mul_le_self Q h))
      (charge_nn _ _ _)).trans (le_of_eq ?_)
    unfold charge longCharge D H
    ring
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,sum_add_distrib,←mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ((weights_first Q).trans
    (pow_le_pow_left₀ (logs_pos _).le (logs_mono hQ) _))
    (mul_le_mul_of_nonneg_left (weights_second Q) (by unfold H; positivity))) ?_
  unfold D
  positivity

end B22Direct
end
end UnitDirectAverage

end B22V3Proof

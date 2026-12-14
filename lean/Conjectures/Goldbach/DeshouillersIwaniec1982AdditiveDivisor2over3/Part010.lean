import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part009
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12

section
namespace DiAdditiveResearch.Stationary
open Set Complex HeathBrown1979 DiAdditiveResearch.Arithmetic
open scoped ContDiff Topology
noncomputable section

/-- The dyadically localized longitudinal derivative of the true AP kernel
is a linear combination of just two radial test functions, at every positive
integer radius r. In particular the shifts of w0 are exact. -/
theorem divisor_weight_split {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (χ : ℝ → ℂ) (h g a r : ℕ)
    (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) :
    let L := Real.log (((g:ℝ)*R)^2/x)
    let t := (r:ℝ)/R
    χ t * deriv (weilAPKernel W 0 h g a r) x =
      deriv (longitudinal W h g a) x * logWindow χ w0 L t -
      (longitudinal W h g a x/(x:ℂ)) * logWindow χ (deriv w0) L t := by
  dsimp only
  have ht : 0 < (r:ℝ)/R := div_pos (Nat.cast_pos.mpr hr) hR
  have hlog := dyadic_log_argument (Nat.cast_pos.mpr hg) hR ht hx
  rw [show R*((r:ℝ)/R) = r by field_simp] at hlog
  rw [longitudinal_derivative W hW h g a r hg ha hr hx,hlog]
  dsimp only [logWindow]
  ring

open private HeathBrown1979.bumpKern_eq_zero_of_abs_ge from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorCore in
theorem deriv_w0_off {t : ℝ} (ht : 1/2 ≤ |t|) : deriv w0 t = 0 := by
  rw [deriv_w0_eq]
  simp [HeathBrown1979.bumpKern_eq_zero_of_abs_ge ht]

theorem divisor_stationary_symbol (χ : ℝ → ℂ) (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0) (i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L R v : ℝ, R ∈ Icc (1/4:ℝ) 6 → v ≠ 0 →
    (2*|v|)^j * ‖iteratedDeriv i (fun s => iteratedDeriv j (quadraticProfile (logWindow χ f L) s) v) R‖
      ≤ C / Real.sqrt |v| := by
  have hD := (contDiff_infty_iff_deriv.mp w0_contDiff).2
  obtain ⟨A,hA,h₁⟩ := arithmetic_window_symbol hc hs w0_contDiff
    (fun t h => w0_eq_one_of_le (by linarith)) (fun t h => w0_eq_zero_of_ge h) i j
  obtain ⟨B,hB,h₂⟩ := arithmetic_window_symbol hc hs hD
    (fun t h => deriv_w0_off (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun t h => deriv_w0_off (by rw [abs_of_nonneg (by linarith)]; linarith)) i j
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro f hf L R v hR hv
  rcases hf with he | he
  · subst f
    exact (h₁ L R v hR hv).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · change f = deriv w0 at he
    subst f
    exact (h₂ L R v hR hv).trans (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set Complex HeathBrown1979
open scoped ContDiff Topology
noncomputable section

theorem dilated_frequency_jet (f : ℝ → ℂ) (V : ℝ) (j : ℕ) :
    iteratedDeriv j (fun t => f (V*t)) = fun t => (V:ℂ)^j * iteratedDeriv j f (V*t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    rw [deriv_const_mul_field,deriv_comp_mul_left,Complex.real_smul,iteratedDeriv_succ,pow_succ]
    ring

/-- In the spectral window v=V*t, 1≤t≤8, all normalized radial and t jets
of the actual divisor cutoffs have size O(1/sqrt(|V|)). V may have either sign. -/
theorem normalized_divisor_symbol (χ : ℝ → ℂ) (hc : ContDiff ℝ ∞ χ)
    (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0) (i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)), ∀ L R V t : ℝ,
    R ∈ Icc (1/4:ℝ) 6 → V ≠ 0 → 1 ≤ t →
    ‖iteratedDeriv i (fun s => iteratedDeriv j (fun u => quadraticProfile (logWindow χ f L) s (V*u)) t) R‖
      ≤ C/Real.sqrt |V| := by
  obtain ⟨C,hC,H⟩ := divisor_stationary_symbol χ hc hs i j
  refine ⟨C,hC,?_⟩
  intro f hf L R V t hR hV ht
  let G (s u : ℝ) := quadraticProfile (logWindow χ f L) s u
  have ht0 : 0 < t := by linarith
  have hVt := mul_ne_zero hV ht0.ne'
  have hh := H f hf L R (V*t) hR hVt
  have he : (fun s => iteratedDeriv j (fun u => G s (V*u)) t) =
      fun s => (V:ℂ)^j * iteratedDeriv j (G s) (V*t) := funext fun s => congrFun (dilated_frequency_jet (G s) V j) t
  change ‖iteratedDeriv i (fun s => iteratedDeriv j (fun u => G s (V*u)) t) R‖ ≤ _
  rw [he,iteratedDeriv_const_mul_field,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hm : |V| ≤ |V*t| := by rw [abs_mul,abs_of_pos ht0]; exact le_mul_of_one_le_right (abs_nonneg _) ht
  have hp : |V|^j ≤ (2*|V*t|)^j := pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (V*t)]) _
  exact ((mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hh).trans
    (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (abs_pos.mpr hV)) (Real.sqrt_le_sqrt hm))
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory Filter HeathBrown1979 DiAdditiveResearch.Stationary BlueMod.Exc.LeafMellin
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 500000 in
def coreParameterBox := (Icc (-8:ℝ) 8 ×ˢ Icc (-8:ℝ) 8) ×ˢ Icc (0:ℝ) 1
set_option maxHeartbeats 500000 in
theorem core_jet_budget (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ N, ∀ p ∈ coreParameterBox,
    ∀ t ∈ Icc (1/2:ℝ) 4, ‖iteratedDeriv i (coreProfile p) t‖ ≤ C := by
  have hK : IsCompact (coreParameterBox ×ˢ Icc (1/2:ℝ) 4) := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  have bound (i : ℕ) := hK.exists_bound_of_continuousOn (joint_y_iter coreProfile_smooth i).continuous.continuousOn
  induction N with
  | zero =>
    obtain ⟨B,hB⟩ := bound 0
    refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right ..),?_⟩
    intro i hi p hp t ht; have he : i=0 := by omega
    subst i; exact (hB (p,t) ⟨hp,ht⟩).trans (le_max_left ..)
  | succ N ih =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB⟩ := bound (N+1)
    refine ⟨max A B,hA.trans_le (le_max_left ..),?_⟩
    intro i hi p hp t ht
    rcases Nat.eq_or_lt_of_le hi with h' | h'
    · subst i; exact (hB (p,t) ⟨hp,ht⟩).trans (le_max_right ..)
    · exact (h _ (by omega) _ hp _ ht).trans (le_max_left ..)

set_option maxHeartbeats 500000 in
theorem scaled_product_budget (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M Δ B : ℝ}, 0 < Δ → Δ ≤ M → 0 ≤ B →
    ∀ (p : (ℝ × ℝ) × ℝ), p ∈ coreParameterBox → ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
    (∀ i ≤ N, ∀ x ∈ Icc (M/2) (4*M), Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
    ∀ x ∈ Icc (M/2) (4*M),
     Δ^N*‖iteratedDeriv N (fun t => W t*coreProfile p (t/M)) x‖ ≤ C*B := by
  obtain ⟨C,hC,h⟩ := core_jet_budget N
  refine ⟨2^N*C,by positivity,?_⟩
  intro M Δ B hΔ hM hB p hp W hW hD x hx
  have hm := hΔ.trans_le hM
  let Q (t : ℝ) := W t*coreProfile p (t/M)
  let f (z : ℝ) := W (Δ*z)
  let g (z : ℝ) := coreProfile p ((Δ/M)*z)
  let z := x/Δ
  have hz : Δ*z=x := by dsimp [z]; field_simp
  have hy : (Δ/M)*z=x/M := by dsimp [z]; field_simp
  have hBox : x/M ∈ Icc (1/2:ℝ) 4 :=
    ⟨(le_div_iff₀ hm).mpr (by linarith [hx.1]),(div_le_iff₀ hm).mpr hx.2⟩
  have hmap : ContDiff ℝ ∞ (fun t : ℝ => (p,t)) := contDiff_const.prodMk contDiff_id
  have hC' : ContDiff ℝ ∞ (coreProfile p) := coreProfile_smooth.comp (f:=fun t : ℝ => (p,t)) hmap
  have hf : ContDiff ℝ ∞ f := hW.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ g := hC'.comp (contDiff_const.mul contDiff_id)
  have hfB (i : ℕ) (hi : i ≤ N) : ‖iteratedDeriv i f z‖ ≤ B := by
    change ‖iteratedDeriv i (fun z => W (Δ*z)) z‖ ≤ B
    simp only [dilated_frequency_jet,hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔ]
    exact hD _ hi x hx
  have hgB (i : ℕ) (hi : i ≤ N) : ‖iteratedDeriv i g z‖ ≤ C := by
    change ‖iteratedDeriv i (fun z => coreProfile p ((Δ/M)*z)) z‖ ≤ C
    simp only [dilated_frequency_jet,hy,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hΔ hm)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (div_nonneg hΔ.le hm.le) ((div_le_one hm).mpr hM)) (norm_nonneg _)).trans
      (by simpa using h i hi p hp _ hBox)
  have he : (fun z => f z*g z) = fun z => Q (Δ*z) := by
    funext t; dsimp [f,g,Q]; rw [show Δ/M*t = Δ*t/M by ring]
  have hfinal := norm_iteratedDeriv_mul_le' (f:=f) (g:=g) hf hg N z hfB hgB
  simp only [he,dilated_frequency_jet,hz,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔ] at hfinal
  exact hfinal.trans_eq (by ring)

end
end DiAdditiveResearch.Arithmetic
end

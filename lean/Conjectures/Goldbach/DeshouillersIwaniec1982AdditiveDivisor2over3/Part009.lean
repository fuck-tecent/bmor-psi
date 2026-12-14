import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part008
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part004
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part007

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex MeasureTheory HeathBrown1979
noncomputable section

set_option maxHeartbeats 750000 in
/-- The cutoff may vary with the modulus, or be fixed across any dyadic block.
The zero Fourier mode is excluded on both sides. -/
theorem progression_truncation (h g a r : ℕ) {M Δ W H : ℝ} (hM : 0 < M) (hΔ : 0 < Δ)
    (hW0 : 0 ≤ W) (hH : 0 < H) (hq : 0 < weilAPModulus g a r)
    (γ : ℝ) (f : ℝ → ℂ) (N : ℕ) (w : ℕ → ℝ → ℂ) (h0 : w 0 = weilAPKernel f γ h g a r)
    (hw : ∀ j < N+2, ∀ t ∈ Icc (M/2) (4*M), HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N+2, ContinuousOn (w j) (Icc (M/2) (4*M)))
    (hv : ∀ j < N+2, w j (M/2) = 0 ∧ w j (4*M) = 0)
    (hW : ∀ t ∈ Icc (M/2) (4*M), ‖w (N+2) t‖ ≤ W/Δ^(N+2)) :
    let q : ℝ := weilAPModulus g a r
    let T := q/(2*Real.pi*Δ)
    let K := (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ)
    let F := weilAPFourierTerm h g a r M γ f
    ‖(q:ℂ)⁻¹*(∑' k : ℤ, if k=0 then 0 else F k) -
      ∑ k ∈ K, (q:ℂ)⁻¹*F k‖ ≤ ((4*M-M/2)*W/q)*T^2*(T/H)^N*reciprocalSquareMass := by
  let q : ℝ := weilAPModulus g a r
  let K := (Finset.Icc (-⌊H⌋) ⌊H⌋).erase (0:ℤ)
  let F := weilAPFourierTerm h g a r M γ f
  let G (k : ℤ) := (q:ℂ)⁻¹*F k
  let rest (k : ℤ) := if H < |(k:ℝ)| then G k else 0
  have hi (k : ℤ) : k ∈ K ↔ k ≠ 0 ∧ |(k:ℝ)| ≤ H := by
    simp only [K,Finset.mem_erase,Finset.mem_Icc]
    rw [← Int.cast_abs,← Int.le_floor,abs_le]
  obtain ⟨hs,hb⟩ := progression_tail (Nat.cast_pos.mpr hq) hΔ
    (show 0 ≤ 4*M-M/2 by linarith) hW0 hH N G
    (fun k hk => actual_progression_decay h g a r hM hΔ hq γ f k hk (N+2) w h0 hw hc hv hW)
  let short (k : ℤ) := if k ∈ K then G k else 0
  have hshort : Summable short := summable_of_ne_finset_zero (s:=K) (fun k hk => by simp [short,hk])
  have he (k : ℤ) : (q:ℂ)⁻¹*(if k=0 then 0 else F k) = short k + rest k := by
    by_cases hk : k = 0
    · subst k; simp [short,K,rest,not_lt.mpr hH.le]
    · by_cases hl : |(k:ℝ)| ≤ H
      · simp [short,rest,(hi k).mpr ⟨hk,hl⟩,not_lt.mpr hl,hk,G]
      · have hn : k ∉ K := fun hh => hl ((hi _).mp hh).2
        simp [short,rest,hn,lt_of_not_ge hl,hk,G]
  have hsum : ∑' k : ℤ, short k = ∑ k ∈ K,G k := by
    rw [tsum_eq_sum (s:=K) (fun k hk => by simp [short,hk])]
    apply Finset.sum_congr rfl; intro k hk; simp [short,hk]
  change ‖(q:ℂ)⁻¹*(∑' k : ℤ, if k=0 then 0 else F k) - ∑ k ∈ K,G k‖ ≤ _
  rw [← tsum_mul_left]
  simp_rw [he]
  rw [hshort.tsum_add (show Summable rest from hs),hsum,add_sub_cancel_left]
  exact hb
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex Filter MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- A smooth positive extension of the coordinate from the integration box. -/
def positiveCoordinate (t : ℝ) := 1 + (t-1)*w0 (1-4*t)
set_option maxHeartbeats 900000 in
theorem positiveCoordinate_smooth : ContDiff ℝ ∞ positiveCoordinate :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (w0_contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))))
set_option maxHeartbeats 900000 in
theorem positiveCoordinate_eq {t : ℝ} (ht : 3/8 ≤ t) : positiveCoordinate t = t := by
  simp [positiveCoordinate,w0_eq_one_of_le (show 1-4*t ≤ -1/2 by linarith)]
set_option maxHeartbeats 900000 in
theorem positiveCoordinate_pos (t : ℝ) : 0 < positiveCoordinate t := by
  by_cases ht : t ≤ 1/8
  · simp [positiveCoordinate,w0_eq_zero_of_ge (show 1/2 ≤ 1-4*t by linarith)]
  · have hpos : 0 < t := by linarith
    by_cases hh : t ≤ 1
    · have h := mul_le_mul_of_nonpos_left (w0_le_one (1-4*t)) (sub_nonpos.mpr hh)
      dsimp [positiveCoordinate]; nlinarith
    · dsimp [positiveCoordinate]
      linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (w0_nonneg (1-4*t))]

set_option maxHeartbeats 900000 in
def coreProfile (p : (ℝ × ℝ) × ℝ) (t : ℝ) : ℂ :=
  (w0 (p.1.1-Real.log (positiveCoordinate t)) *
    w0 (p.1.2-Real.log (positiveCoordinate (t+p.2))):ℝ)
set_option maxHeartbeats 900000 in
theorem coreProfile_smooth : ContDiff ℝ ∞ (Function.uncurry coreProfile) := by
  have ht : ContDiff ℝ ∞ (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.2+p.1.2) := contDiff_snd.add (contDiff_snd.comp contDiff_fst)
  have hlog := positiveCoordinate_smooth.log fun t => (positiveCoordinate_pos t).ne'
  exact Complex.ofRealCLM.contDiff.comp
    ((w0_contDiff.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).sub (hlog.comp contDiff_snd))).mul
     (w0_contDiff.comp ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).sub (hlog.comp ht))))

set_option maxHeartbeats 900000 in
/-- Both shifts of w0 can be clipped before applying compactness. -/
theorem clipped_w0 (L z : ℝ) (hl : -6 ≤ z) (hh : z ≤ 6) : w0 (L-z) = w0 (clipShift L-z) := by
  rcases le_total L (-8) with h | h
  · have e : clipShift L = -8 := by simp [clipShift,min_eq_right (show L ≤ 8 by linarith),max_eq_left h]
    rw [e,w0_eq_one_of_le (by linarith : L-z ≤ -1/2),w0_eq_one_of_le (by linarith : -8-z ≤ -1/2)]
  · rcases le_total L 8 with h' | h'
    · simp [clipShift,min_eq_right h',max_eq_right h]
    · have e : clipShift L = 8 := by simp [clipShift,min_eq_left h']
      rw [e,w0_eq_zero_of_ge (by linarith : 1/2 ≤ L-z),w0_eq_zero_of_ge (by linarith : 1/2 ≤ 8-z)]

set_option maxHeartbeats 900000 in
theorem local_coreProfile (h g a r : ℕ) {M : ℝ} (hM : 0 < M) (hh : (h:ℝ) ≤ M)
    (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 4) :
    let L := clipShift (Real.log (((g:ℝ)*r)^2/M))
    let L' := clipShift (Real.log (((g:ℝ)*a)^2/M))
    (fun s => (weilDivisorWeight h g a r (M*s):ℂ)) =ᶠ[𝓝 t] coreProfile ((L,L'),(h:ℝ)/M) := by
  dsimp only
  have hκ : (h:ℝ)/M ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hM).mpr hh⟩
  filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (3/8:ℝ)<t) (by linarith [ht.2] : t<5)] with s hs
  have ht' : 0 < s := by linarith [hs.1]
  have hsg : 3/8 ≤ s+(h:ℝ)/M := by linarith [hs.1,hκ.1]
  have logB {v : ℝ} (hv : 3/8 ≤ v) (hv' : v ≤ 6) : -6 ≤ Real.log v ∧ Real.log v ≤ 6 := by
    have hv0 : 0 < v := by linarith
    have h := Real.log_le_sub_one_of_pos hv0
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hv0)
    rw [Real.log_inv] at hi
    have h5 : v⁻¹ ≤ 4 := (inv_le_comm₀ hv0 (by norm_num : (0:ℝ)<4)).mpr (by norm_num; linarith)
    constructor <;> linarith
  have h₁ := logB hs.1.le (by linarith [hs.2])
  have h₂ := logB hsg (by linarith [hs.2,hκ.2])
  have hreg (C v : ℝ) (hC : 0 < C) (hv : 0 < v) :
      Real.log (C/(M*v)) = Real.log (C/M)-Real.log v := by rw [← div_div,Real.log_div (div_pos hC hM).ne' hv.ne']
  have hm : M*s+(h:ℝ) = M*(s+(h:ℝ)/M) := by field_simp <;> ring
  unfold coreProfile weilDivisorWeight
  rw [positiveCoordinate_eq hs.1.le,positiveCoordinate_eq hsg,hm,
    hreg _ s (by positivity) ht',hreg _ _ (by positivity) (by linarith),
    clipped_w0 _ _ h₁.1 h₁.2,clipped_w0 _ _ h₂.1 h₂.2]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Stationary
open Set Complex Filter MeasureTheory HeathBrown1979
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 400000 in
/-- The two-parameter symbol needed by divisor cutoffs, uniformly in the
logarithmic shift, stationary radius, and signed phase parameter. -/
theorem arithmetic_window_symbol {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ) (hs : ∀ t ∉ Ioo (1/2:ℝ) 4, χ t = 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {cm cp : ℝ} (hm : ∀ t ≤ -1/2, f t = cm) (hp : ∀ t ≥ 1/2, f t = cp)
    (i j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L R v : ℝ, R ∈ Icc (1/4:ℝ) 6 → v ≠ 0 →
    (2*|v|)^j * ‖iteratedDeriv i (fun s => iteratedDeriv j (quadraticProfile (logWindow χ f L) s) v) R‖
      ≤ C / Real.sqrt |v| := by
  let F := logChart χ f
  let K := Icc (-8:ℝ) 8 ×ˢ Icc (1/4:ℝ) 6
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := logChart_joint hc hs hf
  have hJ := parameterJet_smooth hF i
  have hs' (L : ℝ) (t : ℝ) (ht : t ∉ Ioo (1/2:ℝ) 4) : logWindow χ f L t = 0 := by simp [logWindow,hs _ ht]
  have hin {R : ℝ} (hR : R ∈ Icc (1/4:ℝ) 6) : ∀ᶠ s : ℝ in 𝓝 R, s ∈ Icc (1/8:ℝ) 8 := by
    filter_upwards [Ioo_mem_nhds (by linarith [hR.1] : (1/8:ℝ)<R) (by linarith [hR.2] : R<8)] with s hsR
    exact Ioo_subset_Icc_self hsR
  have hsup (p : ℝ × ℝ) (hK : p ∈ K) (y : ℝ) (hy : y ∉ Ioo (-7:ℝ) 7) :
      parameterJet i F p y = 0 := by
    have he : (fun s => F (p.1,s) y) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [hin hK.2] with s hsR
      exact chartWeight_support hsR.1 hsR.2 (hs' p.1) y hy
    simpa [parameterJet] using he.iteratedDeriv_eq i
  obtain ⟨C,hC,H⟩ := compact_quadratic_symbol hJ (K:=K) (isCompact_Icc.prod isCompact_Icc) hsup j
  refine ⟨C,hC,?_⟩
  intro L R v hR hv
  rw [logWindow_clip hs hm hp L]
  let l := clipShift L
  have hK : (l,R) ∈ K := ⟨clipShift_mem _,hR⟩
  have hW : Continuous (logWindow χ f l) := (logWindow_joint hc hs hf).continuous.comp (continuous_const.prodMk continuous_id)
  have hsame : (fun s => iteratedDeriv j (quadraticProfile (logWindow χ f l) s) v) =ᶠ[𝓝 R]
      (fun s => iteratedDeriv j (fun u => moment (-8) 8 u 0 (F (l,s))) v) := by
    filter_upwards [hin hR] with s hsR
    change iteratedDeriv j (quadraticProfile (logWindow χ f l) s) v = iteratedDeriv j (fun u => moment (-8) 8 u 0 (chartWeight (logWindow χ f l) s)) v
    rw [show quadraticProfile (logWindow χ f l) s = _ from funext (profile_fixed_window hsR.1 hsR.2 hW (hs' l))]
  change (2*|v|)^j * ‖iteratedDeriv i (fun s => iteratedDeriv j (quadraticProfile (logWindow χ f l) s) v) R‖ ≤ _
  have h₁ := hsame.iteratedDeriv_eq i
  have h₂ := congrFun (mixed_jets hF (-8) 8 v l i j) R
  have hmap : Continuous (fun y : ℝ => ((l,R),y)) := continuous_const.prodMk continuous_id
  have hw : Continuous (parameterJet i F (l,R)) := by
    change Continuous (fun y : ℝ => parameterJet i F (l,R) y)
    exact hJ.continuous.comp (f:=fun y : ℝ => ((l,R),y)) hmap
  have heq := congrFun (quadratic_frequency_jets (-8) 8 j (w:=parameterJet i F (l,R)) hw) v
  have he := h₁.trans (h₂.trans heq.symm)
  exact (congrArg (fun z : ℂ => (2*|v|)^j * ‖z‖) he).le.trans (H (l,R) hK v hv)
end
end DiAdditiveResearch.Stationary
end

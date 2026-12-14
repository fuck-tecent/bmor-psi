import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilBoxCore
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain
import Mathlib.Analysis.Complex.ExponentialBounds

namespace HeathBrown1979

open Real Complex MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

noncomputable section

/-- The first-Poisson sum in the question, with the positive longitudinal phase.
The amplitude bound is inferred to be nonnegative from its zeroth derivative. -/
theorem shiftedDivisor_nonzero_doublePoisson_weil {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M γ A R B : ℝ} {h g : ℕ} {F : ℕ → ℝ → ℝ → ℂ},
      64 ≤ M → 0 ≤ γ → 1 ≤ h → (h:ℝ) ≤ M^(1/3:ℝ) → 1 ≤ g → g ∣ h →
      1 ≤ R → R ≤ A → A ≤ 8*Real.sqrt M/g →
      (∀ a ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊, WeilBoxTest M R B (F a)) →
      ‖weilFirstPoissonBox g (h/g) M A R γ 1 F‖ ≤
        C*(B*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)*(g:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := weilFirstPoissonBox_bound hδ
  refine ⟨C,hC,?_⟩
  intro M γ A R B h g F hM hγ hh hhM hg hgh hR hRA hAM hF
  have hA := hR.trans hRA
  have hd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh hgh) hg
  have hM1 : 1 ≤ M := by linarith
  have hdM : ((h/g:ℕ):ℝ) ≤ M := by
    calc ((h/g:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.div_le_self h g
      _ ≤ M^(1/3:ℝ) := hhM
      _ ≤ M := (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have ha : ⌈A/2⌉₊ ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊ := by
    refine Finset.mem_Icc.mpr ⟨le_rfl,(Nat.le_floor_iff (by linarith)).mpr ?_⟩
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ A/2)]
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans ((hF _ ha).bound 0 0 (by decide) 0 0)
  exact hb hM hg hd hdM hA hR hAM (hRA.trans hAM) hγ hB (by norm_num) (fun a e =>
    WeilBoxAmplitude.ofContDiff (by linarith) (by linarith) (hF a e))

private def wtCap (v : ℝ) : ℝ := w0 (v-5/2)
private def wtGate (v : ℝ) : ℝ := 1-w0 (2*v-3/2)
private def wtDyad (e v : ℝ) : ℝ :=
  (1-e)*wtGate v*wtCap v + e*(wtCap v-wtCap (2*v))
private def wtMark (j : ℕ) : ℝ := if j=0 then 0 else 1

private lemma wtCap_one {v : ℝ} (h : v ≤ 2) : wtCap v = 1 := w0_eq_one_of_le (by linarith)
private lemma wtCap_zero {v : ℝ} (h : 3 ≤ v) : wtCap v = 0 := w0_eq_zero_of_ge (by linarith)
private lemma wtGate_one {v : ℝ} (h : 1 ≤ v) : wtGate v = 1 := by
  simp [wtGate,w0_eq_zero_of_ge (show 1/2 ≤ 2*v-3/2 by linarith)]
private lemma wtDyad_zero (e : ℝ) {v : ℝ} (h : v ∉ Icc (1/2:ℝ) 4) : wtDyad e v = 0 := by
  rcases not_and_or.mp h with h | h
  · have h' : v < 1/2 := lt_of_not_ge h
    simp [wtDyad,wtGate,w0_eq_one_of_le (show 2*v-3/2 ≤ -1/2 by linarith),
      wtCap_one (v:=v) (by linarith),wtCap_one (v:=2*v) (by linarith)]
  · have h' : 4 < v := lt_of_not_ge h
    simp [wtDyad,wtCap_zero (v:=v) (by linarith),wtCap_zero (v:=2*v) (by linarith)]

private lemma wtDyad_sum {v : ℝ} (hv : 1 ≤ v) (J : ℕ) :
    ∑ j ∈ Finset.range (J+1), wtDyad (wtMark j) (v/(2:ℝ)^j) = wtCap (v/2^J) := by
  induction J with
  | zero => simp [wtDyad,wtMark,wtGate_one hv]
  | succ J ih =>
    rw [Finset.sum_range_succ,ih]
    have eq : 2*(v/(2:ℝ)^(J+1)) = v/2^J := by rw [pow_succ]; field_simp
    simp [wtDyad,wtMark,eq]

private def wtDen (v : ℝ) : ℝ := w0 (4*v-3/2)*(1/4)+(1-w0 (4*v-3/2))*v
private lemma wtDen_pos (v : ℝ) : 0 < wtDen v := by
  by_cases hv : v ≤ 1/4
  · norm_num [wtDen,w0_eq_one_of_le (show 4*v-3/2 ≤ -1/2 by linarith)]
  · unfold wtDen
    nlinarith only [mul_nonneg (sub_nonneg.mpr (w0_le_one (4*v-3/2))) (sub_nonneg.mpr (lt_of_not_ge hv).le)]
private lemma wtDen_eq {v : ℝ} (hv : 1/2 ≤ v) : wtDen v = v := by
  simp [wtDen,w0_eq_zero_of_ge (show 1/2 ≤ 4*v-3/2 by linarith)]
private def wtCut (v : ℝ) : ℝ := w0 (Real.log (wtDen v))
private lemma wtCut_eq {v : ℝ} (hv : 0 < v) : wtCut v = w0 (Real.log v) := by
  by_cases h : 1/2 ≤ v
  · simp [wtCut,wtDen_eq h]
  · have hle : wtDen v ≤ 1/2 := by
      unfold wtDen
      nlinarith only [w0_nonneg (4*v-3/2),
        mul_nonneg (sub_nonneg.mpr (w0_le_one (4*v-3/2))) (sub_nonneg.mpr (lt_of_not_ge h).le)]
    have one {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2) : w0 (Real.log z) = 1 := by
      apply w0_eq_one_of_le
      have e := Real.log_le_log hz hz'
      rw [one_div,Real.log_inv] at e
      linarith [Real.log_two_gt_d9]
    rw [wtCut,one (wtDen_pos _) hle,one hv (lt_of_not_ge h).le]

private lemma wtDen_smooth : ContDiff ℝ (⊤:ℕ∞) wtDen := by
  unfold wtDen
  have z : ContDiff ℝ (⊤:ℕ∞) (fun v : ℝ => w0 (4*v-3/2)) :=
    w0_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (z.mul contDiff_const).add ((contDiff_const.sub z).mul contDiff_id)
private lemma wtCut_smooth : ContDiff ℝ (⊤:ℕ∞) wtCut :=
  w0_contDiff.comp (wtDen_smooth.log (fun v => (wtDen_pos v).ne'))
private abbrev WtParam := (ℝ × ℝ) × (ℝ × ℝ)
private def wtWeight (p : WtParam) (x r : ℝ) : ℂ :=
  ((wtDyad p.2.2 r * wtCut ((p.1.1*r)^2/wtDen x) * wtCut (p.1.2^2/wtDen (x+p.2.1)):ℝ):ℂ)
private def wtParams : Set WtParam :=
  (Icc 0 8 ×ˢ Icc 0 8) ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
private abbrev wtI := Icc (1/2:ℝ) 4
private abbrev wtDomain := (wtParams ×ˢ wtI) ×ˢ wtI

private lemma wtWeight_smooth :
    ContDiff ℝ (⊤:ℕ∞) (fun z : (WtParam × ℝ) × ℝ => wtWeight z.1.1 z.1.2 z.2) := by
  unfold wtWeight
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.mul
  · apply ContDiff.mul
    · unfold wtDyad wtGate wtCap
      have cw := w0_contDiff
      fun_prop
    · apply wtCut_smooth.comp
      exact ((by fun_prop : ContDiff ℝ (⊤:ℕ∞) (fun z : (WtParam × ℝ) × ℝ => (z.1.1.1.1*z.2)^2))).div
        (wtDen_smooth.comp (contDiff_snd.comp contDiff_fst)) (fun z => (wtDen_pos z.1.2).ne')
  · apply wtCut_smooth.comp
    exact ((by fun_prop : ContDiff ℝ (⊤:ℕ∞) (fun z : (WtParam × ℝ) × ℝ => z.1.1.1.2^2))).div
      (wtDen_smooth.comp (by fun_prop)) (fun z => (wtDen_pos (z.1.2+z.1.1.2.1)).ne')

private lemma wt_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → ℂ) (h : ContDiff ℝ (⊤:ℕ∞) f.uncurry) (i : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (fun p : E × ℝ => iteratedDeriv i (f p.1) p.2) := by
  induction i with
  | zero => simp only [iteratedDeriv_zero]; exact h
  | succ i ih =>
    let g := fun (p : E × ℝ) (s : ℝ) => iteratedDeriv i (f p.1) s
    have hg : ContDiff ℝ (⊤:ℕ∞) g.uncurry := ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    simp only [iteratedDeriv_succ]
    exact hg.fderiv_apply (g:=Prod.snd) (k:=fun _ => (1:ℝ)) contDiff_snd contDiff_const (by simp)

set_option maxHeartbeats 800000 in
private lemma wtWeight_partial (i j : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (fun z : (WtParam × ℝ) × ℝ => weilBoxPartial (wtWeight z.1.1) i j z.1.2 z.2) := by
  let swap := fun z : (WtParam × ℝ) × ℝ => ((z.1.1,z.2),z.1.2)
  have sw : ContDiff ℝ (⊤:ℕ∞) swap := by dsimp [swap]; fun_prop
  let f := fun (p : WtParam × ℝ) (t : ℝ) => wtWeight p.1 t p.2
  have hf : ContDiff ℝ (⊤:ℕ∞) f.uncurry := by
    change ContDiff ℝ _ ((fun z : (WtParam × ℝ) × ℝ => wtWeight z.1.1 z.1.2 z.2) ∘ swap)
    exact wtWeight_smooth.comp sw
  let g := fun (p : WtParam × ℝ) (r : ℝ) => iteratedDeriv i (fun t => wtWeight p.1 t r) p.2
  have hg : ContDiff ℝ (⊤:ℕ∞) g.uncurry := by
    change ContDiff ℝ _ ((fun z : (WtParam × ℝ) × ℝ => iteratedDeriv i (f z.1) z.2) ∘ swap)
    exact (wt_section f hf i).comp sw
  change ContDiff ℝ _ (fun z : (WtParam × ℝ) × ℝ => iteratedDeriv j (g z.1) z.2)
  exact wt_section g hg j

private lemma wtWeight_bounds : ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i+j ≤ 4 →
    ∀ p ∈ wtParams, ∀ x ∈ wtI, ∀ r ∈ wtI, ‖weilBoxPartial (wtWeight p) i j x r‖ ≤ C := by
  have cp : IsCompact wtParams := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have compact : IsCompact wtDomain := (cp.prod isCompact_Icc).prod isCompact_Icc
  have bd (i j : ℕ) := compact.exists_bound_of_continuousOn (wtWeight_partial i j).continuous.continuousOn
  choose D hD using bd
  let C := 1+∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, |D i j|
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro i j hij p hp x hx r hr
  have ei : i ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
  have ej : j ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
  have h1 := Finset.single_le_sum (f:=fun t => |D i t|) (fun t _ => abs_nonneg _) ej
  have h2 := Finset.single_le_sum (f:=fun s => ∑ t ∈ Finset.range 5, |D s t|)
    (fun s _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ei
  have h3 := hD i j ((p,x),r) ⟨⟨hp,hx⟩,hr⟩
  dsimp only [C]
  linarith only [h1,h2,h3,le_abs_self (D i j)]

private lemma wt_scale (n : ℕ) {f : ℝ → ℂ} (h : ContDiff ℝ n f) (c x : ℝ) :
    iteratedDeriv n (fun z => f (c*z)) x = (c:ℂ)^n * iteratedDeriv n f (c*x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hn : (n:WithTop ℕ∞) ≤ (n+1:ℕ) := by exact_mod_cast Nat.le_succ n
    have hd := ((h.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) (c*x)).hasDerivAt
    have he := ((hd.scomp x ((hasDerivAt_id x).const_mul c)).const_mul ((c:ℂ)^n)).deriv
    simp only [iteratedDeriv_succ]
    rw [show iteratedDeriv n (fun z => f (c*z)) = fun x => (c:ℂ)^n*iteratedDeriv n f (c*x) from
      funext (ih (h.of_le hn))]
    convert! he using 1 <;> simp only [mul_one,Complex.real_smul,pow_succ] <;> ring

private def wtScaled (p : WtParam) (M R x r : ℝ) : ℂ := wtWeight p (M⁻¹*x) (R⁻¹*r)
private def wtProfile (p : WtParam) (M R : ℝ) (W : ℝ → ℂ) (x r : ℝ) : ℂ := W x * wtScaled p M R x r

private lemma wt_scaled_smooth (p : WtParam) (M R : ℝ) :
    ContDiff ℝ (⊤:ℕ∞) (wtScaled p M R).uncurry := by
  change ContDiff ℝ _ ((fun z : (WtParam × ℝ) × ℝ => wtWeight z.1.1 z.1.2 z.2) ∘
    (fun z : ℝ × ℝ => ((p,M⁻¹*z.1),R⁻¹*z.2)))
  exact wtWeight_smooth.comp (by fun_prop)

private lemma wt_scaled_part (p : WtParam) (M R x r : ℝ) (i j : ℕ) :
    weilBoxPartial (wtScaled p M R) i j x r =
      ((M⁻¹:ℝ):ℂ)^i * (((R⁻¹:ℝ):ℂ)^j * weilBoxPartial (wtWeight p) i j (M⁻¹*x) (R⁻¹*r)) := by
  have ho (s : ℝ) : ContDiff ℝ i (fun t => wtWeight p t (R⁻¹*s)) :=
    (wtWeight_smooth.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).of_le (by simp)
  have ho' : ContDiff ℝ j (fun s => iteratedDeriv i (fun t => wtWeight p t s) (M⁻¹*x)) := by
    have h := (wtWeight_partial i 0).comp
      ((contDiff_const (c:=(p,M⁻¹*x))).prodMk contDiff_id)
    have h' := h.of_le (show (j:WithTop ℕ∞) ≤ (⊤:ℕ∞) by simp)
    change ContDiff ℝ j (fun s => iteratedDeriv 0 (fun y => iteratedDeriv i
      (fun t => wtWeight p t y) (M⁻¹*x)) s) at h'
    simp only [iteratedDeriv_zero] at h'
    exact h'
  unfold weilBoxPartial
  simp_rw [show ∀ s : ℝ, iteratedDeriv i (fun t => wtScaled p M R t s) x =
      ((M⁻¹:ℝ):ℂ)^i*iteratedDeriv i (fun t => wtWeight p t (R⁻¹*s)) (M⁻¹*x) from
    fun s => wt_scale i (ho s) _ _]
  rw [iteratedDeriv_const_mul_field]
  exact congrArg (fun z : ℂ => ((M⁻¹:ℝ):ℂ)^i*z) (wt_scale j ho' R⁻¹ r)

set_option maxHeartbeats 650000 in
private lemma wt_product_part (p : WtParam) (M R x r : ℝ) (i j : ℕ) {W : ℝ → ℂ} (hW : ContDiff ℝ i W) :
    weilBoxPartial (wtProfile p M R W) i j x r =
      ∑ m ∈ Finset.range (i+1), (i.choose m:ℂ)*iteratedDeriv m W x *
        weilBoxPartial (wtScaled p M R) (i-m) j x r := by
  let V := wtScaled p M R
  have sm := wt_scaled_smooth p M R
  have hx (s : ℝ) : ContDiff ℝ i (fun t => V t s) :=
    (sm.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hr (m : ℕ) : ContDiff ℝ j (fun s => iteratedDeriv (i-m) (fun t => V t s) x) := by
    have sw : ContDiff ℝ (⊤:ℕ∞) (Function.uncurry (fun r t : ℝ => V t r)) := by
      change ContDiff ℝ _ ((Function.uncurry V) ∘ (fun z : ℝ × ℝ => (z.2,z.1)))
      exact sm.comp (contDiff_snd.prodMk contDiff_fst)
    have sp := wt_section (fun r t : ℝ => V t r) sw (i-m)
    change ContDiff ℝ j ((fun z : ℝ × ℝ => iteratedDeriv (i-m) (fun t => V t z.1) z.2) ∘
      (fun s : ℝ => (s,x)))
    exact (sp.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have he (s : ℝ) : iteratedDeriv i (fun t => wtProfile p M R W t s) x =
      ∑ m ∈ Finset.range (i+1), (i.choose m:ℂ)*iteratedDeriv m W x*iteratedDeriv (i-m) (fun t => V t s) x :=
    iteratedDeriv_mul hW.contDiffAt (hx s).contDiffAt
  unfold weilBoxPartial
  simp_rw [he]
  rw [iteratedDeriv_fun_sum (fun m _ => (contDiffAt_const.mul (hr m).contDiffAt))]
  simp only [iteratedDeriv_const_mul_field,V]

private lemma wt_partial_zero {a b d e : ℝ} {F : ℝ → ℝ → ℂ}
    (hs : ∀ x r, (x ∉ Icc a b ∨ r ∉ Icc d e) → F x r = 0)
    (i j : ℕ) (x r : ℝ) (bad : x ∉ Icc a b ∨ r ∉ Icc d e) : weilBoxPartial F i j x r = 0 := by
  have out {u v : ℝ} (f : ℝ → ℂ) (s : ∀ t ∉ Icc u v, f t = 0) (n : ℕ) (y : ℝ) (hy : y ∉ Icc u v) :
      iteratedDeriv n f y = 0 := by
    have ze : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with t ht; exact s t ht
    simpa using ze.iteratedDeriv_eq n
  unfold weilBoxPartial
  rcases bad with h | h
  · have eq (s : ℝ) := out (fun t => F t s) (fun t ht => hs t s (Or.inl ht)) i x h
    rw [funext eq]; simp
  · apply out _ _ j r h
    intro s h'
    rw [show (fun t => F t s) = fun _ => 0 from funext (fun t => hs t s (Or.inr h'))]
    simp

private lemma wt_scaled_mem {R v : ℝ} (hR : 0 < R) : R⁻¹*v ∈ wtI ↔ v ∈ Icc (R/2) (4*R) := by
  rw [show R⁻¹*v=v/R by ring]
  constructor
  · rintro ⟨hl,hu⟩
    have := (le_div_iff₀ hR).mp hl; have := (div_le_iff₀ hR).mp hu
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    exact ⟨(le_div_iff₀ hR).mpr (by linarith), (div_le_iff₀ hR).mpr hu⟩

private lemma wt_profiles : ∃ K : ℝ, 0 < K ∧ ∀ {M R A : ℝ} {p : WtParam} {W : ℝ → ℂ},
    0 < M → 0 < R → 0 ≤ A → p ∈ wtParams → ContDiff ℝ 4 W →
    (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
    (∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv n W x‖ ≤ A*M^(-(n:ℝ))) →
    WeilBoxTest M R (K*A) (wtProfile p M R W) := by
  obtain ⟨C,hC,hc⟩ := wtWeight_bounds
  refine ⟨16*C,by positivity,?_⟩
  intro M R A p W hM hR hA hp hW hs hjet
  have supp (x r : ℝ) (bad : x ∉ Icc (M/2) (4*M) ∨ r ∉ Icc (R/2) (4*R)) : wtProfile p M R W x r = 0 := by
    rcases bad with h | h
    · simp [wtProfile,hs x h]
    · have h' : R⁻¹*r ∉ wtI := fun hy => h ((wt_scaled_mem hR).mp hy)
      simp [wtProfile,wtScaled,wtWeight,wtDyad_zero _ h']
  refine ⟨(hW.comp contDiff_fst).mul ((wt_scaled_smooth p M R).of_le (by simp)),supp,?_⟩
  intro i j hij x r
  have hMi (n : ℕ) : M^(-(n:ℝ)) = (M⁻¹)^n := by rw [Real.rpow_neg hM.le,Real.rpow_natCast,inv_pow]
  have hRi (n : ℕ) : R^(-(n:ℝ)) = (R⁻¹)^n := by rw [Real.rpow_neg hR.le,Real.rpow_natCast,inv_pow]
  rw [hMi,hRi]
  by_cases good : x ∈ Icc (M/2) (4*M) ∧ r ∈ Icc (R/2) (4*R)
  · have eU (m : ℕ) (hm : m ≤ i) :
        ‖weilBoxPartial (wtScaled p M R) (i-m) j x r‖ ≤ C*(M⁻¹)^(i-m)*(R⁻¹)^j := by
      rw [wt_scaled_part,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM),abs_of_pos (inv_pos.mpr hR)]
      calc _ ≤ (M⁻¹)^(i-m)*((R⁻¹)^j*C) := by
                gcongr; exact hc _ _ (by omega) _ hp _ ((wt_scaled_mem hM).mpr good.1) _ ((wt_scaled_mem hR).mpr good.2)
        _ = _ := by ring
    let V := A*C*(M⁻¹)^i*(R⁻¹)^j
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hsummand (m : ℕ) (hm : m ∈ Finset.range (i+1)) :
        ‖(i.choose m:ℂ)*iteratedDeriv m W x*weilBoxPartial (wtScaled p M R) (i-m) j x r‖ ≤
          (i.choose m:ℝ)*V := by
      have hmi : m ≤ i := by have := Finset.mem_range.mp hm; omega
      have ew := hjet m (by omega) x
      rw [hMi] at ew
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      calc _ ≤ (i.choose m:ℝ)*(A*(M⁻¹)^m)*(C*(M⁻¹)^(i-m)*(R⁻¹)^j) := by gcongr; exact eU m hmi
        _ = (i.choose m:ℝ)*(A*C*((M⁻¹)^m*(M⁻¹)^(i-m))*(R⁻¹)^j) := by ring
        _ = _ := by rw [←pow_add,show m+(i-m)=i by omega]
    rw [wt_product_part p _ _ _ _ _ _ (hW.of_le (by exact_mod_cast (show i≤4 by omega)))]
    apply (norm_sum_le _ _).trans ((Finset.sum_le_sum hsummand).trans ?_)
    rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    calc (2:ℝ)^i*V ≤ 2^4*V := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (show i≤4 by omega)) hV
      _ = _ := by dsimp [V]; ring
  · rw [wt_partial_zero supp i j x r (not_and_or.mp good),norm_zero]
    positivity

/-- A transverse partition at `R = 2^j`, including the special bottom block `j=0`. -/
def weilTransverseDyad (j : ℕ) (r : ℝ) : ℝ :=
  wtDyad (wtMark j) (((2:ℝ)^j)⁻¹*r)

theorem weilTransverseDyad_sum {r : ℝ} (hr : 1 ≤ r) (J : ℕ) (hmax : r ≤ (2:ℝ)^(J+1)) :
    ∑ j ∈ Finset.range (J+1), weilTransverseDyad j r = 1 := by
  have eq (j : ℕ) : ((2:ℝ)^j)⁻¹*r = r/2^j := by ring
  simp only [weilTransverseDyad,eq,wtDyad_sum hr]
  apply wtCap_one
  rw [div_le_iff₀ (by positivity)]
  simpa [pow_succ,mul_comm] using hmax

theorem weilTransverseDyad_support (j : ℕ) (r : ℝ)
    (hr : r ∉ Icc ((2:ℝ)^j/2) (4*2^j)) : weilTransverseDyad j r = 0 :=
  wtDyad_zero _ (fun h => hr ((wt_scaled_mem (by positivity : 0 < (2:ℝ)^j)).mp h))

private def wtParam (M : ℝ) (h g a j : ℕ) : WtParam :=
  (((g:ℝ)*(2:ℝ)^j/Real.sqrt M,(g:ℝ)*a/Real.sqrt M),((h:ℝ)/M,wtMark j))

/-- Globally smooth version of the two hyperbola cutoffs times the transverse dyad
and the physical test. It agrees with the raw logarithmic formula on positive samples. -/
def weilHyperbolaDyad (M : ℝ) (h g a j : ℕ) (W : ℝ → ℂ) : ℝ → ℝ → ℂ :=
  wtProfile (wtParam M h g a j) M ((2:ℝ)^j) W

theorem weilHyperbolaDyad_test : ∃ K : ℝ, 0 < K ∧
    ∀ {M A : ℝ} {h g a j : ℕ} {W : ℝ → ℂ}, 0 < M → (h:ℝ) ≤ M → 0 ≤ A →
    (g:ℝ)*(2:ℝ)^j ≤ 8*Real.sqrt M → (g:ℝ)*a ≤ 8*Real.sqrt M → ContDiff ℝ 4 W →
    (∀ x ∉ Icc (M/2) (4*M), W x = 0) →
    (∀ n : ℕ, n ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv n W x‖ ≤ A*M^(-(n:ℝ))) →
    WeilBoxTest M ((2:ℝ)^j) (K*A) (weilHyperbolaDyad M h g a j W) := by
  obtain ⟨K,hK,b⟩ := wt_profiles
  refine ⟨K,hK,?_⟩
  intro M A h g a j W hM hhm hA hgR hga hW hs hj
  apply b hM (by positivity) hA _ hW hs hj
  have hm := Real.sqrt_pos.mpr hM
  refine ⟨⟨⟨by dsimp [wtParam]; positivity,(div_le_iff₀ hm).mpr hgR⟩,
    ⟨by dsimp [wtParam]; positivity,(div_le_iff₀ hm).mpr hga⟩⟩,
    ⟨⟨by dsimp [wtParam]; positivity,(div_le_one hM).mpr hhm⟩,?_⟩⟩
  change wtMark j ∈ Icc 0 1
  by_cases e : j = 0 <;> simp [wtMark,e]

theorem weilHyperbolaDyad_nat {M x : ℝ} {h g a r : ℕ} (hM : 0 < M)
    (hg : 0 < g) (ha : 0 < a) (hr : 0 < r) (hx : x ∈ Icc (M/2) (4*M)) (j : ℕ) (W : ℝ → ℂ) :
    weilHyperbolaDyad M h g a j W x r =
      (weilTransverseDyad j r:ℂ)*W x*(weilDivisorWeight h g a r x:ℂ) := by
  let R := (2:ℝ)^j
  have hR : 0 < R := by dsimp [R]; positivity
  have hy := ((wt_scaled_mem hM).mpr hx).1
  have hxh : 1/2 ≤ M⁻¹*x+(h:ℝ)/M := by linarith [div_nonneg (Nat.cast_nonneg h) hM.le]
  have hx0 : 0 < x := by linarith [hx.1]
  have hm := Real.sqrt_pos.mpr hM
  have hxh0 : 0 < x+h := by positivity
  have e1 : ((g:ℝ)*R/Real.sqrt M*(R⁻¹*r))^2/wtDen (M⁻¹*x) = ((g:ℝ)*r)^2/x := by
    rw [wtDen_eq hy,show (g:ℝ)*R/Real.sqrt M*(R⁻¹*r) = (g:ℝ)*r/Real.sqrt M by field_simp,div_pow,
      Real.sq_sqrt hM.le]
    field_simp
  have e2 : ((g:ℝ)*a/Real.sqrt M)^2/wtDen (M⁻¹*x+(h:ℝ)/M) = ((g:ℝ)*a)^2/(x+h) := by
    rw [wtDen_eq hxh,← show (x+(h:ℝ))/M=M⁻¹*x+(h:ℝ)/M by ring,div_pow,Real.sq_sqrt hM.le]
    field_simp
  change W x * (((wtDyad (wtMark j) (R⁻¹*r) *
    wtCut (((g:ℝ)*R/Real.sqrt M*(R⁻¹*r))^2/wtDen (M⁻¹*x)) *
    wtCut (((g:ℝ)*a/Real.sqrt M)^2/wtDen (M⁻¹*x+(h:ℝ)/M))):ℝ):ℂ) = _
  rw [e1,e2,wtCut_eq (by positivity : 0 < ((g:ℝ)*r)^2/x),
    wtCut_eq (by positivity : 0 < ((g:ℝ)*a)^2/(x+h))]
  unfold weilDivisorWeight weilTransverseDyad
  dsimp only [R]
  push_cast
  ring

end
end HeathBrown1979

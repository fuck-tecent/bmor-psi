import Conjectures.Cuts.Refute20a9f61063251284452456cd.GoodDefs
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellBounds
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Phase

noncomputable section
open Filter MeasureTheory Set Shift18
open scoped Interval ENNReal

namespace Shift20

private theorem sample_lattice {J : Finset ℕ} {c M : ℝ} {T : Set ℝ}
    (ht : MeasurableSet T)
    (hc : T ⊆ ⋃ j ∈ J, Ico (c + (j : ℝ)*a) (c + (j : ℝ)*a+a))
    (hm : a*M < volume.real T) :
    ∃ (S : Finset ℕ) (r : ℝ), M ≤ (S.card : ℝ) ∧ S ⊆ J ∧
      ∀ j ∈ S, r+(j:ℝ)*a ∈ T := by
  classical
  let d (j : ℕ) : ℝ := c+(j:ℝ)*a
  let f (j : ℕ) (x : ℝ) : ℝ := T.indicator (fun _ => 1) (x+d j)
  let I := Ico (0:ℝ) a
  let S (x : ℝ) := J.filter fun j => x+d j ∈ T
  have hi (j : ℕ) : IntegrableOn (f j) I := by
    have hpre : MeasurableSet ((fun x : ℝ => x+d j) ⁻¹' T) :=
      ht.preimage (measurable_id.add_const _)
    have heq : f j = ((fun x : ℝ => x+d j) ⁻¹' T).indicator (fun _ => 1) := by
      ext x
      by_cases hx : x+d j ∈ T <;> simp [f, hx]
    rw [heq]
    exact (integrableOn_const (show volume I ≠ ∞ from measure_Ico_lt_top.ne)).indicator hpre
  have hint (j : ℕ) : (∫ x in I, f j x) = volume.real (T ∩ Ico (d j) (d j+a)) := by
    rw [show (∫ x in I, f j x) = (∫ x in 0..a, f j x) by
      rw [intervalIntegral.integral_of_le a_pos.le, ← integral_Ico_eq_integral_Ioc] ]
    change (∫ x in 0..a, T.indicator (fun _ => (1:ℝ)) (x+d j)) = _
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm a,
      intervalIntegral.integral_of_le (by linarith [a_pos] : d j ≤ d j+a),
      ← integral_Ico_eq_integral_Ioc, integral_indicator_const 1 ht]
    simp [Measure.real, Measure.restrict_apply, ht]
  have hsubset : T ⊆ ⋃ j ∈ J, T ∩ Ico (d j) (d j+a) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hj, hbox⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hx, hbox⟩⟩
  have hsub : (⋃ j ∈ J, T ∩ Ico (d j) (d j+a)) ⊆ ⋃ j ∈ J, Ico (d j) (d j+a) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨hj, hbox⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hbox.2⟩⟩
  have hfinite : volume (⋃ j ∈ J, T ∩ Ico (d j) (d j+a)) ≠ ∞ := by
    apply measure_ne_top_of_subset hsub
    exact ((measure_biUnion_finset_le (μ := volume) J (fun j => Ico (d j) (d j+a))).trans_lt
      (ENNReal.sum_lt_top.mpr fun j _ => measure_Ico_lt_top)).ne
  have hlarge : volume.real T ≤ ∫ x in I, ∑ j ∈ J, f j x := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    exact (measureReal_mono hsubset hfinite).trans
      ((measureReal_biUnion_finset_le J _).trans_eq (Finset.sum_congr rfl fun j _ => (hint j).symm))
  by_contra hn
  have hsmall (x : ℝ) : (S x).card ≤ M := by
    by_contra h
    exact hn ⟨S x, c+x, (lt_of_not_ge h).le, Finset.filter_subset _ _, fun j hj => by
      have hv := (Finset.mem_filter.mp hj).2
      rwa [show c+x+(j:ℝ)*a = x+d j by dsimp [d]; ring]⟩
  have hf (x : ℝ) : (∑ j ∈ J, f j x) = ((S x).card : ℝ) := by
    simp only [S, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x+d j ∈ T <;> simp [f, hx]
  have hupper : (∫ x in I, ∑ j ∈ J, f j x) ≤ a*M := by
    have hb := integral_mono (integrable_finsetSum _ (fun j _ => hi j))
      (integrableOn_const (show volume I ≠ ∞ from measure_Ico_lt_top.ne)) (fun x => (hf x).trans_le (hsmall x))
    simpa [I, integral_const, Real.volume_real_Ico_of_le a_pos.le, mul_comm] using hb
  linarith

private theorem lattice_position {K : ℕ} (hk : 400 ≤ K) {A B : ℝ}
    (hab : A < B) (hw : B ≤ A+1/100) :
    let c := -(B+491/100)*(K:ℝ)
    let J := (Finset.Icc 1 (K-2)).filter (fun j =>
      base K+49/10*K ≤ Shift18.center K j ∧ Shift18.center K j ≤ base K+247/50*K)
    Icc (-B*(K:ℝ)) (-A*K) ⊆ ⋃ j ∈ J, Ico (c+(j:ℝ)*a) (c+(j:ℝ)*a+a) := by
  classical
  dsimp only
  intro y hy
  let c := -(B+491/100)*(K:ℝ)
  have hk' : 400 ≤ (K:ℝ) := by exact_mod_cast hk
  have hlow : (491/100:ℝ)*K ≤ y-c := by dsimp [c]; linarith [hy.1]
  have hupp : y-c ≤ (492/100:ℝ)*K := by
    dsimp [c]
    linarith [hy.2, mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg K)]
  let j := ⌊(y-c)/a⌋₊
  have hn : 0 ≤ (y-c)/a := div_nonneg (by linarith) a_pos.le
  have hf₁ : (j:ℝ)*a ≤ y-c := (le_div_iff₀ a_pos).mp (Nat.floor_le hn)
  have hf₂ : y-c < ((j:ℝ)+1)*a := (div_lt_iff₀ a_pos).mp (Nat.lt_floor_add_one _)
  have hj₁ : 1 ≤ j := by
    by_contra h
    have hj : j = 0 := by omega
    simp [hj] at hf₂
    linarith [a_bounds.2]
  have hj₂ : j ≤ K-2 := by
    have hj : (j:ℝ)*5 ≤ (j:ℝ)*a :=
      mul_le_mul_of_nonneg_left a_bounds.1 (Nat.cast_nonneg j)
    have h : (j:ℝ)+2 ≤ (K:ℝ) := by linarith
    exact Nat.le_sub_of_add_le (by exact_mod_cast h)
  refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁,hj₂⟩, ?_⟩
    unfold Shift18.center
    constructor <;> linarith [a_bounds.2]
  · change c + (j:ℝ)*a ≤ y ∧ y < c+(j:ℝ)*a+a
    constructor <;> linarith


private theorem log_l (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∀ᶠ K : ℕ in atTop, Real.log (K:ℝ) ≤ l G K := by
  obtain ⟨C,hC,hd⟩ := theta_deriv hG
  have hN (x : ℝ) : ∀ᶠ K : ℕ in atTop, x ≤ (K:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [hN 10, hN (2*C)] with K hk hc
  let c := 2*Real.pi*(K:ℝ)^2+a*K/2
  have hcK : (K:ℝ) ≤ c := by
    dsimp [c]
    nlinarith [Real.pi_gt_three, a_pos, mul_nonneg a_pos.le (Nat.cast_nonneg K),
      mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three])
        (sq_nonneg (K:ℝ))]
  have hcp : 0 < c := by linarith
  have hv := hd (c:ℂ) (by simp; linarith) (by norm_num)
  have hv' := (Complex.abs_re_le_norm _).trans hv
  simp only [Complex.sub_re, Complex.ofReal_re, abs_le] at hv'
  have herror : C/c ≤ 1/2 :=
    (div_le_iff₀ hcp).mpr (by linarith)
  have hratio : (K:ℝ)^2 ≤ c/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [c]
    linarith [mul_nonneg a_pos.le (Nat.cast_nonneg K)]
  have hlog := Real.log_le_log (show 0 < (K:ℝ)^2 by positivity) hratio
  rw [Real.log_pow] at hlog
  have hn : 0 ≤ Real.log (K:ℝ) := Real.log_nonneg (by linarith)
  change Real.log (K:ℝ) ≤ 2*(deriv (SM23.th G) (c:ℂ)).re+11/5
  push_cast at hlog
  linarith [hv'.1]

private theorem strip_bad (G : ℂ → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (b : ℝ), 100 ≤ K → Real.log (K:ℝ) ≤ l G K →
      volume.real ({y | (Real.log (K:ℝ))^4 ≤ stripe G K y} ∩ Icc b (b+K)) ≤
        C*K/(Real.log (K:ℝ))^4 := by
  obtain ⟨C,hC,hmean⟩ := strip_mean
  refine ⟨C,hC,fun K b hk hl => ?_⟩
  have hp : 0 < Real.log (K:ℝ) := by linarith [mass_log hk]
  have hcont : Continuous (stripe G K) := Shell.low_cont K (hp.trans_le hl)
  have hnn : ∀ y, 0 ≤ stripe G K y := fun y =>
    integral_nonneg (pressure_nonneg K y)
  let J := Icc b (b+(K:ℝ))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict J)
    (ae_of_all _ hnn) (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    ((Real.log (K:ℝ))^4)
  have hs : MeasurableSet {y | (Real.log (K:ℝ))^4 ≤ stripe G K y} :=
    measurableSet_le measurable_const hcont.measurable
  have hvol : (volume.restrict J).real {y | (Real.log (K:ℝ))^4 ≤ stripe G K y} =
      volume.real ({y | (Real.log (K:ℝ))^4 ≤ stripe G K y} ∩ J) := by
    rw [Measure.real, Measure.restrict_apply hs, Measure.real]
  rw [hvol] at hm
  apply (le_div_iff₀ (pow_pos hp 4)).mpr
  rw [mul_comm]
  exact hm.trans (by simpa [J, stripe, neg_div] using hmean K b (l G K) hk hl)

theorem window_count (h : Reach) (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    (A B ε : ℝ) (ha : 615/100 ≤ A) (hab : A < B) (hb : B ≤ 624/100)
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ K : ℕ in atTop, ∃ (S : Finset ℕ) (r : ℝ),
      (K:ℝ) ≤ S.card*(Real.log K)^ε ∧ ∀ j ∈ S,
        j ∈ Finset.Icc 1 (K-2) ∧ (let c := Shift18.center K j; let y := r+(j:ℝ)*a;
        base K+49/10*K ≤ c ∧ c ≤ base K+247/50*K ∧
        -B*K ≤ y ∧ y ≤ -A*K ∧ stripe G K y ≤ (Real.log K)^4 ∧
        1 ≤ innerMass K y ∧ 1000 * outerMass K y ≤ innerMass K y) := by
  classical
  let B' := min B (A+1/100)
  let s : ℝ := ε/2
  have hAB' : A < B' := lt_min hab (by linarith)
  have hB' : B' ≤ B := min_le_left _ _
  have hw : B' ≤ A+1/100 := min_le_right _ _
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C,hC,hbad⟩ := strip_bad G
  have hlog : Tendsto (fun K : ℕ => Real.log (K:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge {u : ℝ} (hu : 0 < u) (v : ℝ) :
      ∀ᶠ K : ℕ in atTop, v ≤ (Real.log (K:ℝ))^u :=
    ((tendsto_rpow_atTop hu).comp hlog).eventually (eventually_ge_atTop v)
  filter_upwards [h A B' s ha hAB' (hB'.trans hb) hs, log_l G hG,
      eventually_ge_atTop (400:ℕ), hlarge (show 0 < 4-s by dsimp [s]; linarith) (2*C),
      hlarge (show 0 < ε-s by dsimp [s]; linarith) (2*a+1)] with K hreach hl hk hC' ha'
  obtain ⟨T,ht,htsub,htvol,htgood⟩ := hreach
  have hk' : 100 ≤ K := by omega
  have hkp : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by omega)
  let L := Real.log (K:ℝ)
  have hLp : 0 < L := by dsimp [L]; linarith [mass_log hk']
  have hcont : Continuous (stripe G K) := Shell.low_cont K (hLp.trans_le hl)
  let D := {y | L^4 ≤ stripe G K y} ∩ Icc (-B'*(K:ℝ)) (-B'*(K:ℝ)+K)
  have hD : MeasurableSet D :=
    (measurableSet_le measurable_const hcont.measurable).inter measurableSet_Icc
  have hfin : volume D ≠ ∞ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  have hDm : volume.real D ≤ C*K/L^4 := hbad K (-B'*(K:ℝ)) hk' hl
  have hTsub : T ⊆ Icc (-B'*(K:ℝ)) (-B'*(K:ℝ)+K) := by
    intro y hy
    have hmem := htsub hy
    have hwidth := mul_le_mul_of_nonneg_right hw hkp.le
    exact ⟨hmem.1, hmem.2.trans (by linarith)⟩
  have hpow₁ : L^s * L^(4-s) = L^4 := by
    rw [← Real.rpow_add hLp, show s+(4-s) = (4:ℝ) by ring]
    norm_num
  have hpow₂ : L^s * L^(ε-s) = L^ε := by
    rw [← Real.rpow_add hLp, show s+(ε-s) = ε by ring]
  have hdiv₁ : C*(K:ℝ)/L^4 ≤ (K:ℝ)/(2*L^s) := by
    rw [← hpow₁]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change 2*C ≤ L^(4-s) at hC'
    have hu := mul_le_mul_of_nonneg_left hC' (show 0 ≤ (K:ℝ)*L^s by positivity)
    nlinarith only [hu]
  have hdiv₂ : a*((K:ℝ)/L^ε) < (K:ℝ)/(2*L^s) := by
    rw [← hpow₂, ← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hu : 2*a < L^(ε-s) := lt_of_lt_of_le (by linarith) ha'
    have hu := mul_lt_mul_of_pos_left hu (show 0 < (K:ℝ)*L^s by positivity)
    nlinarith only [hu]
  have hV : (K:ℝ)/(2*L^s) ≤ volume.real (T \ D) := by
    have hv := le_measureReal_sdiff (s₁ := T) hfin
    have hdiv : (K:ℝ)/L^s = 2*((K:ℝ)/(2*L^s)) := by ring
    change (K:ℝ)/L^s ≤ volume.real T at htvol
    linarith [hDm.trans hdiv₁]
  obtain ⟨S,r,hcard,hSJ,hS⟩ := sample_lattice (ht.diff hD)
    ((sdiff_subset (s := T) (t := D)).trans (htsub.trans (lattice_position hk hAB' hw)))
    (hdiv₂.trans_le hV)
  refine ⟨S,r,(div_le_iff₀ (Real.rpow_pos_of_pos hLp ε)).mp hcard,fun j hj => ?_⟩
  obtain ⟨hj',hc₁,hc₂⟩ := Finset.mem_filter.mp (hSJ hj)
  have hy := hS j hj
  have hy' := htsub hy.1
  have hpressure : stripe G K (r+(j:ℝ)*a) ≤ L^4 :=
    le_of_lt <| lt_of_not_ge fun hv => hy.2 ⟨hv,hTsub hy.1⟩
  refine ⟨hj',hc₁,hc₂,?_,hy'.2,hpressure,(htgood _ hy.1).1,(htgood _ hy.1).2⟩
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hB') hkp.le).trans hy'.1

end Shift20

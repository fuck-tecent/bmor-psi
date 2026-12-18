import Mathlib
import Conjectures.Erdos.P509.Part2
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/
section

/- Passing to the limit in the fixed-radius estimates on moving compact sets. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {A : ℕ → Set ℂ} {K : Set ℂ} {μ : ℕ → ProbabilityMeasure ℂ}
  {ν : ProbabilityMeasure ℂ} {M h : ℕ → ℝ} {R N a : ℝ}

set_option maxHeartbeats 2000000 in
theorem weak_carried (hA : ∀ n, IsCompact (A n)) (hn : ∀ n, (A n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty) (hB : ∀ n, A n ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (A n) K) atTop (𝓝 0))
    (he : ∀ n, μ n ∈ laws (A n)) (hw : Tendsto μ atTop (𝓝 ν)) :
    ν ∈ laws K := by
  have hs : ∀ᵐ x ∂(ν : Measure ℂ), x ∈ (ν : Measure ℂ).support := Measure.support_mem_ae
  change ∀ᵐ x ∂(ν : Measure ℂ), x ∈ K
  filter_upwards [hs] with x hx
  by_contra hbad
  obtain ⟨δ,hd',hsub⟩ := nhds_basis_ball.mem_iff.mp
    (hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hbad))
  let S := closedBall (0 : ℂ) R ∩ (ball x (δ/2))ᶜ
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hem : ∀ᶠ n in atTop, μ n ∈ laws S := by
    filter_upwards [hd.eventually (gt_mem_nhds (half_pos hd'))] with n hnd
    have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) hk
      (hA n).isBounded hK.isBounded
    exact (show ∀ᵐ y ∂(μ n : Measure ℂ), y ∈ A n from he n).mono fun y hy => by
      refine ⟨hB n hy,?_⟩
      intro hxy
      obtain ⟨z,hz,hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hnd hne
      have ht : dist y x < δ/2 := hxy
      have hu : z ∈ ball x δ := by
        rw [mem_ball]
        linarith [dist_triangle z y x, dist_comm z y]
      exact hsub hu hz
  have hv : ν ∈ laws S := (compact_laws hS).isClosed.mem_of_tendsto hw hem
  have hsx : x ∈ S := Measure.support_subset_of_isClosed hS.isClosed hv hx
  exact hsx.2 (mem_ball_self (half_pos hd'))

set_option maxHeartbeats 2000000 in
theorem weak_pot (hB : ∀ n, μ n ∈ laws (closedBall 0 R))
    (hν : ν ∈ laws (closedBall 0 R)) (hw : Tendsto μ atTop (𝓝 ν))
    {s : ℝ} (hs : 0 < s) (x : ℂ) :
    Tendsto (fun n => pot s (μ n) x) atTop (𝓝 (pot s ν x)) := by
  have hc : Continuous (fun w : ℂ => cut s (x-w)) :=
    (continuous_cut hs).comp (continuous_const.sub continuous_id)
  exact (continuousOn_laws_int (isCompact_closedBall _ _) hc ν hν).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall hB⟩)

set_option maxHeartbeats 2000000 in
theorem Approx.limit (hA : ∀ n, IsCompact (A n)) (hn : ∀ n, (A n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty)
    (hB : ∀ n, A n ⊆ closedBall 0 R) (hBK : K ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (A n) K) atTop (𝓝 0))
    (hw : Tendsto μ atTop (𝓝 ν)) (hM : Tendsto M atTop (𝓝 N))
    (hh : Tendsto h atTop (𝓝 0)) (hc : ∀ n, Approx (A n) (μ n) (M n) a R (h n)) :
    Approx K ν N a R 0 := by
  have hcar : ν ∈ laws K :=
    weak_carried hA hn hK hk hB hd (fun n => (hc n).onK) hw
  have hμ : ∀ n, μ n ∈ laws (closedBall 0 R) :=
    fun n => (hc n).onK.mono fun _ hz => hB n hz
  have hν : ν ∈ laws (closedBall 0 R) :=
    (show ∀ᵐ x ∂(ν : Measure ℂ), x ∈ K from hcar).mono fun _ hz => hBK hz
  refine ⟨ν.property,hcar, ge_of_tendsto hM (Eventually.of_forall fun n => (hc n).lo),
    le_of_tendsto hM (Eventually.of_forall fun n => (hc n).hi),?_,?_⟩
  · intro ε δ s he hg hs _ hsδ hs1 y
    apply le_of_tendsto (hM.sub (weak_pot hμ hν hw hs y))
    filter_upwards [hh.eventually (ge_mem_nhds hs)] with n hns
    exact (hc n).lower he hg hs hns hsδ hs1 y
  · intro ε δ s he hg hs _ hsδ hs1 hsa x hx y hxy
    apply le_of_tendsto ((weak_pot hμ hν hw hs y).sub hM)
    filter_upwards [hh.eventually (ge_mem_nhds hs),
      hd.eventually (gt_mem_nhds (sub_pos.mpr hxy))] with n hns hdn
    have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) hk
      (hA n).isBounded hK.isBounded
    obtain ⟨z,hz,hzx⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hdn hne
    rw [dist_eq_norm, norm_sub_rev] at hzx
    exact (hc n).upper he hg hs hns hsδ hs1 hsa z hz y
      (by linarith [norm_sub_le_norm_sub_add_norm_sub y x z])

end ECover
end

end

section

/- Compactness of the truncated certificates and existence on every thick compact set. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section

namespace ECover

variable {S : ℕ → Set ℂ} {K : Set ℂ} {μ : ℕ → Measure ℂ}
  {M h : ℕ → ℝ} {R a : ℝ}

set_option maxHeartbeats 2000000 in
theorem continuousOn_cen (hK : IsCompact K) :
    ContinuousOn (fun ν : ProbabilityMeasure ℂ => cen ν) (laws K) := by
  have hr := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_laws_int hK Complex.continuous_re)
  have hi := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_laws_int hK Complex.continuous_im)
  apply (hr.add (hi.mul_const Complex.I)).congr
  intro ν hν
  have hb := bounded_of_law (μ := (ν : Measure ℂ)) hK hν
  have hI : Integrable (fun x : ℂ => x) (ν : Measure ℂ) := int_cont hb continuous_id
  exact (integral_re_add_im hI).symm

set_option maxHeartbeats 2000000 in
theorem Approx.subsequence (hS : ∀ n, IsCompact (S n)) (hn : ∀ n, (S n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty) (ha : 0 < a)
    (hB : ∀ n, S n ⊆ closedBall 0 R) (hBK : K ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hc : ∀ n, Approx (S n) (μ n) (M n) a R (h n)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℂ) (N : ℝ), StrictMono φ ∧
      Cert K ν (envPot ν) N ∧ Tendsto (M ∘ φ) atTop (𝓝 N) ∧
      Tendsto (fun n => cen (μ (φ n))) atTop (𝓝 (cen ν)) := by
  let ρ : ℕ → ProbabilityMeasure ℂ := fun n => ⟨μ n,(hc n).prob⟩
  let A := closedBall (0 : ℂ) R
  have haC : IsCompact A := isCompact_closedBall _ _
  have hb : ∀ n, ρ n ∈ laws A := fun n =>
    (hc n).onK.mono fun _ hz => hB n hz
  have hpair : ∀ n, (ρ n, M n) ∈ laws A ×ˢ Icc (log (a/4)) (log (2*R+1)) :=
    fun n => ⟨hb n,(hc n).lo,(hc n).hi⟩
  obtain ⟨⟨ν,N⟩,hν,φ,hφ,ht⟩ :=
    ((compact_laws haC).prod isCompact_Icc).tendsto_subseq
      (x := fun n => (ρ n,M n)) hpair
  have hw : Tendsto (ρ ∘ φ) atTop (𝓝 ν) := (continuous_fst.tendsto (ν,N)).comp ht
  have hM : Tendsto (M ∘ φ) atTop (𝓝 N) := (continuous_snd.tendsto (ν,N)).comp ht
  have he := Approx.limit (A := S ∘ φ) (h := h ∘ φ)
    (fun n => hS (φ n)) (fun n => hn (φ n)) hK hk (fun n => hB (φ n)) hBK
    (hd.comp hφ.tendsto_atTop) hw hM (hh.comp hφ.tendsto_atTop) (fun n => hc (φ n))
  refine ⟨φ,ν,N,hφ,he.exact_cert hK ha,hM,?_⟩
  have hw' : Tendsto (ρ ∘ φ) atTop (𝓝[laws A] ν) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall fun n => hb (φ n)⟩
  exact (continuousOn_cen haC ν hν.1).tendsto.comp hw'

set_option maxHeartbeats 2000000 in
theorem exists_cert (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (a : ℝ) (ha : 0 < a) (ht : Thick K a) : ∃ μ U M, Cert K μ U M := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have hnorm (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hr : 0 ≤ R := (norm_nonneg _).trans (hnorm _ hne.some_mem)
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := by intro n; unfold h; positivity
  have h1 : ∀ n, h n ≤ 1 := by
    intro n
    exact div_le_self zero_le_one (by simp)
  choose μ M he using fun n => exists_cutEq hK hne (hh n)
  have hc := fun n => (he n).approx hK hne ha ht hr hnorm (hh n) (h1 n)
  have hd : Tendsto (fun _n : ℕ => hausdorffDist K K) atTop (𝓝 0) := by
    simp
  obtain ⟨_,ν,N,_,hν,_⟩ := Approx.subsequence (S := fun _ => K)
    (fun _ => hK) (fun _ => hne) hK hne ha (fun _ => hR) hR hd
    tendsto_one_div_add_atTop_nhds_zero_nat hc
  exact ⟨ν,envPot ν,N,hν⟩

set_option maxHeartbeats 2000000 in
theorem existence_proof : Existence := exists_cert

end ECover
end

end

section

/- Comparison of two regular logarithmic potentials in the exterior of a compact set. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N R r : ℝ} {z : ℂ}

set_option maxHeartbeats 2000000 in
/-- The logarithm is harmonic away from the charge, in the form of a circle average. -/
theorem Regular.mean_far (c : Regular μ U) (hr : 0 < r)
    (hf : ∀ᵐ w ∂μ, r ≤ ‖z-w‖) :
    (∫ w, U w ∂ringLaw z r) = U z := by
  rw [integral_ringLaw c.cont.measurable, c.circle hr]
  have hl : Tendsto (fun s => pot s μ z) (𝓝[>] 0) (𝓝 (pot r μ z)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hr)] with s hs
    apply integral_congr_ae
    filter_upwards [hf] with w hw
    rw [cut, cut, max_eq_right hw, max_eq_right (hs.trans hw)]
  exact tendsto_nhds_unique hl (c.lim.tendsto_at z)

set_option maxHeartbeats 2000000 in
theorem Regular.radial_bounds (c : Regular μ U) (hr : 0 < R)
    (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hz : R < ‖z‖) :
    log (‖z‖-R) ≤ U z ∧ U z ≤ log (‖z‖+R) := by
  let := c.prob
  constructor
  · apply ge_of_tendsto (c.lim.tendsto_at z)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle : ∀ᵐ w ∂μ, log (‖z‖-R) ≤ cut s (z-w) := by
      filter_upwards [hR] with w hw
      apply log_le_log (sub_pos.mpr hz)
      exact le_trans (by linarith [norm_le_norm_sub_add z w] : ‖z‖-R ≤ ‖z-w‖)
        (le_max_right _ _)
    simpa [pot] using integral_mono_ae (integrable_const _) (int_cut c.bounded hs z) hle
  · refine (c.le_pot hr z).trans ?_
    have hle : ∀ᵐ w ∂μ, cut R (z-w) ≤ log (‖z‖+R) := by
      filter_upwards [hR] with w hw
      apply log_le_log (lt_of_lt_of_le hr (le_max_left _ _))
      exact max_le (by linarith) (by linarith [norm_sub_le z w])
    simpa [pot] using integral_mono_ae (int_cut c.bounded hr z) (integrable_const _) hle

set_option maxHeartbeats 2000000 in
theorem Regular.diff_far (c : Regular μ U) (d : Regular ν V) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → U z - V z ≤ ε := by
  obtain ⟨A,hA⟩ := c.bounded
  obtain ⟨B,hB⟩ := d.bounded
  let S := max 1 (max A B)
  have hs : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  have hma : A ≤ S := (le_max_left _ B).trans (le_max_right _ _)
  have hmb : B ≤ S := (le_max_right A _).trans (le_max_right _ _)
  refine ⟨S + 2*S/ε, ?_⟩
  intro x hx
  have hxs : S < ‖x‖ := by linarith [div_pos (mul_pos zero_lt_two hs) he]
  have ha := c.radial_bounds hs (hA.mono fun _ hw => hw.trans hma) hxs
  have hb := d.radial_bounds hs (hB.mono fun _ hw => hw.trans hmb) hxs
  refine (sub_le_sub ha.2 hb.1).trans ?_
  have hn := sub_pos.mpr hxs
  have hp : 0 < ‖x‖ + S := by positivity
  rw [← log_div hp.ne' hn.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hn)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hn]
  have hh := (div_le_iff₀ he).mp (by linarith : 2*S/ε ≤ ‖x‖-S)
  linarith

set_option maxHeartbeats 2000000 in
theorem ring_min_local {f : ℂ → ℝ} (hf : Continuous f)
    (hz : ∀ w ∈ sphere z |r|, f z ≤ f w)
    (he : (∫ w, f w ∂ringLaw z r) = f z) :
    ∀ w ∈ sphere z |r|, f z = f w := by
  have hae : (fun _ : ℂ => f z) =ᵐ[ringLaw z r] f := by
    apply (integral_eq_iff_of_ae_le (integrable_const _)
      (int_cont (ringLaw_bounded z r) hf) ((ringLaw_sphere z r).mono hz)).mp
    simp [he]
  exact fun _ hw => ringLaw_eqOn continuous_const hf hae hw

set_option maxHeartbeats 2000000 in
theorem exterior_nonneg {f : ℂ → ℝ} (hf : Continuous f)
    (hbd : ∀ x ∈ frontier K, 0 ≤ f x)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → -ε ≤ f z)
    (hmean : ∀ z ∉ K, ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ Kᶜ ∧
      (∫ w, f w ∂ringLaw z r) = f z) :
    ∀ z ∉ K, 0 ≤ f z := by
  intro z hz
  by_contra! hneg
  obtain ⟨D,hD⟩ := hfar (-f z/2) (by linarith)
  let E := (interior K)ᶜ
  let A := E ∩ {x | f x ≤ f z}
  have hA : IsCompact A := by
    apply (isCompact_closedBall (0 : ℂ) D).of_isClosed_subset
      (isOpen_interior.isClosed_compl.inter (isClosed_le hf continuous_const))
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! hb
    linarith [hD x hb.le, show f x ≤ f z from hx.2]
  have hzA : z ∈ A := ⟨fun h => hz (interior_subset h), show f z ≤ f z from le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := hA.exists_isMinOn ⟨z,hzA⟩ hf.continuousOn
  have hm : ∀ x ∈ E, f a ≤ f x := by
    intro x hx
    rcases le_total (f x) (f z) with hxz|hxz
    · exact hmin (show x ∈ A from ⟨hx,hxz⟩)
    · exact le_trans ha.2 hxz
  have hs : IsCompact (A ∩ {x | f x ≤ f a}) :=
    hA.inter_right (isClosed_le hf continuous_const)
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn
    ⟨a,ha,show f a ≤ f a from le_rfl⟩ Complex.continuous_im.continuousOn
  have hxz : f x ≤ f z := hx.1.2
  have hxa : f x ≤ f a := hx.2
  have hxo : x ∉ K := by
    intro hxin
    exact (hbd x ⟨subset_closure hxin,hx.1.1⟩).not_gt (hxz.trans_lt hneg)
  obtain ⟨r,hr,hrc,he⟩ := hmean x hxo
  have hsub : sphere x |r| ⊆ E := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall.trans (hrc.trans (compl_subset_compl.mpr interior_subset))
  have heq := ring_min_local hf (fun y hy => hxa.trans (hm y (hsub hy))) he
  have hys := circleMap_mem_sphere' x r (π/2)
  have hy := (heq _ hys).symm.le
  have hv := hmax (show circleMap x r (π/2) ∈ A ∩ {y | f y ≤ f a} from
    ⟨⟨hsub hys,hy.trans hxz⟩,hy.trans hxa⟩)
  rw [circleMap_pi_div_two] at hv
  change (x + r * Complex.I).im ≤ x.im at hv
  simp at hv
  linarith

set_option maxHeartbeats 2000000 in
theorem Regular.le_exterior (c : Regular μ U) (d : Regular ν V)
    (hK : IsCompact K) (hc : ∀ᵐ w ∂μ, w ∈ K) (hd : ∀ᵐ w ∂ν, w ∈ K)
    (he : ∀ z ∈ frontier K, U z ≤ V z) :
    ∀ z ∉ K, U z ≤ V z := by
  have hm : ∀ z ∉ K, ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ Kᶜ ∧
      (∫ w, (V-U) w ∂ringLaw z r) = (V-U) z := by
    intro z hz
    obtain ⟨r,hr,hrc⟩ := nhds_basis_closedBall.mem_iff.mp
      (hK.isClosed.isOpen_compl.mem_nhds (show z ∈ Kᶜ from hz))
    have haway : ∀ w ∈ K, r ≤ ‖z-w‖ := by
      intro w hw
      by_contra! h
      exact hrc (show w ∈ closedBall z r by
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        exact h.le) hw
    refine ⟨r,hr,hrc,?_⟩
    rw [integral_sub' (int_cont (ringLaw_bounded z r) d.cont)
      (int_cont (ringLaw_bounded z r) c.cont), d.mean_far hr (hd.mono haway),
      c.mean_far hr (hc.mono haway)]
    rfl
  have hf : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → -ε ≤ (V-U) z := by
    intro ε hε
    obtain ⟨D,hD⟩ := c.diff_far d hε
    exact ⟨D,fun z hz => by rw [Pi.sub_apply]; linarith [hD z hz]⟩
  intro z hz
  exact sub_nonneg.mp (exterior_nonneg (d.cont.sub c.cont)
    (fun x hx => sub_nonneg.mpr (he x hx)) hf hm z hz)

set_option maxHeartbeats 2000000 in
theorem Regular.eq_exterior (c : Regular μ U) (d : Regular ν V)
    (hK : IsCompact K) (hc : ∀ᵐ w ∂μ, w ∈ K) (hd : ∀ᵐ w ∂ν, w ∈ K)
    (he : ∀ z ∈ frontier K, U z = V z) :
    ∀ z ∉ K, U z = V z := by
  intro z hz
  exact le_antisymm (c.le_exterior d hK hc hd (fun x hx => (he x hx).le) z hz)
    (d.le_exterior c hK hd hc (fun x hx => (he x hx).ge) z hz)

set_option maxHeartbeats 2000000 in
theorem Cert.unique_pot (c : Cert K μ U M) (d : Cert K ν V N) (hK : IsCompact K) : U = V := by
  have hmn := c.level_eq.symm.trans d.level_eq
  have he : ∀ z ∈ K, U z = V z := fun z hz => (c.eq z hz).trans (hmn.trans (d.eq z hz).symm)
  ext z
  by_cases hz : z ∈ K
  · exact he z hz
  exact c.toRegular.eq_exterior d.toRegular hK c.onK d.onK
    (fun x hx => he x (hK.isClosed.frontier_subset hx)) z hz

end ECover
end

end

section

/- Hausdorff continuity of the equilibrium level and centroid. -/
open MeasureTheory Set Filter Topology Metric Bornology
noncomputable section

namespace ECover

set_option maxHeartbeats 2000000 in
theorem stability_proof
    (hmoment : ∀ μ U ν V, Regular μ U → Regular ν V →
      (∀ᶠ z in cobounded ℂ, U z = V z) → cen μ = cen ν) : Stability := by
  intro S K μ U M ν V N a R hS hn hK hk ha ht _ hB hBK hd hc hdK
  have hR (n : ℕ) (z : ℂ) (hz : z ∈ S n) : ‖z‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hB n hz
  have hr := (norm_nonneg _).trans (hR 0 _ (hn 0).some_mem)
  have hb : ∀ n, Approx (S n) (μ n) (M n) a R 0 :=
    fun n => (hc n).approx (hS n) (hn n) ha (ht n) hr (hR n)
  have htend : Tendsto (fun n => (M n,cen (μ n))) atTop (𝓝 (N,cen ν)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ,ρ,L,_,hdρ,hl,hm⟩ :=
      Approx.subsequence (S := S ∘ ns) (μ := μ ∘ ns) (M := M ∘ ns) (h := fun _ => 0)
        (fun n => hS (ns n)) (fun n => hn (ns n)) hK hk ha
        (fun n => hB (ns n)) hBK (hd.comp hns) tendsto_const_nhds (fun n => hb (ns n))
    have heL : L = N := hdρ.level_eq.symm.trans hdK.level_eq
    have hec : cen ρ = cen ν := hmoment _ _ _ _ hdρ.toRegular hdK.toRegular
      (Eventually.of_forall (congrFun (hdρ.unique_pot hdK hK)))
    refine ⟨φ,?_⟩
    rw [heL] at hl
    rw [hec] at hm
    exact hl.prodMk_nhds hm
  exact ⟨(continuous_fst.tendsto (N,cen ν)).comp htend,
    (continuous_snd.tendsto (N,cen ν)).comp htend⟩

end ECover
end

end

section

/- The centroid is determined by the exterior potential. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem log_error {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    |log ‖1+w‖ - w.re| ≤ ‖w‖^2 := by
  have ht : ‖w‖ < 1 := hw.trans_lt one_half_lt_one
  have hi : (1-‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr ht) two_pos]; linarith
  have hb := (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_sub_self_le ht)
  rw [Complex.sub_re,Complex.log_re] at hb
  exact hb.trans (by linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖w‖)])

set_option maxHeartbeats 2000000 in
theorem cut_error {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : 2*R+1 ≤ ‖z‖) :
    |cut 1 (z-w) - log ‖z‖ + (w/z).re| ≤ (R/‖z‖)^2 := by
  have hz' : 0 < ‖z‖ := by linarith [norm_nonneg w]
  have hn := norm_pos_iff.mp hz'
  have hzw : 1 ≤ ‖z-w‖ := by linarith [norm_le_norm_sub_add z w,norm_nonneg w]
  have hm : ‖-(w/z)‖ ≤ R / ‖z‖ := by
    rw [norm_neg,norm_div]
    exact div_le_div_of_nonneg_right hw hz'.le
  have he := log_error (hm.trans ((div_le_iff₀ hz').mpr (by linarith)))
  have hu : 1 + -(w/z) = (z-w)/z := by rw [sub_div, div_self hn,sub_eq_add_neg]
  rw [hu,norm_div,log_div (by linarith) hz'.ne',Complex.neg_re,sub_neg_eq_add] at he
  rw [cut,max_eq_right hzw]
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) hm _)

set_option maxHeartbeats 2000000 in
theorem Regular.first {μ : Measure ℂ} {U : ℂ → ℝ} (h : Regular μ U)
    {R : ℝ} (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) {z : ℂ} (hz : 2*R+1 ≤ ‖z‖) :
    |U z - log ‖z‖ + (cen μ / z).re| ≤ (R/‖z‖)^2 := by
  let := h.prob
  have hd : ∀ᵐ w ∂μ, 1 ≤ ‖z-w‖ := by
    filter_upwards [hR] with w hw
    linarith [norm_nonneg w,norm_le_norm_sub_add z w]
  have he : ∀ᵐ w ∂μ, ‖cut 1 (z-w) - log ‖z‖ + (w/z).re‖ ≤ (R/‖z‖)^2 := by
    filter_upwards [hR] with w hw
    rw [Real.norm_eq_abs]
    exact cut_error hw hz
  have hb := norm_integral_le_of_norm_le_const he
  have hi := int_cut h.bounded zero_lt_one z
  have hj : Integrable (fun w : ℂ => (w/z).re) μ := int_cont h.bounded (by fun_prop)
  have hk : Integrable (fun w : ℂ => w/z) μ := int_cont h.bounded (by fun_prop)
  have hr : (∫ w : ℂ, (w/z).re ∂μ) = (cen μ / z).re := by
    have hq := integral_re hk
    rw [integral_div] at hq
    exact hq
  have hs : Integrable (fun w : ℂ => cut 1 (z-w) - log ‖z‖) μ := hi.sub (integrable_const _)
  rw [integral_add hs hj,
    integral_sub hi (integrable_const _),hr] at hb
  rw [h.away zero_lt_one hd]
  simpa [pot,Real.norm_eq_abs] using hb

set_option maxHeartbeats 2000000 in
theorem moment (μ : Measure ℂ) (U : ℂ → ℝ) (ν : Measure ℂ) (V : ℂ → ℝ)
    (hu : Regular μ U) (hv : Regular ν V)
    (he : ∀ᶠ z in cobounded ℂ, U z = V z) : cen μ = cen ν := by
  obtain ⟨A,hA⟩ := hu.bounded
  obtain ⟨B,hB⟩ := hv.bounded
  let R := max A B
  have ha : ∀ᵐ w ∂μ, ‖w‖ ≤ R := hA.mono fun _ hw => hw.trans (le_max_left _ _)
  have hb : ∀ᵐ w ∂ν, ‖w‖ ≤ R := hB.mono fun _ hw => hw.trans (le_max_right _ _)
  by_contra hne
  let d := cen μ - cen ν
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hp := norm_pos_iff.mpr hd
  have ht : Tendsto (fun t : ℝ => (t:ℂ) * d) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simp only [norm_mul, Complex.norm_real]
    exact (tendsto_mul_const_atTop_of_pos hp).mpr
      tendsto_norm_atTop_atTop
  have ht' := tendsto_norm_atTop_iff_cobounded.mpr ht
  obtain ⟨t,hte,htz,htp,htb⟩ := ((ht.eventually he).and
    ((ht'.eventually (eventually_ge_atTop (2*R+1))).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (2*R^2/‖d‖^2))))).exists
  let z := (t : ℂ) * d
  have hi := hu.first ha htz
  have hj := hv.first hb htz
  rw [hte] at hi
  have hx : (d/z).re ≤ 2 * (R/‖z‖)^2 := by
    unfold d
    rw [sub_div,Complex.sub_re]
    linarith [(abs_le.mp hi).2, (abs_le.mp hj).1]
  have heq : d/z = ((t:ℂ)⁻¹) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast htp.ne'
    dsimp [z]
    field_simp
  rw [heq, ← Complex.ofReal_inv,Complex.ofReal_re] at hx
  have hz : ‖z‖ = t * ‖d‖ := by simp [z,abs_of_pos htp]
  rw [hz] at hx
  have hlow : 2*R^2 < t*‖d‖^2 := (div_lt_iff₀ (by positivity)).mp htb
  field_simp at hx
  nlinarith

set_option maxHeartbeats 2000000 in
theorem stable : Stability := stability_proof moment

end ECover
end

end

section

/- Transport of equilibrium certificates by translations and rotations. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem Piece.map {K : Set ℂ} (hk : Piece K) {f : ℂ → ℂ} (hc : Continuous f)
    (hi : Function.Injective f) : Piece (f '' K) := by
  refine ⟨hk.1.image hc,hk.2.1.image f hc.continuousOn,?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hk.2.2
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,hi.ne hxy⟩

set_option maxHeartbeats 2000000 in
theorem ae_image {μ : Measure ℂ} {K : Set ℂ} (hk : IsCompact K) (hs : ∀ᵐ w ∂μ, w ∈ K)
    {f : ℂ → ℂ} (hc : Continuous f) : ∀ᵐ w ∂μ.map f, w ∈ f '' K :=
  (ae_map_iff hc.measurable.aemeasurable (hk.image hc).measurableSet).mpr
    (hs.mono fun _ hx => mem_image_of_mem _ hx)

set_option maxHeartbeats 2000000 in
theorem null_map {μ : Measure ℂ} [NullSingletonClass μ] {f : ℂ → ℂ}
    (hc : Continuous f) (hi : Function.Injective f) : NullSingletonClass (μ.map f) := by
  constructor
  intro z
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  exact hi ((show f x = z from hx).trans (show f y = z from hy).symm)

set_option maxHeartbeats 2000000 in
theorem pot_map {μ : Measure ℂ} {f : ℂ → ℂ} (hc : Continuous f) {h : ℝ} (hh : 0 < h)
    (z : ℂ) : pot h (μ.map f) z = ∫ w, cut h (z - f w) ∂μ := by
  unfold pot
  exact integral_map hc.measurable.aemeasurable
    ((continuous_cut hh).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

def motion (v a x : ℂ) := v * (x-a)

variable {v a : ℂ}

set_option maxHeartbeats 2000000 in
theorem cont_motion (v a : ℂ) : Continuous (motion v a) := by unfold motion; fun_prop

set_option maxHeartbeats 2000000 in
theorem motion_inv (hv : ‖v‖ = 1) (a z : ℂ) : motion v a (z/v+a) = z := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  rw [motion,add_sub_cancel_right,mul_div_cancel₀ _ hn]

set_option maxHeartbeats 2000000 in
theorem inv_motion (hv : ‖v‖ = 1) (a z : ℂ) : motion v a z / v + a = z := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  simp [motion,hn]

set_option maxHeartbeats 2000000 in
theorem motion_inj (hv : ‖v‖ = 1) (a : ℂ) : Function.Injective (motion v a) :=
  (show Function.LeftInverse (fun z => z/v+a) (motion v a) from inv_motion hv a).injective

set_option maxHeartbeats 2000000 in
theorem motion_dist (hv : ‖v‖ = 1) (a z w : ℂ) :
    ‖motion v a z - motion v a w‖ = ‖z-w‖ := by
  simp only [motion, ← mul_sub,sub_sub_sub_cancel_right,norm_mul,hv,one_mul]

set_option maxHeartbeats 2000000 in
theorem pot_motion (hv : ‖v‖ = 1) (a z : ℂ) {μ : Measure ℂ} {h : ℝ} (hh : 0 < h) :
    pot h (μ.map (motion v a)) z = pot h μ (z/v+a) := by
  rw [pot_map (cont_motion v a) hh]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  have hd := motion_dist hv a (z/v+a) w
  rw [motion_inv hv] at hd
  simp only [cut,hd]

variable {μ : Measure ℂ} {K : Set ℂ} {U : ℂ → ℝ} {M : ℝ}

set_option maxHeartbeats 2000000 in
theorem cen_motion (h : Regular μ U) (v a : ℂ) :
    cen (μ.map (motion v a)) = motion v a (cen μ) := by
  let := h.prob
  have hi : Integrable (fun w : ℂ => w) μ := int_cont h.bounded continuous_id
  unfold cen
  rw [integral_map (cont_motion v a).measurable.aemeasurable (by fun_prop)]
  unfold motion
  rw [integral_const_mul,integral_sub hi (integrable_const a)]
  simp

set_option maxHeartbeats 2000000 in
theorem Cert.move (c : Cert K μ U M) (hk : IsCompact K) (hv : ‖v‖ = 1) (a : ℂ) :
    Cert (motion v a '' K) (μ.map (motion v a)) (fun z => U (z/v+a)) M := by
  let := c.prob
  let := c.na
  have he := ae_image hk c.onK (cont_motion v a)
  refine ⟨⟨inferInstance,
    bounded_of_law (hk.image (cont_motion v a)) he, ?_,c.cont.comp (by fun_prop),
    null_map (cont_motion v a) (motion_inj hv a)⟩, he, ?_, fun _ => c.low _⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε heps
    filter_upwards [Metric.tendstoUniformly_iff.mp c.lim ε heps,self_mem_nhdsWithin] with h hh hp
    intro z
    rw [pot_motion hv a z hp]
    exact hh _
  · rintro _ ⟨z,hz,rfl⟩
    rw [inv_motion hv a z]
    exact c.eq z hz

set_option maxHeartbeats 2000000 in
theorem motion_level (hk : Family K) (hv : ‖v‖ = 1) (a : ℂ) :
    level (motion v a '' K) = level K := by
  obtain ⟨μ,U,c⟩ := hk.cert existence_proof
  exact (c.move hk.compact hv a).level_eq

end ECover
end

end

section

/- Pointing the centroid in the positive real direction. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem normalized {z : ℂ} (h : z ≠ 0) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v*z = (‖z‖ : ℂ) := by
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr h)]

set_option maxHeartbeats 2000000 in
theorem directional (hr : RealDichotomy) : Dichotomy cap := by
  classical
  intro ι fi ne A hA
  have hf := family_union hA
  obtain ⟨μ,U,c⟩ := hf.cert existence_proof
  by_cases h : ∀ z ∈ ⋃ i, A i, ‖z - cen μ‖ ≤ 2 * cap (⋃ i, A i)
  · exact Or.inl ⟨_,h⟩
  right
  push Not at h
  obtain ⟨a,ha,hd⟩ := h
  rw [norm_sub_rev] at hd
  have hne := norm_pos_iff.mp ((mul_pos zero_lt_two (cap_pos _)).trans hd)
  obtain ⟨v,hv,he⟩ := normalized hne
  let B := fun i => motion v a '' A i
  have hb : (⋃ i, B i) = motion v a '' (⋃ i, A i) := (image_iUnion (f := motion v a) (s := A)).symm
  have hl : level (⋃ i, B i) = level (⋃ i, A i) := hb ▸ motion_level hf hv a
  have hc : cap (⋃ i, B i) = cap (⋃ i, A i) := congrArg exp hl
  have hc' : Cert (⋃ i, B i) (μ.map (motion v a)) (fun z => U (z/v+a)) (level (⋃ i, B i)) := by
    rw [hl,hb]
    exact c.move hf.compact hv a
  have hz : (0:ℂ) ∈ ⋃ i, B i := by
    rw [hb]
    exact ⟨a,ha,by simp [motion]⟩
  have hg : 2 * cap (⋃ i, B i) < (cen (μ.map (motion v a))).re := by
    rw [hc,cen_motion c.toRegular,motion,he,Complex.ofReal_re]
    exact hd
  have hsplit := hr ι B _ _ (fun i => (hA i).map (cont_motion v a) (motion_inj hv a))
    hz hc' hg
  apply split_mono hsplit _ hc.le
  intro S hS
  have hbs : Block B S = motion v a '' Block A S := by
    rw [Block,Block,image_iUnion]
  rw [hbs,cap,cap,motion_level (family_block hA hS.1) hv]

set_option maxHeartbeats 2000000 in
theorem reduction (hor : Horizontal) (imp : Improvement) : Goal :=
  poly_reduction existence_proof (directional (real_dichotomy existence_proof stable hor imp))

end ECover
end

end

section

/- Exact value of the averaged truncated logarithm on the supporting interval. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate
noncomputable section
namespace ECover

variable {s d r : ℝ}

set_option maxHeartbeats 2000000 in
theorem arc_top (hs : 0 < s) (hd : d ∈ Icc 0 s)
    (hr : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    log (max r |d-arc s z|) ≤ log (1+s) := by
  have h := arc_mem hs hz
  apply log_le_log (lt_of_lt_of_le hr (le_max_left _ _))
  exact max_le (by linarith) (abs_le.mpr ⟨by linarith [h.1,h.2,hd.1],by linarith [h.1,hd.2]⟩)

set_option maxHeartbeats 2000000 in
theorem arcPot_le (hs : 0 < s) (hd : d ∈ Icc 0 s)
    (hr : 0 < r) (hr1 : r ≤ 1) : arcPot r s d ≤ log (1+s) := by
  have hc : Continuous (fun z => log (max r |d-arc s z|)) :=
    cont_arcKernel_comp hr s continuous_const continuous_id
  have h := integral_mono_ae (int_cont (ringLaw_bounded 0 1) hc)
    (integrable_const (log (1+s))) (ringLaw_one.mono fun _ hz => arc_top hs hd hr hr1 hz)
  simpa [arcPot] using h

set_option maxHeartbeats 2000000 in
theorem arc_limit (hs : 0 < s) (hd : d ∈ Icc 0 s) :
    Tendsto (fun r => arcPot r s d) (𝓝[>] 0) (𝓝 (log (s/4))) := by
  obtain ⟨a,ha,had⟩ := arc_surj hs hd
  let := ringLaw_na 0 one_ne_zero
  let f := fun z : ℂ => log (s/4) + (log ‖z-a‖ + log ‖z-conj a‖)
  have ha1 := ringLaw_log_integrable 0 1 a
  have ha2 := ringLaw_log_integrable 0 1 (conj a)
  have hf : Integrable f (ringLaw 0 1) :=
    (integrable_const _).add (ha1.add ha2)
  have he : ∀ᵐ z ∂ringLaw 0 1, f z = log |d-arc s z| ∧ 0 < |d-arc s z| := by
    filter_upwards [ringLaw_one, (ringLaw 0 1).ae_ne a, (ringLaw 0 1).ae_ne (conj a)]
      with z hz hza hzc
    have hp : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    have hq : 0 < ‖z-conj a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    have hb := arc_sub hs hz ha
    rw [had,abs_sub_comm] at hb
    rw [← hb, log_mul (by positivity) (mul_pos hp hq).ne', log_mul hp.ne' hq.ne']
    exact ⟨rfl,by positivity⟩
  have hi : (∫ z, f z ∂ringLaw 0 1) = log (s/4) := by
    unfold f
    have hj : Integrable (fun z => log ‖z-a‖ + log ‖z-conj a‖) (ringLaw 0 1) := ha1.add ha2
    rw [integral_add (integrable_const _) hj,
      integral_add ha1 ha2,ringLaw_log 0 zero_lt_one a, ringLaw_log 0 zero_lt_one (conj a)]
    simp [cut,ha]
  rw [← hi]
  unfold arcPot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f z‖ + ‖log (1+s)‖) ?_ ?_
    (hf.norm.add (integrable_const _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hc : Continuous (fun z => log (max r |d-arc s z|)) :=
      cont_arcKernel_comp hr s continuous_const continuous_id
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with r hr hr1
    filter_upwards [he,ringLaw_one] with z hz hu
    exact norm_le_edge_sum (hz.1.le.trans (log_le_log hz.2 (le_max_right _ _)))
      (arc_top hs hd hr (le_of_lt hr1) hu)
  · filter_upwards [he] with z hz
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)] with r hr
    change r < |d-arc s z| at hr
    simpa only [max_eq_right hr.le] using hz.1

end ECover
end

end

section

/- An upper bound for compact subsets of the real axis. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem axis_norm {w : ℂ} (hw : w.im = 0) (a : ℝ) :
    ‖(a:ℂ)-w‖ = |w.re - a| := by
  have he : (a:ℂ)-w = ((a-w.re : ℝ):ℂ) := by
    apply Complex.ext <;> simp [hw]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

set_option maxHeartbeats 2000000 in
theorem axis_cap {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ} (c : Cert K μ U M)
    {a b : ℝ} (hab : a < b) (hr : ∀ w ∈ K, w.im = 0)
    (hin : ∀ w ∈ K, w.re ∈ Icc a b) : cap K ≤ (b-a)/4 := by
  let := c.prob
  let s := b-a
  have hs : 0 < s := sub_pos.mpr hab
  let f : ℂ → ℝ := fun z => z.re - a
  have hf : Continuous f := Complex.continuous_re.sub continuous_const
  have hfK (w : ℂ) (hw : w ∈ K) : f w ∈ Icc 0 s := by
    exact ⟨sub_nonneg.mpr (hin w hw).1,sub_le_sub (hin w hw).2 le_rfl⟩
  have hlim : Tendsto (fun r => ∫ w, arcPot r s (f w) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℂ, log (s/4) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖log (s/4)‖ + ‖log (1+s)‖) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r h
      exact ((cont_arcPot h s).comp hf).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with r h h1
      filter_upwards [c.onK] with w hw
      exact norm_le_edge_sum (arcPot_ge h hs (hfK w hw).1)
        (arcPot_le hs (hfK w hw) h (le_of_lt h1))
    · exact c.onK.mono fun w hw => arc_limit hs (hfK w hw)
  have hle : M ≤ ∫ _ : ℂ, log (s/4) ∂μ := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r h
    change 0 < r at h
    have hco : Continuous (fun p : ℂ × ℂ => log (max r |f p.1-arc s p.2|)) :=
      cont_arcKernel_comp h s (hf.comp continuous_fst) continuous_snd
    have hprod := int_cont_prod c.bounded (ringLaw_bounded 0 1) hco
    unfold arcPot
    rw [integral_integral_swap (f := fun w z : ℂ => log (max r |f w-arc s z|)) hprod]
    have haux (z : ℂ) : M ≤ ∫ w, log (max r |f w - arc s z|) ∂μ := by
      let x : ℂ := ((a+arc s z : ℝ):ℂ)
      refine (c.low x).trans ((c.toRegular.le_pot h x).trans_eq ?_)
      apply integral_congr_ae
      filter_upwards [c.onK] with w hw
      rw [cut,axis_norm (hr w hw)]
      simp only [f,sub_add_eq_sub_sub]
    have hh := integral_mono (integrable_const M) hprod.integral_prod_right haux
    simpa using hh
  rw [c.cap_eq]
  have hl : M ≤ log (s/4) := by simpa using hle
  exact (exp_le_exp.mpr hl).trans_eq (exp_log (by positivity))

end ECover
end

end

section

/- Closing the gaps in a compact subset of the real line. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-469700.lean#L113-L158 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
private lemma lipschitz_measure_Iic (E : Set ℝ) (hEc : IsCompact E) :
    LipschitzWith 1 (fun t : ℝ => (volume (E ∩ Set.Iic t)).toReal) := by
  refine LipschitzWith.of_le_add_mul 1 fun s t => ?_
  by_cases hst : s ≤ t
  · have hmono : (volume (E ∩ Set.Iic s)).toReal ≤ (volume (E ∩ Set.Iic t)).toReal :=
      ENNReal.toReal_mono
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
        (measure_mono (Set.inter_subset_inter_right E (Set.Iic_subset_Iic.mpr hst)))
    linarith [show 0 ≤ ((1 : NNReal) : ℝ) * dist s t from mul_nonneg (by positivity) dist_nonneg]
  · have hts : t ≤ s := le_of_not_ge hst
    have hsplit : E ∩ Set.Iic s = (E ∩ Set.Iic t) ∪ (E ∩ Set.Ioc t s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hxE, hxs⟩
        rcases le_or_gt x t with hxt | hxt
        · exact Or.inl ⟨hxE, hxt⟩
        · exact Or.inr ⟨hxE, hxt, hxs⟩
      · rintro (⟨hxE, hxt⟩ | ⟨hxE, _, hxs⟩)
        · exact ⟨hxE, hxt.trans hts⟩
        · exact ⟨hxE, hxs⟩
    have hdisj : Disjoint (E ∩ Set.Iic t) (E ∩ Set.Ioc t s) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact absurd hx₂.2.1 (not_lt.mpr hx₁.2)
    have hmeas₂ : MeasurableSet (E ∩ Set.Ioc t s) :=
      hEc.isClosed.measurableSet.inter measurableSet_Ioc
    have hfin₁ : volume (E ∩ Set.Iic t) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
    have hfin₂ : volume (E ∩ Set.Ioc t s) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
    have hmeas_add : volume (E ∩ Set.Iic s) = volume (E ∩ Set.Iic t) + volume (E ∩ Set.Ioc t s) := by
      rw [hsplit, measure_union hdisj hmeas₂]
    have hreal_add : (volume (E ∩ Set.Iic s)).toReal =
        (volume (E ∩ Set.Iic t)).toReal + (volume (E ∩ Set.Ioc t s)).toReal := by
      rw [hmeas_add, ENNReal.toReal_add hfin₁ hfin₂]
    have hle : (volume (E ∩ Set.Ioc t s)).toReal ≤ s - t := by
      calc
        (volume (E ∩ Set.Ioc t s)).toReal ≤ (volume (Set.Ioc t s)).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            (measure_mono Set.inter_subset_right)
        _ = s - t := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hts)]
    have hdist : dist s t = s - t := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    rw [hreal_add, hdist, NNReal.coe_one, one_mul]
    linarith

set_option maxHeartbeats 2000000 in
theorem length_coverage {E : Set ℝ} (he : IsCompact E) (hne : E.Nonempty) :
    Icc 0 (volume.real E) ⊆ (fun t => volume.real (E ∩ Iic t)) '' E := by
  let f : ℝ → ℝ := fun t => volume.real (E ∩ Iic t)
  have hf : Continuous f := (lipschitz_measure_Iic E he).continuous
  obtain ⟨a,ha,hlo⟩ := he.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hhi⟩ := he.exists_isMaxOn hne continuous_id.continuousOn
  have hab : a ≤ b := hlo hb
  have hfa : f a = 0 := by
    have heq : E ∩ Iic a = {a} := by
      ext x
      exact ⟨fun h => le_antisymm h.2 (hlo h.1), fun h => by
        rw [mem_singleton_iff.mp h]; exact ⟨ha,mem_Iic.mpr le_rfl⟩⟩
    simp [f,heq,Measure.real]
  have hfb : f b = volume.real E := by
    exact congrArg volume.real (inter_eq_left.mpr fun _ h => hhi h)
  intro r hr
  rw [← hfa,← hfb] at hr
  obtain ⟨t,ht,hft⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hf.continuousOn hr
  obtain ⟨x,hx,hm⟩ := (he.inter_right isClosed_Iic).exists_isMaxOn
    (show (E ∩ Iic t).Nonempty from ⟨a,ha,ht.1⟩) continuous_id.continuousOn
  have heq : E ∩ Iic x = E ∩ Iic t :=
    Subset.antisymm (inter_subset_inter_right E (Iic_subset_Iic.mpr hx.2))
      fun _ h => ⟨h.1,hm h⟩
  exact ⟨x,hx.1,(congrArg volume.real heq).trans hft⟩

set_option maxHeartbeats 2000000 in
theorem projection_length {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert K μ U M) (hk : IsCompact K) (hne : K.Nonempty) :
    volume.real (Complex.re '' K) ≤ 4 * cap K := by
  let E := Complex.re '' K
  have he := hk.image Complex.continuous_re
  by_cases h : 0 < volume.real E
  · let f : ℝ → ℝ := fun x => volume.real (E ∩ Iic x)
    have hf : LipschitzWith 1 f := lipschitz_measure_Iic E he
    refine c.contraction h (hf.continuous.comp Complex.continuous_re)
      (fun _ _ => measureReal_nonneg) ?_ ?_
    · intro y _ w _
      have hd := hf.dist_le_mul w.re y.re
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hd
      apply hd.trans
      rw [abs_sub_comm,← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    · rw [image_comp]
      exact length_coverage he (hne.image _)
  · exact (le_of_not_gt h).trans (mul_pos (by norm_num) (cap_pos K)).le

end ECover
end

end

section

/- The dichotomy on the horizontal axis, including the singleton family. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover
variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}

-- Adapted to connected projections.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-390499.lean#L147-L152 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem axis_interval (h : Piece K) (hr : ∀ z ∈ K, z.im = 0) :
    ∃ a b, a < b ∧ Complex.re '' K = Icc a b := by
  have hc := h.1.image Complex.continuous_re
  have hn := h.2.1.nonempty.image Complex.re
  obtain ⟨a,ha⟩ := hc.exists_isLeast hn
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hn
  have hin : Complex.re '' K ⊆ Icc a b := fun _ hx => ⟨ha.2 hx,hb.2 hx⟩
  refine ⟨a,b,lt_of_le_of_ne (ha.2 hb.1) ?_,Subset.antisymm hin ?_⟩
  · rintro rfl
    have he : ∀ x ∈ K, x.re = a := fun x hx =>
      le_antisymm (hb.2 (mem_image_of_mem _ hx)) (ha.2 (mem_image_of_mem _ hx))
    obtain ⟨x,hx,y,hy,hxy⟩ := h.2.2
    exact hxy (Complex.ext ((he x hx).trans (he y hy).symm)
      ((hr x hx).trans (hr y hy).symm))
  · obtain ⟨x,hx,rfl⟩ := ha.1
    obtain ⟨y,hy,rfl⟩ := hb.1
    exact h.2.1.isPreconnected.intermediate_value hx hy Complex.continuous_re.continuousOn

set_option maxHeartbeats 2000000 in
theorem axis_length (h : Piece K) (hr : ∀ z ∈ K, z.im = 0) :
    4 * cap K ≤ volume.real (Complex.re '' K) := by
  obtain ⟨a,b,hab,he⟩ := axis_interval h hr
  obtain ⟨ν,V,d⟩ := h.family.cert existence_proof
  rw [he,volume_real_Icc_of_le hab.le]
  have hup := axis_cap d hab hr (fun _ hz => he ▸ mem_image_of_mem _ hz)
  linarith

set_option maxHeartbeats 2000000 in
theorem axis_center (c : Cert K μ U M) (h : Piece K) (hr : ∀ z ∈ K, z.im = 0)
    (hz : (0 : ℂ) ∈ K) : (cen μ).re ≤ 2 * cap K := by
  obtain ⟨a,b,hab,he⟩ := axis_interval h hr
  let m : ℂ := ((a+b:ℝ):ℂ)
  let g := motion (-1) m
  have hm : ∀ z ∈ K, g z ∈ K := by
    intro z hzk
    have hi : z.re ∈ Icc a b := he ▸ mem_image_of_mem _ hzk
    have hgi : (g z).re ∈ Complex.re '' K := by
      rw [he,mem_Icc]
      simp [g,m,motion]
      constructor <;> linarith [hi.1,hi.2]
    obtain ⟨w,hw,hwe⟩ := hgi
    have heq : w = g z := Complex.ext hwe (by simp [g,m,motion,hr w hw,hr z hzk])
    exact heq ▸ hw
  have hg : g '' K = K := by
    apply Subset.antisymm (image_subset_iff.mpr hm)
    exact fun z hzk => ⟨g z,hm z hzk,by unfold g motion; ring⟩
  have d := c.move h.1 (show ‖(-1:ℂ)‖ = 1 by simp) m
  change motion (-1) m '' K = K at hg
  rw [hg] at d
  have hce := moment _ _ _ _ c.toRegular d.toRegular
    (Eventually.of_forall (congrFun (c.unique_pot d h.1)))
  rw [cen_motion c.toRegular] at hce
  have hce' := congrArg Complex.re hce
  simp [m,motion] at hce'
  have ha : (0:ℂ).re ∈ Icc a b := he ▸ mem_image_of_mem _ hz
  have hi := projection_length c h.1 h.2.1.nonempty
  rw [he,volume_real_Icc_of_le hab.le] at hi
  rw [Complex.zero_re] at ha
  linarith [ha.1]

set_option maxHeartbeats 2000000 in
theorem horizontal : Horizontal := by
  classical
  intro ι fi ne A μ U hA hap hz c hr hd
  rcases subsingleton_or_nontrivial ι with hsub|hnt
  · obtain ⟨i⟩ := ne
    have h : Piece (⋃ j, A j) := by rw [union_single_of_subsingleton A i]; exact hA i
    exact (not_lt.mpr (axis_center c h hr hz) hd).elim
  let E := fun i => Complex.re '' A i
  have hr' (i : ι) (z : ℂ) (hz' : z ∈ A i) : z.im = 0 := hr z (subset_iUnion A i hz')
  have hc (i : ι) : IsCompact (E i) := (hA i).1.image Complex.continuous_re
  have hp (i j : ι) (hij : i ≠ j) : Disjoint (E i) (E j) := by
    rw [disjoint_left]
    rintro _ ⟨z,hz',rfl⟩ ⟨w,hw,hwe⟩
    have he : w = z := Complex.ext hwe ((hr' j w hw).trans (hr' i z hz').symm)
    exact disjoint_left.mp (hap i j hij) hz' (he ▸ hw)
  refine ⟨ι,fi,fun i => {i},fun i => ⟨singleton_nonempty _,exists_ne i⟩,
    fun i => ⟨i,rfl⟩,?_⟩
  have hlen := projection_length c (family_union hA).compact ⟨0,hz⟩
  rw [image_iUnion, measureReal_iUnion_fintype (f := E) (fun i j => hp i j)
    (fun i => (hc i).measurableSet) (fun i => (hc i).measure_lt_top.ne)] at hlen
  have hsum : 4 * (∑ i, cap (Block A {i})) ≤ ∑ i, volume.real (E i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [block_single]
    exact axis_length (hA i) (hr' i)
  exact le_of_mul_le_mul_left (hsum.trans hlen) (by norm_num)

set_option maxHeartbeats 2000000 in
theorem reduction_one (imp : Improvement) : Goal :=
  reduction horizontal imp

end ECover
end

end

section

/- An invertible vertical compression and its logarithmic first variation. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def press (t : ℝ) (z : ℂ) : ℂ := z - ((t*z.im:ℝ):ℂ) * Complex.I
def slopeY (z : ℂ) : ℝ := z.im^2 / ‖z‖^2
def loss (t : ℝ) (z : ℂ) := log ‖press t z‖ - log ‖z‖

set_option maxHeartbeats 2000000 in
theorem press_zero (t : ℝ) : press t 0 = 0 := by simp [press]
set_option maxHeartbeats 2000000 in
theorem press_re (t : ℝ) (z : ℂ) : (press t z).re = z.re := by simp [press]
set_option maxHeartbeats 2000000 in
theorem press_im (t : ℝ) (z : ℂ) : (press t z).im = (1-t)*z.im := by
  simp [press]; ring

set_option maxHeartbeats 2000000 in
theorem cont_press (t : ℝ) : Continuous (press t) := by unfold press; fun_prop
set_option maxHeartbeats 2000000 in
theorem press_sub (t : ℝ) (z w : ℂ) : press t z - press t w = press t (z-w) := by
  simp only [press,Complex.sub_im,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

variable {t : ℝ}

set_option maxHeartbeats 2000000 in
theorem press_onto (ht : t ≤ 1/2) : Function.Surjective (press t) := by
  have hn : 1-t ≠ 0 := by linarith
  intro z
  refine ⟨⟨z.re,z.im/(1-t)⟩,Complex.ext (press_re _ _) ?_⟩
  rw [press_im]
  exact mul_div_cancel₀ _ hn

set_option maxHeartbeats 2000000 in
theorem press_inj (ht : t ≤ 1/2) : Function.Injective (press t) := by
  have hn : 1-t ≠ 0 := by linarith
  intro z w h
  exact Complex.ext (by simpa [press_re] using congrArg Complex.re h)
    (mul_left_cancel₀ hn (by simpa [press_im] using congrArg Complex.im h))

set_option maxHeartbeats 2000000 in
theorem press_move (h0 : 0 ≤ t) (z : ℂ) : ‖press t z - z‖ ≤ t * ‖z‖ := by
  simpa [press,norm_mul,abs_of_nonneg h0] using
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) h0)

set_option maxHeartbeats 2000000 in
theorem press_lo (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) : ‖z‖ ≤ 2*‖press t z‖ := by
  have hx := norm_le_norm_sub_add z (press t z)
  rw [norm_sub_rev] at hx
  nlinarith [press_move h0 z,norm_nonneg z]

set_option maxHeartbeats 2000000 in
theorem press_hi (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) : ‖press t z‖ ≤ ‖z‖ := by
  have h : (1-t)^2 ≤ 1 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply,press_re,press_im]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg z.im)]

set_option maxHeartbeats 2000000 in
theorem slopeY_mem (z : ℂ) : slopeY z ∈ Icc (0:ℝ) 1 := by
  unfold slopeY
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [← sq_abs z.im]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _

set_option maxHeartbeats 2000000 in
theorem loss_error (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    |loss t z + t * slopeY z| ≤ t^2 := by
  by_cases hz : z = 0
  · simp [hz,loss,press_zero,slopeY,sq_nonneg]
  let w := -(((t*z.im : ℝ):ℂ) * Complex.I / z)
  have hw : ‖w‖ ≤ t := by
    simp only [w,norm_neg,norm_div,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_eq_abs,abs_of_nonneg h0]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) h0)
  have h1 : 1+w = press t z / z := by rw [press,sub_div,div_self hz]; rfl
  have h2 : w.re = -(t * slopeY z) := by
    simp [w,Complex.div_re,Complex.normSq_eq_norm_sq,slopeY]
    ring
  have h3 := log_error (hw.trans ht)
  have hne : press t z ≠ 0 := by rw [← press_zero t]; exact (press_inj ht).ne hz
  rw [h1,h2,norm_div,log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hz),
    sub_neg_eq_add] at h3
  exact h3.trans (pow_le_pow_left₀ (norm_nonneg w) hw _)

set_option maxHeartbeats 2000000 in
theorem loss_bound (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    |loss t z| ≤ 2*t := by
  obtain ⟨hl,hu⟩ := abs_le.mp (loss_error h0 ht z)
  obtain ⟨ha,hb⟩ := slopeY_mem z
  rw [abs_le]
  constructor <;> nlinarith

end ECover
end

end

section

/- Sandwich the compressed potential between two truncations of the original. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover
variable {μ : Measure ℂ} {U : ℂ → ℝ} {h t : ℝ}

set_option maxHeartbeats 2000000 in
theorem press_cut (h0 : 0 ≤ t) (ht : t ≤ 1/2) (hh : 0 < h) (z : ℂ) :
    cut h z + loss t z ≤ cut h (press t z) ∧
    cut h (press t z) ≤ cut (2*h) z + loss t z := by
  by_cases hz : z = 0
  · have hle := cut_mono hh (show h ≤ 2*h by linarith) 0
    simpa [hz,loss,press_zero] using hle
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu := press_hi h0 ht z
  have hl := press_lo h0 ht z
  have hp' : 0 < ‖press t z‖ := by linarith
  unfold cut loss
  constructor
  · rcases le_total h ‖z‖ with hx|hx
    · rw [max_eq_right hx]
      linarith [log_le_log hp' (le_max_right h ‖press t z‖)]
    · rw [max_eq_left hx,max_eq_left (hu.trans hx)]
      linarith [log_le_log hp' hu]
  · rcases le_total h ‖press t z‖ with hx|hx
    · rw [max_eq_right hx]
      linarith [log_le_log hp (le_max_right (2*h) ‖z‖)]
    · rw [max_eq_left hx]
      have he := log_le_log hp hl
      have he' := log_le_log (show 0 < 2*h by positivity) (le_max_left (2*h) ‖z‖)
      rw [log_mul (by norm_num) hp'.ne'] at he
      rw [log_mul (by norm_num) hh.ne'] at he'
      linarith

set_option maxHeartbeats 2000000 in
theorem int_loss [IsFiniteMeasure μ] (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    Integrable (fun w => loss t (z-w)) μ := by
  have hm : Measurable (loss t) :=
    (cont_press t).norm.measurable.log.sub continuous_norm.measurable.log
  refine Integrable.of_bound (hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    (2*t) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact loss_bound h0 ht _

set_option maxHeartbeats 2000000 in
theorem press_pot_bounds (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) (hh : 0 < h)
    (z : ℂ) :
    pot h μ z + (∫ w, loss t (z-w) ∂μ) ≤ pot h (μ.map (press t)) (press t z) ∧
    pot h (μ.map (press t)) (press t z) ≤ pot (2*h) μ z + (∫ w, loss t (z-w) ∂μ) := by
  let := r.prob
  rw [pot_map (cont_press t) hh]
  have hi : Integrable (fun w => cut h (press t z - press t w)) μ :=
    int_cont r.bounded ((continuous_cut hh).comp (continuous_const.sub (cont_press t)))
  have hj := int_loss (μ := μ) h0 ht z
  have hk := int_cut r.bounded hh z
  have hl := int_cut r.bounded (show 0 < 2*h by positivity) z
  unfold pot
  rw [← integral_add hk hj, ← integral_add hl hj]
  constructor
  · refine integral_mono (hk.add hj) hi fun w => ?_
    dsimp
    rw [press_sub]
    exact (press_cut h0 ht hh (z-w)).1
  · refine integral_mono hi (hl.add hj) fun w => ?_
    dsimp
    rw [press_sub]
    exact (press_cut h0 ht hh (z-w)).2

set_option maxHeartbeats 2000000 in
theorem press_regular (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    ∃ S, Regular (μ.map (press t)) S ∧
      ∀ z, S (press t z) = U z + ∫ w, loss t (z-w) ∂μ := by
  let := r.prob
  let := r.na
  let : IsProbabilityMeasure (μ.map (press t)) := inferInstance
  let f := Function.surjInv (press_onto ht)
  let S := fun x => U (f x) + ∫ w, loss t (f x - w) ∂μ
  have he (z : ℂ) : S (press t z) = U z + ∫ w, loss t (z-w) ∂μ := by
    have hh : f (press t z) = z := press_inj ht (Function.surjInv_eq (press_onto ht) _)
    simp only [S,hh]
  have hb : ∃ R : ℝ, ∀ᵐ w ∂μ.map (press t), ‖w‖ ≤ R := by
    obtain ⟨R,hR⟩ := r.bounded
    refine ⟨R,(ae_map_iff (cont_press t).measurable.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet).mpr ?_⟩
    exact hR.mono fun w hw => (press_hi h0 ht w).trans hw
  have hlim : TendstoUniformly (fun h => pot h (μ.map (press t))) S (𝓝[>] 0) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hmul : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have he' := (tendsto_nhdsWithin_of_tendsto_nhds
          (a := (0:ℝ)) (s := Ioi (0:ℝ)) (f := fun h : ℝ => h) tendsto_id).const_mul (2:ℝ)
        simpa using he'
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact show 0 < 2*h from mul_pos two_pos (mem_Ioi.mp hh)
    filter_upwards [self_mem_nhdsWithin,
      hmul.eventually (Metric.tendstoUniformly_iff.mp r.lim ε hε)] with h hh hsmall
    intro x
    obtain ⟨z,rfl⟩ := press_onto ht x
    have hdist := hsmall z
    obtain ⟨hl,hu⟩ := press_pot_bounds r h0 ht hh z
    rw [Real.dist_eq,abs_lt] at hdist
    rw [he,Real.dist_eq,abs_lt]
    constructor <;> linarith [r.le_pot hh z]
  have hcont := hlim.continuous ((show ∀ᶠ h in 𝓝[>] (0 : ℝ),
    Continuous (pot h (μ.map (press t))) from by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact continuous_pot hb hh).frequently)
  exact ⟨S,⟨inferInstance,hb,hlim,hcont,null_map (cont_press t) (press_inj ht)⟩,he⟩

end ECover
end

end

section

/- The continuous first variation for a law without atoms. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def avgY (μ : Measure ℂ) (z : ℂ) := ∫ w, slopeY (z-w) ∂μ

set_option maxHeartbeats 2000000 in
theorem slopeY_symm (z w : ℂ) : slopeY (z-w) = slopeY (w-z) := by
  rw [← neg_sub w z]
  simp only [slopeY, Complex.neg_im, neg_sq, norm_neg]

set_option maxHeartbeats 2000000 in
theorem slopeY_norm (z : ℂ) : ‖slopeY z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (slopeY_mem z).1]
  exact (slopeY_mem z).2

set_option maxHeartbeats 2000000 in
theorem meas_slopeY : Measurable slopeY := by unfold slopeY; fun_prop

set_option maxHeartbeats 2000000 in
theorem int_slopeY (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) :
    Integrable (fun w => slopeY (z-w)) μ :=
  Integrable.of_bound (meas_slopeY.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    1 (ae_of_all _ fun _ => slopeY_norm _)

set_option maxHeartbeats 2000000 in
theorem avgY_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ avgY μ z :=
  integral_nonneg fun _ => (slopeY_mem _).1

set_option maxHeartbeats 2000000 in
theorem slopeY_cont_at {z w : ℂ} (hne : w ≠ z) :
    ContinuousAt (fun x => slopeY (x-w)) z := by
  unfold slopeY
  exact ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).pow 2).continuousAt.div
    ((continuous_id.sub continuous_const).norm.pow 2).continuousAt
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)))

set_option maxHeartbeats 2000000 in
theorem cont_avgY (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (avgY μ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold avgY
  exact continuousAt_of_dominated (bound := fun _ => (1:ℝ))
    (Eventually.of_forall fun x => (int_slopeY μ x).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => slopeY_norm _) (integrable_const _)
    ((μ.ae_ne z).mono fun _ h => slopeY_cont_at h)

end ECover
end

end

section

/- Uniform variation of logarithmic potentials and preservation of one centroid coordinate. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ : Measure ℂ} {U S : ℂ → ℝ} {t : ℝ}

structure Pressed (μ : Measure ℂ) (U : ℂ → ℝ) (t : ℝ) (S : ℂ → ℝ) : Prop where
  reg : Regular (μ.map (press t)) S
  bound : ∀ z, |S (press t z) - U z| ≤ 2*t
  taylor : ∀ z, |S (press t z) - U z + t * avgY μ z| ≤ t^2

set_option maxHeartbeats 2000000 in
theorem Regular.pressed (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    ∃ S, Pressed μ U t S := by
  let := r.prob
  obtain ⟨S,hs,he⟩ := press_regular r h0 ht
  refine ⟨S,hs,?_,?_⟩
  · intro z
    rw [he,add_sub_cancel_left]
    have hb : ∀ᵐ w ∂μ, ‖loss t (z-w)‖ ≤ 2*t :=
      ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact loss_bound h0 ht _
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  · intro z
    have hb : ∀ᵐ w ∂μ, ‖loss t (z-w) + t * slopeY (z-w)‖ ≤ t^2 :=
      ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact loss_error h0 ht _
    have hi := norm_integral_le_of_norm_le_const hb
    rw [integral_add (int_loss h0 ht z) ((int_slopeY μ z).const_mul t),
      integral_const_mul] at hi
    rw [he,add_sub_cancel_left]
    simpa [Real.norm_eq_abs,avgY] using hi

set_option maxHeartbeats 2000000 in
theorem cen_press (r : Regular μ U) (t : ℝ) : (cen (μ.map (press t))).re = (cen μ).re := by
  let := r.prob
  have hi : Integrable (fun z : ℂ => z) μ := int_cont r.bounded continuous_id
  have hj := int_cont (μ := μ) r.bounded (cont_press t)
  rw [cen,cen,integral_map (cont_press t).measurable.aemeasurable
    (by fun_prop)]
  exact (integral_re hj).symm.trans
    ((integral_congr_ae (ae_of_all μ (press_re t))).trans (integral_re hi))

end ECover
end

end

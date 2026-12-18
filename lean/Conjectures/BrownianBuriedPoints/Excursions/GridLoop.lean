import Conjectures.BrownianBuriedPoints.Excursions.GridParity

namespace Conjectures.BrownianBuriedPoints.ExcursionsGridLoop

noncomputable section

open Set Topology Conjectures.BrownianBuriedPoints.ExcursionsGridParity

def IsCorridorCurve (γ : ℝ → ℂ) (T : ℝ) : Prop :=
  ∃ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ,
    0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧ t₄ ≤ t₅ ∧ t₅ ≤ t₆ ∧ t₆ ≤ T ∧
    (γ t₁).re > -3 ∧ (γ t₂).re < -7 ∧
    (∀ t ∈ Set.Icc t₁ t₂, -10 < (γ t).re ∧ (γ t).re < -1 ∧ |(γ t).im| < 1) ∧
    (∀ t ∈ Set.Icc t₂ t₃, ((γ t).re < -1 ∨ (γ t).im < -6) ∧
      1 < max |(γ t).re| |(γ t).im| ∧ max |(γ t).re| |(γ t).im| < 10) ∧
    (γ t₃).re > 7 ∧ (γ t₃).im < -6 ∧
    (∀ t ∈ Set.Icc t₃ t₄, 6 < (γ t).re ∧ (γ t).re < 10 ∧ |(γ t).im| < 10) ∧
    (γ t₄).im > 6 ∧
    (∀ t ∈ Set.Icc t₄ t₅, 6 < (γ t).im ∧ (γ t).im < 10 ∧ |(γ t).re| < 10) ∧
    -6 < (γ t₅).re ∧ (γ t₅).re < -4 ∧
    (∀ t ∈ Set.Icc t₅ t₆, -6 < (γ t).re ∧ (γ t).re < -4 ∧ -4 < (γ t).im ∧ (γ t).im < 10) ∧
    (γ t₆).im < -2

private lemma exists_path_avoiding_compact {S Γ : Set ℂ} (hS : IsCompact S)
    (hΓ : IsConnected Γ) (hdisj : Disjoint Γ S) {a b : ℂ} (ha : a ∈ Γ) (hb : b ∈ Γ) :
    ∃ (α : Path a b) (δ₀ M_α : ℝ), 0 < δ₀ ∧ 0 < M_α ∧
      (∀ s : unitInterval, ∀ z ∈ S, δ₀ ≤ dist (α s) z) ∧
      (∀ s : unitInterval, ‖α s‖ ≤ M_α) := by
  classical
  have hO_open : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  set W := connectedComponentIn Sᶜ a
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]; intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO_open w (connectedComponentIn_subset _ _ hw)
    refine ⟨r, hr, ?_⟩
    dsimp only [W]; rw [connectedComponentIn_eq hw]
    exact ((convex_ball w r).isConnected ⟨w, Metric.mem_ball_self hr⟩).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hr) hball
  have haS : a ∈ Sᶜ := Set.disjoint_left.mp hdisj ha
  have hW_conn : IsConnected W := isConnected_connectedComponentIn_iff.mpr haS
  have hbW : b ∈ W := hΓ.isPreconnected.subset_connectedComponentIn ha hdisj.subset_compl_right hb
  have hjoined : JoinedIn W a b := by
    let U := {z ∈ W | JoinedIn W a z}
    have hU_open : IsOpen U := by
      rw [Metric.isOpen_iff]; intro z ⟨hzW, haz⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open z hzW
      refine ⟨r, hr, fun w hw => ⟨hball hw, haz.trans
        ((((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn
          z (Metric.mem_ball_self hr) w hw).mono hball)⟩⟩
    have hV_open : IsOpen (W \ U) := by
      rw [Metric.isOpen_iff]; intro z ⟨hzW, hzU⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open z hzW
      refine ⟨r, hr, fun w hw => ⟨hball hw, fun ⟨_, haw⟩ => hzU ⟨hzW, haw.trans
        ((((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn
          w hw z (Metric.mem_ball_self hr)).mono hball)⟩⟩⟩
    by_contra hnot
    have hmem := hW_conn.isPreconnected U (W \ U) hU_open hV_open
      (fun z hz => by by_cases h : z ∈ U <;> simp [h, hz])
      ⟨a, mem_connectedComponentIn haS, mem_connectedComponentIn haS, JoinedIn.refl (mem_connectedComponentIn haS)⟩
      ⟨b, hbW, hbW, fun h => hnot h.2⟩
    rcases hmem with ⟨w, _, hw1, hw2⟩; exact hw2.2 hw1
  obtain ⟨α, hαW⟩ := hjoined
  have hα_comp : IsCompact (α '' Set.univ) := isCompact_univ.image α.continuous
  have hα_sub : α '' Set.univ ⊆ Sᶜ := by
    rintro _ ⟨s, _, rfl⟩; exact connectedComponentIn_subset _ _ (hαW s)
  have hex : ∀ p ∈ α '' Set.univ, ∃ r > 0, Metric.ball p r ⊆ Sᶜ := fun p hp =>
    Metric.isOpen_iff.mp hO_open p (hα_sub hp)
  choose rad hrad_pos hrad_sub using hex
  have hcov : α '' Set.univ ⊆ ⋃ p ∈ α '' Set.univ,
      Metric.ball p (if hp : p ∈ α '' Set.univ then rad p hp / 2 else 1) :=
    fun p hp => Set.mem_biUnion hp (by rw [dite_eq_left hp]; exact Metric.mem_ball_self (half_pos (hrad_pos p hp)))
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hα_comp.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have := hF_cov ⟨0, trivial, α.source⟩; simp [h] at this
  let radF : ℂ → ℝ := fun p => if hp : p ∈ α '' Set.univ then rad p hp / 2 else 1
  obtain ⟨p₀, hp₀F, hp₀_min⟩ := hF_fin.toFinset.exists_min_image radF (hF_fin.toFinset_nonempty.mpr hF_ne)
  have hδ₀ : 0 < radF p₀ := by
    dsimp only [radF]; rw [dite_eq_left (hF_sub (hF_fin.mem_toFinset.mp hp₀F))]
    exact half_pos (hrad_pos p₀ _)
  obtain ⟨C, hC⟩ := hα_comp.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨α, radF p₀, max 1 C, hδ₀, by positivity, ?_, fun s => ?_⟩
  · intro s z hzS
    by_contra hlt; push Not at hlt
    have hs_cov := hF_cov ⟨s, trivial, rfl⟩
    simp only [Set.mem_iUnion] at hs_cov
    rcases hs_cov with ⟨p, hpF, hsp⟩
    have hp_im := hF_sub hpF
    rw [dite_eq_left hp_im] at hsp
    have hmin : radF p₀ ≤ rad p hp_im / 2 := by
      have := hp₀_min p (hF_fin.mem_toFinset.mpr hpF); dsimp only [radF] at this; rwa [dite_eq_left hp_im] at this
    have hz_ball : z ∈ Metric.ball p (rad p hp_im) := by
      rw [Metric.mem_ball] at hsp ⊢
      have htri : dist z p ≤ dist z (α s) + dist (α s) p := dist_triangle _ _ _
      rw [dist_comm z (α s)] at htri; linarith
    exact hrad_sub p hp_im hz_ball hzS
  · have := hC ⟨s, trivial, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_right _ _)

private lemma corridor_margins {γ : ℝ → ℂ} (hγ : Continuous γ) {t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄) (ht45 : t₄ ≤ t₅) (ht56 : t₅ ≤ t₆)
    (h1a : (γ t₁).re > -3) (h1b : (γ t₂).re < -7)
    (hleg1 : ∀ t ∈ Set.Icc t₁ t₂, -10 < (γ t).re ∧ (γ t).re < -1 ∧ |(γ t).im| < 1)
    (hleg2 : ∀ t ∈ Set.Icc t₂ t₃, ((γ t).re < -1 ∨ (γ t).im < -6) ∧
      1 < max |(γ t).re| |(γ t).im| ∧ max |(γ t).re| |(γ t).im| < 10)
    (_h3a : (γ t₃).re > 7) (h3b : (γ t₃).im < -6)
    (hleg3 : ∀ t ∈ Set.Icc t₃ t₄, 6 < (γ t).re ∧ (γ t).re < 10 ∧ |(γ t).im| < 10)
    (h4a : (γ t₄).im > 6)
    (hleg4 : ∀ t ∈ Set.Icc t₄ t₅, 6 < (γ t).im ∧ (γ t).im < 10 ∧ |(γ t).re| < 10)
    (_h5a : -6 < (γ t₅).re) (_h5b : (γ t₅).re < -4)
    (hleg5 : ∀ t ∈ Set.Icc t₅ t₆, -6 < (γ t).re ∧ (γ t).re < -4 ∧ -4 < (γ t).im ∧ (γ t).im < 10)
    (h6a : (γ t₆).im < -2) :
    ∃ η > 0,
      (∀ t ∈ Set.Icc t₁ t₂, -10 + η ≤ (γ t).re ∧ (γ t).re ≤ -1 - η ∧ |(γ t).im| ≤ 1 - η) ∧
      (∀ t ∈ Set.Icc t₂ t₃, ((γ t).re ≤ -1 - η ∨ (γ t).im ≤ -6 - η) ∧
        max |(γ t).re| |(γ t).im| ≤ 10 - η) ∧
      (∀ t ∈ Set.Icc t₃ t₄, 6 + η ≤ (γ t).re ∧ (γ t).re ≤ 10 - η ∧ |(γ t).im| ≤ 10 - η) ∧
      (∀ t ∈ Set.Icc t₄ t₅, 6 + η ≤ (γ t).im ∧ (γ t).im ≤ 10 - η ∧ |(γ t).re| ≤ 10 - η) ∧
      (∀ t ∈ Set.Icc t₅ t₆, -6 + η ≤ (γ t).re ∧ (γ t).re ≤ -4 - η ∧ -4 + η ≤ (γ t).im ∧ (γ t).im ≤ 10 - η) ∧
      -3 + η ≤ (γ t₁).re ∧ (γ t₂).re ≤ -7 - η ∧ (γ t₃).im ≤ -6 - η ∧
      6 + η ≤ (γ t₄).im ∧ (γ t₆).im ≤ -2 - η := by
  have hcomp_min : ∀ {u v : ℝ} (huv : u ≤ v) (f : ℝ → ℝ), Continuous f → (∀ t ∈ Set.Icc u v, 0 < f t) →
      ∃ c > 0, ∀ t ∈ Set.Icc u v, c ≤ f t := by
    intro u v huv f hf hpos
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, le_rfl, huv⟩ hf.continuousOn
    exact ⟨f t₀, hpos t₀ ht₀, fun t ht => hmin ht⟩
  obtain ⟨c1, hc1, h1⟩ := hcomp_min ht12 (fun t => min (min ((γ t).re + 10) (-1 - (γ t).re)) (1 - |(γ t).im|))
    (by fun_prop) (fun t ht => by have := hleg1 t ht; simp only [lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
  obtain ⟨c2, hc2, h2⟩ := hcomp_min ht23
    (fun t => min (max (-1 - (γ t).re) (-6 - (γ t).im)) (10 - max |(γ t).re| |(γ t).im|))
    (by fun_prop) (fun t ht => by
      have := hleg2 t ht; simp only [lt_min_iff, lt_max_iff]
      refine ⟨?_, by linarith⟩
      rcases this.1 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
  obtain ⟨c3, hc3, h3⟩ := hcomp_min ht34 (fun t => min (min ((γ t).re - 6) (10 - (γ t).re)) (10 - |(γ t).im|))
    (by fun_prop) (fun t ht => by have := hleg3 t ht; simp only [lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
  obtain ⟨c4, hc4, h4⟩ := hcomp_min ht45 (fun t => min (min ((γ t).im - 6) (10 - (γ t).im)) (10 - |(γ t).re|))
    (by fun_prop) (fun t ht => by have := hleg4 t ht; simp only [lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
  obtain ⟨c5, hc5, h5⟩ := hcomp_min ht56
    (fun t => min (min ((γ t).re + 6) (-4 - (γ t).re)) (min ((γ t).im + 4) (10 - (γ t).im)))
    (by fun_prop) (fun t ht => by have := hleg5 t ht; simp only [lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  set c_ends := min (min ((γ t₁).re + 3) (-7 - (γ t₂).re))
    (min (-6 - (γ t₃).im) (min ((γ t₄).im - 6) (-2 - (γ t₆).im)))
  have hc_ends : 0 < c_ends := by
    dsimp only [c_ends]; simp only [lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ⟨by linarith, by linarith⟩⟩⟩
  set η := min (min c1 c2) (min (min c3 c4) (min c5 c_ends))
  have hη_pos : 0 < η := by
    dsimp only [η]; simp only [lt_min_iff]; exact ⟨⟨hc1, hc2⟩, ⟨⟨hc3, hc4⟩, ⟨hc5, hc_ends⟩⟩⟩
  have hle1 : η ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hle2 : η ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hle3 : η ≤ c3 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle4 : η ≤ c4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle5 : η ≤ c5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleE : η ≤ c_ends := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; have := h1 t ht; simp only [le_min_iff] at this; exact ⟨by linarith, by linarith, by linarith⟩
  · intro t ht; have := h2 t ht; simp only [le_min_iff, le_max_iff] at this
    refine ⟨?_, by linarith⟩
    rcases this.1 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  · intro t ht; have := h3 t ht; simp only [le_min_iff] at this; exact ⟨by linarith, by linarith, by linarith⟩
  · intro t ht; have := h4 t ht; simp only [le_min_iff] at this; exact ⟨by linarith, by linarith, by linarith⟩
  · intro t ht; have := h5 t ht; simp only [le_min_iff] at this; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  all_goals (dsimp only [c_ends] at hleE; simp only [le_min_iff] at hleE; linarith)

private lemma seg_subset_ball4 (e : ℤ × ℤ) (w : ℂ) (hd : dist (gridPt e) w < 3) :
    hSeg e ⊆ Metric.ball w 4 ∧ vSeg e ⊆ Metric.ball w 4 := by
  constructor
  · intro z hz; rw [Metric.mem_ball]
    have hze : dist z (gridPt e) ≤ 1 := by
      rw [dist_eq_norm]
      have hre : |(z - gridPt e).re| ≤ 1 := by
        simp only [Complex.sub_re, gridPt, Complex.add_re, Complex.intCast_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [abs_le]; exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
      have him : (z - gridPt e).im = 0 := by
        simp only [Complex.sub_im, gridPt, Complex.add_im, Complex.intCast_im, Complex.mul_im,
          Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        linarith [hz.2.2]
      have hsq : ‖z - gridPt e‖ ^ 2 ≤ 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; nlinarith only [abs_le.mp hre]
      nlinarith only [hsq, norm_nonneg (z - gridPt e)]
    exact (dist_triangle z (gridPt e) w).trans_lt (by linarith)
  · intro z hz; rw [Metric.mem_ball]
    have hze : dist z (gridPt e) ≤ 1 := by
      rw [dist_eq_norm]
      have hre : (z - gridPt e).re = 0 := by
        simp only [Complex.sub_re, gridPt, Complex.add_re, Complex.intCast_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero]
        linarith [hz.1]
      have him : |(z - gridPt e).im| ≤ 1 := by
        simp only [Complex.sub_im, gridPt, Complex.add_im, Complex.intCast_im, Complex.mul_im,
          Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [abs_le]; exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hsq : ‖z - gridPt e‖ ^ 2 ≤ 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre]; nlinarith only [abs_le.mp him]
      nlinarith only [hsq, norm_nonneg (z - gridPt e)]
    exact (dist_triangle z (gridPt e) w).trans_lt (by linarith)

/-- Main separation theorem: any continuous path satisfying `IsCorridorCurve γ T` separates `0`
from `{z | 15 ≤ ‖z‖}`. -/
lemma corridor_curve_separates {γ : ℝ → ℂ} (hγ : Continuous γ) {T : ℝ}
    (hcorr : IsCorridorCurve γ T)
    {Γ : Set ℂ} (hΓ_conn : IsConnected Γ) (h0Γ : (0 : ℂ) ∈ Γ)
    {y : ℂ} (hyΓ : y ∈ Γ) (hy_far : (15 : ℝ) ≤ ‖y‖) :
    ∃ z ∈ Γ, z ≠ 0 ∧ z ∈ γ '' Set.Icc 0 T := by
  classical
  rcases hcorr with ⟨t₁, t₂, t₃, t₄, t₅, t₆, ht01, ht12, ht23, ht34, ht45, ht56, ht6T,
    h1a, h1b, hleg1, hleg2, h3a, h3b, hleg3, h4a, hleg4, h5a, h5b, hleg5, h6a⟩
  have hγ_ne0 : ∀ t ∈ Set.Icc t₁ t₆, γ t ≠ 0 := by
    intro t ⟨ht1, ht6⟩ h0
    by_cases c1 : t ≤ t₂
    · have := (hleg1 t ⟨ht1, c1⟩).2.1; rw [h0] at this; simp at this; linarith
    · by_cases c2 : t ≤ t₃
      · have := (hleg2 t ⟨le_of_not_ge c1, c2⟩).2.1; rw [h0] at this; simp at this; linarith
      · by_cases c3 : t ≤ t₄
        · have := (hleg3 t ⟨le_of_not_ge c2, c3⟩).1; rw [h0] at this; simp at this; linarith
        · by_cases c4 : t ≤ t₅
          · have := (hleg4 t ⟨le_of_not_ge c3, c4⟩).1; rw [h0] at this; simp at this; linarith
          · have := (hleg5 t ⟨le_of_not_ge c4, ht6⟩).2.1; rw [h0] at this; simp at this; linarith
  by_contra hno
  push Not at hno
  set S := γ '' Set.Icc t₁ t₆
  have hΓ_disj : Disjoint Γ S := by
    rw [Set.disjoint_left]
    rintro z hzΓ ⟨t, ⟨ht1, ht6⟩, rfl⟩
    exact hno (γ t) hzΓ (hγ_ne0 t ⟨ht1, ht6⟩) ⟨t, ⟨ht01.trans ht1, ht6.trans ht6T⟩, rfl⟩
  obtain ⟨α, δ₀, M_α, hδ₀_pos, hM_α_pos, hδ₀, hM_α⟩ :=
    exists_path_avoiding_compact (isCompact_Icc.image hγ) hΓ_conn hΓ_disj h0Γ hyΓ
  obtain ⟨η, hη_pos, hm1, hm2, hm3, hm4, hm5, he1, he2, he3b, he4, he6⟩ :=
    corridor_margins hγ ht12 ht23 ht34 ht45 ht56 h1a h1b hleg1 hleg2 h3a h3b hleg3 h4a hleg4 h5a h5b hleg5 h6a
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (4 / min δ₀ η)
  set L : ℕ := max 10 L₀
  have hL10 : 10 ≤ L := le_max_left 10 L₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have h4_lt : 4 < (L : ℝ) * min δ₀ η := by
    have hgt : 4 / min δ₀ η < (L : ℝ) := hL₀.trans_le (by exact_mod_cast le_max_right 10 L₀)
    rwa [div_lt_iff₀ (lt_min hδ₀_pos hη_pos)] at hgt
  have h4_lt_δ : 4 < (L : ℝ) * δ₀ := by
    have := mul_le_mul_of_nonneg_left (min_le_left δ₀ η) hL_pos.le; linarith
  have h4_lt_η : 4 < (L : ℝ) * η := by
    have := mul_le_mul_of_nonneg_left (min_le_right δ₀ η) hL_pos.le; linarith
  let γL : ℝ → ℂ := fun t => (L : ℂ) * γ t
  have hγL_cont : Continuous γL := by fun_prop
  have hγL_re : ∀ t, (γL t).re = (L : ℝ) * (γ t).re := fun t => by simp [γL]
  have hγL_im : ∀ t, (γL t).im = (L : ℝ) * (γ t).im := fun t => by simp [γL]
  obtain ⟨P₁, hP₁, hP₁w, hP₁h, hP₁l, hP₁v⟩ := discretize_path_on_Icc hγL_cont ht12
  obtain ⟨P₂, hP₂, hP₂w, hP₂h, hP₂l, hP₂v⟩ := discretize_path_on_Icc hγL_cont ht23
  obtain ⟨P₃, hP₃, hP₃w, hP₃h, hP₃l, hP₃v⟩ := discretize_path_on_Icc hγL_cont ht34
  obtain ⟨P₄, hP₄, hP₄w, hP₄h, hP₄l, hP₄v⟩ := discretize_path_on_Icc hγL_cont ht45
  obtain ⟨P₅, hP₅, hP₅w, hP₅h, hP₅l, hP₅v⟩ := discretize_path_on_Icc hγL_cont ht56
  have hcoord_close : ∀ (w : ℤ × ℤ) (t : ℝ), dist (gridPt w) (γL t) < 3 →
      |(w.1 : ℝ) - (L : ℝ) * (γ t).re| < 3 ∧ |(w.2 : ℝ) - (L : ℝ) * (γ t).im| < 3 := by
    intro w t hd
    have hre : |(gridPt w - γL t).re| < 3 :=
      (show |(gridPt w - γL t).re| ≤ dist (gridPt w) (γL t) by
        simpa [dist_eq_norm] using Complex.abs_re_le_norm (gridPt w - γL t)).trans_lt hd
    have him : |(gridPt w - γL t).im| < 3 :=
      (show |(gridPt w - γL t).im| ≤ dist (gridPt w) (γL t) by
        simpa [dist_eq_norm] using Complex.abs_im_le_norm (gridPt w - γL t)).trans_lt hd
    simp only [Complex.sub_re, Complex.sub_im, gridPt, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, hγL_re, hγL_im] at hre him
    exact ⟨hre, him⟩
  have hP₁_box : ∀ w ∈ P₁, -(10 * (L : ℤ)) ≤ w.1 ∧ w.1 ≤ -(L : ℤ) ∧ -(L : ℤ) ≤ w.2 ∧ w.2 ≤ (L : ℤ) := by
    intro w hw; obtain ⟨t, ht, hd⟩ := hP₁v w hw; obtain ⟨hre, him⟩ := hcoord_close w t hd
    rw [abs_lt] at hre him; have hm := hm1 t ht
    have h1 : -((10 * L : ℤ) : ℝ) < (w.1 : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.1, hre.1]
    have h2 : (w.1 : ℝ) < -((L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.2.1, hre.2]
    have h3 : -((L : ℤ) : ℝ) < (w.2 : ℝ) := by have h' := (abs_le.mp hm.2.2).1; push_cast; nlinarith only [hL_pos, h4_lt_η, h', him.1]
    have h4 : (w.2 : ℝ) < ((L : ℤ) : ℝ) := by have h' := (abs_le.mp hm.2.2).2; push_cast; nlinarith only [hL_pos, h4_lt_η, h', him.2]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le, by exact_mod_cast h3.le, by exact_mod_cast h4.le⟩
  have hP₅_box : ∀ w ∈ P₅, -(6 * (L : ℤ)) ≤ w.1 ∧ w.1 ≤ -(4 * (L : ℤ)) ∧ -(4 * (L : ℤ)) ≤ w.2 ∧ w.2 ≤ 10 * (L : ℤ) := by
    intro w hw; obtain ⟨t, ht, hd⟩ := hP₅v w hw; obtain ⟨hre, him⟩ := hcoord_close w t hd
    rw [abs_lt] at hre him; have hm := hm5 t ht
    have h1 : -((6 * L : ℤ) : ℝ) < (w.1 : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.1, hre.1]
    have h2 : (w.1 : ℝ) < -((4 * L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.2.1, hre.2]
    have h3 : -((4 * L : ℤ) : ℝ) < (w.2 : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.2.2.1, him.1]
    have h4 : (w.2 : ℝ) < ((10 * L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hm.2.2.2, him.2]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le, by exact_mod_cast h3.le, by exact_mod_cast h4.le⟩
  have hP₁_hd : -(3 * (L : ℤ)) ≤ (P₁.head hP₁).1 := by
    rw [hP₁h]; dsimp only; rw [hγL_re]; have hfl := Int.lt_floor_add_one ((L : ℝ) * (γ t₁).re)
    exact_mod_cast (show -((3 * L : ℤ) : ℝ) < (⌊(L : ℝ) * (γ t₁).re⌋ : ℝ) by push_cast; nlinarith only [hL_pos, h4_lt_η, he1, hfl]).le
  have hP₁_ls : (P₁.getLast hP₁).1 ≤ -(7 * (L : ℤ)) := by
    rw [hP₁l]; dsimp only; rw [hγL_re]; have hfl := Int.floor_le ((L : ℝ) * (γ t₂).re)
    exact_mod_cast (show (⌊(L : ℝ) * (γ t₂).re⌋ : ℝ) < -((7 * L : ℤ) : ℝ) by push_cast; nlinarith only [hL_pos, h4_lt_η, he2, hfl]).le
  have hP₅_hd : 6 * (L : ℤ) ≤ (P₅.head hP₅).2 := by
    rw [hP₅h]; dsimp only; rw [hγL_im]; have hfl := Int.lt_floor_add_one ((L : ℝ) * (γ t₅).im)
    have hm := (hm4 t₅ ⟨ht45, le_rfl⟩).1
    exact_mod_cast (show ((6 * L : ℤ) : ℝ) < (⌊(L : ℝ) * (γ t₅).im⌋ : ℝ) by push_cast; nlinarith only [hL_pos, h4_lt_η, hm, hfl]).le
  have hP₅_ls : (P₅.getLast hP₅).2 ≤ -(2 * (L : ℤ)) := by
    rw [hP₅l]; dsimp only; rw [hγL_im]; have hfl := Int.floor_le ((L : ℝ) * (γ t₆).im)
    exact_mod_cast (show (⌊(L : ℝ) * (γ t₆).im⌋ : ℝ) < -((2 * L : ℤ) : ℝ) by push_cast; nlinarith only [hL_pos, h4_lt_η, he6, hfl]).le
  obtain ⟨v₀, hv₀1, hv₀5⟩ := grid_rect_cross hL10 hP₁ hP₅ hP₁w hP₅w hP₁_box hP₁_hd hP₁_ls hP₅_box hP₅_hd hP₅_ls
  obtain ⟨l₁a, l₁b, hsplit1⟩ := List.append_of_mem hv₀1
  obtain ⟨l₅a, l₅b, hsplit5⟩ := List.append_of_mem hv₀5
  let Q₁ := v₀ :: l₁b
  let Q₅ := l₅a ++ [v₀]
  have hQ₁ : Q₁ ≠ [] := List.cons_ne_nil _ _
  have hQ₅ : Q₅ ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hw_suf : ∀ (u v : List (ℤ × ℤ)), IsGridWalk (u ++ v) → IsGridWalk v := by
    intro u; induction u with
    | nil => intro v hv; exact hv
    | cons x xs ih => intro v hv; cases xs with
      | nil => cases v with | nil => trivial | cons y ys => exact hv.2
      | cons y ys => exact ih v hv.2
  have hw_pref : ∀ (u v : List (ℤ × ℤ)), IsGridWalk (u ++ v) → IsGridWalk u := by
    intro u; induction u with
    | nil => intro _ _; trivial
    | cons x xs ih => intro v hv; cases xs with
      | nil => trivial
      | cons y ys => exact ⟨hv.1, ih v hv.2⟩
  have hP₅_decomp : P₅ = Q₅ ++ l₅b := by simpa [Q₅, List.append_assoc] using hsplit5
  have hQ₁w : IsGridWalk Q₁ := hw_suf l₁a Q₁ (hsplit1 ▸ hP₁w)
  have hQ₅w : IsGridWalk Q₅ := hw_pref Q₅ l₅b (hP₅_decomp ▸ hP₅w)
  have hQ₁l : Q₁.getLast hQ₁ = P₂.head hP₂ := by
    have h1 : P₁.getLast hP₁ = Q₁.getLast hQ₁ := by
      simp only [hsplit1]
      exact List.getLast_append_of_ne_nil _ hQ₁
    exact h1.symm.trans (hP₁l.trans hP₂h.symm)
  have hQ₅h : Q₅.head hQ₅ = P₄.getLast hP₄ := by
    have h1 : P₅.head hP₅ = Q₅.head hQ₅ := by
      simp only [hP₅_decomp]
      exact List.head_append_of_ne_nil hQ₅
    exact h1.symm.trans (hP₅h.trans hP₄l.symm)
  let hQ : ℤ × ℤ → ZMod 2 := walkH Q₁ + walkH P₂ + walkH P₃ + walkH P₄ + walkH Q₅
  let vQ : ℤ × ℤ → ZMod 2 := walkV Q₁ + walkV P₂ + walkV P₃ + walkV P₄ + walkV Q₅
  set B : ℤ := max (12 * (L : ℤ)) (⌈(L : ℝ) * M_α⌉ + 12 * (L : ℤ))
  have hB12 : 12 * (L : ℤ) ≤ B := le_max_left _ _
  have hQ_bdry : ∀ p, bdry hQ vQ p = 0 := by
    intro p; dsimp only [hQ, vQ]
    rw [bdry_add, bdry_add, bdry_add, bdry_add,
      bdry_walk Q₁ hQ₁ hQ₁w, bdry_walk P₂ hP₂ hP₂w, bdry_walk P₃ hP₃ hP₃w,
      bdry_walk P₄ hP₄ hP₄w, bdry_walk Q₅ hQ₅ hQ₅w,
      hQ₁l, hP₂l.trans hP₃h.symm, hP₃l.trans hP₄h.symm, ← hQ₅h]
    have hQ₁h : Q₁.head hQ₁ = v₀ := rfl
    have hQ₅l : Q₅.getLast hQ₅ = v₀ := by simp [Q₅]
    rw [hQ₁h, hQ₅l]
    set a := (if p = v₀ then (1 : ZMod 2) else 0)
    set b := (if p = P₂.head hP₂ then (1 : ZMod 2) else 0)
    set c := (if p = P₃.head hP₃ then (1 : ZMod 2) else 0)
    set d := (if p = P₄.head hP₄ then (1 : ZMod 2) else 0)
    set e := (if p = Q₅.head hQ₅ then (1 : ZMod 2) else 0)
    have hring : a + b + (b + c) + (c + d) + (d + e) + (e + a) =
        (a + a) + (b + b) + (c + c) + (d + d) + (e + e) := by ring
    rw [hring, zmod2_add_self a, zmod2_add_self b, zmod2_add_self c,
      zmod2_add_self d, zmod2_add_self e]; simp
  have hbox10 : ∀ (P : List (ℤ × ℤ)) (u v : ℝ), t₁ ≤ u → v ≤ t₆ →
      (∀ w ∈ P, ∃ t ∈ Set.Icc u v, dist (gridPt w) (γL t) < 3) →
      ∀ w ∈ P, -(10 * (L : ℤ)) ≤ w.1 ∧ w.1 < 10 * (L : ℤ) ∧ -(10 * (L : ℤ)) ≤ w.2 ∧ w.2 < 10 * (L : ℤ) := by
    intro P u v hu hv hPv w hw
    obtain ⟨t, ⟨htu, htv⟩, hd⟩ := hPv w hw; obtain ⟨hre, him⟩ := hcoord_close w t hd; rw [abs_lt] at hre him
    have hmax : max |(γ t).re| |(γ t).im| ≤ 10 - η := by
      have ht16 : t ∈ Set.Icc t₁ t₆ := ⟨hu.trans htu, htv.trans hv⟩
      by_cases c1 : t ≤ t₂
      · have h := hm1 t ⟨ht16.1, c1⟩; exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith [h.2.2])
      · by_cases c2 : t ≤ t₃
        · exact (hm2 t ⟨le_of_not_ge c1, c2⟩).2
        · by_cases c3 : t ≤ t₄
          · have h := hm3 t ⟨le_of_not_ge c2, c3⟩; exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) h.2.2
          · by_cases c4 : t ≤ t₅
            · have h := hm4 t ⟨le_of_not_ge c3, c4⟩; exact max_le h.2.2 (abs_le.mpr ⟨by linarith, by linarith⟩)
            · have h := hm5 t ⟨le_of_not_ge c4, ht16.2⟩
              exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hre_bd := abs_le.mp ((le_max_left _ _).trans hmax)
    have him_bd := abs_le.mp ((le_max_right _ _).trans hmax)
    have h1 : -((10 * L : ℤ) : ℝ) < (w.1 : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hre_bd.1, hre.1]
    have h2 : (w.1 : ℝ) < ((10 * L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, hre_bd.2, hre.2]
    have h3 : -((10 * L : ℤ) : ℝ) < (w.2 : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, him_bd.1, him.1]
    have h4 : (w.2 : ℝ) < ((10 * L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, him_bd.2, him.2]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2, by exact_mod_cast h3.le, by exact_mod_cast h4⟩
  have hQ₁_sub : ∀ w ∈ Q₁, w ∈ P₁ := fun w hw => hsplit1 ▸ List.mem_append_right l₁a hw
  have hQ₅_sub : ∀ w ∈ Q₅, w ∈ P₅ := fun w hw => hP₅_decomp ▸ List.mem_append_left l₅b hw
  have hQ_suppH_10 : ∀ e : ℤ × ℤ, (10 * (L : ℤ) ≤ e.1 ∨ e.1 < -(10 * (L : ℤ)) ∨
      10 * (L : ℤ) ≤ e.2 ∨ e.2 < -(10 * (L : ℤ))) → hQ e = 0 := by
    intro e he
    have h0 : ∀ P : List (ℤ × ℤ), (∀ w ∈ P, -(10 * (L : ℤ)) ≤ w.1 ∧ w.1 < 10 * (L : ℤ) ∧
        -(10 * (L : ℤ)) ≤ w.2 ∧ w.2 < 10 * (L : ℤ)) → walkH P e = 0 := fun P hP => by
      by_contra hne; have := hP _ (walkH_ne_zero_mem hne).1; omega
    dsimp only [hQ, Pi.add_apply]
    rw [h0 Q₁ (fun w hw => hbox10 P₁ t₁ t₂ le_rfl (ht23.trans (ht34.trans (ht45.trans ht56))) hP₁v w (hQ₁_sub w hw)),
      h0 P₂ (hbox10 P₂ t₂ t₃ ht12 (ht34.trans (ht45.trans ht56)) hP₂v),
      h0 P₃ (hbox10 P₃ t₃ t₄ (ht12.trans ht23) (ht45.trans ht56) hP₃v),
      h0 P₄ (hbox10 P₄ t₄ t₅ (ht12.trans (ht23.trans ht34)) ht56 hP₄v),
      h0 Q₅ (fun w hw => hbox10 P₅ t₅ t₆ (ht12.trans (ht23.trans (ht34.trans ht45))) le_rfl hP₅v w (hQ₅_sub w hw))]; simp
  have hQ_suppV_10 : ∀ e : ℤ × ℤ, (10 * (L : ℤ) < e.1 ∨ e.1 < -(10 * (L : ℤ)) ∨
      10 * (L : ℤ) ≤ e.2 ∨ e.2 < -(10 * (L : ℤ))) → vQ e = 0 := by
    intro e he
    have h0 : ∀ P : List (ℤ × ℤ), (∀ w ∈ P, -(10 * (L : ℤ)) ≤ w.1 ∧ w.1 < 10 * (L : ℤ) ∧
        -(10 * (L : ℤ)) ≤ w.2 ∧ w.2 < 10 * (L : ℤ)) → walkV P e = 0 := fun P hP => by
      by_contra hne; have := hP _ (walkV_ne_zero_mem hne).1; omega
    dsimp only [vQ, Pi.add_apply]
    rw [h0 Q₁ (fun w hw => hbox10 P₁ t₁ t₂ le_rfl (ht23.trans (ht34.trans (ht45.trans ht56))) hP₁v w (hQ₁_sub w hw)),
      h0 P₂ (hbox10 P₂ t₂ t₃ ht12 (ht34.trans (ht45.trans ht56)) hP₂v),
      h0 P₃ (hbox10 P₃ t₃ t₄ (ht12.trans ht23) (ht45.trans ht56) hP₃v),
      h0 P₄ (hbox10 P₄ t₄ t₅ (ht12.trans (ht23.trans ht34)) ht56 hP₄v),
      h0 Q₅ (fun w hw => hbox10 P₅ t₅ t₆ (ht12.trans (ht23.trans (ht34.trans ht45))) le_rfl hP₅v w (hQ₅_sub w hw))]; simp
  have hpar_0 : parity vQ B (0, 0) = 1 := by
    have hsum : parity vQ B (0, 0) =
        parity (walkV Q₁) B (0, 0) + parity (walkV P₂) B (0, 0) +
        parity (walkV P₃) B (0, 0) + parity (walkV P₄) B (0, 0) + parity (walkV Q₅) B (0, 0) := by
      unfold parity; simp only [vQ, Pi.add_apply, Finset.sum_add_distrib]
    have hz1 : parity (walkV Q₁) B (0, 0) = 0 := by
      unfold parity; refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1; by_contra hne
      have := hP₁_box _ (hQ₁_sub _ (walkV_ne_zero_mem hne).1); dsimp at this; omega
    have hz2 : parity (walkV P₂) B (0, 0) = 0 := by
      unfold parity; refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1; by_contra hne
      obtain ⟨t, ht, hd⟩ := hP₂v _ (walkV_ne_zero_mem hne).1
      obtain ⟨hre, him⟩ := hcoord_close _ t hd; dsimp at hre him; rw [abs_lt] at hre him
      push_cast at hre him
      rcases (hm2 t ht).1 with h1 | h2
      · have hlt : (k : ℝ) < -((L : ℤ) : ℝ) := by push_cast; nlinarith only [hL_pos, h4_lt_η, h1, hre.2]
        have hltz : k < -(L : ℤ) := by exact_mod_cast hlt
        omega
      · nlinarith only [hL_pos, h4_lt_η, h2, him.2, show (10 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL10]
    have hz4 : parity (walkV P₄) B (0, 0) = 0 := by
      unfold parity; refine Finset.sum_eq_zero fun k _ => ?_
      by_contra hne
      obtain ⟨t, ht, hd⟩ := hP₄v _ (walkV_ne_zero_mem hne).1
      obtain ⟨_, him⟩ := hcoord_close _ t hd; dsimp at him; rw [abs_lt] at him
      push_cast at him
      have h1 := (hm4 t ht).1
      nlinarith only [hL_pos, h4_lt_η, h1, him.1, show (10 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL10]
    have hz5 : parity (walkV Q₅) B (0, 0) = 0 := by
      unfold parity; refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1; by_contra hne
      have := hP₅_box _ (hQ₅_sub _ (walkV_ne_zero_mem hne).1); dsimp at this; omega
    have hP₃_one : parity (walkV P₃) B (0, 0) = 1 := by
      rw [parity_walk_right_half B P₃ hP₃ hP₃w]
      · have hhd : (P₃.head hP₃).2 ≤ 0 := by
          rw [hP₃h]; dsimp only; rw [hγL_im]; have hfl := Int.floor_le ((L : ℝ) * (γ t₃).im)
          exact_mod_cast (show (⌊(L : ℝ) * (γ t₃).im⌋ : ℝ) < 0 by nlinarith only [hL_pos, hη_pos, he3b, hfl]).le
        have hls : ¬ (P₃.getLast hP₃).2 ≤ 0 := by
          rw [hP₃l]; dsimp only; rw [hγL_im]; have hfl := Int.lt_floor_add_one ((L : ℝ) * (γ t₄).im)
          have : (0 : ℤ) < ⌊(L : ℝ) * (γ t₄).im⌋ := by
            exact_mod_cast (show (0 : ℝ) < (⌊(L : ℝ) * (γ t₄).im⌋ : ℝ) by
              nlinarith only [hL_pos, h4_lt_η, he4, hfl, show (10 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL10])
          omega
        unfold leZero; rw [ite_eq_left hhd, ite_eq_right hls, add_zero]
      · intro w hw; obtain ⟨t, ht, hd⟩ := hP₃v w hw; obtain ⟨hre, _⟩ := hcoord_close w t hd
        rw [abs_lt] at hre; have hm := hm3 t ht
        have h1 : (0 : ℝ) < (w.1 : ℝ) := by
          nlinarith only [hL_pos, h4_lt_η, hm.1, hre.1, show (10 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL10]
        have h2 : (w.1 : ℝ) < (B : ℝ) := by
          have hB' : (12 * (L : ℤ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB12
          push_cast at hB'; nlinarith only [hL_pos, h4_lt_η, hm.2.1, hre.2, hB']
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
    rw [hsum, hz1, hz2, hP₃_one, hz4, hz5]; simp
  set K := (fun z : ℂ => (L : ℂ) * z) '' (α '' Set.univ)
  have hK_conn : IsConnected K :=
    (isConnected_univ.image α α.continuous.continuousOn).image _ (by fun_prop)
  have hK_bdd : ∀ z ∈ K, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ) := by
    rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩
    have hn : ‖(L : ℂ) * α s‖ ≤ (B : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
      have h1 : (L : ℝ) * ‖α s‖ ≤ (L : ℝ) * M_α := mul_le_mul_of_nonneg_left (hM_α s) hL_pos.le
      have h2 : (L : ℝ) * M_α ≤ (⌈(L : ℝ) * M_α⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌈(L : ℝ) * M_α⌉ : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show ⌈(L : ℝ) * M_α⌉ ≤ B by omega)
      linarith
    have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
    have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hn)
    exact ⟨hre.1, hre.2, him.1, him.2⟩
  have hK_disj_ball4 : ∀ t ∈ Set.Icc t₁ t₆, Disjoint K (Metric.ball (γL t) 4) := by
    intro t ht; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩ hball
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have h1 : ‖(L : ℂ) * α s - γL t‖ = (L : ℝ) * dist (α s) (γ t) := by
      dsimp only [γL]; rw [← mul_sub, norm_mul, Complex.norm_natCast, dist_eq_norm]
    rw [h1] at hball
    have h2 : (L : ℝ) * δ₀ ≤ (L : ℝ) * dist (α s) (γ t) :=
      mul_le_mul_of_nonneg_left (hδ₀ s (γ t) ⟨t, ht, rfl⟩) hL_pos.le
    linarith
  have hQ_vert_close : ∀ w, (w ∈ Q₁ ∨ w ∈ P₂ ∨ w ∈ P₃ ∨ w ∈ P₄ ∨ w ∈ Q₅) →
      ∃ t ∈ Set.Icc t₁ t₆, dist (gridPt w) (γL t) < 3 := by
    intro w hw
    rcases hw with h | h | h | h | h
    · obtain ⟨t, ht, hd⟩ := hP₁v w (hQ₁_sub w h)
      exact ⟨t, ⟨ht.1, ht.2.trans (ht23.trans (ht34.trans (ht45.trans ht56)))⟩, hd⟩
    · obtain ⟨t, ht, hd⟩ := hP₂v w h
      exact ⟨t, ⟨ht12.trans ht.1, ht.2.trans (ht34.trans (ht45.trans ht56))⟩, hd⟩
    · obtain ⟨t, ht, hd⟩ := hP₃v w h
      exact ⟨t, ⟨(ht12.trans ht23).trans ht.1, ht.2.trans (ht45.trans ht56)⟩, hd⟩
    · obtain ⟨t, ht, hd⟩ := hP₄v w h
      exact ⟨t, ⟨(ht12.trans (ht23.trans ht34)).trans ht.1, ht.2.trans ht56⟩, hd⟩
    · obtain ⟨t, ht, hd⟩ := hP₅v w (hQ₅_sub w h)
      exact ⟨t, ⟨(ht12.trans (ht23.trans (ht34.trans ht45))).trans ht.1, ht.2⟩, hd⟩
  have hKH : ∀ e, hQ e ≠ 0 → Disjoint K (hSeg e) := by
    intro e he
    have hmem : e ∈ Q₁ ∨ e ∈ P₂ ∨ e ∈ P₃ ∨ e ∈ P₄ ∨ e ∈ Q₅ := by
      by_contra hall; push Not at hall; rcases hall with ⟨h1, h2, h3, h4, h5⟩
      apply he; dsimp only [hQ, Pi.add_apply]
      have hz : ∀ P, e ∉ P → walkH P e = 0 := fun P hP => by by_contra h; exact hP (walkH_ne_zero_mem h).1
      rw [hz Q₁ h1, hz P₂ h2, hz P₃ h3, hz P₄ h4, hz Q₅ h5]; simp
    obtain ⟨t, ht, hd⟩ := hQ_vert_close e hmem
    exact (hK_disj_ball4 t ht).mono_right (seg_subset_ball4 e (γL t) hd).1
  have hKV : ∀ e, vQ e ≠ 0 → Disjoint K (vSeg e) := by
    intro e he
    have hmem : e ∈ Q₁ ∨ e ∈ P₂ ∨ e ∈ P₃ ∨ e ∈ P₄ ∨ e ∈ Q₅ := by
      by_contra hall; push Not at hall; rcases hall with ⟨h1, h2, h3, h4, h5⟩
      apply he; dsimp only [vQ, Pi.add_apply]
      have hz : ∀ P, e ∉ P → walkV P e = 0 := fun P hP => by by_contra h; exact hP (walkV_ne_zero_mem h).1
      rw [hz Q₁ h1, hz P₂ h2, hz P₃ h3, hz P₄ h4, hz Q₅ h5]; simp
    obtain ⟨t, ht, hd⟩ := hQ_vert_close e hmem
    exact (hK_disj_ball4 t ht).mono_right (seg_subset_ball4 e (γL t) hd).2
  have h0K : (0 : ℂ) ∈ K := ⟨0, ⟨0, trivial, α.source⟩, by simp⟩
  have hyK : (L : ℂ) * y ∈ K := ⟨y, ⟨1, trivial, α.target⟩, rfl⟩
  have h0_cell : (0 : ℂ) ∈ cellSq (0, 0) := by simp [cellSq]
  set cy : ℤ × ℤ := (⌊((L : ℂ) * y).re⌋, ⌊((L : ℂ) * y).im⌋)
  have hy_cell : (L : ℂ) * y ∈ cellSq cy :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hcy_out : 10 * (L : ℤ) ≤ cy.1 ∨ cy.1 < -(10 * (L : ℤ)) ∨
      10 * (L : ℤ) ≤ cy.2 ∨ cy.2 < -(10 * (L : ℤ)) := by
    have hnorm : 15 * (L : ℝ) ≤ ‖(L : ℂ) * y‖ := by rw [norm_mul, Complex.norm_natCast]; nlinarith only [hL_pos, hy_far]
    have hmax : 10 * (L : ℝ) + 1 < max |((L : ℂ) * y).re| |((L : ℂ) * y).im| := by
      by_contra hle; push Not at hle
      have hre : |((L : ℂ) * y).re| ≤ 10 * (L : ℝ) + 1 := (le_max_left _ _).trans hle
      have him : |((L : ℂ) * y).im| ≤ 10 * (L : ℝ) + 1 := (le_max_right _ _).trans hle
      have hsq : ‖(L : ℂ) * y‖ ^ 2 ≤ 2 * (10 * (L : ℝ) + 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : ((L : ℂ) * y).re ^ 2 ≤ (10 * (L : ℝ) + 1) ^ 2 := by
          rw [← sq_abs]; nlinarith only [hre, abs_nonneg ((L : ℂ) * y).re]
        have h2 : ((L : ℂ) * y).im ^ 2 ≤ (10 * (L : ℝ) + 1) ^ 2 := by
          rw [← sq_abs]; nlinarith only [him, abs_nonneg ((L : ℂ) * y).im]
        linarith only [h1, h2]
      have hLR : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL10
      nlinarith only [hnorm, hsq, hLR, norm_nonneg ((L : ℂ) * y)]
    rcases lt_max_iff.mp hmax with hre | him
    · rcases lt_abs.mp hre with hp | hn
      · left; have := Int.lt_floor_add_one ((L : ℂ) * y).re
        exact (by exact_mod_cast (show ((10 * L : ℤ) : ℝ) < (cy.1 : ℝ) by dsimp [cy]; push_cast; linarith) : 10 * (L : ℤ) < cy.1).le
      · right; left; have := Int.floor_le ((L : ℂ) * y).re
        exact_mod_cast (show (cy.1 : ℝ) < -((10 * L : ℤ) : ℝ) by dsimp [cy]; push_cast; linarith)
    · rcases lt_abs.mp him with hp | hn
      · right; right; left; have := Int.lt_floor_add_one ((L : ℂ) * y).im
        exact (by exact_mod_cast (show ((10 * L : ℤ) : ℝ) < (cy.2 : ℝ) by dsimp [cy]; push_cast; linarith) : 10 * (L : ℤ) < cy.2).le
      · right; right; right; have := Int.floor_le ((L : ℂ) * y).im
        exact_mod_cast (show (cy.2 : ℝ) < -((10 * L : ℤ) : ℝ) by dsimp [cy]; push_cast; linarith)
  have hpar_y : parity vQ B cy = 0 :=
    parity_zero_outside_box hQ_bdry hQ_suppH_10 hQ_suppV_10 (by omega) cy hcy_out
  have hpeq := parity_const_on_connected hQ_bdry
    (fun k y hk => hQ_suppH_10 (k, y) (Or.inl (by omega)))
    (fun k y hk => hQ_suppV_10 (k, y) (Or.inl (by omega)))
    hK_conn hK_bdd hKH hKV h0K h0_cell hyK hy_cell
  rw [hpar_0, hpar_y] at hpeq
  exact absurd hpeq (by decide)

end

end Conjectures.BrownianBuriedPoints.ExcursionsGridLoop

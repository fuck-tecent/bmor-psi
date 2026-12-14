import Conjectures.Tfc.RedRadiusCompactGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RedRadius

private lemma diagonal_extract (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ k j, a k j ∈ Icc 0 (B k)) :
    ∃ (l : ℕ → ℕ) (L : ℕ → ℝ), StrictMono l ∧
      ∀ k, Tendsto (fun j => a k (l j)) atTop (nhds (L k)) := by
  classical
  have hstep : ∀ (k : ℕ) (f : ℕ → ℕ),
      ∃ (σ : ℕ → ℕ) (c : ℝ), StrictMono σ ∧ Tendsto (fun j => a k (f (σ j))) atTop (nhds c) := by
    intro k f
    obtain ⟨c, _, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun j => hB k (f j))
    exact ⟨σ, c, hσ, hlim⟩
  let stepFn : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun k f => f ∘ (hstep k f).choose
  have hstep_mono : ∀ k f, StrictMono f → StrictMono (stepFn k f) := fun k f hf =>
    hf.comp (hstep k f).choose_spec.choose_spec.1
  have hstep_lim : ∀ k f, ∃ c, Tendsto (fun j => a k (stepFn k f j)) atTop (nhds c) := fun k f =>
    ⟨(hstep k f).choose_spec.choose, (hstep k f).choose_spec.choose_spec.2⟩
  let seq : ℕ → (ℕ → ℕ) := fun n => Nat.rec id stepFn n
  have hseq_mono : ∀ n, StrictMono (seq n) := by
    intro n
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact hstep_mono n (seq n) ih
  have hseq_succ : ∀ n, ∃ σ, StrictMono σ ∧ seq (n + 1) = seq n ∘ σ := fun n =>
    ⟨(hstep n (seq n)).choose, (hstep n (seq n)).choose_spec.choose_spec.1, rfl⟩
  have hseq_le : ∀ m n, m ≤ n → ∃ τ, StrictMono τ ∧ seq n = seq m ∘ τ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n _ ih =>
      obtain ⟨τ₁, hτ₁, heq₁⟩ := ih
      obtain ⟨τ₂, hτ₂, heq₂⟩ := hseq_succ n
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [heq₂, heq₁]; rfl⟩
  let l : ℕ → ℕ := fun j => seq j j
  have hl_mono : StrictMono l := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    obtain ⟨σ, hσ, heq⟩ := hseq_succ j
    change seq j j < seq (j + 1) (j + 1)
    rw [heq]
    exact hseq_mono j (lt_of_lt_of_le (Nat.lt_succ_self j) (hσ.id_le (j + 1)))
  have hlim : ∀ k, ∃ c, Tendsto (fun j => a k (l j)) atTop (nhds c) := by
    intro k
    obtain ⟨c, hc⟩ := hstep_lim k (seq k)
    refine ⟨c, ?_⟩
    have hsub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ d, l (k + 1 + d) = seq (k + 1) (ψ d) := by
      have hpoint : ∀ d, ∃ m, l (k + 1 + d) = seq (k + 1) m := by
        intro d
        obtain ⟨τ, _, heq⟩ := hseq_le (k + 1) (k + 1 + d) (Nat.le_add_right _ _)
        exact ⟨τ (k + 1 + d), by dsimp [l]; rw [heq]; rfl⟩
      let ψ : ℕ → ℕ := fun d => (hpoint d).choose
      have hψ_eq : ∀ d, l (k + 1 + d) = seq (k + 1) (ψ d) := fun d => (hpoint d).choose_spec
      have hψ_mono : StrictMono ψ := by
        intro d₁ d₂ hd
        have hlt : l (k + 1 + d₁) < l (k + 1 + d₂) := hl_mono (by omega)
        rw [hψ_eq d₁, hψ_eq d₂] at hlt
        exact (hseq_mono (k + 1)).lt_iff_lt.mp hlt
      exact ⟨ψ, hψ_mono, hψ_eq⟩
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hsub
    have hshift : Tendsto (fun d => a k (l (k + 1 + d))) atTop (nhds c) := by
      have heq : (fun d => a k (l (k + 1 + d))) = (fun d => a k (seq (k + 1) (ψ d))) := by
        ext d; rw [hψ_eq d]
      rw [heq]
      exact hc.comp hψ_mono.tendsto_atTop
    exact (tendsto_add_atTop_iff_nat (k + 1)).mp (by simpa [add_comm] using hshift)
  exact ⟨l, fun k => (hlim k).choose, hl_mono, fun k => (hlim k).choose_spec⟩

private lemma countable_not_continuousAt_antitoneOn {g : ℝ → ℝ} (hg : AntitoneOn g (Ioi 0)) :
    {r : ℝ | 0 < r ∧ ¬ ContinuousAt g r}.Countable := by
  classical
  let S := {r : ℝ | 0 < r ∧ ¬ ContinuousAt g r}
  have hgap : ∀ r ∈ S, ∃ q : ℚ,
      (∀ t, r < t → g t < (q : ℝ)) ∧ (∀ t, 0 < t → t < r → (q : ℝ) < g t) := by
    intro r ⟨hr, hnc⟩
    let L := sInf (g '' Ioo 0 r)
    let R := sSup (g '' Ioi r)
    have hneL : (g '' Ioo 0 r).Nonempty := ⟨g (r / 2), ⟨r / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hbddL : BddBelow (g '' Ioo 0 r) := ⟨g r, by
      rintro _ ⟨t, ht, rfl⟩; exact hg ht.1 hr ht.2.le⟩
    have hneR : (g '' Ioi r).Nonempty := ⟨g (r + 1), ⟨r + 1, mem_Ioi.mpr (by linarith), rfl⟩⟩
    have hbddR : BddAbove (g '' Ioi r) := ⟨g r, by
      rintro _ ⟨t, ht, rfl⟩; exact hg hr (hr.trans ht) ht.le⟩
    have hRle : R ≤ g r := csSup_le hneR (by rintro _ ⟨t, ht, rfl⟩; exact hg hr (hr.trans ht) ht.le)
    have hleL : g r ≤ L := le_csInf hneL (by rintro _ ⟨t, ht, rfl⟩; exact hg ht.1 hr ht.2.le)
    have hRltL : R < L := by
      rcases eq_or_lt_of_le (hRle.trans hleL) with heq | hlt
      · exfalso; apply hnc
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hL_eq : L = g r := le_antisymm (heq ▸ hRle) hleL
        have hR_eq : R = g r := le_antisymm hRle (heq.symm ▸ hleL)
        obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁_lt⟩ := exists_lt_of_csInf_lt hneL (show L < g r + ε by linarith)
        obtain ⟨_, ⟨t₂, ht₂, rfl⟩, ht₂_gt⟩ := exists_lt_of_lt_csSup hneR (show g r - ε < R by linarith)
        refine ⟨min (r - t₁) (t₂ - r), lt_min (by linarith [ht₁.2]) (by linarith [mem_Ioi.mp ht₂]), ?_⟩
        intro x hx
        rw [Real.dist_eq] at hx ⊢
        have hx1 : t₁ < x := by linarith [(abs_lt.mp (hx.trans_le (min_le_left _ _))).1]
        have hx2 : x < t₂ := by linarith [(abs_lt.mp (hx.trans_le (min_le_right _ _))).2]
        have hxpos : 0 < x := ht₁.1.trans hx1
        have hle1 : g x ≤ g t₁ := hg ht₁.1 hxpos hx1.le
        have hle2 : g t₂ ≤ g x := hg hxpos (hr.trans ht₂) hx2.le
        rw [abs_lt]
        constructor <;> linarith
      · exact hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hRltL
    refine ⟨q, fun t ht => ?_, fun t ht1 ht2 => ?_⟩
    · exact lt_of_le_of_lt (le_csSup hbddR ⟨t, ht, rfl⟩) hq1
    · exact lt_of_lt_of_le hq2 (csInf_le hbddL ⟨t, ⟨ht1, ht2⟩, rfl⟩)
  let f : S → ℚ := fun r => (hgap r.1 r.2).choose
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let m := (r₁.1 + r₂.1) / 2
      have h1 := (hgap r₁.1 r₁.2).choose_spec.1 m (by dsimp [m]; linarith)
      have h2 := (hgap r₂.1 r₂.2).choose_spec.2 m (by dsimp [m]; linarith [r₁.2.1]) (by dsimp [m]; linarith)
      change g m < (f r₁ : ℝ) at h1
      change (f r₂ : ℝ) < g m at h2
      rw [heq] at h1
      linarith
    · let m := (r₁.1 + r₂.1) / 2
      have h1 := (hgap r₂.1 r₂.2).choose_spec.1 m (by dsimp [m]; linarith)
      have h2 := (hgap r₁.1 r₁.2).choose_spec.2 m (by dsimp [m]; linarith [r₂.2.1]) (by dsimp [m]; linarith)
      change g m < (f r₂ : ℝ) at h1
      change (f r₁ : ℝ) < g m at h2
      rw [heq] at h2
      linarith
  exact Set.countable_coe_iff.mp (hf_inj.countable)

private lemma lintegral_rpow_norm_closedBall_lt_top {γ : ℝ} (hγ : -(3 : ℝ) < γ) :
    ∫⁻ x : X in Metric.closedBall 0 1, ENNReal.ofReal (‖x‖ ^ γ) ∂μ < ⊤ := by
  have hball_lt : μ (Metric.closedBall (0 : X) 1) < ⊤ :=
    (isCompact_closedBall (0 : X) 1).measure_lt_top
  by_cases hγ0 : 0 ≤ γ
  · calc ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
        ≤ ∫⁻ _ in Metric.closedBall (0 : X) 1, (1 : ℝ≥0∞) ∂μ := by
          refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg x) hx hγ0)).trans_eq
            ENNReal.ofReal_one
      _ = μ (Metric.closedBall (0 : X) 1) := by
          rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      _ < ⊤ := hball_lt
  · push Not at hγ0
    let A : ℕ → Set X := fun k =>
      {x : X | (2 : ℝ) ^ (-(k + 1 : ℤ)) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))}
    have hcover : Metric.closedBall (0 : X) 1 ⊆ {(0 : X)} ∪ ⋃ k : ℕ, A k := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < ‖x‖ := by
          have ht : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
          refine ⟨n, ?_⟩
          convert hn using 1
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        classical
        let n := Nat.find hex
        have hn : (2 : ℝ) ^ (-(n : ℤ)) < ‖x‖ := Nat.find_spec hex
        have hn0 : n ≠ 0 := by
          intro h0; rw [h0] at hn; simp only [Nat.cast_zero, neg_zero, zpow_zero] at hn; linarith
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hk : ¬ ((2 : ℝ) ^ (-(k : ℤ)) < ‖x‖) := Nat.find_min hex (by omega)
        push Not at hk
        rw [hk_eq] at hn
        exact mem_iUnion.mpr ⟨k, by exact_mod_cast hn, hk⟩
    have h0_null : ∫⁻ x in ({(0 : X)} : Set X), ENNReal.ofReal (‖x‖ ^ γ) ∂μ = 0 := by
      have hsing : μ {(0 : X)} = 0 := measure_singleton 0
      rw [Measure.restrict_eq_zero.mpr hsing, lintegral_zero_measure]
    have hfinrank : Module.finrank ℝ X = 3 := finrank_euclideanSpace_fin
    have hball_open_lt : μ (Metric.ball (0 : X) 1) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt hball_lt
    have hshell : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k := by
      intro k
      have hsub : A k ⊆ Metric.closedBall (0 : X) ((2 : ℝ) ^ (-(k : ℤ))) := by
        intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
      have hmeas_Ak : μ (A k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 *
          μ (Metric.ball (0 : X) 1) := by
        calc μ (A k) ≤ μ (Metric.closedBall (0 : X) ((2 : ℝ) ^ (-(k : ℤ)))) := measure_mono hsub
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 * μ (Metric.ball (0 : X) 1) := by
              rw [Measure.addHaar_closedBall μ 0 (by positivity), hfinrank,
                ENNReal.ofReal_pow (by positivity)]
      have hpt : ∀ x ∈ A k, ENNReal.ofReal (‖x‖ ^ γ) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) := by
        intro x hx
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hγ0.le)
      have hpow_eq : ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 =
          ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      calc ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) ∂μ :=
            setLIntegral_mono_ae' (by
              exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
                (measurableSet_le continuous_norm.measurable measurable_const)) (ae_of_all _ hpt)
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) * μ (A k) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ 3 * μ (Metric.ball (0 : X) 1)) := by
            gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k := by
            rw [← mul_assoc, hpow_eq]; ring
    have hr_lt : ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k) < ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt)
    calc ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
        ≤ ∫⁻ x in ({(0 : X)} ∪ ⋃ k : ℕ, A k), ENNReal.ofReal (‖x‖ ^ γ) ∂μ :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ x in ({(0 : X)} : Set X), ENNReal.ofReal (‖x‖ ^ γ) ∂μ) +
            ∫⁻ x in (⋃ k : ℕ, A k), ENNReal.ofReal (‖x‖ ^ γ) ∂μ :=
          lintegral_union_le _ _ _
      _ = ∫⁻ x in (⋃ k : ℕ, A k), ENNReal.ofReal (‖x‖ ^ γ) ∂μ := by rw [h0_null, zero_add]
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k) := tsum_le_tsum hshell
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
            ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-((3 : ℝ) + γ)))) ^ k := by
          rw [ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_open_lt) hsum_lt

private lemma lintegral_rpow_norm_compl_closedBall_lt_top {γ : ℝ} (hγ : γ < -(3 : ℝ)) :
    ∫⁻ x : X in (Metric.closedBall 0 1)ᶜ, ENNReal.ofReal (‖x‖ ^ γ) ∂μ < ⊤ := by
  have hball_lt : μ (Metric.closedBall (0 : X) 1) < ⊤ :=
    (isCompact_closedBall (0 : X) 1).measure_lt_top
  have hγ0 : γ < 0 := by linarith
  let B : ℕ → Set X := fun k => {x : X | (2 : ℝ) ^ k < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (k + 1)}
  have hcover : (Metric.closedBall (0 : X) 1)ᶜ ⊆ ⋃ k : ℕ, B k := by
    intro x hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    have hex : ∃ n : ℕ, ‖x‖ ≤ (2 : ℝ) ^ n := by
      have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      obtain ⟨n, hn⟩ := (ht.eventually (Ici_mem_atTop ‖x‖)).exists
      exact ⟨n, hn⟩
    classical
    let n := Nat.find hex
    have hn : ‖x‖ ≤ (2 : ℝ) ^ n := Nat.find_spec hex
    have hn0 : n ≠ 0 := by intro h0; rw [h0, pow_zero] at hn; linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hk : ¬ (‖x‖ ≤ (2 : ℝ) ^ k) := Nat.find_min hex (by omega)
    push Not at hk
    rw [hk_eq] at hn
    exact mem_iUnion.mpr ⟨k, hk, hn⟩
  have hfinrank : Module.finrank ℝ X = 3 := finrank_euclideanSpace_fin
  have hball_open_lt : μ (Metric.ball (0 : X) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt hball_lt
  have hshell : ∀ k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 : ℕ)) * μ (Metric.ball (0 : X) 1) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k := by
    intro k
    have hsub : B k ⊆ Metric.closedBall (0 : X) ((2 : ℝ) ^ (k + 1)) := by
      intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
    have hmeas_Bk : μ (B k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 3 *
        μ (Metric.ball (0 : X) 1) := by
      calc μ (B k) ≤ μ (Metric.closedBall (0 : X) ((2 : ℝ) ^ (k + 1))) := measure_mono hsub
        _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 3 * μ (Metric.ball (0 : X) 1) := by
            rw [Measure.addHaar_closedBall μ 0 (by positivity), hfinrank,
              ENNReal.ofReal_pow (by positivity)]
    have hpt : ∀ x ∈ B k, ENNReal.ofReal (‖x‖ ^ γ) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hγ0.le)
    have hpow_eq : ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) * ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 3 =
        ENNReal.ofReal ((2 : ℝ) ^ (3 : ℕ)) * (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    calc ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
        ≤ ∫⁻ _ in B k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) ∂μ :=
          setLIntegral_mono_ae' (by
            exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) (ae_of_all _ hpt)
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) * μ (B k) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) *
            (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ 3 * μ (Metric.ball (0 : X) 1)) := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (3 : ℕ)) * μ (Metric.ball (0 : X) 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k := by
          rw [← mul_assoc, hpow_eq]; ring
  have hr_lt : ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt)
  calc ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
      ≤ ∫⁻ x in (⋃ k : ℕ, B k), ENNReal.ofReal (‖x‖ ^ γ) ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (3 : ℕ)) * μ (Metric.ball (0 : X) 1) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k) := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (3 : ℕ)) * μ (Metric.ball (0 : X) 1) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + γ))) ^ k := by
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_open_lt) hsum_lt

private lemma radial_rpow_bound {f : ℝ → ℝ} {s B : ℝ} (hs : 0 < s) (hB : 0 < B)
    (hanti : AntitoneOn f (Ioi 0)) (hnn : ∀ r, 0 < r → 0 ≤ f r)
    (hint : Integrable (fun x : X => |f ‖x‖| ^ s) μ)
    (hbound : ∫ x : X, |f ‖x‖| ^ s ≤ B) :
    ∀ r : ℝ, 0 < r →
      f r ≤ (B / (μ (Metric.ball (0 : X) 1)).toReal) ^ (1 / s) * r ^ (-3 / s) := by
  intro r hr
  have hvol1_pos : 0 < (μ (Metric.ball (0 : X) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hvolr : (μ (Metric.ball (0 : X) r)).toReal = r ^ (3 : ℕ) * (μ (Metric.ball (0 : X) 1)).toReal := by
    rw [Measure.addHaar_ball μ 0 hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le 3)]
  have hconst_int : IntegrableOn (fun _ : X => (f r) ^ s) (Metric.ball (0 : X) r) μ :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hpt : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : X) r)), (f r) ^ s ≤ |f ‖x‖| ^ s := by
    have hne : ∀ᵐ x ∂μ, x ≠ 0 := (volume : Measure X).ae_ne 0
    have hne_r : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : X) r)), x ≠ 0 := ae_restrict_of_ae hne
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hne_r] with x hx hx0
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle : f r ≤ f ‖x‖ := hanti hnx hr hx.le
    have hfr0 : 0 ≤ f r := hnn r hr
    rw [abs_of_nonneg (hnn ‖x‖ hnx)]
    exact Real.rpow_le_rpow hfr0 hle hs.le
  have hstep1 : (f r) ^ s * (μ (Metric.ball (0 : X) r)).toReal ≤ B := by
    calc (f r) ^ s * (μ (Metric.ball (0 : X) r)).toReal
        = ∫ _ in Metric.ball (0 : X) r, (f r) ^ s ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ x in Metric.ball (0 : X) r, |f ‖x‖| ^ s ∂μ :=
            integral_mono_ae hconst_int hint.integrableOn hpt
      _ ≤ ∫ x : X, |f ‖x‖| ^ s :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ B := hbound
  rw [hvolr] at hstep1
  have hden_pos : 0 < r ^ (3 : ℕ) * (μ (Metric.ball (0 : X) 1)).toReal := by positivity
  have hpow_le : (f r) ^ s ≤ (B / (μ (Metric.ball (0 : X) 1)).toReal) * r ^ (-3 : ℝ) := by
    have h1 : (f r) ^ s ≤ B / (r ^ (3 : ℕ) * (μ (Metric.ball (0 : X) 1)).toReal) :=
      (le_div_iff₀ hden_pos).mpr hstep1
    have h2 : B / (r ^ (3 : ℕ) * (μ (Metric.ball (0 : X) 1)).toReal) =
        (B / (μ (Metric.ball (0 : X) 1)).toReal) * r ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
      field_simp [hr.ne', hvol1_pos.ne']
    linarith
  have h1s : 0 ≤ 1 / s := by positivity
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hnn r hr) s) hpow_le h1s
  rw [← Real.rpow_mul (hnn r hr), mul_one_div_cancel hs.ne', Real.rpow_one,
    Real.mul_rpow (div_nonneg hB.le hvol1_pos.le) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le] at hroot
  have hexp : (-3 : ℝ) * (1 / s) = -3 / s := by ring
  rwa [hexp] at hroot

theorem radial_compact_extract (v : ℕ → ℝ → ℝ) (B2 Bq : ℝ) (hB2 : 0 < B2) (hBq : 0 < Bq)
    (hanti : ∀ j, AntitoneOn (v j) (Ioi 0))
    (hnn : ∀ j r, 0 < r → 0 ≤ v j r)
    (hv2 : ∀ j, MemLp (fun x : X => v j ‖x‖) 2 μ)
    (hm2 : ∀ j, mass2 (fun x : X => v j ‖x‖) ≤ B2)
    (hvq : ∀ j, MemLp (fun x : X => v j ‖x‖) (ENNReal.ofReal (19 / 2 : ℝ)) μ)
    (hmq : ∀ j, massQ (19 / 2 : ℝ) (fun x : X => v j ‖x‖) ≤ Bq) :
    ∃ (l : ℕ → ℕ) (g : ℝ → ℝ), StrictMono l ∧ AntitoneOn g (Ioi 0) ∧ Measurable g ∧
      (∀ r : ℝ, 0 ≤ g r) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (g ‖x‖))) ∧
      MemLp (fun x : X => |g ‖x‖| ^ (6 : ℝ)) tHLS μ ∧
      Tendsto (fun j => D (fun x : X => v (l j) ‖x‖)) atTop (nhds (D (fun x : X => g ‖x‖))) := by
  classical
  have hvol1_pos : 0 < (μ (Metric.ball (0 : X) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C2 : ℝ := (B2 / (μ (Metric.ball (0 : X) 1)).toReal) ^ (1 / (2 : ℝ))
  let Cq : ℝ := (Bq / (μ (Metric.ball (0 : X) 1)).toReal) ^ (1 / (19 / 2 : ℝ))
  let C0 : ℝ := max C2 Cq + 1
  have hC0 : 0 < C0 := by
    have h1 : 0 ≤ C2 := Real.rpow_nonneg (div_nonneg hB2.le hvol1_pos.le) _
    linarith [le_max_left C2 Cq]
  have hv_bound : ∀ j r, 0 < r →
      0 ≤ v j r ∧ v j r ≤ min (C0 * r ^ (-3 / 2 : ℝ)) (C0 * r ^ (-6 / 19 : ℝ)) := by
    intro j r hr
    refine ⟨hnn j r hr, le_min ?_ ?_⟩
    · have h2 := radial_rpow_bound (s := 2) (by norm_num) hB2 (hanti j) (hnn j)
        (by
          have hi := integrable_sq_of_memLp (hv2 j)
          refine hi.congr (Eventually.of_forall fun x => ?_)
          dsimp only; rw [Real.rpow_two])
        (by
          have hle := hm2 j
          unfold mass2 at hle
          convert hle using 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; rw [Real.rpow_two]) r hr
      have hC2le : C2 ≤ C0 := by linarith [le_max_left C2 Cq]
      calc v j r ≤ C2 * r ^ (-3 / 2 : ℝ) := h2
        _ ≤ C0 * r ^ (-3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hC2le (Real.rpow_nonneg hr.le _)
    · have hq := radial_rpow_bound (s := 19 / 2) (by norm_num) hBq (hanti j) (hnn j)
        (integrable_rpow_of_memLp (by norm_num) (hvq j)) (hmq j) r hr
      have hCqle : Cq ≤ C0 := by linarith [le_max_right C2 Cq]
      have hexp : (-3 : ℝ) / (19 / 2 : ℝ) = -6 / 19 := by norm_num
      rw [hexp] at hq
      calc v j r ≤ Cq * r ^ (-6 / 19 : ℝ) := hq
        _ ≤ C0 * r ^ (-6 / 19 : ℝ) := mul_le_mul_of_nonneg_right hCqle (Real.rpow_nonneg hr.le _)
  -- Step 1: Diagonal extraction on positive rationals
  let Qpos := {q : ℚ // (0 : ℚ) < q}
  have : Nonempty Qpos := ⟨⟨1, by norm_num⟩⟩
  let e : ℕ → Qpos := fun k => (Encodable.decode₂ Qpos k).getD ⟨1, by norm_num⟩
  have he_surj : Function.Surjective e := by
    intro q
    refine ⟨Encodable.encode q, ?_⟩
    simp [e]
  let a : ℕ → ℕ → ℝ := fun k j => v j ((e k).1 : ℝ)
  let B : ℕ → ℝ := fun k => min (C0 * ((e k).1 : ℝ) ^ (-3 / 2 : ℝ)) (C0 * ((e k).1 : ℝ) ^ (-6 / 19 : ℝ))
  have hB : ∀ k j, a k j ∈ Icc 0 (B k) := fun k j =>
    hv_bound j ((e k).1 : ℝ) (by exact_mod_cast (e k).2)
  obtain ⟨l, L, hl_mono, hL⟩ := diagonal_extract a B hB
  let g₀ : Qpos → ℝ := fun q => L (he_surj q).choose
  have hg₀_lim : ∀ q : Qpos, Tendsto (fun j => v (l j) (q.1 : ℝ)) atTop (nhds (g₀ q)) := by
    intro q
    have h := hL (he_surj q).choose
    simpa only [a, (he_surj q).choose_spec, g₀] using h
  have hg₀_bound : ∀ q : Qpos, 0 ≤ g₀ q ∧
      g₀ q ≤ min (C0 * (q.1 : ℝ) ^ (-3 / 2 : ℝ)) (C0 * (q.1 : ℝ) ^ (-6 / 19 : ℝ)) := by
    intro q
    have hqpos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
    exact ⟨ge_of_tendsto' (hg₀_lim q) fun j => (hv_bound (l j) _ hqpos).1,
      le_of_tendsto' (hg₀_lim q) fun j => (hv_bound (l j) _ hqpos).2⟩
  have hg₀_anti : ∀ q₁ q₂ : Qpos, (q₁.1 : ℝ) ≤ (q₂.1 : ℝ) → g₀ q₂ ≤ g₀ q₁ := by
    intro q₁ q₂ hle
    exact le_of_tendsto_of_tendsto' (hg₀_lim q₂) (hg₀_lim q₁) fun j =>
      hanti (l j) (mem_Ioi.mpr (by exact_mod_cast q₁.2)) (mem_Ioi.mpr (by exact_mod_cast q₂.2)) hle
  let g : ℝ → ℝ := fun r =>
    if 0 < r then sSup {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q} else 0
  have hg_ne : ∀ r : ℝ, 0 < r → {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q}.Nonempty := by
    intro r hr
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show r < r + 1 by linarith)
    have hqpos : (0 : ℚ) < q := by exact_mod_cast hr.trans hq1
    exact ⟨g₀ ⟨q, hqpos⟩, ⟨⟨q, hqpos⟩, hq1, rfl⟩⟩
  have hg_bdd : ∀ r : ℝ, 0 < r → BddAbove {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q} := by
    intro r hr
    refine ⟨min (C0 * r ^ (-3 / 2 : ℝ)) (C0 * r ^ (-6 / 19 : ℝ)), ?_⟩
    rintro _ ⟨q, hqr, rfl⟩
    have h1 : C0 * (q.1 : ℝ) ^ (-3 / 2 : ℝ) ≤ C0 * r ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by norm_num)) hC0.le
    have h2 : C0 * (q.1 : ℝ) ^ (-6 / 19 : ℝ) ≤ C0 * r ^ (-6 / 19 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by norm_num)) hC0.le
    exact (hg₀_bound q).2.trans (min_le_min h1 h2)
  have hg_bound : ∀ r : ℝ, 0 < r →
      0 ≤ g r ∧ g r ≤ min (C0 * r ^ (-3 / 2 : ℝ)) (C0 * r ^ (-6 / 19 : ℝ)) := by
    intro r hr
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h => absurd hr h]
    constructor
    · obtain ⟨y, ⟨q, hqr, rfl⟩⟩ := hg_ne r hr
      exact (hg₀_bound q).1.trans (le_csSup (hg_bdd r hr) ⟨q, hqr, rfl⟩)
    · exact csSup_le (hg_ne r hr) (by
        rintro _ ⟨q, hqr, rfl⟩
        have h1 : C0 * (q.1 : ℝ) ^ (-3 / 2 : ℝ) ≤ C0 * r ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by norm_num)) hC0.le
        have h2 : C0 * (q.1 : ℝ) ^ (-6 / 19 : ℝ) ≤ C0 * r ^ (-6 / 19 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by norm_num)) hC0.le
        exact (hg₀_bound q).2.trans (min_le_min h1 h2))
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := by
    intro r
    by_cases hr : 0 < r
    · exact (hg_bound r hr).1
    · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h => absurd h hr]
  have hg_anti : AntitoneOn g (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
    have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h => absurd hr₁' h, ite_eq_left_iff.mpr fun h => absurd hr₂' h]
    refine csSup_le_csSup (hg_bdd r₁ hr₁') (hg_ne r₂ hr₂') ?_
    rintro y ⟨q, hq, rfl⟩
    exact ⟨q, hle.trans_lt hq, rfl⟩
  have hg_meas : Measurable g := by
    refine measurable_of_Iic fun c => ?_
    have hsplit : g ⁻¹' Iic c = (Ioi 0 ∩ g ⁻¹' Iic c) ∪ ((Ioi 0)ᶜ ∩ g ⁻¹' Iic c) := by
      ext r; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, mem_Iic, mem_Ioi]
      by_cases hr : 0 < r <;> simp [hr]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · by_cases hne : (Ioi 0 ∩ g ⁻¹' Iic c).Nonempty
      · let r₀ := sInf (Ioi 0 ∩ g ⁻¹' Iic c)
        have hbdd : BddBelow (Ioi 0 ∩ g ⁻¹' Iic c) := ⟨0, fun x hx => le_of_lt hx.1⟩
        have hsub1 : Ioi r₀ ⊆ Ioi 0 ∩ g ⁻¹' Iic c := by
          intro x hx
          obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
          have hx0 : 0 < x := hy.1.trans hyx
          exact ⟨hx0, (hg_anti hy.1 hx0 hyx.le).trans hy.2⟩
        have hsub2 : Ioi 0 ∩ g ⁻¹' Iic c ⊆ Ici r₀ := fun x hx => csInf_le hbdd hx
        by_cases hr0 : r₀ ∈ Ioi 0 ∩ g ⁻¹' Iic c
        · have heq' : Ioi 0 ∩ g ⁻¹' Iic c = Ici r₀ := by
            ext x; constructor
            · exact fun hx => hsub2 hx
            · intro hx
              rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
              · exact hr0
              · exact hsub1 hlt
          rw [heq']; exact measurableSet_Ici
        · have heq' : Ioi 0 ∩ g ⁻¹' Iic c = Ioi r₀ := by
            ext x; constructor
            · intro hx
              rcases eq_or_lt_of_le (mem_Ici.mp (hsub2 hx)) with rfl | hlt
              · exact absurd hx hr0
              · exact hlt
            · exact fun hx => hsub1 hx
          rw [heq']; exact measurableSet_Ioi
      · rw [not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    · have h0 : (Ioi 0)ᶜ ∩ g ⁻¹' Iic c = if 0 ≤ c then (Ioi 0)ᶜ else ∅ := by
        ext r
        by_cases hr : 0 < r
        · split_ifs <;> simp [hr]
        · have hgr : g r = 0 := by dsimp only [g]; rw [ite_eq_right_iff.mpr fun h => absurd h hr]
          by_cases hc : 0 ≤ c <;> simp [hgr, hc]
      rw [h0]
      split_ifs
      · exact measurableSet_Ioi.compl
      · exact MeasurableSet.empty
  have hg_conv : ∀ r : ℝ, 0 < r → ContinuousAt g r →
      Tendsto (fun j => v (l j) r) atTop (nhds (g r)) := by
    intro r hr hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
    obtain ⟨q₁, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show max (r / 2) (r - η) < r by
      exact max_lt (by linarith) (by linarith))
    obtain ⟨q₂, hq2_gt, hq2_lt⟩ := exists_rat_btwn (show r < r + η by linarith)
    have hq1_pos : (0 : ℚ) < q₁ := by
      exact_mod_cast (lt_of_lt_of_le (by linarith : 0 < r / 2) (le_max_left _ _)).trans hq1_gt
    have hq2_pos : (0 : ℚ) < q₂ := by exact_mod_cast hr.trans hq2_gt
    let Q₁ : Qpos := ⟨q₁, hq1_pos⟩
    let Q₂ : Qpos := ⟨q₂, hq2_pos⟩
    have hdist2 : |g (q₂ : ℝ) - g r| < ε / 2 := by
      have hd : dist (q₂ : ℝ) r < η := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      simpa [Real.dist_eq] using hball hd
    obtain ⟨q₁', hq1'_gt, hq1'_lt⟩ := exists_rat_btwn (show max (r / 2) (r - η) < (q₁ : ℝ) from hq1_gt)
    have hq1'_pos : (0 : ℚ) < q₁' := by
      exact_mod_cast (lt_of_lt_of_le (by linarith : 0 < r / 2) (le_max_left _ _)).trans hq1'_gt
    have hdist1' : |g (q₁' : ℝ) - g r| < ε / 2 := by
      have hd : dist (q₁' : ℝ) r < η := by
        rw [Real.dist_eq, abs_lt]
        have := (le_max_right (r / 2) (r - η)).trans_lt hq1'_gt
        constructor <;> linarith
      simpa [Real.dist_eq] using hball hd
    have hg0_Q1_le : g₀ Q₁ ≤ g (q₁' : ℝ) := by
      have hpos1' : (0 : ℝ) < (q₁' : ℝ) := by exact_mod_cast hq1'_pos
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd hpos1' h]
      exact le_csSup (hg_bdd _ hpos1') ⟨Q₁, hq1'_lt, rfl⟩
    have hg_Q2_le : g (q₂ : ℝ) ≤ g₀ Q₂ := by
      have hpos2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2_pos
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd hpos2 h]
      exact csSup_le (hg_ne _ hpos2) (by rintro _ ⟨q, hq, rfl⟩; exact hg₀_anti Q₂ q hq.le)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg₀_lim Q₁) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg₀_lim Q₂) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have hj1 := hN₁ j ((le_max_left _ _).trans hj)
    have hj2 := hN₂ j ((le_max_right _ _).trans hj)
    rw [Real.dist_eq] at hj1 hj2 ⊢
    have hpos1 : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1_pos
    have hpos2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2_pos
    have hle_v : v (l j) r ≤ v (l j) (q₁ : ℝ) := hanti (l j) hpos1 hr hq1_lt.le
    have hge_v : v (l j) (q₂ : ℝ) ≤ v (l j) r := hanti (l j) hr hpos2 hq2_gt.le
    rw [abs_lt] at hdist1' hdist2 hj1 hj2 ⊢
    constructor <;> linarith
  -- Step 2: a.e. convergence
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (g ‖x‖)) := by
    rw [ae_iff]
    let Dset := {r : ℝ | 0 < r ∧ ¬ ContinuousAt g r}
    have hD_cnt : Dset.Countable := countable_not_continuousAt_antitoneOn hg_anti
    have hsub : {x : X | ¬ Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (g ‖x‖))} ⊆
        {(0 : X)} ∪ ⋃ r ∈ Dset, Metric.sphere (0 : X) r := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine mem_biUnion (show ‖x‖ ∈ Dset from ⟨hpos, fun hcont => hx (hg_conv ‖x‖ hpos hcont)⟩) ?_
        simp
    have hnull_u : μ ({(0 : X)} ∪ ⋃ r ∈ Dset, Metric.sphere (0 : X) r) = 0 := by
      refine measure_union_null (measure_singleton 0) ?_
      exact (MeasureTheory.measure_biUnion_null_iff hD_cnt).mpr fun r _ => Measure.addHaar_sphere μ 0 r
    exact measure_mono_null hsub hnull_u
  -- Step 3: Integrable dominating function for L^9 (i.e. |·|^6 in L^(3/2))
  let dom : X → ℝ := fun x =>
    if ‖x‖ ≤ 1 then C0 ^ (9 : ℝ) * ‖x‖ ^ (-54 / 19 : ℝ) else C0 ^ (9 : ℝ) * ‖x‖ ^ (-27 / 2 : ℝ)
  have hdom_meas : Measurable dom := by
    refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) ?_ ?_
    · exact measurable_const.mul (continuous_norm.measurable.pow_const (-54 / 19 : ℝ))
    · exact measurable_const.mul (continuous_norm.measurable.pow_const (-27 / 2 : ℝ))
  have hdom_nn : ∀ x : X, 0 ≤ dom x := by
    intro x; dsimp only [dom]; split_ifs <;> positivity
  have hdom_int : Integrable dom μ := by
    refine ⟨hdom_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hdom_nn)]
    have hsplit : (∫⁻ x : X, ENNReal.ofReal (dom x) ∂μ) =
        (∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (dom x) ∂μ) +
        (∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (dom x) ∂μ) :=
      (lintegral_add_compl _ measurableSet_closedBall).symm
    rw [hsplit]
    have h1 : (∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (dom x) ∂μ) < ⊤ := by
      have heq : ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (dom x) ∂μ =
          ENNReal.ofReal (C0 ^ (9 : ℝ)) *
            ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (‖x‖ ^ (-54 / 19 : ℝ)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        dsimp only [dom]
        rw [ite_eq_left_iff.mpr fun h => absurd hx h, ENNReal.ofReal_mul (by positivity)]
      rw [heq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_rpow_norm_closedBall_lt_top (by norm_num))
    have h2 : (∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (dom x) ∂μ) < ⊤ := by
      have heq : ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (dom x) ∂μ =
          ENNReal.ofReal (C0 ^ (9 : ℝ)) *
            ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ (-27 / 2 : ℝ)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_closedBall.compl fun x hx => ?_
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
        dsimp only [dom]
        rw [ite_eq_right_iff.mpr fun h => absurd h hx, ENNReal.ofReal_mul (by positivity)]
      rw [heq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_rpow_norm_compl_closedBall_lt_top (by norm_num))
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hle_dom_of : ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → 0 ≤ f r ∧ f r ≤ min (C0 * r ^ (-3 / 2 : ℝ)) (C0 * r ^ (-6 / 19 : ℝ))) →
      ∀ x : X, x ≠ 0 → |f ‖x‖| ^ (9 : ℝ) ≤ dom x := by
    intro f hf x hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hfx := hf ‖x‖ hpos
    rw [abs_of_nonneg hfx.1]
    dsimp only [dom]
    split_ifs with h1
    · calc (f ‖x‖) ^ (9 : ℝ) ≤ (C0 * ‖x‖ ^ (-6 / 19 : ℝ)) ^ (9 : ℝ) :=
            Real.rpow_le_rpow hfx.1 (hfx.2.trans (min_le_right _ _)) (by norm_num)
        _ = C0 ^ (9 : ℝ) * ‖x‖ ^ (-54 / 19 : ℝ) := by
            rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
            norm_num
    · calc (f ‖x‖) ^ (9 : ℝ) ≤ (C0 * ‖x‖ ^ (-3 / 2 : ℝ)) ^ (9 : ℝ) :=
            Real.rpow_le_rpow hfx.1 (hfx.2.trans (min_le_left _ _)) (by norm_num)
        _ = C0 ^ (9 : ℝ) * ‖x‖ ^ (-27 / 2 : ℝ) := by
            rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
            norm_num
  have hne0 : ∀ᵐ x ∂μ, x ≠ 0 := (volume : Measure X).ae_ne 0
  have hw6_mem : MemLp (fun x : X => |g ‖x‖| ^ (6 : ℝ)) tHLS μ := by
    rw [tHLS_eq]
    have hmeas : AEStronglyMeasurable (fun x : X => |g ‖x‖| ^ (6 : ℝ)) μ :=
      ((continuous_abs.measurable.comp (hg_meas.comp continuous_norm.measurable)).pow_const (6 : ℝ)).aestronglyMeasurable
    refine memLp_of_integrable_rpow (by norm_num) hmeas ?_
    refine hdom_int.mono' (hmeas.norm.aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [hne0] with x hx0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    have h632 : (6 : ℝ) * (3 / 2 : ℝ) = 9 := by norm_num
    rw [h632]
    exact hle_dom_of g hg_bound x hx0
  -- Step 4: Strong convergence of |v(l j) ‖x‖|^6 → |g ‖x‖|^6 in L^(3/2), hence D → D
  have hv6_mem : ∀ j, MemLp (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ)) tHLS μ := fun j =>
    memLp_abs_pow_six (q := 19 / 2) (by norm_num) (hv2 (l j)) (hvq (l j))
  have hdiff_tendsto : Tendsto
      (fun j => ∫ x : X, |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))| ^ (3 / 2 : ℝ))
      atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∫ _ : X, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 : ℝ) ^ (3 / 2 : ℝ) * (2 * dom x))
      ?_ ((hdom_int.const_mul 2).const_mul ((2 : ℝ) ^ (3 / 2 : ℝ))) ?_ ?_
    · intro j
      have h1 := (hv6_mem j).aestronglyMeasurable
      have h2 := hw6_mem.aestronglyMeasurable
      exact ((continuous_abs.comp_aestronglyMeasurable (h1.sub h2)).aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
    · intro j
      filter_upwards [hne0] with x hx0
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have ha : |v (l j) ‖x‖| ^ (9 : ℝ) ≤ dom x := hle_dom_of (v (l j)) (hv_bound (l j)) x hx0
      have hb : |g ‖x‖| ^ (9 : ℝ) ≤ dom x := hle_dom_of g hg_bound x hx0
      have hab : |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))| ≤
          2 * max (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ)) := by
        have htri : |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))| ≤
            |v (l j) ‖x‖| ^ (6 : ℝ) + |g ‖x‖| ^ (6 : ℝ) := by
          have := abs_sub (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ))
          rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at this
        linarith [le_max_left (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ)),
          le_max_right (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ))]
      have hmax0 : 0 ≤ max (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ)) :=
        le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)
      calc |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)
          ≤ (2 * max (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hab (by norm_num)
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (max (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) hmax0
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (2 * dom x) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total (|v (l j) ‖x‖| ^ (6 : ℝ)) (|g ‖x‖| ^ (6 : ℝ)) with hle | hle
            · rw [max_eq_right hle, ← Real.rpow_mul (abs_nonneg _), show (6 : ℝ) * (3 / 2 : ℝ) = 9 by norm_num]
              linarith [hdom_nn x]
            · rw [max_eq_left hle, ← Real.rpow_mul (abs_nonneg _), show (6 : ℝ) * (3 / 2 : ℝ) = 9 by norm_num]
              linarith [hdom_nn x]
    · filter_upwards [hae_conv] with x hx
      have h6 : Tendsto (fun j => |v (l j) ‖x‖| ^ (6 : ℝ)) atTop (nhds (|g ‖x‖| ^ (6 : ℝ))) :=
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6)).comp continuous_abs).continuousAt.tendsto.comp hx
      have hsub : Tendsto (fun j => |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))|) atTop (nhds 0) := by
        simpa [Function.comp_def, sub_self] using (continuous_abs.continuousAt.tendsto.comp (h6.sub_const (|g ‖x‖| ^ (6 : ℝ))))
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuousAt.tendsto.comp hsub
  have hnorm_diff : Tendsto
      (fun j => normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))) atTop (nhds 0) := by
    have heq : ∀ j, normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) =
        (∫ x : X, |(|v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ))| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
      fun j => normT_eq_integral ((hv6_mem j).sub hw6_mem)
    simp_rw [heq]
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hdiff_tendsto
  have hnorm_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ)) ≤ M := by
    refine ⟨(∫ x : X, dom x) ^ (2 / 3 : ℝ), Real.rpow_nonneg (integral_nonneg hdom_nn) _, fun j => ?_⟩
    rw [normT_abs_pow_six (q := 19 / 2) (by norm_num) (hv2 (l j)) (hvq (l j))]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)
    refine integral_mono_ae (integrable_rpow_between (by norm_num) (by norm_num) (hv2 (l j)) (hvq (l j)))
      hdom_int ?_
    filter_upwards [hne0] with x hx0
    exact hle_dom_of (v (l j)) (hv_bound (l j)) x hx0
  obtain ⟨M, hM0, hM⟩ := hnorm_bdd
  have hD_lim : Tendsto (fun j => D (fun x : X => v (l j) ‖x‖)) atTop (nhds (D (fun x : X => g ‖x‖))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Kmul := CHLS * (M + normT (fun x : X => |g ‖x‖| ^ (6 : ℝ))) + 1
    have hKmul : 0 < Kmul := by
      have : 0 ≤ normT (fun x : X => |g ‖x‖| ^ (6 : ℝ)) := ENNReal.toReal_nonneg
      have := CHLS_pos
      positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_diff (ε / Kmul) (div_pos hε hKmul)
    refine ⟨N₀, fun j hj => ?_⟩
    rw [Real.dist_eq]
    have hstep := abs_D_sub_le (hv6_mem j) hw6_mem
    have hnd : normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) < ε / Kmul := by
      have h := hN₀ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ normT _ from ENNReal.toReal_nonneg)] at h
      exact h
    have hnd0 : 0 ≤ normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) :=
      ENNReal.toReal_nonneg
    calc |D (fun x : X => v (l j) ‖x‖) - D (fun x : X => g ‖x‖)|
        ≤ CHLS * normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) *
            (normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ)) + normT (fun x : X => |g ‖x‖| ^ (6 : ℝ))) := hstep
      _ ≤ CHLS * normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) *
            (M + normT (fun x : X => |g ‖x‖| ^ (6 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (hM j) le_rfl) (mul_nonneg CHLS_pos.le hnd0)
      _ ≤ Kmul * normT (fun x : X => |v (l j) ‖x‖| ^ (6 : ℝ) - |g ‖x‖| ^ (6 : ℝ)) := by
          dsimp only [Kmul]; nlinarith
      _ < Kmul * (ε / Kmul) := mul_lt_mul_of_pos_left hnd hKmul
      _ = ε := mul_div_cancel₀ ε hKmul.ne'
  exact ⟨l, g, hl_mono, hg_anti, hg_meas, hg_nn, hae_conv, hw6_mem, hD_lim⟩

end RedRadius

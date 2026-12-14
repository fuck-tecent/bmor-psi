import Mathlib

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace TfcV2K1

/-- Diagonal extraction for a countable family of bounded real sequences. -/
lemma diagonal_extract (a : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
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

/-- An antitone function on `Ioi 0` has at most countably many discontinuity points in `Ioi 0`. -/
lemma countable_not_continuousAt_antitoneOn {g : ℝ → ℝ} (hg : AntitoneOn g (Ioi 0)) :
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

/-- Dyadic-shell integrability of `‖x‖^γ` on the unit closed ball for `γ > -N`. -/
lemma lintegral_rpow_norm_closedBall_lt_top {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : -(N : ℝ) < γ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N) in Metric.closedBall 0 1,
      ENNReal.ofReal (‖x‖ ^ γ) ∂volume < ⊤ := by
  let X := EuclideanSpace ℝ (Fin N)
  let μ : Measure X := volume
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
          intro h0
          rw [h0] at hn
          simp only [Nat.cast_zero, neg_zero, zpow_zero] at hn
          linarith
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hk : ¬ ((2 : ℝ) ^ (-(k : ℤ)) < ‖x‖) := Nat.find_min hex (by omega)
        push Not at hk
        rw [hk_eq] at hn
        exact mem_iUnion.mpr ⟨k, by exact_mod_cast hn, hk⟩
    have h0_null : ∫⁻ x in ({(0 : X)} : Set X), ENNReal.ofReal (‖x‖ ^ γ) ∂μ = 0 := by
      have : Nontrivial X := ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, by
        intro h
        have := congr_arg (fun v : X => v.ofLp ⟨0, hN⟩) h
        simp at this⟩⟩
      have hsing : μ {(0 : X)} = 0 := measure_singleton 0
      rw [Measure.restrict_eq_zero.mpr hsing, lintegral_zero_measure]
    have hfinrank : Module.finrank ℝ X = N := finrank_euclideanSpace_fin
    have hball_open_lt : μ (Metric.ball (0 : X) 1) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt hball_lt
    have hshell : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k := by
      intro k
      have hsub : A k ⊆ Metric.closedBall (0 : X) ((2 : ℝ) ^ (-(k : ℤ))) := by
        intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
      have hmeas_Ak : μ (A k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ N *
          μ (Metric.ball (0 : X) 1) := by
        calc μ (A k) ≤ μ (Metric.closedBall (0 : X) ((2 : ℝ) ^ (-(k : ℤ)))) := measure_mono hsub
          _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ N * μ (Metric.ball (0 : X) 1) := by
              rw [Measure.addHaar_closedBall μ 0 (by positivity), hfinrank,
                ENNReal.ofReal_pow (by positivity)]
      have hpt : ∀ x ∈ A k, ENNReal.ofReal (‖x‖ ^ γ) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) := by
        intro x hx
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hγ0.le)
      have hpow_eq : ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ N =
          ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      calc ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) ∂μ :=
            setLIntegral_mono_ae' (by
              have : MeasurableSet (A k) :=
                (measurableSet_lt measurable_const continuous_norm.measurable).inter
                  (measurableSet_le continuous_norm.measurable measurable_const)
              exact this) (ae_of_all _ hpt)
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) * μ (A k) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ γ) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) ^ N * μ (Metric.ball (0 : X) 1)) := by
            gcongr
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k := by
            rw [← mul_assoc, hpow_eq]; ring
    have hr_lt : ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ))) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k) < ⊤ := by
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
            (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k) := tsum_le_tsum hshell
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-γ)) * μ (Metric.ball (0 : X) 1) *
            ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) + γ)))) ^ k := by
          rw [ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_open_lt) hsum_lt

/-- Dyadic-shell integrability of `‖x‖^γ` outside the unit closed ball for `γ < -N`. -/
lemma lintegral_rpow_norm_compl_closedBall_lt_top {N : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : γ < -(N : ℝ)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N) in (Metric.closedBall 0 1)ᶜ,
      ENNReal.ofReal (‖x‖ ^ γ) ∂volume < ⊤ := by
  let X := EuclideanSpace ℝ (Fin N)
  let μ : Measure X := volume
  have hball_lt : μ (Metric.closedBall (0 : X) 1) < ⊤ :=
    (isCompact_closedBall (0 : X) 1).measure_lt_top
  have hγ0 : γ < 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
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
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hn; linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hk : ¬ (‖x‖ ≤ (2 : ℝ) ^ k) := Nat.find_min hex (by omega)
    push Not at hk
    rw [hk_eq] at hn
    exact mem_iUnion.mpr ⟨k, hk, hn⟩
  have hfinrank : Module.finrank ℝ X = N := finrank_euclideanSpace_fin
  have hball_open_lt : μ (Metric.ball (0 : X) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt hball_lt
  have hshell : ∀ k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ N) * μ (Metric.ball (0 : X) 1) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k := by
    intro k
    have hsub : B k ⊆ Metric.closedBall (0 : X) ((2 : ℝ) ^ (k + 1)) := by
      intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
    have hmeas_Bk : μ (B k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ N *
        μ (Metric.ball (0 : X) 1) := by
      calc μ (B k) ≤ μ (Metric.closedBall (0 : X) ((2 : ℝ) ^ (k + 1))) := measure_mono hsub
        _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ N * μ (Metric.ball (0 : X) 1) := by
            rw [Measure.addHaar_closedBall μ 0 (by positivity), hfinrank,
              ENNReal.ofReal_pow (by positivity)]
    have hpt : ∀ x ∈ B k, ENNReal.ofReal (‖x‖ ^ γ) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hγ0.le)
    have hpow_eq : ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) * ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ N =
        ENNReal.ofReal ((2 : ℝ) ^ N) * (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    calc ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
        ≤ ∫⁻ _ in B k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) ∂μ :=
          setLIntegral_mono_ae' (by
            have : MeasurableSet (B k) :=
              (measurableSet_lt measurable_const continuous_norm.measurable).inter
                (measurableSet_le continuous_norm.measurable measurable_const)
            exact this) (ae_of_all _ hpt)
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) * μ (B k) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ γ) *
            (ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ^ N * μ (Metric.ball (0 : X) 1)) := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ N) * μ (Metric.ball (0 : X) 1) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k := by
          rw [← mul_assoc, hpow_eq]; ring
  have hr_lt : ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt)
  calc ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ γ) ∂μ
      ≤ ∫⁻ x in (⋃ k : ℕ, B k), ENNReal.ofReal (‖x‖ ^ γ) ∂μ := lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ γ) ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ N) * μ (Metric.ball (0 : X) 1) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k) := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ N) * μ (Metric.ball (0 : X) 1) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) + γ))) ^ k := by
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_open_lt) hsum_lt

lemma tendsto_rpow_nonneg {u p : ℕ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hu_nn : ∀ j, 0 ≤ u j) (hu : Tendsto u atTop (nhds a)) (hp : Tendsto p atTop (nhds b)) :
    Tendsto (fun j => (u j) ^ (p j)) atTop (nhds (a ^ b)) := by
  have ha_nn : 0 ≤ a := ge_of_tendsto' hu hu_nn
  rcases eq_or_lt_of_le ha_nn with rfl | hapos
  · rw [Real.zero_rpow hb.ne']
    have hev_p : ∀ᶠ j in atTop, b / 2 ≤ p j := hp.eventually (le_mem_nhds (half_lt_self hb))
    have hev_u : ∀ᶠ j in atTop, u j ≤ 1 := hu.eventually (ge_mem_nhds zero_lt_one)
    have hupper : Tendsto (fun j => (u j) ^ (b / 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun j => (u j) ^ (b / 2)) atTop (nhds ((0 : ℝ) ^ (b / 2))) :=
        (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp hu
      rwa [Real.zero_rpow (div_ne_zero hb.ne' two_ne_zero)] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun j => Real.rpow_nonneg (hu_nn j) _) ?_
    filter_upwards [hev_p, hev_u] with j hpj huj
    exact Real.rpow_le_rpow_of_exponent_ge' (hu_nn j) huj (by linarith) hpj
  · exact hu.rpow hp (Or.inl hapos.ne')

end TfcV2K1

theorem Conjectures.Tfc.V2K1 : (by
    classical
    exact ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let t := ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) + α))
      let normT := fun f : X → ℝ => (MeasureTheory.eLpNorm f t μ).toReal
      let s := 2*(N : ℝ)/((N : ℝ)+α)
      ∀ (p : ℕ → ℝ) (v : ℕ → ℝ → ℝ) (δ C : ℝ), 0 < δ → 0 < C →
        Filter.Tendsto p Filter.atTop (nhds 2) →
        (∀ j, 2+δ ≤ p j * s ∧ p j * s ≤ 4-δ) →
        (∀ j, AntitoneOn (v j) (Set.Ioi 0) ∧ Measurable (v j) ∧
          ∀ r : ℝ, 0 < r → 0 ≤ v j r ∧ v j r ≤
            min (C*r^(-(N : ℝ)/2)) (C*r^(-(N : ℝ)/4))) →
        ∃ (l : ℕ → ℕ) (w : X → ℝ), StrictMono l ∧ Measurable w ∧
          Filter.Eventually (fun x => 0 ≤ w x) (MeasureTheory.ae μ) ∧
          (Filter.Eventually (fun x => Filter.Tendsto (fun j => v (l j) ‖x‖)
            Filter.atTop (nhds (w x))) (MeasureTheory.ae μ)) ∧
          MeasureTheory.MemLp (fun x => (w x)^2) t μ ∧
          (∀ j, MeasureTheory.MemLp (fun x : X => (v (l j) ‖x‖)^(p (l j))) t μ) ∧
          Filter.Tendsto (fun j => normT (fun x => (v (l j) ‖x‖)^(p (l j))-(w x)^2))
            Filter.atTop (nhds 0)) := by
  classical
  intro N α hN hα hαN
  dsimp only
  set X := EuclideanSpace ℝ (Fin N)
  set μ : Measure X := volume
  set s : ℝ := 2 * (N : ℝ) / ((N : ℝ) + α)
  set t : ℝ≥0∞ := ENNReal.ofReal s
  set normT : (X → ℝ) → ℝ := fun f => (MeasureTheory.eLpNorm f t μ).toReal
  intro p v δ C hδ hC hp_lim hp_bounds hv
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs_gt1 : 1 < s := by
    dsimp [s]; rw [one_lt_div (by linarith)]; linarith
  have hs_lt2 : s < 2 := by
    dsimp [s]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hs_pos : 0 < s := by linarith
  have ht_ne0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  have ht_neTop : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have ht_toReal : t.toReal = s := ENNReal.toReal_ofReal hs_pos.le
  -- Step 1: Enumerate positive rationals and apply diagonal extraction
  let Qpos := {q : ℚ // (0 : ℚ) < q}
  have hQpos_ne : Nonempty Qpos := ⟨⟨1, zero_lt_one⟩⟩
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat Qpos
  let a : ℕ → ℕ → ℝ := fun k j => v j ((enum k).1 : ℝ)
  let B : ℕ → ℝ := fun k => C * ((enum k).1 : ℝ) ^ (-(N : ℝ) / 4)
  have ha_bdd : ∀ k j, a k j ∈ Icc 0 (B k) := by
    intro k j
    have hq_pos : (0 : ℝ) < ((enum k).1 : ℝ) := by exact_mod_cast (enum k).2
    have hv_kj := (hv j).2.2 ((enum k).1 : ℝ) hq_pos
    exact ⟨hv_kj.1, hv_kj.2.trans (min_le_right _ _)⟩
  obtain ⟨l, L, hl_mono, hL_lim⟩ := TfcV2K1.diagonal_extract a B ha_bdd
  -- Define radial limit function g on ℝ
  let g₀ : Qpos → ℝ := fun q => L (henum_surj q).choose
  have hg₀_lim : ∀ q : Qpos, Tendsto (fun j => v (l j) (q.1 : ℝ)) atTop (nhds (g₀ q)) := by
    intro q
    have h := hL_lim (henum_surj q).choose
    simpa only [a, (henum_surj q).choose_spec] using h
  have hg₀_bound : ∀ q : Qpos, 0 ≤ g₀ q ∧
      g₀ q ≤ min (C * (q.1 : ℝ) ^ (-(N : ℝ) / 2)) (C * (q.1 : ℝ) ^ (-(N : ℝ) / 4)) := by
    intro q
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
    refine ⟨ge_of_tendsto' (hg₀_lim q) (fun j => ((hv (l j)).2.2 _ hq_pos).1),
      le_of_tendsto' (hg₀_lim q) (fun j => ((hv (l j)).2.2 _ hq_pos).2)⟩
  have hg₀_anti : ∀ q₁ q₂ : Qpos, (q₁.1 : ℝ) ≤ (q₂.1 : ℝ) → g₀ q₂ ≤ g₀ q₁ := by
    intro q₁ q₂ hle
    have hq1 : (0 : ℝ) < (q₁.1 : ℝ) := by exact_mod_cast q₁.2
    have hq2 : (0 : ℝ) < (q₂.1 : ℝ) := by exact_mod_cast q₂.2
    exact le_of_tendsto_of_tendsto' (hg₀_lim q₂) (hg₀_lim q₁) fun j =>
      (hv (l j)).1 hq1 hq2 hle
  let g : ℝ → ℝ := fun r =>
    if 0 < r then sSup {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q} else 0
  have hg_ne : ∀ r : ℝ, 0 < r → {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q}.Nonempty := by
    intro r hr
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_one r)
    have hqpos : (0 : ℚ) < q := by exact_mod_cast (hr.trans hq1)
    exact ⟨g₀ ⟨q, hqpos⟩, ⟨⟨q, hqpos⟩, hq1, rfl⟩⟩
  have hg_bdd : ∀ r : ℝ, 0 < r → BddAbove {y : ℝ | ∃ q : Qpos, r < (q.1 : ℝ) ∧ y = g₀ q} := by
    intro r hr
    refine ⟨min (C * r ^ (-(N : ℝ) / 2)) (C * r ^ (-(N : ℝ) / 4)), ?_⟩
    rintro _ ⟨q, hqr, rfl⟩
    have h1 : C * (q.1 : ℝ) ^ (-(N : ℝ) / 2) ≤ C * r ^ (-(N : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by linarith)) hC.le
    have h2 : C * (q.1 : ℝ) ^ (-(N : ℝ) / 4) ≤ C * r ^ (-(N : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by linarith)) hC.le
    exact (hg₀_bound q).2.trans (min_le_min h1 h2)
  have hg_bound : ∀ r : ℝ, 0 < r → 0 ≤ g r ∧
      g r ≤ min (C * r ^ (-(N : ℝ) / 2)) (C * r ^ (-(N : ℝ) / 4)) := by
    intro r hr
    dsimp [g]
    rw [ite_eq_left_iff.mpr (fun h => absurd hr h)]
    constructor
    · obtain ⟨y, ⟨q, hqr, rfl⟩⟩ := hg_ne r hr
      exact (hg₀_bound q).1.trans (le_csSup (hg_bdd r hr) ⟨q, hqr, rfl⟩)
    · exact csSup_le (hg_ne r hr) (by
        rintro _ ⟨q, hqr, rfl⟩
        have h1 : C * (q.1 : ℝ) ^ (-(N : ℝ) / 2) ≤ C * r ^ (-(N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by linarith)) hC.le
        have h2 : C * (q.1 : ℝ) ^ (-(N : ℝ) / 4) ≤ C * r ^ (-(N : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hqr.le (by linarith)) hC.le
        exact (hg₀_bound q).2.trans (min_le_min h1 h2))
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := by
    intro r
    by_cases hr : 0 < r
    · exact (hg_bound r hr).1
    · dsimp [g]; rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
  have hg_anti : AntitoneOn g (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
    have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
    dsimp [g]
    rw [ite_eq_left_iff.mpr (fun h => absurd hr₁' h), ite_eq_left_iff.mpr (fun h => absurd hr₂' h)]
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
              have hle : r₀ ≤ x := hsub2 hx
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact absurd hx hr0
              · exact hlt
            · exact fun hx => hsub1 hx
          rw [heq']; exact measurableSet_Ioi
      · rw [not_nonempty_iff_eq_empty.mp hne]; exact MeasurableSet.empty
    · have h0 : (Ioi 0)ᶜ ∩ g ⁻¹' Iic c = if 0 ≤ c then (Ioi 0)ᶜ else ∅ := by
        ext r
        by_cases hr : 0 < r
        · split_ifs <;> simp [hr]
        · have hgr : g r = 0 := by dsimp [g]; rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
          by_cases hc : 0 ≤ c <;> simp [hgr, hc]
      rw [h0]
      split_ifs
      · exact measurableSet_Ioi.compl
      · exact MeasurableSet.empty
  -- At every continuity point r > 0 of g, v (l j) r → g r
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
    have hdist1 : |g (q₁ : ℝ) - g r| < ε / 2 := by
      have hd : dist (q₁ : ℝ) r < η := by
        rw [Real.dist_eq, abs_lt]
        have := (le_max_right (r / 2) (r - η)).trans_lt hq1_gt
        constructor <;> linarith
      simpa [Real.dist_eq] using hball hd
    have hdist2 : |g (q₂ : ℝ) - g r| < ε / 2 := by
      have hd : dist (q₂ : ℝ) r < η := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      simpa [Real.dist_eq] using hball hd
    -- Also relate g₀ Q₁ and g₀ Q₂ to g at nearby points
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
      dsimp [g]; rw [ite_eq_left_iff.mpr (fun h => absurd hpos1' h)]
      exact le_csSup (hg_bdd _ hpos1') ⟨Q₁, hq1'_lt, rfl⟩
    have hg_Q2_le : g (q₂ : ℝ) ≤ g₀ Q₂ := by
      have hpos2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2_pos
      dsimp [g]; rw [ite_eq_left_iff.mpr (fun h => absurd hpos2 h)]
      exact csSup_le (hg_ne _ hpos2) (by rintro _ ⟨q, hq, rfl⟩; exact hg₀_anti Q₂ q hq.le)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg₀_lim Q₁) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg₀_lim Q₂) (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun j hj => ?_⟩
    have hj1 := hN₁ j ((le_max_left _ _).trans hj)
    have hj2 := hN₂ j ((le_max_right _ _).trans hj)
    rw [Real.dist_eq] at hj1 hj2 ⊢
    have hpos1 : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1_pos
    have hpos2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2_pos
    have hle_v : v (l j) r ≤ v (l j) (q₁ : ℝ) := (hv (l j)).1 hpos1 hr hq1_lt.le
    have hge_v : v (l j) (q₂ : ℝ) ≤ v (l j) r := (hv (l j)).1 hr hpos2 hq2_gt.le
    rw [abs_lt] at hdist1' hdist2 hj1 hj2 ⊢
    constructor <;> linarith
  -- Step 2: Define w x = g ‖x‖ and prove a.e. convergence
  let w : X → ℝ := fun x => g ‖x‖
  have hw_meas : Measurable w := hg_meas.comp continuous_norm.measurable
  have hw_nn : ∀ x : X, 0 ≤ w x := fun x => hg_nn ‖x‖
  have : Nontrivial X := ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, by
    intro h
    have := congr_arg (fun v : X => v.ofLp ⟨0, hN⟩) h
    simp at this⟩⟩
  have hbad_null : μ {x : X | ¬ Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (w x))} = 0 := by
    let D := {r : ℝ | 0 < r ∧ ¬ ContinuousAt g r}
    have hD_cnt : D.Countable := TfcV2K1.countable_not_continuousAt_antitoneOn hg_anti
    have hsub : {x : X | ¬ Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (w x))} ⊆
        {(0 : X)} ∪ ⋃ r ∈ D, Metric.sphere (0 : X) r := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine mem_biUnion (show ‖x‖ ∈ D from ⟨hpos, fun hcont => hx (hg_conv ‖x‖ hpos hcont)⟩) ?_
        simp
    have hnull_u : μ ({(0 : X)} ∪ ⋃ r ∈ D, Metric.sphere (0 : X) r) = 0 := by
      refine measure_union_null (measure_singleton 0) ?_
      exact (MeasureTheory.measure_biUnion_null_iff hD_cnt).mpr fun r _ => Measure.addHaar_sphere μ 0 r
    exact measure_mono_null hsub hnull_u
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun j => v (l j) ‖x‖) atTop (nhds (w x)) := by
    rw [ae_iff]; exact hbad_null
  -- Step 3: Uniform L^s envelope via dyadic shells
  have hp2_bounds : 2 + δ ≤ 2 * s ∧ 2 * s ≤ 4 - δ := by
    have hmul : Tendsto (fun j => p j * s) atTop (nhds (2 * s)) := hp_lim.mul_const s
    exact ⟨ge_of_tendsto' hmul (fun j => (hp_bounds j).1),
      le_of_tendsto' hmul (fun j => (hp_bounds j).2)⟩
  let M₀ : ℝ := max C 1
  have hM0_ge1 : 1 ≤ M₀ := le_max_right C 1
  have hM0_pos : 0 < M₀ := by linarith
  have hC_le_M0 : C ≤ M₀ := le_max_left C 1
  let G : X → ℝ := fun x =>
    if x = 0 then 0 else
      if ‖x‖ ≤ 1 then M₀ ^ (4 / s) * ‖x‖ ^ (-(N : ℝ) / 4 * (4 - δ) / s)
      else M₀ ^ (4 / s) * ‖x‖ ^ (-(N : ℝ) / 2 * (2 + δ) / s)
  have hG_nn : ∀ x : X, 0 ≤ G x := by
    intro x; dsimp [G]
    split_ifs <;> positivity
  have hG_meas : Measurable G := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) ?_ ?_
    · fun_prop
    · fun_prop
  have hG_rpow_s : ∀ x : X, x ≠ 0 →
      (G x) ^ s = M₀ ^ (4 : ℝ) *
        (if ‖x‖ ≤ 1 then ‖x‖ ^ (-(N : ℝ) + (N : ℝ) * δ / 4)
         else ‖x‖ ^ (-(N : ℝ) - (N : ℝ) * δ / 2)) := by
    intro x hx0
    dsimp [G]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hx0)]
    split_ifs with h1
    · rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hM0_pos.le, div_mul_cancel₀ _ hs_pos.ne',
        ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ _ hs_pos.ne']
      congr 2; ring
    · rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hM0_pos.le, div_mul_cancel₀ _ hs_pos.ne',
        ← Real.rpow_mul (norm_nonneg x), div_mul_cancel₀ _ hs_pos.ne']
      congr 2; ring
  have hG_lintegral_lt_top : ∫⁻ x, ENNReal.ofReal ((G x) ^ s) ∂μ < ⊤ := by
    have hsplit : ∫⁻ x, ENNReal.ofReal ((G x) ^ s) ∂μ =
        (∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal ((G x) ^ s) ∂μ) +
        (∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal ((G x) ^ s) ∂μ) := by
      rw [← lintegral_add_compl _ measurableSet_closedBall]
    rw [hsplit]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have h1 : ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal ((G x) ^ s) ∂μ ≤
          ENNReal.ofReal (M₀ ^ (4 : ℝ)) *
            ∫⁻ x in Metric.closedBall (0 : X) 1, ENNReal.ofReal (‖x‖ ^ (-(N : ℝ) + (N : ℝ) * δ / 4)) ∂μ := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        by_cases hx0 : x = 0
        · rw [hx0]; dsimp [G]; simp [Real.zero_rpow hs_pos.ne']
        · rw [hG_rpow_s x hx0, ite_eq_left_iff.mpr (fun h => absurd hx h),
            ENNReal.ofReal_mul (by positivity)]
      exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (TfcV2K1.lintegral_rpow_norm_closedBall_lt_top hN (by linarith [mul_pos hN_pos hδ])))
    · have h2 : ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal ((G x) ^ s) ∂μ ≤
          ENNReal.ofReal (M₀ ^ (4 : ℝ)) *
            ∫⁻ x in (Metric.closedBall (0 : X) 1)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(N : ℝ) - (N : ℝ) * δ / 2)) ∂μ := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono' measurableSet_closedBall.compl fun x hx => ?_
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx; exact hx zero_le_one
        rw [hG_rpow_s x hx0, ite_eq_right_iff.mpr (fun h => absurd h hx),
          ENNReal.ofReal_mul (by positivity)]
      exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (TfcV2K1.lintegral_rpow_norm_compl_closedBall_lt_top hN (by linarith [mul_pos hN_pos hδ])))
  -- Pointwise domination of (v (l j) ‖x‖)^(p (l j)) and (w x)^2 by G x for x ≠ 0
  have hdom_gen : ∀ (y r q₀ : ℝ), 0 < r → 0 ≤ y →
      y ≤ min (C * r ^ (-(N : ℝ) / 2)) (C * r ^ (-(N : ℝ) / 4)) →
      2 + δ ≤ q₀ * s → q₀ * s ≤ 4 - δ →
      y ^ q₀ ≤ if r ≤ 1 then M₀ ^ (4 / s) * r ^ (-(N : ℝ) / 4 * (4 - δ) / s)
        else M₀ ^ (4 / s) * r ^ (-(N : ℝ) / 2 * (2 + δ) / s) := by
    intro y r q₀ hr hy hy_le hq_lo hq_hi
    have hq_pos : 0 < q₀ := by nlinarith
    have hq_le4 : q₀ ≤ 4 / s := by
      rw [le_div_iff₀ hs_pos]; linarith
    have hCq : C ^ q₀ ≤ M₀ ^ (4 / s) :=
      (Real.rpow_le_rpow hC.le hC_le_M0 hq_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le hM0_ge1 hq_le4)
    split_ifs with hr1
    · have hy1 : y ≤ C * r ^ (-(N : ℝ) / 4) := hy_le.trans (min_le_right _ _)
      have hexp : -(N : ℝ) / 4 * (4 - δ) / s ≤ -(N : ℝ) / 4 * q₀ := by
        rw [div_le_iff₀ hs_pos]
        have : -(N : ℝ) / 4 * (q₀ * s) ≥ -(N : ℝ) / 4 * (4 - δ) :=
          mul_le_mul_of_nonpos_left hq_hi (by linarith)
        linarith
      calc y ^ q₀ ≤ (C * r ^ (-(N : ℝ) / 4)) ^ q₀ := Real.rpow_le_rpow hy hy1 hq_pos.le
        _ = C ^ q₀ * r ^ (-(N : ℝ) / 4 * q₀) := by
            rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hr.le]
        _ ≤ M₀ ^ (4 / s) * r ^ (-(N : ℝ) / 4 * (4 - δ) / s) :=
            mul_le_mul hCq (Real.rpow_le_rpow_of_exponent_ge hr hr1 hexp)
              (by positivity) (by positivity)
    · push Not at hr1
      have hy2 : y ≤ C * r ^ (-(N : ℝ) / 2) := hy_le.trans (min_le_left _ _)
      have hexp : -(N : ℝ) / 2 * q₀ ≤ -(N : ℝ) / 2 * (2 + δ) / s := by
        rw [le_div_iff₀ hs_pos]
        have : -(N : ℝ) / 2 * (q₀ * s) ≤ -(N : ℝ) / 2 * (2 + δ) :=
          mul_le_mul_of_nonpos_left hq_lo (by linarith)
        linarith
      calc y ^ q₀ ≤ (C * r ^ (-(N : ℝ) / 2)) ^ q₀ := Real.rpow_le_rpow hy hy2 hq_pos.le
        _ = C ^ q₀ * r ^ (-(N : ℝ) / 2 * q₀) := by
            rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hr.le]
        _ ≤ M₀ ^ (4 / s) * r ^ (-(N : ℝ) / 2 * (2 + δ) / s) :=
            mul_le_mul hCq (Real.rpow_le_rpow_of_exponent_le hr1.le hexp)
              (by positivity) (by positivity)
  have hG_memLp : MemLp G t μ := by
    change eLpNorm G t μ < ⊤
    rw [eLpNorm_eq_eLpNorm' ht_ne0 ht_neTop, eLpNorm', ht_toReal]
    · have heq : (∫⁻ x, ‖G x‖ₑ ^ s ∂μ) = ∫⁻ x, ENNReal.ofReal ((G x) ^ s) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [Real.eNorm_eq_ofReal (hG_nn x), ← ENNReal.ofReal_rpow_of_nonneg (hG_nn x) hs_pos.le]
      rw [heq]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hG_lintegral_lt_top.ne
    · exact hG_meas.aestronglyMeasurable
  have hae_ne0 : ∀ᵐ x : X ∂μ, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : X)]
  have hw2_memLp : MemLp (fun x => (w x) ^ 2) t μ := by
    refine hG_memLp.mono' (hw_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_ne0] with x hx0
    rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (w x) 2]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle := hdom_gen (w x) ‖x‖ 2 hpos (hw_nn x) (hg_bound ‖x‖ hpos).2 hp2_bounds.1 hp2_bounds.2
    simpa [G, hx0] using hle
  have hv_memLp : ∀ j, MemLp (fun x : X => (v (l j) ‖x‖) ^ (p (l j))) t μ := by
    intro j
    have hmeas_j : Measurable (fun x : X => (v (l j) ‖x‖) ^ (p (l j))) :=
      ((hv (l j)).2.1.comp continuous_norm.measurable).pow_const _
    refine hG_memLp.mono' hmeas_j.aestronglyMeasurable ?_
    filter_upwards [hae_ne0] with x hx0
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hv_x := (hv (l j)).2.2 ‖x‖ hpos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hv_x.1 _)]
    have hle := hdom_gen (v (l j) ‖x‖) ‖x‖ (p (l j)) hpos hv_x.1 hv_x.2
      (hp_bounds (l j)).1 (hp_bounds (l j)).2
    simpa [G, hx0] using hle
  -- Step 4: Strong L^s convergence via Dominated Convergence
  have hnormT_lim : Tendsto (fun j => normT (fun x => (v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2))
      atTop (nhds 0) := by
    let F_seq : ℕ → X → ℝ := fun j x => |(v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2| ^ s
    let bound : X → ℝ := fun x => (2 * G x) ^ s
    have hbound_int : Integrable bound μ := by
      refine ⟨(measurable_const.mul hG_meas |>.pow_const s).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (by positivity) _)]
      have heq : (fun x => ENNReal.ofReal ((2 * G x) ^ s)) =
          fun x => ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal ((G x) ^ s) := by
        ext x
        rw [Real.mul_rpow zero_le_two (hG_nn x), ENNReal.ofReal_mul (by positivity)]
      rw [heq, lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_lintegral_lt_top
    have hF_meas : ∀ j, AEStronglyMeasurable (F_seq j) μ := fun j =>
      ((((((hv (l j)).2.1.comp continuous_norm.measurable).pow_const _).sub
        (hw_meas.pow_const 2)).abs).pow_const s).aestronglyMeasurable
    have hF_bound : ∀ j, ∀ᵐ x ∂μ, ‖F_seq j x‖ ≤ bound x := by
      intro j
      filter_upwards [hae_ne0] with x hx0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hv_x := (hv (l j)).2.2 ‖x‖ hpos
      have h1 : (v (l j) ‖x‖) ^ (p (l j)) ≤ G x := by
        have := hdom_gen (v (l j) ‖x‖) ‖x‖ (p (l j)) hpos hv_x.1 hv_x.2
          (hp_bounds (l j)).1 (hp_bounds (l j)).2
        simpa [G, hx0] using this
      have h2 : (w x) ^ 2 ≤ G x := by
        rw [← Real.rpow_natCast (w x) 2]
        have := hdom_gen (w x) ‖x‖ 2 hpos (hw_nn x) (hg_bound ‖x‖ hpos).2
          hp2_bounds.1 hp2_bounds.2
        simpa [G, hx0] using this
      have habs : |(v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2| ≤ 2 * G x := by
        have hnn1 : 0 ≤ (v (l j) ‖x‖) ^ (p (l j)) := Real.rpow_nonneg hv_x.1 _
        have hnn2 : 0 ≤ (w x) ^ 2 := sq_nonneg _
        rw [abs_le]; constructor <;> linarith
      dsimp [F_seq, bound]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) habs hs_pos.le
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun j => F_seq j x) atTop (nhds 0) := by
      filter_upwards [hae_conv, hae_ne0] with x hx_conv hx0
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hp_sub : Tendsto (fun j => p (l j)) atTop (nhds 2) := hp_lim.comp hl_mono.tendsto_atTop
      have hrpow_lim : Tendsto (fun j => (v (l j) ‖x‖) ^ (p (l j))) atTop (nhds ((w x) ^ (2 : ℝ))) :=
        TfcV2K1.tendsto_rpow_nonneg zero_lt_two (fun j => ((hv (l j)).2.2 ‖x‖ hpos).1) hx_conv hp_sub
      have hsub : Tendsto (fun j => (v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2) atTop (nhds 0) := by
        have h2 : (w x) ^ (2 : ℝ) = (w x) ^ (2 : ℕ) := Real.rpow_natCast (w x) 2
        rw [h2] at hrpow_lim
        simpa using hrpow_lim.sub (tendsto_const_nhds (x := (w x) ^ (2 : ℕ)))
      have habs := hsub.abs
      have hpow : Tendsto (fun j => |(v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2| ^ s) atTop
          (nhds ((0 : ℝ) ^ s)) :=
        (Real.continuous_rpow_const hs_pos.le).continuousAt.tendsto.comp habs
      simpa [F_seq, Real.zero_rpow hs_pos.ne'] using hpow
    have hint_lim : Tendsto (fun j => ∫ x, F_seq j x ∂μ) atTop (nhds 0) := by
      have h := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
      simpa using h
    have hnormT_eq : ∀ j, normT (fun x => (v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2) =
        (∫ x, F_seq j x ∂μ) ^ (1 / s) := by
      intro j
      dsimp [normT]
      rw [eLpNorm_eq_eLpNorm' ht_ne0 ht_neTop, eLpNorm', ht_toReal]
      · have hF_nn : ∀ x, 0 ≤ F_seq j x := fun x => Real.rpow_nonneg (abs_nonneg _) _
        have hF_int : Integrable (F_seq j) μ :=
          hbound_int.mono' (hF_meas j) (hF_bound j)
        have hl : (∫⁻ x, ‖(v (l j) ‖x‖) ^ (p (l j)) - (w x) ^ 2‖ₑ ^ s ∂μ) =
            ENNReal.ofReal (∫ x, F_seq j x ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)]
          refine lintegral_congr fun x => ?_
          dsimp [F_seq]
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs_pos.le]
        rw [hl, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg hF_nn)]
      · exact ((((hv (l j)).2.1.comp continuous_norm.measurable).pow_const _).sub
          (hw_meas.pow_const 2)).aestronglyMeasurable
    simp_rw [hnormT_eq]
    have h1 : Tendsto (fun j => (∫ x, F_seq j x ∂μ) ^ (1 / s)) atTop (nhds ((0 : ℝ) ^ (1 / s))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp hint_lim
    rwa [Real.zero_rpow (by positivity)] at h1
  exact ⟨l, w, hl_mono, hw_meas, ae_of_all _ hw_nn, hae_conv, hw2_memLp, hv_memLp, hnormT_lim⟩

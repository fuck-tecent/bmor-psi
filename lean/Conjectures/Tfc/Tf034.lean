import Mathlib
import Conjectures.Tfc.Tf032.Minimizer
import Conjectures.Tfc.Tf034.HighQComparison
import Conjectures.Tfc.Tf034.Case1CompactMiddle
import Conjectures.Tfc.Tf034.Case2JointCorner

open MeasureTheory Set Filter
open scoped Topology

set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.Tf034 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → ∃ d : ℝ, 0 < d ∧ ∀ p q : ℝ, 2 < p → p < 2+d → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → target N α p q) := by
  classical
  intro target N α hN hα ha
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haN : α < (N : ℝ) := (lt_min_iff.mp ha).2
  have hNa : 0 < (N : ℝ) + α := by linarith
  have hexist : ∀ p q : ℝ, 2 < p → 2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
      ∃ u : EuclideanSpace ℝ (Fin N) → ℝ, Tf031Proof.Transfer031.Strict.target N α p q u := by
    intro p q hp hq
    have hadm : TfcTf000.Parameters.IsAdmissible ⟨N, α, p, q⟩ := by
      refine ⟨hN, hα, haN, ?_, hq⟩
      change ((N : ℝ) + α) / (N : ℝ) < p
      exact lt_trans ((div_lt_iff₀ hNpos).mpr (by linarith)) hp
    obtain ⟨u, hu⟩ := TF32.exists_ground hadm hp
    exact ⟨u, Tf031Proof.Transfer031.Strict.target_of_ground hu⟩
  let uniq : ℝ → ℝ → Prop := fun p q =>
    ∀ u v : EuclideanSpace ℝ (Fin N) → ℝ,
      Tf031Proof.Transfer031.Strict.target N α p q u →
      Tf031Proof.Transfer031.Strict.target N α p q v →
      ∃ a : EuclideanSpace ℝ (Fin N), ∀ᵐ x ∂MeasureTheory.volume, u x = v (x - a)
  suffices huniq_all : ∃ d : ℝ, 0 < d ∧ ∀ p q : ℝ, 2 < p → p < 2 + d →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q → uniq p q by
    obtain ⟨d, hd, hU⟩ := huniq_all
    exact ⟨d, hd, fun p q hp hp' hq => ⟨hexist p q hp hq, hU p q hp hp' hq⟩⟩
  by_contra hno
  push Not at hno
  let d0 : ℝ := α / (2 * (N : ℝ))
  have hd0 : 0 < d0 := by unfold d0; positivity
  let r0 : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let Qmax : ℝ := 4 - α / (N : ℝ)
  have hQmax_lt : Qmax < 4 := by
    have hdiv : 0 < α / (N : ℝ) := div_pos hα hNpos
    dsimp only [Qmax]; linarith
  have hex_seq : ∀ j : ℕ, ∃ p q : ℝ,
      2 < p ∧ p < 2 + min d0 (1 / ((j : ℝ) + 1)) ∧
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q ∧ ¬ uniq p q := by
    intro j
    have hδ : 0 < min d0 (1 / ((j : ℝ) + 1)) := lt_min hd0 (by positivity)
    exact hno _ hδ
  choose p q hp_gt hp_lt hq_gt hnot_uniq using hex_seq
  have hp_lim : Tendsto p atTop (𝓝 2) := by
    have hupper : Tendsto (fun j : ℕ => (2 : ℝ) + 1 / ((j : ℝ) + 1)) atTop (𝓝 2) := by
      have h0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun j => (hp_gt j).le)
      (Eventually.of_forall fun j => ?_)
    have h1 := (hp_lt j).le
    have h2 : min d0 (1 / ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) := min_le_right _ _
    linarith
  have hq_mem : ∀ j : ℕ, q j ∈ Set.Icc r0 Qmax := by
    intro j
    constructor
    · have h1 : r0 < 2 * (N : ℝ) * p j / ((N : ℝ) + α) := by
        dsimp only [r0]
        apply div_lt_div_of_pos_right _ hNa
        nlinarith [hp_gt j]
      exact (h1.trans (hq_gt j)).le
    · have hq_lt_hi : q j < p j * (2 - α / (N : ℝ)) := by
        by_contra hge
        push Not at hge
        have hsec := TF32.sector Tf034HighQ.unique N α (p j) (q j) hN hα haN (hp_gt j) hge
        exact hnot_uniq j hsec.2
      have hp_d0 : p j < 2 + d0 := lt_of_lt_of_le (hp_lt j) (by linarith [min_le_left d0 (1 / ((j : ℝ) + 1))])
      have hfac_pos : 0 < 2 - α / (N : ℝ) := by
        have : α / (N : ℝ) < 1 := (div_lt_one hNpos).mpr haN
        linarith
      have hprod : (2 + d0) * (2 - α / (N : ℝ)) ≤ Qmax := by
        dsimp only [d0, Qmax]
        have hsq : 0 ≤ α ^ (2 : ℕ) / (2 * (N : ℝ) ^ (2 : ℕ)) := by positivity
        have hid : Qmax - (2 + α / (2 * (N : ℝ))) * (2 - α / (N : ℝ)) =
            α ^ (2 : ℕ) / (2 * (N : ℝ) ^ (2 : ℕ)) := by
          dsimp only [Qmax]; field_simp [hNpos.ne']; ring
        linarith
      exact (hq_lt_hi.trans ((mul_lt_mul_of_pos_right hp_d0 hfac_pos).trans_le hprod)).le
  obtain ⟨q₀, hq₀_mem, φ, hφ, hq_sub⟩ := isCompact_Icc.tendsto_subseq hq_mem
  have hp_sub : Tendsto (p ∘ φ) atTop (𝓝 2) := hp_lim.comp hφ.tendsto_atTop
  rcases hq₀_mem.1.eq_or_lt with hq₀_eq | hq₀_gt
  · have hex_pair : ∀ j : ℕ, ∃ u₁ u₂ : Tf034Case2.Euc N → ℝ,
        TF022Prior.HardCap.frozenGround N α (p (φ j)) (q (φ j)) u₁ ∧
        TF022Prior.HardCap.frozenGround N α (p (φ j)) (q (φ j)) u₂ ∧
        ¬ (∃ a : Tf034Case2.Euc N, ∀ᵐ x ∂MeasureTheory.volume, u₁ x = u₂ (x - a)) := by
      intro j
      have hnt := hnot_uniq (φ j)
      dsimp only [uniq] at hnt
      push Not at hnt
      rcases hnt with ⟨u₁, u₂, hu₁, hu₂, hne⟩
      exact ⟨u₁, u₂, hu₁, hu₂, fun ⟨a, ha'⟩ => hne a (ha'.mono fun _ h => not_not.mpr h)⟩
    choose u₁ u₂ hu₁ hu₂ hne using hex_pair
    have hq_sub' : Tendsto (q ∘ φ) atTop (𝓝 r0) := by rwa [hq₀_eq]
    exact Tf034Case2.joint_critical_corner_contradiction hN hα ha
      (fun j => hp_gt (φ j)) hp_sub (fun j => hq_gt (φ j)) hq_sub' hu₁ hu₂ hne
  · have hq₀_lt4 : q₀ < 4 := lt_of_le_of_lt hq₀_mem.2 hQmax_lt
    obtain ⟨δ, hδ, hmid⟩ := Tf034Case1.compact_middle_nhds hN hα ha hq₀_gt hq₀_lt4
    have hp_ev : ∀ᶠ j in atTop, p (φ j) < 2 + δ :=
      hp_sub.eventually (Iio_mem_nhds (by linarith))
    have hq_ev : ∀ᶠ j in atTop, |q (φ j) - q₀| < δ := by
      filter_upwards [Metric.tendsto_nhds.mp hq_sub δ hδ] with j hj
      simpa only [Function.comp_def, Real.dist_eq] using hj
    obtain ⟨j, hpj, hqj⟩ := (hp_ev.and hq_ev).exists
    exact hnot_uniq (φ j) (hmid (p (φ j)) (q (φ j)) (hp_gt (φ j)) hpj hqj)

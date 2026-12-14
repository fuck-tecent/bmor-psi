import Mathlib
import Conjectures.Tfc.Tf023.MomentContradiction
import Conjectures.Tfc.Tf023.WeightedCompactness

open MeasureTheory Set Filter TF022Prior TfcTf023
open scoped Topology

theorem Conjectures.Tfc.Tf023 : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → q < (2 * (N : ℝ) * p / ((N : ℝ) + α))+d → target N α p q) := by
  classical
  intro target N α p hN hα0 hαn hp
  let r : ℝ := 2 * (N : ℝ) * p / ((N : ℝ) + α)
  by_contra hno
  push Not at hno
  have hbad : ∀ d : ℝ, 0 < d → ∃ q : ℝ, r < q ∧ q < r + d ∧ ¬ target N α p q := fun d hd => hno d hd
  let Bad := {x : ℝ // r < x ∧ ¬ target N α p x}
  have hex0 : ∃ q : ℝ, r < q ∧ q < r + 1 ∧ ¬ target N α p q := hbad 1 zero_lt_one
  let b0 : Bad := ⟨Classical.choose hex0, (Classical.choose_spec hex0).1, (Classical.choose_spec hex0).2.2⟩
  let step : ℕ → Bad → Bad := fun j b =>
    let d : ℝ := min (b.1 - r) (1 / ((j : ℝ) + 2))
    have hd : 0 < d := lt_min (sub_pos.mpr b.2.1) (by positivity)
    have hex := hbad d hd
    ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩
  let seq : ℕ → Bad := fun j => Nat.rec b0 step j
  let q : ℕ → ℝ := fun j => (seq j).1
  have hqr : ∀ j, r < q j := fun j => (seq j).2.1
  have hnot_target : ∀ j, ¬ target N α p (q j) := fun j => (seq j).2.2
  have hq_succ_lt : ∀ j, q (j + 1) < q j ∧ q (j + 1) < r + 1 / ((j : ℝ) + 2) := by
    intro j
    let b := seq j
    let d : ℝ := min (b.1 - r) (1 / ((j : ℝ) + 2))
    have hd : 0 < d := lt_min (sub_pos.mpr b.2.1) (by positivity)
    have hlt : q (j + 1) < r + d := (Classical.choose_spec (hbad d hd)).2.1
    constructor
    · have : d ≤ b.1 - r := min_le_left _ _
      change q (j + 1) < b.1; linarith
    · have : d ≤ 1 / ((j : ℝ) + 2) := min_le_right _ _
      linarith
  have hq_anti : Antitone q := antitone_nat_of_succ_le fun j => (hq_succ_lt j).1.le
  have hq_lim : Tendsto q atTop (𝓝 r) := by
    have hupper : Tendsto (fun j : ℕ => r + 1 / ((j : ℝ) + 1)) atTop (𝓝 r) := by
      have h0 : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun j => (hqr j).le) ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    cases j with
    | zero => omega
    | succ k =>
      have h1 := (hq_succ_lt k).2.le
      have h2 : ((k : ℝ) + 2) = (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
      rwa [h2] at h1
  have hex_pair : ∀ j, ∃ u₁ u₂ : Euc N → ℝ,
      HardCap.frozenGround N α p (q j) u₁ ∧
      HardCap.frozenGround N α p (q j) u₂ ∧
      ¬ (∃ a : Euc N, ∀ᵐ x ∂volume, u₁ x = u₂ (x - a)) := by
    intro j
    have hnt := hnot_target j
    dsimp only [target] at hnt
    push Not at hnt
    rcases hnt with ⟨u₁, u₂, hu₁, hu₂, hne⟩
    exact ⟨u₁, u₂, hu₁, hu₂, fun ⟨a, ha⟩ => hne a (ha.mono fun _ h => not_not.mpr h)⟩
  choose u₁ u₂ hu₁ hu₂ hne using hex_pair
  obtain ⟨D⟩ := build_alignedData hN hα0 hαn hp hq_anti hqr hq_lim hu₁ hu₂
  obtain ⟨L⟩ := extract_weighted_limit hN hα0 hαn hp hqr hq_lim hne D
  exact moment_contradiction hN hα0 hαn hp hq_anti hqr hq_lim hu₂ D L

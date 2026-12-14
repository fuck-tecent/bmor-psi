import Mathlib
import Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation.Divergence

open MeasureTheory

theorem Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation : (letI := Classical.propDecidable;
∀ (ψ : ℕ → ℝ),
  (∀ q : ℕ, 0 ≤ ψ q) →
  (∀ q1 q2 : ℕ, 1 ≤ q1 → q1 ≤ q2 → ψ q2 ≤ ψ q1) →
  (∀ M : ℝ, ∃ N : ℕ, M ≤ Finset.sum (Finset.Icc 1 N) ψ) →
  MeasureTheory.volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    Set.Finite {q : ℕ | 1 ≤ q ∧ ∃ a : ℤ, |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)}} = 0) := by
  classical
  intro ψ hpos hmono hbound
  let f := fun q : ℕ => ψ (max 1 q)
  have hf (q : ℕ) (hq : 1 ≤ q) : f q = ψ q := by simp [f, max_eq_right hq]
  have hanti : Antitone f := fun _ _ hij =>
    hmono _ _ (le_max_left _ _) (max_le_max_left 1 hij)
  have hnonsum : ¬ Summable (fun q : ℕ => f (q + 1)) := by
    intro hs
    let S := ∑' q : ℕ, f (q + 1)
    obtain ⟨N, hN⟩ := hbound (S + 1)
    have he : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext n; simp
    have hle := hs.sum_le_tsum (Finset.range N) (fun i _ => hpos (max 1 (i + 1)))
    change (∑ i ∈ Finset.range N, f (i + 1)) ≤ S at hle
    rw [he, Finset.sum_Ico_eq_sum_range] at hN
    simp [Nat.add_comm] at hN
    simp only [hf _ (Nat.le_add_left 1 _)] at hle
    linarith
  let W := {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧
    ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧ 1 ≤ q ∧ ∃ a : ℤ,
      |x - (a : ℝ) / (q : ℝ)| ≤ f q / (q : ℝ)}
  have hvol : volume W = 1 := Khinchin1924Aux.full_measure f (fun q => hpos _) hanti hnonsum
  have hsub : W ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.1⟩
  have hmeas : MeasurableSet W := by
    have hrep : W = Set.Icc 0 1 ∩ ⋂ Q : ℕ, ⋃ q : ℕ, ⋃ (_ : Q ≤ q ∧ 1 ≤ q), ⋃ a : ℤ,
        {x : ℝ | |x - (a : ℝ) / (q : ℝ)| ≤ f q / (q : ℝ)} := by
      ext x
      simp only [W, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_iInter, Set.mem_iUnion]
      grind
    rw [hrep]
    exact measurableSet_Icc.inter (MeasurableSet.iInter fun Q =>
      MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun a => isClosed_le
          (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const |>.measurableSet)
  have hzero : volume (Set.Icc (0 : ℝ) 1 \ W) = 0 := by
    rw [measure_sdiff hsub hmeas.nullMeasurableSet (by simp [hvol]), hvol]
    simp
  apply measure_mono_null _ hzero
  intro x hx
  refine ⟨⟨hx.1, hx.2.1⟩, ?_⟩
  intro hxW
  apply Set.not_infinite.mpr hx.2.2
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨q, hq, hqpos, a, ha⟩ := hxW.2.2 (n + 1)
  exact ⟨q, ⟨hqpos, a, (hf q hqpos) ▸ ha⟩, hq⟩

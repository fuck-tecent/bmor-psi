import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Erdos.TnormResiduumAdjunction : (∀ op : ℝ → ℝ → ℝ, (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → op a b ∈ Set.Icc (0 : ℝ) 1) → (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → op a b = op b a) → (∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → op (op a b) c = op a (op b c)) → (∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → a ≤ b → op a c ≤ op b c) → (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → op a 1 = a) → (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → ∀ S : Set ℝ, S ⊆ Set.Icc (0 : ℝ) 1 → S.Nonempty → op a (sSup S) = sSup (op a '' S)) → let res (a b : ℝ) : ℝ := sSup {c : ℝ | c ∈ Set.Icc (0 : ℝ) 1 ∧ op c a ≤ b}; (∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → (op c a ≤ b ↔ c ≤ res a b)) ∧ (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → (res a b = 1 ↔ a ≤ b))) := by
  intro op hclosed hcomm _hassoc hmono hone hsup res
  have hzero_mem : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      (0 : ℝ) ∈ {c : ℝ | c ∈ Set.Icc (0 : ℝ) 1 ∧ op c a ≤ b} := by
    intro a b ha hb
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨h0, ?_⟩
    have hle1 : op 0 a ≤ op 0 1 := by
      rw [hcomm 0 a h0 ha, hcomm 0 1 h0 h1]
      exact hmono a 1 0 ha h1 h0 ha.2
    rw [hone 0 h0] at hle1
    exact hle1.trans hb.1
  have hbdd : ∀ a b : ℝ, BddAbove {c : ℝ | c ∈ Set.Icc (0 : ℝ) 1 ∧ op c a ≤ b} := by
    intro a b
    exact ⟨1, fun c hc => hc.1.2⟩
  have hres_mem : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      res a b ∈ {c : ℝ | c ∈ Set.Icc (0 : ℝ) 1 ∧ op c a ≤ b} := by
    intro a b ha hb
    let S : Set ℝ := {c : ℝ | c ∈ Set.Icc (0 : ℝ) 1 ∧ op c a ≤ b}
    have hne : S.Nonempty := ⟨0, hzero_mem a b ha hb⟩
    have hsub : S ⊆ Set.Icc (0 : ℝ) 1 := fun c hc => hc.1
    have hres_Icc : res a b ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_csSup (hbdd a b) (hzero_mem a b ha hb), ?_⟩
      exact csSup_le hne (fun c hc => hc.1.2)
    refine ⟨hres_Icc, ?_⟩
    rw [hcomm (res a b) a hres_Icc ha]
    change op a (sSup S) ≤ b
    rw [hsup a ha S hsub hne]
    refine csSup_le (hne.image (op a)) ?_
    rintro y ⟨c, hc, rfl⟩
    rw [hcomm a c ha hc.1]
    exact hc.2
  have hadj : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 →
      (op c a ≤ b ↔ c ≤ res a b) := by
    intro a b c ha hb hc
    constructor
    · intro hca
      exact le_csSup (hbdd a b) ⟨hc, hca⟩
    · intro hcle
      have hrm := hres_mem a b ha hb
      exact (hmono c (res a b) a hc hrm.1 ha hcle).trans hrm.2
  refine ⟨hadj, ?_⟩
  intro a b ha hb
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrm := (hres_mem a b ha hb).1
  constructor
  · intro heq
    have h1le : (1 : ℝ) ≤ res a b := by linarith
    have hop : op 1 a ≤ b := (hadj a b 1 ha hb h1).mpr h1le
    rw [hcomm 1 a h1 ha, hone a ha] at hop
    exact hop
  · intro hab
    have hop : op 1 a ≤ b := by
      rw [hcomm 1 a h1 ha, hone a ha]
      exact hab
    have h1le : (1 : ℝ) ≤ res a b := (hadj a b 1 ha hb h1).mp hop
    linarith [hrm.2]

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Erdos.TnormIdempotentGap : (∀ op : ℝ → ℝ → ℝ, (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → op a b ∈ Set.Icc (0 : ℝ) 1) → (∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → op a b = op b a) → (∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → op (op a b) c = op a (op b c)) → (∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → a ≤ b → op a c ≤ op b c) → (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → op a 1 = a) → (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → ∀ S : Set ℝ, S ⊆ Set.Icc (0 : ℝ) 1 → S.Nonempty → op a (sSup S) = sSup (op a '' S)) → ((∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → op a b = min a b) ↔ (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → op a a = a)) ∧ (∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → let ac : ℝ := sSup {e : ℝ | e ∈ Set.Icc (0 : ℝ) 1 ∧ e ≤ c ∧ op e e = e}; ac ∈ Set.Icc (0 : ℝ) 1 ∧ op ac ac = ac ∧ (op c c ≠ c → ac < c))) := by
  intro op hclosed hcomm _hassoc hmono hone _hsup
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · constructor
    · intro hmin a ha
      rw [hmin a a ha ha, min_self]
    · intro hidem a b ha hb
      rcases le_total a b with hab | hba
      · have h_upper : op a b ≤ a := by
          calc
            op a b = op b a := hcomm a b ha hb
            _ ≤ op 1 a := hmono b 1 a hb h1 ha hb.2
            _ = op a 1 := hcomm 1 a h1 ha
            _ = a := hone a ha
        have h_lower : a ≤ op a b := by
          calc
            a = op a a := (hidem a ha).symm
            _ = op a a := rfl
            _ ≤ op a b := by
              rw [hcomm a a ha ha, hcomm a b ha hb]
              exact hmono a b a ha hb ha hab
        rw [min_eq_left hab]
        linarith
      · have h_upper : op a b ≤ b := by
          calc
            op a b ≤ op 1 b := hmono a 1 b ha h1 hb ha.2
            _ = op b 1 := hcomm 1 b h1 hb
            _ = b := hone b hb
        have h_lower : b ≤ op a b := by
          calc
            b = op b b := (hidem b hb).symm
            _ ≤ op a b := hmono b a b hb ha hb hba
        rw [min_eq_right hba]
        linarith
  · intro c hc ac
    let E : Set ℝ := {e : ℝ | e ∈ Set.Icc (0 : ℝ) 1 ∧ e ≤ c ∧ op e e = e}
    have h0_idem : op 0 0 = 0 := by
      have hnn : 0 ≤ op 0 0 := (hclosed 0 0 h0 h0).1
      have hle : op 0 0 ≤ 0 := by
        calc
          op 0 0 ≤ op 0 1 := by
            rw [hcomm 0 0 h0 h0, hcomm 0 1 h0 h1]
            exact hmono 0 1 0 h0 h1 h0 zero_le_one
          _ = 0 := hone 0 h0
      linarith
    have h0E : (0 : ℝ) ∈ E := ⟨h0, hc.1, h0_idem⟩
    have hne : E.Nonempty := ⟨0, h0E⟩
    have hbdd : BddAbove E := ⟨c, fun e he => he.2.1⟩
    have hac_ge0 : 0 ≤ ac := le_csSup hbdd h0E
    have hac_lec : ac ≤ c := csSup_le hne (fun e he => he.2.1)
    have hac_Icc : ac ∈ Set.Icc (0 : ℝ) 1 := ⟨hac_ge0, hac_lec.trans hc.2⟩
    have hac_idem : op ac ac = ac := by
      have h_up : op ac ac ≤ ac := by
        calc
          op ac ac ≤ op ac 1 := by
            rw [hcomm ac ac hac_Icc hac_Icc, hcomm ac 1 hac_Icc h1]
            exact hmono ac 1 ac hac_Icc h1 hac_Icc hac_Icc.2
          _ = ac := hone ac hac_Icc
      have h_lo : ac ≤ op ac ac := by
        refine csSup_le hne ?_
        intro e he
        have he_le_ac : e ≤ ac := le_csSup hbdd he
        calc
          e = op e e := he.2.2.symm
          _ ≤ op ac e := hmono e ac e he.1 hac_Icc he.1 he_le_ac
          _ = op e ac := hcomm ac e hac_Icc he.1
          _ ≤ op ac ac := hmono e ac ac he.1 hac_Icc hac_Icc he_le_ac
      linarith
    refine ⟨hac_Icc, hac_idem, ?_⟩
    intro hne_c
    refine lt_of_le_of_ne hac_lec ?_
    intro heq
    rw [← heq] at hne_c
    exact hne_c hac_idem

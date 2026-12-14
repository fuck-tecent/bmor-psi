import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace Conjectures.CaccettaHaggkvist.CloneGapAmplification_aux

theorem main_proof : ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let CloneWalk : Rel → ℕ → Clone → Clone → Prop := fun A m u v => ∃ f : ℕ → Clone, f 0 = u ∧ f m = v ∧ ∀ i < m, Lex A (f i) (f (i+1))
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (2 ≤ k → ∀ A r, Prem A r → Fintype.card V ≤ k*r → Avoid A → (∀ p m, 0 < m → m ≤ k → ¬ CloneWalk A m p p) ∧ ∀ p, Fintype.card Clone < k * (Finset.univ.filter (Lex A p)).card) := by
  classical
  intro k V _ _
  dsimp only
  intro hk A r ⟨hr, hirr, hdeg⟩ hcard hAvoid
  constructor
  · rintro p m hm0 hmk ⟨f, hf0, hfm, hfstep⟩
    -- Either some step moves in V (then compress constant runs to get a closed walk in V of length 1..m)
    -- or all steps stay at p.1 (then second coord advances by m mod (k+1), impossible for 1 ≤ m ≤ k)
    by_cases hall : ∀ i < m, (f i).1 = (f (i + 1)).1
    · have hval : ∀ i ≤ m, (f i).2.val = ((f 0).2.val + i) % (k + 1) := by
        intro i hi
        induction i with
        | zero =>
          simp only [Nat.add_zero]
          exact (Nat.mod_eq_of_lt (f 0).2.isLt).symm
        | succ n ih =>
          have hn : n < m := by omega
          have hstep := hfstep n hn
          have heq1 : (f n).1 = (f (n + 1)).1 := hall n hn
          have hstep2 : (f (n + 1)).2.val = ((f n).2.val + 1) % (k + 1) := by
            rcases hstep with hA | ⟨_, h2⟩
            · rw [heq1] at hA
              exact (hirr _ hA).elim
            · exact h2
          rw [hstep2, ih (by omega)]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hm := hval m (le_refl m)
      rw [hf0, hfm] at hm
      have hp : p.2.val < k + 1 := p.2.isLt
      have hcontra : p.2.val ≠ (p.2.val + m) % (k + 1) := by
        by_cases hlt : p.2.val + m < k + 1
        · rw [Nat.mod_eq_of_lt hlt]
          omega
        · have hlt2 : p.2.val + m - (k + 1) < k + 1 := by omega
          have hmod : (p.2.val + m) % (k + 1) = p.2.val + m - (k + 1) := by
            have hsub : p.2.val + m = (p.2.val + m - (k + 1)) + (k + 1) := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          omega
      exact hcontra hm
    · -- Compress consecutive equal first coordinates along f 0 .. f m
      -- Prove by strong induction on j ≤ m that there exists l ≤ j and a walk g of length l from (f 0).1 to (f j).1
      -- with l > 0 whenever ∃ i < j, (f i).1 ≠ (f (i+1)).1
      have hcomp : ∀ j ≤ m, ∃ l, l ≤ j ∧
          (∃ g : ℕ → V, g 0 = (f 0).1 ∧ g l = (f j).1 ∧ ∀ i < l, A (g i) (g (i + 1))) ∧
          ((∃ i < j, (f i).1 ≠ (f (i + 1)).1) → 0 < l) := by
        intro j hj
        induction j with
        | zero =>
          refine ⟨0, le_refl 0, ⟨fun _ => (f 0).1, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩, ?_⟩
          rintro ⟨i, hi, _⟩
          omega
        | succ n ih =>
          rcases ih (by omega) with ⟨l, hln, ⟨g, hg0, hgl, hgA⟩, hpos⟩
          have hn : n < m := by omega
          rcases hfstep n hn with hA | ⟨heq1, _⟩
          · let g' : ℕ → V := fun i => if i ≤ l then g i else (f (n + 1)).1
            refine ⟨l + 1, by omega, ⟨g', ?_, ?_, ?_⟩, fun _ => by omega⟩
            · simp [g', hg0]
            · simp [g']
            · intro i hi
              by_cases hilt : i < l
              · have hle1 : i ≤ l := by omega
                have hle2 : i + 1 ≤ l := by omega
                simp only [g', hle1, hle2, ↓reduceIte]
                exact hgA i hilt
              · have hieq : i = l := by omega
                rw [hieq]
                simp only [g', le_refl, ↓reduceIte, show ¬ (l + 1 ≤ l) by omega]
                rw [hgl]
                exact hA
          · refine ⟨l, by omega, ⟨g, hg0, hgl.trans heq1, hgA⟩, ?_⟩
            rintro ⟨i, hi, hne⟩
            apply hpos
            by_cases hin : i < n
            · exact ⟨i, hin, hne⟩
            · have hieq : i = n := by omega
              subst hieq
              exact (hne heq1).elim
      rcases hcomp m (le_refl m) with ⟨l, hlm, hwalk, hpos⟩
      have hex : ∃ i < m, (f i).1 ≠ (f (i + 1)).1 := by
        by_contra hno
        apply hall
        intro i hi
        by_contra hne
        exact hno ⟨i, hi, hne⟩
      have hl0 : 0 < l := hpos hex
      rw [hf0, hfm] at hwalk
      exact hAvoid p.1 l hl0 (by omega) hwalk
  · intro p
    let S : Finset (V × Fin (k + 1)) := Finset.univ.filter (fun q : V × Fin (k + 1) => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k + 1)))
    let S1 : Finset (V × Fin (k + 1)) := (Finset.univ.filter (A p.1)) ×ˢ (Finset.univ : Finset (Fin (k + 1)))
    let q0 : V × Fin (k + 1) := (p.1, ⟨(p.2.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)
    have hsub1 : S1 ⊆ S := by
      intro q hq
      simp only [S1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hq
    have hq0S : q0 ∈ S := by
      simp [S, q0]
    have hq0not : q0 ∉ S1 := by
      simp only [S1, q0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hirr p.1
    have hsub : insert q0 S1 ⊆ S := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · exact hq0S
      · exact hsub1 hq1
    have hScard : (Finset.univ.filter (A p.1)).card * (k + 1) + 1 ≤ S.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hq0not, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hdegp : r ≤ (Finset.univ.filter (A p.1)).card := hdeg p.1
    have hmul1 : r * (k + 1) + 1 ≤ S.card := by
      have := Nat.mul_le_mul_right (k + 1) hdegp
      omega
    have hVcard : Fintype.card (V × Fin (k + 1)) = Fintype.card V * (k + 1) := by
      rw [Fintype.card_prod, Fintype.card_fin]
    have hmul2 : Fintype.card V * (k + 1) ≤ (k * r) * (k + 1) :=
      Nat.mul_le_mul_right (k + 1) hcard
    have hmul3 : k * (r * (k + 1) + 1) ≤ k * S.card :=
      Nat.mul_le_mul_left k hmul1
    have hcalc : (k * r) * (k + 1) + k = k * (r * (k + 1) + 1) := by ring
    change Fintype.card (V × Fin (k + 1)) < k * S.card
    omega

end Conjectures.CaccettaHaggkvist.CloneGapAmplification_aux

theorem Conjectures.CaccettaHaggkvist.CloneGapAmplification : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let CloneWalk : Rel → ℕ → Clone → Clone → Prop := fun A m u v => ∃ f : ℕ → Clone, f 0 = u ∧ f m = v ∧ ∀ i < m, Lex A (f i) (f (i+1))
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (2 ≤ k → ∀ A r, Prem A r → Fintype.card V ≤ k*r → Avoid A → (∀ p m, 0 < m → m ≤ k → ¬ CloneWalk A m p p) ∧ ∀ p, Fintype.card Clone < k * (Finset.univ.filter (Lex A p)).card)) :=
  Conjectures.CaccettaHaggkvist.CloneGapAmplification_aux.main_proof

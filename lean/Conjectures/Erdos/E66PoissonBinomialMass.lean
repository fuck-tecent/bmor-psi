import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma real_prod_le_one {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hm := mul_le_mul ha1 hs1 hs0 (by linarith)
    linarith

theorem Conjectures.Erdos.E66PoissonBinomialMass : (by
  classical
  exact ∀ (α : Type) (A : Finset α) (p : α → ℝ) (P : ℝ) (r : ℕ),
    0 ≤ P → P ≤ 1 → (∀ i ∈ A, 0 ≤ p i ∧ p i ≤ P) →
    let m := ∑ i ∈ A, p i
    (∏ i ∈ A, (1 - p i)) * (∏ k ∈ Finset.range r, max 0 (m - (k : ℝ) * P)) ≤
      (Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard r,
        (∏ i ∈ S, p i) * (∏ i ∈ A \ S, (1 - p i))) := by
  classical
  intro α A p P r hP0 hP1 hp m
  have hp_nonneg : ∀ i ∈ A, 0 ≤ p i := fun i hi => (hp i hi).1
  have hp_le1 : ∀ i ∈ A, p i ≤ 1 := fun i hi => le_trans (hp i hi).2 hP1
  have h1mp_nonneg : ∀ i ∈ A, 0 ≤ 1 - p i := fun i hi => by linarith [hp_le1 i hi]
  have h1mp_le1 : ∀ i ∈ A, 1 - p i ≤ 1 := fun i hi => by linarith [hp_nonneg i hi]
  have hcore : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, max 0 (m - (j : ℝ) * P)) ≤
        (Nat.factorial k : ℝ) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      have hdouble :
          ((k : ℝ) + 1) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i =
            ∑ S ∈ A.powersetCard k, (∏ i ∈ S, p i) * ∑ j ∈ A \ S, p j := by
        have hlhs :
            ((k : ℝ) + 1) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i =
              ∑ x ∈ (A.powersetCard (k + 1)).sigma (fun T => T), ∏ i ∈ x.1, p i := by
          rw [Finset.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro T hT
          have hTcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
          dsimp only
          rw [Finset.sum_const, nsmul_eq_mul, hTcard]
          push_cast
          rfl
        have hrhs :
            ∑ S ∈ A.powersetCard k, (∏ i ∈ S, p i) * ∑ j ∈ A \ S, p j =
              ∑ y ∈ (A.powersetCard k).sigma (fun S => A \ S), (∏ i ∈ y.1, p i) * p y.2 := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl ?_
          intro S _
          rw [Finset.mul_sum]
        rw [hlhs, hrhs]
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_sigma] at hx ⊢
          have hTsub : x.1 ⊆ A := (Finset.mem_powersetCard.mp hx.1).1
          have hTcard : x.1.card = k + 1 := (Finset.mem_powersetCard.mp hx.1).2
          refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset _ _) hTsub, ?_⟩, ?_⟩
          · rw [Finset.card_erase_of_mem hx.2, hTcard]
            omega
          · exact Finset.mem_sdiff.mpr ⟨hTsub hx.2, Finset.notMem_erase x.2 x.1⟩
        · intro x hx y hy hxy
          rw [Finset.mem_sigma] at hx hy
          have h2 : x.2 = y.2 := by
            have := congrArg Sigma.snd hxy
            exact this
          have h1 : x.1.erase x.2 = y.1.erase y.2 := by
            have := congrArg Sigma.fst hxy
            exact this
          have hT : x.1 = y.1 := by
            rw [← Finset.insert_erase hx.2, ← Finset.insert_erase hy.2, h1, h2]
          cases x
          cases y
          simp only at h1 h2 hT
          subst hT
          subst h2
          rfl
        · intro y hy
          rw [Finset.mem_sigma] at hy
          have hSsub : y.1 ⊆ A := (Finset.mem_powersetCard.mp hy.1).1
          have hScard : y.1.card = k := (Finset.mem_powersetCard.mp hy.1).2
          have hjA : y.2 ∈ A := (Finset.mem_sdiff.mp hy.2).1
          have hjnotS : y.2 ∉ y.1 := (Finset.mem_sdiff.mp hy.2).2
          refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma]
            refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hjA, hSsub⟩, ?_⟩,
              Finset.mem_insert_self y.2 y.1⟩
            rw [Finset.card_insert_of_notMem hjnotS, hScard]
          · dsimp only
            rw [Finset.erase_insert hjnotS]
        · intro x hx
          rw [Finset.mem_sigma] at hx
          rw [← Finset.mul_prod_erase x.1 p hx.2, mul_comm]
      have hrem : ∀ S ∈ A.powersetCard k, max 0 (m - (k : ℝ) * P) ≤ ∑ j ∈ A \ S, p j := by
        intro S hS
        have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hge0 : 0 ≤ ∑ j ∈ A \ S, p j :=
          Finset.sum_nonneg (fun j hj => hp_nonneg j (Finset.mem_sdiff.mp hj).1)
        have hsplit : (∑ j ∈ A \ S, p j) + (∑ j ∈ S, p j) = m :=
          Finset.sum_sdiff hSsub
        have hSle : ∑ j ∈ S, p j ≤ (k : ℝ) * P := by
          have h1 : ∑ j ∈ S, p j ≤ ∑ _j ∈ S, P :=
            Finset.sum_le_sum (fun j hj => (hp j (hSsub hj)).2)
          rw [Finset.sum_const, nsmul_eq_mul, hScard] at h1
          exact h1
        exact max_le hge0 (by linarith)
      have hstep :
          max 0 (m - (k : ℝ) * P) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i ≤
            ((k : ℝ) + 1) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i := by
        rw [hdouble, Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro S hS
        have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
        have hprod_nonneg : 0 ≤ ∏ i ∈ S, p i :=
          Finset.prod_nonneg (fun i hi => hp_nonneg i (hSsub hi))
        rw [mul_comm (max 0 (m - (k : ℝ) * P))]
        exact mul_le_mul_of_nonneg_left (hrem S hS) hprod_nonneg
      have hmax_nonneg : 0 ≤ max 0 (m - (k : ℝ) * P) := le_max_left _ _
      have h1 :
          (∏ j ∈ Finset.range k, max 0 (m - (j : ℝ) * P)) * max 0 (m - (k : ℝ) * P) ≤
            ((Nat.factorial k : ℝ) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i) *
              max 0 (m - (k : ℝ) * P) :=
        mul_le_mul_of_nonneg_right ih hmax_nonneg
      have h2 :
          ((Nat.factorial k : ℝ) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i) *
              max 0 (m - (k : ℝ) * P) ≤
            (Nat.factorial k : ℝ) * (((k : ℝ) + 1) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i) := by
        have hfac : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := by positivity
        have heq :
            ((Nat.factorial k : ℝ) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i) *
                max 0 (m - (k : ℝ) * P) =
              (Nat.factorial k : ℝ) * (max 0 (m - (k : ℝ) * P) * ∑ S ∈ A.powersetCard k, ∏ i ∈ S, p i) := by
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hstep hfac
      have h3 :
          (Nat.factorial k : ℝ) * (((k : ℝ) + 1) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i) =
            ((k : ℝ) + 1) * (Nat.factorial k : ℝ) * ∑ T ∈ A.powersetCard (k + 1), ∏ i ∈ T, p i := by
        ring
      linarith
  have hprodA_nonneg : 0 ≤ ∏ i ∈ A, (1 - p i) := Finset.prod_nonneg h1mp_nonneg
  have hmul := mul_le_mul_of_nonneg_left (hcore r) hprodA_nonneg
  have hstep2 :
      (∏ i ∈ A, (1 - p i)) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard r, ∏ i ∈ S, p i) ≤
        (Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard r,
          (∏ i ∈ S, p i) * (∏ i ∈ A \ S, (1 - p i)) := by
    have hrearr :
        (∏ i ∈ A, (1 - p i)) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard r, ∏ i ∈ S, p i) =
          (Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard r,
            (∏ i ∈ A, (1 - p i)) * (∏ i ∈ S, p i) := by
      rw [← Finset.mul_sum]
      ring
    rw [hrearr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum ?_
    intro S hS
    have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    have hsplit : (∏ i ∈ A \ S, (1 - p i)) * (∏ i ∈ S, (1 - p i)) = ∏ i ∈ A, (1 - p i) :=
      Finset.prod_sdiff hSsub
    have hSle1 : ∏ i ∈ S, (1 - p i) ≤ 1 :=
      real_prod_le_one S (fun i => 1 - p i)
        (fun i hi => h1mp_nonneg i (hSsub hi)) (fun i hi => h1mp_le1 i (hSsub hi))
    have hprod_p : 0 ≤ ∏ i ∈ S, p i := Finset.prod_nonneg (fun i hi => hp_nonneg i (hSsub hi))
    have hprod_rem : 0 ≤ ∏ i ∈ A \ S, (1 - p i) :=
      Finset.prod_nonneg (fun i hi => h1mp_nonneg i (Finset.mem_sdiff.mp hi).1)
    rw [← hsplit]
    have hmul_eq :
        ((∏ i ∈ A \ S, (1 - p i)) * (∏ i ∈ S, (1 - p i))) * (∏ i ∈ S, p i) =
          (∏ i ∈ S, (1 - p i)) * ((∏ i ∈ S, p i) * (∏ i ∈ A \ S, (1 - p i))) := by ring
    rw [hmul_eq]
    simpa using mul_le_mul_of_nonneg_right hSle1 (mul_nonneg hprod_p hprod_rem)
  exact le_trans hmul hstep2

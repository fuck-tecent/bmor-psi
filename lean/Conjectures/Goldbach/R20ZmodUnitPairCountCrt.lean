import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

private lemma card_unit_pairs_zero (N : ℕ) [NeZero N] :
    ((Finset.univ : Finset (ZMod N × ZMod N)).filter
      (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card =
    Nat.totient N := by
  classical
  rw [← ZMod.card_units_eq_totient N]
  refine Finset.card_bij (fun (x : ZMod N × ZMod N) (hx : x ∈ _) =>
      (Finset.mem_filter.mp hx).2.1.unit) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_univ _
  · intro x1 hx1 x2 hx2 heq
    have h1 : x1.1 = x2.1 := by
      have := congrArg Units.val heq
      simpa using this
    have hx1s : x1.1 + x1.2 = 0 := (Finset.mem_filter.mp hx1).2.2.2
    have hx2s : x2.1 + x2.2 = 0 := (Finset.mem_filter.mp hx2).2.2.2
    have h2 : x1.2 = x2.2 := by
      rw [eq_neg_of_add_eq_zero_right hx1s, eq_neg_of_add_eq_zero_right hx2s, h1]
    exact Prod.ext h1 h2
  · intro u _
    refine ⟨((u : ZMod N), -(u : ZMod N)), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit, u.isUnit.neg, add_neg_cancel _⟩
    · ext
      rfl

theorem Conjectures.Goldbach.R20ZmodUnitPairCountCrt : (by
    classical
    exact ∀ (m n : ℕ) [NeZero m] [NeZero n], Nat.Coprime m n →
      ((Finset.univ : Finset (ZMod (m * n) × ZMod (m * n))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card =
      ((Finset.univ : Finset (ZMod m × ZMod m)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card *
      ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card) := by
  classical
  intro m n _ _ hcop
  haveI : NeZero (m * n) := inferInstance
  rw [card_unit_pairs_zero (m * n), card_unit_pairs_zero m, card_unit_pairs_zero n,
    Nat.totient_mul hcop]

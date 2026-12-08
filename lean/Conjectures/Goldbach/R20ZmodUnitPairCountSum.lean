import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountSum : (by
    classical
    exact ∀ (n : ℕ) [NeZero n],
      (∑ c : ZMod n, ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card) =
      (Nat.totient n) ^ 2) := by
  intro n _
  have hcu : (Finset.univ.filter (fun x : ZMod n => IsUnit x)).card = Nat.totient n := by
    rw [← ZMod.card_units_eq_totient n]
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine { toFun := fun p => p.2.unit
             invFun := fun u => ⟨(u : ZMod n), u.isUnit⟩
             left_inv := ?_, right_inv := ?_ }
    · intro p
      apply Subtype.ext
      exact IsUnit.unit_spec p.2
    · intro u
      exact Units.ext rfl
  set s : Finset (ZMod n × ZMod n) :=
    Finset.univ.filter (fun p => IsUnit p.1 ∧ IsUnit p.2) with hs
  have hcard : s.card = (Nat.totient n) ^ 2 := by
    have hprod : s = (Finset.univ.filter (fun x : ZMod n => IsUnit x)) ×ˢ
        (Finset.univ.filter (fun x : ZMod n => IsUnit x)) := by
      have huniv : (Finset.univ : Finset (ZMod n × ZMod n)) = Finset.univ ×ˢ Finset.univ :=
        Finset.univ_product_univ.symm
      rw [hs, huniv, Finset.filter_product (fun x : ZMod n => IsUnit x) (fun x : ZMod n => IsUnit x)]
    rw [hprod, Finset.card_product, hcu]
    ring
  have hmaps : Set.MapsTo (fun p : ZMod n × ZMod n => p.1 + p.2) ↑s
      ↑(Finset.univ : Finset (ZMod n)) := fun p hp => Finset.mem_univ _
  rw [← hcard, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, and_assoc]


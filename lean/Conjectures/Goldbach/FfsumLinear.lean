import Mathlib

namespace Conjectures.Goldbach.FfsumLinear_aux

open Polynomial

abbrev K := ZMod 3
abbrev Poly := Polynomial K

noncomputable def interp (f : K → K) : Poly :=
  Lagrange.interpolate Finset.univ id f

theorem interp_eval (f : K → K) (a : K) : (interp f).eval a = f a :=
  Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) (Finset.mem_univ a)

theorem interp_lt {d : ℕ} (hd : 3 ≤ d) {p : Poly} (hp : p.Monic)
    (he : p.natDegree = d) (f : K → K) : (interp f).degree < p.degree := by
  rw [degree_eq_natDegree hp.ne_zero, he]
  have h := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := id) f (Set.injOn_id _)
  refine h.trans_le ?_
  simpa only [Finset.card_univ, K, ZMod.card] using
    (show (↑(Fintype.card K) : WithBot ℕ) ≤ ↑d by
      exact_mod_cast (show Fintype.card K ≤ d by simpa [K, ZMod.card] using hd))

abbrev Vanish (d : ℕ) :=
  {p : Poly // (p.Monic ∧ p.natDegree = d) ∧ ∀ a : K, p.eval a = 0}

abbrev Sieve (d : ℕ) (P : K → K → Prop) :=
  {p : Poly // (p.Monic ∧ p.natDegree = d) ∧ ∀ a : K, P a (p.eval a)}

noncomputable def splitEval (d : ℕ) (hd : 3 ≤ d) (P : K → K → Prop) :
    Sieve d P ≃ Vanish d × ((a : K) → {b : K // P a b}) where
  toFun p := by
    let f := fun a : K => p.val.eval a
    have h := interp_lt hd p.property.1.1 p.property.1.2 f
    refine (⟨p.val - interp f, ⟨p.property.1.1.sub_of_left h, ?_⟩, ?_⟩,
      fun a => ⟨f a, p.property.2 a⟩)
    · rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg])]
      exact p.property.1.2
    · intro a
      rw [eval_sub, interp_eval]
      exact sub_self _
  invFun z := by
    let f := fun a : K => (z.2 a).val
    have h := interp_lt hd z.1.property.1.1 z.1.property.1.2 f
    refine ⟨z.1.val + interp f, ⟨z.1.property.1.1.add_of_left h,
      (natDegree_add_eq_left_of_degree_lt h).trans z.1.property.1.2⟩, ?_⟩
    intro a
    rw [eval_add, interp_eval, z.1.property.2, zero_add]
    exact (z.2 a).property
  left_inv p := by
    apply Subtype.ext
    exact sub_add_cancel _ _
  right_inv z := by
    have hv : (fun a : K => (z.1.val + interp (fun i => (z.2 i).val)).eval a) =
        (fun i => (z.2 i).val) := by
      funext a
      rw [eval_add, interp_eval, z.1.property.2, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change z.1.val + interp _ - interp (fun a => (z.1.val + interp _).eval a) = _
      rw [hv, add_sub_cancel_right]
    · funext a
      apply Subtype.ext
      exact congrFun hv a

theorem local_card (x : K) :
    Fintype.card {b : K // b ≠ 0 ∧ b ≠ x} = if x = 0 then 2 else 1 := by
  rw [Fintype.card_subtype]
  revert x
  decide

theorem vanish_card (d : ℕ) (hd : 3 ≤ d) :
    Nat.card (Vanish d) = 3 ^ (d - 3) := by
  have all_card : Nat.card (Sieve d (fun _ _ => True)) = 3 ^ d := by
    simp only [Sieve, implies_true, and_true]
    rw [Nat.card_congr (monicEquivDegreeLT (R := K) d),
      Nat.card_congr (degreeLTEquiv K d).toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card, K, ZMod.card]
  have e : ((a : K) → {b : K // True}) ≃ (K → K) :=
    Equiv.piCongrRight (fun _ => Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [Nat.card_congr (splitEval d hd (fun _ _ => True)), Nat.card_prod,
    Nat.card_congr e, Nat.card_fun] at all_card
  have ck : Nat.card K = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [ck] at all_card
  apply Nat.mul_right_cancel (m := 3 ^ 3) (by decide)
  rw [all_card, ← pow_add, Nat.sub_add_cancel hd]

theorem values_card (H : Poly) :
    Nat.card ((a : K) → {b : K // b ≠ 0 ∧ b ≠ H.eval a}) =
      2 ^ (Finset.univ.filter (fun a => H.eval a = 0)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [local_card]
  rw [← Finset.prod_filter, Finset.prod_const]

end Conjectures.Goldbach.FfsumLinear_aux

open Conjectures.Goldbach.FfsumLinear_aux

theorem Conjectures.Goldbach.FfsumLinear : (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (ZMod 3)) => P.Monic ∧ P.natDegree = j
    ∀ n : ℕ, 4 ≤ n → ∀ H, M n H →
    ({Q | M (n-1) Q ∧ ∀ a : ZMod 3, Q.eval a ≠ 0 ∧ Q.eval a ≠ H.eval a} : Set (Polynomial (ZMod 3))).ncard =
      3^(n-4) * 2^(Finset.univ.filter (fun a => H.eval a = 0)).card) := by
  intro M n hn H _
  rw [← Nat.card_coe_set_eq]
  change Nat.card (Sieve (n - 1) (fun a b => b ≠ 0 ∧ b ≠ H.eval a)) = _
  have hd : 3 ≤ n - 1 := by omega
  rw [Nat.card_congr (splitEval (n - 1) hd _), Nat.card_prod, vanish_card _ hd,
    values_card, show n - 1 - 3 = n - 4 by omega]

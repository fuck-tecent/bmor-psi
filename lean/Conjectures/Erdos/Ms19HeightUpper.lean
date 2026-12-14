import Mathlib

open Height

private def powers₂ {K : Type} [Field K] (v : Fin 2 → K) (n : ℕ) (i : Fin (n+1)) :=
  v 0 ^ i.val * v 1 ^ (n-i.val)

private theorem powers₂_bound {K : Type} [Field K] [NumberField K] (v : Fin 2 → K) (n : ℕ) :
    logHeight (powers₂ v n) ≤ (n:ℝ) * logHeight v := by
  induction n with
  | zero => simp [logHeight_eq_zero_of_subsingleton]
  | succ n ih =>
    let a : Fin (n+1+1) → Fin 2 := fun i => if i.val = 0 then 1 else 0
    let b : Fin (n+1+1) → Fin (n+1) := fun i => ⟨i.val-1, by omega⟩
    have he : powers₂ v (n+1) = (v ∘ a) * (powers₂ v n ∘ b) := by
      funext i
      simp only [Pi.mul_apply,Function.comp_apply,powers₂,a,b]
      by_cases hi : i.val = 0
      · simp [hi,pow_succ']
      · rw [ite_eq_right hi, show n+1-i.val = n-(i.val-1) by omega, ← mul_assoc,
          ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i.val)]
    rw [he]
    refine (logHeight_mul_le _ _).trans ?_
    refine (add_le_add (logHeight_comp_le a v) ((logHeight_comp_le b _).trans ih)).trans_eq ?_
    push_cast
    ring

open Classical in
private theorem norm₂ {K : Type} [Field K] [NumberField K] (w : Fin 2 → K) :
    logHeight (if w 1 = 0 then (![1,0] : Fin 2 → K) else ![w 0 / w 1,1]) ≤
      logHeight w := by
  split
  · simpa [logHeight_eq_zero_of_subsingleton] using logHeight_nonneg w
  · rename_i hw
    have he : (![w 0 / w 1,1] : Fin 2 → K) = (w 1)⁻¹ • w := by
      funext i
      fin_cases i <;> simp [div_eq_mul_inv, mul_comm, hw]
    rw [he, logHeight_smul_eq_logHeight _ (inv_ne_zero hw)]

theorem Conjectures.Erdos.Ms19HeightUpper : (by
  classical
  exact
  ∀ (d : ℕ), 2 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  ∀ x : Option K, h (f x) ≤ d * h x + ht F + Real.log (d+1 : ℝ)) := by
  classical
  intro d _ K _ _ C lift proj eval good act h ht F _ f x
  let v := lift x
  let w := eval F v
  have hn : logHeight (lift (proj w)) ≤ logHeight w := by
    unfold proj
    split <;> rename_i hw <;> simpa [lift,hw] using norm₂ w
  have hl := logHeight_linearMap_apply_le F (powers₂ v d)
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one] at hl
  have he : w = fun i => ∑ j : Fin (d+1), F (i,j) * powers₂ v d j := by
    simp only [w,eval,powers₂,mul_assoc]
  have hu := hn.trans (he ▸ hl : logHeight w ≤ _)
  have hp : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  change logHeight (lift (proj w)) / (Module.finrank ℚ K : ℝ) ≤
    (d:ℝ) * (logHeight v / (Module.finrank ℚ K : ℝ)) +
      logHeight F / (Module.finrank ℚ K : ℝ) + Real.log (d+1 : ℝ)
  rw [div_le_iff₀ hp]
  field_simp
  linarith [powers₂_bound v d]

import Mathlib
open Finset

theorem Conjectures.TwinPrimes.F31p1WeightedHodgeKirchhoffSteinbergResidue : ((∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
   (src dst : E → V) (w : E → ℚ) (f : V → ℚ) (psi : E → ℚ),
  ((Finset.univ : Finset E).sum (fun e => w e * (f (dst e) - f (src e)) * psi e) =
    (Finset.univ : Finset V).sum (fun v =>
      f v *
        (((Finset.univ : Finset E).filter (fun e => dst e = v)).sum (fun e => w e * psi e) -
         ((Finset.univ : Finset E).filter (fun e => src e = v)).sum (fun e => w e * psi e)))) ∧
  ((∀ v : V,
      ((Finset.univ : Finset E).filter (fun e => dst e = v)).sum (fun e => w e * psi e) =
      ((Finset.univ : Finset E).filter (fun e => src e = v)).sum (fun e => w e * psi e)) →
    (Finset.univ : Finset E).sum (fun e => w e * (f (dst e) - f (src e)) * psi e) = 0 ∧
    (Finset.univ : Finset E).sum (fun e => w e * ((f (dst e) - f (src e)) + psi e) ^ 2) =
      (Finset.univ : Finset E).sum (fun e => w e * (f (dst e) - f (src e)) ^ 2) +
        (Finset.univ : Finset E).sum (fun e => w e * psi e ^ 2))) ∧
(∀ (J E : Type) [Fintype J] [DecidableEq J] [Fintype E]
   (w : E → ℚ) (psi : J → E → ℚ) (c : J → ℚ),
  (∀ i j : J, i ≠ j →
    (Finset.univ : Finset E).sum (fun e => w e * psi i e * psi j e) = 0) →
  (∀ j : J,
    (Finset.univ : Finset E).sum (fun e => w e * psi j e * psi j e) ≠ 0) →
  let phi : E → ℚ := fun e => (Finset.univ : Finset J).sum (fun j => c j * psi j e);
  (∀ k : J,
    c k = ((Finset.univ : Finset E).sum (fun e => w e * phi e * psi k e)) /
      ((Finset.univ : Finset E).sum (fun e => w e * psi k e * psi k e))) ∧
  ((Finset.univ : Finset E).sum (fun e => w e * phi e ^ 2) =
    (Finset.univ : Finset J).sum (fun k =>
      ((Finset.univ : Finset E).sum (fun e => w e * phi e * psi k e)) ^ 2 /
        ((Finset.univ : Finset E).sum (fun e => w e * psi k e * psi k e))))) ∧
(let src : Fin 6 → Fin 4 := ![0, 0, 0, 0, 1, 2];
 let dst : Fin 6 → Fin 4 := ![2, 2, 2, 1, 3, 3];
 let w : Fin 6 → ℚ := ![1, 1, 1, 1, 1 / 2, 1];
 let psi : Fin 3 → Fin 6 → ℚ :=
   ![![1, -1, 0, 0, 0, 0],
     ![1, 1, -2, 0, 0, 0],
     ![-1 / 3, -1 / 3, -1 / 3, 1, 2, -1]];
 let norms : Fin 3 → ℚ := ![2, 6, 13 / 3];
 let wInf1 : Fin 3 → ℚ := ![0, 0, -1];
 let wInfT : Fin 3 → ℚ := ![-1 / 3, -1 / 3, 1 / 9];
 let wInfT1 : Fin 3 → ℚ := ![1 / 3, -1 / 3, 1 / 9];
 let wInfT2 : Fin 3 → ℚ := ![2 / 9, 0, 0];
 let specSum : (Fin 3 → ℚ) → (Fin 3 → ℚ) → ℕ → ℕ → ℚ :=
   fun uM uN km kn =>
     (Finset.univ : Finset (Fin 3)).sum (fun j =>
       (-9 / 2 : ℚ) * (3 : ℚ) ^ (km + kn) * uM j * (-uN j) / norms j);
 (∀ j : Fin 3, ∀ v : Fin 4,
    ((Finset.univ : Finset (Fin 6)).filter (fun e => dst e = v)).sum (fun e => w e * psi j e) =
    ((Finset.univ : Finset (Fin 6)).filter (fun e => src e = v)).sum (fun e => w e * psi j e)) ∧
 (∀ i j : Fin 3,
    (Finset.univ : Finset (Fin 6)).sum (fun e => w e * psi i e * psi j e) =
      if i = j then norms i else 0) ∧
 specSum wInf1 wInf1 0 0 = 27 / 26 ∧
 specSum wInfT wInf1 1 0 = -9 / 26 ∧
 specSum wInfT wInfT 1 1 = 81 / 26 ∧
 specSum wInfT wInfT1 1 1 = -18 / 13 ∧
 specSum wInfT2 wInf1 2 0 = 0 ∧
 specSum wInfT2 wInfT 2 1 = -9 / 2 ∧
 specSum wInfT2 wInfT1 2 1 = 9 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ _ _ src dst w f psi
    have group (r : E → V) :
        (∑ v, f v * ∑ e ∈ univ.filter (fun e => r e = v), w e * psi e) =
          ∑ e, f (r e) * (w e * psi e) := by
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp
    have pairing :
        (∑ e, w e * (f (dst e) - f (src e)) * psi e) =
          ∑ v, f v * ((∑ e ∈ univ.filter (fun e => dst e = v), w e * psi e) -
            ∑ e ∈ univ.filter (fun e => src e = v), w e * psi e) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, group, group, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    refine ⟨pairing, fun h => ?_⟩
    have hz := pairing
    simp_rw [h, sub_self, mul_zero, sum_const_zero] at hz
    refine ⟨hz, ?_⟩
    conv_rhs => rw [← add_zero (_ + _), ← mul_zero 2, ← hz, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by ring
  · intro J E _ _ _ w psi c ho hd phi
    have expand (g : E → ℚ) :
        (∑ e, w e * g e * phi e) =
          ∑ j, c j * ∑ e, w e * g e * psi j e := by
      simp only [phi, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro e _
      ring
    have coef (k : J) :
        c k = (∑ e, w e * phi e * psi k e) / (∑ e, w e * psi k e * psi k e) := by
      apply (eq_div_iff (hd k)).mpr
      symm
      calc
        _ = ∑ e, w e * psi k e * phi e := by
          apply Finset.sum_congr rfl
          intro e _
          ring
        _ = _ := by
          rw [expand (psi k), Finset.sum_eq_single k]
          · intro j _ hj
            rw [ho k j (Ne.symm hj), mul_zero]
          · intro hk
            exact (hk (Finset.mem_univ k)).elim
    refine ⟨coef, ?_⟩
    calc
      _ = ∑ e, w e * phi e * phi e := by
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [expand phi]
        apply Finset.sum_congr rfl
        intro k _
        rw [coef k]
        ring
  · intro src dst w psi norms wInf1 wInfT wInfT1 wInfT2 specSum
    dsimp only [specSum, src, dst, w, psi, norms, wInf1, wInfT, wInfT1, wInfT2]
    refine ⟨?_, ?_, ?_⟩
    · intro j v
      fin_cases j <;> fin_cases v <;> norm_num [sum_filter, Fin.sum_univ_succ]
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]

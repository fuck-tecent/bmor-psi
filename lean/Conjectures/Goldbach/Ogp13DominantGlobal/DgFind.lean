import Conjectures.Goldbach.Ogp13DominantGlobal.DgBuild

namespace DG
open OG OG.Q AP.Q Primrec

def nonzero (P : List ℤ) : Bool :=
  (List.range P.length).any fun i => decide (P.getD i 0 ≠ 0)

theorem pr_nonzero : Primrec nonzero := by
  unfold nonzero
  exact list_any (list_range.comp list_length) (Primrec₂.mk
    (Primrec.eq.comp (pr_getZ.comp fst snd) (const 0)).not.decide)

theorem nonzero_iff (P : List ℤ) : nonzero P = true ↔ poly P ≠ 0 := by
  simp only [nonzero, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩ he
    have he' := congrArg (fun p : Polynomial ℚ => p.coeff i) he
    simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left hi] at he'
    exact h (by exact_mod_cast he')
  · intro h
    by_contra! he
    apply h
    exact Finset.sum_eq_zero fun i hi => by rw [he i (Finset.mem_range.mp hi)]; simp

def Active (x : Input) (j : ℕ) : Prop :=
  poly x.1 ≠ 0 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2.1.length ∧
    j < AP.period (Kval x) ∧ Query x j (0,[],4)

def Ready (x : Input) (j : ℕ) (p : Cert) (H : ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2.1.length ∧ 4 ≤ p.2.2 ∧ H ≤ p.2.2 ∧ Query x j p

def screen (x : Input × ℕ) := nonzero x.1.1 &&
  checkC (andC (testLE 1 x.1.2.2.2.1) <| andC (testLE 1 x.1.2.2.2.2.1.length) <|
    andC (notC (testLE (AP.period (Kval x.1)) x.2)) (queryC x (0,[],4)))

def accept (x : Input × ℕ) (z : Cert × ℕ) :=
  !screen x || checkC (andC (testLE 1 z.1.1) <| andC (testLE 1 z.1.2.1.length) <|
    andC (testLE 4 z.1.2.2) <| andC (testLE z.2 z.1.2.2) (queryC x z.1))

theorem screen_iff (x : Input) (j : ℕ) : screen (x,j) = true ↔ Active x j := by
  simp only [screen, Active, Bool.and_eq_true, nonzero_iff, checkC_iff, sat_andC, sat_notC,
    sat_testLE, not_le, Nat.succ_le_iff]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hj => ?_
  exact sat_query _ _ _ _ (by decide) hj

theorem accept_iff (x : Input) (j : ℕ) (p : Cert) (H : ℕ) :
    accept (x,j) (p,H) = true ↔ (Active x j → Ready x j p H) := by
  by_cases ha : Active x j
  · have hs := (screen_iff x j).mpr ha
    simp only [accept, hs, Bool.not_true, Bool.false_or, checkC_iff, sat_andC, sat_testLE,
      ha, true_implies, Ready]
    change (0 < p.1 ∧ 0 < p.2.1.length ∧ 4 ≤ p.2.2 ∧ H ≤ p.2.2 ∧ _) ↔ _
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hg => and_congr_right fun _ => ?_
    exact sat_query _ _ _ _ hg ha.2.2.2.1
  · have hs : screen (x,j) = false := Bool.eq_false_iff.mpr (mt (screen_iff x j).mp ha)
    simp [accept, hs, ha]

theorem pr_screen : Primrec screen := by
  have hx : Primrec (fun x : Input × ℕ => x.1) := fst
  have hdc := snd.comp (snd.comp (snd.comp hx))
  exact Primrec.and.comp (pr_nonzero.comp (fst.comp hx)) <| pr_checkC.comp <|
    pr_andC.comp (pr_testLE.comp (const 1) (fst.comp hdc)) <|
    pr_andC.comp (pr_testLE.comp (const 1) (list_length.comp (fst.comp (snd.comp hdc)))) <|
    pr_andC.comp (pr_notC.comp (pr_testLE.comp (pr_period.comp (pr_K.comp hx)) snd))
      (pr_query.comp Primrec.id (const (0,[],4)))

theorem pr_accept : Primrec₂ accept := by
  have hp : Primrec (fun t : (Input × ℕ) × Cert × ℕ => t.2.1) := fst.comp snd
  have hg := snd.comp (snd.comp hp)
  refine Primrec₂.mk ?_
  exact Primrec.or.comp (Primrec.not.comp (pr_screen.comp fst)) <| pr_checkC.comp <|
    pr_andC.comp (pr_testLE.comp (const 1) (fst.comp hp)) <|
    pr_andC.comp (pr_testLE.comp (const 1) (list_length.comp (fst.comp (snd.comp hp)))) <|
    pr_andC.comp (pr_testLE.comp (const 4) hg) <|
    pr_andC.comp (pr_testLE.comp (snd.comp snd) hg) (pr_query.comp fst hp)

end DG

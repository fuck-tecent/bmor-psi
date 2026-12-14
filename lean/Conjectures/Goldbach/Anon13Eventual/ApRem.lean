import Conjectures.Goldbach.Anon13Eventual.ApRemDefs
import Conjectures.Goldbach.Anon13Eventual.ApUP

/-! Pseudo-division with positive scaling, including specialization to constant divisors. -/

namespace AP.Q
open Polynomial Primrec

private theorem pr_remStep_comp {α : Type} [Primcodable α]
    {p q : α → UP} {d i : α → ℕ}
    (hp : Primrec p) (hq : Primrec q) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => remStep (p x) (q x) (d x) (i x)) := by
  have ha := pr_uc.comp (pr_ucoef.comp hq hd)
  exact pr_umul.comp ha (pr_uadd.comp (pr_umul.comp ha hp)
    (pr_uneg.comp (pr_umul.comp (pr_uc.comp (pr_ucoef.comp hp hi))
      (pr_umul.comp (pr_ux.comp (nat_sub.comp hi hd)) hq))))

theorem pr_urem : Primrec₂ urem := by
  refine Primrec₂.mk ?_
  refine nat_rec' (f := fun x : UP × UP × ℕ => ubound x.1 + 1 - x.2.2)
    (g := fun x => x.1)
    (h := fun x t => remStep t.2 x.2.1 x.2.2 (ubound x.1 - t.1))
    (nat_sub.comp (succ.comp (pr_ubound.comp fst)) (snd.comp snd)) fst (Primrec₂.mk ?_)
  exact pr_remStep_comp (snd.comp snd) (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))
    (nat_sub.comp (pr_ubound.comp (fst.comp fst)) (fst.comp snd))

private theorem remStep_eq (e : Env) (p q : UP) (i : ℕ) :
    uv e (remStep p q (uv e q).natDegree i) =
      C (uv e q).leadingCoeff * (C (uv e q).leadingCoeff * uv e p -
        C ((uv e p).coeff i) * (X ^ (i - (uv e q).natDegree) * uv e q)) := by
  simp only [remStep, uv_umul, uv_uadd, uv_uneg, uv_uc, uv_ux, ev_ucoef, leadingCoeff,
    sub_eq_add_neg]

private theorem remStep_vanish (e : Env) (p q : UP) (i : ℕ)
    (hd : (uv e q).natDegree ≤ i) (hp : ∀ j > i, (uv e p).coeff j = 0) :
    ∀ j ≥ i, (uv e (remStep p q (uv e q).natDegree i)).coeff j = 0 := by
  intro j hj
  rw [remStep_eq, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (by omega)]
  rcases hj.eq_or_lt with rfl | h
  · rw [show i - (i - (uv e q).natDegree) = (uv e q).natDegree by omega]
    unfold leadingCoeff
    ring
  · rw [hp j h, coeff_eq_zero_of_natDegree_lt (show (uv e q).natDegree <
        j - (i - (uv e q).natDegree) by omega), mul_zero, mul_zero, sub_zero, mul_zero]

private theorem remSteps_succ (p q : UP) (d k : ℕ) :
    remSteps p q d (k+1) = remStep (remSteps p q d k) q d (ubound p - k) := rfl

private theorem remSteps_vanish (e : Env) (p q : UP) (k : ℕ)
    (hk : k ≤ ubound p + 1 - (uv e q).natDegree) :
    ∀ j, ubound p < j + k →
      (uv e (remSteps p q (uv e q).natDegree k)).coeff j = 0 := by
  induction k with
  | zero =>
    intro j hj
    exact coeff_eq_zero_of_natDegree_lt ((uv_bound e p).trans_lt hj)
  | succ k ih =>
    intro j hj
    rw [remSteps_succ]
    refine remStep_vanish e _ q _ (by omega) (fun t ht => ih (by omega) t (by omega)) j
      (by omega)

private theorem remSteps_scale (e : Env) (p q : UP) (hq : uv e q ≠ 0) (k : ℕ) :
    ∃ (c : ℝ) (h : Polynomial ℝ), 0 < c ∧
      uv e (remSteps p q (uv e q).natDegree k) = C c * uv e p + uv e q * h := by
  induction k with
  | zero =>
    refine ⟨1, 0, zero_lt_one, ?_⟩
    simp [remSteps]
  | succ k ih =>
    obtain ⟨c, h, hc, he⟩ := ih
    let a := (uv e q).leadingCoeff
    let i := ubound p - k
    let t := (C c * uv e p + uv e q * h).coeff i
    refine ⟨a^2 * c, C a * (C a * h - C t * X ^ (i - (uv e q).natDegree)),
      mul_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hq)) hc, ?_⟩
    rw [remSteps_succ, remStep_eq, he, map_mul, map_pow]
    dsimp only [a, t, i]
    ring

theorem uv_urem (e : Env) (p q : UP) (hq : uv e q ≠ 0) :
    let r := uv e (urem p (q, (uv e q).natDegree))
    (r = 0 ∨ r.natDegree < (uv e q).natDegree) ∧
      ∃ (c : ℝ) (h : Polynomial ℝ), 0 < c ∧ r = C c * uv e p + uv e q * h := by
  let r := uv e (urem p (q, (uv e q).natDegree))
  refine ⟨?_, remSteps_scale e p q hq _⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  change r.natDegree < (uv e q).natDegree
  by_contra! h
  exact (leadingCoeff_ne_zero.mpr hr)
    (remSteps_vanish e p q _ le_rfl r.natDegree (by omega))

end AP.Q

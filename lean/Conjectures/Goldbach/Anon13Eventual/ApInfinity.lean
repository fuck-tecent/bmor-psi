import Conjectures.Goldbach.Anon13Eventual.ApSign

namespace AP.Q

open Polynomial Filter Asymptotics

private theorem sign_pow (x : ℝ) (n : ℕ) : sg (x ^ n) = sg x ^ n := by
  induction n with
  | zero => simp [sg_one]
  | succ n ih => rw [pow_succ, sg_mul, ih, pow_succ]

private theorem sign_of_equiv {f g : ℝ → ℝ} {l : Filter ℝ} (h : f ~[l] g) :
    ∀ᶠ x in l, sg (f x) = sg (g x) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_eq_mul
  have hpos : ∀ᶠ x in l, 0 < φ x := hφ.eventually (lt_mem_nhds (zero_lt_one' ℝ))
  filter_upwards [he, hpos] with x hx hp
  have h1 : sg (φ x) = 1 := by simp [sg, hp, hp.ne']
  rw [hx, Pi.mul_apply, sg_mul, h1, one_mul]

theorem infSign_eventually (p : Polynomial ℝ) (b : Bool) :
    ∀ᶠ x : ℝ in (if b then atTop else atBot), sg (p.eval x) = infSign p b := by
  cases b
  · change ∀ᶠ x : ℝ in atBot, sg (p.eval x) = (-1) ^ p.natDegree * sg p.leadingCoeff
    filter_upwards [sign_of_equiv p.isEquivalent_atBot_lead, eventually_lt_atBot (0 : ℝ)]
      with x hx hneg
    have h1 : sg x = -1 := by simp [sg, hneg.ne, hneg.not_gt]
    rw [hx, sg_mul, sign_pow, h1, mul_comm]
  · change ∀ᶠ x : ℝ in atTop, sg (p.eval x) = sg p.leadingCoeff
    filter_upwards [sign_of_equiv p.isEquivalent_atTop_lead, eventually_gt_atTop (0 : ℝ)]
      with x hx hpos
    have h1 : sg x = 1 := by simp [sg, hpos.ne', hpos]
    rw [hx, sg_mul, sign_pow, h1, one_pow, mul_one]

theorem infSign_mul (p q : Polynomial ℝ) (b : Bool) :
    infSign (p*q) b = infSign p b * infSign q b := by
  have : (if b then (atTop : Filter ℝ) else atBot).NeBot := by
    cases b <;> simp <;> infer_instance
  obtain ⟨x, hx, hp, hq⟩ := ((infSign_eventually (p*q) b).and
    ((infSign_eventually p b).and (infSign_eventually q b))).exists
  rw [← hx, ← hp, ← hq, eval_mul, sg_mul]

end AP.Q

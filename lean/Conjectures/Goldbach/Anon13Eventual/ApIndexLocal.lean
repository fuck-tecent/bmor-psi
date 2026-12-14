import Conjectures.Goldbach.Anon13Eventual.ApIndexDefs
import Conjectures.Goldbach.Anon13Eventual.ApSign

noncomputable section
namespace AP.Q
open Polynomial Finset

private theorem ciAt_regular {p q : ℝ[X]} {x : ℝ}
    (h : (X - C x) ^ p.rootMultiplicity x ∣ q) : ciAt p q x = 0 := by
  by_cases hq : q = 0
  · exact hq.symm ▸ ciAt_zero_right p x
  exact ite_eq_right (not_lt.mpr ((le_rootMultiplicity_iff hq).mpr h))

private theorem ciAt_pole {p q r : ℝ[X]} {x : ℝ} {k : ℕ}
    (hk : k < p.rootMultiplicity x) (hq : q = (X - C x) ^ k * r)
    (hr : r.eval x ≠ 0) :
    ciAt p q x =
      sg ((restAt p x).eval x * r.eval x) - (-1) ^ (p.rootMultiplicity x + k) *
      sg ((restAt p x).eval x * r.eval x) := by
  have hr' : r ≠ 0 := fun he => hr (by rw [he, eval_zero])
  have hmul : q.rootMultiplicity x = k := by
    rw [hq, mul_comm, rootMultiplicity_mul_X_sub_C_pow hr',
      rootMultiplicity_eq_zero (show ¬r.IsRoot x from hr), zero_add]
  have hrq : restAt q x = r := by
    rw [restAt, hmul, hq, mul_divByMonic_cancel_left r ((monic_X_sub_C x).pow k)]
  simp only [ciAt, hmul, hk, ite_true, hrq]

private theorem ciAt_affine (p q h : ℝ[X]) (x c : ℝ) (hc : 0 < c) :
    ciAt p (C c * q + p * h) x = ciAt p q x := by
  by_cases hd : (X - C x) ^ p.rootMultiplicity x ∣ q
  · rw [ciAt_regular hd]
    exact ciAt_regular (dvd_add (dvd_mul_of_dvd_right hd _)
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd p x) _))
  have hn : q ≠ 0 := by
    intro hq
    exact hd (hq.symm ▸ dvd_zero _)
  have hk : q.rootMultiplicity x < p.rootMultiplicity x :=
    lt_of_not_ge (mt (le_rootMultiplicity_iff hn).mp hd)
  obtain ⟨g, hg⟩ := (pow_dvd_pow (X - C x) (Nat.lt_iff_add_one_le.mp hk)).trans
    (pow_rootMultiplicity_dvd p x)
  let s := C c * restAt q x + (X - C x) * g * h
  have heq : C c * q + p * h = (X - C x) ^ q.rootMultiplicity x * s := by
    unfold s
    rw [hg, pow_succ, mul_add, mul_left_comm _ (C c), restAt_factor]
    ring
  have hs : s.eval x = c * (restAt q x).eval x := by simp [s]
  have hs' : s.eval x ≠ 0 := hs.symm ▸ mul_ne_zero hc.ne' (restAt_ne hn x)
  rw [ciAt_pole hk heq hs', ciAt_pole hk (restAt_factor q x).symm (restAt_ne hn x),
    hs, mul_left_comm _ c, sg_mul c, show sg c = 1 by simp [sg, hc, hc.ne'], one_mul]

theorem ci_add (p q h : ℝ[X]) : ci p (q + p * h) = ci p q := by
  apply sum_congr rfl
  intro x _
  simpa using ciAt_affine p q h x 1 one_pos

theorem ci_scale (p q : ℝ[X]) (c : ℝ) (hc : 0 < c) : ci p (C c * q) = ci p q := by
  apply sum_congr rfl
  intro x _
  simpa using ciAt_affine p q 0 x c hc

private theorem ciAt_simple {p q s : ℝ[X]} {x : ℝ} {k : ℕ}
    (hk : p.rootMultiplicity x = k + 1) (hq : q = (X - C x) ^ k * s) :
    ciAt p q x = 2 * sg ((restAt p x).eval x * s.eval x) := by
  by_cases hs : s.eval x = 0
  · have hd : X - C x ∣ s := dvd_iff_isRoot.mpr hs
    have he : (X - C x) ^ p.rootMultiplicity x ∣ q := by
      rw [hk, hq, pow_succ]
      exact mul_dvd_mul_left _ hd
    rw [ciAt_regular he, hs, mul_zero, sg_zero, mul_zero]
  have he : (-1 : ℤ) ^ (k + 1 + k) = -1 := by
    rw [show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [ciAt_pole (show k < p.rootMultiplicity x by omega) hq hs, hk, he]
  ring

private theorem ciAt_derivative (p q : ℝ[X]) (x : ℝ) (hx : x ∈ p.roots.toFinset) :
    ciAt p (derivative p * q) x = 2 * sg (q.eval x) := by
  have hp : p ≠ 0 := by
    intro hp
    simp [hp] at hx
  have hpos := (rootMultiplicity_pos hp).mpr ((mem_roots hp).mp
    (Multiset.mem_toFinset.mp hx))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change p.rootMultiplicity x = k + 1 at hk
  let r := restAt p x
  have he : (X - C x) ^ (k + 1) * r = p := by
    rw [← hk]
    exact restAt_factor p x
  let s := (C ((k + 1 : ℕ) : ℝ) * r + (X - C x) * derivative r) * q
  have he' : derivative p * q = (X - C x) ^ k * s := by
    calc
      _ = derivative ((X - C x) ^ (k + 1) * r) * q := by rw [he]
      _ = _ := by
        unfold s
        rw [derivative_mul, derivative_pow, derivative_X_sub_C,
          Nat.add_sub_cancel, pow_succ]
        ring
  have hs : s.eval x = ((k + 1 : ℕ) : ℝ) * r.eval x * q.eval x := by simp [s]
  have hpos' : 0 < ((k + 1 : ℕ) : ℝ) * r.eval x ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (restAt_ne hp x))
  rw [ciAt_simple hk he', hs]
  change 2 * sg (r.eval x * _) = _
  rw [show r.eval x * (((k + 1 : ℕ) : ℝ) * r.eval x * q.eval x) =
    (((k + 1 : ℕ) : ℝ) * r.eval x ^ 2) * q.eval x by ring, sg_mul,
    show sg (((k + 1 : ℕ) : ℝ) * r.eval x ^ 2) = 1 by rw [sg, ite_eq_right hpos'.ne', ite_eq_left hpos'],
    one_mul]

theorem ci_tq (p q : ℝ[X]) : ci p (derivative p * q) = tq p q := by
  rw [ci, tq, mul_sum]
  exact sum_congr rfl (ciAt_derivative p q)

end AP.Q

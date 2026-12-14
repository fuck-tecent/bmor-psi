import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC107

namespace SquareGrid
open Finset Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded LinearForms

lemma add_bound (v : Place ℚ) {x y : ℚ} {t : ℝ}
    (hx : v.abv x ≤ exp t) (hy : v.abv y ≤ exp t) :
    v.abv (x + y) ≤ exp (Gauge.arch v (log 2) + t) := by
  by_cases h : Gauge.IsArch v
  · rw [Gauge.arch_eq h, exp_add, exp_log (by norm_num), two_mul]
    exact (v.abv.add_le ..).trans (add_le_add hx hy)
  · rw [Gauge.arch_eq_zero h, zero_add]
    exact (Gauge.GaugeCollection.nonarch v h x y).trans (max_le hx hy)

lemma sub_bound (v : Place ℚ) {x y : ℚ} {t : ℝ}
    (hx : v.abv x ≤ exp t) (hy : v.abv y ≤ exp t) :
    v.abv (x - y) ≤ exp (Gauge.arch v (log 2) + t) := by
  rw [sub_eq_add_neg]
  exact add_bound v hx (by rwa [v.abv.map_neg])

variable {a : E → ℚ}

lemma two_large (x : A → ℚ) (hx : evalEdge x = a)
    (ha : ∀ e, a e ≠ 0) (v : Place ℚ) :
    ∃ p q, p ≠ q ∧ lam a v p = 0 ∧ lam a v q ≤ 2 * Gauge.arch v (log 2) := by
  obtain ⟨⟨i,j⟩,he⟩ := v.exists_eq_abvMax (Set.finite_range a)
  obtain ⟨i',hi'⟩ := exists_ne i
  obtain ⟨j',hj'⟩ := exists_ne j
  have m : (i',j) ∈ (univ : Finset E).erase (i,j) := by simp [hi']
  obtain ⟨q,hq,lo⟩ := exists_max_image _ (fun p => v.abv (a p)) ⟨_,m⟩
  refine ⟨(i,j),q,(mem_erase.mp hq).1.symm, by simp [lam,he],?_⟩
  have h (p : E) (hp : p ≠ (i,j)) : v.abv (a p) ≤ exp (log (v.abv (a q))) :=
    (lo p (mem_erase.mpr ⟨hp,mem_univ _⟩)).trans (le_exp_log _)
  have h1 := add_bound v (h (i',j) (by simp [hi'])) (h (i,j') (by simp [hj']))
  have h2 := (h (i',j') (by simp [hi'])).trans
    (exp_le_exp.mpr (le_add_of_nonneg_left (Gauge.arch_nonneg v (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))))
  have h3 := sub_bound v h1 h2
  have id : a (i',j) + a (i,j') - a (i',j') = a (i,j) := by
    rw [← hx]; simp only [evalEdge]; ring
  rw [id,he] at h3
  have l := log_le_log (he ▸ v.abv.pos (ha (i,j)) : 0 < v.abvMax a) h3
  rw [log_exp] at l
  unfold lam
  linarith only [l]

lemma square_steps (ha : ∀ e, a e ≠ 0) (hs : ∀ e, ∃ z, a e = z^2)
    (v : Place ℚ) : ∃ e, 2 * localRad a v ≤ lam a v e := by
  by_cases h : localRad a v = 0
  · refine ⟨(0,none),?_⟩
    rw [h,mul_zero]
    exact lam_nonneg ha v _
  cases v with
  | inf v => exact (h (localRad_inf a v)).elim
  | fin v =>
    obtain ⟨p,hp⟩ := v.place.exists_eq_abvMax (Set.finite_range a)
    obtain ⟨q,hq⟩ : ∃ q, v.abv (a q) < v.abv (a p) := by
      by_contra! he
      have eq (q) : v.abv (a q) = v.abv (a p) :=
        ((v.place.le_abvMax (Set.finite_range a) q).trans_eq hp.symm).antisymm (he q)
      exact h (localRad_eq_zero fun i j => (eq i).trans (eq j).symm)
    refine ⟨q,?_⟩
    obtain ⟨b,hb⟩ := hs p
    obtain ⟨c,hc⟩ := hs q
    have cb : v.abv c < v.abv b := by
      rw [hb,hc,map_pow,map_pow] at hq
      exact lt_of_not_ge (fun e => hq.not_ge (pow_le_pow_left₀ (v.abv.nonneg _) e _))
    have bn : 0 < v.abv b := (v.abv.nonneg _).trans_lt cb
    have cn : 0 < v.abv c := v.abv.pos (fun e => ha q (by rw [hc,e]; norm_num))
    have div : 1 < v.abv (b / c) := by rw [map_div₀]; exact (one_lt_div cn).mpr cb
    have s := Real.log_le_log (lt_trans zero_lt_one v.one_lt_step) (OAI.NumberTheory.ABC.step_le_abv v div)
    rw [map_div₀,Real.log_div bn.ne' cn.ne'] at s
    have r : localRad a (.fin v) ≤ Real.log v.step :=
      (localRad_le a v.place).trans_eq (step_eq_log v)
    change 2 * localRad a (.fin v) ≤ log (v.place.abvMax a) - log (v.abv (a q))
    rw [← hp,hb,hc]
    change _ ≤ log (v.abv (b^2)) - log (v.abv (c^2))
    rw [map_pow,map_pow,Real.log_pow,Real.log_pow]
    norm_num
    linarith only [r,s]

lemma local_gap (x : A → ℚ) (hx : evalEdge x = a)
    (ha : ∀ e, a e ≠ 0) (hs : ∀ e, ∃ z, a e = z^2)
    (v : Place ℚ) {b : Bases} (hb : Best (lam a v) b) :
    7 * ∑ i, lam a v i + lam a v (0,none) + 16 * localRad a v ≤
      16 * ∑ i, lam a v (b.val i) + 242 * Gauge.arch v (log 2) := by
  obtain ⟨p,q,ne,hp,hq⟩ := two_large x hx ha v
  obtain ⟨d,hd⟩ := square_steps ha hs v
  obtain ⟨e,_,he⟩ := exists_max_image univ (lam a v) univ_nonempty
  have nn : 0 ≤ 2 * Gauge.arch v (log 2) :=
    mul_nonneg zero_le_two (Gauge.arch_nonneg v (log_nonneg (by norm_num)))
  have h := weighted_rank (lam_nonneg ha v) hb nn p q ne (hp.trans_le nn) hq e
  linarith only [h,hd,he d (mem_univ _),he (0,none) (mem_univ _)]
end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.

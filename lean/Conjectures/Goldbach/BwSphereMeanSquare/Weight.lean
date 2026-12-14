import Conjectures.Goldbach.BwSphereMeanSquare.Layer

namespace Sphere
open Finset Real MeasureTheory
noncomputable section
variable {b m : ℕ} {C X H a d E : ℝ}
def cut (X : ℝ) := exp (log X/4)
lemma cut_sq (hx : 0 < X) : cut X ^ 2 = √X := by
  unfold cut
  rw [sq,← exp_add,← exp_log (sqrt_pos.mpr hx),log_sqrt hx.le]
  ring_nf
lemma cut2 (v : Scale b C X H) : 2 ≤ cut X := by
  have h : 16 ≤ √X := le_sqrt_of_sq_le (by linarith [v.hx])
  rw [← cut_sq v.xp] at h
  nlinarith [show 0 < cut X from exp_pos _]
lemma cut_le (v : Scale b C X H) : 2*cut X ≤ X := by
  have h : √X ≤ X := sqrt_le_iff.mpr ⟨v.xp.le,by nlinarith [v.hx]⟩
  nlinarith [cut2 v,cut_sq v.xp]

def lev (X x : ℝ) := log X / log x
lemma lev_mem (v : Scale b C X H) {x : ℝ} (hx : cut X ≤ x) :
    lev X x ∈ Set.Icc (0:ℝ) 4 := by
  have h : log X/4 ≤ log x := by
    simpa only [cut,log_exp] using log_le_log (show 0 < cut X from exp_pos _) hx
  have hp := v.lp
  have hq : 0 < log x := by linarith
  exact ⟨div_nonneg hp.le hq.le,(div_le_iff₀ hq).mpr (by linarith)⟩
lemma lev_iff {x t : ℝ} (ht : 0 < t) (hx : 2 ≤ x) :
    t ≤ lev X x ↔ x ≤ exp (log X / t) := by
  rw [lev,le_div_iff₀ (log_pos (by linarith)), ← log_le_iff_le_exp (by linarith : 0 < x),
    le_div_iff₀ ht,mul_comm]

lemma drop_first (v : Scale b C X H) (ha : cut X ≤ a) (he : 0 ≤ E)
    (h : Control a d E (wt m) (fun _ => S m)) :
    Control a d (4*E) (fun p => lev X p * wt m p) (fun x => lev X x * S m) := by
  have h2 := (cut2 v).trans ha
  apply h.mul (by linarith) he continuousOn_const (lev X) (by unfold lev; fun_prop)
    (fun x hx => lev_mem v (ha.trans hx.1))
  intro t ht l r hl hr hlr
  refine ⟨l,min r (exp (log X/t)),le_rfl,min_le_left ..,?_⟩
  intro x
  simp only [Set.mem_Icc,le_min_iff]
  by_cases hx : l ≤ x
  · rw [lev_iff ht (h2.trans (hl.trans hx))]
    tauto
  simp [hx]

lemma drop_second (v : Scale b C X H) (ha : cut X ≤ a) (hd : d ≤ (m:ℝ)-cut X)
    (he : 0 ≤ E) (h : Control a d E (wt m) (fun _ => S m)) :
    Control a d (4*(4*E)) (fun p => lev X (m-p:ℝ) * (lev X p * wt m p))
      (fun x => lev X ((m:ℝ)-x) * (lev X x * S m)) := by
  have h2 := (cut2 v).trans ha
  have hg : ContinuousOn (fun x => lev X x * S m) (Set.Icc a d) := by
    have hx (x) (h : x ∈ Set.Icc a d) : 1 < x := by linarith [h.1]
    apply ContinuousOn.mul _ continuousOn_const
    apply continuousOn_const.div (continuousOn_id.log (fun x h => (zero_lt_one.trans (hx x h)).ne'))
    exact fun x h => (log_pos (hx x h)).ne'
  apply (drop_first v ha he h).mul (by linarith) (by positivity) hg
    (fun x => lev X ((m:ℝ)-x)) (by unfold lev; fun_prop)
    (fun x hx => lev_mem v (by linarith [hx.2]))
  intro t ht l r hl hr hlr
  refine ⟨max l ((m:ℝ)-exp (log X/t)),r,le_max_left ..,le_rfl,?_⟩
  intro x
  simp only [Set.mem_Icc,max_le_iff]
  by_cases hx : x ≤ r
  · rw [lev_iff ht (show 2 ≤ (m:ℝ)-x by linarith [cut2 v])]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,by linarith⟩,h2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h1,h3⟩,by linarith⟩
  simp [hx]

lemma unweight_atom (X : ℝ) (p m : ℕ) (hp : 2 ≤ (p:ℝ)) (hq : (p:ℝ) ≤ m-2) :
    lev X (m-p:ℝ) * (lev X p * wt m p) =
    if p.Prime ∧ (m-p).Prime then (log X)^2 else 0 := by
  have hpm : p ≤ m := by exact_mod_cast (show (p:ℝ) ≤ m by linarith)
  have h1 := (log_pos (show 1 < (p:ℝ) by linarith)).ne'
  have h2 := (log_pos (show 1 < (m:ℝ)-p by linarith)).ne'
  unfold lev wt w
  rw [Nat.cast_sub hpm]
  split_ifs <;> first | tauto | simp_all only [mul_zero,zero_mul] <;> try contradiction
  all_goals first | tauto | field_simp

lemma core_est (v : Scale b C X H) (ha : cut X ≤ a) (hd : d ≤ (m:ℝ)-cut X)
    (had : a ≤ d) (he : 0 ≤ E) (h : Control a d E (wt m) (fun _ => S m)) :
    |((primePts m (pts a d)).card:ℝ)*(log X)^2 -
      (S m * (log X)^2) * ∫ x in Set.Icc a d, density m x| ≤ 16*E := by
  have hi := drop_second v ha hd he h a d le_rfl le_rfl had
  have hs : (∑ p ∈ pts a d, lev X (m-p:ℝ) * (lev X p * wt m p)) =
      ((primePts m (pts a d)).card:ℝ)*(log X)^2 := by
    rw [primePts,← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h1,h2⟩ := (mem_pts (by linarith [cut2 v])).mp hp
    exact unweight_atom X p m (by linarith [cut2 v]) (by linarith [cut2 v])
  have hg (x : ℝ) : lev X ((m:ℝ)-x) * (lev X x * S m) =
      S m * (log X)^2 * density m x := by
    unfold lev density
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [hs,hg,integral_const_mul] at hi
  exact hi.trans_eq (by ring)
end
end Sphere

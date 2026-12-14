import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyLocal

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open MvPolynomial

def weight (N x : ℕ) :=
  log (rad x : ℝ) + log (rad (N-x) : ℝ)

def cover (N x t z : ℕ) := rad x * rad (N-x) * t * distVal x t z

def loss (N x t z : ℕ) :=
  weight N x + log (t : ℝ) + log (distVal x t z : ℝ)

def gain (N x t z : ℕ) := chargeAt N x t - loss N x t z

variable {k N z : ℕ} {x t : Fin k → ℕ}
namespace Family
variable (h : Family N z x t)
include h

lemma dist_pos (i : Fin k) : 0 < distVal (x i) (t i) z :=
  Nat.add_pos_right _ (h.tpos i)

lemma cover_pos (i : Fin k) : 0 < cover N (x i) (t i) z := by
  unfold cover
  have := rad_pos (h.x_pos i)
  have := rad_pos (Nat.sub_pos_of_lt (h.x_lt i))
  have := h.tpos i
  have := h.dist_pos i
  positivity

lemma cover_log (i : Fin k) :
    log (cover N (x i) (t i) z : ℝ) = loss N (x i) (t i) z := by
  unfold cover loss weight
  have := rad_pos (h.x_pos i)
  have := rad_pos (Nat.sub_pos_of_lt (h.x_lt i))
  have := h.tpos i
  have := h.dist_pos i
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]

lemma radical_bound :
    radical (pts N z x t) ≤ 2 * log (N : ℝ) + ∑ i, loss N (x i) (t i) z := by
  let c := fun i => cover N (x i) (t i) z
  have hp : 0 < ∏ i, c i := Finset.prod_pos fun i _ => h.cover_pos i
  have hz := h.pos
  have hn := hz.trans h.lt
  refine le_trans (rad_cover (m := N*z*∏ i, c i) (by positivity) h.val_pos ?_) ?_
  · intro p pp j hj
    have via (i : Fin k) (hi : p ∣ c i) : p ∣ N*z*∏ i, c i :=
      dvd_mul_of_dvd_right (hi.trans (Finset.dvd_prod_of_mem c (Finset.mem_univ i))) _
    rcases j with j|((i|i)|(i|i))
    · fin_cases j
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hj _) _
      · exact (pp.not_dvd_one hj).elim
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _
    · exact via i (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_rad pp (h.x_pos i) hj) _) _) _)
    · exact via i (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_rad pp (Nat.sub_pos_of_lt (h.x_lt i)) hj) _) _) _)
    · exact via i (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _)
    · exact via i (dvd_mul_of_dvd_right hj _)
  · rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), Nat.cast_prod,
      log_prod (fun i _ => by exact_mod_cast (h.cover_pos i).ne'), two_mul]
    refine add_le_add (add_le_add le_rfl (log_le_log (by positivity) (by exact_mod_cast h.lt.le))) ?_
    exact Finset.sum_le_sum fun i _ => (h.cover_log i).le

lemma base_eval : pts N z x t ∘ select (.inl false) =
    coord ![(N : ℚ), 1, (z : ℚ)] (fun i => (x i : ℚ)) (fun i => (t i : ℚ)) := by
  funext j
  rcases j with j|i|i
  · fin_cases j <;> simp [pts, vals, select, listForms, coord]
  · rfl
  · rfl

end Family

lemma uniform (k : ℕ) :
    ∃ (P : MvPolynomial (A k) ℚ) (C : ℝ), P ≠ 0 ∧ (∃ d, P.IsHomogeneous d) ∧
      ∀ {N z : ℕ} {x t : Fin k → ℕ}, Family N z x t →
      eval (coord ![(N : ℚ),1,(z : ℚ)] (fun i => (x i : ℚ)) (fun i => (t i : ℚ))) P ≠ 0 →
      ∑ i, gain N (x i) (t i) z ≤ 3 * log (N : ℝ) + C := by
  let m := Fintype.card (A k)
  let n := Fintype.card (G k)
  let E := 100*m^2*n + 10*m + 1
  have hf : factor (A k) (G k) E ≤ (Fintype.card (A k) : ℝ) + 1 := by
    unfold factor
    apply add_le_add le_rfl
    rw [div_le_iff₀ (show (0 : ℝ) < E by unfold E; positivity), one_mul]
    exact_mod_cast (show 100*m^2*n ≤ E by unfold E; omega)
  have hE : 10 * Fintype.card (A k) ≤ E := by change 10*m ≤ E; unfold E; omega
  obtain ⟨P, hp, hom, hP⟩ :=
    (uniformFormsBound (A k) (B k)).2 (G k) select (.inl false) mat E hE
  obtain ⟨C, hc⟩ := hP 1 one_pos
  refine ⟨P, C * cost 1 ℚ, hp, ⟨_, hom⟩, ?_⟩
  intro N z x t h he
  have he' : aeval (pts N z x t ∘ select (.inl false)) P ≠ 0 := by
    rw [aeval_eq_eval, h.base_eval]
    exact he
  have hp' : ∀ j, pts N z x t j ≠ 0 := fun j => by
    unfold pts; exact_mod_cast (h.val_pos j).ne'
  have hu := h.mean.trans (hc ℚ (pts N z x t) he' hp' (matching t h.small h.x_lt) (basis x))
  rw [h.height] at hu
  have hs := mul_le_mul_of_nonneg_right hf (log_nonneg (x := (N : ℝ))
    (by exact_mod_cast h.pos.trans h.lt))
  unfold gain
  rw [Finset.sum_sub_distrib]
  linarith only [hs, hu, h.radical_bound]

end Goldbach.SplitFamily

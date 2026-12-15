import Conjectures.Goldbach.PcSphericalMobiusParity.Walk

open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def R (i : ι) (f : Pair ι → ℝ) (z : Pair ι) := f z - m.P i f z

theorem split_energy {i : ι} (hi : i ∈ m.J) (f) :
    m.energy (m.R i f) + m.energy (m.P i f) = m.energy f := by
  unfold energy
  rw [← av_add,← resample _ _ i (m.mu_sum i),← resample _ _ i (m.mu_sum i) (fun z => f z ^ 2)]
  apply sum_congr rfl
  intro z _
  congr 1
  simp only [R,m.P_upd,m.mu_active hi,mul_add,sum_add_distrib]
  exact (congrArg (· + _) ((m.s i).split_norm (fun v => f (update z i v)))).trans (sub_add_cancel _ _)

theorem test_R {i : ι} (hi : i ∈ m.J) (f g) :
    m.test (m.R i f) g ≤ m.test f (m.R i g) := by
  apply av_slice m.mass_nn (m.mu_sum i)
  intro z _
  simp only [R,m.P_upd,m.mu_active hi]
  have loc (s : Params) (a b : Pt → ℝ) :
      (∑ u ∈ s.sqr 0, s.mass u * (2 * (a u - s.proj a u) * b u - b u^2)) ≤
        ∑ u ∈ s.sqr 0, s.mass u * (2 * a u * (b u - s.proj b u) - (b u - s.proj b u)^2) := by
    have hp := s.norm2_nn (s.proj b)
    have e1 := s.perp_proj a b
    have e2 := s.perp_proj b a
    have e3 := s.split_norm b
    unfold Params.norm2 at e3 hp
    simp only [sub_mul,mul_sub,sum_sub_distrib] at e1 e2 ⊢
    simp only [mul_left_comm (s.mass _) 2, mul_assoc, ← mul_sum, mul_comm (b _) (s.proj a _),
      mul_comm (s.proj b _) (s.proj a _)] at e1 e2 ⊢
    linarith
  exact loc (m.s i) (fun v => f (update z i v)) (fun v => g (update z i v))

theorem fixed_R {i : ι} {U : Finset ι} {g} (hg : m.fixed U g) : m.fixed U (m.R i g) := by
  intro j hj z hz u hu
  unfold R
  rw [hg j hj z hz u hu,m.more_fixed hg j (mem_insert_of_mem hj) z hz u hu]

omit [Fintype ι] in
theorem walk_sub (l : List ι) (f g : Pair ι → ℝ) :
    m.walk l (fun z => f z - g z) = fun z => m.walk l f z - m.walk l g z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext z
    simp only [walk,ih,K,Params.trans,mul_sub]
    split
    · ring
    rw [← mul_sub,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun r _ => by split <;> ring

theorem walk_split {i : ι} {l : List ι} (hi : i ∈ m.J) (hl : i ∉ l) (f) :
    m.energy (m.walk (i :: l) f) ≤
      m.q i * m.energy (m.walk l (m.R i f)) + m.energy (m.walk l (m.P i f)) := by
  rw [walk]
  refine (m.energy_K hi _).trans_eq ?_
  have hr : m.walk l (m.R i f) = m.R i (m.walk l f) := by
    unfold R
    rw [m.walk_sub,m.walk_P hl]
  rw [hr,← m.walk_P hl,← m.split_energy hi (m.walk l f)]
  ring

end SpherePC.Model

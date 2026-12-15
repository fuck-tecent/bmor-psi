import Conjectures.Goldbach.PcSphericalMobiusParity.Reset

open Finset CarryGap
noncomputable section
namespace SpherePC

variable {h : ℕ} {a : Cfg h}

namespace Cfg
variable (a)

def hit (r : Fin h → ℕ) (w : Pair (Fin h)) (i : Fin h) :=
  r i = alt (a.o i) ∧ w i ∈ (a.mdl.s i).sqr (a.o i)

def miss (A : Finset (Fin h)) (r : Fin h → ℕ) (w : Pair (Fin h)) :=
  ∏ i ∈ A, if r i = alt (a.o i) ∧ w i ∈ (a.mdl.s i).sqr (a.o i) then (0:ℝ) else 1

theorem miss_nn (A r w) : 0 ≤ a.miss A r w :=
  prod_nonneg fun _ _ => by split <;> norm_num

theorem miss_one {A r w} (he : ¬ ∃ i ∈ A, a.hit r w i) : a.miss A r w = 1 :=
  prod_eq_one fun i hi => ite_eq_right (fun h => he ⟨i,hi,h⟩)

def pick (u : Mark h) (σ W) (r : Fin h → ℕ) (w : Pair (Fin h)) :=
  if a.chosen u r then if w ∈ grid (a.mdl.pairs (a.reset u r)) then a.endpoint σ W r w else 0
  else 0

theorem pick_nn (u σ) {W} (hn : ∀ n, 0 ≤ W n) (r w) : 0 ≤ a.pick u σ W r w := by
  unfold pick
  split_ifs
  · exact mul_nonneg (hn _) (hn _)
  all_goals exact le_rfl

theorem pick_hit {r w} (hw : w ∈ grid (a.mdl.pairs r)) {i j}
    (hi : a.hit r w i) (hj : a.hit r w j) (σ W) :
    a.pick (i,j) σ W r w = a.endpoint σ W r w := by
  have hc : a.chosen (i,j) r := by
    intro k hk
    rcases hk with h|h
    · subst k; exact hi.1
    · subst k; exact hj.1
  have hm : w ∈ grid (a.mdl.pairs (a.reset (i,j) r)) := by
    apply mem.mpr
    intro k
    unfold Model.pairs reset
    split
    · next hk =>
      rcases hk with h|h
      · subst k; exact hi.2
      · subst k; exact hj.2
    · exact mem.mp hw k
  rw [pick,ite_eq_left hc,ite_eq_left hm]

end Cfg

namespace Blocks
variable (L : Blocks a)

def evalH (Φ : Pair (Fin h) → ℝ) (r w) := Φ (a.mdl.turn L.C r w)

theorem success_one {u} (hu : u ∈ L.marks) (σ) {W} (hn : ∀ n, 0 ≤ W n)
    {Φ : Pair (Fin h) → ℝ} (hΦ : ∀ z, 0 ≤ Φ z) :
    a.mdl.joint (fun r w => a.pick u σ W r w * L.evalH Φ r w) ≤
      (8*a.p)^2 * a.mdl.joint (fun r w => a.masked σ W (trial r u) w * L.evalH Φ r w) := by
  let S := (grid a.mdl.plans).filter (a.chosen u)
  let f := fun r => a.mdl.dens r * ∑ w ∈ grid (a.mdl.pairs r), a.pick u σ W r w * L.evalH Φ r w
  let g := fun r => a.mdl.dens r * ∑ w ∈ grid (a.mdl.pairs r),
    a.masked σ W (trial r u) w * L.evalH Φ r w
  have hi : Set.InjOn (a.reset u) (S : Set (Fin h → ℕ)) := by
    intro r hr s hs he
    rw [← a.trial_reset (mem_filter.mp hr).2,he,a.trial_reset (mem_filter.mp hs).2]
  have hs : S.image (a.reset u) ⊆ grid a.mdl.plans := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    exact a.reset_ok _ (mem_filter.mp hr).1
  calc
    _ = ∑ r ∈ S, f r := by
      symm
      refine sum_subset (filter_subset ..) ?_
      intro r hr hn
      have he : ¬a.chosen u r := fun h => hn (mem_filter.mpr ⟨hr,h⟩)
      simp [f,Cfg.pick,he]
    _ ≤ (8*a.p)^2 * ∑ s ∈ S.image (a.reset u), g s := by
      rw [sum_image hi,mul_sum]
      refine sum_le_sum ?_
      intro r hr
      have hc := (mem_filter.mp hr).2
      have he : (∑ w ∈ grid (a.mdl.pairs r), a.pick u σ W r w * L.evalH Φ r w) =
          ∑ w ∈ grid (a.mdl.pairs (a.reset u r)), a.masked σ W (trial (a.reset u r) u) w *
            L.evalH Φ (a.reset u r) w := by
        rw [a.trial_reset hc]
        simp only [Cfg.pick,ite_eq_left hc,Cfg.masked,ite_mul,zero_mul,← sum_filter,
          evalH,L.overlap hu]
        rw [filter_mem_eq_inter,filter_mem_eq_inter,inter_comm]
      dsimp only [f,g]
      rw [← mul_assoc,← he]
      exact mul_le_mul_of_nonneg_right (L.ratio hu hc)
        (sum_nonneg fun _ _ => mul_nonneg (a.pick_nn _ _ hn _ _) (hΦ _))
    _ ≤ (8*a.p)^2 * ∑ r ∈ grid a.mdl.plans, g r := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg hs fun r _ _ => mul_nonneg (a.mdl.dens_nn _)
        (sum_nonneg fun _ _ => mul_nonneg (a.masked_nn _ hn _ _) (hΦ _))

theorem success (σ) {W} (hn : ∀ n, 0 ≤ W n)
    {Φ : Pair (Fin h) → ℝ} (hΦ : ∀ z, 0 ≤ Φ z) :
    a.mdl.joint (fun r w => (∑ u ∈ L.marks, a.pick u σ W r w) * L.evalH Φ r w) ≤
      (8*a.p)^2 * a.mdl.joint (fun r w => L.total σ W r w * L.evalH Φ r w) := by
  have he (f : Mark h → Plan (Fin h) → Pair (Fin h) → ℝ) :
      a.mdl.joint (fun r w => (∑ u ∈ L.marks, f u r w) * L.evalH Φ r w) =
        ∑ u ∈ L.marks, a.mdl.joint (fun r w => f u r w * L.evalH Φ r w) := by
    unfold Model.joint
    simp only [sum_mul]
    simp_rw [sum_comm (t := L.marks),mul_sum]
    rw [sum_comm]
  unfold total
  rw [he (fun u => a.pick u σ W),he (fun u r => a.masked σ W (trial r u)),mul_sum]
  exact sum_le_sum fun _ hu => L.success_one hu σ hn hΦ

end Blocks
end SpherePC

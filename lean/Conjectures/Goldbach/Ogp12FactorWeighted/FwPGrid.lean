import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAffine

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

def Grid (I : Finset Point) (B : ℝ) (m : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ m → Fib I (red d) ((B / d)^2)

lemma Grid.of_dvd {I : Finset Point} {B : ℝ} {m d : ℕ} (hg : Grid I B m) (hd : d ∣ m) :
    Grid I B d := fun r hr => hg r (hr.trans hd)

lemma Grid.lift {I : Finset Point} {B : ℝ} {q p : ℕ} {h : ℤ} (x : Point)
    (hqp : q.Coprime p) (hh : h.natAbs.Coprime p)
    (hg : Grid I B (q*p)) (u : V q) :
    Fib (I.filter (fun i => red q i = u)) (fun i => red p (atPt x h i)) ((B / ((q*p:ℕ):ℝ))^2) := by
  intro v
  let S := (I.filter (fun i => red q i = u)).filter (fun i => red p (atPt x h i) = v)
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he, card_empty, Nat.cast_zero]; exact sq_nonneg _
  obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hg _ dvd_rfl (red (q*p) j))
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi₁).1, (red_crt hqp i j).mpr
    ⟨(mem_filter.mp hi₁).2.trans (mem_filter.mp hj₁).2.symm, pinj hh (hi₂.trans hj₂.symm)⟩⟩

lemma norm_blocks {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W)
    (I J : Finset Point) (F : Kernel) {L : ℝ}
    (hb : ∀ u v : V q, ‖∑ i ∈ I with red q i = u, ∑ j ∈ J with red q j = v, F i j‖ ≤ L) :
    ‖∑ i ∈ I, ∑ j ∈ J, W i j * F i j‖ ≤ mass q W * L := by
  rw [fold I J (red q) (red q), mass, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  have he : (∑ i ∈ I with red q i = u, ∑ j ∈ J with red q j = v, W i j * F i j) =
      W (rep u) (rep v) * ∑ i ∈ I with red q i = u, ∑ j ∈ J with red q j = v, F i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hw ((mem_filter.mp hi).2.trans (red_rep u).symm)
      ((mem_filter.mp hj).2.trans (red_rep v).symm)]
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb u v) (norm_nonneg _)

lemma grid_bound {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W)
    {I J : Finset Point} {A B : ℝ} (hi : Grid I A q) (hj : Grid J B q)
    (F : Kernel) (hf : ∀ i ∈ I, ∀ j ∈ J, ‖F i j‖ ≤ 1) :
    ‖∑ i ∈ I, ∑ j ∈ J, W i j * F i j‖ ≤ mass q W * ((A/q)^2 * (B/q)^2) := by
  apply norm_blocks hw
  intro u v
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ I.filter (fun i => red q i = u), ((J.filter (fun j => red q j = v)).card:ℝ) := by
      refine sum_le_sum fun i h => ?_
      apply (norm_sum_le _ _).trans
      simpa using sum_le_sum (s := J.filter fun j => red q j = v)
        (f := fun j => ‖F i j‖) (g := fun _ => (1:ℝ))
        (fun j hj' => hf i (mem_filter.mp h).1 j (mem_filter.mp hj').1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul (hi _ dvd_rfl u) (hj _ dvd_rfl v) (by positivity) (sq_nonneg _)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

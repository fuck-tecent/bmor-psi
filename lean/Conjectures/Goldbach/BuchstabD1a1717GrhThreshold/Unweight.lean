import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Vaughan
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShort

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Unweight.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Unweight -/
section

/-! Remove both prime logarithms on intervals with fixed lower endpoints.
Bounding the variation of each reciprocal logarithm costs at most one. -/

open Finset Filter EXBrick BB.Blocks Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess save)
open scoped Classical
noncomputable section
namespace Wedge717

variable {a b c d k L H : ℕ} {C : ℝ}

private theorem partial_weight (f g : ℕ → ℝ) (hab : a ≤ b)
    (hg : AntitoneOn g (Set.Ici a)) (hn : 0 ≤ g b)
    (h : ∀ u, a ≤ u → u ≤ b → |∑ x ∈ Ioc a u, f x| ≤ C) :
    |∑ x ∈ Ioc a b, g x * f x| ≤ g a * C := by
  let S := fun u => ∑ x ∈ Ioc a u, f x
  let T := fun u => ∑ x ∈ Ioc a u, g x * f x
  have err (u : ℕ) (hu : a ≤ u) (hub : u ≤ b) :
      |T u - g u * S u| ≤ (g a - g u) * C := by
    induction u, hu using Nat.le_induction with
    | base => simp [S,T,Finset.Ioc_self]
    | succ u hu ih =>
      have huv := (Nat.le_succ u).trans hub
      have he : T (u+1) - g (u+1) * S (u+1) =
          T u - g u * S u + (g u - g (u+1)) * S u := by
        unfold T S
        rw [sum_Ioc_succ_top hu, sum_Ioc_succ_top hu]
        ring
      have hdiff : 0 ≤ g u - g (u+1) :=
        sub_nonneg.mpr (hg hu (Nat.le_succ_of_le hu) (Nat.le_succ _))
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hdiff]
      exact (add_le_add (ih huv) (mul_le_mul_of_nonneg_left (h u hu huv) hdiff)).trans_eq
        (by ring)
  change |T b| ≤ _
  calc
    _ = |(T b - g b * S b) + g b * S b| := by rw [sub_add_cancel]
    _ ≤ |T b - g b * S b| + |g b * S b| := abs_add_le _ _
    _ ≤ (g a - g b) * C + g b * C := by
      rw [abs_mul, abs_of_nonneg hn]
      exact add_le_add (err b hab le_rfl) (mul_le_mul_of_nonneg_left (h b hab le_rfl) hn)
    _ = _ := by ring

private theorem remove_log (ha : 4 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ)
    (h : ∀ u, a ≤ u → u ≤ b → |∑ x ∈ EXBrick.segment L a u, Real.log x * f x| ≤ C) :
    |∑ x ∈ EXBrick.segment L a b, f x| ≤ C := by
  have hlo {x : ℕ} (hx : a ≤ x) : 1 ≤ Real.log x := by
    have h4 : 1 ≤ Real.log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
    exact h4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha.trans hx))
  have hpos {x : ℕ} (hx : a ≤ x) : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (hlo hx)
  let g := fun x : ℕ => 1 / Real.log x
  let v := fun x : ℕ => if x.Prime ∧ L.Coprime x then Real.log x * f x else 0
  have hg : AntitoneOn g (Set.Ici a) := by
    intro u hu z _ huz
    change a ≤ u at hu
    exact one_div_le_one_div_of_le (hpos hu)
      (Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast huz))
  have h' (u : ℕ) (hu : a ≤ u) (hub : u ≤ b) : |∑ x ∈ Ioc a u, v x| ≤ C := by
    simpa only [EXBrick.segment, sum_filter, v] using h u hu hub
  have hga : g a ≤ 1 := by
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (hlo le_rfl)
  have hC := (abs_nonneg _).trans (h b hab le_rfl)
  have he : (∑ x ∈ EXBrick.segment L a b, f x) = ∑ x ∈ Ioc a b, g x * v x := by
    rw [EXBrick.segment, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    have hne := (hpos (mem_Ioc.mp hx).1.le).ne'
    dsimp only [g,v]
    split
    · field_simp
    · rw [mul_zero]
  rw [he]
  exact (partial_weight v g hab hg (one_div_nonneg.mpr (hpos hab).le) h').trans
    (mul_le_of_le_one_left hC hga)

private theorem theta_sum (hb : b ≤ H) (L : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Ioc 0 H, smooth L a b BB.Count.thetaWeight x * f x) =
      ∑ x ∈ EXBrick.segment L a b, Real.log x * f x := by
  rw [outer_smooth hb, EXBrick.segment, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [BB.Count.theta_apply, JointTenth.Box.gate]
  simp only [show x.Coprime L = L.Coprime x from
    propext Nat.coprime_comm]
  by_cases hp : x.Prime <;> by_cases hc : L.Coprime x <;> simp [hp,hc]

private def kernel (H L : ℕ) (w : Weight) (x y : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 H, w q * hbKernel L q (x*y)

private theorem action_double (s : Site k L) (hb : b ≤ 2^k) (hd : d ≤ 2^k)
    (ht : b*d < L) (w : Weight) :
    action (2^k) L w (smooth L a b BB.Count.thetaWeight * smooth L c d BB.Count.thetaWeight) =
      ∑ x ∈ EXBrick.segment L a b, Real.log x *
        ∑ y ∈ EXBrick.segment L c d, Real.log y * kernel (2^k) L w x y := by
  have hu := (smooth_unit L a b BB.Count.thetaWeight).times (smooth_unit L c d BB.Count.thetaWeight)
  have hi (x y : ℕ) (hx : smooth L a b BB.Count.thetaWeight x ≠ 0)
      (hy : smooth L c d BB.Count.thetaWeight y ≠ 0) : x*y < L :=
    (Nat.mul_le_mul (mem_Ioc.mp (cut_mem hx).1).2 (mem_Ioc.mp (cut_mem hy).1).2).trans_lt ht
  unfold action assess
  simp_rw [flat_product s hu hi, theta_sum (a:=a) hb, theta_sum (a:=c) hd]
  simp only [kernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun q _ => ?_
  ring

private theorem bill_double (B : Brick 2) (H L : ℕ) (w : Weight) :
    B.bill H L w =
      ∑ x ∈ EXBrick.segment L (B.lo 0) (B.hi 0), ∑ y ∈ EXBrick.segment L (B.lo 1) (B.hi 1),
        kernel H L w x y := by
  unfold Brick.bill assess Brick.err
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← sum_product']
  refine sum_bij (fun z _ => (z 0,z 1)) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hz 0,Fintype.mem_piFinset.mp hz 1⟩
  · intro z _ u _ he
    funext j
    fin_cases j
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  · rintro ⟨x,y⟩ hxy
    refine ⟨![x,y], Fintype.mem_piFinset.mpr fun j => ?_,rfl⟩
    fin_cases j
    · exact (mem_product.mp hxy).1
    · exact (mem_product.mp hxy).2
  · intro z _
    rw [EXBrick.val, Fin.prod_univ_two]
    rfl

private theorem remove_both (ha : 4 ≤ a) (hc : 4 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℕ → ℕ → ℝ) (h : ∀ u, a ≤ u → u ≤ b → ∀ v, c ≤ v → v ≤ d →
      |∑ x ∈ EXBrick.segment L a u, Real.log x * ∑ y ∈ EXBrick.segment L c v, Real.log y * f x y| ≤ C) :
    |∑ x ∈ EXBrick.segment L a b, ∑ y ∈ EXBrick.segment L c d, f x y| ≤ C := by
  apply remove_log ha hab
  intro u hua hub
  simp only [mul_sum]
  rw [sum_comm]
  apply remove_log hc hcd
  intro v hvc hvd
  refine le_trans (le_of_eq ?_) (h u hua hub v hvc hvd)
  apply congrArg abs
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem unweight (J p : ℕ) (h : ThetaBound J p) : HighBill J p := by
  have hl : ∀ᶠ k : ℕ in atTop, (4:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.415:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.415)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by decide : 1 < (2:ℕ))))).eventually_ge_atTop 4
  unfold ThetaBound at h
  unfold HighBill
  filter_upwards [h,hl] with k hk h4 L s B hb hB hinner w hw
  have ha (j : Fin 2) : 4 ≤ B.lo j := by exact_mod_cast h4.trans (hB.lower j)
  have hbot := hinner.bot
  have htop := hinner.top
  rw [EXBrick.val, Fin.prod_univ_two] at hbot htop
  rw [bill_double]
  apply remove_both (ha 0) (ha 1) (hb.ord 0) (hb.ord 1)
  intro u hua hub v hvc hvd
  have hu : 1000*(u*v) ≤ 999*L :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hub hvd)).trans htop
  have hs := s.pos
  have hr : Rect (2^k) L (B.lo 0) u (B.lo 1) v :=
    ⟨hua,hvc,hB.lower 0,hB.lower 1,(Nat.cast_le.mpr hub).trans (hB.upper 0),
      (Nat.cast_le.mpr hvd).trans (hB.upper 1),hbot,hu⟩
  have hh := hk L s w hw _ _ _ _ hr
  rw [action_double s (hub.trans (hb.le 0)) (hvd.trans (hb.le 1)) (by omega)] at hh
  exact hh

end Wedge717
end

end

import Mathlib
import Conjectures.Erdos.P101.Part009

/-
Part of the port of ThVerg/open-math-agents pull request 275917 (commit 0d405e1df0902c7aacd088d16ad724480742e6c1,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P101.
-/


section SourceDimensionTrace

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep.Dimension
variable {d : ℕ} {a L : ℝ} {w : Triple d} {m : Fin 4 → ℝ}

theorem dot_relation (h : ∀ j, detTest m (fun r => w r j) = 0) (r : Fin 4) (x : Vec d) :
    (m 1-m r)*dot (w 0) x + (m r-m 0)*dot (w 1) x + (m 0-m 1)*dot (w r) x = 0 := by
  simp only [dot, mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  have hh := congrFun (h j) r
  rw [detTest_eq,Pi.zero_apply] at hh
  linear_combination x j * hh

theorem scalar_row {u v t x y z : ℝ} (hu : a ≤ |u|) (hv : |v| ≤ 2*L) (ht : |t| ≤ 2*L)
    (hx : 0 ≤ x) (he : u*x + v*y + t*z = 0) :
    a*x ≤ 2*L*(|y|+|z|) := by
  calc
    _ ≤ |u| * x := mul_le_mul_of_nonneg_right hu hx
    _ = |v*y+t*z| := by
      rw [← abs_of_nonneg hx, ← abs_mul, show u*x = -(v*y+t*z) by linarith only [he], abs_neg]
    _ ≤ |v*y|+|t*z| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

structure Control (a L : ℝ) (w : Triple d) : Prop where
  bound : ∃ m : Fin 4 → ℝ, (∀ r, |m r| ≤ L) ∧ (∀ r s, r ≠ s → a ≤ |m r - m s|) ∧
    ∀ j, detTest m (fun r => w r j) = 0

theorem Control.trace_le (h : Control a L w) :
    a * trace w ≤ 2*L*(2*(|dot (w 0) (w 1)| + |dot (w 1) (w 2)| +
      |dot (w 2) (w 0)|) + |dot (w 0) (w 3)| + |dot (w 1) (w 3)|) := by
  obtain ⟨m, hm, hs, hd⟩ := h.bound
  have hb (i j : Fin 4) : |m i - m j| ≤ 2*L :=
    (abs_sub _ _).trans (by linarith only [hm i, hm j])
  have h₀ := scalar_row (hs 1 2 (by decide)) (hb 2 0) (hb 0 1)
    (dot_self (w 0)) (dot_relation hd 2 (w 0))
  have h₁ := scalar_row (hs 2 0 (by decide)) (hb 0 1) (hb 1 2)
    (x := dot (w 1) (w 1)) (y := dot (w 2) (w 1)) (z := dot (w 0) (w 1))
    (dot_self _) (by linarith only [dot_relation hd 2 (w 1)])
  have h₂ := scalar_row (hs 0 1 (by decide)) (hb 1 2) (hb 2 0)
    (x := dot (w 2) (w 2)) (y := dot (w 0) (w 2)) (z := dot (w 1) (w 2))
    (dot_self _) (by linarith only [dot_relation hd 2 (w 2)])
  rw [dot_comm (w 1) (w 0)] at h₀
  rw [dot_comm (w 2) (w 1)] at h₁
  rw [dot_comm (w 0) (w 2)] at h₂
  have h₃ := scalar_row (hs 0 1 (by decide)) (hb 1 3) (hb 3 0)
    (x := dot (w 3) (w 3)) (y := dot (w 0) (w 3)) (z := dot (w 1) (w 3))
    (dot_self _) (by linarith only [dot_relation hd 3 (w 3)])
  rw [trace, Fin.sum_univ_four]
  linarith only [h₀, h₁, h₂, h₃]

theorem three_square (x y z : ℝ) :
    (|x|+|y|+|z|)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (|x|-|y|), sq_nonneg (|y|-|z|), sq_nonneg (|z|-|x|),
    sq_abs x, sq_abs y, sq_abs z]

theorem five_square (x y z u v : ℝ) :
    (2*(|x|+|y|+|z|)+|u|+|v|)^2 ≤ 36*(x^2+y^2+z^2+u^2+v^2) := by
  have hh := three_square (2*(|x|+|y|+|z|)) u v
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(|x|+|y|+|z|))] at hh
  linarith only [hh, three_square x y z, sq_nonneg u, sq_nonneg v]

theorem Control.trace_sq (h : Control a L w) (ha : 0 < a) :
    a^2 * trace w ^ 2 ≤ 144 * L^2 * cross w := by
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg ha.le (trace_nonneg w)) h.trace_le 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (five_square _ _ _ _ _) (sq_nonneg _)).trans_eq
  unfold cross
  ring

variable {Site Label : Type*} {V T : Finset Site} {atRole : Site → Fin 4 → Label}
    {v : Label → Vec d} {u : ℝ}

theorem trace_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p)) :
    a^2 * (∑ p ∈ V, trace (field atRole v p))^2 ≤
      (V.card : ℝ) * (144*L^2 * ∑ p ∈ V, cross (field atRole v p)) := by
  apply (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg a)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun p hp => (hc p hp).trace_sq ha

variable [DecidableEq Label]

theorem finite_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p))
    (hu : 0 ≤ u) (h : Signals V T atRole u) (hp : PairCap V atRole) :
    u^2 * (a^2 * (∑ p ∈ V, trace (field atRole v p))^2) ≤
      (V.card : ℝ) * (1440 * L^2 * squareSum (field atRole v) T) := by
  apply (mul_le_mul_of_nonneg_left (trace_bound ha hc) (sq_nonneg u)).trans
  rw [mul_left_comm, mul_left_comm (u^2) (144*L^2)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left (cross_bound v hu h hp) (by positivity : 0 ≤ 144*L^2)).trans_eq
  ring
theorem scaled_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p))
    {c n : ℝ} (hu : 0 < c) (hn : 0 < n) (hv : (V.card : ℝ) ≤ 9 * n^2)
    (h : Signals V T atRole (c*n)) (hp : PairCap V atRole) :
    (c^2*a^2) * ((∑ p ∈ V, trace (field atRole v p))/n^2)^2 ≤
      (12960 * L^2) * (squareSum (field atRole v) T / (n^2)^2) := by
  have hh := finite_bound ha hc (mul_pos hu hn).le h hp
  have ht := squareSum_nonneg (field atRole v) T
  have he := hh.trans (mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 1440 * L^2 * squareSum (field atRole v) T))
  field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [he]

end FourLines.FiniteRank.Sweep.Dimension
end
end SourceDimensionTrace

section SourceSweepRepeat

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

def batch (B : Rooted S) (D : S.Data) (n : ℕ) :=
  ((View.mk (0,0) n 0).nodes B 1).filter (B.chosen D)

theorem mem_batch {n : ℕ} {p : B.Node} :
    p ∈ batch B D n ↔ p.val ∈ box 0 n ∧ B.chosen D p := by
  simp only [batch,mem_filter,mem_nodes,one_mul]
  rfl

def expand (_S : Patches L a δ) : ℕ :=
  ⌈5 + (mesh L a)⁻¹ + (mesh L a)⁻¹ * (1 / Patches.threshold L δ)⌉₊

theorem expand_pos (S : Patches L a δ) : 0 < expand S := by
  have hh := mesh_pos S
  have hc := S.threshold_pos
  exact Nat.ceil_pos.mpr (by positivity)

theorem extended (h : B.Good D) (Z : B.Routing) {i : B.Incident}
    {k : ℤ} {n j : ℕ} (hn : 0 < n) (hi : i.1.val ∈ box 0 n)
    (hl : B.live D (B.carrier i)) (hb : ¬ B.bad G j i.1.val)
    (he : dyad j ≤ 1) (hk : k ∈ segment n) (hT : G.start j ≤ k.natAbs) :
    (Z.point i k).val ∈ box 0 (expand S*n) := by
  have hm := mesh_pos S
  have hδ := S.threshold_pos
  have hs : ‖B.velocity D (B.carrier i)‖ ≤ 1 / Patches.threshold L δ := by
    have hu := h.live_bound hl
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by unfold velocity; dsimp; linarith [abs_nonneg (B.wy D (B.carrier i))])
      (by unfold velocity; dsimp; linarith [abs_nonneg (B.wx D (B.carrier i))])
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  let c := (k:ℝ) • ((mesh L a)⁻¹ • B.velocity D (B.carrier i))
  have hc : ‖c‖ ≤ n * ((mesh L a)⁻¹ * (1 / Patches.threshold L δ)) := by
    unfold c
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm)]
    exact mul_le_mul (inside.mp hk) (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity) (by positivity)
  have he' : ‖indexReal ((Z.point i k).val - i.1.val) - c‖ ≤ 4 + (mesh L a)⁻¹*n := by
    refine (index_error h Z hb hT).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) he
      |>.trans (inside.mp hk)) (by positivity)
  rw [← index_le,Nat.cast_mul]
  have hid : indexReal ((Z.point i k).val - 0) = (indexReal ((Z.point i k).val - i.1.val)
      - c + c) + indexReal (i.1.val-0) := by
    rw [sub_add_cancel,← indexReal_add,sub_add_sub_cancel]
  rw [hid]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add he' hc)) (index_le.mpr hi)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  linarith only [hr]

theorem batches (G : Schedule D.tests) :
    ∃ K : ℕ, 0<K ∧ ∃ c : ℝ, 0<c ∧ ∀ {B : Rooted S}, B.Rich G →
      ∃ V : ℕ → Finset B.Node, (∀ n, V n ⊆ batch B D n) ∧
        Tendsto (fun n => ((batch B D n \ V n).card:ℝ)/(n:ℝ)^2) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ p ∈ V n, ∀ r,
          c*n ≤ (((batch B D (K*n)).filter fun b => B.atRole b r = B.atRole p r).card:ℝ) := by
  have hc := S.threshold_pos
  refine ⟨expand S,expand_pos S,Patches.threshold L δ*1/8,by positivity,?_⟩
  intro B h
  obtain ⟨Z⟩ := h.good.routing
  have ht : Thin (fun j p => gate (B.bad G j p)) :=
    ⟨.of_forall fun _ _ => gate_nonneg _,h.sparse.mono fun _ ⟨c,hc,hc'⟩ => ⟨c,hc,hc'.1⟩⟩
  obtain ⟨ν,hν,hb,hm⟩ := global.thin _ ht G.start
  let V (n : ℕ) := (batch B D n).filter (fun p => ¬ B.bad G (ν n) p.val)
  refine ⟨V,fun _ => filter_subset _ _,?_,?_⟩
  · apply squeeze_zero' (.of_forall fun _ => by positivity) _ (hm 1)
    refine .of_forall fun n => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [gate_sum,one_mul]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro p hp
    obtain ⟨hp,he⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨(mem_batch.mp hp).1,Classical.byContradiction fun hh => he (mem_filter.mpr ⟨hp,hh⟩)⟩
  have hh := (dyad_zero.comp hν).mul_const (2*(1:ℕ):ℝ)
  rw [zero_mul] at hh
  filter_upwards [eventually_ge_atTop (8:ℕ),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (dyad_zero.comp hν).eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds (by positivity : 0 < Patches.threshold L δ*1/16))]
    with n hn hT he hs
  have hn' : 0 < n := by omega
  intro p hp r
  let w := View.mk (0,0) n (ν n)
  obtain ⟨hp,hb'⟩ := mem_filter.mp hp
  obtain ⟨hp,hp'⟩ := mem_batch.mp hp
  have hl := h.good.chosen_live hp' r
  have hi : Anchor w G 1 (p,r) :=
    ⟨hl,mem_nodes.mpr (by rw [one_mul]; exact hp),hb'⟩
  obtain ⟨W,hcard,hW⟩ := steps_interval h.good Z hi (N := 1) (u := 0)
    hn' zero_lt_one (by norm_num) (by rw [one_mul]; exact_mod_cast hn)
    ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (le_of_lt hT)) (le_of_lt hs)
  apply hcard.trans
  rw [← card_image_of_injective W (Z.site_injective (p,r))]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨hk,ht,_,hp'⟩ := hW k hk
  rw [one_mul] at hk
  exact mem_filter.mpr ⟨mem_batch.mpr ⟨extended h.good Z (i := (p,r)) hn' hp hl hb'
    (le_of_lt he) hk ht,hp'⟩,Z.point_label _ _⟩

end FourLines.FiniteRank.Sweep
end
end SourceSweepRepeat

section SourceSweepBatch

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

theorem quad_card (n : ℕ) (z : Bool × Bool) : ((quad n z).card:ℝ) = (n:ℝ)^2 := by
  have hh := (quad_sum n z (fun _ => 1)).trans (signed_sum n z.1 z.2 _).symm
  rw [corner_sum] at hh
  simpa [sq] using hh

theorem cover_difference (n : ℕ) {u : Index → ℝ} {M : ℝ} (hb : ∀ p, |u p| ≤ M) :
    |(∑ p ∈ box 0 n, u p) - ∑ z, ∑ p ∈ quad (n+1) z, u p| ≤ M * (4*n+3) := by
  have h₁ := sum_cover _ _ _ (fun p => M+u p) (fun i => by
    linarith only [(abs_le.mp (hb i)).1]) (signed_cover n)
  have h₂ := sum_cover _ _ _ (fun p => M-u p) (fun i => sub_nonneg.mpr (abs_le.mp (hb i)).2)
    (signed_cover n)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_box,quad_card,
    card_univ,Fintype.card_prod,Fintype.card_bool] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem box_limit {u : Index → ℝ} {M c : ℝ} (hb : ∀ p, |u p| ≤ M)
    (h : RectMean u c) :
    Tendsto (fun n : ℕ => (∑ p ∈ box 0 n, u p) / (n:ℝ)^2) atTop (𝓝 (4*c)) := by
  have hh (z : Bool × Bool) : Tendsto (fun n : ℕ => (∑ p ∈ quad (n+1) z, u p) /
      (n:ℝ)^2) atTop (𝓝 c) := by
    have hu : Tendsto (fun n : ℕ => rectangle u z.1 z.2 (n+1) (n+1)) atTop (𝓝 c) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      obtain ⟨m,hm⟩ := h z.1 z.2 ε he
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [Real.dist_eq]
      exact hm _ (by omega) _ (by omega)
    have hv := hu.mul ((inv_nat.const_add 1).pow 2)
    rw [add_zero,one_pow,mul_one] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [quad_sum]
    push_cast
    field_simp
  have ht := tendsto_finsetSum univ (fun z _ => hh z)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,← sum_div] at ht
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num] at ht
  have hz := ((inv_nat.const_mul 4).add ((inv_nat.pow 2).const_mul 3)).const_mul M
  norm_num at hz
  refine close_limit ht 1 fun ε hε => ?_
  filter_upwards [hz.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n he hn
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),one_mul]
  apply le_trans (div_le_div_of_nonneg_right (cover_difference n hb) (sq_nonneg _))
  apply le_trans _ (le_of_lt he)
  exact le_of_eq (by field_simp)

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

theorem batch_limit (h : B.MarkRegular D v) (f : (Fin 4 → Fin d → ℝ) → ℝ)
    (hf : Continuous f) :
    ∃ μ : ℝ, Tendsto (fun n => (∑ p ∈ batch B D n, f (v ∘ B.atRole p)) / (n:ℝ)^2)
      atTop (𝓝 μ) ∧ ((∀ x, 0 ≤ f x) →
        (∃ p, B.chosen D p ∧ 0 < f (v ∘ B.atRole p)) → 0 < μ) := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨c,hc',hp⟩ := h.marks f hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fin 4 → Fin d → ℝ) C).exists_bound_of_continuousOn
    hf.continuousOn
  have hb (p : Index) : |B.markValues D v f p| ≤ max 0 M := by
    unfold markValues cells
    split
    · dsimp only
      split
      · apply le_trans _ (le_max_right _ M)
        rw [← Real.norm_eq_abs]
        apply hM
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg hC.le).mpr fun r =>
          (pi_norm_le_iff_of_nonneg hC.le).mpr (hc _)
      exact abs_zero.trans_le (le_max_left _ _)
    exact abs_zero.trans_le (le_max_left _ _)
  refine ⟨4*c,(box_limit hb hc'.1).congr' ?_,?_⟩
  · refine .of_forall fun n => ?_
    dsimp only [batch]
    rw [sum_filter,nodes_sum,one_mul]
    rfl
  rintro hn ⟨p,hp',he⟩
  exact mul_pos (by norm_num) (hp hn p hp' he)

end FourLines.FiniteRank.Sweep
end
end SourceSweepBatch

section SourceDimensionBound

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays Rooted

variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

namespace Dimension

theorem batch_card {V : Finset B.Node} {n : ℕ} (hn : 0 < n) (hV : V ⊆ batch B D n) :
    (V.card : ℝ) ≤ 9 * (n:ℝ)^2 := by
  have hh : V.card ≤ (2*n+1)^2 := by
    rw [← card_box 0]
    exact card_le_card_of_injOn Subtype.val (fun p hp => (mem_batch.mp (hV hp)).1)
      Subtype.val_injective.injOn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (V.card : ℝ) ≤ (2*(n:ℝ)+1)^2 := by exact_mod_cast hh
  exact h₂.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*(n:ℝ)+1 ≤ 3*n by linarith only [h₁]) 2).trans_eq (by ring))

theorem carrier_cap (V : Finset B.Node) : PairCap V B.atRole := by
  intro r s hrs i j
  by_cases hn : i = j
  · subst j
    have hh : (V.filter fun p => B.atRole p r = i ∧ B.atRole p s = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
      exact hrs (B.role_inj p (h₁.trans h₂.symm))
    rw [hh, card_empty]
    decide
  · apply B.pair_cap hn
    intro p hp
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
    exact ⟨⟨r,h₁⟩,s,h₂⟩

theorem isotropic_coordinates (h : B.Good D) (hv : B.MarkRegular D v) (hs : B.Spans D v) :
    ∃ T : Fin d → Vec d, Isotropic (batch B D) (field B.atRole (transform T ∘ v)) := by
  choose g hg hp using fun x y : Vec d =>
    batch_limit hv (gramTest x y) (gramTest_continuous x y)
  have hl : Limits (batch B D) (field B.atRole v) g := hg
  apply normalize hl
  intro x hx
  apply hp x x (gramTest_nonneg x)
  obtain ⟨Z⟩ := h.routing
  by_contra! h'
  apply hx
  apply hs
  intro l hl'
  obtain ⟨p, hh, he⟩ := Z.exists_chosen h hl'
  by_contra hn
  have hh' : dot ((v ∘ B.atRole p) (B.role l)) x ≠ 0 := by
    rw [Function.comp_apply, he]
    exact hn
  exact (gramTest_pos hh').not_ge (h' p hh)

theorem transformed_control (hr : B.Redraws D v) (T : Fin d → Vec d)
    {p : B.Node} (hp : B.chosen D p) :
    Control a L (field B.atRole (transform T ∘ v) p) := by
  refine ⟨B.slope ∘ B.atRole p, fun r => B.slope_bound _, fun r s h =>
    B.cross (i := (p,r)) (j := (p,s)) h, ?_⟩
  exact transform_redraw T (w := v ∘ B.atRole p) (hr p hp)

theorem bound_real {c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : B.Good D) (hv : B.MarkRegular D v) (hr : B.Redraws D v) (hs : B.Spans D v)
    {V : ℕ → Finset B.Node} (hV : ∀ n, V n ⊆ batch B D n)
    (hl : Tendsto (fun n => ((batch B D n \ V n).card : ℝ)/(n:ℝ)^2) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, Signals (V n) (batch B D (K*n)) B.atRole (c*n)) :
    (d:ℝ) ≤ 12960 * L^2 * (K:ℝ)^4 / (c^2*a^2) := by
  obtain ⟨T, ht⟩ := isotropic_coordinates h hv hs
  let w := field B.atRole (transform T ∘ v)
  obtain ⟨C, _, hC⟩ := hv.bounded
  obtain ⟨M, _, hM⟩ := transform_bound T C
  have hb (p : B.Node) : trace (w p) ≤ M :=
    hM (v ∘ B.atRole p) (fun _ _ => hC _ _)
  have ha := (S.patch 0).pos
  have h₁ := ((ht.subset_trace hV hl hb).pow 2).const_mul (c^2*a^2)
  have h₂ := (ht.enlarged_limit hK).const_mul (12960*L^2)
  have he : c^2*a^2 * (d:ℝ)^2 ≤ 12960 * L^2 * ((K:ℝ)^4*d) := by
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [hu, eventually_gt_atTop 0] with n hn hn'
    exact scaled_bound ha
      (fun p hp => transformed_control hr T (mem_batch.mp (hV n hp)).2)
      hc (Nat.cast_pos.mpr hn') (batch_card hn' (hV n)) hn (carrier_cap _)
  rw [le_div_iff₀ (by positivity : 0 < c^2*a^2)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, Nat.cast_zero, zero_mul]
    positivity
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : 0 < (d:ℝ))
    linarith only [he]

end Dimension

theorem uniform_dimension (G : Schedule D.tests) :
    ∃ dmax : ℕ, ∀ {B : Rooted S} {d : ℕ}, B.Rich G → ∀ v : B.Decoration d,
      B.MarkRegular D v → B.Redraws D v → B.Spans D v → d ≤ dmax := by
  obtain ⟨K, hK, c, hc, h⟩ := batches G
  obtain ⟨N, hN⟩ := exists_nat_gt (12960 * L^2 * (K:ℝ)^4 / (c^2*a^2))
  refine ⟨N, ?_⟩
  intro B d hb v hv hr hs
  obtain ⟨V, hV, hl, hu⟩ := h hb
  have he := Dimension.bound_real hK hc hb.good hv hr hs hV hl hu
  exact Nat.cast_le.mp (he.trans hN.le)

end FourLines.FiniteRank.Sweep
end
end SourceDimensionBound

section SourceFiniteSelection

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}

open Patches.Data

variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}

theorem MostCenters.congr {J : ℕ} {E : ℕ → Set Index} {P Q : ℕ → Index → Prop}
    (h : MostCenters J E P) (he : ∀ᶠ n in U, P n = Q n) : MostCenters J E Q := by
  intro ε hε
  filter_upwards [h ε hε,he] with n hn hk
  rw [← hk]
  exact hn

theorem ListData.reproduces (h : ListData G B v)
    (hmax : ¬∃ B' : Rooted S, ∃ w' : B'.Decoration (d+1), ListData G B' w') :
    B.Reproduces D v := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := h.spans.coefficient K
  refine ⟨C,hC,?_⟩
  intro J E z hz hg t ε hε
  let u := fun n => if ∀ p r, |z n p r| ≤ K then z n else 0
  have hu (n) (p) (r) : |u n p r| ≤ K := by
    unfold u
    split
    · rename_i hn
      exact hn p r
    · simpa using hK.le
  have he : ∀ᶠ n in U, z n = u n := hz.mono fun _ hn => (if_pos hn).symm
  have hh : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε →
      MostCenters J E (fun n q => B.GoodNear D (u n) q t ε) :=
    fun t ε hε => (hg t ε hε).congr (he.mono fun _ hn => by rw [hn])
  have hfit : MostCenters J E (fun n q => B.FitsNear D v C (u n) q t ε) := by
    by_contra hf
    exact hmax (h.augment hK hc hu hh hε hf)
  exact hfit.congr (he.mono fun _ hn => by rw [hn])

theorem ListData.regular (h : ListData G B v) : B.MarkRegular D v := by
  obtain ⟨P,_,_⟩ := h.root.rich.physical h.root.trace
  exact (P.measured h.measured).regular

theorem select_list (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ListData G B v ∧ B.Reproduces D v := by
  obtain ⟨m,hm⟩ := Sweep.uniform_dimension G
  let A := fun n => ∃ B : Rooted S, ∃ v : B.Decoration n, ListData G B v
  have hmax {n} (h : A n) : n ≤ m := by
    obtain ⟨_,v,hv⟩ := h
    exact hm hv.root.rich v hv.regular hv.redraws hv.spans
  obtain ⟨B,hB⟩ := first_list G
  have h₂ : A 2 := ⟨B,_,hB⟩
  let V := (range (m+1)).filter A
  have hh (n) : n ∈ V ↔ A n := ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax h)),h⟩⟩
  have hv : V.Nonempty := ⟨2,(hh _).mpr h₂⟩
  let d := V.max' hv
  obtain ⟨B,v,h⟩ := (hh d).mp (Finset.max'_mem _ _)
  exact ⟨d,B,v,h,h.reproduces (fun he =>
    (Nat.lt_succ_self d).not_ge (Finset.le_max' _ _ ((hh _).mpr he)))⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteSelection

section SourceCubic

open Finset
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank.Slope

variable {Site Label σ : Type*} {a : Site → Fin 4 → Label} {m : Label → ℝ}
    {v : Label → σ → ℝ}

theorem cubic_closed (ht : ∀ e, Function.Injective (m ∘ a e))
    (hr : ∀ j, (fun i => v i j) ∈ redrawings a m) : SpanClosed a v 3 := by
  intro p hp hz e u
  let s := m ∘ a e
  have hn : s 0 ≠ s 1 := (ht e).ne (by decide)
  have hne := sub_ne_zero.mpr hn.symm
  let t (j : Fin 4) := (s j - s 0)/(s 1 - s 0)
  have hti : Function.Injective t := by
    intro i j h
    exact ht e (sub_left_inj.mp ((div_left_inj' hne).mp h))
  have hv (r : Fin 4) : joinPoint (v (a e 0)) (v (a e 1)) (t r) = v (a e r) := by
    funext j
    exact (detTest_join (redraw_iff.mp (hr j) e) hn r).symm
  obtain ⟨b,_,hb⟩ := Secants.expand_form (fun y => v (a y 0)) (fun y => v (a y 1)) p 3 hp
  let f : Polynomial ℝ := ∑ i ∈ range 4, Polynomial.C (b i e) * Polynomial.X^i
  have he (x : ℝ) :
      f.eval x = MvPolynomial.eval (joinPoint (v (a e 0)) (v (a e 1)) x) p := by
    rw [hb]
    simp only [f,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
  have hd : f.natDegree ≤ 3 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    exact fun i hi => (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow _).le.trans (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hf : f = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    hti (fun r => by rw [he,hv,hz]) (by rw [Fintype.card_fin]; omega)
  rw [← he,hf,Polynomial.eval_zero]

theorem cubic_frame (hu : ∀ i, ∃ e r, a e r = i)
    (ht : ∀ e, Function.Injective (m ∘ a e))
    (hr : ∀ j, (fun i => v i j) ∈ redrawings a m)
    (hs : m ∈ evalOn v 1) : Frame a m v 2 :=
  ⟨le_rfl,hu,ht,hr,hs,cubic_closed ht hr⟩

end FourLines.FiniteRank.Slope
end
end SourceCubic

section SourceSlopeGenerate

open Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Slope

variable {Site Label σ : Type*}

open Polynomial

variable {atRole : Site → Fin 4 → Label} {m h : Label → ℝ}
    {v : Label → σ → ℝ} {D d : ℕ}

theorem piece_factor (q : Polynomial ℝ) (hd : q.natDegree ≤ d) (m h x : ℝ) :
    piece (d+1) ((X - C m) * q) x (m*x+h) = h * piece d q x (m*x+h) := by
  let y := m*x+h
  have hx : piece (d+1) (X*q) x y = y * piece d q x y := by
    rw [piece,piece,sum_range_succ',coeff_X_mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_X_mul,Nat.add_sub_add_right,pow_succ]
    ring
  have hc : piece (d+1) (C m*q) x y = m*x * piece d q x y := by
    rw [piece,piece,sum_range_succ,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le hd),mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have he : d+1-j = d-j+1 := by rw [mem_range] at hj; omega
    rw [coeff_C_mul,he,pow_succ]
    ring
  have he : piece (d+1) ((X - C m) * q) x y =
      piece (d+1) (X*q) x y - piece (d+1) (C m*q) x y := by
    simp only [piece,sub_mul,coeff_sub,sum_sub_distrib]
  rw [he,hx,hc]
  unfold y
  ring

theorem piece_add (p q : Polynomial ℝ) (d : ℕ) (h x y : ℝ) :
    piece d (p + C h * q) x y = piece d p x y + h * piece d q x y := by
  simp only [piece,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [coeff_add,coeff_C_mul]; ring

theorem redraw_scaling {u k : Label → ℝ} (hu : u ∈ redrawings atRole m)
    (hk : ∀ e, ∃ t, ∀ j, k (atRole e j) = t) :
    u * k ∈ redrawings atRole m := by
  rw [redraw_iff] at hu ⊢
  intro e
  obtain ⟨t,ht⟩ := hk e
  have he : (u*k) ∘ atRole e = t • (u ∘ atRole e) := by
    funext j
    simp only [Function.comp_apply,Pi.mul_apply,ht,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_smul,hu e,smul_zero]

theorem Frame.absorb (H : Frame atRole m v D) (hh : h ∈ redrawings atRole m)
    {target : Label → ℝ → ℝ} (hp : Reduced atRole m h v d target) :
    ∃ (P : ℕ → Label → Polynomial ℝ) (Q : Label → Polynomial ℝ),
      (∀ r < d, ∀ j, (fun i => (P r i).coeff j) ∈ redrawings atRole m) ∧
      (∀ j, (fun i => (Q i).coeff j) ∈ redrawings atRole m) ∧
      ∀ i x, target i x = (∑ r ∈ range d, piece r (P r i) x (m i * x + h i)) +
        piece d (Q i) x (m i * x + h i) := by
  obtain ⟨P,hc,ht,he⟩ := hp
  let q := fun i => P (d+1) i /ₘ (X - C (m i))
  have hq (e : Site) : ∃ t : Polynomial ℝ, t.natDegree ≤ d ∧
      (∀ j, P (d+1) (atRole e j) = (X - C (m (atRole e j))) * t) ∧
      ∀ j, q (atRole e j) = t := by
    obtain ⟨t,hd,hf⟩ := ht e
    refine ⟨t,hd,hf,fun j => ?_⟩
    unfold q
    rw [hf,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  let Q := fun i => P d i + C (h i) * q i
  refine ⟨P,Q,fun r hr j => H.redraw_linear (hc _ (by omega) j),?_,?_⟩
  · intro j
    have hr : h * (fun i => (q i).coeff j) ∈ redrawings atRole m := by
      apply redraw_scaling hh
      intro e
      obtain ⟨t,_,_,hf⟩ := hq e
      exact ⟨t.coeff j,fun r => congrArg (fun p : Polynomial ℝ => p.coeff j) (hf r)⟩
    simp only [Q,coeff_add,coeff_C_mul]
    exact Submodule.add_mem _ (H.redraw_linear (hc _ (Nat.le_succ d) j)) hr
  · intro i x
    obtain ⟨e,j,rfl⟩ := H.used i
    obtain ⟨t,hd,hf,hq⟩ := hq e
    unfold Q
    rw [he,sum_range_succ,sum_range_succ,hf,hq,piece_factor _ hd,piece_add,add_assoc]

variable {Y : Site → ℝ × ℝ}

theorem Frame.generate_one (H : Frame atRole m v D) (hi : Incident atRole Y m h)
    (hp : AffineRepresented atRole Y m h v D) : GeneratedOne atRole Y m h := by
  intro f g hfg
  obtain ⟨P,Q,hp,hq,he⟩ := H.absorb (redraw_offset _ _ _ _ hi)
    (H.reduce (by have := H.high; omega) (hp f g hfg))
  let u := fun i => (P 0 i).coeff 0
  let v' := fun i => (Q i).coeff 0
  let w := fun i => (Q i).coeff 1
  have hc (i) : f i = u i + h i * w i ∧ g i = v' i + m i * w i := by
    have e₀ := he i 0
    have e₁ := he i 1
    norm_num [piece,sum_range_succ] at e₀ e₁
    unfold u v' w
    constructor <;> linarith
  exact ⟨u,hp 0 (by decide) 0,v',hq 0,w,hq 1,funext fun i => (hc i).1,
    funext fun i => (hc i).2⟩

theorem Frame.generate_zero (H : Frame atRole m v D)
    (hp : ConstantRepresented atRole m h v D) {f : Label → ℝ}
    (hf : f ∈ redrawings atRole m) :
    ∃ a b : Label → ℝ, a ∈ evalOn v 1 ∧ b ∈ evalOn v 1 ∧
      (∀ e, ∃ t, ∀ j, b (atRole e j) = t) ∧ f = a + h * b := by
  obtain ⟨P,hc,ht,he⟩ := H.reduce (by have := H.high; omega) (hp f hf)
  refine ⟨fun i => (P 0 i).coeff 0, fun i => (P 1 i).coeff 1, hc 0 (by decide) 0,
    hc 1 (by decide) 1, ?_, ?_⟩
  · intro e
    obtain ⟨q,hq,hf⟩ := ht e
    refine ⟨q.coeff 0, fun j => ?_⟩
    change (P (0+1) (atRole e j)).coeff (0+1) = _
    rw [hf,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq),mul_zero,sub_zero]
  · funext i
    obtain ⟨e,j,rfl⟩ := H.used i
    obtain ⟨q,hq,hf⟩ := ht e
    have hh := he (atRole e j) 0
    rw [sum_range_succ,hf,piece_factor q hq] at hh
    simp only [Pi.add_apply,Pi.mul_apply,hf,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq),mul_zero,sub_zero]
    simpa [piece] using hh

end FourLines.FiniteRank.Slope
end
end SourceSlopeGenerate

section SourceSweepDetect

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

theorem detectable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] {T : Set X} {W : ℕ → Set X}
    (hd : ∀ x ∈ T, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ y ∈ W n, dist y x < ε)
    (f : E → X → ℝ) (hf : Continuous (fun z : E × X => f z.1 z.2))
    (hl : ∀ (c : ℝ) a x, f (c • a) x = c * f a x)
    (ht : ∀ a, (∀ x ∈ T, f a x = 0) → a = 0) :
    ∀ᶠ n in U, ∀ a, (∀ x ∈ W n, f a x = 0) → a = 0 := by
  by_contra hn
  have hh : ∀ᶠ n in U, ∃ a : E, (∀ x ∈ W n, f a x = 0) ∧ ‖a‖ = 1 := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with n he
    push Not at he
    obtain ⟨a,ha,ha'⟩ := he
    exact ⟨‖a‖⁻¹ • a,fun x hx => by rw [hl,ha x hx,mul_zero],
      by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖a‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha')]⟩
  let R (n : ℕ) (a : E) := (∀ x ∈ W n, f a x = 0) ∧ ‖a‖ = 1
  let a := fun n => if h : ∃ a, R n a then h.choose else 0
  have ha : ∀ᶠ n in U, R n (a n) := by
    filter_upwards [hh] with n hn
    rw [show a n = hn.choose from dif_pos hn]
    exact hn.choose_spec
  obtain ⟨b,hb,hb'⟩ := (isCompact_sphere (0:E) 1).ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter ℕ)).map a)
    (le_principal_iff.mpr (ha.mono fun _ h => mem_sphere_zero_iff_norm.mpr h.2))
  have hb₀ : Tendsto a U (𝓝 b) := hb'
  have he : b = 0 := by
    apply ht
    intro x hx
    by_contra hn
    have hu : {z : E × X | f z.1 z.2 ≠ 0} ∈ 𝓝 (b,x) :=
      (isOpen_ne_fun hf continuous_const).mem_nhds hn
    obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hB
    obtain ⟨n,h₁,h₂,y,hy,hy'⟩ := (ha.and ((hb₀.eventually hA).and (hd x hx ε hε))).exists
    exact h (show (a n,y) ∈ A ×ˢ B from ⟨h₂,hε' (Metric.mem_ball.mpr hy')⟩) (h₁.1 y hy)
  exact zero_ne_one ((by rw [he,norm_zero] : (0:ℝ) = ‖b‖).trans
    (mem_sphere_zero_iff_norm.mp hb))

end FourLines.FiniteRank.Sweep
end
end SourceSweepDetect

section SourceSweepBasis

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

theorem coordinates {T σ : Type*} [Fintype σ] (x : T → σ → ℝ) (b : ℕ) :
    ∃ (n : ℕ) (E : (Fin n → ℝ) ≃ₗ[ℝ] ↥(evalOn x b))
      (f : (Fin n → ℝ) → (σ → ℝ) → ℝ),
      Continuous (fun z : (Fin n → ℝ) × (σ → ℝ) => f z.1 z.2) ∧
      (∀ (c : ℝ) a y, f (c • a) y = c * f a y) ∧
      ∀ a i, f a (x i) = (E a).val i := by
  let V := evalOn x b
  let _ : Module.Finite ℝ V := by
    unfold V evalOn
    exact Module.Finite.map _ _
  let n := Module.finrank ℝ V
  let B := Module.finBasis ℝ V
  have hh (i : Fin n) : ∃ p : MvPolynomial σ ℝ,
      (fun t => MvPolynomial.eval (x t) p) = (B i).val := by
    obtain ⟨p,_,h⟩ := mem_evalOn.mp (B i).property
    exact ⟨p,h⟩
  choose p hp using hh
  let f := fun (a : Fin n → ℝ) (y : σ → ℝ) => ∑ i, a i * MvPolynomial.eval y (p i)
  refine ⟨n,B.equivFun.symm,f,?_,?_,?_⟩
  · exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval (p i)).comp continuous_snd))
  · intro c a y
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  intro a t
  rw [B.equivFun_symm_apply,Submodule.coe_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  exact congrArg (a i * ·) (congrFun (hp i) t)

def stableOn {T σ : Type*} (x : T → σ → ℝ) (I : Finset T) (h : T → ℝ) : Prop :=
  ∀ f g k : T → ℝ, f ∈ evalOn x 4 → g ∈ evalOn x 4 → k ∈ evalOn x 4 →
    (∀ i ∈ I, f i + h i * g i + (h i)^2 * k i = 0) → f = 0 ∧ g = 0 ∧ k = 0

theorem quad_coeffs (a b c : ℝ)
    (h : ∀ t : ℝ, |t| < 1 → a+t*b+t^2*c=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := h 0 (by norm_num)
  have h₁ := h (1/2) (by norm_num)
  have h₂ := h (-1/2) (by norm_num)
  constructor
  · linarith
  constructor <;> linarith

end FourLines.FiniteRank.Sweep
end
end SourceSweepBasis

section SourceSweepStable

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

theorem stable {T σ : Type*} [Fintype σ] (x : T → σ → ℝ)
    (I : ℕ → Finset T) (h : ℕ → T → ℝ)
    (hd : ∀ i, ∀ t : ℝ, |t| < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ l ∈ I n,
      dist (x l) (x i) < ε ∧ |h n l - t| < ε) :
    ∀ᶠ n in U, stableOn x (I n) (h n) := by
  let T₀ : Set ((σ → ℝ) × ℝ) := {y | ∃ i, y.1 = x i ∧ |y.2| < 1}
  let W (n : ℕ) : Set ((σ → ℝ) × ℝ) := {y | ∃ i ∈ I n, y = (x i,h n i)}
  have hm : ∀ y ∈ T₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ z ∈ W n, dist z y < ε := by
    rintro ⟨y,t⟩ ⟨i,rfl,ht⟩ ε he
    filter_upwards [hd i t ht ε he] with n hn
    obtain ⟨l,hl,hx,ht'⟩ := hn
    exact ⟨(x l,h n l),⟨l,hl,rfl⟩,by
      rw [Prod.dist_eq,Real.dist_eq]
      exact max_lt hx ht'⟩
  obtain ⟨b,E,f,hf,hs,he⟩ := coordinates x 4
  let F (a : Fin 3 → Fin b → ℝ) (y : (σ → ℝ) × ℝ) :=
    f (a 0) y.1 + y.2 * f (a 1) y.1 + y.2^2 * f (a 2) y.1
  have hc : Continuous (fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => F z.1 z.2) := by
    have hu (j : Fin 3) : Continuous
        (fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => f (z.1 j) z.2.1) :=
      hf.comp (f := fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => (z.1 j,z.2.1)) (by fun_prop)
    exact ((hu 0).add (continuous_snd.snd.mul (hu 1))).add
      ((continuous_snd.snd.pow 2).mul (hu 2))
  have hl (c : ℝ) (a : Fin 3 → Fin b → ℝ) (y : (σ → ℝ) × ℝ) :
      F (c • a) y = c * F a y := by
    simp only [F,Pi.smul_apply,hs]
    ring
  have ht (a : Fin 3 → Fin b → ℝ) (ha : ∀ y ∈ T₀, F a y = 0) : a = 0 := by
    have hu (i : T) : (E (a 0)).val i = 0 ∧ (E (a 1)).val i = 0 ∧ (E (a 2)).val i = 0 := by
      apply quad_coeffs
      intro t ht
      simpa only [F,he] using ha (x i,t) ⟨i,rfl,ht⟩
    funext j
    apply E.injective
    rw [Pi.zero_apply,map_zero]
    apply Subtype.ext
    funext i
    fin_cases j
    · exact (hu i).1
    · exact (hu i).2.1
    · exact (hu i).2.2
  filter_upwards [detectable hm F hc hl ht] with n hn
  intro u v w hu hv hw hz
  let a := ![E.symm ⟨u,hu⟩, E.symm ⟨v,hv⟩, E.symm ⟨w,hw⟩]
  have ha₀ : a 0 = E.symm ⟨u,hu⟩ := rfl
  have ha₁ : a 1 = E.symm ⟨v,hv⟩ := rfl
  have ha₂ : a 2 = E.symm ⟨w,hw⟩ := rfl
  have ha : a = 0 := by
    apply hn
    rintro _ ⟨i,hi,rfl⟩
    simp only [F,he,ha₀,ha₁,ha₂,
      E.apply_symm_apply]
    exact hz i hi
  have hh (j : Fin 3) : (E (a j)).val = 0 := by rw [ha,Pi.zero_apply,map_zero];rfl
  simpa only [ha₀,ha₁,ha₂,
    E.apply_symm_apply] using And.intro (hh 0) (And.intro (hh 1) (hh 2))

end FourLines.FiniteRank.Sweep
end
end SourceSweepStable

section SourceRegular

open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank.Sweep
open Arrays

open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}

variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}

namespace Cut
variable (A : Cut P G)

theorem injective_role (P : B.Physical D) (p : B.Node) :
    Function.Injective (B.slope ∘ B.atRole p) := by
  intro i j he
  by_contra hn
  exact (sub_ne_zero.mpr (show B.slope (B.atRole p i) ≠ B.slope (B.atRole p j) from
    sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le (P.blowup.transverse p p hn)))))
      (sub_eq_zero.mpr he)

theorem live_frame (P : B.Physical D) (Z : B.Routing) (h : ListData G B v) :
    Slope.Frame (liveRole P) (slope B D) (vec D v) 2 := by
  refine Slope.cubic_frame ?_ (fun e => injective_role P e.val) ?_ ?_
  · intro l
    obtain ⟨p,hp,he⟩ := Z.exists_chosen P.good l.property
    exact ⟨⟨p,hp⟩,_,Subtype.ext he⟩
  · intro j
    rw [redraw_iff]
    exact fun p => h.redraws p.val p.property j
  obtain ⟨j,hj⟩ := h.slope
  have he : slope B D = fun l => vec D v l j := funext fun l => (hj l.val l.property).symm
  rw [he]
  exact evalOn_coord _ _

theorem finite_frame (h : ListData G B v) (hw : A.Suitable w) :
    Slope.Frame (A.role w) (A.m w) (A.feat w v) 2 := by
  refine Slope.cubic_frame (A.used hw) (fun e => injective_role P e.val)
    (A.finite_redraw _ h.redraws) ?_
  obtain ⟨j,hj⟩ := h.slope
  have he : A.m w = fun l => A.feat w v l j :=
    funext fun l => (hj l.val (A.live l.property)).symm
  rw [he]
  exact evalOn_coord _ _

theorem represented (s : Survey P G U (rootView ν)) (u : Survey P G (typical J) (moving η))
    (Z : B.Routing) (hv : P.Generic v) (hs : B.Spans D v) (hr : B.Redraws D v)
    (hf : Slope.Frame (liveRole P) (slope B D) (vec D v) 2)
    (hJ : aperture P.A 4 ≤ J) (hN : J+1 ≤ A.K) (hrep : B.Reproduces D v)
    (hw : ∀ᶠ n in U, A.Suitable (rootView ν n)) :
    ∀ᶠ n in U, ¬ A.Fails (rootView ν n) v := by
  apply Ultrafilter.eventually_not.mpr
  intro hn
  obtain ⟨ε,he,k,hk,Q,hq⟩ := A.sequence (fun _ => rfl) hr hw hn
  let K := aperture P.A 1
  obtain ⟨C,hC,θ,hθ,hfit⟩ := A.fit s Z hN hq hrep K
  apply A.nonzero s u Z hv hs hr he hq hJ hN le_rfl hC hθ hfit
  apply A.first_vanish s Z (fun _ => rfl) hv hs hf (by simp at hk; omega) hq
  intro g hg hz p
  have hh := flag_mass s u hv (hJ.trans ((Nat.le_succ J).trans hN))
    (le_refl K) hN
  have hl := hh.to_zero hJ (A.moment_approx u hv le_rfl hC hθ hq hfit hg hz p)
  have ht := hl.congr (A.large_moment ν Q g p)
  simpa only [sub_add_cancel,zero_add] using (A.moment_flags s Z hv hq hg p).add ht

structure Rigid (w : View) (v : B.Decoration d) : Prop where
  good : A.Suitable w
  frame : Slope.Frame (A.role w) (A.m w) (A.feat w v) 2
  affine : GeneratedOne (A.role w) (A.X w) (A.m w) (A.h w)
  constant : Slope.ConstantRepresented (A.role w) (A.m w) (A.h w) (A.feat w v) 2
  stable : stableOn (vec D v) (A.window w) (w.height P)

theorem stable_window {Y : ℕ → View} (s : Survey P G U Y) (Z : B.Routing) (hv : P.Generic v) :
    ∀ᶠ i in U, stableOn (vec D v) (A.window (Y i)) ((Y i).height P) := by
  apply stable
  intro l t ht ε he
  filter_upwards [A.approach s Z hv l.property ht he] with i hi
  obtain ⟨k,hk,h₁,h₂⟩ := hi
  rw [Prod.dist_eq] at h₁
  exact ⟨⟨k,A.live hk⟩,A.mem_window.mpr hk,(max_lt_iff.mp h₁).1,h₂⟩

theorem product (h : stableOn (vec D v) (A.window w) (w.height P)) :
    Slope.ProductSupport (A.feat w v) (A.h w) := by
  intro f g k hf hg hk hz
  obtain ⟨p,hp,rfl⟩ := mem_evalOn.mp hf
  obtain ⟨q,hq,rfl⟩ := mem_evalOn.mp hg
  obtain ⟨r,hr,rfl⟩ := mem_evalOn.mp hk
  let F (a : MvPolynomial (Fin d) ℝ) (i : Live B D) := MvPolynomial.eval (vec D v i) a
  obtain ⟨h₁,h₂,h₃⟩ := h (F p) (F q) (F r) (mem_evalOn.mpr ⟨p,hp,rfl⟩)
    (mem_evalOn.mpr ⟨q,hq,rfl⟩) (mem_evalOn.mpr ⟨r,hr,rfl⟩)
    (fun i hi => hz ⟨i.val,A.mem_window.mp hi⟩)
  let pick (i : A.keep w) : Live B D := ⟨i.val,A.live i.property⟩
  exact ⟨funext fun i => congrFun h₁ (pick i),funext fun i => congrFun h₂ (pick i),
    funext fun i => congrFun h₃ (pick i)⟩

end Cut

structure Regular (A : Cut P G) (v : B.Decoration d) (ν : ℕ → ℕ) : Prop where
  list : ListData G B v
  reproduce : B.Reproduces D v
  localAcc : LocalAccuracy P
  survey : Survey P G atTop (rootView ν)
  rigid : ∀ᶠ n in U, A.Rigid (rootView ν n) v

theorem regular_of_list (h : ListData G B v) (hrep : B.Reproduces D v) :
    ∃ (P : B.Physical D) (A : Cut P G) (ν : ℕ → ℕ), Regular A v ν := by
  obtain ⟨P,hg,_,ha⟩ := h.root.rich.physical h.root.trace
  have ht : LocalAccuracy P := fun K J => ha J K
  have hv := P.measured h.measured
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨ν,hν⟩ := global_views h.root.rich hg
  have s : Survey P G U (rootView ν) := hν.mono U_le
  let J := aperture P.A 4
  let N := max (reachDisk P.A) (J+1)
  obtain ⟨η,u⟩ := moving_views h.root.rich hg ht J
  obtain ⟨A,hA,hw⟩ := s.good_windows Z (fun _ => rfl) N (le_max_left _ _)
  have hN : J+1 ≤ A.K := hA.symm ▸ le_max_right _ _
  have hn := A.represented s (η := η) u Z hv h.spans h.redraws (Cut.live_frame P Z h)
    (le_refl J) hN hrep hw
  refine ⟨P,A,ν,h,hrep,ht,hν,?_⟩
  filter_upwards [hw,hn,A.stable_window s Z hv] with n hw' hn' ht'
  have hf := A.finite_frame h hw'
  exact ⟨hw',hf,hf.generate_one (A.incident _) (Classical.byContradiction fun he => hn' (.inl he)),
    Classical.byContradiction (fun he => hn' (.inr he)),ht'⟩

theorem regular_exists (S : Patches L a δ) :
    ∃ (D : S.Data) (G : Schedule D.tests) (B : Rooted S) (d : ℕ)
      (v : B.Decoration d) (P : B.Physical D) (A : Cut P G) (ν : ℕ → ℕ), Regular A v ν := by
  obtain ⟨D⟩ := S.data_exists
  obtain ⟨G⟩ := D.tests_valid.schedule
  obtain ⟨d,B,v,h,hrep⟩ := Rooted.select_list G
  exact ⟨D,G,B,d,v,regular_of_list h hrep⟩

end FourLines.FiniteRank.Sweep
end
end SourceRegular

section SourceFiniteResult

open Filter Topology Finset
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank
open Arrays Sweep Rooted

variable {L a δ : ℝ}

structure Window (S : Patches L a δ) (d : ℕ) (C c : ℝ) (n : ℕ) where
  Site : Type
  Label : Type
  [sites : Fintype Site]
  [labels : Fintype Label]
  role : Site → Fin 4 → Label
  X : Site → ℝ × ℝ
  m : Label → ℝ
  h : Label → ℝ
  v : Label → Fin d → ℝ
  size : (Fintype.card Label : ℝ) ≤ C*n
  dense : c * (n:ℝ)^2 ≤ Fintype.card Site
  blowup : Blowup S role X m
  through : Incident role X m h
  frame : Slope.Frame role m v 2
  affine : GeneratedOne role X m h
  constant : Slope.ConstantRepresented role m h v 2
  product : Slope.ProductSupport v h

theorem four_windows (S : Patches L a δ) :
    ∃ (d : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ᶠ n in U, Nonempty (Window S d C c n) := by
  obtain ⟨D,G,B,d,v,P,A,ν,h⟩ := regular_exists S
  obtain ⟨Z⟩ := P.good.routing
  have s := h.survey.mono U_le
  obtain ⟨C,hC,hc⟩ := s.count Z A.K
  obtain ⟨c,he,ht⟩ := A.recurrent s Z (P.measured h.list.measured) (p := B.center)
    P.good.origin (isOpen_univ (X := Fin 4 → Feature d)) (Set.mem_univ _)
  refine ⟨d,C,c,hC,he,?_⟩
  filter_upwards [h.rigid,hc,ht,s.scale] with n hn hb hm hh
  let w := rootView ν n
  obtain ⟨V,hV,h'⟩ := hm
  refine ⟨{Site := ↥(A.marks w)
           Label := ↥(A.keep w)
           role := A.role w
           X := A.X w
           m := A.m w
           h := A.h w
           v := A.feat w v
           size := ?_
           dense := ?_
           blowup := A.blowup w hh s.geo.origin_zero
           through := A.incident w
           frame := hn.frame
           affine := hn.affine
           constant := hn.constant
           product := A.product hn.stable}⟩
  · rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hb
  · rw [Fintype.card_coe]
    exact hV.trans (Nat.cast_le.mpr (card_le_card (fun p hp => (h' p hp).1)))

end FourLines.FiniteRank
end
end SourceFiniteResult

section SourceDeriv

open scoped Classical IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace FourLines
variable {L : Type*} [Field L] [CharZero L]

private theorem smooth_adjoin (S : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ S) L := by
  let R := Algebra.adjoin ℚ S
  let K := IntermediateField.adjoin ℚ S
  have : Algebra.FormallySmooth R K :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth K L := by
    obtain ⟨B,hB⟩ := exists_isTranscendenceBasis K L
    have := hB.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hB.1
  exact Algebra.FormallySmooth.comp R K L

open TrivSqZeroExt in
private theorem lift_derivation (R : Subalgebra ℚ L)
    [Algebra.FormallySmooth R L] (φ : R →ₐ[ℚ] TrivSqZeroExt L L)
    (hφ : ∀ a : R, (φ a).fst = (a : L)) :
    ∃ D : Derivation ℚ L L, ∀ a : R, D a = (φ a).snd := by
  let _ : Algebra R (TrivSqZeroExt L L) := φ.toRingHom.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[R] L :=
    { (fstHom ℚ L L).toRingHom with commutes' := hφ }
  have hg : Function.Surjective g := fun x => ⟨inl x, rfl⟩
  have hk : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq L L⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R L) g hg hk
  have hF (x : L) : (F x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) g hg hk x
  let d : L →ₗ[ℚ] L :=
    ((sndHom L L).toAddMonoidHom.comp F.toRingHom.toAddMonoidHom).toRatLinearMap
  have h1 : d 1 = 0 := by
    change (F 1).snd = 0
    rw [map_one]
    rfl
  have hm (x y : L) : d (x * y) = x • d y + y • d x := by
    change (F (x * y)).snd = x • (F y).snd + y • (F x).snd
    rw [map_mul, snd_mul, hF, hF, op_smul_eq_smul]
  refine ⟨⟨d,h1,hm⟩, fun a => ?_⟩
  change (F (algebraMap R L a)).snd = (φ a).snd
  rw [F.commutes]
  rfl

theorem exists_derivation_of_independent {ι : Type*} {v : ι → L}
    (hv : AlgebraicIndependent ℚ v) (f : ι → L) :
    ∃ D : Derivation ℚ L L, ∀ i, D (v i) = f i := by
  let R := Algebra.adjoin ℚ (Set.range v)
  have : Algebra.FormallySmooth R L := smooth_adjoin _
  let M : ι → TrivSqZeroExt L L := fun i => ⟨v i, f i⟩
  let H : MvPolynomial ι ℚ →ₐ[ℚ] TrivSqZeroExt L L := MvPolynomial.aeval M
  let φ : R →ₐ[ℚ] TrivSqZeroExt L L := H.comp hv.aevalEquiv.symm.toAlgHom
  have hX (i : ι) : H (MvPolynomial.X i) = M i := MvPolynomial.aeval_X M i
  have hH : (TrivSqZeroExt.fstHom ℚ L L).comp H = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, hX, MvPolynomial.aeval_X]
    rfl
  have hφ (a : R) : (φ a).fst = (a : L) := by
    obtain ⟨p, rfl⟩ := hv.aevalEquiv.surjective a
    change (H (hv.aevalEquiv.symm (hv.aevalEquiv p))).fst = _
    rw [AlgEquiv.symm_apply_apply, hv.aevalEquiv_apply_coe]
    exact DFunLike.congr_fun hH p
  obtain ⟨D,hD⟩ := lift_derivation R φ hφ
  refine ⟨D,fun i => ?_⟩
  have hi := hD (hv.aevalEquiv (MvPolynomial.X i))
  change D (hv.aevalEquiv (MvPolynomial.X i) : L) =
    (H (hv.aevalEquiv.symm (hv.aevalEquiv (MvPolynomial.X i)))).snd at hi
  rw [hv.aevalEquiv_apply_coe, MvPolynomial.aeval_X, AlgEquiv.symm_apply_apply, hX] at hi
  exact hi

theorem algebraic_of_deriv {x : L} (h : ∀ D : Derivation ℚ L L, D x = 0) : IsAlgebraic ℚ x := by
  by_contra ht
  have ha : AlgebraicIndependent ℚ (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  obtain ⟨D,hD⟩ := exists_derivation_of_independent ha (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

end FourLines
end
end SourceDeriv

section SourceAlgebraic

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Gauge

abbrev Der := Derivation ℚ ℝ ℝ

variable {J : Type*} (w : Der → J → ℝ)

def Proportional (i j : J) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ ∀ D, D q = (w D i - w D j) * q

def relation : Setoid J where
  r := Proportional w
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · exact fun i => ⟨1,one_ne_zero,fun D => by simp⟩
    · rintro i j ⟨q,hq,h⟩
      refine ⟨q⁻¹,inv_ne_zero hq,fun D => ?_⟩
      rw [D.leibniz_inv,smul_eq_mul,h]
      field_simp
      ring
    · rintro i j k ⟨q,hq,h⟩ ⟨q',hq',h'⟩
      refine ⟨q*q',mul_ne_zero hq hq',fun D => ?_⟩
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,h,h']
      ring

theorem scales :
    ∃ s : J → ℝ, (∀ i, s i ≠ 0) ∧ ∀ i j (q : ℝ),
      (∀ D, D q = (w D i - w D j) * q) → IsAlgebraic ℚ (q*s j/s i) := by
  let R := relation w
  let c (i : J) := Quotient.out (Quotient.mk R i)
  have he (i : J) : Proportional w i (c i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk R i)).symm
  choose s hs hD using he
  refine ⟨s,hs,?_⟩
  intro i j q h
  by_cases hq : q = 0
  · apply algebraic_of_deriv
    intro D
    simp [hq]
  have hc : c i = c j := congrArg Quotient.out
    (show Quotient.mk R i = Quotient.mk R j from Quotient.sound ⟨q,hq,h⟩)
  apply algebraic_of_deriv
  intro D
  rw [D.leibniz_div,D.leibniz,h,hD,hD,hc]
  simp only [smul_eq_mul]
  ring

end Gauge

open Gauge

variable {Site Label : Type*} {a : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ}

def weight (a : Site → Fin 4 → Label) (m : Label → ℝ) (e : Site) (r : Fin 4) :=
  (m (a e r) - m (a e 0)) / (m (a e 1) - m (a e 0))

theorem motion_deriv (hi : Incident a X m h) (hg : GeneratedOne a X m h) (D : Der) :
    ∃ w ∈ redrawings a m, (D ∘ m) - m*w ∈ redrawings a m := by
  have ha : AffineSection a X m (D ∘ h) (D ∘ m) := by
    intro e
    have hde (r : Fin 4) : (D ∘ h) (a e r) + (D ∘ m) (a e r) * (X e).1 =
        D (X e).2 + (-D (X e).1) * (m ∘ a e) r := by
      simp only [Function.comp_apply,hi e r,map_add,D.leibniz,smul_eq_mul]
      ring
    dsimp only
    simp_rw [hde]
    exact detTest_affine _ _ _
  obtain ⟨_,_,u,hu,w,hw,_,he⟩ := hg _ _ ha
  exact ⟨w,hw,by rw [he,add_sub_cancel_right]; exact hu⟩

theorem weight_eq (ht : ∀ e, Function.Injective (m ∘ a e))
    {z : Label → ℝ} (hz : z ∈ redrawings a m) (e : Site) (r : Fin 4) :
    z (a e r) = z (a e 0) + weight a m e r * (z (a e 1) - z (a e 0)) :=
  detTest_join (redraw_iff.mp hz e) ((ht e).ne (by decide)) r

theorem weight_mul (ht : ∀ e, Function.Injective (m ∘ a e)) (e : Site) (r : Fin 4) :
    m (a e r) - m (a e 0) = weight a m e r * (m (a e 1) - m (a e 0)) := by
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ((ht e).ne (by decide)))).symm

theorem weight_deriv (ht : ∀ e, Function.Injective (m ∘ a e)) {D : Der} {w : Label → ℝ}
    (hw : w ∈ redrawings a m) (hu : (D ∘ m) - m*w ∈ redrawings a m)
    (e : Site) (r : Fin 4) :
    D (weight a m e r) = (w (a e r) - w (a e 1)) * weight a m e r ∧
    D (1 - weight a m e r) = (w (a e r) - w (a e 0)) * (1 - weight a m e r) := by
  have hb : m (a e 1) - m (a e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have he := weight_eq ht hu e r
  have hv := weight_eq ht hw e r
  simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply] at he
  have hh := congrArg D (weight_mul ht e r)
  simp only [map_sub,D.leibniz,smul_eq_mul] at hh
  have hd : D (weight a m e r) = (w (a e r) - w (a e 1)) * weight a m e r := by
    apply mul_right_cancel₀ hb
    linear_combination he - hh + w (a e r) * weight_mul ht e r + m (a e 0) * hv
  refine ⟨hd,?_⟩
  rw [map_sub,D.map_one_eq_zero,hd]
  linear_combination -hv

theorem algebraic_weights (hi : Incident a X m h) (hg : GeneratedOne a X m h)
    (ht : ∀ e, Function.Injective (m ∘ a e)) :
    ∃ s : Label → ℝ, (∀ i, s i ≠ 0) ∧ ∀ e r,
      IsAlgebraic ℚ ((1-weight a m e r) * s (a e 0) / s (a e r)) ∧
      IsAlgebraic ℚ (weight a m e r * s (a e 1) / s (a e r)) := by
  choose w hw hu using motion_deriv hi hg
  obtain ⟨s,hs,h⟩ := scales w
  exact ⟨s,hs,fun e r =>
    ⟨h _ _ _ (fun D => (weight_deriv ht (hw D) (hu D) e r).2),
    h _ _ _ (fun D => (weight_deriv ht (hw D) (hu D) e r).1)⟩⟩

end FourLines.FiniteRank
end
end SourceAlgebraic

section SourcePerturb

open Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.Correction

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem pseudoinverse (D : E →ₗ[ℝ] F) :
    ∃ R : F →ₗ[ℝ] E, ∀ e, D (R (D e)) = D e := by
  obtain ⟨A,hA⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨B,hB⟩ := D.range.subtype.exists_leftInverse_of_injective D.range.ker_subtype
  refine ⟨A.comp B,fun e => ?_⟩
  have hh : B (D e) = D.rangeRestrict e := LinearMap.congr_fun hB (D.rangeRestrict e)
  rw [LinearMap.comp_apply,hh]
  exact congrArg Subtype.val (LinearMap.congr_fun hA (D.rangeRestrict e))

theorem split_kernel (D : E →ₗ[ℝ] G) (J : F →ₗ[ℝ] E) (h : D.ker ≤ J.range) :
    ∃ (R : G →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F),
      (∀ e, D (R (D e)) = D e) ∧ ∀ e, R (D e) + J (Q e) = e := by
  obtain ⟨R,hR⟩ := pseudoinverse D
  obtain ⟨K,hK⟩ := pseudoinverse J
  refine ⟨R,K.comp (LinearMap.id - R.comp D),hR,fun e => ?_⟩
  have hm : e - R (D e) ∈ D.ker := LinearMap.mem_ker.mpr (by rw [map_sub,hR,sub_self])
  obtain ⟨u,hu⟩ := h hm
  change R (D e) + J (K (e - R (D e))) = e
  rw [← hu,hK,hu,add_sub_cancel]

variable [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}

theorem op_limit (A : ι → E →ₗ[ℝ] E) (h : ∀ e, Tendsto (fun n => A n e) l (𝓝 e)) :
    Tendsto (fun n => (A n).toContinuousLinearMap) l (𝓝 (1 : E →L[ℝ] E)) := by
  let b := Module.finBasis ℝ E
  let Φ : (Fin (Module.finrank ℝ E) → E) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have he (f : E →ₗ[ℝ] E) : Φ (fun i => f (b i)) = f.toContinuousLinearMap := by
    change LinearMap.toContinuousLinearMap (b.constr ℝ _) = _
    rw [b.constr_self]
  have hid : Φ b = 1 := he LinearMap.id
  have hh : Tendsto (fun n i => A n (b i)) l (𝓝 (fun i => b i)) :=
    tendsto_pi_nhds.mpr fun i => h (b i)
  have ht := (Φ.continuous_of_finiteDimensional.tendsto b).comp hh
  simpa only [Function.comp_def,he,hid] using ht

theorem solve_near_id (A : ι → E →ₗ[ℝ] E) (h : ∀ e, Tendsto (fun n => A n e) l (𝓝 e))
    (v : ι → E) (u : E) (hv : Tendsto v l (𝓝 u)) :
    ∃ w : ι → E, Tendsto w l (𝓝 u) ∧ ∀ᶠ n in l, A n (w n) = v n := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B (n) := (A n).toContinuousLinearMap
  have hb : Tendsto B l (𝓝 (1 : E →L[ℝ] E)) := op_limit A h
  have hu : ∀ᶠ n in l, IsUnit (B n) := hb.eventually (Units.isOpen.eventually_mem isUnit_one)
  have hi : Tendsto (fun n => Ring.inverse (B n)) l (𝓝 1) := by
    have hc : ContinuousAt Ring.inverse (1 : E →L[ℝ] E) :=
      NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)
    simpa only [Function.comp_def,Ring.inverse_one] using hc.tendsto.comp hb
  have happ : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨fun n => Ring.inverse (B n) (v n),(happ.tendsto _).comp (hi.prodMk_nhds hv),?_⟩
  filter_upwards [hu] with n hn
  change (B n * Ring.inverse (B n)) (v n) = v n
  rw [Ring.mul_inverse_cancel _ hn,one_apply_eq_self]

variable [FiniteDimensional ℝ G]

theorem kernel_lift (D : E →ₗ[ℝ] G) (J : F →ₗ[ℝ] E) (h : D.ker ≤ J.range)
    (A : ι → E →ₗ[ℝ] G) (B : ι → F →ₗ[ℝ] E)
    (ha : ∀ x, Tendsto (fun n => A n x) l (𝓝 (D x)))
    (hb : ∀ x, Tendsto (fun n => B n x) l (𝓝 (J x)))
    (hc : ∀ᶠ n in l, ∀ z, A n (B n z) = 0)
    (x : ι → E) (hx : Tendsto x l (𝓝 0)) (hg : ∀ᶠ n in l, A n (x n) = 0) :
    ∃ z : ι → F, Tendsto z l (𝓝 0) ∧ ∀ᶠ n in l, B n (z n) = x n := by
  obtain ⟨R,Q,hR,hQ⟩ := split_kernel D J h
  let W (n) := R.comp D + (B n).comp Q
  have hw (e) : Tendsto (fun n => W n e) l (𝓝 e) := by
    have ht := (tendsto_const_nhds (x := R (D e))).add (hb (Q e))
    rw [hQ] at ht
    exact ht
  obtain ⟨y,hy,hy'⟩ := solve_near_id W hw x 0 hx
  let Z (n) := LinearMap.id + (A n - D).comp R
  have hz (v : G) : Tendsto (fun n => Z n v) l (𝓝 v) := by
    have ht := (tendsto_const_nhds (x := v)).add ((ha (R v)).sub (tendsto_const_nhds (x := D (R v))))
    rw [sub_self,add_zero] at ht
    exact ht
  have hq : Tendsto (fun n => Q (y n)) l (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using
      (Q.continuous_of_finiteDimensional.tendsto _).comp hy
  have hi : ∀ᶠ n in l, Function.Injective (Z n) := by
    let : CompleteSpace G := FiniteDimensional.complete ℝ G
    have ht : ∀ᶠ n in l, IsUnit (LinearMap.toContinuousLinearMap (Z n)) :=
      (op_limit Z hz).eventually (Units.isOpen.eventually_mem isUnit_one)
    filter_upwards [ht] with n hn
    intro a b he
    let C : G →L[ℝ] G := (Z n).toContinuousLinearMap
    have hi := congrArg (fun g : G => Ring.inverse C g) he
    change (Ring.inverse C * C) a =
      (Ring.inverse C * C) b at hi
    rwa [Ring.inverse_mul_cancel C hn,one_apply_eq_self,one_apply_eq_self] at hi
  refine ⟨fun n => Q (y n),hq,?_⟩
  filter_upwards [hi,hy',hc,hg] with n hin he hb' hx'
  have hz : D (y n) = 0 := by
    apply hin
    rw [map_zero,← hx',← he]
    simp only [W,Z,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
      LinearMap.sub_apply,hR,map_add,hb']
    abel
  simpa only [W,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,zero_add] using he

end FourLines.Correction
end
end SourcePerturb

section SourceExact

open Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*}

namespace LineMotion

variable (a : Site → Fin 4 → Label) (m : Label → ℝ)

abbrev Three := ↥(redrawings a m) × ↥(redrawings a m) × ↥(redrawings a m)

def test (Y : Site → ℝ × ℝ) : ((Label → ℝ) × (Label → ℝ)) →ₗ[ℝ] (Site → Fin 4 → ℝ) where
  toFun w e := detTest (m ∘ a e) (fun r => w.1 (a e r) + w.2 (a e r) * (Y e).1)
  map_add' u v := by
    funext e r
    simp only [detTest_eq,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' c w := by
    funext e r
    simp only [detTest_eq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def vary (u v : Label → ℝ) : Three a m →ₗ[ℝ] ((Label → ℝ) × (Label → ℝ)) where
  toFun q := (q.1.val + v*q.2.2.val, q.2.1.val + u*q.2.2.val)
  map_add' q r := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add] <;> ring
  map_smul' c q := by
    apply Prod.ext <;> simp [smul_add]

theorem test_kernel {X : Site → ℝ × ℝ} {h : Label → ℝ} (hg : GeneratedOne a X m h) :
    (test a m X).ker ≤ (vary a m m h).range := by
  intro w hw
  have he : AffineSection a X m w.1 w.2 :=
    fun e => congrFun (LinearMap.mem_ker.mp hw) e
  obtain ⟨u,hu,v,hv,z,hz,h0,h1⟩ := hg _ _ he
  exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨z,hz⟩),Prod.ext h0.symm h1.symm⟩

theorem composed {Y : Site → ℝ × ℝ} {u v : Label → ℝ}
    (hy : Incident a Y u v) (q : Three a m) : test a m Y (vary a m u v q) = 0 := by
  funext e
  have hh : q.1.val + (Y e).1 • q.2.1.val + (Y e).2 • q.2.2.val ∈ redrawings a m :=
    Submodule.add_mem _ (Submodule.add_mem _ q.1.property
      (Submodule.smul_mem _ _ q.2.1.property)) (Submodule.smul_mem _ _ q.2.2.property)
  refine Eq.trans ?_ (redraw_iff.mp hh e)
  change detTest _ (fun r => (q.1.val + v*q.2.2.val) (a e r) +
    (q.2.1.val + u*q.2.2.val) (a e r) * (Y e).1) = _
  congr 1
  funext r
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hy e r]
  ring

theorem difference {X Y : Site → ℝ × ℝ} {h u v : Label → ℝ} (hi : Incident a X m h)
    (hy : Incident a Y u v) : test a m Y (h-v,m-u) = 0 := by
  funext e
  have hh : h + (Y e).1 • m - (Y e).2 • (1 : Label → ℝ) ∈ redrawings a m :=
    Submodule.sub_mem _ (Submodule.add_mem _ (redraw_offset _ _ _ _ hi)
      (Submodule.smul_mem _ _ (redraw_slope _ _))) (Submodule.smul_mem _ _ (redraw_one _ _))
  refine Eq.trans ?_ (redraw_iff.mp hh e)
  change detTest _ (fun r => (h-v) (a e r) + (m-u) (a e r) * (Y e).1) = _
  congr 1
  funext r
  simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
    smul_eq_mul,hy e r]
  ring

end LineMotion

variable {ι : Type*} {l : Filter ι} [Fintype Site] [Fintype Label]
    {atRole : Site → Fin 4 → Label} {X : Site → ℝ × ℝ} {m h : Label → ℝ}

def Liftable (atRole : Site → Fin 4 → Label) (m u v : Label → ℝ) : Prop :=
  ∃ b ∈ redrawings atRole m, (∀ i, b i ≠ 0) ∧ u * b ∈ redrawings atRole m ∧
    v * b ∈ redrawings atRole m

open LineMotion in
set_option maxHeartbeats 800000 in
theorem exact_projection (hi : Incident atRole X m h) (hgen : GeneratedOne atRole X m h)
    (Y : ι → Site → ℝ × ℝ) (u v : ι → Label → ℝ)
    (hX : ∀ e, Tendsto (fun n => Y n e) l (𝓝 (X e)))
    (hm : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i)))
    (hh : ∀ i, Tendsto (fun n => v n i) l (𝓝 (h i)))
    (hy : ∀ᶠ n in l, Incident atRole (Y n) (u n) (v n)) :
    ∀ᶠ n in l, Liftable atRole m (u n) (v n) := by
  let A (n) := test atRole m (Y n)
  let B (n) := vary atRole m (u n) (v n)
  let x (n) := (h - v n, m - u n)
  let H (e) := detTest (m ∘ atRole e)
  have ha (w) : Tendsto (fun n => A n w) l (𝓝 (test atRole m X w)) := by
    apply tendsto_pi_nhds.mpr
    intro e
    let f (z : ℝ × ℝ) (r) := w.1 (atRole e r) + w.2 (atRole e r) * z.1
    have ht : Tendsto (fun n => f (Y n e)) l (𝓝 (f (X e))) :=
      tendsto_pi_nhds.mpr fun _ =>
        tendsto_const_nhds.add (tendsto_const_nhds.mul (hX e).fst_nhds)
    exact ((H e).continuous_of_finiteDimensional.tendsto _).comp ht
  have hb (q) : Tendsto (fun n => B n q) l (𝓝 (vary atRole m m h q)) := by
    exact (tendsto_const_nhds.add ((tendsto_pi_nhds.mpr hh).mul tendsto_const_nhds)).prodMk_nhds
      (tendsto_const_nhds.add ((tendsto_pi_nhds.mpr hm).mul tendsto_const_nhds))
  have hx : Tendsto x l (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := m)).sub (tendsto_pi_nhds.mpr hm)
    have hv := (tendsto_const_nhds (x := h)).sub (tendsto_pi_nhds.mpr hh)
    rw [sub_self] at hu hv
    exact hv.prodMk_nhds hu
  obtain ⟨q,hq,hq'⟩ := Correction.kernel_lift _ _ (test_kernel _ _ hgen)
    A B ha hb (hy.mono fun _ hn => composed _ _ hn) x hx
      (hy.mono fun _ hn => difference _ _ hi hn)
  have hn : ∀ᶠ n in l, ∀ i, (1 + (q n).2.2.val i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun w : Three atRole m => 1 + w.2.2.val i) :=
      continuous_const.add ((continuous_apply _).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    exact ((hc.tendsto 0).comp hq).eventually
      (isOpen_ne.mem_nhds (by simp))
  filter_upwards [hq',hn] with n he hn'
  let a := (q n).1.val
  let c := (q n).2.1.val
  let b := (q n).2.2.val
  change (a + v n * b,c + u n * b) = (h - v n,m - u n) at he
  have hu : u n * (1 + b) = m - c := by
    have ht := congrArg Prod.snd he
    change c + u n * b = m - u n at ht
    rw [mul_add,mul_one]
    have ht' := eq_sub_iff_add_eq.mp ht
    rw [← ht']
    abel
  have hv : v n * (1 + b) = h - a := by
    have ht := congrArg Prod.fst he
    change a + v n * b = h - v n at ht
    rw [mul_add,mul_one]
    have ht' := eq_sub_iff_add_eq.mp ht
    rw [← ht']
    abel
  refine ⟨1+b,Submodule.add_mem _ (redraw_one _ _) (q n).2.2.property,hn',?_,?_⟩
  · rw [hu]
    exact Submodule.sub_mem _ (redraw_slope _ _) (q n).2.1.property
  · rw [hv]
    exact Submodule.sub_mem _ (redraw_offset _ _ _ _ hi) (q n).1.property

end FourLines.FiniteRank
end
end SourceExact

section SourceRatio

open Filter Topology
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {a : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h u v : Label → ℝ}

def cr (a : Site → Fin 4 → Label) (m : Label → ℝ) (e : Site) :=
  weight a m e 2 * (1-weight a m e 3) / (weight a m e 3 * (1-weight a m e 2))

def scaledW (a : Site → Fin 4 → Label) (m s : Label → ℝ) (e : Site) (r : Fin 4) :=
  weight a m e r * s (a e 1) / s (a e r)

def scaledV (a : Site → Fin 4 → Label) (m s : Label → ℝ) (e : Site) (r : Fin 4) :=
  (1-weight a m e r) * s (a e 0) / s (a e r)

theorem cr_scaled (s : Label → ℝ) (hs : ∀ i, s i ≠ 0) (e : Site) :
    cr a m e =
      scaledW a m s e 2 * scaledV a m s e 3 /
      (scaledW a m s e 3 * scaledV a m s e 2) := by
  let k := s (a e 1) * s (a e 0) / (s (a e 2) * s (a e 3))
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (hs _) (hs _)) (mul_ne_zero (hs _) (hs _))
  rw [cr,← mul_div_mul_right _ _ hk]
  unfold scaledW scaledV k
  congr 1 <;> ring

theorem cr_algebraic (hi : Incident a X m h) (hg : GeneratedOne a X m h)
    (ht : ∀ e, Function.Injective (m ∘ a e)) (e : Site) : IsAlgebraic ℚ (cr a m e) := by
  obtain ⟨s,hs,hh⟩ := algebraic_weights hi hg ht
  rw [cr_scaled s hs e]
  rw [div_eq_mul_inv]
  exact ((hh e 2).2.mul (hh e 3).1).mul
    (IsAlgebraic.inv_iff.mpr ((hh e 3).2.mul (hh e 2).1))

theorem cr_transport (ht : ∀ e, Function.Injective (m ∘ a e))
    (hu : ∀ e, Function.Injective (u ∘ a e)) (hl : Liftable a m u v) (e : Site) :
    cr a u e = cr a m e := by
  obtain ⟨b,hb,hb',hg,_⟩ := hl
  have he (r : Fin 4) : weight a u e r = scaledW a m b e r := by
    have hz := weight_eq ht hg e r
    simp only [Pi.mul_apply] at hz
    have hne : u (a e 1) - u (a e 0) ≠ 0 := sub_ne_zero.mpr ((hu e).ne (by decide))
    unfold scaledW
    unfold weight
    apply (div_eq_div_iff hne (hb' _)).mpr
    change (u (a e r) - u (a e 0)) * b (a e r) =
      weight a m e r * b (a e 1) * (u (a e 1) - u (a e 0))
    linear_combination hz - u (a e 0) * weight_eq ht hb e r
  have hv (r : Fin 4) : 1 - weight a u e r = scaledV a m b e r := by
    rw [he,scaledW,scaledV]
    field_simp [hb']
    linarith only [weight_eq ht hb e r]
  rw [cr_scaled b hb' (m := m) e,cr,hv,hv,he,he]

theorem cr_eventually {ι : Type*} {l : Filter ι} [Fintype Site] [Fintype Label]
    (hi : Incident a X m h) (hg : GeneratedOne a X m h)
    (ht : ∀ e, Function.Injective (m ∘ a e))
    (Y : ι → Site → ℝ × ℝ) (u v : ι → Label → ℝ)
    (hX : ∀ e, Tendsto (fun n => Y n e) l (𝓝 (X e)))
    (hm : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i)))
    (hh : ∀ i, Tendsto (fun n => v n i) l (𝓝 (h i)))
    (hy : ∀ᶠ n in l, Incident a (Y n) (u n) (v n)) :
    ∀ᶠ n in l, ∀ e, cr a (u n) e = cr a m e ∧ IsAlgebraic ℚ (cr a (u n) e) := by
  have hu : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ a e) := by
    apply eventually_all.mpr
    intro e
    have hn (r t : Fin 4) : ∀ᶠ n in l, u n (a e r) = u n (a e t) → r = t := by
      by_cases h : r = t
      · exact .of_forall fun _ _ => h
      · have hh := ((hm (a e r)).sub (hm (a e t))).eventually_ne
          (sub_ne_zero.mpr ((ht e).ne h))
        exact hh.mono fun _ he h' => (he (sub_eq_zero.mpr h')).elim
    filter_upwards [eventually_all.mpr fun r => eventually_all.mpr (hn r)] with n hn'
    exact fun r t => hn' r t
  filter_upwards [exact_projection hi hg Y u v hX hm hh hy,hu] with n hl hn
  intro e
  rw [cr_transport ht hn hl]
  exact ⟨rfl,cr_algebraic hi hg ht e⟩

end FourLines.FiniteRank
end
end SourceRatio

section SourceStraight

open Filter Topology Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank
open Arrays

variable {F : Family} {L a δ : ℝ} {S : Patches L a δ}

def GraphPatch.Straight (P : GraphPatch F L a) : Prop :=
  ∀ i ∈ P.labels, ∀ x : ℝ, |x| ≤ 1 →
    P.slope i x = P.slope i 0 ∧ P.graph i x = P.slope i 0 * x + P.graph i 0

def GraphPatch.ratio (P : GraphPatch F L a) (z : (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  cr (fun y r => port F r y) (fun i => P.slope i 0) z

variable {Site Label : Type*} [Fintype Site] [Fintype Label]
    {atRole : Site → Fin 4 → Label} {X : Site → ℝ × ℝ} {m h : Label → ℝ}

namespace Blowup

variable (B : Blowup S atRole X m)

def newX (B : Blowup S atRole X m) (n : ℕ) (e : Site) :=
  magnify (B.origin n) (B.scale n) ((S.patch n).loc (B.z e n))

def newM (B : Blowup S atRole X m) (n : ℕ) (i : Label) :=
  (S.patch n).slope (B.i i n) 0

def newH (B : Blowup S atRole X m) (n : ℕ) (i : Label) :=
  ((S.patch n).graph (B.i i n) 0 + B.newM n i * (B.origin n).1 - (B.origin n).2) / B.scale n

omit [Fintype Label] in
theorem realized (hs : ∀ n, (S.patch n).Straight) :
    ∀ᶠ n in U, Incident atRole (B.newX n) (B.newM n) (B.newH n) := by
  apply eventually_all.mpr
  intro e
  apply eventually_all.mpr
  intro r
  filter_upwards [B.site e,B.through e r] with n he ht
  obtain ⟨hl,hh⟩ := (S.patch n).through _ he r
  rw [ht] at hl hh
  rw [(hs n _ hl _ ((S.patch n).horiz _ he)).2] at hh
  simp only [newX,magnify,newH,newM,← hh]
  ring

omit [Fintype Label] [Fintype Site] in
theorem newM_limit (hs : ∀ n, (S.patch n).Straight)
    (hu : ∀ i, ∃ e r, atRole e r = i) (i : Label) :
    Tendsto (fun n => B.newM n i) U (𝓝 (m i)) := by
  obtain ⟨e,r,rfl⟩ := hu i
  apply (B.slope e r).congr'
  filter_upwards [B.site e,B.label (atRole e r)] with n he hl
  exact (hs n _ hl _ ((S.patch n).horiz _ he)).1

omit [Fintype Label] in
theorem newH_limit (hs : ∀ n, (S.patch n).Straight)
    (hu : ∀ i, ∃ e r, atRole e r = i) (hi : Incident atRole X m h) (i : Label) :
    Tendsto (fun n => B.newH n i) U (𝓝 (h i)) := by
  obtain ⟨e,r,rfl⟩ := hu i
  rw [show h (atRole e r) = (X e).2 - m (atRole e r) * (X e).1 by linarith only [hi e r]]
  apply ((B.locY e).sub ((B.newM_limit hs hu _).mul (B.locX e))).congr'
  filter_upwards [B.realized hs] with n hn
  change (B.newX n e).2 - _ * (B.newX n e).1 = _
  rw [hn e r,add_sub_cancel_left]

omit [Fintype Label] [Fintype Site] in
theorem ratio_eq (e : Site) :
    ∀ᶠ n in U, (S.patch n).ratio (B.z e n) = cr atRole (B.newM n) e := by
  filter_upwards [eventually_all.mpr (B.through e)] with n hn
  simp only [GraphPatch.ratio,cr,weight,newM,hn]

theorem transferred (hs : ∀ n, (S.patch n).Straight)
    (hu : ∀ i, ∃ e r, atRole e r = i) (hi : Incident atRole X m h)
    (hg : GeneratedOne atRole X m h) (ht : ∀ e, Function.Injective (m ∘ atRole e)) :
    ∀ᶠ n in U, ∀ e, (S.patch n).ratio (B.z e n) = cr atRole m e ∧
      IsAlgebraic ℚ ((S.patch n).ratio (B.z e n)) := by
  filter_upwards [cr_eventually hi hg ht B.newX B.newM B.newH B.loc
    (B.newM_limit hs hu) (B.newH_limit hs hu hi) (B.realized hs),
    eventually_all.mpr B.ratio_eq] with n hn he
  intro e
  rw [he e]
  exact hn e

end Blowup

theorem Patches.fixed_ratio (S : Patches L a δ) (hs : ∀ n, (S.patch n).Straight) :
    ∃ r : ℝ, IsAlgebraic ℚ r ∧
      ∀ᶠ n in U, ∃ z ∈ (S.fam n).centers, (S.patch n).ratio z = r := by
  obtain ⟨d,C,c,_,hc,hw⟩ := four_windows S
  obtain ⟨n,⟨W⟩,hn⟩ := (hw.and ((eventually_gt_atTop 0).filter_mono U_le)).exists
  let : Fintype W.Site := W.sites
  let : Fintype W.Label := W.labels
  have hh : (0 : ℝ) < Fintype.card W.Site :=
    lt_of_lt_of_le (by positivity) W.dense
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hh)
  refine ⟨cr W.role W.m e,cr_algebraic W.through W.affine W.frame.transverse e,?_⟩
  filter_upwards [W.blowup.transferred hs W.frame.used W.through W.affine W.frame.transverse,
    W.blowup.site e] with k hk he
  exact ⟨_,he,(hk e).1⟩

theorem algebraic_list : ∃ f : ℕ → ℝ, ∀ r : ℝ, IsAlgebraic ℚ r ↔ ∃ k, f k = r := by
  let V := {r : ℝ | IsAlgebraic ℚ r}
  have hi : Function.Injective (fun p : Polynomial ℚ => (p.toFinsupp.coeff : ℕ →₀ ℚ)) := by
    intro p q he
    exact Polynomial.ext (fun j => Finsupp.ext_iff.mp he j)
  let : Countable (Polynomial ℚ) := hi.countable
  have hv : V.Countable := by
    refine Set.Countable.mono (s₂ := ⋃ p : Polynomial ℚ,
      {r : ℝ | r ∈ p.aroots ℝ}) ?_ (Set.countable_iUnion fun p => ?_)
    · rintro r ⟨p,hp,h⟩
      exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_aroots.mpr ⟨hp,h⟩⟩
    · exact (p.aroots ℝ).finite_toSet.countable
  obtain ⟨f,hf⟩ := hv.exists_eq_range ⟨0,algebraic_of_deriv (fun _ => by simp)⟩
  exact ⟨f,fun r => show r ∈ V ↔ r ∈ Set.range f by rw [hf]⟩

theorem finite_ratios (L a : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∃ T : Finset ℝ, (∀ r ∈ T, IsAlgebraic ℚ r) ∧
      ∀ F : Family, ∀ P : GraphPatch F L a, P.Straight →
        N ≤ F.points.card → δ * (F.points.card:ℝ)^2 ≤ F.centers.card →
        ∃ z ∈ F.centers, P.ratio z ∈ T := by
  obtain ⟨f,hf⟩ := algebraic_list
  by_contra! h
  let Q : ℕ → ∀ {F : Family}, GraphPatch F L a → Prop := fun t {F} P =>
    P.Straight ∧ ∀ z ∈ F.centers, P.ratio z ∉ (range t).image f
  have he (t n) : ∃ F : Family, ∃ P : GraphPatch F L a, Q t P ∧ n ≤ F.points.card ∧
      δ * (F.points.card:ℝ)^2 ≤ F.centers.card := by
    obtain ⟨F,P,hs,hn,hc,hz⟩ := h n ((range t).image f) (by
      intro r hr
      obtain ⟨k,_,rfl⟩ := mem_image.mp hr
      exact (hf _).mpr ⟨k,rfl⟩)
    exact ⟨F,P,⟨hs,hz⟩,hn,hc⟩
  choose T ht using fun t => patches_of_arbitrary_with (Q t) hd (he t)
  choose g hg using fun i => ((T i).grow.eventually (eventually_ge_atTop i)).exists
  let S : Patches L a δ :=
    ⟨fun i => (T i).fam (g i), fun i => (T i).patch (g i),
      fun i => (T i).dense (g i),fun i => (T i).nonempty (g i),hd,
      tendsto_atTop_mono hg tendsto_id⟩
  have hs (i : ℕ) : Q i (S.patch i) := ht i (g i)
  obtain ⟨r,hr,hz⟩ := S.fixed_ratio (fun i => (hs i).1)
  obtain ⟨k,rfl⟩ := (hf _).mp hr
  obtain ⟨i,⟨z,hz',he'⟩,hi⟩ := (hz.and
    ((eventually_gt_atTop k).filter_mono U_le)).exists
  exact (hs i).2 z hz' (mem_image.mpr ⟨k,mem_range.mpr hi,he'.symm⟩)

end FourLines.FiniteRank
end
end SourceStraight

section SourceUniform

open Filter Topology Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines.FiniteRank
variable {F : Family} {L a δ : ℝ}

def subsetFamily (F : Family) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Family :=
  { F with centers := S }

def GraphPatch.selectSites (P : GraphPatch F L a) {S : Finset (EuclideanSpace ℝ (Fin 2))} (h : S ⊆ F.centers) :
    GraphPatch (subsetFamily F S) L a :=
  { P with
    inj := P.inj.mono h
    horiz := fun _ hz => P.horiz _ (h hz)
    through := fun _ hz => P.through _ (h hz)
    transverse := fun _ hz _ hw => P.transverse _ (h hz) _ (h hw) }

theorem concentration (L a : ℝ) (hd : 0 < δ) :
    ∃ T : Finset ℝ, (∀ r ∈ T, IsAlgebraic ℚ r) ∧
      ∀ᶠ n : ℕ in atTop, ∀ F : Family, ∀ P : GraphPatch F L a, P.Straight →
        F.points.card = n →
        ((F.centers.filter fun z => P.ratio z ∉ T).card : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨N,T,hT,hh⟩ := finite_ratios L a hd
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro F P hs he
  subst n
  by_contra! h
  let V := F.centers.filter fun z => P.ratio z ∉ T
  have hv : V ⊆ F.centers := filter_subset _ _
  obtain ⟨z,hz,hz'⟩ := hh _ (P.selectSites hv) hs hn h
  exact (mem_filter.mp (show z ∈ V from hz)).2 hz'

theorem transcendental_sparse (L a : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Family, ∀ P : GraphPatch F L a, P.Straight →
      F.points.card = n →
      ((F.centers.filter fun z => Transcendental ℚ (P.ratio z)).card : ℝ) <
        δ * (n:ℝ)^2 := by
  obtain ⟨T,hT,hh⟩ := concentration L a hd
  filter_upwards [hh] with n hn
  intro F P hs he
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (hn _ P hs he)
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h₁,fun h => h₂ (hT _ h)⟩

end FourLines.FiniteRank
end
end SourceUniform

section SourceArrangement

open Filter Topology Finset EuclideanGeometry
open scoped Classical
noncomputable section

namespace FourLines
open FiniteRank

structure Arrangement (F : Family) where
  m : (EuclideanSpace ℝ (Fin 2)) → ℝ
  h : (EuclideanSpace ℝ (Fin 2)) → ℝ
  X : (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ
  lines : Set.InjOn (fun i => (m i,h i)) ↑F.points
  sites : Set.InjOn X ↑F.centers
  present : ∀ e ∈ F.centers, ∀ r, F.mark e r ∈ F.points
  through : ∀ e ∈ F.centers, ∀ r, (X e).2 = m (F.mark e r) * (X e).1 + h (F.mark e r)

namespace Arrangement
variable {F : Family} (A : Arrangement F) {L a δ : ℝ}

def Transverse (L a : ℝ) : Prop :=
  (∀ i ∈ F.points, |A.m i| ≤ L) ∧
  ∀ e ∈ F.centers, ∀ e' ∈ F.centers, ∀ r s, r ≠ s →
    a ≤ |A.m (F.mark e r) - A.m (F.mark e' s)|

def ratio (e : (EuclideanSpace ℝ (Fin 2))) : ℝ := cr F.mark A.m e

def radius : ℝ := 1 + (∑ e ∈ F.centers, |(A.X e).1|) + ∑ i ∈ F.points, |A.h i|

theorem radius_pos : 0 < A.radius := by
  unfold radius
  positivity

theorem radius_x {e} (he : e ∈ F.centers) : |(A.X e).1 / A.radius| ≤ 1 := by
  rw [abs_div,abs_of_pos A.radius_pos,div_le_one A.radius_pos]
  unfold radius
  exact (single_le_sum (f := fun z => |(A.X z).1|) (fun _ _ => abs_nonneg _) he).trans
    ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))

theorem radius_h {i} (hi : i ∈ F.points) : |A.h i / A.radius| ≤ 1 := by
  rw [abs_div,abs_of_pos A.radius_pos,div_le_one A.radius_pos]
  unfold radius
  exact (single_le_sum (f := fun z => |A.h z|) (fun _ _ => abs_nonneg _) hi).trans
    (le_add_of_nonneg_left (by positivity))

def patch (hL : 0 ≤ L) (ha : 0 < a) (ht : A.Transverse L a) :
    GraphPatch F (L+1) (min a 1) where
  one_le := le_add_of_nonneg_left hL
  pos := lt_min ha zero_lt_one
  small := min_le_right _ _
  labels := F.points
  subset := Subset.rfl
  loc e := ((A.X e).1 / A.radius,(A.X e).2 / A.radius)
  inj := by
    intro e he z hz heq
    refine A.sites he hz (Prod.ext ?_ ?_)
    · exact (div_left_inj' A.radius_pos.ne').mp (congrArg Prod.fst heq)
    · exact (div_left_inj' A.radius_pos.ne').mp (congrArg Prod.snd heq)
  horiz _ := A.radius_x
  graph i x := A.m i * x + A.h i / A.radius
  slope i _ := A.m i
  height_bound i hi x hx := (abs_add_le _ _).trans (add_le_add (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (ht.1 i hi)) (A.radius_h hi))
  slope_bound i hi _ _ := (ht.1 i hi).trans (le_add_of_nonneg_right zero_le_one)
  slope_lip := by
    intro i hi x y hx hy
    rw [sub_self,abs_zero]
    positivity
  taylor := by
    intro i hi x y hx hy
    rw [show A.m i * y + A.h i / A.radius - (A.m i * x + A.h i / A.radius) -
      A.m i * (y-x) = 0 by ring,abs_zero]
    positivity
  through := by
    intro e he r
    refine ⟨A.present e he r,?_⟩
    rw [port,A.through e he,add_div,mul_div_assoc]
  transverse e he z hz r s hn := (min_le_left _ _).trans (ht.2 e he z hz r s hn)
  pair := by
    intro i hi j hj hn T hT
    refine le_trans (card_le_one.mpr ?_) (by decide)
    intro x hx y hy
    have hh := (hT x hx).2
    have hk := (hT y hy).2
    by_contra he
    have hm : A.m i = A.m j := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr he)
      linear_combination hh - hk
    have hb : A.h i = A.h j := by
      rw [hm] at hh
      exact (div_left_inj' A.radius_pos.ne').mp (add_left_cancel hh)
    exact hn (A.lines hi hj (Prod.ext hm hb))

theorem straight (hL : 0 ≤ L) (ha : 0 < a) (ht : A.Transverse L a) :
    (A.patch hL ha ht).Straight := by
  intro i hi x hx
  refine ⟨rfl,?_⟩
  simp [patch]

theorem finite_cross_ratios (L a : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hd : 0 < δ) :
    ∃ T : Finset ℝ, (∀ r ∈ T, IsAlgebraic ℚ r) ∧
      ∀ᶠ n : ℕ in atTop, ∀ F : Family, ∀ A : Arrangement F,
        A.Transverse L a → F.points.card = n →
        ((F.centers.filter fun e => A.ratio e ∉ T).card : ℝ) < δ * (n:ℝ)^2 := by
  obtain ⟨T,hT,hh⟩ := concentration (L+1) (min a 1) hd
  refine ⟨T,hT,?_⟩
  filter_upwards [hh] with n hn
  intro F A ht he
  have hr : A.ratio = (A.patch hL ha ht).ratio := rfl
  rw [hr]
  exact hn F (A.patch hL ha ht) (A.straight hL ha ht) he

end Arrangement
end FourLines
end
end SourceArrangement

section SourceBands

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

def Pair (A B : α → β) (E : Finset α) : Prop :=
  Set.InjOn (fun e => (A e,B e)) (E : Set α)

def size (A : α → β) (E : Finset α) : ℝ := (E.image A).card

def width (A B : α → β) (E : Finset α) : ℝ := size A E + size B E

def area (A B C D : α → β) (E : Finset α) : ℝ :=
  width A B E * width C D E

def Best (A B C D : α → β) (E : Finset α) (d : ℝ) : Prop :=
  ∀ R ⊆ E, R.card - d * area A B C D R ≤ (E.card : ℝ) - d * area A B C D E

def Bound (A B C D : α → β) (E : Finset α) (d K : ℝ) : Prop :=
  ∀ R ⊆ E, (R.card : ℝ) ≤ d * area A B C D R + K

theorem Pair.mono (hp : Pair A B E) (h : R ⊆ E) : Pair A B R :=
  Set.InjOn.mono (coe_subset.mpr h) hp

theorem Pair.swap (hp : Pair A B E) : Pair B A E := by
  intro e he f hf h
  exact hp he hf (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

theorem size_mono (A : α → β) (h : R ⊆ E) : size A R ≤ size A E :=
  Nat.cast_le.mpr (card_le_card (image_mono A h))

theorem size_nn (A : α → β) (E : Finset α) : 0 ≤ size A E :=
  Nat.cast_nonneg _

theorem w_mono (A B : α → β) (h : R ⊆ E) : width A B R ≤ width A B E :=
  (add_le_add) (size_mono A h) (size_mono B h)

theorem w_nn (A B : α → β) (E : Finset α) : 0 ≤ width A B E :=
  (add_nonneg) (size_nn _ _) (size_nn _ _)

theorem left (A B : α → β) (E : Finset α) : size A E ≤ width A B E :=
  le_add_of_nonneg_right (size_nn B E)

theorem right (A B : α → β) (E : Finset α) : size B E ≤ width A B E :=
  le_add_of_nonneg_left (size_nn A E)

theorem area_nn (A B C D : α → β) (E : Finset α) : 0 ≤ area A B C D E :=
  mul_nonneg (w_nn _ _ _) (w_nn _ _ _)

theorem Best.swap (hm : Best A B C D E d) : Best C D A B E d := by
  intro R h
  simpa only [area,mul_comm (width A B _) (width C D _)] using hm R h

theorem Bound.swap (hm : Bound A B C D E d K) : Bound C D A B E d K := by
  intro R h
  simpa only [area,mul_comm (width A B _) (width C D _)] using hm R h

theorem Pair.count (hp : Pair A B E) {U V : Finset β} (hu : ∀ i ∈ E, A i ∈ U)
    (hv : ∀ i ∈ E, B i ∈ V) : (E.card : ℝ) ≤ (U.card : ℝ) * V.card := by
  have hc : E.card ≤ (U ×ˢ V).card :=
    card_le_card_of_injOn (fun e => (A e,B e)) (fun e he =>
      mem_product.mpr ⟨hu e he,hv e he⟩) hp
  rw [card_product] at hc
  exact_mod_cast hc

theorem Pair.bound (hp : Pair A B E) :
    (E.card : ℝ) ≤ size A E * size B E :=
  hp.count (fun _ he => mem_image_of_mem _ he) (fun _ he => mem_image_of_mem _ he)

theorem Pair.square (hp : Pair A B E) : (E.card : ℝ) ≤ width A B E ^ 2 := by
  rw [sq]
  exact hp.bound.trans (mul_le_mul (left _ _ _) (right _ _ _) (size_nn _ _) (w_nn _ _ _))

theorem Pair.base (hp : Pair A B E) (hq : Pair C D E) : (E.card : ℝ) ≤ area A B C D E := by
  rcases le_total (width A B E) (width C D E) with h|h
  · exact hp.square.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h (w_nn _ _ _))
  · exact hq.square.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h (w_nn _ _ _))

theorem Pair.wide (hp : Pair A B E)
    (hm : d * area A B C D E < E.card) : d * width C D E ≤ width A B E := by
  have hw := w_nn A B E
  have ht := hm.trans_le hp.square
  rw [area,mul_left_comm,sq] at ht
  exact ((mul_lt_mul_iff_right₀ (lt_of_le_of_ne hw (by
    rintro h
    rw [← h,zero_mul,zero_mul] at ht
    exact lt_irrefl _ ht))).mp ht).le

theorem Pair.many (hp : Pair A B E)
    (hm : d * area A B C D E < E.card) : d * width C D E ≤ size A E := by
  have hw := w_nn A B E
  have hc : (E.card : ℝ) ≤ width A B E * size A E :=
    hp.swap.bound.trans (mul_le_mul_of_nonneg_right (right _ _ _) (size_nn _ _))
  have ht := hm.trans_le hc
  rw [area,mul_left_comm] at ht
  exact ((mul_lt_mul_iff_right₀ (lt_of_le_of_ne hw (by
    rintro h
    rw [← h,zero_mul,zero_mul] at ht
    exact lt_irrefl _ ht))).mp ht).le

theorem Best.degree (hb : Best A B C D E d) (hd : 0 ≤ d)
    {e : α} (he : e ∈ E) :
    d * width C D E ≤ ((E.filter fun i => A i = A e).card : ℝ) := by
  let R := E.filter fun i => ¬A i = A e
  have hr : R ⊆ E := filter_subset _ _
  have hx : size A R + 1 ≤ size A E := by
    have hu : insert (A e) (R.image A) ⊆ E.image A :=
      insert_subset (mem_image_of_mem _ he) (image_mono _ hr)
    have hn : A e ∉ R.image A := by
      intro h
      obtain ⟨i,hi,hi'⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2 hi'
    have h := card_le_card hu
    rw [card_insert_of_notMem hn] at h
    unfold size
    exact_mod_cast h
  have hw : width A B R + 1 ≤ width A B E := by
    unfold width
    linarith only [hx,size_mono B hr]
  have hc : area A B C D R + width C D E ≤ area A B C D E := by
    have h := mul_le_mul_of_nonneg_left (w_mono C D hr) (w_nn A B R)
    unfold area
    linarith only [h,mul_le_mul_of_nonneg_right hw (w_nn C D E)]
  have heq : ((E.filter fun i => A i = A e).card : ℝ) + R.card = E.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := E) (fun i => A i = A e)
  linarith only [heq,hb R hr,mul_le_mul_of_nonneg_left hc hd]

def Full (A : α → β) (E S : Finset α) : Prop :=
  ∃ e ∈ E, ∀ i ∈ E, A i = A e → i ∈ S

theorem Best.thick (hb : Best A B C D E d) (hd : 0 ≤ d)
    (hp : Pair A B E) (hf : Full A E R) : d * width C D E ≤ width A B R := by
  obtain ⟨e,he,h⟩ := hf
  apply (hb.degree hd he).trans
  apply le_trans _ (right A B R)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn B ?_ ?_
  · intro i hi
    obtain ⟨hh,h'⟩ := mem_filter.mp hi
    exact mem_image_of_mem _ (h i hh h')
  · intro i hi j hj h'
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    exact hp hi hj (Prod.ext (ha.trans hb.symm) h')

theorem maximizer (A B C D : α → β) (E : Finset α) (d : ℝ) :
    ∃ R ⊆ E, Best A B C D R d ∧
      (E.card : ℝ) - d * area A B C D E ≤ (R.card : ℝ) - d * area A B C D R := by
  obtain ⟨R,hR,hm⟩ := exists_max_image E.powerset
    (fun s => (s.card : ℝ) - d * area A B C D s) (powerset_nonempty _)
  have he := mem_powerset.mp hR
  exact ⟨R,he,fun s hs => hm s (mem_powerset.mpr (hs.trans he)),
    hm E (mem_powerset.mpr Subset.rfl)⟩

end FourLines.Bands
end
end SourceBands

section SourceOrderCut

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {k : ℕ} {U V : Finset β} {c f : β → ℝ} {a b : ℝ}

theorem first_by (U : Finset β) (f : β → ℝ) (k : ℕ) (hk : k ≤ U.card) :
    ∃ V ⊆ U, V.card = k ∧ ∀ x ∈ V, ∀ y ∈ U, y ∉ V → f x ≤ f y := by
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz,hmin⟩ := exists_min_image U f (card_pos.mp (by omega))
    obtain ⟨V,hV,hc,hle⟩ := ih (U.erase z) (by rw [card_erase_of_mem hz]; omega)
    have hnv : z ∉ V := fun h => notMem_erase _ _ (hV h)
    refine ⟨insert z V,insert_subset hz (hV.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hnv,hc]
    · intro x hx y hy hn
      simp only [mem_insert,not_or] at hx hn
      rcases hx with rfl|hx
      · exact hmin y hy
      · exact hle x hx y (mem_erase.mpr ⟨hn.1,hy⟩) hn.2

theorem threshold (U : Finset β) (f : β → ℝ) (hk : 0 < k) (hle : k ≤ U.card) :
    ∃ V ⊆ U, V.card = k ∧ ∃ a : ℝ,
      (∀ x ∈ V, f x ≤ a) ∧ (∀ y ∈ U, f y < a → y ∈ V) := by
  obtain ⟨V,hV,hc,hh⟩ := first_by U f k hle
  obtain ⟨z,hz,he⟩ := exists_max_image V f (card_pos.mp (by omega))
  exact ⟨V,hV,hc,f z,he,fun y hy hl => by_contra (fun hn => hl.not_ge (hh z hz y hy hn))⟩

theorem ordered_delete (hp : Pair C D E) (hs : S ⊆ E)
    (hu : U ⊆ E.image C) (hcu : U.card = k) (hcv : V.card = k)
    (hc : ∀ i ∈ U, c i ≤ a) (hf : ∀ j ∈ E.image D, f j < b → j ∈ V)
    (hab : a ≤ b) (ho : ∀ z ∈ S, f (D z) < c (C z)) :
    ∃ R ⊆ S, (S.card : ℝ) ≤ R.card + (k:ℝ)^2 ∧
      width C D R ≤ width C D E - k := by
  let R := S.filter fun z => C z ∉ U
  have hr : R ⊆ S := filter_subset _ _
  have hb : ∀ z ∈ S \ R, C z ∈ U := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact by_contra (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
  have hl : ∀ z ∈ S \ R, D z ∈ V := by
    intro z hz
    have hu := (mem_sdiff.mp hz).1
    exact hf _ (mem_image_of_mem _ (hs hu)) ((ho z hu).trans_le ((hc _ (hb z hz)).trans hab))
  have hcnt := (hp.mono ((sdiff_subset (s := S) (t := R)).trans hs)).count hb hl
  have he : ((S \ R).card : ℝ) + R.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hr
  refine ⟨R,hr,?_,?_⟩
  · rw [hcu,hcv] at hcnt
    linarith only [he,hcnt]
  · have sub : R.image C ⊆ E.image C \ U := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (hs (hr hz)),(mem_filter.mp hz).2⟩
    have hcc : size C R + (k:ℝ) ≤ size C E := by
      have h := add_le_add_left (card_le_card sub) U.card
      rw [card_sdiff_add_card_eq_card hu,hcu] at h
      unfold size
      exact_mod_cast h
    unfold width
    linarith only [hcc,size_mono D (hr.trans hs)]

def Split (A B C D : α → β) (E : Finset α) (r : ℝ) : Prop :=
  ∃ S ⊆ E, ∃ T ⊆ E,
    (E.card : ℝ) ≤ S.card + (T.card : ℝ) + r * width C D E ^ 2 ∧
    width A B S + width A B T ≤ width A B E ∧
    Full A E S ∧ Full A E T ∧
    ∃ c f : β → ℝ, (∀ e ∈ S, c (C e) < f (D e)) ∧ ∀ e ∈ T, f (D e) < c (C e)

theorem shrink_area {w : ℝ} (ht : T ⊆ E)
    (hu : R ⊆ S) (hx : width A B S + width A B T ≤ width A B E)
    (hw : w ≤ width A B S) (hy : width C D R ≤ width C D E - k) :
    area A B C D R + area A B C D T ≤ area A B C D E - w * k := by
  have ha := mul_le_mul (w_mono A B hu) hy (w_nn _ _ _) (w_nn _ _ _)
  have hb := mul_le_mul_of_nonneg_left (w_mono C D ht) (w_nn A B T)
  unfold area
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hx (w_nn C D E),
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) k)]

theorem Split.remove (hs : Split A B C D E r) (hp : Pair A B E) (hq : Pair C D E)
    (hm : Best A B C D E d) (hd : 0 ≤ d)
    (hk : 0 < k) (hc : k ≤ (E.image C).card) (hf : k ≤ (E.image D).card) :
    ∃ S ⊆ E, ∃ T ⊆ E,
      (E.card : ℝ) ≤ S.card + (T.card : ℝ) + (k : ℝ)^2 + r * width C D E ^ 2 ∧
      area A B C D S + area A B C D T ≤ area A B C D E - d * width C D E * k := by
  obtain ⟨S,hS,T,hT,hmass,hx,hs,ht,c,f,hcs,hct⟩ := hs
  obtain ⟨U,hu,hcu,a,hca,hau⟩ := threshold _ c hk hc
  obtain ⟨V,hv,hcv,b,hfb,hbv⟩ := threshold _ f hk hf
  rcases le_total a b with hab|hab
  · obtain ⟨R,hR,hr,hw⟩ := ordered_delete hq hT hu hcu hcv hca hbv hab hct
    exact ⟨R,hR.trans hT,S,hS,by linarith only [hmass,hr],
      shrink_area hS hR (by rw [add_comm]; exact hx) (hm.thick hd hp ht) hw⟩
  · obtain ⟨R,hR,hr,hw⟩ := ordered_delete hq.swap hS hv hcv hcu hfb hau hab hcs
    simp only [width,add_comm (size D _) (size C _)] at hw
    exact ⟨R,hR.trans hS,T,hT,by linarith only [hmass,hr],
      shrink_area hT hR hx (hm.thick hd hp hs) hw⟩

end FourLines.Bands
end
end SourceOrderCut

section SourceIncrement

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {δ : ℝ}

def loss (δ : ℝ) : ℝ := δ^4 / 64

def jump (δ : ℝ) : ℝ := δ * loss δ

def small (δ : ℝ) : ℝ := (4 / δ^2)^2 + 1

theorem jump_pos (h : 0 < δ) : 0 < jump δ := by
  unfold jump loss
  positivity

theorem small_ge (δ : ℝ) : 1 ≤ small δ :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem jump_cost (hδ : 0 < δ) (hd : δ ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : d * x ≤ y) :
    jump δ * (x*y) ≤ loss δ * y^2 := by
  have hh : δ * x ≤ y := (mul_le_mul_of_nonneg_right hd hx).trans hw
  have hl : 0 ≤ loss δ := by unfold loss; positivity
  unfold jump
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hl hy)]

theorem remove_cost (hδ : 0 < δ) (hd : δ ≤ d) {y v : ℝ}
    (hy : 0 ≤ y) (hl : δ^2*y/4 ≤ v) (hu : v ≤ δ^2*y/2) :
    v^2 + 2 * (loss δ * y^2) ≤ (d + jump δ) * (d * y * v) := by
  have hv : 0 ≤ v := le_trans (by positivity) hl
  have h₁ := mul_le_mul hl (show δ^2*y/2 ≤ δ^2*y-v by linarith only [hu])
    (by positivity) hv
  have hd' := hδ.le.trans hd
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hd 2) (mul_nonneg hy hv)
  have h₃ := mul_nonneg (jump_pos hδ).le (show 0 ≤ d*y*v by positivity)
  unfold loss
  linarith only [h₁,h₂,h₃,mul_nonneg (pow_nonneg hδ.le 4) (sq_nonneg y)]

theorem take_k (hδ : 0 < δ) (hd : δ ≤ d) {x y z w : ℝ}
    (hbig : 4 / δ^2 < y) (hx : d * y ≤ x) (hz : d * x ≤ z) (hw : d * x ≤ w) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ z ∧ (k:ℝ) ≤ w ∧
      δ^2*y/4 ≤ k ∧ (k:ℝ) ≤ δ^2*y/2 := by
  have hy : 0 ≤ y := (show 0 ≤ 4 / δ^2 by positivity).trans hbig.le
  have ht : 4 < δ^2*y := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp hbig
  have hbound : δ^2*y ≤ d*x := calc
    _ ≤ d^2*y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hd 2) hy
    _ = d*(d*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (hδ.le.trans hd)
  let k := ⌊δ^2*y/2⌋₊
  have hlo : δ^2*y/4 ≤ k := by
    have := Nat.lt_floor_add_one (δ^2*y/2)
    dsimp [k]
    linarith only [this,ht]
  have hhi : (k : ℝ) ≤ δ^2*y/2 := Nat.floor_le (by positivity)
  have hk : 0 < (k : ℝ) := by linarith only [ht,hlo]
  exact ⟨k,by exact_mod_cast hk,by linarith only [hhi,hbound,hz,ht],
    by linarith only [hhi,hbound,hw,ht],hlo,hhi⟩

theorem Split.estimate (hδ : 0 < δ) (hd : δ ≤ d)
    (hp : Pair A B E) (hq : Pair C D E)
    (hs : Split A B C D E (loss δ)) (hb : Best A B C D E d)
    (hpos : d * area A B C D E < E.card) (hbig : small δ < E.card)
    (hnext : Bound A B C D E (d + jump δ) K) :
    (E.card : ℝ) ≤ d * area A B C D E + 2*K := by
  have hx := w_nn A B E
  have hy := w_nn C D E
  have hpos' : d * area C D A B E < E.card := by
    rwa [area,mul_comm (width C D E)]
  have hw : 4 / δ^2 < width C D E := by
    by_contra! h
    have hk := hq.square.trans (pow_le_pow_left₀ hy h 2)
    exact hbig.not_ge (hk.trans (le_add_of_nonneg_right zero_le_one))
  have hflip : d * area D C A B E < E.card := by
    rwa [area,width,add_comm (size D E)]
  obtain ⟨k,hk,hc,hf,hl,hu⟩ := take_k hδ hd hw (hp.wide hpos) (hq.many hpos')
    (hq.swap.many hflip)
  obtain ⟨S,hS,T,hT,hcount,ha⟩ := hs.remove hp hq hb (hδ.le.trans hd) hk
    (Nat.cast_le.mp hc) (Nat.cast_le.mp hf)
  have hm := mul_le_mul_of_nonneg_left ha (add_nonneg (hδ.le.trans hd) (jump_pos hδ).le)
  have hj : jump δ * area A B C D E ≤ loss δ * width C D E ^ 2 :=
    jump_cost hδ hd hx hy (hq.wide hpos')
  linarith only [hm,hcount,hj,remove_cost hδ hd hy hl hu,hnext S hS,hnext T hT]

def CanCut (A B C D : α → β) (E : Finset α) (r : ℝ) : Prop :=
  ∀ R ⊆ E, 1 < R.card → Split A B C D R r ∨ Split C D A B R r

theorem CanCut.gain (hδ : 0 < δ) (hd : δ ≤ d) (hk : small δ ≤ K)
    (hp : Pair A B E) (hq : Pair C D E) (hs : CanCut A B C D E (loss δ))
    (hnext : Bound A B C D E (d + jump δ) K) :
    Bound A B C D E d (2*K) := by
  intro F hF
  obtain ⟨R,hR,hb,hm⟩ := maximizer A B C D F d
  have he := hR.trans hF
  have hK := (small_ge δ).trans hk
  have hn := mul_nonneg (hδ.le.trans hd) (area_nn A B C D R)
  suffices hh : (R.card : ℝ) ≤ d * area A B C D R + 2*K by linarith only [hm,hh]
  by_cases hh : small δ < R.card
  · by_cases hu : d * area A B C D R < R.card
    · have hsize : 1 < R.card := by exact_mod_cast (small_ge δ).trans_lt hh
      have hRnext : Bound A B C D R (d + jump δ) K := fun T h => hnext T (h.trans he)
      rcases hs R he hsize with hu'|hu'
      · exact hu'.estimate hδ hd (hp.mono he) (hq.mono he) hb hu hh hRnext
      · have e : area C D A B R = area A B C D R := mul_comm _ _
        rw [← e] at hu ⊢
        exact hu'.estimate hδ hd (hq.mono he) (hp.mono he) hb.swap hu hh hRnext.swap
    · linarith only [le_of_not_gt hu,hK]
  · linarith only [le_of_not_gt hh,hk,hK,hn]

theorem CanCut.steps (hδ : 0 < δ)
    (hp : Pair A B E) (hq : Pair C D E) (hs : CanCut A B C D E (loss δ))
    (n : ℕ) (hd : δ ≤ d) (hn : 1 ≤ d + n * jump δ) :
    Bound A B C D E d (2^n * small δ) := by
  induction n generalizing d with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hn
    intro R he
    have hu := mul_le_mul_of_nonneg_right hn (area_nn A B C D R)
    have h := (hp.mono he).base (hq.mono he)
    rw [pow_zero]
    linarith only [hu,h,small_ge δ]
  | succ n ih =>
    have hk : small δ ≤ 2^n * small δ :=
      le_mul_of_one_le_left (zero_le_one.trans (small_ge δ)) (one_le_pow₀ (by norm_num))
    rw [pow_succ',mul_assoc]
    apply hs.gain hδ hd hk hp hq
    apply ih (hd.trans (le_add_of_nonneg_right (jump_pos hδ).le))
    push_cast at hn
    linarith only [hn]

theorem bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (A B C D : α → β) (E : Finset α),
      Pair A B E → Pair C D E → CanCut A B C D E (loss δ) → Bound A B C D E δ K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / jump δ)
  have he : 1 ≤ δ + n * jump δ := by
    linarith only [(div_lt_iff₀ (jump_pos hδ)).mp hn,hδ]
  have hk : small δ ≤ 2^n * small δ :=
    le_mul_of_one_le_left (zero_le_one.trans (small_ge δ)) (one_le_pow₀ (by norm_num))
  exact ⟨_,(small_ge δ).trans hk,fun _ _ _ _ _ hp hq hs => hs.steps hδ hp hq n le_rfl he⟩

end FourLines.Bands
end
end SourceIncrement

section SourceCrossing

open Finset
open scoped Classical
noncomputable section
namespace FourLines.Bands

variable {α β : Type*} {A B C D : α → β} {E R S T : Finset α} {d g K r : ℝ}

variable {X Y : α → ℝ} {a b w ε : ℝ} {N : ℕ}

theorem gap (E : Finset α) (Y : α → ℝ)
    (hn : 1 ≤ (N:ℝ)*r) (hw : 0 < w) (he : b - a = (N + (2:ℝ))*w) :
    ∃ l : ℝ, a+w ≤ l ∧ l+w ≤ b-w ∧
      ((E.filter fun i => l < Y i ∧ Y i < l+w).card : ℝ) ≤ r * E.card := by
  let L (n : ℕ) := a + (n + (1:ℝ))*w
  let U (n : ℕ) := E.filter fun i => L n < Y i ∧ Y i < L n+w
  have hh {m n} (hmn : m < n) : L m+w ≤ L n := by
    have hl : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hl hw.le]
  have hdis : ∀ {m n}, m < n → Disjoint (U m) (U n) := by
    intro m n hm
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hj).2.1.not_ge ((mem_filter.mp hi).2.2.le.trans (hh hm))
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint U := by
    intro m _ n _ he'
    rcases lt_or_gt_of_ne he' with h|h
    · exact hdis h
    · exact (hdis h).symm
  have hc : ∑ i ∈ range N, (U i).card ≤ E.card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hi).1
  have ht : ∑ i ∈ range N, ((U i).card : ℝ) ≤ ∑ _ ∈ range N, r * E.card := by
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    exact (show ∑ i ∈ range N, ((U i).card : ℝ) ≤ E.card by exact_mod_cast hc).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hn)
  have hn' : 0 < N := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hn
  obtain ⟨i,hi,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn'.ne') ht
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hi
  refine ⟨L i,?_,?_,h⟩
  · unfold L
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hw.le]
  · unfold L
    linarith only [he,mul_le_mul_of_nonneg_right hi' hw.le]

theorem separated_sizes {A : α → β} (hs : S ⊆ E) (ht : T ⊆ E)
    (hx : ∀ i ∈ S, ∀ j ∈ T, A i ≠ A j) :
    size A S + size A T ≤ size A E := by
  have hd : Disjoint (S.image A) (T.image A) := by
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj,h'⟩ := mem_image.mp g
    exact hx i hi j hj h'.symm
  have hc := card_le_card (union_subset (image_mono A hs) (image_mono A ht))
  rw [card_union_of_disjoint hd] at hc
  unfold size
  exact_mod_cast hc

def Thin (A : α → β) (E : Finset α) (X Y : α → ℝ) (ε : ℝ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, A i = A j → |Y i - Y j| ≤ ε * |X i - X j|

def Order (C D : α → β) (E : Finset α) (Y : α → ℝ) : Prop :=
  ∀ t : ℝ, ∃ c f : β → ℝ, ∀ i ∈ E,
    (Y i < t → c (C i) < f (D i)) ∧ (t < Y i → f (D i) < c (C i))

theorem Thin.mono (h : Thin A E X Y ε) (hs : S ⊆ E) : Thin A S X Y ε :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem Order.mono (h : Order C D E Y) (hs : S ⊆ E) : Order C D S Y := by
  intro t
  obtain ⟨c,f,hf⟩ := h t
  exact ⟨c,f,fun i hi => hf i (hs hi)⟩

theorem lower_high (h : Thin A E X Y ε) (ha : 0 ≤ ε)
    (hw : ε * (b-a) < w) (hx : ∀ i ∈ E, ∀ j ∈ E, |X i - X j| ≤ b-a)
    {i j : α} (hi : i ∈ E) (hj : j ∈ E) (he : A i = A j) : Y i - Y j < w :=
  (le_abs_self _).trans_lt ((h i hi j hj he).trans_lt
    ((mul_le_mul_of_nonneg_left (hx i hi j hj) ha).trans_lt hw))

theorem ordered_split (hr : 0 ≤ r) (hn : 1 ≤ (N:ℝ)*r) (ha : 0 ≤ ε)
    (he : ε * (N + (2:ℝ)) < 1)
    (hA : Thin A E X Y ε) (hB : Thin B E X Y ε)
    (hp : Pair C D E) (ho : Order C D E Y)
    {i j : α} (hi : i ∈ E) (hj : j ∈ E) (hij : Y i < Y j)
    (hx : ∀ s ∈ E, ∀ t ∈ E, |X s - X t| ≤ Y j-Y i) :
    Split A B C D E r := by
  let w := (Y j-Y i) / (N + (2:ℝ))
  have hw : 0 < w := div_pos (sub_pos.mpr hij) (by positivity)
  have heq : Y j-Y i = (N + (2:ℝ)) * w := (mul_div_cancel₀ _ (by positivity)).symm
  have hh : ε * (Y j-Y i) < w := by
    rw [heq,← mul_assoc]
    exact mul_lt_of_lt_one_left hw he
  obtain ⟨l,hlo,hhi,hgap⟩ := gap E Y hn hw heq
  let S := E.filter fun s => Y s ≤ l
  let T := E.filter fun t => l+w ≤ Y t
  let G := E.filter fun i => l < Y i ∧ Y i < l+w
  have hs : S ⊆ E := filter_subset _ _
  have ht : T ⊆ E := filter_subset _ _
  have sep {P : α → β} (h : Thin P E X Y ε) :
      size P S + size P T ≤ size P E := by
    apply separated_sizes hs ht
    intro s h₁ t h₂ hf
    have hu := lower_high h ha hh hx (ht h₂) (hs h₁) hf.symm
    linarith only [hu,(mem_filter.mp h₁).2,(mem_filter.mp h₂).2]
  have sub : E ⊆ (S ∪ T) ∪ G := by
    intro z hz
    by_cases h : Y z ≤ l
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
    by_cases k : l+w ≤ Y z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,k⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hz,lt_of_not_ge h,lt_of_not_ge k⟩)
  refine ⟨S,hs,T,ht,?_,?_,⟨i,hi,?_⟩,⟨j,hj,?_⟩,?_⟩
  · have hc : (E.card : ℝ) ≤ S.card + (T.card : ℝ) + G.card := by
      exact_mod_cast (card_le_card sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le S T) _))
    exact hc.trans (by
      gcongr
      exact hgap.trans (mul_le_mul_of_nonneg_left hp.square hr))
  · unfold width
    linarith only [sep hA,sep hB]
  · intro z hz h
    exact mem_filter.mpr ⟨hz,by linarith only [hlo,lower_high hA ha hh hx hz hi h]⟩
  · intro z hz h
    exact mem_filter.mpr ⟨hz,by linarith only [hhi,lower_high hA ha hh hx hj hz h.symm]⟩
  · obtain ⟨c,f,hf⟩ := ho (l+w/2)
    exact ⟨c,f,fun s h => (hf s (hs h)).1 (by linarith only [hw,(mem_filter.mp h).2]),
      fun t h => (hf t (ht h)).2 (by linarith only [hw,(mem_filter.mp h).2])⟩

end FourLines.Bands
end
end SourceCrossing

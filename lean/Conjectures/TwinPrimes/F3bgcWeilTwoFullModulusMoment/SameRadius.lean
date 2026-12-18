import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LaurentAction

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset Function
open scoped Classical
noncomputable section

variable {I J : Type} {a : I → ℝ} {b : J → ℝ} {ρ τ σ : ℝ}
  {T : (I × ℤ → K) → J × ℤ → K} {x : I × ℤ → K}

def slideH (k : ℤ) (x : I × ℤ → K) : I × ℤ → K := fun p => x (p.1,p.2-k)

lemma slideH_single (i : I) (k : ℤ) :
    slideH k (Pi.single (i,0) 1) = Pi.single (i,k) 1 := by
  funext p
  simp [slideH,Pi.single_apply,sub_eq_zero,Prod.ext_iff]

lemma slideH_add (k l : ℤ) (x : I × ℤ → K) : slideH k (slideH l x) = slideH (k+l) x := by
  funext p
  simp [slideH,sub_sub]

lemma slideH_zero (x : I × ℤ → K) : slideH 0 x = x := by
  funext p
  simp [slideH]

lemma slideH_op (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (k : ℤ) :
    Op (radial a ρ) (radial a ρ) (ρ^k.natAbs) (slideH k) := by
  have hρ : 0 < ρ := by linarith
  refine ⟨by positivity,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro A x _ hx p
  rw [slideH]
  have hl := mul_le_mul_of_nonneg_left (hx (p.1,p.2-k)) (pow_nonneg hρ.le k.natAbs)
  refine le_trans ?_ hl
  simp only [radial]
  rw [mul_left_comm (ρ^k.natAbs),← mul_assoc (ρ^k.natAbs),mul_comm (ρ^k.natAbs),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hr.le (by omega)) (ha _).le) (norm_nonneg _)

def CommutingH (w : I × ℤ → ℝ) (T : (I × ℤ → K) → J × ℤ → K) : Prop :=
  ∀ k : ℤ, ∀ x, Dom w x → T (slideH k x) = slideH k (T x)

lemma CommutingH.of_one (ha : ∀ i, 0 < a i) (hr : 1 < ρ)
    (h : ∀ x, Dom (radial a ρ) x → T (slideH 1 x) = slideH 1 (T x)) :
    CommutingH (radial a ρ) T := by
  intro k x hx
  induction k using Int.induction_on with
  | zero => rw [slideH_zero,slideH_zero]
  | succ n ih =>
    rw [add_comm,← slideH_add,h _ ((slideH_op ha hr _).dom hx),ih,slideH_add]
  | pred n ih =>
    have he := h _ ((slideH_op ha hr (-(n:ℤ)-1)).dom hx)
    rw [slideH_add,show 1 + (-(n:ℤ)-1) = -n by omega,ih] at he
    have ht := congrArg (slideH (-1)) he
    rw [slideH_add,slideH_add,neg_add_cancel,slideH_zero,show -1 + -(n:ℤ) = -n-1 by omega] at ht
    exact ht.symm

lemma Op.slide_bound (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ j, 0 < b j) (hs : 1 < τ)
    (ht : CommutingH (radial a ρ) T) {A : ℝ} (hA : 0 ≤ A) (hx : Size (radial a ρ) x A)
    (k : ℤ) (n : ℕ) (hk : ∀ p, x p ≠ 0 → (p.2 + k).natAbs+n ≤ p.2.natAbs) (j : J) (z : ℤ) :
    ‖T x (j,z)‖ ≤ σ * (A/ρ^n) / b j := by
  have hρ : 0 < ρ := by linarith
  have hu : Size (radial a ρ) (slideH k x) (A/ρ^n) := by
    intro p
    rw [slideH,le_div_iff₀ (by positivity)]
    by_cases he : x (p.1,p.2-k) = 0
    · simpa only [he,norm_zero,zero_mul] using hA
    have he' := hk (p.1,p.2-k) he
    simp only [sub_add_cancel] at he'
    refine le_trans ?_ (hx (p.1,p.2-k))
    simp only [radial,mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr.le he') (ha _).le) (norm_nonneg _)
  have hh := h.bound (by positivity) hu (j,z+k)
  rw [ht k x (hx.dom hA),slideH,add_sub_cancel_right] at hh
  rw [le_div_iff₀ (hb j)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (hb _).le (one_le_pow₀ hs.le)) (norm_nonneg _)) hh


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset Function
open scoped Classical
noncomputable section

variable {I J : Type} {a : I → ℝ} {b : J → ℝ} {ρ τ σ : ℝ}
  {T : (I × ℤ → K) → J × ℤ → K} {x : I × ℤ → K}

lemma dom_single_row (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (i : I × ℤ) :
    Dom (radial a ρ) (Pi.single i 1) := by
  have hp := radial_pos ha hr
  refine ⟨radial a ρ i,(hp _).le,fun p => ?_⟩
  by_cases h : p = i
  · subst p; simp
  · simp [Pi.single_eq_of_ne h,(hp i).le]

def rowCut (s : Finset (I × ℤ)) (x : I × ℤ → K) : I × ℤ → K :=
  fun p => if p ∈ s then x p else 0

lemma rowCut_dom (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (s : Finset (I × ℤ)) (x : I × ℤ → K) :
    Dom (radial a ρ) (rowCut s x) := by
  let F (p : I × ℤ) := ‖x p‖ * radial a ρ p
  have hf (p : I × ℤ) (_ : p ∈ s) : 0 ≤ F p :=
    mul_nonneg (norm_nonneg _) (radial_pos ha hr _).le
  refine ⟨∑ p ∈ s, F p,sum_nonneg hf,fun p => ?_⟩
  rw [rowCut]
  split
  · rename_i hp
    exact single_le_sum hf hp
  · rw [norm_zero,zero_mul]
    exact sum_nonneg hf

lemma Op.rowCut_sum (h : Op (radial a ρ) (radial b τ) σ T) (ha : ∀ i, 0 < a i) (hr : 1 < ρ)
    (x : I × ℤ → K) (s : Finset (I × ℤ)) (q : J × ℤ) :
    T (rowCut s x) q = ∑ p ∈ s, x p * T (Pi.single p 1) q := by
  induction s using Finset.induction_on with
  | empty =>
    have he : rowCut ∅ x = 0 := by funext p; simp [rowCut]
    rw [he,h.zero,Pi.zero_apply,sum_empty]
  | @insert i s hi ih =>
    have he : rowCut (insert i s) x = x i • Pi.single i 1 + rowCut s x := by
      funext p
      by_cases hp : p = i
      · subst p; simp [rowCut,hi]
      · simp [rowCut,hp]
    have hd := dom_single_row ha hr i
    rw [he,h.add (hd.smul _) (rowCut_dom ha hr _ _),h.smul _ hd,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,ih,sum_insert hi]

lemma Op.tail_bound (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ j, 0 < b j) (hs : 1 < τ)
    (ht : CommutingH (radial a ρ) T) {A : ℝ} (hA : 0 ≤ A) (hx : Size (radial a ρ) x A)
    (n : ℕ) (hn : ∀ p, x p ≠ 0 → n ≤ p.2.natAbs) (j : J) (z : ℤ) :
    ‖T x (j,z)‖ ≤ σ * (A/ρ^n) / b j := by
  let u := fun p : I × ℤ => if p.2 < 0 then 0 else x p
  let v := fun p : I × ℤ => if p.2 < 0 then x p else 0
  have hu : Size (radial a ρ) u A := by
    intro p
    unfold u
    split
    · rw [norm_zero,zero_mul]; exact hA
    · exact hx _
  have hv : Size (radial a ρ) v A := by
    intro p
    unfold v
    split
    · exact hx _
    · rw [norm_zero,zero_mul]; exact hA
  have he : x = u+v := by funext p; simp [u,v]; split <;> simp
  rw [he,h.add (hu.dom hA) (hv.dom hA),Pi.add_apply]
  apply hnorm_add
  · apply h.slide_bound ha hr hb hs ht hA hu (-(n:ℤ)) n _ j z
    intro p hp
    have hm : ¬ p.2 < 0 := fun h => hp (ite_eq_left h)
    have ht := hn p (by simpa [u,hm] using hp)
    omega
  · apply h.slide_bound ha hr hb hs ht hA hv (n:ℤ) n _ j z
    intro p hp
    have hm : p.2 < 0 := by by_contra hg; simp [v,hg] at hp
    have ht := hn p (by simpa [v,hm] using hp)
    omega


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Dwork Finset Function
open scoped Classical
noncomputable section

variable {I J : Type} {a : I → ℝ} {b : J → ℝ} {ρ τ σ : ℝ}
  {T : (I × ℤ → K) → J × ℤ → K} {x : I × ℤ → K}

open TgfqtLongProof TgfqtLongProof.EvalSum
variable [Fintype I]

theorem Op.expand_same (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ j, 0 < b j) (hs : 1 < τ)
    (ht : CommutingH (radial a ρ) T) (hx : Dom (radial a ρ) x) (j : J) (z : ℤ) :
    HasSum (fun p => x p * T (Pi.single p 1) (j,z)) (T x (j,z)) := by
  obtain ⟨A,hA,hx⟩ := hx
  change Tendsto (fun s : Finset (I × ℤ) => ∑ p ∈ s, x p * T (Pi.single p 1) (j,z)) atTop _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hρ : 0 < ρ := by linarith
  have hl := (((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ.le)
    (inv_lt_one_of_one_lt₀ hr)).const_mul A).const_mul σ).div_const (b j)
  simp only [mul_zero,zero_div,inv_pow,← div_eq_mul_inv] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (univ ×ˢ Icc (-(n:ℤ)) (n:ℤ))] with s hs'
  have hz : Size (radial a ρ) (x-rowCut s x) A := by
    intro p
    rw [Pi.sub_apply,rowCut]
    split
    · rw [sub_self,norm_zero,zero_mul]; exact hA
    · rw [sub_zero]; exact hx p
  rw [← h.rowCut_sum ha hr,dist_comm,dist_eq_norm,← Pi.sub_apply,
    ← h.sub (hx.dom hA) (rowCut_dom ha hr _ _)]
  refine lt_of_le_of_lt (h.tail_bound ha hr hb hs ht hA hz n ?_ j z) hn
  intro p hp
  by_contra hm
  have hm' := hs' (show p ∈ univ ×ˢ Icc (-(n:ℤ)) (n:ℤ) from
    mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
  simp [rowCut,hm'] at hp

lemma Op.same_action (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ j, 0 < b j) (hs : 1 < τ)
    (ht : ∀ x, Dom (radial a ρ) x → T (slideH 1 x) = slideH 1 (T x)) :
    LaurentAction (Dom (radial a ρ)) T := by
  have hc := CommutingH.of_one ha hr ht
  refine ⟨fun j i => ?_,?_,fun _ hx => h.expand_same ha hr hb hs hc hx⟩
  · exact (h.dom (dom_single_row ha hr (i,0))).row_zero (radial_pos hb hs) (radial_inc b hs) j
  · intro i k j z
    rw [← slideH_single,hc _ _ (dom_single_row ha hr _)]
    rfl

theorem Op.generic_same {π : K} {b : I → ℝ} {T : (I × ℤ → K) → I × ℤ → K}
    (h : Op (radial a ρ) (radial b τ) σ T)
    (ha : ∀ i, 0 < a i) (hr : 1 < ρ) (hb : ∀ i, 0 < b i) (hs : 1 < τ)
    (ht : ∀ x, Dom (radial a ρ) x → T (slideH 1 x) = slideH 1 (T x))
    (hπ : ‖π‖^2 = (3:ℝ)⁻¹) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧
      ∀ v, Dom (radial a ρ) v →
      (∀ i (z : ℤ), (z:K)*v (i,z) + T v (i,z) + (π * lift 3 d 1 c)*v (i,z-1) = 0) →
      v = 0 := by
  obtain ⟨d,c,hd,hc⟩ := (h.same_action ha hr hb hs ht).generic hπ
  exact ⟨d,c,hd,fun v hv => hc v hv (hv.row_zero (radial_pos ha hr) (radial_inc a hr))⟩


end
end FullMoment.Affine.HVar

import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.MixedTargets

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
open Finset ChowlaRMC ChowlaRUON KcThm26.CM KcThm26.CM.KSC Classical
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1200000 in
def mixedSaving (P : KcThm26.CM.KSC.SMP) := Real.exp (-P.firstScale)+(P.Y:ℝ)^(-(1/5):ℝ)

set_option maxHeartbeats 1200000 in
theorem mixedSaving_nonneg (P : KcThm26.CM.KSC.SMP) : 0 ≤ mixedSaving P := by unfold mixedSaving; positivity

set_option maxHeartbeats 1200000 in
private theorem matched_sum (P : KcThm26.CM.KSC.SMP) (u : P.states) (z : P.Memory)
    (S : Finset Vertex) (I : Finset ℕ) (hI : I ⊆ P.Jp) (hi : I.Nonempty) (hc : (P.Jp\I).Nonempty)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card=P.k) (hY : 1 ≤ P.Y) (hs : 0 < P.s)
    (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u.val v ∧ KcThm26.CM.KSC.SMP.rawDet u.val v ∧
        P.returnIndices u.val z v=I ∧ ∀ i ∈ I, P.matchesLine u.val z v i) :
    ∑ v ∈ S,P.rowMass u.val z v ≤ P.candidateBound u.val z I*(3^P.k*(10^13*mixedSaving P)) := by
  let info (v : Vertex) := (u.val.2.gcd v.2, fun (j : ℕ) (_ : j∈I) => P.incomingFactor u.val v j)
  let keys := (P.cofactors u.val.2) ×ˢ I.pi (fun _ => P.stored z)
  have hmap (v) (hv : v∈S) : info v∈keys := by
    have h := hS v hv
    refine mem_product.mpr ⟨(P.admissible_divisor u.property h.2.1).2,mem_pi.mpr ?_⟩
    intro j hj
    apply (P.stored_iff z _).mpr
    have hh : j∈P.returnIndices u.val z v := h.2.2.2.1 ▸ hj
    exact (mem_filter.mp hh).2
  have hsum := sum_by_fibers S keys info (P.rowMass u.val z) (fun _ => 3^P.k*(10^13*mixedSaving P)) hmap (by
    intro t _
    let p (j : ℕ) := if hj : j ∈ I then t.2 j hj else 1
    apply mixed_target_mass P u z _ t.1 I p hI hi hc hH hJ hY hs
    · intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      have h := hS v hv'
      exact ⟨h.1,h.2.1,h.2.2.1,congrArg Prod.fst he⟩
    · intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      have h := hS v hv'
      refine ⟨h.2.2.2.1,fun j hj => ⟨?_,h.2.2.2.2 j hj⟩⟩
      dsimp only [p]; rw [dite_eq_left hj]
      exact congrArg (fun t => t.2 j hj) he)
  have hc : (keys.card:ℝ) = P.candidateBound u.val z I := by
    dsimp only [keys,KcThm26.CM.KSC.SMP.candidateBound]
    rw [card_product,card_pi,prod_const,P.stored_card,Nat.cast_mul,Nat.cast_pow]
  simpa only [Finset.sum_const,nsmul_eq_mul,hc] using hsum

set_option maxHeartbeats 1200000 in
private theorem unmatched_sum (P : KcThm26.CM.KSC.SMP) (u : P.states) (z : P.Memory)
    (I : Finset ℕ) (hI : I ⊆ P.Jp) (T : ℕ) (hH : 4 ≤ P.H) (hJ : P.Jp.card=P.k) (hs : 0 < P.s) :
    ∑ v ∈ (P.rawTargets u.val z I T).filter (fun v => ¬∀ i ∈ I, P.matchesLine u.val z v i), P.rowMass u.val z v ≤
    (33 * P.candidateBound u.val z I * 3^P.k * Real.exp (-P.firstScale)) * (1/(T:ℝ)) := by
  let S := (P.rawTargets u.val z I T).filter (fun v => ¬∀ i ∈ I, P.matchesLine u.val z v i)
  have hsub : S ⊆ P.cohort u.val z I T := (filter_subset _ _).trans (filter_subset _ _)
  have hnum := P.raw_cohort_card u.property z I T hs S hsub (fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2)
  have hnum' : (S.card:ℝ) ≤ 33*P.candidateBound u.val z I := by
    unfold KcThm26.CM.KSC.SMP.candidateBound
    exact_mod_cast (by simpa only [Nat.mul_assoc] using hnum)
  have h := sum_const_card_bound S (P.rowMass u.val z)
    (by positivity : 0 ≤ 3^P.k/(T:ℝ)*Real.exp (-P.firstScale)) hnum' (by
      intro v hv
      have h := (mem_filter.mp hv).2
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      apply (P.cohort_off_weight z T (hsub hv) hH hJ u.property hi hn).trans
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (P.firstScale_le (hI hi)))) (by positivity))
  exact h.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- C.6 on the actual compressed kernel row, before summing its interval types. -/
theorem mixed_interval_row (P : KcThm26.CM.KSC.SMP) (u : P.states) (z : P.Memory)
    (I : Finset ℕ) (hI : I ⊆ P.Jp) (hi : I.Nonempty) (hc : (P.Jp\I).Nonempty)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card=P.k) (hY : 1 ≤ P.Y) (hYH : 4*P.Y ≤ P.H)
    (hs : 0 < P.s) (hv : ∀ j ∈ P.Jp, (1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j) :
    ∑ T ∈ P.productsOn (P.Jp\I), ∑ v ∈ P.rawTargets u.val z I T, P.rowMass u.val z v ≤
    P.candidateBound u.val z I*(3^P.k*(10^14*30^P.k*mixedSaving P))*KcThm26.CM.VV P.lam P.H (P.Jp\I) := by
  let Tset := P.productsOn (P.Jp\I)
  let W := KcThm26.CM.VV P.lam P.H (P.Jp\I)
  let A := fun (v : Vertex) => ∀ i∈I,P.matchesLine u.val z v i
  let S := P.states.filter (fun v => P.allowed u.val v ∧ KcThm26.CM.KSC.SMP.rawDet u.val v ∧
    P.returnIndices u.val z v=I ∧ A v)
  let f := fun v => P.partProd u.val v (P.Jp\I)
  have hm (v) (hv : v∈S) : f v ∈ Tset := P.part_mem (mem_filter.mp hv).2.1 hYH Finset.sdiff_subset
  have hT (t : ℕ) : S.filter (fun v => f v=t) = (P.rawTargets u.val z I t).filter A := by
    ext v
    simp only [S,f,KcThm26.CM.KSC.SMP.rawTargets,KcThm26.CM.KSC.SMP.cohort,mem_filter]
    tauto
  have hsum := Finset.sum_fiberwise_of_maps_to hm (P.rowMass u.val z)
  simp_rw [hT] at hsum
  have hmatched := matched_sum P u z S I hI hi hc hH hJ hY hs (fun v hv => by
    obtain ⟨hv,ha,hd,he,hm⟩ := mem_filter.mp hv; exact ⟨hv,ha,hd,he,hm⟩)
  let C := P.candidateBound u.val z I
  have hC : 0 ≤ C := by unfold C KcThm26.CM.KSC.SMP.candidateBound; positivity
  have hleft := KcThm26.CM.KSC.SMP.sum_scaled_le Tset (fun t => ∑ v ∈ (P.rawTargets u.val z I t).filter (fun v => ¬A v),P.rowMass u.val z v)
    W (33*C*3^P.k*Real.exp (-P.firstScale)) (by positivity) (P.product_mass _)
    (fun t _ => unmatched_sum P u z I hI t hH hJ hs)
  have hlow : (1:ℝ) ≤ 30^P.k * W := by
    calc 1 = ∏ _ ∈ P.Jp\I,(1:ℝ) := by simp
         _ ≤ ∏ j ∈ P.Jp\I,(30*KcThm26.CM.Vj P.lam P.H j) := Finset.prod_le_prod₀
           (fun _ _ => zero_le_one) (fun j hj => by linarith [hv j (mem_sdiff.mp hj).1])
         _ = 30^(P.Jp\I).card * W := by rw [prod_mul_distrib,prod_const]; rfl
         _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ((card_le_card sdiff_subset).trans hJ.le))
           (P.subinterval_mass I hI hJ hv).1.le
  have hp (t : ℕ) := Finset.sum_filter_add_sum_filter_not (P.rawTargets u.val z I t) A (P.rowMass u.val z)
  have hsg := mixedSaving_nonneg P
  change (∑ t ∈ Tset, _) ≤ _
  simp_rw [← hp]
  rw [Finset.sum_add_distrib,hsum]
  apply (add_le_add hmatched hleft).trans
  have h₁ := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ C*(3^P.k*(10^13*mixedSaving P)))
  have h₂ : Real.exp (-P.firstScale) ≤ mixedSaving P :=
    le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h30 : 1 ≤ (30:ℝ)^P.k := one_le_pow₀ (by norm_num)
  have hW : 0 ≤ W := (P.subinterval_mass I hI hJ hv).1.le
  have hn := mul_le_mul (show 33*C*3^P.k*Real.exp (-P.firstScale) ≤ 33*C*3^P.k*mixedSaving P from
    mul_le_mul_of_nonneg_left h₂ (by positivity)) h30 (by norm_num) (by positivity : 0 ≤ 33*C*3^P.k*mixedSaving P)
  have hn' := mul_le_mul_of_nonneg_right hn hW
  have hnon : 0 ≤ C*(3^P.k*(30^P.k*mixedSaving P))*W := by positivity
  change C*(3^P.k*(10^13*mixedSaving P)) + _ ≤ C*(3^P.k*(10^14*30^P.k*mixedSaving P))*W
  linarith only [h₁,hn',hnon]

set_option maxHeartbeats 1200000 in
def partialIndices (P : KcThm26.CM.KSC.SMP) (I : Finset ℕ) : Prop := I.Nonempty ∧ (P.Jp\I).Nonempty

set_option maxHeartbeats 1200000 in
def mixedRowBound (P : KcThm26.CM.KSC.SMP) (m : ℕ) : ℝ :=
  60^P.k*(((m:ℝ)+1)^P.k*(3^P.k*(10^14*30^P.k*mixedSaving P)))

set_option maxHeartbeats 1200000 in
/-- The C.6 bound for the actual raw row summed over every nonempty proper set
of returned marks. This also covers memory histories with off-line matches. -/
theorem mixed_rows (P : KcThm26.CM.KSC.SMP) (m : ℕ) (x : P.Space) (hH : 4 ≤ P.H)
    (sc : KcThm26.CM.ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1) (hYH : 4*P.Y ≤ P.H)
    (hv : ∀ j ∈ P.Jp, (1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j) (hh1 : P.hw = fun _ => 1) :
    ∑ y, (if P.rowFlag (partialIndices P) x y then ‖raw P m x y‖ else 0) ≤ mixedRowBound P m := by
  have hh : ∀ a, ‖P.hw a‖ ≤ 1 := fun a => by simp [hh1]
  have hker : rawH P.hw P.ψ P.Y = rawKernel P.ψ P.Y := by funext u a b; simp [rawH, hh1]
  have hsg := mixedSaving_nonneg P
  apply P.row_from_intervals _ m x (partialIndices P) hη sc.dOne hYH sc.card hv _ (by positivity)
  intro hm I hI hq
  let W := KcThm26.CM.VV P.lam P.H (P.Jp\I)
  have h := mixed_interval_row P x.1 x.2 I hI hq.1 hq.2 hH sc.card sc.yOne hYH (by linarith [sc.sRange.1]) hv
  have hb := P.max_support_factor x.1.val x.2 I m hH sc.card x.1.property hI hm
  have hW : 0 ≤ W := (P.subinterval_mass I hI sc.card hv).1.le
  rw [← hker]
  apply (Finset.sum_le_sum (fun T _ => P.physical_raw_le x.2 I T hψ sc.dOne hh)).trans
  apply h.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ 3^P.k*(10^14*30^P.k*mixedSaving P))) hW).trans_eq
  ring

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

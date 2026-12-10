import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.MixedRows
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Center
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Unlinked

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure
open Classical Finset ChowlaRMC ChowlaRUON
noncomputable section
local instance (P : KcThm26.CM.KSC.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1400000 in
def activeRowBound (P : KcThm26.CM.KSC.SMP) (m : ℕ) : ℝ := 180^P.k*P.rawSaving m
set_option maxHeartbeats 1400000 in
def allRowBound (P : KcThm26.CM.KSC.SMP) (m : ℕ) : ℝ := 180^P.k*max 33 (P.rawSaving m)

set_option maxHeartbeats 1400000 in
private def pairCut (P : KcThm26.CM.KSC.SMP) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  keep x ∧ keep y ∧ x.2 ≠ y.2

set_option maxHeartbeats 1400000 in
private def returns (P : KcThm26.CM.KSC.SMP) (x y : P.Space) := P.returnIndices x.1.val x.2 y.1.val

set_option maxHeartbeats 1400000 in
private def both (P : KcThm26.CM.KSC.SMP) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  pairCut P keep x y ∧ (returns P x y).Nonempty ∧ (returns P y x).Nonempty

set_option maxHeartbeats 1400000 in
private def mixed (P : KcThm26.CM.KSC.SMP) (keep : P.Space → Prop) (x y : P.Space) : Prop :=
  pairCut P keep x y ∧ partialIndices P (returns P x y) ∧ returns P y x=∅

set_option maxHeartbeats 1400000 in
private def phase (P : KcThm26.CM.KSC.SMP) (x y : P.Space) : ℂ := if x.2=y.2 then 0 else 1

set_option maxHeartbeats 1400000 in
private def cutRaw (P : KcThm26.CM.KSC.SMP) (m : ℕ) (Q : P.Space → P.Space → Prop)
    (x y : P.Space) := if Q x y then raw P m x y else 0

set_option maxHeartbeats 1400000 in
private theorem partial_iff (P : KcThm26.CM.KSC.SMP) (I : Finset ℕ) (h : I ⊆ P.Jp) :
    partialIndices P I ↔ I.Nonempty ∧ I≠P.Jp := by
  refine ⟨fun hh => ⟨hh.1, fun he => ?_⟩, fun hh => ⟨hh.1, ?_⟩⟩
  · have hn := hh.2; rw [he,sdiff_self] at hn; exact not_nonempty_empty hn
  · by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hh.2 (Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp he))

set_option maxHeartbeats 1400000 in
private theorem raw_off_split (P : KcThm26.CM.KSC.SMP) (hH : 4 ≤ P.H) (m : ℕ) (keep : P.Space → Prop)
    (hψe : ∀ t,P.ψ (-t)=P.ψ t) (hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp) (hJ : P.Jp.Nonempty) (x y : P.Space) :
    Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.restrictKernel keep (P.offMatrix (rawKernel P.ψ P.Y) m) x y =
      cutRaw P m (both P keep) x y + cutRaw P m (mixed P keep) x y + cutRaw P m (fun i j => mixed P keep j i) x y +
      centeredStore P m keep (phase P) x y + centeredRetrieve P m keep (phase P) x y := by
  let I := returns P x y
  let J := returns P y x
  let r := raw P m x y
  have hh (x y : P.Space) : returns P x y ⊆ P.Jp := Finset.filter_subset _ _
  have wp (i : P.Space) : 0 < P.weight i := by
    unfold KcThm26.CM.KSC.SMP.weight KcThm26.CM.KSC.SMP.κ
    apply mul_pos (by positivity)
    exact prod_pos (fun q _ => by unfold lineMass atom; split <;> positivity)
  by_cases hxy : x.2=y.2
  · simp [Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.restrictKernel,KcThm26.CM.KSC.SMP.offMatrix,phase,pairCut,both,mixed,cutRaw,
      centeredStore,centeredRetrieve,hxy]
  by_cases hcut : keep x ∧ keep y
  · rw [Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.restrictKernel,ite_eq_left hcut,KcThm26.CM.KSC.SMP.offMatrix,ite_eq_right hxy]
    change r = _
    by_cases hn : r=0
    · simp [cutRaw,centeredStore,centeredRetrieve,show raw P m x y=0 from hn,hn]
    have hrev : raw P m y x≠0 := by
      intro hz
      have hb := P.kernel_balance (raw_symmetry hψe P.Y) m x y
      change P.weight x*‖r‖=P.weight y*‖raw P m y x‖ at hb
      rw [hz,norm_zero,mul_zero] at hb; exact (mul_pos (wp _) (norm_pos_iff.mpr hn)).ne' hb
    have ha : P.allowed x.1.val y.1.val := by by_contra h; exact hn (by simp [r,raw,KcThm26.CM.KSC.SMP.kernelMatrix,h])
    have h₁ : pureMask P m keep x y ↔ I=∅ ∧ J=P.Jp := by
      exact ⟨fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩,fun h => ⟨hcut.1,hcut.2,ha,h.1,h.2,hn⟩⟩
    have h₂ : pureMask P m keep y x ↔ J=∅ ∧ I=P.Jp := by
      exact ⟨fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩,fun h => ⟨hcut.2,hcut.1,P.allowed_symm ha,h.1,h.2,hrev⟩⟩
    have hfull := hJ.ne_empty
    have hcoverage : I.Nonempty ∨ J.Nonempty := P.offdiag_coverage m x y hH hxy hn
    have hpc : pairCut P keep x y := ⟨hcut.1,hcut.2,hxy⟩
    have hpc' : pairCut P keep y x := ⟨hcut.2,hcut.1,Ne.symm hxy⟩
    simp only [cutRaw,both,mixed,hpc,hpc',true_and,centeredStore,centeredRetrieve,phase,ite_eq_right hxy,mul_one,h₁,h₂,
      partial_iff P _ (hh _ _)]
    change r = (if I.Nonempty ∧ J.Nonempty then r else 0) +
      (if (I.Nonempty ∧ I≠P.Jp) ∧ J=∅ then r else 0) + (if (J.Nonempty ∧ J≠P.Jp) ∧ I=∅ then r else 0) +
      (if I=∅ ∧ J=P.Jp then r else 0) + (if J=∅ ∧ I=P.Jp then r else 0)
    simp only [Finset.nonempty_iff_ne_empty] at hcoverage ⊢
    by_cases hi : I=∅ <;> by_cases hj : J=∅ <;> by_cases hif : I=P.Jp <;> by_cases hjf : J=P.Jp <;>
      simp_all only [not_true_eq_false,ne_eq,not_false_eq_true,and_self,and_true,true_and,and_false,false_and,
        ite_true,ite_false,add_zero,zero_add,or_self]
  · have hpc : ¬pairCut P keep x y := fun h => hcut ⟨h.1,h.2.1⟩
    have hpc' : ¬pairCut P keep y x := fun h => hcut ⟨h.2.1,h.1⟩
    have h₁ : ¬pureMask P m keep x y := fun h => hcut ⟨h.1,h.2.1⟩
    have h₂ : ¬pureMask P m keep y x := fun h => hcut ⟨h.2.1,h.1⟩
    simp [Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.restrictKernel,hcut,cutRaw,both,mixed,hpc,hpc',centeredStore,centeredRetrieve,h₁,h₂]

set_option maxHeartbeats 1400000 in
private theorem shrink_row {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (p q : ι → Prop)
    (h : ∀ i, p i → q i) : (∑ i,if p i then f i else 0) ≤ ∑ i,if q i then f i else 0 := by
  refine sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · simp [hp,h i hp]
  · by_cases hq : q i <;> simp [hp,hq,hf i]

set_option maxHeartbeats 1400000 in
/-- The complete exact off-diagonal operator on strongly good states: both
nonempty return sets, two mixed-empty directions, and two pure directions. -/
theorem raw_off_bound (P : KcThm26.CM.KSC.SMP) (m : ℕ) (keep : P.Space → Prop)
    (hkeep : ∀ a x, keep x → keep (transform P a x)) (hH : 4 ≤ P.H)
    (sc : KcThm26.CM.ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hJ : P.Jp.Nonempty) (hη : ∀ t,0 ≤ P.η t ∧ P.η t≤1) (hψ : ∀ t,0 ≤ P.ψ t ∧ P.ψ t≤1)
    (hψe : ∀ t,P.ψ (-t)=P.ψ t) (hYH : 4*P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hv : ∀ j ∈ P.Jp,(1:ℝ)/30 ≤ KcThm26.CM.Vj P.lam P.H j) (hh1 : P.hw = fun _ => 1)
    {B : ℝ} (hpure : ∀ z : P.Space → P.Space → ℂ, (∀ i j, ‖z i j‖≤1) → weightedBound P.weight (store P m keep z) B) :
    weightedBound P.weight (Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.restrictKernel keep (P.offMatrix (rawKernel P.ψ P.Y) m))
      (activeRowBound P m + 2*(Real.sqrt (mixedRowBound P m)*Real.sqrt (allRowBound P m)) + 2*(4^P.Jp.card*B)) := by
  have hh : ∀ a, ‖P.hw a‖ ≤ 1 := fun a => by simp [hh1]
  have hker : KcThm26.CM.KSC.rawH P.hw P.ψ P.Y = rawKernel P.ψ P.Y := by
    funext u a b; simp [KcThm26.CM.KSC.rawH, hh1]
  let A := activeRowBound P m
  let U := allRowBound P m
  let M := mixedRowBound P m
  let D := 4^P.Jp.card*B
  let V := Real.sqrt M*Real.sqrt U
  have hsave : 0 ≤ P.rawSaving m := by unfold KcThm26.CM.KSC.SMP.rawSaving; positivity
  have hA : 0 ≤ A := by dsimp [A,activeRowBound]; positivity
  have hU : 0 ≤ U := by dsimp [U,allRowBound]; positivity
  have hM : 0 ≤ M := by have h := mixedSaving_nonneg P; dsimp [M,mixedRowBound]; positivity
  have hflow := P.kernel_balance (raw_symmetry hψe P.Y) m
  have hV : 0 < KcThm26.CM.VV P.lam P.H P.Jp := Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have ha (i : P.Space) : (∑ j, if P.rowFlag Finset.Nonempty i j then ‖raw P m i j‖ else 0) ≤ A := by
    have h := P.raw_rows m i hH sc hη hψ hYH h40 hv Finset.Nonempty (P.rawSaving m) hsave
      (fun he => (Finset.not_nonempty_empty he).elim) le_rfl hh
    simpa only [raw, hker, A, activeRowBound] using h
  have hu (i : P.Space) : (∑ j,‖raw P m i j‖) ≤ U := by
    have h := P.raw_rows m i hH sc hη hψ hYH h40 hv (fun _ => True) (max 33 (P.rawSaving m))
      (hsave.trans (le_max_right _ _)) (fun _ => le_max_left _ _) (le_max_right _ _) hh
    rw [hker] at h
    apply le_trans _ h
    apply sum_le_sum
    intro j _
    rw [ite_eq_left (show P.rowFlag (fun _ => True) i j from trivial)]
    exact le_rfl
  have hm (i : P.Space) := mixed_rows P m i hH sc hη hψ hYH hv hh1
  have hup (i : P.Space) (q : P.Space → Prop) : (∑ j,if q j then ‖raw P m i j‖ else 0) ≤ U := by
    apply le_trans _ (hu i)
    exact sum_le_sum fun j _ => by split <;> simp [norm_nonneg]
  have hb : weightedBound P.weight (cutRaw P m (both P keep)) A := by
    have h := symmetric_schur P.weight_nonneg (raw P m) hflow (both P keep) hA hA (fun i =>
      (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (both P keep i) (P.rowFlag Finset.Nonempty i)
        (fun _ h => h.2.1)).trans (ha i)) (fun i =>
      (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (fun j => both P keep j i) (P.rowFlag Finset.Nonempty i)
        (fun _ h => h.2.2)).trans (ha i))
    rw [← sq, Real.sq_sqrt hA] at h
    convert h using 1
    funext i j; by_cases h : both P keep i j <;> simp [cutRaw,h]
  have hmF : weightedBound P.weight (cutRaw P m (mixed P keep)) V := by
    apply symmetric_schur P.weight_nonneg (raw P m) hflow (mixed P keep) hM hU _ (fun j => hup j _)
    intro i; exact (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (mixed P keep i)
      (P.rowFlag (partialIndices P) i) (fun _ h => h.2.1)).trans (hm i)
  have hmR : weightedBound P.weight (cutRaw P m (fun i j => mixed P keep j i)) V := by
    have h := symmetric_schur P.weight_nonneg (raw P m) hflow (fun i j => mixed P keep j i) hU hM
      (fun i => hup i _) (fun i => (shrink_row _ (fun j => norm_nonneg (raw P m i j)) (mixed P keep i)
        (P.rowFlag (partialIndices P) i) (fun _ h => h.2.1)).trans (hm i))
    rw [mul_comm (Real.sqrt U) (Real.sqrt M)] at h
    convert h using 1
    funext i j; by_cases h : mixed P keep j i <;> simp [cutRaw,h]
  have hphase (i j : P.Space) : ‖phase P i j‖ ≤ 1 := by unfold phase; split <;> simp
  obtain ⟨hpF,hpR⟩ := centered_pure_bound P hH m keep hkeep hψe hpure _ hphase
  have hl := bound_sum (bound_sum (bound_sum (bound_sum hb hmF) hmR) hpF) hpR
  have he := funext fun x => funext (raw_off_split P hH m keep hψe hV hJ x)
  rw [he]
  convert hl using 1
  dsimp only [D,A,V,M,U]; ring

end
end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Contr.Pure

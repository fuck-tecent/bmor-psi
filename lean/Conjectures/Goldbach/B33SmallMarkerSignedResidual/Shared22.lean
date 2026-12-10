import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared20
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared21

section

namespace B33OriginalCornerPair

open Finset B33ActualCornerData B33OriginalPairGrouping B33OriginalRowGrouping
open B33CoherentCommonKappa B33CofactorCornerWindow B33CoherentSourceWindow
open B33OriginalCofactorSupport B33OriginalFineSquare B33FrozenData B33CenteredMixed
open B33CoherentFirstZero B33ReferenceAveraging B33WindowDilation B33PositivePrimeWindow
open B33NatPairPoisson
open scoped Classical
noncomputable section

theorem active_pair_rows {n g q s : ℕ} (E : ℕ → Finset ℕ) (D : Finset ℕ)
    {p : ℕ×ℕ} (hp : p ∈ activePairs n g q s E D) :
    rowLam n g E q (s*p.1)≠0 ∧ rowLam n g E q (s*p.2)≠0 :=
  pairLam_rows_nonzero E (mem_filter.mp hp).2

theorem sourceFamily_pair_targets (n g q s B T : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (p : ℕ×ℕ) (hp : p ∈ activePairs n g q s E D) :
    (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s).leftTarget p.1=
      sourceTarget n g q s hg hq E (hE q) leftRef L p.1 ∧
    (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s).rightTarget p.2=
      sourceTarget n g q s hg hq E (hE q) rightRef R p.2 := by
  rw [sourceFamily,dif_pos ⟨hq,hs,hbox⟩]
  exact sourceData_targets_on_label n g q s B T 1 hg hs hq E (hE q) D hD hbox
    leftRef rightRef L R (p,1) (mem_product.mpr ⟨hp,by simp⟩)

def pairCorner (n g q s B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) (p : ℕ×ℕ)
    (P : ℝ) (hP : 0 < P) (X Z : Finset ℕ) : ℂ :=
  let base := sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s
  cofactorCorner (q*s) p.1 p.2 (base.leftTarget p.1) (base.rightTarget p.2)
    P hP X Z (sourceAlpha n g) (sourceAlpha n g)

theorem pairCorner_eq (n g q s B T : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (p : ℕ×ℕ) (hp : p ∈ activePairs n g q s E D)
    (P : ℝ) (hP : 0 < P) (X Z : Finset ℕ) :
    let ht := (active_pair_rows E D hp).1
    let hv := (active_pair_rows E D hp).2
    pairCorner n g q s B T hg E hE D hD leftRef rightRef L R p P hP X Z=
      cofactorCorner (q*s) p.1 p.2
        (cornerTarget leftRef (rowLam_q_coprime hg hq E (hE q) ht)
          (row_d_ambient hg E (hE q) ht) (n/g) L:ℤ)
        (cornerTarget rightRef (rowLam_q_coprime hg hq E (hE q) hv)
          (row_d_ambient hg E (hE q) hv) (n/g) R:ℤ)
        P hP X Z (sourceAlpha n g) (sourceAlpha n g) := by
  dsimp only
  have hr := active_pair_rows E D hp
  have htarg := sourceFamily_pair_targets n g q s B T hg hs hq E hE D hD hbox leftRef rightRef L R p hp
  dsimp only [pairCorner]
  rw [htarg.1,htarg.2,sourceTarget_on_row hg hq E (hE q) leftRef L hr.1,
    sourceTarget_on_row hg hq E (hE q) rightRef R hr.2]

set_option maxHeartbeats 800000 in

theorem coherent_original_pair (n g q s B T : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (p : ℕ×ℕ) (hp : p ∈ activePairs n g q s E D)
    (P : ℝ) (hP : 0 < P) (X : Finset ℕ) :
    mean (fun L : (ZMod (U n).factorial)ˣ => mean (fun R : (ZMod (U n).factorial)ˣ =>
      pairCorner n g q s B T hg E hE D hD false false L R p P hP X X-
        pairCorner n g q s B T hg E hE D hD false true L R p P hP X X-
        pairCorner n g q s B T hg E hE D hD true false L R p P hP X X+
        pairCorner n g q s B T hg E hE D hD true true L R p P hP X X))=
      ∑ r ∈ primeRange P,window primeWindow P hP (r:ℝ)*
        cofactorPair X g (U n) q (n/g) r (s*p.1) (s*p.2) := by
  have hr := active_pair_rows E D hp
  have hqt := rowLam_q_coprime hg hq E (hE q) hr.1
  have hqv := rowLam_q_coprime hg hq E (hE q) hr.2
  have htW := row_d_ambient hg E (hE q) hr.1
  have hvW := row_d_ambient hg E (hE q) hr.2
  have hqN := (B33FrozenGridReduction.small_specs hq).2.2.2
  have hat := rowLam_target_coprime hg hqN E (hE q) hr.1
  have hav := rowLam_target_coprime hg hqN E (hE q) hr.2
  have hqP := (B33FrozenGridReduction.small_specs hq).1
  letI : NeZero (s*p.1) := ⟨(row_d_pos E (hE q) hr.1).ne'⟩
  letI : NeZero (s*p.2) := ⟨(row_d_pos E (hE q) hr.2).ne'⟩
  letI : NeZero (U n).factorial := ⟨Nat.factorial_ne_zero _⟩
  letI : NeZero (q*(s*p.1)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E (hE q) hr.1)).ne'⟩
  letI : NeZero (q*(s*p.2)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E (hE q) hr.2)).ne'⟩
  have he := coherent_cofactor_window hqt hqv htW hvW (n/g) hat hav P hP X X
    (sourceAlpha n g) (sourceAlpha n g)
  have hEq (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) :=
    pairCorner_eq n g q s B T hg hs hq E hE D hD hbox leftRef rightRef L R p hp P hP X X
  have hMean :
      mean (fun L : (ZMod (U n).factorial)ˣ => mean (fun R : (ZMod (U n).factorial)ˣ =>
        pairCorner n g q s B T hg E hE D hD false false L R p P hP X X-
          pairCorner n g q s B T hg E hE D hD false true L R p P hP X X-
          pairCorner n g q s B T hg E hE D hD true false L R p P hP X X+
          pairCorner n g q s B T hg E hE D hD true true L R p P hP X X))=
        ∑ r ∈ primeRange P,∑ u ∈ X,∑ v ∈ X,
          (window primeWindow P hP (r:ℝ)*sourceAlpha n g (u:ℤ)*star (sourceAlpha n g (v:ℤ)))*
            (B33UnitFineReference.unitFine q (s*p.1) (n/g) r u*
              star (B33UnitFineReference.unitFine q (s*p.2) (n/g) r v)) := by
    simpa only [hEq] using he
  rw [hMean]
  simp only [cofactorPair,mul_sum,sourceAlpha_restore]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

end
end B33OriginalCornerPair

end

section

namespace B33OriginalSourceSlab

open Finset B33OriginalCornerPair B33OriginalPairGrouping B33OriginalFineSquare
open B33ActualCornerData B33FiniteCornerSource B33ActualFirstKernel B33ActualKernelData
open B33CoherentFirstZero B33ReferenceAveraging B33FrozenData B33CenteredMixed
open B33OriginalCofactorSupport B33CofactorCornerWindow B33NatPairPoisson
open B33WindowDilation B33PositivePrimeWindow
open scoped Classical
noncomputable section

def cornerSlab (n g B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (P : ℝ) (hP : 0 < P) (X : Finset ℕ) : ℂ :=
  ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
    pairLam n g E (q,s) p*pairCorner n g q s B T hg E hE D hD leftRef rightRef L R p P hP X X

def signedSlab (n g B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (L R : (ZMod (U n).factorial)ˣ) (P : ℝ) (hP : 0 < P) (X : Finset ℕ) : ℂ :=
  cornerSlab n g B T hg E hE D hD Qidx Sidx false false L R P hP X-
    cornerSlab n g B T hg E hE D hD Qidx Sidx false true L R P hP X-
    cornerSlab n g B T hg E hE D hD Qidx Sidx true false L R P hP X+
    cornerSlab n g B T hg E hE D hD Qidx Sidx true true L R P hP X

def originalSlab (n g : ℕ) (E : ℕ → Finset ℕ) (D X : Finset ℕ)
    (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ) (P : ℝ) (hP : 0 < P) : ℂ :=
  ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
    pairLam n g E (q,s) p*(∑ r ∈ primeRange P,window primeWindow P hP (r:ℝ)*
      cofactorPair X g (U n) q (n/g) r (s*p.1) (s*p.2))

theorem coherent_original_slab (n g B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQ : Qidx ⊆ smallPrimes n) (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s)
    (hbox : ∀ q ∈ Qidx,∀ s ∈ Sidx q,
      activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (P : ℝ) (hP : 0 < P) (X : Finset ℕ) :
    mean (fun L : (ZMod (U n).factorial)ˣ => mean (fun R : (ZMod (U n).factorial)ˣ =>
      signedSlab n g B T hg E hE D hD Qidx Sidx L R P hP X))=
      originalSlab n g E D X Qidx Sidx P hP := by
  have he (L R : (ZMod (U n).factorial)ˣ) :
      signedSlab n g B T hg E hE D hD Qidx Sidx L R P hP X=
        ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,pairLam n g E (q,s) p*
          (pairCorner n g q s B T hg E hE D hD false false L R p P hP X X-
            pairCorner n g q s B T hg E hE D hD false true L R p P hP X X-
            pairCorner n g q s B T hg E hE D hD true false L R p P hP X X+
            pairCorner n g q s B T hg E hE D hD true true L R p P hP X X) := by
    simp only [signedSlab,cornerSlab,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  simp only [he,mean_finset_sum,mean_mul_left,originalSlab]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro s hsS
  apply sum_congr rfl
  intro p hp
  rw [coherent_original_pair n g q s B T hg (hs q hq s hsS) (hQ hq) E hE D hD
    (hbox q hq s hsS) p hp P hP X]

theorem cornerSlab_eq_finiteSource (n g B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (P : ℝ) (hP : 0 < P) (X : Finset ℕ) :
    cornerSlab n g B T hg E hE D hD Qidx Sidx leftRef rightRef L R P hP X=
      finiteSource P hP (outerSet Qidx Sidx) (fun k => activePairs n g k.1 k.2 E D)
        (intImage X) (intImage X)
        (fun k => (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R k.1 k.2).leftTarget)
        (fun k => (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R k.1 k.2).rightTarget)
        (pairLam n g E) (sourceAlpha n g) := by
  unfold cornerSlab finiteSource
  rw [sum_outerSet]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  unfold pairCorner cofactorCorner
  simp only [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  dsimp only [modulus]
  ring

end
end B33OriginalSourceSlab

end

section

namespace B33OriginalFirstCauchy

open Finset ArithmeticFunction B33FirstCauchyFine B33FineAtCommonRectangle
open B33OriginalRowGrouping B33OriginalCofactorSupport B33ActualSourceLoss
open B33FrozenData B33CenteredMixed B33WindowDilation B33PositivePrimeWindow B33NatPairPoisson
open scoped Classical
noncomputable section

def beta (n g G j c q p : ℕ) : ℂ :=
  if p ∈ primeBox n q G j c then
    (B33MovingBoundaryMass.tau g:ℂ)*(vonMangoldt q:ℂ)*(vonMangoldt p:ℂ) else 0

def source (n g G j c P : ℕ) (Qidx D : Finset ℕ) (E : ℕ → Finset ℕ) : ℂ :=
  ∑ z ∈ Qidx ×ˢ Ico P (2*P),beta n g G j c z.1 z.2*
    fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) z

theorem source_eq_original (n g G j c P : ℕ) (Qidx D : Finset ℕ) (E : ℕ → Finset ℕ) :
    source n g G j c P Qidx D E=
      ∑ q ∈ Qidx,(B33MovingBoundaryMass.tau g:ℂ)*(vonMangoldt q:ℂ)*
        (∑ p ∈ (Ico P (2*P)).filter (fun p => p ∈ primeBox n q G j c),
          (vonMangoldt p:ℂ)*fineRow D (cofactorBox n g G j c) g (U n)
            (fun _ => n/g) (rowLam n g E) (q,p)) := by
  unfold source
  simp only [sum_product,sum_filter,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  unfold beta
  split_ifs <;> ring

theorem beta_bound {n : ℕ} (hn : 1 ≤ n) (g G j c : ℕ)
    (q : ℕ) (hq : q ∈ smallPrimes n) (p : ℕ) :
    ‖beta n g G j c q p‖ ≤ B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2 := by
  unfold beta
  split_ifs with hp
  · have hqP := (B33FrozenGridReduction.small_specs hq).1
    have hqSmall := (B33FrozenGridReduction.small_specs hq).2.2.1
    have hSmall : small n ≤ n := by
      unfold small
      exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    have hpL : p ∈ largePrimes n := (mem_filter.mp hp).1
    have hpSpec := B33FrozenGridReduction.large_specs hpL
    exact beta_norm_bound hqP.pos hpSpec.1.pos (hqSmall.trans hSmall) hpSpec.2.2.2
  · rw [norm_zero]
    have ht : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
    positivity

theorem dyadic_prime_window {P : ℕ} (hP : 0 < P) :
    Ico P (2*P) ⊆ primeRange (P:ℝ) := by
  intro p hp
  change p ∈ Icc 0 ⌈4*(P:ℝ)⌉₊
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _,?_⟩
  have hh : (p:ℝ) ≤ 4*(P:ℝ) := by exact_mod_cast (show p ≤ 4*P by have := (mem_Ico.mp hp).2; omega)
  exact_mod_cast hh.trans (Nat.le_ceil (4*(P:ℝ)))

theorem original_first_cauchy {n Q P : ℕ} (hn : 1 ≤ n) (hP : 0 < P)
    (g G j c : ℕ) (Qidx D : Finset ℕ) (E : ℕ → Finset ℕ)
    (hQsmall : Qidx ⊆ smallPrimes n) (hQidx : Qidx ⊆ Ico Q (2*Q)) :
    let hPr : (0:ℝ) < P := by exact_mod_cast hP
    ‖source n g G j c P Qidx D E‖^2 ≤
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        (∑ q ∈ Qidx,∑ p ∈ primeRange (P:ℝ),
          (window primeWindow (P:ℝ) hPr (p:ℝ)).re*
            ‖fineRow D (cofactorBox n g G j c) g (U n)
              (fun _ => n/g) (rowLam n g E) (q,p)‖^2) := by
  dsimp only
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  let ψ := fun p : ℕ => (window primeWindow (P:ℝ) hPr (p:ℝ)).re
  let F := B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2
  have hτ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hψ (p : ℕ) : 0 ≤ ψ p := by
    simpa only [ψ,window_apply] using primeWindow_re_nonneg ((p:ℝ)/(P:ℝ))
  have hone (p : ℕ) (hp : p ∈ Ico P (2*P)) : 1 ≤ ψ p := by
    have hb := mem_Ico.mp hp
    have he := scaled_one (p:=(p:ℝ)) hPr (by exact_mod_cast hb.1)
      (show (p:ℝ) ≤ 3*(P:ℝ) by exact_mod_cast (show p ≤ 3*P by omega))
    change 1 ≤ (window primeWindow (P:ℝ) hPr (p:ℝ)).re
    rw [he,Complex.one_re]
  have hc := first_cauchy Qidx (Ico P (2*P)) (primeRange (P:ℝ)) D (cofactorBox n g G j c)
    g (U n) (fun _ => n/g) (beta n g G j c) (rowLam n g E) ψ hF
    (fun q hq p hp => beta_bound hn g G j c q (hQsmall hq) p)
    (dyadic_prime_window hP) (fun p hp => hψ p) hone
  have hCardQ : (Qidx.card:ℝ) ≤ Q := by
    have hh := card_le_card hQidx
    rw [Nat.card_Ico,show 2*Q-Q=Q by omega] at hh
    exact_mod_cast hh
  have hCardP : ((Ico P (2*P)).card:ℝ)=(P:ℝ) := by
    rw [Nat.card_Ico,show 2*P-P=P by omega]
  have hV : 0 ≤ ∑ q ∈ Qidx,∑ p ∈ primeRange (P:ℝ),ψ p*
      ‖fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) (q,p)‖^2 :=
    sum_nonneg (fun q hq => sum_nonneg (fun p hp => mul_nonneg (hψ p) (sq_nonneg _)))
  change ‖source n g G j c P Qidx D E‖^2 ≤ _
  have hs : ‖source n g G j c P Qidx D E‖^2 ≤
      F^2*(Qidx.card:ℝ)*(Ico P (2*P)).card*
        (∑ q ∈ Qidx,∑ p ∈ primeRange (P:ℝ),ψ p*
          ‖fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) (q,p)‖^2) := by
    exact hc
  rw [hCardP] at hs
  exact hs.trans (by dsimp only [F,ψ] at *; gcongr)

end
end B33OriginalFirstCauchy

end

section

namespace B33DyadicFineSource

open Finset ArithmeticFunction B33OriginalRowGrouping B33OriginalFirstCauchy B33FirstCauchyFine
open B33FineAtCommonRectangle B33MobiusNormalization B33MovingBoundaryMass B33UnitFineReference
open B33MixedConductorForm B33FrozenRectangles B33FrozenData B33CenteredMixed B33MovingBoundaryGrid
open scoped Classical
noncomputable section

theorem primes_flip (n q G j c P : ℕ) :
    B33DyadicPrimeWindow.primes n q (2^j) G c P=
      (Ico P (2*P)).filter (fun p => p ∈ primeBox n q G j c) := by
  ext p
  simp only [B33DyadicPrimeWindow.primes,primeBox,mem_filter]
  tauto

theorem fineAt_normalized {n q e g G j c P : ℕ} (hn : 1 ≤ n)
    (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) (hge : common n e=g) :
    B33DyadicCoarseRectangle.fineAt n q e G j c P=
      (tau g:ℂ)*∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,
        ∑ u ∈ cofactorBox n g G j c,(vonMangoldt p:ℂ)*shortWeight (U n) g u*
          unitFine q (e/g) (n/g) p u := by
  have hg : 0 < g := hge ▸ Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
  have hcommon : B33DyadicCoarseRectangle.fineAt n q e G j c P=
      B33CoarseProjection.fineRectangle q (e/g) (n/g) (cofactorBox n g G j c)
        (B33DyadicPrimeWindow.primes n q (2^j) G c P)
        (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ)) := by
    simp only [B33DyadicCoarseRectangle.fineAt,cofactorsAt,B33FrozenGridMasks.band,
      residue,hge,cofactorBox]
  rw [hcommon,B33CoarseProjection.fineRectangle,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hpg : p.Coprime (e/g) := by
    have hpe := (B33FrozenGridReduction.large_coprime hn
      (mem_filter.mp (mem_filter.mp hp).1).1 hq he).coprime_dvd_right (dvd_mul_left e q)
    exact hpe.coprime_dvd_right (Nat.div_dvd_of_dvd (hge ▸ Nat.gcd_dvd_right n e))
  rw [unitFine_eq_fine hpg]
  rw [show (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)=
      (tau g:ℂ)*shortWeight (U n) g u from (shortWeight_restore hg (U n) u).symm]
  ring

def fixedCut (n q g : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ) (G j c P : ℕ) : ℂ :=
  ∑ e ∈ (E q).filter (fun e => common n e=g ∧ e/g ∈ D),
    (moebius e:ℂ)*B33DyadicCoarseRectangle.fineAt n q e G j c P

theorem fixedCut_eq_row (n q g : ℕ) (hn : 1 ≤ n) (hg : 0 < g)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (G j c P : ℕ) :
    fixedCut n q g E D G j c P=(tau g:ℂ)*
      ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,(vonMangoldt p:ℂ)*
        fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) (q,p) := by
  let T := D.filter (fun d => g*d ∈ E q ∧ common n (g*d)=g)
  have hrow (d : ℕ) (hd : d ∈ T) :
      (moebius (g*d):ℂ)*B33DyadicCoarseRectangle.fineAt n q (g*d) G j c P=
        (tau g:ℂ)*(moebius (g*d):ℂ)*
          (∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,
            ∑ u ∈ cofactorBox n g G j c,(vonMangoldt p:ℂ)*shortWeight (U n) g u*
              unitFine q d (n/g) p u) := by
    obtain ⟨_,hdE,hdg⟩ := mem_filter.mp hd
    rw [fineAt_normalized hn hq (hE hdE) hdg,Nat.mul_div_cancel_left _ hg]
    ring
  calc
    _ = ∑ d ∈ T,(moebius (g*d):ℂ)*B33DyadicCoarseRectangle.fineAt n q (g*d) G j c P :=
      common_reindex n g hg (E q) D _
    _ = (tau g:ℂ)*∑ d ∈ T,(moebius (g*d):ℂ)*
        (∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,
          ∑ u ∈ cofactorBox n g G j c,(vonMangoldt p:ℂ)*shortWeight (U n) g u*
            unitFine q d (n/g) p u) := by
      rw [mul_sum]
      exact sum_congr rfl (fun d hd => by rw [hrow d hd]; ring)
    _ = (tau g:ℂ)*∑ d ∈ D,rowLam n g E q d*
        (∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,
          ∑ u ∈ cofactorBox n g G j c,(vonMangoldt p:ℂ)*shortWeight (U n) g u*
            unitFine q d (n/g) p u) := by
      apply congrArg (fun z : ℂ => (tau g:ℂ)*z)
      dsimp only [T]
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : g*d ∈ E q ∧ common n (g*d)=g <;>
        simp only [rowLam,hd,true_and,false_and,ite_true,ite_false,zero_mul]
    _ = _ := by
      apply congrArg (fun z : ℂ => (tau g:ℂ)*z)
      unfold fineRow
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro u _
      ring

theorem sum_by_common_cut (n q : ℕ) (hn : 0 < n) (E : ℕ → Finset ℕ)
    (hE : E q ⊆ Ioc 0 (U n)) (G j c P : ℕ) :
    (∑ e ∈ E q,(moebius e:ℂ)*B33DyadicCoarseRectangle.fineAt n q e G j c P)=
      ∑ g ∈ n.divisors,fixedCut n q g E (Ioc 0 (U n/g)) G j c P := by
  have hmaps (e : ℕ) (_he : e ∈ E q) : common n e ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n e,hn.ne'⟩
  rw [←sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro g _
  unfold fixedCut
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨he,hge⟩
    have heU := mem_Ioc.mp (hE he)
    have hg : 0 < g := hge ▸ Nat.gcd_pos_of_pos_right n heU.1
    have hd : g ∣ e := hge ▸ Nat.gcd_dvd_right n e
    exact ⟨he,hge,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd heU.1 hd) hg,
      Nat.div_le_div_right heU.2⟩⟩
  · rintro ⟨he,hge,_⟩
    exact ⟨he,hge⟩

theorem cut_cell_source (n G j c P : ℕ) (hn : 1 ≤ n)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (Qidx : Finset ℕ) (hQ : Qidx ⊆ smallPrimes n) :
    (∑ q ∈ Qidx,(vonMangoldt q:ℂ)*
      ∑ e ∈ E q,(moebius e:ℂ)*B33DyadicCoarseRectangle.fineAt n q e G j c P)=
      ∑ g ∈ n.divisors,source n g G j c P Qidx (Ioc 0 (U n/g)) E := by
  calc
    _ = ∑ q ∈ Qidx,∑ g ∈ n.divisors,(tau g:ℂ)*(vonMangoldt q:ℂ)*
        ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,(vonMangoldt p:ℂ)*
          fineRow (Ioc 0 (U n/g)) (cofactorBox n g G j c) g (U n)
            (fun _ => n/g) (rowLam n g E) (q,p) := by
      apply sum_congr rfl
      intro q hq
      rw [sum_by_common_cut n q (zero_lt_one.trans_le hn) E (hE q) G j c P,mul_sum]
      apply sum_congr rfl
      intro g hg
      rw [fixedCut_eq_row n q g hn (Nat.pos_of_mem_divisors hg) (hQ hq) E (hE q)
        (Ioc 0 (U n/g)) G j c P]
      ring
    _ = ∑ g ∈ n.divisors,∑ q ∈ Qidx,(tau g:ℂ)*(vonMangoldt q:ℂ)*
        ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) G c P,(vonMangoldt p:ℂ)*
          fineRow (Ioc 0 (U n/g)) (cofactorBox n g G j c) g (U n)
            (fun _ => n/g) (rowLam n g E) (q,p) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro g _
      rw [source_eq_original]
      apply sum_congr rfl
      intro q _
      rw [primes_flip]

end
end B33DyadicFineSource

end

section

namespace B33DyadicCoarsePower

open Finset Filter Real B33MixedConductorForm B33FrozenRectangles B33FrozenRectangleGRH
open B33FrozenRectangleScales B33GridPrimeWindow B33FrozenData B33CenteredMixed B33MovingBoundaryGrid
open B33FrozenGridReduction
open B33CoarsePowerBudget (qBudget tagMass)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem coarse_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ q e G j c P : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) →
      ‖B33DyadicCoarseRectangle.coarseAt n q e G j c P‖ ≤
        K*(L n)^4*qBudget n q*tagMass n e := by
  obtain ⟨K,hK,h⟩ := B33DyadicCoarseRectangle.coarse_rectangle_bound hGRH
  obtain ⟨D,hD,hdiv⟩ := B33Input.HalfW.divisorPower 2 (by decide)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  refine ⟨8*K*Real.sqrt D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n h hn
  intro q e G j c P₀ hq he
  let g := common n e
  let A := (cofactorsAt n e j).filter (fun u => cell (2^j) G (g*u)=c)
  let P := B33DyadicPrimeWindow.primes n q (2^j) G c P₀
  have he₀ := (mem_Ioc.mp he).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he₀
  have hq₀ := (small_specs hq).1.pos
  have hBudget : 0 ≤ qBudget n q := by unfold qBudget; positivity
  have hTag : 0 ≤ tagMass n e := by unfold tagMass; positivity
  by_cases hA : A.Nonempty
  swap
  · have hz : B33DyadicCoarseRectangle.coarseAt n q e G j c P₀=0 := by
      unfold B33DyadicCoarseRectangle.coarseAt B33CoarseProjection.coarseRectangle B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A.filter _,_)/_=0
      simp [not_nonempty_iff_eq_empty.mp hA]
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hBudget) hTag
  by_cases hP : P.Nonempty
  swap
  · have hz : B33DyadicCoarseRectangle.coarseAt n q e G j c P₀=0 := by
      unfold B33DyadicCoarseRectangle.coarseAt B33CoarseProjection.coarseRectangle B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A.filter _,_)/_=0
      simp [not_nonempty_iff_eq_empty.mp hP]
    rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hBudget) hTag
  have hPold : ((largePrimes n).filter (fun p => includesCell n q p (2^j) G c)).Nonempty := by
    obtain ⟨p,hp⟩ := hP
    exact ⟨p,(mem_filter.mp hp).1⟩
  obtain ⟨hscale,hPt⟩ := rectangle_scales he₀ hA hPold
  have hb := B33LowRectangleBudget.scale_envelope (A:=2^j) (P₀:=stop n q (2^j) G c)
    hn hg hq₀ hD₀ hK.le (hdiv g hg) hscale hPt
  apply (h q e G j c P₀ hq he).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ hTag
  apply hb.trans
  unfold qBudget
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_eq_mul_inv]
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hqR : (0:ℝ) < q := by exact_mod_cast hq₀
  have hmul : (q:ℝ) ≤ (g:ℝ)*q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgR hqR.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.sqrt_pos.2 hqR) (Real.sqrt_le_sqrt hmul)) (by positivity))

end
end B33DyadicCoarsePower

end

section

namespace B33OriginalVarianceSource

open Finset B33OriginalFirstCauchy B33OriginalSourceSlab B33OriginalFineSquare
open B33FirstCauchyFine B33OriginalRowGrouping B33FineAtCommonRectangle
open B33FrozenData B33CenteredMixed B33NatPairPoisson B33WindowDilation B33PositivePrimeWindow
open scoped Classical
noncomputable section

def allCommonFactors (D : Finset ℕ) : Finset ℕ :=
  (D ×ˢ D).image (fun z => z.1.gcd z.2)

def variance (n g : ℕ) (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ)
    (P : ℝ) (hP : 0 < P) : ℂ :=
  ∑ q ∈ Qidx,∑ p ∈ primeRange P,window primeWindow P hP (p:ℝ)*
    ((‖fineRow D X g (U n) (fun _ => n/g) (rowLam n g E) (q,p)‖^2:ℝ):ℂ)

theorem variance_eq_originalSlab (n g : ℕ) (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ)
    (hD : ∀ d ∈ D,0 < d) (P : ℝ) (hP : 0 < P) :
    variance n g E D X Qidx P hP=
      originalSlab n g E D X Qidx (fun _ => allCommonFactors D) P hP := by
  unfold variance originalSlab allCommonFactors
  apply sum_congr rfl
  intro q _
  exact weighted_square_by_gcd n g q (U n) E D X (primeRange P) hD
    (fun p => window primeWindow P hP (p:ℝ))

theorem variance_re (n g : ℕ) (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ)
    (P : ℝ) (hP : 0 < P) :
    (variance n g E D X Qidx P hP).re=
      ∑ q ∈ Qidx,∑ p ∈ primeRange P,(window primeWindow P hP (p:ℝ)).re*
        ‖fineRow D X g (U n) (fun _ => n/g) (rowLam n g E) (q,p)‖^2 := by
  simp only [variance,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

theorem first_cauchy_via_source {n Q P : ℕ} (hn : 1 ≤ n) (hP : 0 < P)
    (g G j c : ℕ) (Qidx D : Finset ℕ) (E : ℕ → Finset ℕ)
    (hD : ∀ d ∈ D,0 < d) (hQsmall : Qidx ⊆ smallPrimes n)
    (hQidx : Qidx ⊆ Ico Q (2*Q)) :
    let hPr : (0:ℝ) < P := by exact_mod_cast hP
    ‖source n g G j c P Qidx D E‖^2 ≤
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖originalSlab n g E D (cofactorBox n g G j c) Qidx
          (fun _ => allCommonFactors D) (P:ℝ) hPr‖ := by
  dsimp only
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hc := original_first_cauchy hn hP g G j c Qidx D E hQsmall hQidx
  dsimp only at hc
  rw [←variance_re n g E D (cofactorBox n g G j c) Qidx (P:ℝ) hPr,
    variance_eq_originalSlab n g E D (cofactorBox n g G j c) Qidx hD] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))

end
end B33OriginalVarianceSource

end

section

namespace B33OriginalDyadicSource

open Finset Real B33OriginalFirstCauchy B33FirstCauchyFine B33OriginalRowGrouping
open B33FineAtCommonRectangle B33OriginalVarianceSource B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

def indices (n : ℕ) : Finset ℕ := range (n.log2+1)
def box (i : ℕ) : Finset ℕ := Ico (2^i) (2*(2^i))

theorem index_mem {n m : ℕ} (hm : m ∈ Ioc 0 n) : m.log2 ∈ indices n := by
  have hn₀ : n ≠ 0 := (lt_of_lt_of_le (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2).ne'
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  exact (Nat.le_log2 hn₀).2 ((Nat.log2_self_le (mem_Ioc.mp hm).1.ne').trans (mem_Ioc.mp hm).2)

theorem log2_eq_iff_box {m i : ℕ} (hm : 0 < m) : m.log2=i ↔ m ∈ box i := by
  have hh : m.log2=i ↔ 2^i ≤ m ∧ m < 2^(i+1) := Nat.log2_eq_iff hm.ne'
  simpa only [box,mem_Ico,pow_succ,Nat.mul_comm (2^i) 2] using hh

theorem sum_by_dyadic (n : ℕ) (D : Finset ℕ) (hD : D ⊆ Ioc 0 n) (f : ℕ → ℂ) :
    (∑ d ∈ D,f d)=∑ i ∈ indices n,∑ d ∈ D.filter (fun d => d ∈ box i),f d := by
  rw [←sum_fiberwise_of_maps_to (fun d hd => index_mem (hD hd))]
  apply sum_congr rfl
  intro i _
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  by_cases hd : d ∈ D
  · simp only [mem_filter,hd,true_and,log2_eq_iff_box (mem_Ioc.mp (hD hd)).1]
  · simp only [mem_filter,hd,false_and]

theorem indices_card {n : ℕ} (hn : 1 ≤ n) : ((indices n).card:ℝ) ≤ 3*B33RHKernelMain.L n := by
  have hpow : (2:ℝ)^n.log2 ≤ (n:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega)
  have hh := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hh
  have h₂ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n.log2)
  simp only [indices,card_range,Nat.cast_add,Nat.cast_one]
  unfold B33RHKernelMain.L
  linarith [Real.log_natCast_nonneg n]

theorem fineRow_by_dyadic (n : ℕ) (D X : Finset ℕ) (hD : D ⊆ Ioc 0 n)
    (g V : ℕ) (a : ℕ → ℕ) (lam : ℕ → ℕ → ℂ) (z : ℕ×ℕ) :
    fineRow D X g V a lam z=
      ∑ i ∈ indices n,fineRow (D.filter (fun d => d ∈ box i)) X g V a lam z := by
  exact sum_by_dyadic n D hD _

theorem source_by_dyadic_d (n g G j c P : ℕ) (Qidx D : Finset ℕ)
    (hD : D ⊆ Ioc 0 n) (E : ℕ → Finset ℕ) :
    source n g G j c P Qidx D E=
      ∑ i ∈ indices n,source n g G j c P Qidx (D.filter (fun d => d ∈ box i)) E := by
  unfold source
  simp only [fineRow_by_dyadic n D (cofactorBox n g G j c) hD,mul_sum]
  exact sum_comm

theorem source_by_dyadic_q (n g G j c P : ℕ) (Qidx D : Finset ℕ)
    (hQ : Qidx ⊆ Ioc 0 n) (E : ℕ → Finset ℕ) :
    source n g G j c P Qidx D E=
      ∑ i ∈ indices n,source n g G j c P (Qidx.filter (fun q => q ∈ box i)) D E := by
  simpa only [source,sum_product] using sum_by_dyadic n Qidx hQ
    (fun q => ∑ p ∈ Ico P (2*P),beta n g G j c q p*
      fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) (q,p))

theorem full_prime_source_by_dyadic (n g G j c : ℕ) (Qidx D : Finset ℕ)
    (E : ℕ → Finset ℕ) :
    (∑ q ∈ Qidx,(B33MovingBoundaryMass.tau g:ℂ)*(ArithmeticFunction.vonMangoldt q:ℂ)*
      (∑ p ∈ primeBox n q G j c,(ArithmeticFunction.vonMangoldt p:ℂ)*
        fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) (q,p)))=
      ∑ i ∈ indices n,source n g G j c (2^i) Qidx D E := by
  have hpBox (q : ℕ) : primeBox n q G j c ⊆ Ioc 0 n := by
    intro p hp
    have hs := B33FrozenGridReduction.large_specs (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.2⟩
  have hsum (q : ℕ) := sum_by_dyadic n (primeBox n q G j c) (hpBox q)
    (fun p => (ArithmeticFunction.vonMangoldt p:ℂ)*fineRow D (cofactorBox n g G j c)
      g (U n) (fun _ => n/g) (rowLam n g E) (q,p))
  simp only [hsum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [source_eq_original]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [box,mem_filter,mem_Ico]
  tauto

theorem commonFactors_subset (n : ℕ) (D : Finset ℕ) (hD : D ⊆ Ioc 0 n) :
    allCommonFactors D ⊆ Ioc 0 n := by
  intro s hs
  obtain ⟨de,hde,rfl⟩ := mem_image.mp hs
  have hd := mem_Ioc.mp (hD (mem_product.mp hde).1)
  have he := mem_Ioc.mp (hD (mem_product.mp hde).2)
  exact mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_right de.1 he.1,
    (Nat.le_of_dvd hd.1 (Nat.gcd_dvd_left de.1 de.2)).trans hd.2⟩

theorem original_slab_by_dyadic_s (n g : ℕ) (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ)
    (Sidx : ℕ → Finset ℕ) (hS : ∀ q ∈ Qidx,Sidx q ⊆ Ioc 0 n) (P : ℝ) (hP : 0 < P) :
    B33OriginalSourceSlab.originalSlab n g E D X Qidx Sidx P hP=
      ∑ i ∈ indices n,B33OriginalSourceSlab.originalSlab n g E D X Qidx
        (fun q => (Sidx q).filter (fun s => s ∈ box i)) P hP := by
  unfold B33OriginalSourceSlab.originalSlab
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  exact sum_by_dyadic n (Sidx q) (hS q hq) _

end
end B33OriginalDyadicSource

end

section

namespace B33DyadicCoarseTotal

open Finset Filter Real ArithmeticFunction B33OriginalDyadicSource B33OriginalRowGrouping
open B33FrozenRectangles B33FrozenGridReduction B33FrozenData B33CenteredMixed
open B33CoarsePowerBudget (qBudget tagMass q_mass)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def selectorCoarse (n : ℕ) (ε : ℕ → ℕ → ℂ) : ℂ :=
  (2:ℂ)*∑ ip ∈ indices n,∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,
    (vonMangoldt q:ℂ)*(moebius e:ℂ)*
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
        ε ip j*B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c (2^ip)

private theorem weighted_bound {K : ℝ} (hK : 0 < K) {n q e P : ℕ}
    (hn : 1 ≤ n) (hq : q ∈ smallPrimes n) (ε : ℕ → ℂ)
    (hε : ∀ j ∈ dyadicRange n,‖ε j‖ ≤ 1)
    (h : ∀ j c : ℕ,‖B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c P‖ ≤
      K*(L n)^4*qBudget n q*tagMass n e) :
    ‖(vonMangoldt q:ℂ)*(moebius e:ℂ)*∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
      ε j*B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c P‖ ≤
      36*K*(L n)^76*(qBudget n q*tagMass n e) := by
  obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
  have hqn : q ≤ n := hqs.trans (Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  have hqnR : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hΛ : ‖(vonMangoldt q:ℂ)‖ ≤ L n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast hqP.pos)
      hqnR).trans (by unfold L; linarith))
  have hμ : ‖(moebius e:ℂ)‖ ≤ 1 := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact B33Kernel.moebius_abs_le e
  let W := K*(L n)^4*qBudget n q*tagMass n e
  have hW : 0 ≤ W := by dsimp only [W]; unfold qBudget tagMass; positivity
  have hS : ‖∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
      ε j*B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c P‖ ≤
      ((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*W := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ dyadicRange n,∑ _c ∈ range (4*mesh n),W := by
        apply sum_le_sum
        intro j hj
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro c _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hε j hj) (norm_nonneg _)).trans
          (by simpa only [one_mul] using h j c)
      _ = _ := by rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (L n*1)*(((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*W) :=
      mul_le_mul (mul_le_mul hΛ hμ (norm_nonneg _) hL) hS (norm_nonneg _) (by positivity)
    _ ≤ (L n*1)*((3*L n)*(12*(L n)^70)*W) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hW
      exact mul_le_mul (B33LowConductorSum.dyadic_count hn) (B33LowConductorSum.mesh_count n)
        (by positivity) (by positivity)
    _ = _ := by dsimp only [W]; ring

theorem selector_coarse_power (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop,∀ ε : ℕ → ℕ → ℂ,
      (∀ ip ∈ indices n,∀ j ∈ dyadicRange n,‖ε ip j‖ ≤ 1) →
      ‖selectorCoarse n ε‖ ≤ C*(n:ℝ)^(507/512:ℝ)*(L n)^79 := by
  obtain ⟨K,hK,hw⟩ := B33DyadicCoarsePower.coarse_bound hGRH
  obtain ⟨D,hD,hDmass⟩ := B33CoarseTotientMass.reciprocal_totient_mass
  refine ⟨432*K*D,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hw hn
  intro ε hε
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let T := 36*K*(L n)^76
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  let Z := fun ip q e => (vonMangoldt q:ℂ)*(moebius e:ℂ)*
    ∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
      ε ip j*B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c (2^ip)
  have hFactor : (∑ q ∈ smallPrimes n,∑ e ∈ Ioc 0 (U n),T*(qBudget n q*tagMass n e))=
      T*((∑ q ∈ smallPrimes n,qBudget n q)*(∑ e ∈ Ioc 0 (U n),tagMass n e)) := by
    simp_rw [←mul_sum]
    rw [←sum_mul]
  have hRow (ip : ℕ) (hip : ip ∈ indices n) :
      ‖(2:ℂ)*∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,Z ip q e‖ ≤
      144*K*D*(n:ℝ)^(507/512:ℝ)*(L n)^78 := by
    have hSum : ‖∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,Z ip q e‖ ≤
        T*((∑ q ∈ smallPrimes n,qBudget n q)*(∑ e ∈ Ioc 0 (U n),tagMass n e)) := by
      apply (norm_sum_le _ _).trans
      rw [←hFactor]
      apply sum_le_sum
      intro q hq
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ e ∈ actualE n q,T*(qBudget n q*tagMass n e) := by
          apply sum_le_sum
          intro e he
          exact weighted_bound hK hn hq (ε ip) (hε ip hip)
            (fun j c => hw q e (mesh n) j c (2^ip) hq (actualE_subset n q he))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (actualE_subset n q)
          (fun e _ _ => by unfold tagMass qBudget; positivity)
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    calc
      _ ≤ 2*(T*((∑ q ∈ smallPrimes n,qBudget n q)*(∑ e ∈ Ioc 0 (U n),tagMass n e))) :=
        mul_le_mul_of_nonneg_left hSum (by norm_num)
      _ ≤ 2*(T*((2*(n:ℝ)^(253/256:ℝ)*L n)*(D*(n:ℝ)^(1/512:ℝ)*L n))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hT
        exact mul_le_mul (q_mass hn) (hDmass n hn)
          (sum_nonneg (fun e _ => by unfold tagMass; positivity)) (by positivity)
      _ = _ := by
        have heq : (n:ℝ)^(253/256:ℝ)*(n:ℝ)^(1/512:ℝ)=(n:ℝ)^(507/512:ℝ) := by
          rw [←Real.rpow_add hnR]
          norm_num
        dsimp only [T]
        linear_combination (144*K*D*(L n)^78)*heq
  unfold selectorCoarse
  rw [mul_sum]
  calc
    _ ≤ ∑ ip ∈ indices n,‖(2:ℂ)*∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,Z ip q e‖ := norm_sum_le _ _
    _ ≤ ∑ _ip ∈ indices n,144*K*D*(n:ℝ)^(507/512:ℝ)*(L n)^78 := sum_le_sum hRow
    _ = ((indices n).card:ℝ)*(144*K*D*(n:ℝ)^(507/512:ℝ)*(L n)^78) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3*L n)*(144*K*D*(n:ℝ)^(507/512:ℝ)*(L n)^78) :=
      mul_le_mul_of_nonneg_right (indices_card hn) (by positivity)
    _ = _ := by ring

end
end B33DyadicCoarseTotal

end

section

namespace B33OriginalZeroTarget

open Finset B33OriginalCornerPair B33ActualCornerData B33OriginalPairGrouping B33OriginalRowGrouping
open B33CoherentCommonKappa B33CoherentFirstZero B33ActualCornerZero B33ActualRowPhase
open B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

theorem sourceFamily_pair_slope (n g q s B T : ℕ) [NeZero (q*s)]
    (hg : 0 < g) (hs : 0 < s) (hq : q ∈ smallPrimes n)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (p : ℕ×ℕ) (hp : p ∈ activePairs n g q s E D) :
    let ht := (active_pair_rows E D hp).1
    let hqt := rowLam_q_coprime hg hq E (hE q) ht
    let hat := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E (hE q) ht
    let hqs := hqt.coprime_dvd_right (dvd_mul_right s p.1)
    let haqs := common_coprime_of_row hat (dvd_mul_right s p.1)
    let hsW := (dvd_mul_right s p.1).trans (row_d_ambient hg E (hE q) ht)
    (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s).slope=
      kappaRep leftRef rightRef hqs (n/g) haqs (ZMod.unitsMap hsW L) (ZMod.unitsMap hsW R) := by
  dsimp only
  rw [sourceFamily,dif_pos ⟨hq,hs,hbox⟩,sourceData,
    dif_pos (show (activeLabels n g q s E D 1).Nonempty from ⟨(p,1),mem_product.mpr ⟨hp,by simp⟩⟩)]
  rfl

def zeroSignal (n g q s B T : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (p : ℕ×ℕ) (u w : ℕ) : ℂ :=
  let base := sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R q s
  if (w:ZMod (q*s))=(base.slope:ZMod (q*s))*(u:ZMod (q*s)) then
    rowPhase (q*s) p.1 p.2 0 (base.leftTarget p.1) (base.rightTarget p.2) (u:ℤ) (w:ℤ) else 0

theorem zeroSignal_eq_period (n g q s B T : ℕ) (p : ℕ×ℕ)
    [NeZero (q*s)] [NeZero p.2] [NeZero ((q*s)*p.1)] [NeZero (((q*s)*p.1)*p.2)]
    [NeZero (q*(s*p.1))] [NeZero (q*(s*p.2))] [NeZero (U n).factorial]
    (hg : 0 < g) (hs : 0 < s) (hq : q ∈ smallPrimes n)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (hp : p ∈ activePairs n g q s E D)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) (u w : ℕ) :
    let ht := (active_pair_rows E D hp).1
    let hv := (active_pair_rows E D hp).2
    zeroSignal n g q s B T hg E hE D hD leftRef rightRef L R p u w=
      periodCorner (((q*s)*p.1)*p.2) leftRef rightRef
        (rowLam_q_coprime hg hq E (hE q) ht) (rowLam_q_coprime hg hq E (hE q) hv)
        (row_d_ambient hg E (hE q) ht) (row_d_ambient hg E (hE q) hv) (n/g) u w L R := by
  dsimp only
  have hr := active_pair_rows E D hp
  have hqt := rowLam_q_coprime hg hq E (hE q) hr.1
  have hqv := rowLam_q_coprime hg hq E (hE q) hr.2
  have htW := row_d_ambient hg E (hE q) hr.1
  have hvW := row_d_ambient hg E (hE q) hr.2
  have hat := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E (hE q) hr.1
  have hav := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E (hE q) hr.2
  have hqs := hqt.coprime_dvd_right (dvd_mul_right s p.1)
  have haqs := common_coprime_of_row hat (dvd_mul_right s p.1)
  have hsW := (dvd_mul_right s p.1).trans htW
  have hvalid := activeLabels_valid (H:=1) hg hs hq E (hE q) D hD (p,1) (mem_product.mpr ⟨hp,by simp⟩)
  have htarget := sourceFamily_pair_targets n g q s B T hg hs hq E hE D hD hbox leftRef rightRef L R p hp
  dsimp only [zeroSignal]
  rw [htarget.1,htarget.2,sourceTarget_on_row hg hq E (hE q) leftRef L hr.1,
    sourceTarget_on_row hg hq E (hE q) rightRef R hr.2,
    sourceFamily_pair_slope n g q s B T hg hs hq E hE D hD hbox leftRef rightRef L R p hp]
  exact (actual_corner_zero leftRef rightRef hqs hqt hqv hvalid.2.2 htW hvW hsW haqs hat hav u w L R).symm

end
end B33OriginalZeroTarget

end

section

namespace B33ZeroUnitFilter

open Finset
open scoped Classical
noncomputable section

theorem coprime_of_hit {m a p u : ℕ} (ha : a.Coprime m)
    (hh : (m : ℤ) ∣ (a : ℤ) - (p : ℤ) * (u : ℤ)) : u.Coprime m := by
  have he : (p : ZMod m) * (u : ZMod m) = (a : ZMod m) := by
    have h := (ZMod.intCast_eq_intCast_iff ((p : ℤ) * (u : ℤ)) (a : ℤ) m).2
      (Int.modEq_iff_dvd.mpr hh)
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have hp : IsUnit ((p : ZMod m) * (u : ZMod m)) :=
    he.symm ▸ (ZMod.isUnit_iff_coprime a m).2 ha
  exact (ZMod.isUnit_iff_coprime u m).1 (isUnit_of_mul_isUnit_right hp)

theorem fine_eq_zero_of_not_coprime {q d a p u : ℕ}
    (ha : a.Coprime (q*d)) (hu : ¬ u.Coprime (q*d)) :
    B33CoarseProjection.fine q d a p (u : ℤ) = 0 := by
  have hhit : ¬ ((q*d : ℕ) : ℤ) ∣ (a : ℤ) - (p : ℤ) * (u : ℤ) :=
    fun hh => hu (coprime_of_hit ha hh)
  have href : ¬ (u.Coprime d ∧ (q : ℤ) ∣ (a : ℤ) - (p : ℤ) * (u : ℤ)) := by
    rintro ⟨hd, hh⟩
    have hq := coprime_of_hit (ha.coprime_dvd_right (dvd_mul_right q d)) hh
    exact hu (hq.mul_right hd)
  simp only [B33CoarseProjection.fine, Int.natAbs_natCast,
    if_neg hhit, if_neg href, zero_div, sub_self]

theorem weighted_period_filter {q d e a M : ℕ} [NeZero M]
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e))
    (X Z : Finset ℕ) (α β : ℕ → ℂ) :
    (∑ u ∈ X, ∑ w ∈ Z, α u * star (β w) *
      (∑ p : (ZMod M)ˣ,
        B33CoarseProjection.fine q d a p.val.val (u : ℤ) *
          star (B33CoarseProjection.fine q e a p.val.val (w : ℤ)))) =
    ∑ u ∈ X.filter (fun u => u.Coprime (q*d)),
      ∑ w ∈ Z.filter (fun w => w.Coprime (q*e)), α u * star (β w) *
        (∑ p : (ZMod M)ˣ,
          B33CoarseProjection.fine q d a p.val.val (u : ℤ) *
            star (B33CoarseProjection.fine q e a p.val.val (w : ℤ))) := by
  simp only [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u.Coprime (q*d)
  · rw [if_pos hu]
    apply sum_congr rfl
    intro w _
    by_cases hw : w.Coprime (q*e)
    · rw [if_pos hw]
    · rw [if_neg hw]
      simp only [fine_eq_zero_of_not_coprime hae hw, star_zero, mul_zero, sum_const_zero]
  · rw [if_neg hu]
    apply sum_eq_zero
    intro w _
    simp only [fine_eq_zero_of_not_coprime had hu, zero_mul, sum_const_zero, mul_zero]

theorem complete_unfiltered_pair {q s t v a : ℕ}
    [NeZero q] [NeZero (s*t)] [NeZero (s*v)]
    [NeZero ((s*t).lcm (s*v))] [NeZero (q*((s*t).lcm (s*v)))]
    (hql : q.Coprime ((s*t).lcm (s*v)))
    (ha : a.Coprime (q*((s*t).lcm (s*v))))
    (hG : (s*t).gcd (s*v)=s) (l H g U : ℕ) :
    (∑ u ∈ Ioc l (l+H), ∑ w ∈ Ioc l (l+H),
      B33ShortZeroSlab.normalizedTrunc g U u *
        star (B33ShortZeroSlab.normalizedTrunc g U w) *
        (∑ p : (ZMod (q*((s*t).lcm (s*v))))ˣ,
          B33CoarseProjection.fine q (s*t) a p.val.val (u : ℤ) *
            star (B33CoarseProjection.fine q (s*v) a p.val.val (w : ℤ)))) =
      B33ShortZeroSlab.pair l H g U q s t v := by
  have had := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left (s*t) (s*v)))
  have hae := ha.coprime_dvd_right
    (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right (s*t) (s*v)))
  rw [weighted_period_filter had hae]
  exact B33ShortZeroComplete.complete_weighted_pair hql ha hG l H g U

end
end B33ZeroUnitFilter

end

section

namespace B33OriginalCofactorInterval

open Finset B33FineAtCommonRectangle B33MovingBoundaryGrid
open scoped Classical
noncomputable section

theorem cofactor_box_convex {n g H j k u v w : ℕ} (hg : 0 < g)
    (hu : u ∈ cofactorBox n g H j k) (hw : w ∈ cofactorBox n g H j k)
    (huv : u ≤ v) (hvw : v ≤ w) : v ∈ cofactorBox n g H j k := by
  have huB := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  have hwB := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hw).1).1
  have huL := (mem_filter.mp (mem_filter.mp hu).1).2
  have hwL := (mem_filter.mp (mem_filter.mp hw).1).2
  have huC := (mem_filter.mp hu).2
  have hwC := (mem_filter.mp hw).2
  have hu₀ : 0 < u := (Nat.zero_le _).trans_lt huB.1
  have hw₀ : 0 < w := hu₀.trans_le (huv.trans hvw)
  have hv₀ : 0 < v := hu₀.trans_le huv
  have hlogu := (Nat.log2_eq_iff (Nat.mul_pos hg hu₀).ne').1 huL
  have hlogw := (Nat.log2_eq_iff (Nat.mul_pos hg hw₀).ne').1 hwL
  have hvL : (g*v).log2=j := (Nat.log2_eq_iff (Nat.mul_pos hg hv₀).ne').2
    ⟨hlogu.1.trans (Nat.mul_le_mul_left g huv),
      (Nat.mul_le_mul_left g hvw).trans_lt hlogw.2⟩
  have hvC : cell (2^j) H (g*v)=k := by
    have hlo := Nat.div_le_div_right (c:=cellWidth (2^j) H) (Nat.mul_le_mul_left g huv)
    have hhi := Nat.div_le_div_right (c:=cellWidth (2^j) H) (Nat.mul_le_mul_left g hvw)
    dsimp only [cell] at huC hwC ⊢
    omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨huB.1.trans_le huv,hvw.trans hwB.2⟩,hvL⟩,hvC⟩

theorem positive_convex_eq_Ioc (S : Finset ℕ)
    (hpos : ∀ u ∈ S,0 < u)
    (hconv : ∀ u ∈ S,∀ w ∈ S,∀ v : ℕ,u ≤ v → v ≤ w → v ∈ S) :
    ∃ l Len : ℕ,S=Ioc l (l+Len) := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have haS : a ∈ S := S.min'_mem hne
    have hbS : b ∈ S := S.max'_mem hne
    have ha₀ := hpos a haS
    have hab : a ≤ b := S.min'_le b hbS
    have hlb : a-1 ≤ b := (Nat.sub_le a 1).trans hab
    refine ⟨a-1,b-(a-1),?_⟩
    rw [Nat.add_sub_of_le hlb]
    ext v
    rw [mem_Ioc]
    constructor
    · intro hv
      have hmin : a ≤ v := S.min'_le v hv
      have hmax : v ≤ b := S.le_max' v hv
      exact ⟨by omega,hmax⟩
    · intro hv
      exact hconv a haS b hbS v (by omega) hv.2
  · refine ⟨0,0,?_⟩
    simp only [not_nonempty_iff_eq_empty.mp hne,zero_add,Ioc_self]

theorem cofactor_box_interval (n g H j k : ℕ) (hg : 0 < g) :
    ∃ l Len : ℕ,cofactorBox n g H j k=Ioc l (l+Len) := by
  apply positive_convex_eq_Ioc
  · intro u hu
    exact (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
  · intro u hu w hw v huv hvw
    exact cofactor_box_convex hg hu hw huv hvw

end
end B33OriginalCofactorInterval

end

section

namespace B33UnfilteredFirstZero

open Finset B33CoherentFirstZero B33ReferenceAveraging B33CoherentCommonKappa
open B33OriginalCofactorInterval B33MobiusNormalization B33FineAtCommonRectangle
open scoped Classical
noncomputable section

theorem coherent_unfiltered_zero {q s t v W a : ℕ}
    [NeZero q] [NeZero (s*t)] [NeZero (s*v)] [NeZero W]
    [NeZero (q*(s*t))] [NeZero (q*(s*v))]
    [NeZero ((s*t).lcm (s*v))] [NeZero (q*((s*t).lcm (s*v)))]
    (hql : q.Coprime ((s*t).lcm (s*v)))
    (ha : a.Coprime (q*((s*t).lcm (s*v))))
    (htW : s*t∣W) (hvW : s*v∣W) (hG : (s*t).gcd (s*v)=s)
    (l Len g U : ℕ) (c : ℂ) :
    mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
      c*(∑ u ∈ Ioc l (l+Len),∑ w ∈ Ioc l (l+Len),
        shortWeight U g u*star (shortWeight U g w)*
          signedPeriod (q*((s*t).lcm (s*v)))
            (hql.coprime_dvd_right (Nat.dvd_lcm_left (s*t) (s*v)))
            (hql.coprime_dvd_right (Nat.dvd_lcm_right (s*t) (s*v))) htW hvW a u w L R)))=
      c*B33ShortZeroSlab.pair l Len g U q s t v := by
  have had := ha.coprime_dvd_right (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left (s*t) (s*v)))
  have hae := ha.coprime_dvd_right (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right (s*t) (s*v)))
  have hdM : s*t∣q*((s*t).lcm (s*v)) :=
    (Nat.dvd_lcm_left (s*t) (s*v)).trans (dvd_mul_left _ q)
  have heM : s*v∣q*((s*t).lcm (s*v)) :=
    (Nat.dvd_lcm_right (s*t) (s*v)).trans (dvd_mul_left _ q)
  simp only [mean_mul_left]
  rw [coherent_weighted_period _ _ _ htW hvW hdM heM had hae]
  simp only [←normalizedTrunc_eq_shortWeight]
  rw [B33ZeroUnitFilter.complete_unfiltered_pair hql ha hG]

theorem coherent_original_box_zero {q s t v W a : ℕ}
    [NeZero q] [NeZero (s*t)] [NeZero (s*v)] [NeZero W]
    [NeZero (q*(s*t))] [NeZero (q*(s*v))]
    [NeZero ((s*t).lcm (s*v))] [NeZero (q*((s*t).lcm (s*v)))]
    (hql : q.Coprime ((s*t).lcm (s*v)))
    (ha : a.Coprime (q*((s*t).lcm (s*v))))
    (htW : s*t∣W) (hvW : s*v∣W) (hG : (s*t).gcd (s*v)=s)
    (n g G j k U : ℕ) (hg : 0 < g) (c : ℂ) :
    ∃ l Len : ℕ,cofactorBox n g G j k=Ioc l (l+Len) ∧
      mean (fun L : (ZMod W)ˣ => mean (fun R : (ZMod W)ˣ =>
        c*(∑ u ∈ cofactorBox n g G j k,∑ w ∈ cofactorBox n g G j k,
          shortWeight U g u*star (shortWeight U g w)*
            signedPeriod (q*((s*t).lcm (s*v)))
              (hql.coprime_dvd_right (Nat.dvd_lcm_left (s*t) (s*v)))
              (hql.coprime_dvd_right (Nat.dvd_lcm_right (s*t) (s*v))) htW hvW a u w L R)))=
        c*B33ShortZeroSlab.pair l Len g U q s t v := by
  obtain ⟨l,Len,hBox⟩ := cofactor_box_interval n g G j k hg
  refine ⟨l,Len,hBox,?_⟩
  rw [hBox]
  exact coherent_unfiltered_zero hql ha htW hvW hG l Len g U c

end
end B33UnfilteredFirstZero

end

section

namespace B33OriginalZeroPair

open Finset B33OriginalZeroTarget B33OriginalCornerPair B33UnfilteredFirstZero
open B33ActualCornerData B33OriginalPairGrouping B33OriginalRowGrouping
open B33CoherentFirstZero B33CoherentCommonKappa B33ReferenceAveraging B33ActualCornerZero
open B33FrozenData B33CenteredMixed B33FineAtCommonRectangle B33MobiusNormalization
open B33WindowDilation B33PositivePrimeWindow
open scoped Classical
noncomputable section

private theorem periodCorner_congr {q d e W M N : ℕ} [NeZero M] [NeZero N]
    (h : M=N) (leftRef rightRef : Bool) (hqd : q.Coprime d) (hqe : q.Coprime e)
    (hdW : d∣W) (heW : e∣W) (a u w : ℕ) (L R : (ZMod W)ˣ) :
    periodCorner M leftRef rightRef hqd hqe hdW heW a u w L R=
      periodCorner N leftRef rightRef hqd hqe hdW heW a u w L R := by
  subst N
  rfl

def coefficient (q s : ℕ) (p : ℕ×ℕ) (P : ℝ) (hP : 0 < P) : ℂ :=
  B33ProgressionPoisson.frequency (window primeWindow P hP) ((((q*s)*p.1)*p.2:ℕ):ℝ) 0

def zeroPair (n g q s B T G j k : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (p : ℕ×ℕ) (P : ℝ) (hP : 0 < P) : ℂ :=
  coefficient q s p P hP*(∑ u ∈ cofactorBox n g G j k,∑ w ∈ cofactorBox n g G j k,
    shortWeight (U n) g u*star (shortWeight (U n) g w)*
      zeroSignal n g q s B T hg E hE D hD leftRef rightRef L R p u w)

set_option maxHeartbeats 800000 in

theorem coherent_original_zero_pair (n g q s B T G j k : ℕ) (hg : 0 < g) (hs : 0 < s)
    (hq : q ∈ smallPrimes n) (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d)
    (hbox : activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (p : ℕ×ℕ) (hp : p ∈ activePairs n g q s E D) (P : ℝ) (hP : 0 < P)
    (l Len : ℕ) (hX : cofactorBox n g G j k=Ioc l (l+Len)) :
      mean (fun L : (ZMod (U n).factorial)ˣ => mean (fun R : (ZMod (U n).factorial)ˣ =>
        zeroPair n g q s B T G j k hg E hE D hD false false L R p P hP-
          zeroPair n g q s B T G j k hg E hE D hD false true L R p P hP-
          zeroPair n g q s B T G j k hg E hE D hD true false L R p P hP+
          zeroPair n g q s B T G j k hg E hE D hD true true L R p P hP))=
        coefficient q s p P hP*B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2 := by
  have hr := active_pair_rows E D hp
  have hqt := rowLam_q_coprime hg hq E (hE q) hr.1
  have hqv := rowLam_q_coprime hg hq E (hE q) hr.2
  have htW := row_d_ambient hg E (hE q) hr.1
  have hvW := row_d_ambient hg E (hE q) hr.2
  have hat := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E (hE q) hr.1
  have hav := rowLam_target_coprime hg (B33FrozenGridReduction.small_specs hq).2.2.2 E (hE q) hr.2
  have hqP := (B33FrozenGridReduction.small_specs hq).1
  have hvalid := activeLabels_valid (H:=1) hg hs hq E (hE q) D hD (p,1) (mem_product.mpr ⟨hp,by simp⟩)
  have hG := reduced_pair_gcd D s p (mem_filter.mp hp).1
  have hql := coprime_lcm_of_rows hqt hqv
  have ha := target_coprime_period_of_rows hat hav
  letI : NeZero q := ⟨hqP.ne_zero⟩
  letI : NeZero (s*p.1) := ⟨(row_d_pos E (hE q) hr.1).ne'⟩
  letI : NeZero (s*p.2) := ⟨(row_d_pos E (hE q) hr.2).ne'⟩
  letI : NeZero (U n).factorial := ⟨Nat.factorial_ne_zero _⟩
  letI : NeZero ((s*p.1).lcm (s*p.2)) := ⟨(Nat.lcm_pos (row_d_pos E (hE q) hr.1) (row_d_pos E (hE q) hr.2)).ne'⟩
  letI : NeZero (q*((s*p.1).lcm (s*p.2))) := ⟨(Nat.mul_pos hqP.pos (Nat.lcm_pos (row_d_pos E (hE q) hr.1) (row_d_pos E (hE q) hr.2))).ne'⟩
  letI : NeZero (q*s) := ⟨(Nat.mul_pos hqP.pos hs).ne'⟩
  letI : NeZero p.2 := ⟨hvalid.2.1.ne'⟩
  letI : NeZero ((q*s)*p.1) := ⟨(Nat.mul_pos (Nat.mul_pos hqP.pos hs) hvalid.1).ne'⟩
  letI : NeZero (((q*s)*p.1)*p.2) := ⟨(Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hqP.pos hs) hvalid.1) hvalid.2.1).ne'⟩
  letI : NeZero (q*(s*p.1)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E (hE q) hr.1)).ne'⟩
  letI : NeZero (q*(s*p.2)) := ⟨(Nat.mul_pos hqP.pos (row_d_pos E (hE q) hr.2)).ne'⟩
  have hperiod := actual_period_is_lcm (q:=q) hs hG
  have hSignal (a b : Bool) (L R : (ZMod (U n).factorial)ˣ) (u w : ℕ) :
      zeroSignal n g q s B T hg E hE D hD a b L R p u w=
        periodCorner (q*((s*p.1).lcm (s*p.2))) a b hqt hqv htW hvW (n/g) u w L R := by
    exact (zeroSignal_eq_period n g q s B T p hg hs hq E hE D hD hbox hp a b L R u w).trans
      (periodCorner_congr hperiod.symm a b hqt hqv htW hvW (n/g) u w L R)
  have hSigned (L R : (ZMod (U n).factorial)ˣ) :
      zeroPair n g q s B T G j k hg E hE D hD false false L R p P hP-
        zeroPair n g q s B T G j k hg E hE D hD false true L R p P hP-
        zeroPair n g q s B T G j k hg E hE D hD true false L R p P hP+
        zeroPair n g q s B T G j k hg E hE D hD true true L R p P hP=
      coefficient q s p P hP*(∑ u ∈ cofactorBox n g G j k,∑ w ∈ cofactorBox n g G j k,
        shortWeight (U n) g u*star (shortWeight (U n) g w)*
          signedPeriod (q*((s*p.1).lcm (s*p.2))) hqt hqv htW hvW (n/g) u w L R) := by
    simp only [zeroPair,hSignal,signedPeriod,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  have hZero := coherent_unfiltered_zero hql ha htW hvW hG l Len g (U n) (coefficient q s p P hP)
  rw [←hX] at hZero
  simpa only [hSigned] using hZero

end
end B33OriginalZeroPair

end

section

namespace B33OriginalCornerDecomposition

open Finset B33OriginalSourceSlab B33ActualCornerData B33FrequencyIndependentRows
open B33FiniteCornerSource B33FiniteCornerKernel B33ActualFirstKernel B33ActualKernelBudget
open B33ActualTailBudget B33ActualTailN B33OriginalPairGrouping B33OriginalCofactorSupport
open B33ActualCorrOuter B33ActualKernelData B33CofactorCornerWindow
open B33FrozenData B33CenteredMixed B33WindowDilation B33PositivePrimeWindow B33FirstPoissonTail
open scoped Classical
noncomputable section

def zeroPart {B T : ℕ} (base : ∀ q s : ℕ,CorrData q s B T 1)
    (K : Finset Outer) (U V : Finset ℤ) (lam : Outer → (ℕ×ℕ) → ℂ)
    (α : ℤ → ℂ) (P : ℝ) (hP : 0 < P) : ℂ :=
  let J := fun k : Outer => rows (base k.1 k.2)
  let A := fun k : Outer => (base k.1 k.2).leftTarget
  let E := fun k : Outer => (base k.1 k.2).rightTarget
  let κ := fun k : Outer => (base k.1 k.2).slope
  ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*dualRow primeWindow P hP A E z 0

def tailPart {B T : ℕ} (base : ∀ q s : ℕ,CorrData q s B T 1)
    (K : Finset Outer) (U V : Finset ℤ) (lam : Outer → (ℕ×ℕ) → ℂ)
    (α : ℤ → ℂ) (P : ℝ) (hP : 0 < P) (H : ℕ) : ℂ :=
  let J := fun k : Outer => rows (base k.1 k.2)
  let A := fun k : Outer => (base k.1 k.2).leftTarget
  let E := fun k : Outer => (base k.1 k.2).rightTarget
  let κ := fun k : Outer => (base k.1 k.2).slope
  ∑ z ∈ labelSet K J U V κ,tailCoefficient lam α z*
    (∑' h : ℤ,tailTerm primeWindow P hP (firstPeriod modulus z) H (actualTailPhase modulus A E z) h)

theorem cornerSlab_decomposition (n g B T : ℕ) (hg : 0 < g) (hT : 0 < T)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQ : Qidx ⊆ smallPrimes n) (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s)
    (hbox : ∀ q ∈ Qidx,∀ s ∈ Sidx q,
      activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ)
    (P : ℝ) (hP : 0 < P) (X : Finset ℕ) (H : ℕ) :
    let base := sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R
    let data := fun q s => withCutoff (base q s) H
    let K := outerSet Qidx Sidx
    cornerSlab n g B T hg E hE D hD Qidx Sidx leftRef rightRef L R P hP X=
      zeroPart base K (intImage X) (intImage X) (pairLam n g E) (sourceAlpha n g) P hP+
      cornerKernel false primeWindow P hP data (pairLam n g E) Qidx Sidx
        (intImage X) (intImage X) (sourceAlpha n g)+
      cornerKernel true primeWindow P hP data (pairLam n g E) Qidx Sidx
        (intImage X) (intImage X) (sourceAlpha n g)+
      tailPart base K (intImage X) (intImage X) (pairLam n g E) (sourceAlpha n g) P hP H := by
  dsimp only
  let base := sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R
  let K := outerSet Qidx Sidx
  have hm (k : Outer) (hk : k ∈ K) : 0 < modulus k := by
    obtain ⟨hq,hsS⟩ := mem_outerSet.mp hk
    exact Nat.mul_pos (B33FrozenGridReduction.small_specs (hQ hq)).1.pos (hs k.1 hq k.2 hsS)
  have hrows (k : Outer) (hk : k ∈ K) : rows (base k.1 k.2)=activePairs n g k.1 k.2 E D := by
    obtain ⟨hq,hsS⟩ := mem_outerSet.mp hk
    exact source_rows n g B T hg E hE D hD leftRef rightRef L R k.1 k.2 (hQ hq)
      (hs k.1 hq k.2 hsS) (hbox k.1 hq k.2 hsS)
  have hfinite : cornerSlab n g B T hg E hE D hD Qidx Sidx leftRef rightRef L R P hP X=
      finiteSource P hP K (fun k => rows (base k.1 k.2)) (intImage X) (intImage X)
        (fun k => (base k.1 k.2).leftTarget) (fun k => (base k.1 k.2).rightTarget)
        (pairLam n g E) (sourceAlpha n g) := by
    rw [cornerSlab_eq_finiteSource]
    unfold finiteSource
    apply sum_congr rfl
    intro k hk
    dsimp only
    rw [hrows k hk]
  rw [hfinite]
  simpa only [zeroPart,tailPart,cornerKernel,withCutoff] using
    full_corner_decomposition hT base K hm (intImage X) (intImage X)
      (pairLam n g E) (sourceAlpha n g) P hP H

end
end B33OriginalCornerDecomposition

end

section

namespace B33OriginalZeroSlab

open Finset B33OriginalZeroPair B33OriginalZeroTarget B33OriginalCornerDecomposition
open B33ActualCornerData B33FrequencyIndependentRows B33FiniteCornerKernel B33ActualKernelData
open B33ActualFirstKernel B33ActualTailBudget B33ActualTailN B33OriginalPairGrouping
open B33OriginalCofactorSupport B33CofactorCornerWindow B33FrozenData B33CenteredMixed
open B33FineAtCommonRectangle B33CoherentFirstZero B33ReferenceAveraging
open scoped Classical
noncomputable section

theorem zeroPart_as_zeroPair (n g B T G j k : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQ : Qidx ⊆ smallPrimes n) (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s)
    (hbox : ∀ q ∈ Qidx,∀ s ∈ Sidx q,
      activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (leftRef rightRef : Bool) (L R : (ZMod (U n).factorial)ˣ) (P : ℝ) (hP : 0 < P) :
    zeroPart (sourceFamily n g B T 1 hg E hE D hD leftRef rightRef L R)
      (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
      (pairLam n g E) (sourceAlpha n g) P hP=
      ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,pairLam n g E (q,s) p*
        zeroPair n g q s B T G j k hg E hE D hD leftRef rightRef L R p P hP := by
  have hImage (S : Finset ℕ) (F : ℤ → ℂ) :
      ∑ u ∈ intImage S,F u=∑ u ∈ S,F (u:ℤ) := by
    unfold intImage
    rw [sum_image]
    intro a ha b hb hab
    change (a:ℤ)=(b:ℤ) at hab
    exact_mod_cast hab
  dsimp only [zeroPart]
  rw [label_sum_as_source,sum_outerSet]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro s hsS
  dsimp only
  rw [source_rows n g B T hg E hE D hD leftRef rightRef L R q s (hQ hq)
    (hs q hq s hsS) (hbox q hq s hsS)]
  apply sum_congr rfl
  intro p hp
  unfold zeroPair
  simp only [mul_sum]
  rw [hImage]
  simp_rw [hImage]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro w _
  dsimp +instances only [tailCoefficient,dualRow,firstPeriod,modulus,actualTailPhase,zeroSignal,coefficient]
  simp only [Int.cast_natCast,Nat.cast_mul,sourceAlpha_restore]
  split_ifs <;> ring

theorem coherent_zero_slab (n g B T G j k : ℕ) (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQ : Qidx ⊆ smallPrimes n) (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s)
    (hbox : ∀ q ∈ Qidx,∀ s ∈ Sidx q,
      activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (P : ℝ) (hP : 0 < P) (l Len : ℕ) (hX : cofactorBox n g G j k=Ioc l (l+Len)) :
    let part := fun a b L R => zeroPart (sourceFamily n g B T 1 hg E hE D hD a b L R)
      (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
      (pairLam n g E) (sourceAlpha n g) P hP
    mean (fun L : (ZMod (U n).factorial)ˣ => mean (fun R : (ZMod (U n).factorial)ˣ =>
      part false false L R-part false true L R-part true false L R+part true true L R))=
      ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
        pairLam n g E (q,s) p*coefficient q s p P hP*B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2 := by
  dsimp only
  have hSigned (L R : (ZMod (U n).factorial)ˣ) :
      zeroPart (sourceFamily n g B T 1 hg E hE D hD false false L R)
          (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
          (pairLam n g E) (sourceAlpha n g) P hP-
        zeroPart (sourceFamily n g B T 1 hg E hE D hD false true L R)
          (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
          (pairLam n g E) (sourceAlpha n g) P hP-
        zeroPart (sourceFamily n g B T 1 hg E hE D hD true false L R)
          (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
          (pairLam n g E) (sourceAlpha n g) P hP+
        zeroPart (sourceFamily n g B T 1 hg E hE D hD true true L R)
          (outerSet Qidx Sidx) (intImage (cofactorBox n g G j k)) (intImage (cofactorBox n g G j k))
          (pairLam n g E) (sourceAlpha n g) P hP=
      ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,pairLam n g E (q,s) p*
        (zeroPair n g q s B T G j k hg E hE D hD false false L R p P hP-
          zeroPair n g q s B T G j k hg E hE D hD false true L R p P hP-
          zeroPair n g q s B T G j k hg E hE D hD true false L R p P hP+
          zeroPair n g q s B T G j k hg E hE D hD true true L R p P hP) := by
    simp only [zeroPart_as_zeroPair n g B T G j k hg E hE D hD Qidx Sidx hQ hs hbox,
      mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  simp only [hSigned,mean_finset_sum,mean_mul_left]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro s hsS
  apply sum_congr rfl
  intro p hp
  rw [coherent_original_zero_pair n g q s B T G j k hg (hs q hq s hsS) (hQ hq) E hE D hD
    (hbox q hq s hsS) p hp P hP l Len hX]
  ring

end
end B33OriginalZeroSlab

end

section

namespace B33CoherentQuadraticBound

open Finset B33ReferenceAveraging B33CoherentFirstZero
open scoped Classical
noncomputable section

theorem norm_mean_le {G : Type*} [Fintype G] [Nonempty G] (f : G → ℂ)
    {B : ℝ} (hf : ∀ x,‖f x‖ ≤ B) : ‖mean f‖ ≤ B := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
  unfold mean
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G:ℝ)⁻¹*∑ x,‖f x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card G:ℝ)⁻¹*∑ _x : G,B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun x hx => hf x)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

theorem norm_mean_sq_le {G : Type*} [Fintype G] [Nonempty G] (f : G → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x,‖f x‖^2 ≤ B) : ‖mean f‖^2 ≤ B := by
  have hnorm (x : G) : ‖f x‖ ≤ Real.sqrt B := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    simpa only [Real.sq_sqrt hB] using hf x
  have hh := pow_le_pow_left₀ (norm_nonneg (mean f)) (norm_mean_le f hnorm) 2
  simpa only [Real.sq_sqrt hB] using hh

theorem signed_four_sq_le (a b c d : ℂ) :
    ‖a-b-c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have ha : ‖a-b‖^2 ≤ 2*‖a‖^2+2*‖b‖^2 := by
    simpa only [sub_eq_add_neg,norm_neg] using B33SignedFirstFrequencies.norm_add_sq_le a (-b)
  have hb : ‖d-c‖^2 ≤ 2*‖d‖^2+2*‖c‖^2 := by
    simpa only [sub_eq_add_neg,norm_neg] using B33SignedFirstFrequencies.norm_add_sq_le d (-c)
  have hc := B33SignedFirstFrequencies.norm_add_sq_le (a-b) (d-c)
  have he : a-b-c+d=(a-b)+(d-c) := by ring
  rw [he]
  linarith only [ha,hb,hc]

theorem signed_coherent_sq_le {G H : Type*}
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    (f : Bool → Bool → G → H → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a b L R,‖f a b L R‖^2 ≤ B) :
    ‖mean (fun L => mean (fun R =>
      f false false L R-f false true L R-f true false L R+f true true L R))‖^2 ≤ 16*B := by
  apply norm_mean_sq_le _ (by positivity)
  intro L
  apply norm_mean_sq_le _ (by positivity)
  intro R
  have hh := signed_four_sq_le (f false false L R) (f false true L R)
    (f true false L R) (f true true L R)
  linarith only [hh,hf false false L R,hf false true L R,hf true false L R,hf true true L R]

end
end B33CoherentQuadraticBound

end

section

namespace B33OriginalSlabSplit

open Finset B33ReferenceAveraging B33OriginalSourceSlab B33OriginalZeroSlab
open B33OriginalCornerDecomposition B33OriginalZeroPair B33ActualCornerData
open B33ActualKernelData B33ActualKernelBudget B33FrequencyIndependentRows B33ActualFirstKernel
open B33OriginalPairGrouping B33OriginalCofactorSupport B33CofactorCornerWindow
open B33FineAtCommonRectangle B33FrozenData
open scoped Classical
noncomputable section

def coherent {G H : Type*} [Fintype G] [Fintype H]
    (f : Bool → Bool → G → H → ℂ) : ℂ :=
  mean (fun L => mean (fun R =>
    f false false L R-f false true L R-f true false L R+f true true L R))

private theorem coherent_add {G H : Type*} [Fintype G] [Fintype H]
    (f z : Bool → Bool → G → H → ℂ) :
    coherent (fun a b L R => f a b L R+z a b L R)=coherent f+coherent z := by
  have he (L : G) (R : H) :
      (f false false L R+z false false L R)-(f false true L R+z false true L R)-
        (f true false L R+z true false L R)+(f true true L R+z true true L R)=
      (f false false L R-f false true L R-f true false L R+f true true L R)+
        (z false false L R-z false true L R-z true false L R+z true true L R) := by ring
  simp only [coherent,he,mean,sum_add_distrib,mul_add]

theorem coherent_mul {G H : Type*} [Fintype G] [Fintype H]
    (c : ℂ) (f : Bool → Bool → G → H → ℂ) :
    coherent (fun a b L R => c*f a b L R)=c*coherent f := by
  have he (L : G) (R : H) :
      c*f false false L R-c*f false true L R-c*f true false L R+c*f true true L R=
      c*(f false false L R-f false true L R-f true false L R+f true true L R) := by ring
  simp only [coherent,he,B33CoherentFirstZero.mean_mul_left]

theorem coherent_weighted_sq_le {G H : Type*}
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    (β : ℝ) (f : Bool → Bool → G → H → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ a b L R,β^4*‖f a b L R‖^2 ≤ B) : β^4*‖coherent f‖^2 ≤ 16*B := by
  have he (z : ℂ) : ‖((β^2:ℝ):ℂ)*z‖^2=β^4*‖z‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg β)]
    ring
  have hh := B33CoherentQuadraticBound.signed_coherent_sq_le
    (fun a b L R => ((β^2:ℝ):ℂ)*f a b L R) hB
    (fun a b L R => by rw [he]; exact hf a b L R)
  change ‖coherent (fun a b L R => ((β^2:ℝ):ℂ)*f a b L R)‖^2 ≤ 16*B at hh
  rwa [coherent_mul,he] at hh

theorem coherent_norm_le {G H : Type*}
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    (f : Bool → Bool → G → H → ℂ) {B : ℝ} (hf : ∀ a b L R,‖f a b L R‖ ≤ B) :
    ‖coherent f‖ ≤ 4*B := by
  apply B33CoherentQuadraticBound.norm_mean_le
  intro L
  apply B33CoherentQuadraticBound.norm_mean_le
  intro R
  have ha := norm_sub_le (f false false L R) (f false true L R)
  have hb := norm_sub_le (f false false L R-f false true L R) (f true false L R)
  have hc := norm_add_le (f false false L R-f false true L R-f true false L R) (f true true L R)
  linarith only [ha,hb,hc,hf false false L R,hf false true L R,hf true false L R,hf true true L R]

theorem original_slab_split (n g B T G j k : ℕ) (hg : 0 < g) (hT : 0 < T)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQ : Qidx ⊆ B33CenteredMixed.smallPrimes n) (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s)
    (hbox : ∀ q ∈ Qidx,∀ s ∈ Sidx q,
      activePairs n g q s E D ⊆ B33RamanujanZeroSum.boxPairs B T)
    (P : ℝ) (hP : 0 < P) (H l Len : ℕ) (hX : cofactorBox n g G j k=Ioc l (l+Len)) :
    let base := fun a b L R => sourceFamily n g B T 1 hg E hE D hD a b L R
    let K := outerSet Qidx Sidx
    let X := intImage (cofactorBox n g G j k)
    originalSlab n g E D (cofactorBox n g G j k) Qidx Sidx P hP=
      (∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
        pairLam n g E (q,s) p*coefficient q s p P hP*
          B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2)+
      coherent (fun a b L R =>
        cornerKernel false B33PositivePrimeWindow.primeWindow P hP
            (fun q s => withCutoff (base a b L R q s) H) (pairLam n g E)
            Qidx Sidx X X (sourceAlpha n g)+
          cornerKernel true B33PositivePrimeWindow.primeWindow P hP
            (fun q s => withCutoff (base a b L R q s) H) (pairLam n g E)
            Qidx Sidx X X (sourceAlpha n g))+
      coherent (fun a b L R =>
        tailPart (base a b L R) K X X (pairLam n g E) (sourceAlpha n g) P hP H) := by
  dsimp only
  let base := fun a b L R => sourceFamily n g B T 1 hg E hE D hD a b L R
  let K := outerSet Qidx Sidx
  let X := intImage (cofactorBox n g G j k)
  let Z := fun a b L R => zeroPart (base a b L R) K X X (pairLam n g E) (sourceAlpha n g) P hP
  let F := fun a b L R =>
    cornerKernel false B33PositivePrimeWindow.primeWindow P hP
        (fun q s => withCutoff (base a b L R q s) H) (pairLam n g E)
        Qidx Sidx X X (sourceAlpha n g)+
      cornerKernel true B33PositivePrimeWindow.primeWindow P hP
        (fun q s => withCutoff (base a b L R q s) H) (pairLam n g E)
        Qidx Sidx X X (sourceAlpha n g)
  let V := fun a b L R => tailPart (base a b L R) K X X (pairLam n g E) (sourceAlpha n g) P hP H
  have he (a b : Bool) (L R : (ZMod (U n).factorial)ˣ) :
      cornerSlab n g B T hg E hE D hD Qidx Sidx a b L R P hP (cofactorBox n g G j k)=
        (Z a b L R+F a b L R)+V a b L R := by
    have hh := cornerSlab_decomposition n g B T hg hT E hE D hD Qidx Sidx hQ hs hbox
      a b L R P hP (cofactorBox n g G j k) H
    dsimp only at hh
    change _=(Z a b L R+F a b L R)+V a b L R
    rw [hh]
    dsimp only [Z,F,V]
    ring
  have hz : coherent Z=
      ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
        pairLam n g E (q,s) p*coefficient q s p P hP*
          B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2 :=
    coherent_zero_slab n g B T G j k hg E hE D hD Qidx Sidx hQ hs hbox P hP l Len hX
  rw [←coherent_original_slab n g B T hg E hE D hD Qidx Sidx hQ hs hbox P hP
    (cofactorBox n g G j k)]
  change coherent (fun a b L R =>
      cornerSlab n g B T hg E hE D hD Qidx Sidx a b L R P hP (cofactorBox n g G j k))=_
  simp only [he,coherent_add,hz]
  simp only [F,V,base,K,X,coherent_add]

end
end B33OriginalSlabSplit

end

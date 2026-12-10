import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared20
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared21
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared22
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9

section

namespace B33OriginalNonzeroMeanN

open Finset Filter Real B33OriginalNonzeroN B33OriginalSlabSplit B33ActualFirstKernel B33ActualKernelBudget
open B33ActualCutoff B33OriginalPairGrouping B33OriginalCofactorSupport B33OriginalBoxGeometry
open B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

theorem original_nonzero_mean_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ) (hQ : 0 < Q) (hS : 0 < S) (hR : 0 < R),
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
        (D : Finset ℕ) (hDbox : D ⊆ Ico R (2*R)),
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),Qidx ⊆ smallPrimes n →
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (Y P Rbudget : ℝ) (hY : 1 ≤ Y) (hP : 0 < P),0 ≤ Rbudget →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (S:ℝ)*shortScale R S ≤ Rbudget → (Q:ℝ)*S ≤ Y →
      (n:ℝ)^(59/128-1/4096:ℝ) ≤ P → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      Rbudget ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^k) ≤ P*Y →
      let hg := (common_divisor_bounds hgd).1
      let hD : ∀ d ∈ D,0 < d := fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1
      let H := cutoff n Q S 8 (shortScale R S) P
      let X := intCofactorBox n g G j c
      let f := fun a b L Rref =>
        cornerKernel false B33PositivePrimeWindow.primeWindow P hP
            (originalData n g R S H hg E hE D hD a b L Rref)
            (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)+
          cornerKernel true B33PositivePrimeWindow.primeWindow P hP
            (originalData n g R S H hg E hE D hD a b L Rref)
            (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)
      ((B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*
        (Q:ℝ)*P*‖coherent f‖)^2 ≤ 96*(P*Y)^4/(S:ℝ)*(n:ℝ)^(-1/128:ℝ) := by
  filter_upwards [original_nonzero_N k] with n hkernel
  intro Q S R G j c hQ hS hR g hgd E hE D hDbox Qidx Sidx hQsmall hQidx hSidx
    Y P Rbudget hY hP hRbudget hscale hST hQS hPmin hQmax hRmax hprod
  dsimp only
  let hg := (common_divisor_bounds hgd).1
  let hD : ∀ d ∈ D,0 < d := fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1
  let H := cutoff n Q S 8 (shortScale R S) P
  let X := intCofactorBox n g G j c
  let β := B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2
  let f := fun a b L Rref =>
    cornerKernel false B33PositivePrimeWindow.primeWindow P hP
        (originalData n g R S H hg E hE D hD a b L Rref)
        (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)+
      cornerKernel true B33PositivePrimeWindow.primeWindow P hP
        (originalData n g R S H hg E hE D hD a b L Rref)
        (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)
  have hf (a b : Bool) (L Rref : (ZMod (U n).factorial)ˣ) :
      β^4*‖f a b L Rref‖^2 ≤ 6*P^2*Y^4/((Q:ℝ)^2*S)*(n:ℝ)^(-1/128:ℝ) :=
    (hkernel Q S R G j c hQ hS hR g hgd E hE D hDbox Qidx Sidx hQsmall hQidx hSidx
      Y P Rbudget hY hP hRbudget hscale hST hQS hPmin hQmax hRmax hprod a b L Rref).1
  have hh := coherent_weighted_sq_le β f (by positivity) hf
  have hQ₀ : (0:ℝ) < Q := by exact_mod_cast hQ
  have hS₀ : (0:ℝ) < S := by exact_mod_cast hS
  change (β^2*(Q:ℝ)*P*‖coherent f‖)^2 ≤ _
  calc
    _ = ((Q:ℝ)*P)^2*(β^4*‖coherent f‖^2) := by ring
    _ ≤ ((Q:ℝ)*P)^2*(16*(6*P^2*Y^4/((Q:ℝ)^2*S)*(n:ℝ)^(-1/128:ℝ))) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by field_simp <;> ring

end
end B33OriginalNonzeroMeanN

end

section

namespace B33OriginalTailN

open Finset Filter Real B33OriginalCornerDecomposition B33OriginalNonzeroN
open B33ActualCornerData B33ActualCorrOuter B33FrequencyIndependentRows B33OriginalPairGrouping
open B33ActualTailN B33ActualTailBudget B33ActualFirstKernel B33ActualKernelData
open B33ActualCutoff B33ActualOriginalBudget B33OriginalBoxGeometry B33OriginalCofactorSupport
open B33CofactorCornerWindow B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

theorem original_tail_N :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ),0 < Q → 0 < S →
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
        (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d),
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (Y P Rbudget : ℝ) (hP : 0 < P),1 ≤ Y → Y ≤ n → 1 ≤ P → 0 ≤ Rbudget →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (S:ℝ)*(shortScale R S) ≤ Rbudget → (Q:ℝ)*S ≤ Y →
      (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) → Rbudget ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) →
      ∀ (leftRef rightRef : Bool) (L Rref : (ZMod (U n).factorial)ˣ),
      let hg := (common_divisor_bounds hgd).1
      let base := sourceFamily n g 8 (shortScale R S) 1 hg E hE D hD leftRef rightRef L Rref
      let X := intImage (B33FineAtCommonRectangle.cofactorBox n g G j c)
      ‖tailPart base (outerSet Qidx Sidx) X X (pairLam n g E) (sourceAlpha n g) P hP
        (cutoff n Q S 8 (shortScale R S) P)‖ ≤ (n:ℝ)^(-8:ℝ) := by
  have hc := B33LogPower.eventually_log_le_rpow 0
    (s:=7/16) (c:=1/256) (by norm_num) (by norm_num)
  filter_upwards [actual_tail_N B33PositivePrimeWindow.primeWindow,hc,eventually_ge_atTop (2:ℕ)]
    with n hTail hconst hn
  intro Q S R G j c hQ hS g hgd E hE D hD Qidx Sidx hQidx hSidx
    Y P Rbudget hP hY hYN hP₁ hRbudget hscale hST hQS hQmax hRmax leftRef rightRef L Rref
  dsimp only
  let hg := (common_divisor_bounds hgd).1
  let T := shortScale R S
  let base := sourceFamily n g 8 T 1 hg E hE D hD leftRef rightRef L Rref
  let K := outerSet Qidx Sidx
  let X := intImage (B33FineAtCommonRectangle.cofactorBox n g G j c)
  let J := fun k : Outer => rows (base k.1 k.2)
  let A := fun k : Outer => (base k.1 k.2).leftTarget
  let B := fun k : Outer => (base k.1 k.2).rightTarget
  let κ := fun k : Outer => (base k.1 k.2).slope
  have hn₁ : 1 ≤ n := by omega
  have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hBsize : 4*(8:ℝ)^2 ≤ (n:ℝ)^(7/16:ℝ) := by
    simp only [pow_zero] at hconst
    linarith only [hconst]
  have hbox := (original_box_inputs (B:=8) (T:=T) hn₁ hS hg₁ hQmax hST hRmax hBsize).1
  have hX : X ⊆ B33PhysicalFiberCount.physicalBox Y :=
    cofactor_box_subset (zero_lt_one.trans_le hY) X
      (int_cofactor_container hg (zero_le_one.trans hY) hscale)
  have hJ : ∀ k ∈ K,J k ⊆ B33RamanujanZeroSum.boxPairs 8 T := by
    intro k hk p hp
    have hj := (base k.1 k.2).support ((B33FrequencyIndependentRows.mem_rows _ p).1 hp)
    exact (mem_product.mp hj).1
  have hSub := B33FiniteCornerKernel.labelSet_subset (U:=X) (V:=X) (κ:=κ) hJ
  have hLam : ∀ z ∈ B33FiniteCornerKernel.labelSet K J X X κ,‖pairLam n g E z.1.1 z.2‖ ≤ 1 :=
    fun z hz => pairLam_norm_le n g E z.1.1 z.2
  have hb := hTail Q S 8 T hQ hS (by decide) (shortScale_pos R S) hbox
    Y P hP hY hYN hP₁ hQS Qidx Sidx hQidx hSidx X X κ A B
    (pairLam n g E) (sourceAlpha n g) (B33FiniteCornerKernel.labelSet K J X X κ)
    hX hX hSub hLam (sourceAlpha_cap hn₁ hg) (sourceAlpha_cap hn₁ hg)
  exact hb

end
end B33OriginalTailN

end

section

namespace B33OriginalTailMeanN

open Finset Filter Real B33OriginalTailN B33OriginalSlabSplit B33ActualSourceLoss
open B33ActualCornerData B33ActualKernelData B33OriginalCornerDecomposition
open B33ActualCutoff B33OriginalPairGrouping B33OriginalCofactorSupport B33OriginalBoxGeometry
open B33UniformDivisorCap B33CofactorCornerWindow B33FineAtCommonRectangle B33FrozenData
open scoped Classical
noncomputable section

theorem original_tail_mean_N :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ),0 < Q → 0 < S →
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
        (D : Finset ℕ) (hD : ∀ d ∈ D,0 < d),
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (Y P Rbudget : ℝ) (hP : 0 < P),1 ≤ Y → Y ≤ n → 1 ≤ P → P ≤ n → 0 ≤ Rbudget →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (S:ℝ)*shortScale R S ≤ Rbudget → (Q:ℝ)*S ≤ Y →
      (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) → Rbudget ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) →
      let hg := (common_divisor_bounds hgd).1
      let base := fun a b L Rref => sourceFamily n g 8 (shortScale R S) 1 hg E hE D hD a b L Rref
      let X := intImage (cofactorBox n g G j c)
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖coherent (fun a b L Rref => tailPart (base a b L Rref) (outerSet Qidx Sidx) X X
          (pairLam n g E) (sourceAlpha n g) P hP (cutoff n Q S 8 (shortScale R S) P))‖ ≤
        (n:ℝ)^(-4:ℝ) := by
  filter_upwards [original_tail_N,
    eventually_cap_log_power 2 4 (C:=4) (s:=1) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with n hTail hcap hn
  intro Q S R G j c hQ hS g hgd E hE D hD Qidx Sidx hQidx hSidx
    Y P Rbudget hP hY hYN hP₁ hPN hRbudget hscale hST hQS hQmax hRmax
  dsimp only
  let hg := (common_divisor_bounds hgd).1
  let base := fun a b L Rref => sourceFamily n g 8 (shortScale R S) 1 hg E hE D hD a b L Rref
  let X := intImage (cofactorBox n g G j c)
  let f := fun a b L Rref => tailPart (base a b L Rref) (outerSet Qidx Sidx) X X
    (pairLam n g E) (sourceAlpha n g) P hP (cutoff n Q S 8 (shortScale R S) P)
  have hf (a b : Bool) (L Rref : (ZMod (U n).factorial)ˣ) : ‖f a b L Rref‖ ≤ (n:ℝ)^(-8:ℝ) :=
    hTail Q S R G j c hQ hS g hgd E hE D hD Qidx Sidx hQidx hSidx
      Y P Rbudget hP hY hYN hP₁ hRbudget hscale hST hQS hQmax hRmax a b L Rref
  have hm := coherent_norm_le f hf
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 0 ≤ B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  have hτ : B33MovingBoundaryMass.tau g ≤ (divisorCap n:ℝ) := by
    unfold B33MovingBoundaryMass.tau
    exact_mod_cast divisor_le_cap hg (common_divisor_bounds hgd).2
  have hτ₀ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hLoss : 4*(B33MovingBoundaryMass.tau g)^2*(B33RHKernelMain.L n)^4 ≤ (n:ℝ) := calc
    _ ≤ 4*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^4 := by gcongr
    _ ≤ _ := by simpa only [Real.rpow_one] using hcap
  have hQN : (Q:ℝ) ≤ n := hQmax.trans (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  change (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*‖coherent f‖ ≤ _
  calc
    _ ≤ (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        (4*(n:ℝ)^(-8:ℝ)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (4*(B33MovingBoundaryMass.tau g)^2*(B33RHKernelMain.L n)^4)*
        ((Q:ℝ)*P)*(n:ℝ)^(-8:ℝ) := by ring
    _ ≤ (n:ℝ)*((n:ℝ)*n)*(n:ℝ)^(-8:ℝ) := by gcongr
    _ = (n:ℝ)^3*(n:ℝ)^(-8:ℝ) := by ring
    _ = (n:ℝ)^(-5:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_add hn₀]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)

end
end B33OriginalTailMeanN

end

section

namespace B33OriginalZeroCoefficient

open Finset B33OriginalZeroPair B33OriginalPairGrouping B33ActualCornerZero
open B33WindowDilation B33PositivePrimeWindow
open scoped Classical FourierTransform
noncomputable section

theorem coefficient_norm {q s t v : ℕ} (hq : 0 < q) (hs : 0 < s)
    (ht : 0 < t) (hv : 0 < v) (hG : (s*t).gcd (s*v)=s)
    (P : ℝ) (hP : 0 < P) :
    ‖coefficient q s (t,v) P hP‖=
      ‖(𝓕 primeWindow) 0‖*(P/((q:ℝ)*((s*t).lcm (s*v):ℕ))) := by
  have hM : (0:ℝ) < ((((q*s)*t)*v:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq hs) ht) hv
  have hperiod := actual_period_is_lcm (q:=q) hs hG
  have hden : ((((q*s)*t)*v:ℕ):ℝ)=(q:ℝ)*((s*t).lcm (s*v):ℕ) := by
    rw [←hperiod,Nat.cast_mul]
  calc
    _ = (P/((((q*s)*t)*v:ℕ):ℝ))*‖(𝓕 primeWindow) 0‖ := by
      rw [coefficient,frequency_window]
      simp only [Int.cast_zero,mul_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos hP hM)]
    _ = _ := by rw [hden]; ring

theorem weighted_coefficient_norm {n g q s t v : ℕ} (E : ℕ → Finset ℕ)
    (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (hG : (s*t).gcd (s*v)=s) (P : ℝ) (hP : 0 < P) :
    ‖pairLam n g E (q,s) (t,v)*coefficient q s (t,v) P hP‖ ≤
      ‖(𝓕 primeWindow) 0‖*(P/((q:ℝ)*((s*t).lcm (s*v):ℕ))) := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (pairLam_norm_le n g E (q,s) (t,v)) (norm_nonneg _)).trans_eq
    (by rw [one_mul,coefficient_norm hq hs ht hv hG P hP])

end
end B33OriginalZeroCoefficient

end

section

namespace B33OriginalZeroSupport

open Finset B33OriginalZeroSlab B33OriginalZeroPair B33OriginalZeroCoefficient
open B33OriginalPairGrouping B33OriginalRowGrouping B33OriginalCornerPair B33ActualCornerData
open B33FrozenData
open scoped Classical
noncomputable section

def commonBox (n S : ℕ) : Finset ℕ := (Ico S (2*S)).filter (fun s => s ≤ U n)
def factorBox (R S : ℕ) : Finset ℕ := Icc 1 (2*R/S)

theorem active_factor_box {n g q s R S : ℕ} (hR : 0 < R) (hS : 0 < S)
    (E : ℕ → Finset ℕ) (D : Finset ℕ) (hD : D ⊆ Ico R (2*R))
    (hs : s ∈ Ico S (2*S)) :
    activePairs n g q s E D ⊆ factorBox R S ×ˢ factorBox R S := by
  intro p hp
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2
  have hd := mem_Ico.mp (hD hr.1)
  have he := mem_Ico.mp (hD hr.2.1)
  have hsS := (mem_Ico.mp hs).1
  have hleft (t : ℕ) (ht : R ≤ s*t) : 0 < t := by
    by_contra hn
    have hz : t=0 := by omega
    rw [hz,mul_zero] at ht
    omega
  have hright (t : ℕ) (ht : s*t < 2*R) : t ≤ 2*R/S := by
    apply (Nat.le_div_iff_mul_le hS).2
    have hh := Nat.mul_le_mul_right t hsS
    nlinarith only [hh,ht]
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hleft _ hd.1,hright _ hd.2⟩,
    mem_Icc.mpr ⟨hleft _ he.1,hright _ he.2⟩⟩

theorem active_common_box {n g q s S : ℕ} (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n)) (D : Finset ℕ)
    (hs : s ∈ Ico S (2*S)) {p : ℕ×ℕ} (hp : p ∈ activePairs n g q s E D) :
    s ∈ commonBox n S := by
  have ht := (active_pair_rows E D hp).1
  have hst := row_d_pos E hE ht
  have ht₀ : 0 < p.1 := by
    by_contra hn
    have hz : p.1=0 := by omega
    rw [hz,mul_zero] at hst
    omega
  exact mem_filter.mpr ⟨hs,(Nat.le_mul_of_pos_right s ht₀).trans (row_d_le_U hg E hE ht)⟩

def zeroWeight (n g : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (P : ℝ) (hP : 0 < P) (q s t v : ℕ) : ℂ :=
  if s ∈ Sidx q ∧ (t,v) ∈ activePairs n g q s E D then
    pairLam n g E (q,s) (t,v)*coefficient q s (t,v) P hP else 0

private theorem sum_supported (A B : Finset (ℕ×ℕ)) (hAB : A ⊆ B) (f : (ℕ×ℕ) → ℂ) :
    (∑ p ∈ B,if p ∈ A then f p else 0)=∑ p ∈ A,f p := by
  rw [←sum_filter]
  have hset : B.filter (fun p => p ∈ A)=A := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hAB h,h⟩⟩
  rw [hset]

theorem extend_zero_source {n g R S : ℕ} (hg : 0 < g) (hR : 0 < R) (hS : 0 < S)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : D ⊆ Ico R (2*R)) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) (P : ℝ) (hP : 0 < P) (l Len : ℕ) :
    (∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
      pairLam n g E (q,s) p*coefficient q s p P hP*B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2)=
    ∑ q ∈ Qidx,∑ s ∈ commonBox n S,∑ t ∈ factorBox R S,∑ v ∈ factorBox R S,
      zeroWeight n g E D Sidx P hP q s t v*B33ShortZeroSlab.pair l Len g (U n) q s t v := by
  apply sum_congr rfl
  intro q hq
  let F (s : ℕ) := ∑ p ∈ activePairs n g q s E D,
    pairLam n g E (q,s) p*coefficient q s p P hP*B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2
  have hInner (s : ℕ) (hs : s ∈ commonBox n S) :
      (∑ t ∈ factorBox R S,∑ v ∈ factorBox R S,
        zeroWeight n g E D Sidx P hP q s t v*B33ShortZeroSlab.pair l Len g (U n) q s t v)=
        if s ∈ Sidx q then F s else 0 := by
    by_cases hsin : s ∈ Sidx q
    · simp only [zeroWeight,hsin,true_and,ite_mul,zero_mul,ite_true]
      simpa only [sum_product,F] using sum_supported
        (activePairs n g q s E D) (factorBox R S ×ˢ factorBox R S)
        (active_factor_box hR hS E D hD (mem_filter.mp hs).1)
        (fun p => pairLam n g E (q,s) p*coefficient q s p P hP*
          B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2)
    · simp only [zeroWeight,hsin,false_and,ite_false,zero_mul,sum_const_zero]
  have hSwap : (∑ s ∈ commonBox n S,if s ∈ Sidx q then F s else 0)=
      ∑ s ∈ Sidx q,if s ∈ commonBox n S then F s else 0 := by
    rw [←sum_filter,←sum_filter]
    apply congrArg (fun A : Finset ℕ => ∑ s ∈ A,F s)
    ext s
    simp only [mem_filter]
    tauto
  symm
  calc
    _ = ∑ s ∈ commonBox n S,if s ∈ Sidx q then F s else 0 := sum_congr rfl hInner
    _ = _ := hSwap
    _ = ∑ s ∈ Sidx q,F s := by
      apply sum_congr rfl
      intro s hs
      by_cases hsB : s ∈ commonBox n S
      · rw [if_pos hsB]
      · rw [if_neg hsB]
        symm
        apply sum_eq_zero
        intro p hp
        exact False.elim (hsB (active_common_box hg E (hE q) D (hSidx q hq hs) hp))

end
end B33OriginalZeroSupport

end

section

namespace B33OriginalZeroEstimate

open Finset Real B33OriginalZeroSupport B33OriginalZeroCoefficient B33OriginalZeroPair
open B33OriginalPairGrouping B33OriginalRowGrouping B33ShortZeroWeighted B33UniformDivisorCap
open B33FrozenData B33CenteredMixed B33PositivePrimeWindow
open scoped Classical FourierTransform
noncomputable section

private theorem harmonic_le_L {n M : ℕ} (hn : 1 ≤ n) (hMn : M ≤ n) :
    (harmonic M:ℝ) ≤ B33RHKernelMain.L n := by
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hmax : max 1 M ≤ n := max_le hn hMn
  calc
    _ ≤ (harmonic (max 1 M):ℝ) := B33DivisorMoment.real_harmonic_mono (le_max_right _ _)
    _ ≤ 1+Real.log (max 1 M:ℕ) := harmonic_le_one_add_log _
    _ ≤ _ := by
      unfold B33RHKernelMain.L
      exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmax))

theorem original_zero_estimate {n g Q R S : ℕ} (hn : 1 ≤ n) (hg : 0 < g)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D : Finset ℕ) (hD : D ⊆ Ico R (2*R)) (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hQsmall : Qidx ⊆ smallPrimes n) (hQidx : Qidx ⊆ Ico Q (2*Q))
    (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (hCn : 4*Q*S ≤ n) (hRn : 2*R ≤ n)
    (l Len : ℕ) (P Y : ℝ) (hP : 0 < P) (hLen : (Len:ℝ) ≤ Y) (hShort : (U n:ℝ)^2 ≤ Y) :
    ‖∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
      pairLam n g E (q,s) p*coefficient q s p P hP*B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2‖ ≤
      56*‖(𝓕 primeWindow) 0‖*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*
        (P*Y)/((Q:ℝ)*S)*(((4*Q*S:ℕ):ℝ)+(U n:ℝ)^2) := by
  have hUle : U n ≤ n := by
    unfold U
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  have hL : 1 ≤ B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  have hTcard : ((factorBox R S).card:ℝ) ≤ 2*(R:ℝ)/(S:ℝ) := by
    have hc : (factorBox R S).card=2*R/S := by simp [factorBox,Nat.card_Icc]
    rw [hc]
    have hh := (Nat.cast_div_le (α:=ℝ) (m:=2*R) (n:=S))
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
  have hF (t : ℕ) (ht : t ∈ factorBox R S) : (t.divisors.card:ℝ) ≤ (divisorCap n:ℝ) := by
    have hb := mem_Icc.mp ht
    have htn : t ≤ n := hb.2.trans ((Nat.div_le_self _ _).trans hRn)
    exact_mod_cast divisor_le_cap hb.1 htn
  have hC (q : ℕ) (hq : q ∈ Qidx) (s : ℕ) (hs : s ∈ commonBox n S) : q*s ≤ 4*Q*S := calc
    _ ≤ (2*Q)*(2*S) := Nat.mul_le_mul (mem_Ico.mp (hQidx hq)).2.le
      (mem_Ico.mp (mem_filter.mp hs).1).2.le
    _ = _ := by ring
  have hw (q : ℕ) (hq : q ∈ Qidx) (s : ℕ) (hs : s ∈ commonBox n S)
      (t : ℕ) (ht : t ∈ factorBox R S) (v : ℕ) (hv : v ∈ factorBox R S) :
      zeroWeight n g E D Sidx P hP q s t v=0 ∨
        ((R:ℝ) ≤ (s*t:ℕ) ∧ (R:ℝ) ≤ (s*v:ℕ) ∧ (s*t).gcd (s*v)=s ∧
          ‖zeroWeight n g E D Sidx P hP q s t v‖ ≤
            ‖(𝓕 primeWindow) 0‖*(P/((q:ℝ)*((s*t).lcm (s*v):ℕ)))) := by
    by_cases ha : s ∈ Sidx q ∧ (t,v) ∈ activePairs n g q s E D
    · rw [zeroWeight,if_pos ha]
      right
      have hr := (mem_filter.mp (mem_filter.mp ha.2).1).2
      have hG := reduced_pair_gcd D s (t,v) (mem_filter.mp ha.2).1
      refine ⟨by exact_mod_cast (mem_Ico.mp (hD hr.1)).1,
        by exact_mod_cast (mem_Ico.mp (hD hr.2.1)).1,hG,?_⟩
      exact weighted_coefficient_norm E (B33FrozenGridReduction.small_specs (hQsmall hq)).1.pos
        (hS.trans_le (mem_Ico.mp (mem_filter.mp hs).1).1)
        (mem_Icc.mp ht).1 (mem_Icc.mp hv).1 hG P hP
    · exact Or.inl (if_neg ha)
  rw [extend_zero_source hg hR hS E hE D hD Qidx Sidx hSidx P hP l Len]
  exact weighted_bound Qidx (commonBox n S) (factorBox R S) (U n) (4*Q*S) l Len g (U n)
    hg (fun q hq => ⟨(B33FrozenGridReduction.small_specs (hQsmall hq)).1,
      (B33FrozenGridReduction.small_specs (hQsmall hq)).2.1⟩)
    (fun s hs => ⟨hS.trans_le (mem_Ico.mp (mem_filter.mp hs).1).1,(mem_filter.mp hs).2⟩)
    hC (fun t ht => (mem_Icc.mp ht).1)
    hP.le (by exact_mod_cast hQ) (by exact_mod_cast hR) (by exact_mod_cast hS) (norm_nonneg _)
    hLen hShort hL (harmonic_le_L hn hCn) (harmonic_le_L hn hUle)
    (fun q hq => by exact_mod_cast (mem_Ico.mp (hQidx hq)).1)
    (fun s hs => by exact_mod_cast (mem_Ico.mp (mem_filter.mp hs).1).2.le)
    hTcard hF (zeroWeight n g E D Sidx P hP) hw

end
end B33OriginalZeroEstimate

end

section

namespace B33OriginalZeroBudget

open Filter Real B33OriginalScaleBudget B33ActualSourceLoss B33UniformDivisorCap
noncomputable section

theorem zero_N_power {N P Y Q S g U C : ℝ}
    (hN : 1 < N) (hP : 0 ≤ P) (hY : 0 ≤ Y) (hQ : 0 < Q) (hS : 1 ≤ S)
    (hg : 1 ≤ g) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hprod : P*Y ≤ C*N/g)
    (hPmax : P ≤ N^(9/16-1/256+1/4096:ℝ))
    (hQmax : Q ≤ N^(7/16:ℝ)) (hUmax : U ≤ N^(1/16:ℝ)) :
    Q*P*(P*Y)*(1+U^2/(Q*S)) ≤ 2*C*N^(2-1/512:ℝ)/g := by
  have hn : 0 < N := zero_lt_one.trans hN
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hs₀ : 0 < S := zero_lt_one.trans_le hS
  have hA : N*P*Q ≤ N^(2-1/512:ℝ) := calc
    _ ≤ N*N^(9/16-1/256+1/4096:ℝ)*N^(7/16:ℝ) := by gcongr
    _ ≤ _ := by
      nth_rw 1 [←Real.rpow_one N]
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  have hB : N*P*U^2/S ≤ N^(2-1/512:ℝ) := calc
    _ ≤ N*P*U^2 := div_le_self (by positivity) hS
    _ ≤ N*N^(9/16-1/256+1/4096:ℝ)*(N^(1/16:ℝ))^2 := by gcongr
    _ ≤ _ := by
      nth_rw 1 [←Real.rpow_one N]
      rw [←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  calc
    _ ≤ C*(N*P*Q/g+N*P*U^2/(g*S)) :=
      zero_cauchy hn.le hP hY hQ hs₀ hg₀ hU hC hprod
    _ = C*(N*P*Q/g+(N*P*U^2/S)/g) := by field_simp <;> ring
    _ ≤ C*(N^(2-1/512:ℝ)/g+N^(2-1/512:ℝ)/g) := by gcongr
    _ = _ := by ring

theorem normalized_zero_budget {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (g : ℕ),0 < g → g ≤ n →
      ∀ P Y Q S U Cprod : ℝ,0 ≤ P → 0 ≤ Y → 0 < Q → 1 ≤ S → 0 ≤ U → 0 ≤ Cprod →
      P*Y ≤ Cprod*(n:ℝ)/(g:ℝ) →
      P ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) → Q ≤ (n:ℝ)^(7/16:ℝ) → U ≤ (n:ℝ)^(1/16:ℝ) →
      (C*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^k)*
        (Q*P*(P*Y)*(1+U^2/(Q*S))) ≤
        2*Cprod*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
  filter_upwards [eventually_cap_log_power 4 k (C:=C) (s:=1/1024) (by norm_num) hC,
    eventually_ge_atTop (2:ℕ)] with n hcap hn
  intro g hg hgN P Y Q S U Cprod hP hY hQ hS hU hCprod hprod hPmax hQmax hUmax
  have hN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hN
  have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hτ : B33MovingBoundaryMass.tau g ≤ (divisorCap n:ℝ) := by
    unfold B33MovingBoundaryMass.tau
    exact_mod_cast divisor_le_cap hg hgN
  have hτ₀ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hL : 0 ≤ B33RHKernelMain.L n := by unfold B33RHKernelMain.L; linarith [Real.log_natCast_nonneg n]
  have hLoss : C*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^k ≤
      (n:ℝ)^(1/1024:ℝ) := calc
    _ ≤ C*(divisorCap n:ℝ)^2*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^k := by gcongr
    _ = C*(divisorCap n:ℝ)^4*(B33RHKernelMain.L n)^k := by ring
    _ ≤ _ := hcap
  calc
    _ ≤ (n:ℝ)^(1/1024:ℝ)*(2*Cprod*(n:ℝ)^(2-1/512:ℝ)/(g:ℝ)) :=
      mul_le_mul hLoss (zero_N_power hN hP hY hQ hS hg₁ hU hCprod hprod hPmax hQmax hUmax)
        (by positivity) (by positivity)
    _ = 2*Cprod*((n:ℝ)^(1/1024:ℝ)*(n:ℝ)^(2-1/512:ℝ))/(g:ℝ) := by ring
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num

end
end B33OriginalZeroBudget

end

section

namespace B33OriginalZeroN

open Finset Filter Real B33OriginalZeroEstimate B33OriginalZeroBudget
open B33OriginalPairGrouping B33OriginalZeroCoefficient B33OriginalZeroPair B33UniformDivisorCap
open B33FrozenData B33PositivePrimeWindow B33CenteredMixed
open scoped Classical FourierTransform
noncomputable section

theorem original_zero_first_cauchy_N :
    ∀ᶠ n : ℕ in atTop,∀ (g Q R S : ℕ),0 < g → g ≤ n →
      0 < Q → 0 < R → 0 < S →
      ∀ (E : ℕ → Finset ℕ),(∀ q,E q ⊆ Ioc 0 (U n)) →
      ∀ (D : Finset ℕ),D ⊆ Ico R (2*R) →
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),
      Qidx ⊆ smallPrimes n → Qidx ⊆ Ico Q (2*Q) →
      (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      4*Q*S ≤ n → 2*R ≤ n →
      ∀ (l Len : ℕ) (P Y Cprod : ℝ) (hP : 0 < P),
      0 ≤ Y → (Len:ℝ) ≤ 4*Y → (U n:ℝ)^2 ≤ Y → 0 ≤ Cprod →
      P*Y ≤ Cprod*(n:ℝ)/(g:ℝ) →
      P ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
          pairLam n g E (q,s) p*coefficient q s p P hP*
            B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2‖ ≤
        2*Cprod*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
  let A : ℝ := ‖(𝓕 primeWindow) 0‖
  let C : ℝ := 896*(A+1)
  have hA : 0 ≤ A := norm_nonneg _
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [normalized_zero_budget hC 20,eventually_ge_atTop (2:ℕ)] with n hbudget hn
  intro g Q R S hg hgN hQ hR hS E hE D hD Qidx Sidx hQsmall hQidx hSidx hCn hRn
    l Len P Y Cprod hP hY hLen hShort hCprod hprod hPmax hQmax
  have hQ₀ : (0:ℝ) < Q := by exact_mod_cast hQ
  have hS₀ : (0:ℝ) < S := by exact_mod_cast hS
  have hS₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hcap : 0 ≤ (divisorCap n:ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  have hU : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hz : 0 ≤ (U n:ℝ)^2/((Q:ℝ)*S) := by positivity
  have hzero := original_zero_estimate (show 1 ≤ n by omega) hg hQ hR hS E hE D hD
    Qidx Sidx hQsmall hQidx hSidx hCn hRn l Len P (4*Y) hP hLen (by linarith only [hShort,hY])
  have hshape :
      56*A*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*
        (P*(4*Y))/((Q:ℝ)*S)*(((4*Q*S:ℕ):ℝ)+(U n:ℝ)^2) ≤
      C*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*(P*Y)*
        (1+(U n:ℝ)^2/((Q:ℝ)*S)) := by
    have hrat : 4+(U n:ℝ)^2/((Q:ℝ)*S) ≤
        4*(1+(U n:ℝ)^2/((Q:ℝ)*S)) := by linarith only [hz]
    calc
      _ = 224*A*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*(P*Y)*
          (4+(U n:ℝ)^2/((Q:ℝ)*S)) := by push_cast; field_simp <;> ring
      _ ≤ 224*(A+1)*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*(P*Y)*
          (4*(1+(U n:ℝ)^2/((Q:ℝ)*S))) := by gcongr <;> linarith
      _ = _ := by dsimp only [C]; ring
  have hzero' := hzero.trans hshape
  have hmain := hbudget g hg hgN P Y (Q:ℝ) (S:ℝ) (U n:ℝ) Cprod
    hP.le hY hQ₀ hS₁ (Nat.cast_nonneg _) hCprod hprod hPmax hQmax hU
  calc
    _ ≤ (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        (C*(divisorCap n:ℝ)^2*(B33RHKernelMain.L n)^16*(P*Y)*
          (1+(U n:ℝ)^2/((Q:ℝ)*S))) :=
      mul_le_mul_of_nonneg_left hzero' (by positivity)
    _ = (C*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^2*
        (B33RHKernelMain.L n)^20)*
        ((Q:ℝ)*P*(P*Y)*(1+(U n:ℝ)^2/((Q:ℝ)*S))) := by ring
    _ ≤ _ := hmain

end
end B33OriginalZeroN

end

section

namespace B33OriginalWindowScale

open Finset Filter Real B33FineAtCommonRectangle B33OriginalCofactorSupport B33OriginalCofactorInterval
open B33FrozenData
open scoped Classical
noncomputable section

def physicalScale (g j : ℕ) : ℝ := ((2^j:ℕ):ℝ)/(g:ℝ)

theorem physicalScale_covers (g j : ℕ) (hg : 0 < g) :
    ((2^j:ℕ):ℝ) ≤ (g:ℝ)*physicalScale g j := by
  have hg₀ : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold physicalScale
  apply le_of_eq
  field_simp

theorem eventually_cutoff_sq_le_scale :
    ∀ᶠ n : ℕ in atTop,∀ (g G j k : ℕ),0 < g → g ≤ U n →
      (cofactorBox n g G j k).Nonempty → ∀ Y : ℝ,
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (U n:ℝ)^2 ≤ Y := by
  have hconst := B33LogPower.eventually_log_le_rpow 0
    (s:=7/48) (c:=1/4) (by norm_num) (by norm_num)
  filter_upwards [hconst,eventually_ge_atTop (2:ℕ)] with n hconstN hn
  intro g G j k hg hgU hX Y hscale
  have hN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hN
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg
  have hroot : (4:ℝ) ≤ (n:ℝ)^(7/48:ℝ) := by
    simp only [pow_zero] at hconstN
    linarith only [hconstN]
  have hlarge : (2:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    have hh := hroot.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num : (7/48:ℝ) ≤ 1/3))
    linarith only [hh]
  have hB2 : (n:ℝ)^(1/3:ℝ)/2 ≤ (B2 n:ℝ) := B33ScaleFacts.floor_ge_half hlarge
  have hU : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hG : (g:ℝ) ≤ U n := by exact_mod_cast hgU
  have hGU : (g:ℝ)*(U n:ℝ)^2 ≤ (n:ℝ)^(3/16:ℝ) := calc
    _ ≤ (U n:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_right hG (sq_nonneg (U n:ℝ))]
    _ ≤ ((n:ℝ)^(1/16:ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU 3
    _ = _ := by rw [←Real.rpow_mul_natCast hn₀.le]; norm_num
  have hGap : 4*(n:ℝ)^(3/16:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := calc
    _ ≤ (n:ℝ)^(7/48:ℝ)*(n:ℝ)^(3/16:ℝ) := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  obtain ⟨u,hu⟩ := hX
  have huB := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  have hBa : B2 n < u*g := (Nat.div_lt_iff_lt_mul hg).1 huB.1
  have hDy := cofactor_box_dyadic hu
  have hAd : (B2 n:ℝ) < 2*((2^j:ℕ):ℝ) := by
    exact_mod_cast (show B2 n < 2*(2^j) by nlinarith only [hBa,hDy])
  have hPowA : (n:ℝ)^(1/3:ℝ) < 4*((2^j:ℕ):ℝ) := by linarith only [hB2,hAd]
  have hgUA : (g:ℝ)*(U n:ℝ)^2 < ((2^j:ℕ):ℝ) := by linarith only [hGU,hGap,hPowA]
  have hh : (g:ℝ)*(U n:ℝ)^2 < (g:ℝ)*Y := hgUA.trans_le hscale
  exact ((mul_lt_mul_iff_right₀ hg₀).1 hh).le

theorem eventually_physicalScale_bounds :
    ∀ᶠ n : ℕ in atTop,∀ (g G j k : ℕ),0 < g → g ≤ U n →
      (cofactorBox n g G j k).Nonempty →
      1 ≤ physicalScale g j ∧ physicalScale g j ≤ n ∧ (U n:ℝ)^2 ≤ physicalScale g j := by
  filter_upwards [eventually_cutoff_sq_le_scale,eventually_ge_atTop (1:ℕ)] with n hShort hn
  intro g G j k hg hgU hX
  have hscale := physicalScale_covers g j hg
  have hSq := hShort g G j k hg hgU hX (physicalScale g j) hscale
  have hPow : (1:ℝ) ≤ (n:ℝ)^(1/16:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hUn : (1:ℝ) ≤ U n := by
    have hu : 0 < U n := Nat.floor_pos.mpr hPow
    exact_mod_cast hu
  have hOne : 1 ≤ physicalScale g j := (one_le_pow₀ hUn : (1:ℝ) ≤ (U n:ℝ)^2).trans hSq
  obtain ⟨u,hu⟩ := hX
  have hub := cofactor_box_bounds hn hu
  have hJ := (mem_filter.mp (mem_filter.mp hu).1).2
  have hAu := Nat.log2_self_le (Nat.mul_pos hg hub.1).ne'
  rw [hJ] at hAu
  have hAuR : ((2^j:ℕ):ℝ) ≤ (g:ℝ)*(u:ℝ) := by exact_mod_cast hAu
  have hYle : physicalScale g j ≤ (u:ℝ) := by
    unfold physicalScale
    exact (div_le_iff₀ (by exact_mod_cast hg : (0:ℝ) < g)).2 (by simpa only [mul_comm] using hAuR)
  exact ⟨hOne,hYle.trans (by exact_mod_cast hub.2),hSq⟩

theorem interval_with_bounds {n g G j k : ℕ} (hn : 1 ≤ n) (hg : 0 < g)
    {Y : ℝ} (hY : 0 ≤ Y) (hscale : ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y) :
    ∃ l Len : ℕ,cofactorBox n g G j k=Ioc l (l+Len) ∧ l+Len ≤ n ∧ (Len:ℝ) ≤ 4*Y := by
  obtain ⟨l,Len,hX⟩ := cofactor_box_interval n g G j k hg
  by_cases hLen : Len=0
  · refine ⟨0,0,?_,by omega,by positivity⟩
    simpa only [hLen,add_zero,Ioc_self] using hX
  · have hEnd : l+Len ∈ cofactorBox n g G j k := by
      rw [hX]
      exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
    have hEndN := (cofactor_box_bounds hn hEnd).2
    have hInt : ((l+Len:ℕ):ℤ) ∈ intCofactorBox n g G j k :=
      mem_image_of_mem (fun u : ℕ => (u:ℤ)) hEnd
    have hEndY := (int_cofactor_container hg hY hscale (l+Len:ℕ) hInt).2
    have hLenY : (Len:ℝ) ≤ 4*Y := by
      have hle : (Len:ℝ) ≤ (l+Len:ℕ) := by exact_mod_cast Nat.le_add_left Len l
      exact hle.trans (by simpa only [Int.cast_natCast] using hEndY)
    exact ⟨l,Len,hX,hEndN,hLenY⟩

end
end B33OriginalWindowScale

end

section

namespace B33OriginalSmallSlabN

open Finset Filter Real B33OriginalNonzeroMeanN B33OriginalTailMeanN B33OriginalZeroN
open B33OriginalSlabSplit B33OriginalSourceSlab B33OriginalZeroPair B33OriginalCornerDecomposition
open B33OriginalNonzeroN B33OriginalWindowScale B33OriginalCofactorSupport B33OriginalPairGrouping
open B33ActualCornerData B33ActualKernelData B33ActualKernelBudget B33ActualFirstKernel
open B33ActualCutoff B33FrequencyIndependentRows B33OriginalBoxGeometry B33FineAtCommonRectangle
open B33CofactorCornerWindow B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

private theorem nonzero_norm_budget {N P Y S g A C : ℝ} (hN : 1 ≤ N)
    (hP : 0 ≤ P) (hY : 0 ≤ Y) (hS : 1 ≤ S) (hg : 1 ≤ g) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hprod : P*Y ≤ C*N/g) (z : ℂ)
    (hz : (A*‖z‖)^2 ≤ 96*(P*Y)^4/S*N^(-1/128:ℝ)) :
    A*‖z‖ ≤ 10*C^2*N^(2-1/1024:ℝ)/g := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have he : (N^(-1/256:ℝ))^2=N^(-1/128:ℝ) := by
    rw [←Real.rpow_mul_natCast hn.le]
    norm_num
  have hsq : (10*(P*Y)^2*N^(-1/256:ℝ))^2=
      100*(P*Y)^4*N^(-1/128:ℝ) := by rw [mul_pow,mul_pow,he]; ring
  have hz' : A*‖z‖ ≤ 10*(P*Y)^2*N^(-1/256:ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    apply hz.trans
    rw [hsq]
    calc
      _ ≤ 96*(P*Y)^4*N^(-1/128:ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) hS) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ (P*Y)^4*N^(-1/128:ℝ) by positivity]
  have hpower : N^2*N^(-1/256:ℝ) ≤ N^(2-1/1024:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hgg : g ≤ g^2 := by nlinarith only [mul_le_mul_of_nonneg_left hg hg₀.le]
  calc
    _ ≤ 10*(P*Y)^2*N^(-1/256:ℝ) := hz'
    _ ≤ 10*(C*N/g)^2*N^(-1/256:ℝ) := by gcongr
    _ = 10*C^2*(N^2*N^(-1/256:ℝ)/g^2) := by field_simp <;> ring
    _ ≤ 10*C^2*(N^(2-1/1024:ℝ)/g) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right hpower (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hg₀ hgg)
    _ = _ := by ring

private theorem weighted_three_le (A : ℝ) (hA : 0 ≤ A) (a b c : ℂ)
    {B D E : ℝ} (ha : A*‖a‖ ≤ B) (hb : A*‖b‖ ≤ D) (hc : A*‖c‖ ≤ E) :
    A*‖a+b+c‖ ≤ B+D+E := by
  have hnorm : ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))
  calc
    _ ≤ A*(‖a‖+‖b‖+‖c‖) := mul_le_mul_of_nonneg_left hnorm hA
    _ = A*‖a‖+A*‖b‖+A*‖c‖ := by ring
    _ ≤ _ := add_le_add (add_le_add ha hb) hc

set_option maxHeartbeats 800000 in

theorem original_small_slab_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ),0 < Q → 0 < S → 0 < R →
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ),(∀ q,E q ⊆ Ioc 0 (U n)) →
      ∀ (D : Finset ℕ),D ⊆ Ico R (2*R) →
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),Qidx ⊆ smallPrimes n →
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      4*Q*S ≤ n → 2*R ≤ n →
      ∀ (P : ℕ) (hP : (0:ℝ) < P) (Y Cprod : ℝ),1 ≤ Y → Y ≤ n → 0 ≤ Cprod →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y → (U n:ℝ)^2 ≤ Y →
      (S:ℝ)*shortScale R S ≤ (U n:ℝ)/(g:ℝ) → (Q:ℝ)*S ≤ Y →
      (n:ℝ)^(59/128-1/4096:ℝ) ≤ (P:ℝ) →
      (P:ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^k) ≤ (P:ℝ)*Y →
      (P:ℝ)*Y ≤ Cprod*(n:ℝ)/(g:ℝ) →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖originalSlab n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP‖ ≤
        (2*Cprod+10*Cprod^2+1)*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
  filter_upwards [original_nonzero_mean_N k,original_tail_mean_N,original_zero_first_cauchy_N,
    eventually_ge_atTop (2:ℕ)] with n hNonzero hTail hZero hn
  intro Q S R G j c hQ hS hR g hgd E hE D hDbox Qidx Sidx hQsmall hQidx hSidx hCn hRn
    P hP Y Cprod hY hYN hCprod hscale hShort hST hQS hPmin hPmax hQmax hprodLower hprod
  have hg := (common_divisor_bounds hgd).1
  have hgN := (common_divisor_bounds hgd).2
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hg₀ : (0:ℝ) < g := zero_lt_one.trans_le hg₁
  have hD : ∀ d ∈ D,0 < d := fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1
  have hP₁ : (1:ℝ) ≤ P := by
    have hpNat : 0 < P := by exact_mod_cast hP
    exact_mod_cast (show 1 ≤ P by omega)
  have hPN : (P:ℝ) ≤ n := hPmax.trans
    (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have hUmax : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hRmax : (U n:ℝ)/(g:ℝ) ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) :=
    div_le_div_of_nonneg_right hUmax hg₀.le
  let T := shortScale R S
  let H := cutoff n Q S 8 T (P:ℝ)
  let base := fun a b L Rref => sourceFamily n g 8 T 1 hg E hE D hD a b L Rref
  let X := intImage (cofactorBox n g G j c)
  let f := fun a b L Rref =>
    cornerKernel false B33PositivePrimeWindow.primeWindow (P:ℝ) hP
        (fun q s => withCutoff (base a b L Rref q s) H) (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)+
      cornerKernel true B33PositivePrimeWindow.primeWindow (P:ℝ) hP
        (fun q s => withCutoff (base a b L Rref q s) H) (pairLam n g E) Qidx Sidx X X (sourceAlpha n g)
  let v := fun a b L Rref => tailPart (base a b L Rref) (outerSet Qidx Sidx) X X
    (pairLam n g E) (sourceAlpha n g) (P:ℝ) hP H
  let A := (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨l,Len,hX,hEnd,hLen⟩ := interval_with_bounds (show 1 ≤ n by omega) hg
    (zero_le_one.trans hY) hscale
  let Z := ∑ q ∈ Qidx,∑ s ∈ Sidx q,∑ p ∈ activePairs n g q s E D,
    pairLam n g E (q,s) p*coefficient q s p (P:ℝ) hP*
      B33ShortZeroSlab.pair l Len g (U n) q s p.1 p.2
  have he : originalSlab n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP=
      Z+coherent f+coherent v := by
    exact original_slab_split n g 8 T G j c hg (shortScale_pos R S) E hE D hD Qidx Sidx hQsmall
      (fun q hq s hs => hS.trans_le (mem_Ico.mp (hSidx q hq hs)).1)
      (fun q hq s hs => actual_pair_box hR hS E D hDbox (hSidx q hq hs))
      (P:ℝ) hP H l Len hX
  have hz : A*‖Z‖ ≤ 2*Cprod*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
    exact hZero g Q R S hg hgN hQ hR hS E hE D hDbox Qidx Sidx hQsmall hQidx hSidx
      hCn hRn l Len (P:ℝ) Y Cprod hP (zero_le_one.trans hY) hLen hShort hCprod hprod hPmax hQmax
  have hf : (A*‖coherent f‖)^2 ≤ 96*((P:ℝ)*Y)^4/(S:ℝ)*(n:ℝ)^(-1/128:ℝ) := by
    exact hNonzero Q S R G j c hQ hS hR g hgd E hE D hDbox Qidx Sidx hQsmall hQidx hSidx
      Y (P:ℝ) ((U n:ℝ)/(g:ℝ)) hY hP (by positivity) hscale hST hQS hPmin hQmax hRmax hprodLower
  have hf' : A*‖coherent f‖ ≤ 10*Cprod^2*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) :=
    nonzero_norm_budget hn₁ hP.le (zero_le_one.trans hY) (by exact_mod_cast hS) hg₁ hA hCprod
      hprod (coherent f) hf
  have hv : A*‖coherent v‖ ≤ (n:ℝ)^(-4:ℝ) := by
    exact hTail Q S R G j c hQ hS g hgd E hE D hD Qidx Sidx hQidx hSidx
      Y (P:ℝ) ((U n:ℝ)/(g:ℝ)) hP hY hYN hP₁ hPN (by positivity) hscale hST hQS hQmax hRmax
  have hW₁ : 1 ≤ (n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
    apply (one_le_div hg₀).2
    exact (show (g:ℝ) ≤ n by exact_mod_cast hgN).trans (by
      nth_rw 1 [←Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
  have htail : (n:ℝ)^(-4:ℝ) ≤ (n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) :=
    (show (n:ℝ)^(-4:ℝ) ≤ 1 from by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (-4:ℝ) ≤ 0))).trans hW₁
  have hsum := weighted_three_le A hA Z (coherent f) (coherent v) hz hf' (hv.trans htail)
  change A*‖originalSlab n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP‖ ≤ _
  rw [he]
  calc
    _ ≤ 2*Cprod*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ)+
        10*Cprod^2*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ)+(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) :=
      hsum
    _ = _ := by ring

end
end B33OriginalSmallSlabN

end

section

namespace B33DispersionPairCount

open Finset B33DispersionPairing B33CharacterFibers
open scoped Classical
noncomputable section

def count (P : Finset ℕ) (q d e a u v : ℕ) : ℕ :=
  (P.filter (fun p => (p*u ≡ a [MOD q*d]) ∧ (p*v ≡ a [MOD q*e]))).card

theorem row_bound {q d e a u v low high : ℕ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (ha : a.Coprime (q*(d.lcm e))) (hu : u.Coprime (q*d)) (hv : v.Coprime (q*e))
    (P : Finset ℕ) (hP : P ⊆ Ioc low high) :
    count P q d e a u v ≤ if u ≡ v [MOD q*d.gcd e] then 1+(high-low)/(q*d.lcm e) else 0 := by
  have hg : (q*d).gcd (q*e)=q*d.gcd e := Nat.gcd_mul_left q d e
  have hl : (q*d).lcm (q*e)=q*d.lcm e := Nat.lcm_mul_left q d e
  let : NeZero (q*d) := ⟨(Nat.mul_pos hq hd).ne'⟩
  let : NeZero (q*e) := ⟨(Nat.mul_pos hq he).ne'⟩
  let : NeZero (q*d.lcm e) := ⟨(Nat.mul_pos hq (Nat.lcm_pos hd he)).ne'⟩
  have ha' : a.Coprime ((q*d).lcm (q*e)) := by rwa [hl]
  by_cases huv : u ≡ v [MOD q*d.gcd e]
  · rw [ite_eq_left huv]
    obtain ⟨w,_,h⟩ := pair_progression ha' hu hv (by simpa only [hg] using huv)
    unfold count
    simp_rw [h,hl,←ZMod.natCast_eq_natCast_iff]
    exact interval_fibers P hP _
  · rw [ite_eq_right huv]
    have hz : P.filter (fun p => (p*u ≡ a [MOD q*d]) ∧ (p*v ≡ a [MOD q*e]))=∅ := by
      apply filter_eq_empty_iff.mpr
      intro p _ hp
      exact huv (by simpa only [hg] using (pair_compatibility ha' hu hv).1 ⟨p,hp⟩)
    simp [count,hz]

theorem sum_count_bound {q d e a p₀ p₁ y₀ y₁ : ℕ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (ha : a.Coprime (q*(d.lcm e))) (A B P : Finset ℕ)
    (hA : ∀ u ∈ A,u.Coprime (q*d)) (hB : ∀ v ∈ B,v.Coprime (q*e))
    (hBI : B ⊆ Ioc y₀ y₁) (hPI : P ⊆ Ioc p₀ p₁) :
    (∑ u ∈ A,∑ v ∈ B,count P q d e a u v) ≤
      A.card*(1+(y₁-y₀)/(q*d.gcd e))*(1+(p₁-p₀)/(q*d.lcm e)) := by
  let R := q*d.gcd e
  let M := 1+(p₁-p₀)/(q*d.lcm e)
  let : NeZero R := ⟨(Nat.mul_pos hq (Nat.gcd_pos_of_pos_left _ hd)).ne'⟩
  have hRow (u : ℕ) (hu : u ∈ A) :
      (∑ v ∈ B,count P q d e a u v) ≤ (1+(y₁-y₀)/R)*M := calc
    _ ≤ ∑ v ∈ B,if v ≡ u [MOD R] then M else 0 := by
      apply sum_le_sum
      intro v hv
      have h := row_bound hq hd he ha (hA u hu) (hB v hv) P hPI
      simpa only [M,R,Nat.ModEq.comm] using h
    _ = (B.filter (fun v : ℕ => (v:ZMod R)=(u:ZMod R))).card*M := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      simp only [ZMod.natCast_eq_natCast_iff,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (interval_fibers B hBI (u:ZMod R))
  calc
    _ ≤ ∑ _u ∈ A,(1+(y₁-y₀)/R)*M := sum_le_sum hRow
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc,R,M]

end
end B33DispersionPairCount

end

section

namespace B33FineLargeCommonCount

open Finset B33FinePairFactor B33DispersionPairCount
open scoped Classical
noncomputable section

private theorem fine_norm_le {q d a p u : ℕ} (hu : u.Coprime d) :
    ‖B33CoarseProjection.fine q d a p (u:ℤ)‖ ≤
      ‖hit (q*d) a p u‖+‖hit q a p u‖*(d.totient:ℝ)⁻¹ := by
  have hdiv (w : ℕ) : p*u ≡ a [MOD w] ↔ (w:ℤ) ∣ (a:ℤ)-(p:ℤ)*(u:ℤ) := by
    simp only [Nat.modEq_iff_dvd,Nat.cast_mul]
  unfold B33CoarseProjection.fine hit
  simp only [Int.natAbs_natCast,←hdiv]
  have h : (if u.Coprime d ∧ p*u ≡ a [MOD q] then (1:ℂ) else 0) =
      (if p*u ≡ a [MOD q] then 1 else 0) := if_congr (and_iff_right hu) rfl rfl
  rw [h]
  apply (norm_sub_le _ _).trans_eq
  rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]

private theorem hit_product_sum (P : Finset ℕ) (q d e a u v : ℕ) :
    (∑ p ∈ P,‖hit (q*d) a p u‖*‖hit (q*e) a p v‖) = (count P q d e a u v:ℝ) := by
  unfold count
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h₁ : p*u ≡ a [MOD q*d] <;> by_cases h₂ : p*v ≡ a [MOD q*e] <;>
    simp [hit,h₁,h₂]

def pairedCount (A B P : Finset ℕ) (q d e a : ℕ) : ℝ :=
  ((∑ u ∈ A,∑ v ∈ B,count P q d e a u v : ℕ):ℝ)

theorem abs_pair_bound (A B P : Finset ℕ) {q d e a : ℕ}
    (hA : ∀ u ∈ A,u.Coprime d) (hB : ∀ v ∈ B,v.Coprime e) :
    (∑ u ∈ A,∑ v ∈ B,∑ p ∈ P,
      ‖B33CoarseProjection.fine q d a p (u:ℤ)*
        star (B33CoarseProjection.fine q e a p (v:ℤ))‖) ≤
      pairedCount A B P q d e a+
      pairedCount A B P q d 1 a*(e.totient:ℝ)⁻¹+
      pairedCount A B P q 1 e a*(d.totient:ℝ)⁻¹+
      pairedCount A B P q 1 1 a*((d.totient:ℝ)⁻¹*(e.totient:ℝ)⁻¹) := by
  let c := (d.totient:ℝ)⁻¹
  let f := (e.totient:ℝ)⁻¹
  let L (u p : ℕ) := ‖hit (q*d) a p u‖
  let R (v p : ℕ) := ‖hit (q*e) a p v‖
  let I (u p : ℕ) := ‖hit q a p u‖
  have h₁ (u : ℕ) (hu : u ∈ A) (v : ℕ) (hv : v ∈ B) :
      (∑ p ∈ P,‖B33CoarseProjection.fine q d a p (u:ℤ)*
        star (B33CoarseProjection.fine q e a p (v:ℤ))‖) ≤
        (count P q d e a u v:ℝ)+(count P q d 1 a u v:ℝ)*f+
          (count P q 1 e a u v:ℝ)*c+(count P q 1 1 a u v:ℝ)*(c*f) := by
    calc
      _ ≤ ∑ p ∈ P,(L u p+I u p*c)*(R v p+I v p*f) := by
        apply sum_le_sum
        intro p _
        rw [norm_mul,norm_star]
        exact mul_le_mul (fine_norm_le (hA u hu)) (fine_norm_le (hB v hv)) (norm_nonneg _)
          (by unfold L I c; positivity)
      _ = ∑ p ∈ P,(L u p*R v p+(L u p*I v p)*f+(I u p*R v p)*c+(I u p*I v p)*(c*f)) := by
        exact sum_congr rfl (fun p _ => by ring)
      _ = _ := by
        simp only [sum_add_distrib,←sum_mul]
        simp only [L,R,show I = (fun u p => ‖hit (q*1) a p u‖) by simp only [I,mul_one]]
        rw [hit_product_sum,hit_product_sum,hit_product_sum,hit_product_sum]
  apply (sum_le_sum (fun u hu => sum_le_sum (fun v hv => h₁ u hu v hv))).trans_eq
  unfold pairedCount
  push_cast
  simp only [sum_add_distrib,←sum_mul,c,f]

end
end B33FineLargeCommonCount

end

section

namespace B33LargeSharedSlab

open Finset B33FineLargeCommonCount B33DispersionPairCount
open scoped Classical
noncomputable section

def absolutePair (A B P : Finset ℕ) (q d e a : ℕ) : ℝ :=
  ∑ u ∈ A,∑ v ∈ B,∑ p ∈ P,
    ‖B33CoarseProjection.fine q d a p (u:ℤ)*star (B33CoarseProjection.fine q e a p (v:ℤ))‖

private theorem real_count_bound {q d e a p₀ p₁ y₀ y₁ : ℕ} {Y M : ℝ}
    (hq : 0 < q) (hd : 0 < d) (he : 0 < e) (ha : a.Coprime (q*d.lcm e)) (A B P : Finset ℕ)
    (hA : ∀ u ∈ A,u.Coprime (q*d)) (hB : ∀ v ∈ B,v.Coprime (q*e))
    (hAI : A ⊆ Ioc y₀ y₁) (hBI : B ⊆ Ioc y₀ y₁) (hPI : P ⊆ Ioc p₀ p₁)
    (hY : ((y₁-y₀:ℕ):ℝ)≤Y) (hM : ((p₁-p₀:ℕ):ℝ)≤M) :
    pairedCount A B P q d e a ≤ Y*(1+Y/((q:ℝ)*d.gcd e))*(1+M/((q:ℝ)*d.lcm e)) := by
  have hu : (A.card:ℝ)≤Y := by
    have h := (card_le_card hAI).trans_eq (Nat.card_Ioc y₀ y₁)
    exact (show (A.card:ℝ)≤((y₁-y₀:ℕ):ℝ) by exact_mod_cast h).trans hY
  have hcap := sum_count_bound hq hd he ha A B P hA hB hBI hPI
  have hReal : pairedCount A B P q d e a ≤
      (A.card:ℝ)*(1+(((y₁-y₀)/(q*d.gcd e):ℕ):ℝ))*(1+(((p₁-p₀)/(q*d.lcm e):ℕ):ℝ)) := by
    unfold pairedCount
    exact_mod_cast hcap
  apply hReal.trans
  have hg (y k : ℕ) (t : ℝ) (ht : (y:ℝ)≤t) : ((y/k:ℕ):ℝ)≤t/(k:ℝ) :=
    (Nat.cast_div_le (α:=ℝ)).trans (div_le_div_of_nonneg_right ht (by positivity))
  have hG := hg _ (q*d.gcd e) Y hY
  have hL := hg _ (q*d.lcm e) M hM
  have hY₀ : 0≤Y := (Nat.cast_nonneg _).trans hY
  push_cast at hG hL
  exact mul_le_mul (mul_le_mul hu (add_le_add le_rfl hG) (by positivity) hY₀)
    (add_le_add le_rfl hL) (by positivity) (by positivity)

private theorem pair_budget {q d e a p₀ p₁ y₀ y₁ : ℕ} {Q R S Y M F : ℝ}
    (hQ : 0<Q) (hR : 1≤R) (hS : 0<S) (hF : 1≤F) (hY : 0≤Y) (hM : 0≤M)
    (hq : Q≤q) (hd : R≤d) (he : R≤e)
    (hG₁ : S≤d.gcd e) (hG₂ : (d.gcd e:ℝ)≤2*S)
    (hdφ : (d.totient:ℝ)⁻¹≤F/R) (heφ : (e.totient:ℝ)⁻¹≤F/R)
    (ha : a.Coprime (q*d.lcm e)) (A B P : Finset ℕ)
    (hA : ∀ u ∈ A,u.Coprime (q*d)) (hB : ∀ v ∈ B,v.Coprime (q*e))
    (hAI : A ⊆ Ioc y₀ y₁) (hBI : B ⊆ Ioc y₀ y₁) (hPI : P ⊆ Ioc p₀ p₁)
    (hYI : ((y₁-y₀:ℕ):ℝ)≤Y) (hMI : ((p₁-p₀:ℕ):ℝ)≤M) :
    absolutePair A B P q d e a ≤
      Y*((1+Y/(Q*S))*(1+2*M*S/(Q*R^2))+
          (3*F^2/R)*(1+Y/Q)*(1+M/(Q*R))) := by
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hF₀ : 0<F := zero_lt_one.trans_le hF
  have hq₀ : 0<q := by exact_mod_cast hQ.trans_le hq
  have hd₀ : 0<d := by exact_mod_cast hR₀.trans_le hd
  have he₀ : 0<e := by exact_mod_cast hR₀.trans_le he
  have hAq (u) (hu : u ∈ A) : u.Coprime (q*1) := by
    rw [mul_one]
    exact (hA u hu).coprime_dvd_right (dvd_mul_right _ _)
  have hBq (v) (hv : v ∈ B) : v.Coprime (q*1) := by
    rw [mul_one]
    exact (hB v hv).coprime_dvd_right (dvd_mul_right _ _)
  let C := Y*(1+Y/Q)*(1+M/(Q*R))
  let D := Y*(1+Y/(Q*S))*(1+2*M*S/(Q*R^2))
  have hC : 0≤C := by unfold C; positivity
  have hDiv {z b a : ℝ} (hz : 0≤z) (hb : 0<b) (hab : b≤a) :
      z/a≤z/b := div_le_div_of_nonneg_left hz hb hab
  have hcFull : pairedCount A B P q d e a≤D := by
    apply (real_count_bound hq₀ hd₀ he₀ ha A B P hA hB hAI hBI hPI hYI hMI).trans
    have hGL : (d.gcd e:ℝ)*(d.lcm e:ℝ)=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    have hl : (0:ℝ)<d.lcm e := by exact_mod_cast Nat.lcm_pos hd₀ he₀
    have hg : (0:ℝ)<d.gcd e := hS.trans_le hG₁
    have hMass : M/((q:ℝ)*d.lcm e)≤2*M*S/(Q*R^2) := calc
      _ = M*(d.gcd e:ℝ)/((q:ℝ)*d*e) := by
        have hq' : (0:ℝ)<q := by exact_mod_cast hq₀
        have hd' : (0:ℝ)<d := hR₀.trans_le hd
        have he' : (0:ℝ)<e := hR₀.trans_le he
        rw [mul_assoc,←hGL]
        field_simp <;> ring
      _ ≤ M*(2*S)/(Q*R^2) := by
        apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG₂ hM) (by positivity)).trans
        apply hDiv (by positivity) (by positivity)
        rw [pow_two,←mul_assoc]
        gcongr
      _ = _ := by ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hDiv hY (by positivity) (by gcongr))) hY)
      (add_le_add le_rfl hMass) (by positivity) (by positivity)
  have hcD : pairedCount A B P q d 1 a≤C := by
    have ha' : a.Coprime (q*(d.lcm 1)) := by
      simpa using ha.coprime_dvd_right (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left d e))
    have h := real_count_bound hq₀ hd₀ (by decide : 0<1) ha' A B P hA hBq hAI hBI hPI hYI hMI
    simp only [Nat.gcd_one_right,Nat.lcm_one_right,Nat.cast_one,mul_one] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hDiv hY hQ hq)) hY)
      (add_le_add le_rfl (hDiv hM (by positivity) (by gcongr))) (by positivity) (by positivity))
  have hcE : pairedCount A B P q 1 e a≤C := by
    have ha' : a.Coprime (q*((1:ℕ).lcm e)) := by
      simpa using ha.coprime_dvd_right (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right d e))
    have h := real_count_bound hq₀ (by decide : 0<1) he₀ ha' A B P hAq hB hAI hBI hPI hYI hMI
    simp only [Nat.gcd_one_left,Nat.lcm_one_left,Nat.cast_one,mul_one] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hDiv hY hQ hq)) hY)
      (add_le_add le_rfl (hDiv hM (by positivity) (by gcongr))) (by positivity) (by positivity))
  have hcOne : pairedCount A B P q 1 1 a≤R*C := by
    have ha' : a.Coprime (q*((1:ℕ).lcm 1)) := by
      simpa using ha.coprime_dvd_right (dvd_mul_right q (d.lcm e))
    have h := real_count_bound hq₀ (by decide : 0<1) (by decide : 0<1) ha' A B P hAq hBq hAI hBI hPI hYI hMI
    simp only [Nat.gcd_one_left,Nat.lcm_one_left,Nat.cast_one,mul_one] at h
    apply h.trans
    calc
      _ ≤ Y*(1+Y/Q)*(1+M/Q) := by gcongr <;> exact hDiv (by positivity) hQ hq
      _ ≤ Y*(1+Y/Q)*(R+M/Q) := mul_le_mul_of_nonneg_left (by linarith only [hR]) (by positivity)
      _ = _ := by unfold C; field_simp
  have hdφ₀ : 0≤(d.totient:ℝ)⁻¹ := by positivity
  have heφ₀ : 0≤(e.totient:ℝ)⁻¹ := by positivity
  have hf : F/R≤F^2/R := div_le_div_of_nonneg_right (by nlinarith only [hF,sq_nonneg (F-1)]) hR₀.le
  have he₁ := mul_le_mul hcD (heφ.trans hf) heφ₀ hC
  have hd₁ := mul_le_mul hcE (hdφ.trans hf) hdφ₀ hC
  have hLast := mul_le_mul hcOne (mul_le_mul hdφ heφ heφ₀ (by positivity))
    (by positivity) (by positivity)
  unfold absolutePair
  apply (abs_pair_bound A B P (fun u hu => (hA u hu).coprime_dvd_right (dvd_mul_left _ _))
    (fun v hv => (hB v hv).coprime_dvd_right (dvd_mul_left _ _))).trans
  calc
    _ ≤ D+C*(F^2/R)+C*(F^2/R)+(R*C)*((F/R)*(F/R)) := add_le_add (add_le_add (add_le_add hcFull he₁) hd₁) hLast
    _ = _ := by unfold C D; field_simp; ring

theorem absolute_slab_bound {Q R S p₀ p₁ y₀ y₁ : ℕ} {Y M F : ℝ}
    (hQ : 0<Q) (hR : 0<R) (hS : 0<S) (hF : 1≤F)
    (hYI : ((y₁-y₀:ℕ):ℝ)≤Y) (hMI : ((p₁-p₀:ℕ):ℝ)≤M)
    (Qs : Finset ℕ) (labels : ℕ → Finset (ℕ×ℕ)) (target : ℕ → ℕ × ℕ → ℕ)
    (A B P : ℕ → ℕ × ℕ → Finset ℕ)
    (hQs : Qs ⊆ Ico Q (2*Q))
    (hLabels : ∀ q ∈ Qs,labels q ⊆ B33LargeSharedMass.pairs R S)
    (hTarget : ∀ q ∈ Qs,∀ de ∈ labels q,(target q de).Coprime (q*de.1.lcm de.2))
    (hA : ∀ q ∈ Qs,∀ de ∈ labels q,∀ u ∈ A q de,u.Coprime (q*de.1))
    (hB : ∀ q ∈ Qs,∀ de ∈ labels q,∀ v ∈ B q de,v.Coprime (q*de.2))
    (hAI : ∀ q ∈ Qs,∀ de ∈ labels q,A q de ⊆ Ioc y₀ y₁)
    (hBI : ∀ q ∈ Qs,∀ de ∈ labels q,B q de ⊆ Ioc y₀ y₁)
    (hPI : ∀ q ∈ Qs,∀ de ∈ labels q,P q de ⊆ Ioc p₀ p₁)
    (hφ : ∀ q ∈ Qs,∀ de ∈ labels q,
      (de.1.totient:ℝ)⁻¹≤F/(R:ℝ) ∧ (de.2.totient:ℝ)⁻¹≤F/(R:ℝ)) :
    (∑ q ∈ Qs,∑ de ∈ labels q,absolutePair (A q de) (B q de) (P q de) q de.1 de.2 (target q de)) ≤
      (8*(Q:ℝ)*(R:ℝ)^2/(S:ℝ))*Y*
        ((1+Y/((Q:ℝ)*S))*(1+2*M*S/((Q:ℝ)*(R:ℝ)^2))+
          (3*F^2/R)*(1+Y/Q)*(1+M/((Q:ℝ)*R))) := by
  have hY : 0≤Y := (Nat.cast_nonneg _).trans hYI
  have hM : 0≤M := (Nat.cast_nonneg _).trans hMI
  let T := Y*((1+Y/((Q:ℝ)*S))*(1+2*M*S/((Q:ℝ)*(R:ℝ)^2))+
          (3*F^2/R)*(1+Y/Q)*(1+M/((Q:ℝ)*R)))
  have hT : 0≤T := by unfold T; positivity
  have hcount : (Qs.card:ℝ)≤2*(Q:ℝ) := by
    exact_mod_cast (card_le_card hQs).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hpair (q) (hq : q ∈ Qs) (de) (hde : de ∈ labels q) :
      absolutePair (A q de) (B q de) (P q de) q de.1 de.2 (target q de)≤T := by
    have hmem := hLabels q hq hde
    unfold B33LargeSharedMass.pairs at hmem
    obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp hmem).1
    have hg := mem_Ico.mp (mem_filter.mp hmem).2
    have hcap := hφ q hq de hde
    exact pair_budget (by exact_mod_cast hQ) (by exact_mod_cast hR) (by exact_mod_cast hS) hF hY hM
      (by exact_mod_cast (mem_Ico.mp (hQs hq)).1) (by exact_mod_cast (mem_Ico.mp hd).1)
      (by exact_mod_cast (mem_Ico.mp he).1) (by exact_mod_cast hg.1) (by exact_mod_cast hg.2.le)
      hcap.1 hcap.2 (hTarget q hq de hde) _ _ _ (hA q hq de hde) (hB q hq de hde)
      (hAI q hq de hde) (hBI q hq de hde) (hPI q hq de hde) hYI hMI
  calc
    _ ≤ ∑ q ∈ Qs,(4*(R:ℝ)^2/S)*T := by
      apply sum_le_sum
      intro q hq
      calc
        _ ≤ ∑ _de ∈ labels q,T := sum_le_sum (hpair q hq)
        _ = ((labels q).card:ℝ)*T := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((by exact_mod_cast card_le_card (hLabels q hq) :
            ((labels q).card:ℝ)≤((B33LargeSharedMass.pairs R S).card:ℝ)).trans
              (B33LargeSharedMass.pairs_card hR hS)) hT
    _ = (Qs.card:ℝ)*((4*(R:ℝ)^2/S)*T) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(Q:ℝ))*((4*(R:ℝ)^2/S)*T) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by unfold T; ring

end
end B33LargeSharedSlab

end

section

namespace B33WeightedLargeShared

open Finset B33MobiusNormalization B33UnitFineReference B33OriginalFineSquare
open B33OriginalRowGrouping B33LargeSharedSlab
open scoped Classical
noncomputable section

theorem unitFine_zero {q d a p u : ℕ}
    (ha : a.Coprime (q*d)) (hu : ¬ u.Coprime (q*d)) : unitFine q d a p u=0 := by
  unfold unitFine
  split_ifs
  · exact B33ZeroUnitFilter.fine_eq_zero_of_not_coprime ha hu
  · rfl

theorem norm_unit_pair_le (q d e a p u w : ℕ) :
    ‖unitFine q d a p u*star (unitFine q e a p w)‖ ≤
      ‖B33CoarseProjection.fine q d a p (u:ℤ)*
        star (B33CoarseProjection.fine q e a p (w:ℤ))‖ := by
  unfold unitFine
  split_ifs <;> simp only [mul_zero, zero_mul, star_zero, norm_zero, norm_nonneg, le_refl]

theorem cofactorPair_filtered (X : Finset ℕ) (g V q a p d e : ℕ)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    cofactorPair X g V q a p d e =
      ∑ u ∈ X.filter (fun u => u.Coprime (q*d)),
        ∑ w ∈ X.filter (fun w => w.Coprime (q*e)),
          (shortWeight V g u*star (shortWeight V g w))*
            unitFine q d a p u*star (unitFine q e a p w) := by
  unfold cofactorPair
  simp only [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u.Coprime (q*d)
  · rw [if_pos hu]
    apply sum_congr rfl
    intro w _
    by_cases hw : w.Coprime (q*e)
    · rw [if_pos hw]
    · rw [if_neg hw, unitFine_zero hae hw, star_zero, mul_zero]
  · rw [if_neg hu]
    apply sum_eq_zero
    intro w _
    rw [unitFine_zero had hu, mul_zero, zero_mul]

theorem cofactorPair_norm_le (X : Finset ℕ) (g V q a p d e : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hweights : ∀ u ∈ X, ‖shortWeight V g u‖ ≤ K)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    ‖cofactorPair X g V q a p d e‖ ≤ K^2*
      (∑ u ∈ X.filter (fun u => u.Coprime (q*d)),
        ∑ w ∈ X.filter (fun w => w.Coprime (q*e)),
          ‖B33CoarseProjection.fine q d a p (u:ℤ)*
            star (B33CoarseProjection.fine q e a p (w:ℤ))‖) := by
  rw [cofactorPair_filtered X g V q a p d e had hae, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro w hw
  have hprod : ‖shortWeight V g u*star (shortWeight V g w)‖ ≤ K^2 := by
    rw [norm_mul, norm_star, pow_two]
    exact mul_le_mul (hweights u (mem_filter.mp hu).1) (hweights w (mem_filter.mp hw).1)
      (norm_nonneg _) hK
  rw [show (shortWeight V g u*star (shortWeight V g w))*
      unitFine q d a p u*star (unitFine q e a p w) =
      (shortWeight V g u*star (shortWeight V g w))*
        (unitFine q d a p u*star (unitFine q e a p w)) by ring, norm_mul]
  exact mul_le_mul hprod (norm_unit_pair_le q d e a p u w) (norm_nonneg _) (sq_nonneg K)

set_option maxHeartbeats 1200000 in

theorem weighted_pair_norm_le (X Pr : Finset ℕ) (g V q a d e : ℕ)
    (ψ : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hweights : ∀ u ∈ X, ‖shortWeight V g u‖ ≤ K)
    (hψ : ∀ p ∈ Pr, ‖ψ p‖ ≤ 1)
    (had : a.Coprime (q*d)) (hae : a.Coprime (q*e)) :
    ‖∑ p ∈ Pr, ψ p*cofactorPair X g V q a p d e‖ ≤
      K^2*absolutePair (X.filter (fun u => u.Coprime (q*d)))
        (X.filter (fun w => w.Coprime (q*e))) Pr q d e a := by
  let A := X.filter (fun u => u.Coprime (q*d))
  let B := X.filter (fun w => w.Coprime (q*e))
  calc
    _ ≤ ∑ p ∈ Pr, ‖ψ p*cofactorPair X g V q a p d e‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Pr, K^2*(∑ u ∈ A, ∑ w ∈ B,
        ‖B33CoarseProjection.fine q d a p (u:ℤ)*
          star (B33CoarseProjection.fine q e a p (w:ℤ))‖) := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul]
      calc
        _ ≤ 1*‖cofactorPair X g V q a p d e‖ :=
          mul_le_mul_of_nonneg_right (hψ p hp) (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact cofactorPair_norm_le X g V q a p d e K hK hweights had hae
    _ = _ := by
      rw [← mul_sum]
      apply congrArg (fun z : ℝ => K^2*z)
      unfold absolutePair
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      exact sum_comm

set_option maxHeartbeats 1600000 in

theorem weighted_slab_bound {n g V Q R S p₀ p₁ y₀ y₁ : ℕ} {Y M F K : ℝ}
    (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hF : 1 ≤ F) (hK : 0 ≤ K)
    (hYI : ((y₁-y₀ : ℕ) : ℝ) ≤ Y) (hMI : ((p₁-p₀ : ℕ) : ℝ) ≤ M)
    (E : ℕ → Finset ℕ) (Qs : Finset ℕ) (labels : ℕ → Finset (ℕ×ℕ))
    (X Pr : Finset ℕ) (ψ : ℕ → ℂ)
    (hQs : Qs ⊆ Ico Q (2*Q))
    (hLabels : ∀ q ∈ Qs, labels q ⊆ B33LargeSharedMass.pairs R S)
    (hTarget : ∀ q ∈ Qs, ∀ de ∈ labels q, (n/g).Coprime (q*de.1.lcm de.2))
    (hXI : X ⊆ Ioc y₀ y₁) (hPI : Pr ⊆ Ioc p₀ p₁)
    (hTau : ∀ u ∈ X, B33MovingBoundaryMass.tau u ≤ K)
    (hψ : ∀ p ∈ Pr, ‖ψ p‖ ≤ 1)
    (hφ : ∀ q ∈ Qs, ∀ de ∈ labels q,
      (de.1.totient : ℝ)⁻¹ ≤ F/(R : ℝ) ∧ (de.2.totient : ℝ)⁻¹ ≤ F/(R : ℝ)) :
    ‖∑ q ∈ Qs, ∑ de ∈ labels q,
      (rowLam n g E q de.1*star (rowLam n g E q de.2))*
        (∑ p ∈ Pr, ψ p*cofactorPair X g V q (n/g) p de.1 de.2)‖ ≤
    K^2*((8*(Q : ℝ)*(R : ℝ)^2/(S : ℝ))*Y*
      ((1+Y/((Q : ℝ)*S))*(1+2*M*S/((Q : ℝ)*(R : ℝ)^2))+
        (3*F^2/R)*(1+Y/Q)*(1+M/((Q : ℝ)*R)))) := by
  let A : ℕ → ℕ×ℕ → Finset ℕ := fun q de => X.filter (fun u => u.Coprime (q*de.1))
  let B : ℕ → ℕ×ℕ → Finset ℕ := fun q de => X.filter (fun u => u.Coprime (q*de.2))
  have hweights : ∀ u ∈ X, ‖shortWeight V g u‖ ≤ K := by
    intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt (Nat.zero_le y₀) (mem_Ioc.mp (hXI hu)).1
    exact (shortWeight_norm hg hu0).trans (hTau u hu)
  have hbound := absolute_slab_bound hQ hR hS hF hYI hMI Qs labels
    (fun _ _ => n/g) A B (fun _ _ => Pr) hQs hLabels hTarget
    (fun q _ de _ u hu => (mem_filter.mp hu).2)
    (fun q _ de _ u hu => (mem_filter.mp hu).2)
    (fun q _ de _ u hu => hXI (mem_filter.mp hu).1)
    (fun q _ de _ u hu => hXI (mem_filter.mp hu).1)
    (fun _ _ _ _ => hPI) hφ
  calc
    _ ≤ ∑ q ∈ Qs, ∑ de ∈ labels q,
        ‖(rowLam n g E q de.1*star (rowLam n g E q de.2))*
          (∑ p ∈ Pr, ψ p*cofactorPair X g V q (n/g) p de.1 de.2)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ q ∈ Qs, ∑ de ∈ labels q,
        K^2*absolutePair (A q de) (B q de) Pr q de.1 de.2 (n/g) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro de hde
      have hrow : ‖rowLam n g E q de.1*star (rowLam n g E q de.2)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        simpa only [one_mul] using mul_le_mul
          (rowLam_norm_le n g E q de.1) (rowLam_norm_le n g E q de.2)
          (norm_nonneg _) zero_le_one
      have had := (hTarget q hq de hde).coprime_dvd_right
        (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_left de.1 de.2))
      have hae := (hTarget q hq de hde).coprime_dvd_right
        (Nat.mul_dvd_mul_left q (Nat.dvd_lcm_right de.1 de.2))
      rw [norm_mul]
      calc
        _ ≤ 1*‖∑ p ∈ Pr, ψ p*cofactorPair X g V q (n/g) p de.1 de.2‖ :=
          mul_le_mul_of_nonneg_right hrow (norm_nonneg _)
        _ ≤ _ := by
          rw [one_mul]
          exact weighted_pair_norm_le X Pr g V q (n/g) de.1 de.2 ψ K hK hweights hψ had hae
    _ = K^2*(∑ q ∈ Qs, ∑ de ∈ labels q,
        absolutePair (A q de) (B q de) Pr q de.1 de.2 (n/g)) := by
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (sq_nonneg K)

end
end B33WeightedLargeShared

end

section

namespace B33LargeSharedSource

open Finset B33OriginalSourceSlab B33OriginalPairGrouping B33OriginalRowGrouping
open B33OriginalFineSquare B33NatPairPoisson B33WindowDilation B33PositivePrimeWindow
open scoped Classical
noncomputable section

theorem active_slab_reindex (n g q : ℕ) (E : ℕ → Finset ℕ)
    (D Sidx : Finset ℕ) (hs : ∀ s ∈ Sidx, 0 < s) (F : ℕ → ℕ → ℂ) :
    (∑ s ∈ Sidx, ∑ z ∈ activePairs n g q s E D,
      pairLam n g E (q,s) z*F (s*z.1) (s*z.2)) =
    ∑ de ∈ (D ×ˢ D).filter (fun de => de.1.gcd de.2 ∈ Sidx),
      rowLam n g E q de.1*star (rowLam n g E q de.2)*F de.1 de.2 := by
  calc
    _ = ∑ s ∈ Sidx, ∑ de ∈ D ×ˢ D, if de.1.gcd de.2=s then
        rowLam n g E q de.1*star (rowLam n g E q de.2)*F de.1 de.2 else 0 := by
      apply sum_congr rfl
      intro s hsS
      rw [← activePairs_sum n g q s E D]
      exact (pair_fiber_reindex n g q s E D (hs s hsS) F).symm
    _ = _ := by
      rw [sum_comm, sum_filter]
      apply sum_congr rfl
      intro de _
      by_cases hm : de.1.gcd de.2 ∈ Sidx <;> simp [eq_comm, hm]

theorem remove_zero_rows (n g q : ℕ) (E : ℕ → Finset ℕ)
    (J : Finset (ℕ×ℕ)) (F : ℕ → ℕ → ℂ) :
    (∑ de ∈ J, rowLam n g E q de.1*star (rowLam n g E q de.2)*F de.1 de.2) =
    ∑ de ∈ J.filter (fun de => rowLam n g E q de.1 ≠ 0 ∧ rowLam n g E q de.2 ≠ 0),
      rowLam n g E q de.1*star (rowLam n g E q de.2)*F de.1 de.2 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro de _
  by_cases hd : rowLam n g E q de.1=0 <;>
    by_cases he : rowLam n g E q de.2=0 <;> simp [hd, he]

theorem prime_range_positive (P : ℕ) (hP : (0 : ℝ) < P) (F : ℕ → ℂ) :
    (∑ p ∈ primeRange (P : ℝ), window primeWindow (P : ℝ) hP (p : ℝ)*F p) =
    ∑ p ∈ Ioc 0 (4*P), window primeWindow (P : ℝ) hP (p : ℝ)*F p := by
  have hpr : primeRange (P : ℝ)=Icc 0 (4*P) := by
    have he : 4*(P : ℝ)=((4*P : ℕ) : ℝ) := by push_cast; rfl
    simp only [primeRange, he, Nat.ceil_natCast]
  rw [hpr]
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨hp0, hpP⟩ := mem_Ioc.mp hp
    exact mem_Icc.mpr ⟨Nat.zero_le _, hpP⟩
  · intro p hp hnot
    have hp0 : p=0 := by
      by_contra hn
      exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, (mem_Icc.mp hp).2⟩)
    subst p
    rw [show ((0 : ℕ) : ℝ)=0 by simp, scaled_zero_nonpos hP le_rfl, zero_mul]

theorem active_target_unit {n g q : ℕ} (hg : 0 < g) (hq : q.Coprime n)
    (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (B33FrozenData.U n))
    (de : ℕ×ℕ) (hd : rowLam n g E q de.1 ≠ 0) (he : rowLam n g E q de.2 ≠ 0) :
    (n/g).Coprime (q*de.1.lcm de.2) := by
  have hdu := rowLam_target_coprime hg hq E hE hd
  have heu := rowLam_target_coprime hg hq E hE he
  exact B33CoherentFirstZero.target_coprime_period_of_rows hdu heu

theorem le_tau_mul_totient (d : ℕ) (hd : 0 < d) :
    (d : ℝ) ≤ B33MovingBoundaryMass.tau d*(d.totient : ℝ) := by
  have hnat : d ≤ d.divisors.card*d.totient := by
    calc
      d = ∑ r ∈ d.divisors, r.totient := (Nat.sum_totient d).symm
      _ ≤ ∑ _r ∈ d.divisors, d.totient := by
        apply sum_le_sum
        intro r hr
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hd)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))
      _ = _ := by simp
  unfold B33MovingBoundaryMass.tau
  exact_mod_cast hnat

theorem inverse_totient_le {d : ℕ} {R K : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hRd : R ≤ d)
    (hcap : B33MovingBoundaryMass.tau d ≤ K) : (d.totient : ℝ)⁻¹ ≤ K/R := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hprod := mul_le_mul_of_nonneg_right hcap hφ.le
  have hdprod := le_tau_mul_totient d hd
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ hφ hR).2
  linarith

end
end B33LargeSharedSource

end

section

namespace B33SharedSlabUniversal

open Real
noncomputable section

theorem universal_budget {P Y Q R S W F : ℝ}
    (hP : 0<P) (hY : 0<Y) (hQ : 0<Q) (hR : 1≤R) (hS : 1≤S)
    (hW : 1≤W) (hF : 1≤F)
    (hShared : Y≤Q*S*W) (hNear : (Q*R)^2≤P*Y*W) :
    (8*Q*R^2/S)*Y*((1+Y/(Q*S))*(1+2*P*S/(Q*R^2))+
      (3*F^2/R)*(1+Y/Q)*(1+P/(Q*R)))≤
        96*F^2*W^3*(P*Y+Q*R*Y) := by
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hS₀ : 0<S := zero_lt_one.trans_le hS
  have hW₀ : 0≤W := zero_le_one.trans hW
  have hF₀ : 0≤F := zero_le_one.trans hF
  let z := Y/(Q*S)
  let U := P*Y
  let V := Q*R*Y
  let K := F^2*W^3
  have hz₀ : 0≤z := by dsimp only [z]; positivity
  have hz : z≤W := (div_le_iff₀ (mul_pos hQ hS₀)).2 (by nlinarith [hShared])
  have hF₂ : 1≤F^2 := one_le_pow₀ hF
  have hW₁ : W≤W^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hW (show 1≤3 by decide))
  have hW₂ : W^2≤W^3 := pow_le_pow_right₀ hW (by decide : 2≤3)
  have hW₃ : 1≤W^3 := one_le_pow₀ hW
  have hK₀ : 0≤K := by dsimp only [K]; positivity
  have hKW₃ : W^3≤K := by
    dsimp only [K]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hF₂ (pow_nonneg hW₀ 3)
  have hK₁ : 1≤K := hW₃.trans hKW₃
  have hKW : W≤K := hW₁.trans hKW₃
  have hKW₂ : W^2≤K := hW₂.trans hKW₃
  have hKF : F^2≤K := by
    dsimp only [K]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hW₃ (sq_nonneg F)
  have hKFW : F^2*W≤K := by
    dsimp only [K]
    exact mul_le_mul_of_nonneg_left hW₁ (sq_nonneg F)
  have hU : 0≤U := by dsimp only [U]; positivity
  have hV : 0≤V := by dsimp only [V]; positivity
  have hdiv (a : ℝ) (ha : 0≤a) : a/S≤a := by
    exact (div_le_iff₀ hS₀).2 (by nlinarith)
  have h1 : Q*R^2*Y/S≤K*U := calc
    _ = (Q*R)^2*z := by dsimp only [z]; field_simp <;> ring
    _ ≤ (U*W)*W := mul_le_mul (by simpa only [U] using hNear) hz hz₀ (by positivity)
    _ = U*W^2 := by ring
    _ ≤ K*U := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hKW₂ hU
  have h2 : R^2*Y^2/S^2≤K*U := calc
    _ = (Q*R)^2*z^2 := by dsimp only [z]; field_simp <;> ring
    _ ≤ (U*W)*W^2 := mul_le_mul (by simpa only [U] using hNear)
      (pow_le_pow_left₀ hz₀ hz 2) (by positivity) (by positivity)
    _ = U*W^3 := by ring
    _ ≤ K*U := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hKW₃ hU
  have h3 : U≤K*U := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ hU
  have h4 : P*Y^2/(Q*S)≤K*U := calc
    _ = U*z := by dsimp only [U,z]; field_simp <;> ring
    _ ≤ U*W := mul_le_mul_of_nonneg_left hz hU
    _ ≤ K*U := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hKW hU
  have h5 : F^2*Q*R*Y/S≤K*V := calc
    _ = F^2*(V/S) := by dsimp only [V]; ring
    _ ≤ F^2*V := mul_le_mul_of_nonneg_left (hdiv V hV) (sq_nonneg F)
    _ ≤ K*V := mul_le_mul_of_nonneg_right hKF hV
  have h6 : F^2*R*Y^2/S≤K*V := calc
    _ = (F^2*V)*z := by dsimp only [V,z]; field_simp <;> ring
    _ ≤ (F^2*V)*W := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ K*V := by nlinarith only [mul_le_mul_of_nonneg_right hKFW hV]
  have h7 : F^2*P*Y/S≤K*U := calc
    _ = F^2*(U/S) := by dsimp only [U]; ring
    _ ≤ F^2*U := mul_le_mul_of_nonneg_left (hdiv U hU) (sq_nonneg F)
    _ ≤ K*U := mul_le_mul_of_nonneg_right hKF hU
  have h8 : F^2*P*Y^2/(Q*S)≤K*U := calc
    _ = (F^2*U)*z := by dsimp only [U,z]; field_simp <;> ring
    _ ≤ (F^2*U)*W := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ K*U := by nlinarith only [mul_le_mul_of_nonneg_right hKFW hU]
  have he : (8*Q*R^2/S)*Y*((1+Y/(Q*S))*(1+2*P*S/(Q*R^2))+
      (3*F^2/R)*(1+Y/Q)*(1+P/(Q*R)))=
      8*(Q*R^2*Y/S)+8*(R^2*Y^2/S^2)+16*U+16*(P*Y^2/(Q*S))+
      24*(F^2*Q*R*Y/S)+24*(F^2*R*Y^2/S)+24*(F^2*P*Y/S)+24*(F^2*P*Y^2/(Q*S)) := by
    dsimp only [U]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ 96*K*(U+V) := by
      nlinarith only [h1,h2,h3,h4,h5,h6,h7,h8,mul_nonneg hK₀ hV]
    _ = _ := by dsimp only [K,U,V]; ring

end
end B33SharedSlabUniversal

end

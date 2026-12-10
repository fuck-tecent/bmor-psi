import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared16
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared18
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared21
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared22
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared23

section

namespace B33OriginalLargeShared

open Finset Real B33OriginalSourceSlab B33OriginalPairGrouping B33OriginalRowGrouping
open B33LargeSharedSource B33WeightedLargeShared B33OriginalCofactorSupport
open B33OriginalWindowScale B33UniformDivisorCap B33FineAtCommonRectangle
open B33NatPairPoisson B33WindowDilation B33PositivePrimeWindow B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

def actualLabels (n g : ℕ) (E : ℕ → Finset ℕ) (D : Finset ℕ)
    (Sidx : ℕ → Finset ℕ) (q : ℕ) : Finset (ℕ×ℕ) :=
  ((D ×ˢ D).filter (fun de => de.1.gcd de.2 ∈ Sidx q)).filter
    (fun de => rowLam n g E q de.1 ≠ 0 ∧ rowLam n g E q de.2 ≠ 0)

theorem original_slab_reindex (n g P : ℕ) (hP : (0:ℝ) < P)
    (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ)
    (hs : ∀ q ∈ Qidx,∀ s ∈ Sidx q,0 < s) :
    originalSlab n g E D X Qidx Sidx (P:ℝ) hP=
      ∑ q ∈ Qidx,∑ de ∈ actualLabels n g E D Sidx q,
        (rowLam n g E q de.1*star (rowLam n g E q de.2))*
          (∑ p ∈ Ioc 0 (4*P),window primeWindow (P:ℝ) hP (p:ℝ)*
            B33OriginalFineSquare.cofactorPair X g (U n) q (n/g) p de.1 de.2) := by
  unfold originalSlab
  apply sum_congr rfl
  intro q hq
  rw [active_slab_reindex n g q E D (Sidx q) (hs q hq)
    (fun d e => ∑ p ∈ primeRange (P:ℝ),window primeWindow (P:ℝ) hP (p:ℝ)*
      B33OriginalFineSquare.cofactorPair X g (U n) q (n/g) p d e),
    remove_zero_rows n g q E ((D ×ˢ D).filter (fun de => de.1.gcd de.2 ∈ Sidx q))
      (fun d e => ∑ p ∈ primeRange (P:ℝ),window primeWindow (P:ℝ) hP (p:ℝ)*
        B33OriginalFineSquare.cofactorPair X g (U n) q (n/g) p d e)]
  apply sum_congr rfl
  intro de _
  rw [prime_range_positive P hP]

theorem original_large_shared_bound {n g Q R S P G j k : ℕ}
    (hn : 1 ≤ n) (hg : 0 < g) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hP : (0:ℝ) < P) (hRn : 2*R ≤ n)
    (E : ℕ → Finset ℕ) (hE : ∀ q,E q ⊆ Ioc 0 (U n))
    (D Qidx : Finset ℕ) (hD : D ⊆ Ico R (2*R))
    (hQsmall : Qidx ⊆ smallPrimes n) (hQidx : Qidx ⊆ Ico Q (2*Q))
    (Sidx : ℕ → Finset ℕ) (hSidx : ∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S))
    (Y W : ℝ) (hY : 0 < Y) (hW : 1 ≤ W)
    (hscale : ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y)
    (hShared : Y ≤ (Q:ℝ)*S*W) (hNear : ((Q:ℝ)*R)^2 ≤ (P:ℝ)*Y*W) :
    ‖originalSlab n g E D (cofactorBox n g G j k) Qidx Sidx (P:ℝ) hP‖ ≤
      98304*(divisorCap n:ℝ)^4*W^3*((P:ℝ)*Y+(Q:ℝ)*R*Y) := by
  obtain ⟨l,Len,hX,hEnd,hLen⟩ := interval_with_bounds hn hg hY.le hscale
  let labels := actualLabels n g E D Sidx
  have hLabels : ∀ q ∈ Qidx,labels q ⊆ B33LargeSharedMass.pairs R S := by
    intro q hq de hde
    obtain ⟨hde₁,_⟩ := mem_filter.mp hde
    obtain ⟨hdeD,hdeS⟩ := mem_filter.mp hde₁
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨hD (mem_product.mp hdeD).1,hD (mem_product.mp hdeD).2⟩,hSidx q hq hdeS⟩
  have hTarget : ∀ q ∈ Qidx,∀ de ∈ labels q,(n/g).Coprime (q*de.1.lcm de.2) := by
    intro q hq de hde
    obtain ⟨hd,he⟩ := (mem_filter.mp hde).2
    exact active_target_unit hg (B33FrozenGridReduction.small_specs (hQsmall hq)).2.2.2
      E (hE q) de hd he
  have hcap₁ : (1:ℝ) ≤ divisorCap n := by exact_mod_cast cap_one hn
  have hTau : ∀ u ∈ cofactorBox n g G j k,B33MovingBoundaryMass.tau u ≤ (divisorCap n:ℝ) := by
    intro u hu
    have hb := cofactor_box_bounds hn hu
    unfold B33MovingBoundaryMass.tau
    exact_mod_cast divisor_le_cap hb.1 hb.2
  have hφ : ∀ q ∈ Qidx,∀ de ∈ labels q,
      (de.1.totient:ℝ)⁻¹ ≤ (divisorCap n:ℝ)/(R:ℝ) ∧
      (de.2.totient:ℝ)⁻¹ ≤ (divisorCap n:ℝ)/(R:ℝ) := by
    intro q hq de hde
    have hds := mem_product.mp (mem_filter.mp (mem_filter.mp hde).1).1
    have hd := mem_Ico.mp (hD hds.1)
    have he := mem_Ico.mp (hD hds.2)
    have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
    constructor
    · apply inverse_totient_le (hR.trans_le hd.1) hR₀ (by exact_mod_cast hd.1)
      unfold B33MovingBoundaryMass.tau
      exact_mod_cast divisor_le_cap (hR.trans_le hd.1) (hd.2.le.trans hRn)
    · apply inverse_totient_le (hR.trans_le he.1) hR₀ (by exact_mod_cast he.1)
      unfold B33MovingBoundaryMass.tau
      exact_mod_cast divisor_le_cap (hR.trans_le he.1) (he.2.le.trans hRn)
  have hraw := weighted_slab_bound (n:=n) (V:=U n) (p₀:=0) (p₁:=4*P)
    (y₀:=l) (y₁:=l+Len) (Y:=4*Y) (M:=4*(P:ℝ)) hg hQ hR hS hcap₁
    (Nat.cast_nonneg (divisorCap n)) (by simpa only [Nat.add_sub_cancel_left] using hLen)
    (by push_cast; simp) E Qidx labels (cofactorBox n g G j k) (Ioc 0 (4*P))
    (fun p => window primeWindow (P:ℝ) hP (p:ℝ)) hQidx hLabels hTarget
    (by rw [hX]) (fun _ h => h) hTau
    (fun p _ => by rw [window_apply]; exact primeWindow_norm_le _) hφ
  have hbudget := B33SharedSlabUniversal.universal_budget
    (P:=4*(P:ℝ)) (Y:=4*Y) (Q:=(Q:ℝ)) (R:=(R:ℝ)) (S:=(S:ℝ))
    (W:=4*W) (F:=(divisorCap n:ℝ)) (by positivity) (by positivity)
    (by exact_mod_cast hQ) (by exact_mod_cast hR) (by exact_mod_cast hS)
    (by linarith only [hW]) hcap₁ (by nlinarith only [hShared])
    (by nlinarith only [hNear,show 0 ≤ (P:ℝ)*Y*W by positivity])
  rw [original_slab_reindex n g P hP E D (cofactorBox n g G j k) Qidx Sidx
    (fun q hq s hs => hS.trans_le (mem_Ico.mp (hSidx q hq hs)).1)]
  calc
    _ ≤ _ := hraw
    _ ≤ (divisorCap n:ℝ)^2*
        (96*(divisorCap n:ℝ)^2*(4*W)^3*(4*(P:ℝ)*(4*Y)+(Q:ℝ)*R*(4*Y))) :=
      mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
    _ ≤ _ := by
      have hpos : 0 ≤ (divisorCap n:ℝ)^4*W^3*((Q:ℝ)*R*Y) := by positivity
      nlinarith only [hpos]

end
end B33OriginalLargeShared

end

section

namespace B33OriginalLargeSharedN

open Finset Filter Real B33OriginalLargeShared B33OriginalScaleBudget
open B33ActualSourceLoss B33UniformDivisorCap B33OriginalSourceSlab B33FineAtCommonRectangle
open B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

theorem original_large_shared_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (g Q R S P G j c : ℕ),0 < g → g ≤ n →
      0 < Q → 0 < R → 0 < S → ∀ (hP : (0:ℝ) < P),2*R ≤ n →
      ∀ (E : ℕ → Finset ℕ),(∀ q,E q ⊆ Ioc 0 (U n)) →
      ∀ (D Qidx : Finset ℕ),D ⊆ Ico R (2*R) →
      Qidx ⊆ smallPrimes n → Qidx ⊆ Ico Q (2*Q) →
      ∀ (Sidx : ℕ → Finset ℕ),(∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ Y Cprod : ℝ,0 < Y → 0 ≤ Cprod →
      ((2^j:ℕ):ℝ) ≤ (g:ℝ)*Y →
      Y ≤ (Q:ℝ)*S*(B33RHKernelMain.L n)^k →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^k) ≤ (P:ℝ)*Y →
      (P:ℝ)*Y ≤ Cprod*(n:ℝ)/(g:ℝ) →
      (R:ℝ) ≤ (U n:ℝ)/(g:ℝ) →
      (P:ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖originalSlab n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP‖ ≤
        2*Cprod*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
  filter_upwards [eventually_cap_log_power 6 (3*k+4) (C:=98304) (s:=1/1024)
      (by norm_num) (by norm_num),eventually_ge_atTop (2:ℕ)] with n hcap hn
  intro g Q R S P G j c hg hgN hQ hR hS hP hRn E hE D Qidx hD hQsmall hQidx
    Sidx hSidx Y Cprod hY hCprod hscale hShared hprodLower hprod hRmax hPmax hQmax
  let L := B33RHKernelMain.L n
  have hL : 1 ≤ L := by dsimp only [L,B33RHKernelMain.L]; linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hW : 1 ≤ L^k := one_le_pow₀ hL
  have hτ : B33MovingBoundaryMass.tau g ≤ (divisorCap n:ℝ) := by
    unfold B33MovingBoundaryMass.tau
    exact_mod_cast divisor_le_cap hg hgN
  have hτ₀ : 0 ≤ B33MovingBoundaryMass.tau g := by unfold B33MovingBoundaryMass.tau; positivity
  have hLoss : 98304*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^4*L^(3*k+4) ≤
      (n:ℝ)^(1/1024:ℝ) := calc
    _ ≤ 98304*(divisorCap n:ℝ)^2*(divisorCap n:ℝ)^4*L^(3*k+4) := by gcongr
    _ = 98304*(divisorCap n:ℝ)^6*L^(3*k+4) := by ring
    _ ≤ _ := hcap
  have hN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hN
  have hUmax : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hRpow : (R:ℝ) ≤ (n:ℝ)^(1/16:ℝ)/(g:ℝ) :=
    hRmax.trans (div_le_div_of_nonneg_right hUmax (Nat.cast_nonneg _))
  have hNear := near_original_scale hn₀ hP.le hY.le (Nat.cast_nonneg Q) (Nat.cast_nonneg R)
    (show (1:ℝ) ≤ g by exact_mod_cast hg) (zero_lt_one.trans_le hW) hQmax hRpow hprodLower
  have hzero := original_large_shared_bound (G:=G) (j:=j) (k:=c)
    (show 1 ≤ n by omega) hg hQ hR hS hP hRn
    E hE D Qidx hD hQsmall hQidx Sidx hSidx Y (L^k) hY hW hscale hShared hNear
  have hmain := large_shared_N_power hN hP.le hY.le (Nat.cast_nonneg Q) (Nat.cast_nonneg R)
    (show (1:ℝ) ≤ g by exact_mod_cast hg) (Nat.cast_nonneg (U n)) hCprod hprod hRmax
    hPmax hQmax hUmax
  have hLpow : (L^2)^2*(L^k)^3=L^(3*k+4) := by
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  calc
    _ ≤ (B33MovingBoundaryMass.tau g*L^2)^2*(Q:ℝ)*P*
        (98304*(divisorCap n:ℝ)^4*(L^k)^3*((P:ℝ)*Y+(Q:ℝ)*R*Y)) :=
      mul_le_mul_of_nonneg_left hzero (by positivity)
    _ = (98304*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^4*L^(3*k+4))*
        ((Q:ℝ)*P*((P:ℝ)*Y+(Q:ℝ)*R*Y)) := by
      rw [mul_pow]
      calc
        _ = (98304*(B33MovingBoundaryMass.tau g)^2*(divisorCap n:ℝ)^4*
            ((L^2)^2*(L^k)^3))*((Q:ℝ)*P*((P:ℝ)*Y+(Q:ℝ)*R*Y)) := by ring
        _ = _ := by rw [hLpow]
    _ ≤ (n:ℝ)^(1/1024:ℝ)*(2*Cprod*(n:ℝ)^(2-1/512:ℝ)/(g:ℝ)) :=
      mul_le_mul hLoss hmain (by positivity) (by positivity)
    _ = 2*Cprod*((n:ℝ)^(1/1024:ℝ)*(n:ℝ)^(2-1/512:ℝ))/(g:ℝ) := by ring
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num

end
end B33OriginalLargeSharedN

end

section

namespace B33OriginalActiveGeometry

open Finset Filter Real B33OriginalNonzeroN B33OriginalWindowScale B33OriginalBoxGeometry
open B33OriginalPairGrouping B33OriginalRowGrouping B33FineAtCommonRectangle B33FrozenData
open B33ActualCornerData
open scoped Classical
noncomputable section

theorem active_budgets {n g q s R S : ℕ} (hg : 0 < g) (hR : 0 < R) (hS : 0 < S)
    (E : ℕ → Finset ℕ) (hE : E q ⊆ Ioc 0 (U n)) (D : Finset ℕ)
    (hD : D ⊆ Ico R (2*R)) (hs : s ∈ Ico S (2*S))
    {p : ℕ×ℕ} (hp : p ∈ activePairs n g q s E D) :
    g ≤ U n ∧ R ≤ U n/g ∧ S ≤ U n/g ∧ S*shortScale R S ≤ U n/g := by
  have hr := (pairLam_rows_nonzero E (mem_filter.mp hp).2).1
  have hdpos := row_d_pos E hE hr
  have hdU : s*p.1 ≤ U n/g := by
    apply (Nat.le_div_iff_mul_le hg).2
    have hh := (mem_Ioc.mp (hE (rowLam_support E hr).1)).2
    simpa only [mul_comm] using hh
  have hdD := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hd := hD hdD
  have ht : 0 < p.1 := by
    by_contra hn
    have hz : p.1=0 := by omega
    rw [hz,mul_zero] at hdpos
    omega
  exact ⟨rowLam_common_le_U E hE hdpos hr,(mem_Ico.mp hd).1.trans hdU,
    (mem_Ico.mp hs).1.trans ((Nat.le_mul_of_pos_right s ht).trans hdU),
    shortScale_budget hS hs hd ht rfl hdU⟩

private theorem eventually_cutoff_sizes :
    ∀ᶠ n : ℕ in atTop,2*U n ≤ n ∧
      ∀ Q S : ℕ,(Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) → S ≤ U n → 4*Q*S ≤ n := by
  filter_upwards [B33LogPower.eventually_log_le_rpow 0
      (s:=15/16) (c:=1/2) (by norm_num) (by norm_num),
    B33LogPower.eventually_log_le_rpow 0
      (s:=1/2) (c:=1/4) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with n htwo hfour hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hU : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have htwo' : 2 ≤ (n:ℝ)^(15/16:ℝ) := by
    simp only [pow_zero] at htwo
    linarith only [htwo]
  have hfour' : 4 ≤ (n:ℝ)^(1/2:ℝ) := by
    simp only [pow_zero] at hfour
    linarith only [hfour]
  have htwoU : (2:ℝ)*(U n:ℝ) ≤ n := calc
    _ ≤ 2*(n:ℝ)^(1/16:ℝ) := by gcongr
    _ ≤ (n:ℝ)^(15/16:ℝ)*(n:ℝ)^(1/16:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  refine ⟨by exact_mod_cast htwoU,?_⟩
  intro Q S hQ hS
  have hS' : (S:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := (by exact_mod_cast hS : (S:ℝ) ≤ U n).trans hU
  have hQS : (Q:ℝ)*S ≤ (n:ℝ)^(1/2:ℝ) := calc
    _ ≤ (n:ℝ)^(7/16:ℝ)*(n:ℝ)^(1/16:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  have hbound : (4:ℝ)*(Q:ℝ)*S ≤ n := calc
    _ ≤ 4*(n:ℝ)^(1/2:ℝ) := by nlinarith only [hQS]
    _ ≤ (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) := by gcongr
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  exact_mod_cast hbound

theorem eventually_active_inputs :
    ∀ᶠ n : ℕ in atTop,∀ (g q s Q R S G j c : ℕ),0 < g → 0 < R → 0 < S →
      ∀ (E : ℕ → Finset ℕ),E q ⊆ Ioc 0 (U n) →
      ∀ (D : Finset ℕ),D ⊆ Ico R (2*R) → s ∈ Ico S (2*S) →
      (activePairs n g q s E D).Nonempty → (cofactorBox n g G j c).Nonempty →
      (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      g ≤ U n ∧ R ≤ U n/g ∧ 4*Q*S ≤ n ∧ 2*R ≤ n ∧
      (S:ℝ)*shortScale R S ≤ (U n:ℝ)/(g:ℝ) ∧
      1 ≤ physicalScale g j ∧ physicalScale g j ≤ n ∧ (U n:ℝ)^2 ≤ physicalScale g j := by
  filter_upwards [eventually_cutoff_sizes,eventually_physicalScale_bounds] with n hsizes hwindow
  intro g q s Q R S G j c hg hR hS E hE D hD hs hpair hX hQ
  obtain ⟨p,hp⟩ := hpair
  obtain ⟨hgU,hRU,hSU,hST⟩ := active_budgets hg hR hS E hE D hD hs hp
  have hRUn : R ≤ U n := hRU.trans (Nat.div_le_self _ _)
  have hSUn : S ≤ U n := hSU.trans (Nat.div_le_self _ _)
  have hSTreal : (S:ℝ)*shortScale R S ≤ (U n:ℝ)/(g:ℝ) := by
    have hh : (S:ℝ)*shortScale R S ≤ ((U n/g:ℕ):ℝ) := by exact_mod_cast hST
    exact hh.trans (Nat.cast_div_le (α:=ℝ) (m:=U n) (n:=g))
  exact ⟨hgU,hRU,hsizes.2 Q S hQ hSUn,
    (Nat.mul_le_mul_left 2 hRUn).trans hsizes.1,hSTreal,hwindow g G j c hg hgU hX⟩

end
end B33OriginalActiveGeometry

end

section

namespace B33OriginalPhysicalSlabN

open Finset Filter Real B33OriginalSmallSlabN B33OriginalLargeSharedN B33OriginalActiveGeometry
open B33OriginalSourceSlab B33OriginalPairGrouping B33OriginalRowGrouping B33OriginalWindowScale
open B33FineAtCommonRectangle B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

private theorem slab_empty_box (n g : ℕ) (E : ℕ → Finset ℕ) (D Qidx : Finset ℕ)
    (Sidx : ℕ → Finset ℕ) (P : ℝ) (hP : 0 < P) :
    originalSlab n g E D ∅ Qidx Sidx P hP=0 := by
  simp only [originalSlab,B33OriginalFineSquare.cofactorPair,sum_empty,
    sum_const_zero,mul_zero]

private theorem slab_empty_pairs (n g : ℕ) (E : ℕ → Finset ℕ) (D X Qidx : Finset ℕ)
    (Sidx : ℕ → Finset ℕ) (P : ℝ) (hP : 0 < P)
    (he : ∀ q ∈ Qidx,∀ s ∈ Sidx q,activePairs n g q s E D=∅) :
    originalSlab n g E D X Qidx Sidx P hP=0 := by
  unfold originalSlab
  apply sum_eq_zero
  intro q hq
  apply sum_eq_zero
  intro s hs
  rw [he q hq s hs,sum_empty]

set_option maxHeartbeats 800000 in

theorem original_physical_slab_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (Q S R G j c : ℕ),0 < Q → 0 < S → 0 < R →
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ),(∀ q,E q ⊆ Ioc 0 (U n)) →
      ∀ (D : Finset ℕ),D ⊆ Ico R (2*R) →
      ∀ (Qidx : Finset ℕ) (Sidx : ℕ → Finset ℕ),Qidx ⊆ smallPrimes n →
      Qidx ⊆ Ico Q (2*Q) → (∀ q ∈ Qidx,Sidx q ⊆ Ico S (2*S)) →
      ∀ (P : ℕ) (hP : (0:ℝ) < P) (Cprod : ℝ),0 ≤ Cprod →
      (n:ℝ)^(59/128-1/4096:ℝ) ≤ (P:ℝ) →
      (P:ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) → (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^k) ≤ (P:ℝ)*physicalScale g j →
      (P:ℝ)*physicalScale g j ≤ Cprod*(n:ℝ)/(g:ℝ) →
      (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P*
        ‖originalSlab n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP‖ ≤
        (2*Cprod+10*Cprod^2+1)*(n:ℝ)^(2-1/1024:ℝ)/(g:ℝ) := by
  filter_upwards [original_small_slab_N k,original_large_shared_N k,eventually_active_inputs,
    eventually_ge_atTop (2:ℕ)] with n hSmall hLarge hGeometry hn
  intro Q S R G j c hQ hS hR g hgd E hE D hD Qidx Sidx hQsmall hQidx hSidx
    P hP Cprod hCprod hPmin hPmax hQmax hprodLower hprod
  have hg := (B33OriginalCofactorSupport.common_divisor_bounds hgd).1
  have hgN := (B33OriginalCofactorSupport.common_divisor_bounds hgd).2
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  by_cases hX : (cofactorBox n g G j c).Nonempty
  · by_cases hPairs : ∃ q ∈ Qidx,∃ s ∈ Sidx q,(activePairs n g q s E D).Nonempty
    · obtain ⟨q,hq,s,hs,hpair⟩ := hPairs
      obtain ⟨hgU,hRU,hCn,hRn,hST,hY,hYN,hShort⟩ :=
        hGeometry g q s Q R S G j c hg hR hS E (hE q) D hD (hSidx q hq hs) hpair hX hQmax
      have hscale := physicalScale_covers g j hg
      by_cases hQS : (Q:ℝ)*S ≤ physicalScale g j
      · exact hSmall Q S R G j c hQ hS hR g hgd E hE D hD Qidx Sidx hQsmall hQidx hSidx
          hCn hRn P hP (physicalScale g j) Cprod hY hYN hCprod hscale hShort hST hQS
          hPmin hPmax hQmax hprodLower hprod
      · have hRreal : (R:ℝ) ≤ (U n:ℝ)/(g:ℝ) := by
          have hh : (R:ℝ) ≤ ((U n/g:ℕ):ℝ) := by exact_mod_cast hRU
          exact hh.trans (Nat.cast_div_le (α:=ℝ) (m:=U n) (n:=g))
        have hShared : physicalScale g j ≤ (Q:ℝ)*S*(B33RHKernelMain.L n)^k := calc
          _ ≤ (Q:ℝ)*S := (lt_of_not_ge hQS).le
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
        have hb := hLarge g Q R S P G j c hg hgN hQ hR hS hP hRn E hE D Qidx hD
          hQsmall hQidx Sidx hSidx (physicalScale g j) Cprod (zero_lt_one.trans_le hY)
          hCprod hscale hShared hprodLower hprod hRreal hPmax hQmax
        have hcoeff : 2*Cprod ≤ 2*Cprod+10*Cprod^2+1 := by nlinarith only [sq_nonneg Cprod]
        calc
          _ ≤ 2*Cprod*((n:ℝ)^(2-1/1024:ℝ)/(g:ℝ)) := by simpa only [mul_div_assoc] using hb
          _ ≤ (2*Cprod+10*Cprod^2+1)*((n:ℝ)^(2-1/1024:ℝ)/(g:ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = _ := by ring
    · have he : ∀ q ∈ Qidx,∀ s ∈ Sidx q,activePairs n g q s E D=∅ := by
        intro q hq s hs
        apply not_nonempty_iff_eq_empty.mp
        intro hh
        exact hPairs ⟨q,hq,s,hs,hh⟩
      rw [slab_empty_pairs n g E D (cofactorBox n g G j c) Qidx Sidx (P:ℝ) hP he,norm_zero,mul_zero]
      positivity
  · have hEmpty := not_nonempty_iff_eq_empty.mp hX
    rw [hEmpty,slab_empty_box,norm_zero,mul_zero]
    positivity

end
end B33OriginalPhysicalSlabN

end

section

namespace B33OriginalProductBoxes

open Finset Filter Real B33OriginalWindowScale B33OriginalCofactorSupport B33OriginalRowGrouping
open B33FineAtCommonRectangle B33FrozenData B33MixedConductorForm B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def productFloor (n k : ℕ) : ℕ := ⌊(n:ℝ)/(B33RHKernelMain.L n)^k⌋₊

theorem low_box_support {n g G j c P p u V : ℕ}
    (hp : p ∈ Ico P (2*P)) (hu : u ∈ cofactorBox n g G j c)
    (hlow : 4*P*(2^j) ≤ V) : p*(g*u) ≤ V := calc
  _ ≤ (2*P)*(2*(2^j)) := Nat.mul_le_mul (mem_Ico.mp hp).2.le (cofactor_box_dyadic hu).le
  _ = 4*P*(2^j) := by ring
  _ ≤ V := hlow

theorem product_upper_of_source {n g G j c q d P p u : ℕ} (hg : 0 < g)
    (E : ℕ → Finset ℕ) (hrow : rowLam n g E q d ≠ 0)
    (hp : p ∈ primeBox n q G j c) (hbin : p ∈ Ico P (2*P))
    (hu : u ∈ cofactorBox n g G j c) :
    (P:ℝ)*physicalScale g j ≤ (n:ℝ)/(g:ℝ) := by
  have hcommon := (rowLam_support E hrow).2
  have huB := (mem_filter.mp (mem_filter.mp hu).1).1
  have huL := (mem_filter.mp (mem_filter.mp hu).1).2
  have huC := (mem_filter.mp hu).2
  have hu₀ : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp huB).1
  have hA := Nat.log2_self_le (Nat.mul_pos hg hu₀).ne'
  rw [huL] at hA
  have hIncl : includes n q p (g*u) := by
    apply inside_of_cell
    rw [huC]
    exact (mem_filter.mp hp).2
  have hBand : u ∈ B33FrozenGridMasks.band n (g*d) := by
    change u ∈ Ioc (B2 n/common n (g*d)) (B3 n/common n (g*d))
    rw [hcommon]
    exact huB
  have hSharp : B33FrozenGridMasks.sharp n q (g*d) p u := by
    refine ⟨hBand,?_⟩
    simpa only [hcommon] using hIncl
  have hprod : p*(g*u) < n := by
    simpa only [hcommon] using B33FrozenGridMasks.sharp_lt hSharp
  have hPA : P*(2^j) ≤ n := (Nat.mul_le_mul (mem_Ico.mp hbin).1 hA).trans hprod.le
  unfold physicalScale
  calc
    _ = ((P:ℝ)*((2^j:ℕ):ℝ))/(g:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hPA) (Nat.cast_nonneg _)

theorem retained_lower {g P j V : ℕ} (hg : 0 < g) (hkeep : V < 4*P*(2^j)) :
    (V:ℝ)/(4*(g:ℝ)) < (P:ℝ)*physicalScale g j := by
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg
  have hv : (V:ℝ) < 4*(P:ℝ)*((2^j:ℕ):ℝ) := by exact_mod_cast hkeep
  unfold physicalScale
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 4*(g:ℝ))).2
  calc
    _ < 4*(P:ℝ)*((2^j:ℕ):ℝ) := hv
    _ = _ := by field_simp <;> ring

theorem eventually_retained_product_lower (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (g P j : ℕ),0 < g → productFloor n k < 4*P*(2^j) →
      (n:ℝ)/((g:ℝ)*(B33RHKernelMain.L n)^(k+1)) ≤ (P:ℝ)*physicalScale g j := by
  have hlog : ∀ᶠ n : ℕ in atTop,7 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 7
  filter_upwards [B33LogPower.eventually_log_le_rpow k
      (s:=1) (c:=1/2) (by norm_num) (by norm_num),hlog,eventually_ge_atTop (2:ℕ)]
    with n hsmall hlog hn
  intro g P j hg hkeep
  let L := B33RHKernelMain.L n
  have hL : 8 ≤ L := by dsimp only [L,B33RHKernelMain.L]; linarith only [hlog]
  have hL₀ : 0 < L := by linarith only [hL]
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htwo : 2 ≤ (n:ℝ)/L^k := by
    apply (le_div_iff₀ (pow_pos hL₀ k)).2
    simp only [Real.rpow_one] at hsmall
    change L^k ≤ (1/2)*(n:ℝ) at hsmall
    linarith only [hsmall]
  have hfloor : (n:ℝ)/L^k/2 ≤ (productFloor n k:ℝ) := B33ScaleFacts.floor_ge_half htwo
  have hfrac : (n:ℝ)/(8*(g:ℝ)*L^k) ≤ (productFloor n k:ℝ)/(4*(g:ℝ)) := by
    convert div_le_div_of_nonneg_right hfloor (by positivity : 0 ≤ 4*(g:ℝ)) using 1 <;>
      field_simp <;> ring
  have hden : 8*(g:ℝ)*L^k ≤ (g:ℝ)*L^(k+1) := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (g:ℝ)*L^k)]
  calc
    _ ≤ (n:ℝ)/(8*(g:ℝ)*L^k) :=
      div_le_div_of_nonneg_left hn₀.le (by positivity) hden
    _ ≤ (productFloor n k:ℝ)/(4*(g:ℝ)) := hfrac
    _ ≤ _ := (retained_lower hg hkeep).le

end
end B33OriginalProductBoxes

end

section

namespace B33OriginalSourceSupport

open Finset Filter Real B33OriginalProductBoxes B33OriginalFirstCauchy
open B33OriginalRowGrouping B33FirstCauchyFine B33FineAtCommonRectangle
open B33MobiusNormalization B33UnitFineReference B33CenteredMixed B33FrozenData
open scoped Classical
noncomputable section

private theorem exists_term {α : Type*} (s : Finset α) (f : α → ℂ)
    (h : (∑ a ∈ s,f a) ≠ 0) : ∃ a ∈ s,f a ≠ 0 := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro a ha
  by_cases hf : f a=0
  · exact hf
  · exact False.elim (hn ⟨a,ha,hf⟩)

theorem source_nonzero_witness (n g G j c P : ℕ) (Qidx D : Finset ℕ)
    (E : ℕ → Finset ℕ) (hsource : source n g G j c P Qidx D E ≠ 0) :
    ∃ q ∈ Qidx,∃ p ∈ Ico P (2*P),p ∈ primeBox n q G j c ∧
      ∃ d ∈ D,∃ u ∈ cofactorBox n g G j c,rowLam n g E q d ≠ 0 := by
  obtain ⟨z,hz,hz₀⟩ := exists_term (Qidx ×ˢ Ico P (2*P))
    (fun z => beta n g G j c z.1 z.2*
      fineRow D (cofactorBox n g G j c) g (U n) (fun _ => n/g) (rowLam n g E) z) hsource
  have hb := (mul_ne_zero_iff.mp hz₀).1
  have hf := (mul_ne_zero_iff.mp hz₀).2
  have hp : z.2 ∈ primeBox n z.1 G j c := by
    by_contra hn
    exact hb (by simp only [beta,hn,ite_false])
  change (∑ d ∈ D,∑ u ∈ cofactorBox n g G j c,
    rowLam n g E z.1 d*shortWeight (U n) g u*unitFine z.1 d (n/g) z.2 u) ≠ 0 at hf
  obtain ⟨d,hd,hd₀⟩ := exists_term D (fun d => ∑ u ∈ cofactorBox n g G j c,
    rowLam n g E z.1 d*shortWeight (U n) g u*unitFine z.1 d (n/g) z.2 u) hf
  obtain ⟨u,hu,hu₀⟩ := exists_term (cofactorBox n g G j c)
    (fun u => rowLam n g E z.1 d*shortWeight (U n) g u*unitFine z.1 d (n/g) z.2 u) hd₀
  exact ⟨z.1,(mem_product.mp hz).1,z.2,(mem_product.mp hz).2,hp,d,hd,u,hu,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hu₀).1).1⟩

theorem eventually_marker_bounds :
    ∀ᶠ n : ℕ in atTop,∀ (P Q p q : ℕ),p ∈ largePrimes n → p ∈ Ico P (2*P) →
      q ∈ smallPrimes n → q ∈ Ico Q (2*Q) →
      (n:ℝ)^(59/128-1/4096:ℝ) ≤ P ∧ (Q:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := by
  filter_upwards [B33LogPower.eventually_log_le_rpow 0
    (s:=1/4096) (c:=1/2) (by norm_num) (by norm_num),eventually_ge_atTop (2:ℕ)]
    with n hconst hn
  intro P Q p q hp hPbin hq hQbin
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htwo : 2 ≤ (n:ℝ)^(1/4096:ℝ) := by
    simp only [pow_zero] at hconst
    linarith only [hconst]
  have hpBig : (n:ℝ)^(59/128:ℝ) < p := by
    have hfloor := Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))
    have hpN : big n+1 ≤ p := (B33FrozenGridReduction.large_specs hp).2.2.1
    exact hfloor.trans_le (by exact_mod_cast hpN)
  have hpUpper : (p:ℝ) < 2*(P:ℝ) := by exact_mod_cast (mem_Ico.mp hPbin).2
  have hneed : 2*(n:ℝ)^(59/128-1/4096:ℝ) ≤ (n:ℝ)^(59/128:ℝ) := calc
    _ ≤ (n:ℝ)^(1/4096:ℝ)*(n:ℝ)^(59/128-1/4096:ℝ) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  constructor
  · linarith only [hneed,hpBig,hpUpper]
  · have hQq : (Q:ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hQbin).1
    have hqsmall : (q:ℝ) ≤ small n := by exact_mod_cast (B33FrozenGridReduction.small_specs hq).2.2.1
    exact hQq.trans (hqsmall.trans (Nat.floor_le (by positivity)))

end
end B33OriginalSourceSupport

end

section

namespace B33OriginalSourceBoxN

open Finset Filter Real B33OriginalPhysicalSlabN B33OriginalSourceSupport B33OriginalProductBoxes
open B33OriginalFirstCauchy B33OriginalVarianceSource B33OriginalDyadicSource B33OriginalSourceSlab
open B33OriginalRowGrouping B33OriginalCofactorSupport B33OriginalWindowScale
open B33FineAtCommonRectangle B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000 in

theorem original_source_box_N (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (Q R G j c P : ℕ),0 < Q → 0 < R → 0 < P →
      ∀ (g : ℕ) (hgd : g ∈ n.divisors),
      ∀ (E : ℕ → Finset ℕ),(∀ q,E q ⊆ Ioc 0 (U n)) →
      ∀ (D Qidx : Finset ℕ),D ⊆ Ico R (2*R) → D ⊆ Ioc 0 n →
      Qidx ⊆ smallPrimes n → Qidx ⊆ Ico Q (2*Q) →
      (P:ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ) →
      productFloor n k < 4*P*(2^j) →
      ‖source n g G j c P Qidx D E‖ ≤ (n:ℝ)^(1-1/4096:ℝ)/Real.sqrt (g:ℝ) := by
  filter_upwards [original_physical_slab_N (k+1),eventually_marker_bounds,
    eventually_retained_product_lower k,B33LogPower.eventually_log_le_rpow 1
      (s:=1/2048) (c:=1/39) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with n hSlab hMarker hProduct hlog hn
  intro Q R G j c P hQ hR hP g hgd E hE D Qidx hDbox hDn hQsmall hQidx hPmax hkeep
  have hg := (common_divisor_bounds hgd).1
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  by_cases hsrc : source n g G j c P Qidx D E=0
  · rw [hsrc,norm_zero]
    positivity
  obtain ⟨q,hq,p,hpbin,hp,d,hd,u,hu,hrow⟩ := source_nonzero_witness n g G j c P Qidx D E hsrc
  obtain ⟨hPmin,hQmax⟩ := hMarker P Q p q (mem_filter.mp hp).1 hpbin (hQsmall hq) (hQidx hq)
  have hprodUpper : (P:ℝ)*physicalScale g j ≤ (1:ℝ)*(n:ℝ)/(g:ℝ) := by
    simpa only [one_mul] using product_upper_of_source hg E hrow hp hpbin hu
  have hprodLower := hProduct g P j hg hkeep
  let X := cofactorBox n g G j c
  let Sall := allCommonFactors D
  let Sidx := fun i q : ℕ => Sall.filter (fun s => s ∈ box i)
  let A := (B33MovingBoundaryMass.tau g*(B33RHKernelMain.L n)^2)^2*(Q:ℝ)*P
  let B := (n:ℝ)^(2-1/1024:ℝ)/(g:ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAll : Sall ⊆ Ioc 0 n := commonFactors_subset n D hDn
  have hSplit : originalSlab n g E D X Qidx (fun _ => Sall) (P:ℝ) hPr=
      ∑ i ∈ indices n,originalSlab n g E D X Qidx (Sidx i) (P:ℝ) hPr :=
    original_slab_by_dyadic_s n g E D X Qidx (fun _ => Sall) (fun _ _ => hAll) (P:ℝ) hPr
  have hEach (i : ℕ) (hi : i ∈ indices n) :
      A*‖originalSlab n g E D X Qidx (Sidx i) (P:ℝ) hPr‖ ≤ 13*B := by
    have hb := hSlab Q (2^i) R G j c hQ (by positivity) hR g hgd E hE D hDbox Qidx
      (Sidx i) hQsmall hQidx (fun q _ s hs => (mem_filter.mp hs).2) P hPr 1 zero_le_one
      hPmin hPmax hQmax hprodLower hprodUpper
    have hC : 2*(1:ℝ)+10*1^2+1=13 := by norm_num
    simpa only [hC,mul_div_assoc] using hb
  have hMoment : A*‖originalSlab n g E D X Qidx (fun _ => Sall) (P:ℝ) hPr‖ ≤
      39*(B33RHKernelMain.L n)*B := by
    rw [hSplit]
    calc
      _ ≤ A*∑ i ∈ indices n,‖originalSlab n g E D X Qidx (Sidx i) (P:ℝ) hPr‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA
      _ = ∑ i ∈ indices n,A*‖originalSlab n g E D X Qidx (Sidx i) (P:ℝ) hPr‖ := mul_sum _ _ _
      _ ≤ ∑ _i ∈ indices n,13*B := sum_le_sum hEach
      _ = ((indices n).card:ℝ)*(13*B) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (3*B33RHKernelMain.L n)*(13*B) :=
        mul_le_mul_of_nonneg_right (indices_card (show 1 ≤ n by omega)) (by positivity)
      _ = _ := by ring
  have hFirst := first_cauchy_via_source (show 1 ≤ n by omega) hP g G j c Qidx D E
    (fun d hd => hR.trans_le (mem_Ico.mp (hDbox hd)).1) hQsmall hQidx
  have hFirst' : ‖source n g G j c P Qidx D E‖^2 ≤ 39*(B33RHKernelMain.L n)*B := by
    exact hFirst.trans hMoment
  have hLoss : 39*B33RHKernelMain.L n ≤ (n:ℝ)^(1/2048:ℝ) := by
    simp only [pow_one] at hlog
    linarith only [hlog]
  have hSq : ‖source n g G j c P Qidx D E‖^2 ≤ (n:ℝ)^(2-1/2048:ℝ)/(g:ℝ) := calc
    _ ≤ 39*(B33RHKernelMain.L n)*B := hFirst'
    _ ≤ (n:ℝ)^(1/2048:ℝ)*B := mul_le_mul_of_nonneg_right hLoss hB
    _ = ((n:ℝ)^(1/2048:ℝ)*(n:ℝ)^(2-1/1024:ℝ))/(g:ℝ) := by dsimp only [B]; ring
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg g),←Real.rpow_mul_natCast hn₀.le]
  norm_num at hSq ⊢
  exact hSq

end
end B33OriginalSourceBoxN

end

section

namespace B33OriginalProjectedBoxes

open Finset ArithmeticFunction B33OriginalDyadicSource B33OriginalFirstCauchy
open B33OriginalRowGrouping B33FirstCauchyFine B33FineAtCommonRectangle B33FrozenData
open B33CenteredMixed B33FrozenRectangles B33FineDispersionReduction B33FrozenGridReduction
open scoped Classical
noncomputable section

def qBox (n i : ℕ) : Finset ℕ := (smallPrimes n).filter (fun q => q ∈ box i)
def dBox (n g i : ℕ) : Finset ℕ := (Ioc 0 (U n/g)).filter (fun d => d ∈ box i)

theorem source_by_qd (n g G j c P : ℕ) (hn : 1 ≤ n) :
    source n g G j c P (smallPrimes n) (Ioc 0 (U n/g)) (actualE n)=
      ∑ iq ∈ indices n,∑ id ∈ indices n,
        source n g G j c P (qBox n iq) (dBox n g id) (actualE n) := by
  have hsmall : small n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  have hU : U n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
  have hQ : smallPrimes n ⊆ Ioc 0 n := by
    intro q hq
    have hs := small_specs hq
    exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.1.trans hsmall⟩
  have hD : Ioc 0 (U n/g) ⊆ Ioc 0 n := by
    intro d hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,
      ((mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)).trans hU⟩
  rw [source_by_dyadic_q n g G j c P (smallPrimes n) (Ioc 0 (U n/g)) hQ (actualE n)]
  apply sum_congr rfl
  intro iq _
  exact source_by_dyadic_d n g G j c P (qBox n iq) (Ioc 0 (U n/g)) hD (actualE n)

theorem original_cell_by_boxes (n G j c : ℕ) (hn : 1 ≤ n) :
    (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*
      ∑ e ∈ actualE n q,(moebius e:ℂ)*B33CoarseRectangleGRH.fineAt n q e G j c)=
      ∑ g ∈ n.divisors,∑ ip ∈ indices n,∑ iq ∈ indices n,∑ id ∈ indices n,
        source n g G j c (2^ip) (qBox n iq) (dBox n g id) (actualE n) := by
  calc
    _ = ∑ q ∈ smallPrimes n,∑ g ∈ n.divisors,
        (B33MovingBoundaryMass.tau g:ℂ)*(vonMangoldt q:ℂ)*
          ∑ p ∈ primeBox n q G j c,(vonMangoldt p:ℂ)*
            fineRow (Ioc 0 (U n/g)) (cofactorBox n g G j c) g (U n)
              (fun _ => n/g) (rowLam n g (actualE n)) (q,p) := by
      apply sum_congr rfl
      intro q hq
      rw [original_cell_by_common n q hn hq G j c,mul_sum]
      apply sum_congr rfl
      intro g _
      ring
    _ = ∑ g ∈ n.divisors,∑ q ∈ smallPrimes n,
        (B33MovingBoundaryMass.tau g:ℂ)*(vonMangoldt q:ℂ)*
          ∑ p ∈ primeBox n q G j c,(vonMangoldt p:ℂ)*
            fineRow (Ioc 0 (U n/g)) (cofactorBox n g G j c) g (U n)
              (fun _ => n/g) (rowLam n g (actualE n)) (q,p) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro g _
      rw [full_prime_source_by_dyadic n g G j c (smallPrimes n) (Ioc 0 (U n/g)) (actualE n)]
      apply sum_congr rfl
      intro ip _
      exact source_by_qd n g G j c (2^ip) hn

private theorem reorder_cells (n G : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),F q e j c)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,F q e j c := by
  calc
    _ = ∑ q ∈ smallPrimes n,∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ e ∈ actualE n q,F q e j c := by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm

theorem projected_fine_by_boxes (n : ℕ) (hn : 1 ≤ n) :
    projectedSum n B33CoarseRectangleGRH.fineAt=
      (2:ℂ)*∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),∑ g ∈ n.divisors,
        ∑ ip ∈ indices n,∑ iq ∈ indices n,∑ id ∈ indices n,
          source n g (mesh n) j c (2^ip) (qBox n iq) (dBox n g id) (actualE n) := by
  unfold projectedSum
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  change (∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,(vonMangoldt q:ℂ)*(moebius e:ℂ)*
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),B33CoarseRectangleGRH.fineAt n q e (mesh n) j c)=_
  simp only [mul_sum]
  rw [reorder_cells n (mesh n) (fun q e j c =>
    (vonMangoldt q:ℂ)*(moebius e:ℂ)*B33CoarseRectangleGRH.fineAt n q e (mesh n) j c)]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  have hh := original_cell_by_boxes n (mesh n) j c hn
  simpa only [mul_sum,mul_assoc] using hh

end
end B33OriginalProjectedBoxes

end

section

namespace B33RetainedMiddleN

open Finset Filter Real B33OriginalSourceBoxN B33OriginalProjectedBoxes B33OriginalProductBoxes
open B33OriginalFirstCauchy B33OriginalDyadicSource B33OriginalRowGrouping B33UniformDivisorCap
open B33ActualSourceLoss B33FrozenData B33CenteredMixed B33FrozenRectangles B33FrozenGridReduction
open scoped Classical
noncomputable section

def retainedMiddle (n k : ℕ) : ℂ :=
  (2:ℂ)*∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),∑ g ∈ n.divisors,
    ∑ ip ∈ indices n,∑ iq ∈ indices n,∑ id ∈ indices n,
      if productFloor n k < 4*(2^ip)*(2^j) ∧
          (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ)) then
        source n g (mesh n) j c (2^ip) (qBox n iq) (dBox n g id) (actualE n) else 0

private theorem uniform_sum (s : Finset ℕ) (f : ℕ → ℂ) {K : ℝ}
    (hf : ∀ i ∈ s,‖f i‖ ≤ K) : ‖∑ i ∈ s,f i‖ ≤ (s.card:ℝ)*K := by
  calc
    _ ≤ ∑ i ∈ s,‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s,K := sum_le_sum hf
    _ = _ := by rw [sum_const,nsmul_eq_mul]

set_option maxHeartbeats 1000000 in

theorem retained_middle_power (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,‖retainedMiddle n k‖ ≤ (n:ℝ)^(1-1/8192:ℝ) := by
  filter_upwards [original_source_box_N k,eventually_cap_log_power 1 74
      (C:=1944) (s:=1/8192) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with n hBox hLoss hn
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  let B := (n:ℝ)^(1-1/4096:ℝ)
  let f := fun j c g ip iq id : ℕ =>
    if productFloor n k < 4*(2^ip)*(2^j) ∧
        (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ)) then
      source n g (mesh n) j c (2^ip) (qBox n iq) (dBox n g id) (actualE n) else 0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hLoss' : 1944*(divisorCap n:ℝ)*(B33RHKernelMain.L n)^74 ≤ (n:ℝ)^(1/8192:ℝ) := by
    simpa only [pow_one] using hLoss
  have hUn : U n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn₁) (by norm_num))
  have hTerm (j : ℕ) (hj : j ∈ dyadicRange n) (c : ℕ) (hc : c ∈ range (4*mesh n))
      (g : ℕ) (hg : g ∈ n.divisors) (ip : ℕ) (hip : ip ∈ indices n)
      (iq : ℕ) (hiq : iq ∈ indices n) (id : ℕ) (hid : id ∈ indices n) :
      ‖f j c g ip iq id‖ ≤ B := by
    by_cases hkeep : productFloor n k < 4*(2^ip)*(2^j) ∧
        (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ))
    · dsimp only [f]
      rw [if_pos hkeep]
      have hDbox : dBox n g id ⊆ Ico (2^id) (2*(2^id)) := fun d hd => (mem_filter.mp hd).2
      have hDn : dBox n g id ⊆ Ioc 0 n := by
        intro d hd
        have hh := mem_Ioc.mp (mem_filter.mp hd).1
        exact mem_Ioc.mpr ⟨hh.1,(hh.2.trans (Nat.div_le_self _ _)).trans hUn⟩
      have hb := hBox (2^iq) (2^id) (mesh n) j c (2^ip) (by positivity) (by positivity)
        (by positivity) g hg (actualE n) (actualE_subset n) (dBox n g id) (qBox n iq)
        hDbox hDn (fun q hq => (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2)
        hkeep.2 hkeep.1
      have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hg
      have hsqrt : 1 ≤ Real.sqrt (g:ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg₁
      exact hb.trans (div_le_self hB hsqrt)
    · dsimp only [f]
      rw [if_neg hkeep,norm_zero]
      exact hB
  have hSum :
      ‖∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),∑ g ∈ n.divisors,
          ∑ ip ∈ indices n,∑ iq ∈ indices n,∑ id ∈ indices n,f j c g ip iq id‖ ≤
        ((dyadicRange n).card:ℝ)*(((range (4*mesh n)).card:ℝ)*((n.divisors.card:ℝ)*
          (((indices n).card:ℝ)*(((indices n).card:ℝ)*(((indices n).card:ℝ)*B))))) := by
    apply uniform_sum
    intro j hj
    apply uniform_sum
    intro c hc
    apply uniform_sum
    intro g hg
    apply uniform_sum
    intro ip hip
    apply uniform_sum
    intro iq hiq
    apply uniform_sum
    intro id hid
    exact hTerm j hj c hc g hg ip hip iq hiq id hid
  have hgcard : (n.divisors.card:ℝ) ≤ (divisorCap n:ℝ) := by
    exact_mod_cast divisor_le_cap (show 0 < n by omega) le_rfl
  have hNorm : ‖retainedMiddle n k‖ ≤
      1944*(divisorCap n:ℝ)*(B33RHKernelMain.L n)^74*B := by
    dsimp only [retainedMiddle]
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
    change 2*‖∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),∑ g ∈ n.divisors,
      ∑ ip ∈ indices n,∑ iq ∈ indices n,∑ id ∈ indices n,f j c g ip iq id‖ ≤ _
    calc
      _ ≤ 2*(((dyadicRange n).card:ℝ)*(((range (4*mesh n)).card:ℝ)*((n.divisors.card:ℝ)*
          (((indices n).card:ℝ)*(((indices n).card:ℝ)*(((indices n).card:ℝ)*B)))))) :=
        mul_le_mul_of_nonneg_left hSum (by norm_num)
      _ ≤ 2*((3*B33RHKernelMain.L n)*((12*(B33RHKernelMain.L n)^70)*((divisorCap n:ℝ)*
          ((3*B33RHKernelMain.L n)*((3*B33RHKernelMain.L n)*((3*B33RHKernelMain.L n)*B)))))) := by
        have hI := indices_card hn₁
        have h₁ := mul_le_mul_of_nonneg_right hI hB
        have h₂ := mul_le_mul hI h₁ (by positivity) (by positivity)
        have h₃ := mul_le_mul hI h₂ (by positivity) (by positivity)
        have h₄ := mul_le_mul hgcard h₃ (by positivity) (by positivity)
        have h₅ := mul_le_mul (B33LowConductorSum.mesh_count n) h₄ (by positivity) (by positivity)
        have h₆ := mul_le_mul (B33LowConductorSum.dyadic_count hn₁) h₅ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 2)
      _ = _ := by ring
  calc
    _ ≤ 1944*(divisorCap n:ℝ)*(B33RHKernelMain.L n)^74*B := hNorm
    _ ≤ (n:ℝ)^(1/8192:ℝ)*B := mul_le_mul_of_nonneg_right hLoss' hB
    _ = _ := by dsimp only [B]; rw [←Real.rpow_add hn₀]; norm_num

end
end B33RetainedMiddleN

end

section

namespace B33DyadicSelectorSource

open Finset ArithmeticFunction B33OriginalProjectedBoxes B33OriginalDyadicSource
open B33DyadicFineSource B33DyadicCoarseTotal B33RetainedMiddleN
open B33OriginalRowGrouping B33OriginalFirstCauchy B33OriginalProductBoxes
open B33FrozenRectangles B33FrozenGridReduction B33FrozenData B33CenteredMixed
open scoped Classical
noncomputable section

def selectorRectangle (n : ℕ) (ε : ℕ → ℕ → ℂ) : ℂ :=
  (2:ℂ)*∑ ip ∈ indices n,∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),ε ip j*
    (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*
      B33DyadicCoarseRectangle.rectangleAt n q e (mesh n) j c (2^ip))

def selectorFine (n : ℕ) (ε : ℕ → ℕ → ℂ) : ℂ :=
  (2:ℂ)*∑ ip ∈ indices n,∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),ε ip j*
    (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*
      B33DyadicCoarseRectangle.fineAt n q e (mesh n) j c (2^ip))

private theorem reorder_cells (Q J C : Finset ℕ) (E : ℕ → Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ Q,∑ e ∈ E q,∑ j ∈ J,∑ c ∈ C,F q e j c)=
      ∑ j ∈ J,∑ c ∈ C,∑ q ∈ Q,∑ e ∈ E q,F q e j c := by
  calc
    _ = ∑ q ∈ Q,∑ j ∈ J,∑ c ∈ C,∑ e ∈ E q,F q e j c := by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm

private theorem weighted_cell_reorder (n : ℕ) (ε : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,(vonMangoldt q:ℂ)*(moebius e:ℂ)*
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),ε j*F q e j c)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),ε j*
        (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*F q e j c) := by
  simp only [mul_sum]
  rw [reorder_cells (smallPrimes n) (dyadicRange n) (range (4*mesh n)) (actualE n)
    (fun q e j c => (vonMangoldt q:ℂ)*(moebius e:ℂ)*(ε j*F q e j c))]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro e _
  ring

theorem coarse_cells (n : ℕ) (ε : ℕ → ℕ → ℂ) :
    selectorCoarse n ε=(2:ℂ)*∑ ip ∈ indices n,∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
      ε ip j*(∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*
        B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c (2^ip)) := by
  unfold selectorCoarse
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro ip _
  exact weighted_cell_reorder n (ε ip)
    (fun q e j c => B33DyadicCoarseRectangle.coarseAt n q e (mesh n) j c (2^ip))

theorem selector_rectangle_rows (n : ℕ) (ε : ℕ → ℕ → ℂ) :
    selectorRectangle n ε=(2:ℂ)*∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*
      ∑ e ∈ actualE n q,(moebius e:ℂ)*∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
        ∑ ip ∈ indices n,ε ip j*B33DyadicCoarseRectangle.rectangleAt n q e (mesh n) j c (2^ip) := by
  calc
    _ = (2:ℂ)*∑ ip ∈ indices n,∑ q ∈ smallPrimes n,∑ e ∈ actualE n q,
        (vonMangoldt q:ℂ)*(moebius e:ℂ)*∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
          ε ip j*B33DyadicCoarseRectangle.rectangleAt n q e (mesh n) j c (2^ip) := by
      unfold selectorRectangle
      apply congrArg (fun z : ℂ => (2:ℂ)*z)
      apply sum_congr rfl
      intro ip _
      exact (weighted_cell_reorder n (ε ip)
        (fun q e j c => B33DyadicCoarseRectangle.rectangleAt n q e (mesh n) j c (2^ip))).symm
    _ = _ := by
      apply congrArg (fun z : ℂ => (2:ℂ)*z)
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro ip _
      ring

theorem selector_split (n : ℕ) (ε : ℕ → ℕ → ℂ) :
    selectorRectangle n ε=selectorFine n ε+selectorCoarse n ε := by
  rw [coarse_cells]
  unfold selectorRectangle selectorFine
  rw [←mul_add]
  simp only [←sum_add_distrib,←mul_add]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro ip _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  apply congrArg (fun z : ℂ => ε ip j*z)
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  apply sum_congr rfl
  intro e he
  rw [B33DyadicCoarseRectangle.rectangle_split hq (actualE_subset n q he),mul_add]

theorem selector_fine_sources (n : ℕ) (hn : 1 ≤ n) (ε : ℕ → ℕ → ℂ) :
    selectorFine n ε=(2:ℂ)*∑ ip ∈ indices n,∑ j ∈ dyadicRange n,∑ c ∈ range (4*mesh n),
      ∑ g ∈ n.divisors,∑ iq ∈ indices n,∑ id ∈ indices n,
        ε ip j*source n g (mesh n) j c (2^ip) (qBox n iq) (dBox n g id) (actualE n) := by
  unfold selectorFine
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro ip _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro c _
  rw [cut_cell_source n (mesh n) j c (2^ip) hn (actualE n) (actualE_subset n)
    (smallPrimes n) (fun _ h => h),mul_sum]
  apply sum_congr rfl
  intro g _
  rw [source_by_qd n g (mesh n) j c (2^ip) hn]
  simp only [mul_sum]

def middleSelector (n k ip j : ℕ) : ℂ :=
  if productFloor n k < 4*(2^ip)*(2^j) ∧
    (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ)) then 1 else 0

theorem middle_fine_eq_retained (n k : ℕ) (hn : 1 ≤ n) :
    selectorFine n (middleSelector n k)=retainedMiddle n k := by
  rw [selector_fine_sources n hn]
  unfold retainedMiddle
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro ip _
  apply sum_congr rfl
  intro iq _
  apply sum_congr rfl
  intro id _
  unfold middleSelector
  split_ifs <;> simp only [one_mul,zero_mul]

theorem selector_add (n : ℕ) (ε η : ℕ → ℕ → ℂ) :
    selectorFine n (fun ip j => ε ip j+η ip j)=selectorFine n ε+selectorFine n η := by
  simp only [selectorFine,add_mul,sum_add_distrib,mul_add]

theorem selector_one_eq_projected (n : ℕ) (hn : 1 ≤ n) :
    selectorFine n (fun _ _ => 1)=B33FineDispersionReduction.projectedSum n B33CoarseRectangleGRH.fineAt := by
  rw [selector_fine_sources n hn,B33OriginalProjectedBoxes.projected_fine_by_boxes n hn]
  simp only [one_mul]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]

def lowSelector (n k ip j : ℕ) : ℂ :=
  if productFloor n k < 4*(2^ip)*(2^j) then 0 else 1

def highSelector (n k ip j : ℕ) : ℂ :=
  if productFloor n k < 4*(2^ip)*(2^j) ∧
    ¬ (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ)) then 1 else 0

theorem selectors_partition (n k : ℕ) :
    (fun ip j => lowSelector n k ip j+middleSelector n k ip j+highSelector n k ip j)=
      (fun _ _ => (1:ℂ)) := by
  funext ip j
  unfold lowSelector middleSelector highSelector
  by_cases hkeep : productFloor n k < 4*(2^ip)*(2^j) <;>
    by_cases hmid : (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ)) <;>
      simp only [hkeep,hmid,not_true_eq_false,not_false_eq_true,true_and,false_and,
        ite_true,ite_false,add_zero,zero_add]

theorem projected_fine_partition (n k : ℕ) (hn : 1 ≤ n) :
    B33FineDispersionReduction.projectedSum n B33CoarseRectangleGRH.fineAt=
      selectorFine n (lowSelector n k)+retainedMiddle n k+selectorFine n (highSelector n k) := by
  rw [←selector_one_eq_projected n hn,←selectors_partition n k]
  rw [selector_add n (fun ip j => lowSelector n k ip j+middleSelector n k ip j) (highSelector n k),
    selector_add n (lowSelector n k) (middleSelector n k),middle_fine_eq_retained n k hn]

end
end B33DyadicSelectorSource

end

section

namespace B33GridSmallProduct

open Finset Filter B33FrozenGridReduction B33BoundaryAssemble B33FrozenGridMasks
open B33CenteredMixed (largePrimes smallPrimes)
open B33MixedConductorForm
open B33FrozenData (U small)
open B33CoprimeProgressionCount (span)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def smallPart (n H V : ℕ) : Mask :=
  fun q e p u => grid n H q e p u ∧ p*(common n e*u) ≤ V

def largePart (n H V : ℕ) : Mask :=
  fun q e p u => grid n H q e p u ∧ V < p*(common n e*u)

def largeGrid (n H V : ℕ) : ℂ :=
  (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (largePart n H V):ℂ)

theorem split (n H V q e p u : ℕ) :
    grid n H q e p u ↔ smallPart n H V q e p u ∨ largePart n H V q e p u := by
  unfold smallPart largePart
  exact ⟨fun h => (le_or_gt (p*(common n e*u)) V).elim
    (fun hv => Or.inl ⟨h,hv⟩) (fun hv => Or.inr ⟨h,hv⟩),
    fun h => h.elim And.left And.left⟩

theorem grid_minus_large (n H V : ℕ) :
    gridMixed n H-largeGrid n H V =
      (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (smallPart n H V):ℂ) := by
  have hs := centered_partition n (smallPrimes n) (largePrimes n)
    (grid n H) (smallPart n H V) (largePart n H V)
    (fun _ _ _ _ _ _ _ h => sharp_lt (grid_sharp h)) (split n H V)
    (fun _ _ _ _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.2)
  rw [gridMixed,largeGrid,←mul_sub,←Complex.ofReal_sub,hs,add_sub_cancel_right]

theorem small_product_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ H V : ℕ,(V:ℝ) ≤ (n:ℝ)/(L n)^(2*a+68) →
      ‖gridMixed n H-largeGrid n H V‖ ≤ 12*(n:ℝ)/(L n)^a := by
  filter_upwards [centered_shell_log_rates a,eventually_ge_atTop (1:ℕ)] with n h hn
  intro H V hV
  let Q := smallPrimes n
  let P := largePrimes n
  have hQ : Q ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
    have hqn : small n ≤ n := Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    exact mem_Icc.mpr ⟨hqP.pos,hqs.trans hqn⟩
  have hq q (hq : q ∈ Q) : q.Prime ∧ U n < q ∧ q ≤ small n := by
    obtain ⟨hp,hu,hh,_⟩ := small_specs hq
    exact ⟨hp,hu,hh⟩
  have hp p (hp : p ∈ P) : 0 < p := (large_specs hp).1.pos
  have hShell : onShell n Q P (fun _ => 0) (fun _ => (V:ℤ)) (smallPart n H V) := by
    intro q hq e he p hpP u hu
    have hsharp := grid_sharp hu.1
    have hg := Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
    have hu₀ : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hsharp.1).1
    have ha : 0 < p*(common n e*u) := Nat.mul_pos (hp p hpP) (Nat.mul_pos hg hu₀)
    refine ⟨sharp_lt hsharp,mem_Ioc.mpr ⟨?_,?_⟩⟩
    · change (0:ℤ) < ((p*(common n e*u):ℕ):ℤ)
      exact_mod_cast ha
    · change ((p*(common n e*u):ℕ):ℤ) ≤ (V:ℤ)
      exact_mod_cast hu.2
  have hs : span 0 (V:ℤ) ≤ (n:ℝ)/(L n)^(2*a+68) := by
    unfold span
    push_cast
    simpa only [sub_zero,max_eq_left (Nat.cast_nonneg V)] using hV
  have hb := h Q P hQ hq hp _ _ (smallPart n H V) hShell (fun _ _ => hs)
  rw [grid_minus_large,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end B33GridSmallProduct

end

section

namespace B33OriginalDiscardedBoxes

open Finset Filter B33FrozenGridReduction B33BoundaryAssemble B33FrozenGridMasks
open B33CenteredMixed B33MixedConductorForm B33FrozenData
open B33CoprimeProgressionCount (span)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def discardedMask (n H V : ℕ) : Mask := fun q e p u =>
  grid n H q e p u ∧ B33LowConductorSum.cutoff n < q*e ∧
    4*(2^p.log2)*(2^(common n e*u).log2) ≤ V

def discardedCentered (n H V : ℕ) : ℂ :=
  (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (discardedMask n H V):ℂ)

theorem dyadic_product_le (p a : ℕ) : p*a ≤ 4*(2^p.log2)*(2^a.log2) := by
  have hp : p ≤ 2*(2^p.log2) := by
    simpa only [pow_succ,Nat.mul_comm (2^p.log2) 2] using (Nat.lt_log2_self (n:=p)).le
  have ha : a ≤ 2*(2^a.log2) := by
    simpa only [pow_succ,Nat.mul_comm (2^a.log2) 2] using (Nat.lt_log2_self (n:=a)).le
  calc
    _ ≤ (2*(2^p.log2))*(2*(2^a.log2)) := Nat.mul_le_mul hp ha
    _ = _ := by ring

theorem discarded_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ H V : ℕ,(V:ℝ) ≤ (n:ℝ)/(L n)^(2*a+68) →
      ‖discardedCentered n H V‖ ≤ 12*(n:ℝ)/(L n)^a := by
  filter_upwards [centered_shell_log_rates a,eventually_ge_atTop (1:ℕ)] with n h hn
  intro H V hV
  let Q := smallPrimes n
  let P := largePrimes n
  have hQ : Q ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
    have hqn : small n ≤ n := Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    exact mem_Icc.mpr ⟨hqP.pos,hqs.trans hqn⟩
  have hq (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ U n < q ∧ q ≤ small n := by
    obtain ⟨hp,hu,hh,_⟩ := small_specs hq
    exact ⟨hp,hu,hh⟩
  have hp (p : ℕ) (hp : p ∈ P) : 0 < p := (large_specs hp).1.pos
  have hShell : onShell n Q P (fun _ => 0) (fun _ => (V:ℤ)) (discardedMask n H V) := by
    intro q hq e he p hpP u hu
    have hsharp := grid_sharp hu.1
    have hg := Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
    have hu₀ : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hsharp.1).1
    have ha : 0 < p*(common n e*u) := Nat.mul_pos (hp p hpP) (Nat.mul_pos hg hu₀)
    have hpa : p*(common n e*u) ≤ V := (dyadic_product_le p (common n e*u)).trans hu.2.2
    refine ⟨sharp_lt hsharp,mem_Ioc.mpr ⟨?_,?_⟩⟩
    · change (0:ℤ) < ((p*(common n e*u):ℕ):ℤ)
      exact_mod_cast ha
    · change ((p*(common n e*u):ℕ):ℤ) ≤ (V:ℤ)
      exact_mod_cast hpa
  have hs : span 0 (V:ℤ) ≤ (n:ℝ)/(L n)^(2*a+68) := by
    unfold span
    push_cast
    simpa only [sub_zero,max_eq_left (Nat.cast_nonneg V)] using hV
  have hb := h Q P hQ hq hp _ _ (discardedMask n H V) hShell (fun _ _ => hs)
  unfold discardedCentered
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end B33OriginalDiscardedBoxes

end

section

namespace B33DiscardedRectangle

open Finset ArithmeticFunction B33DyadicSelectorSource B33OriginalDiscardedBoxes B33OriginalProductBoxes
open B33OriginalDyadicSource B33OriginalRowGrouping B33FineAtCommonRectangle
open B33FrozenRectangles B33FrozenGridReduction B33FrozenGridMasks B33MixedConductorForm
open B33MovingBoundaryGrid B33FrozenData B33CenteredMixed B33BoundaryAssemble
open B33BoundaryReindex (cofactors)
open scoped Classical
noncomputable section

private def uCell (n e G j c : ℕ) : Finset ℕ :=
  (cofactorsAt n e j).filter (fun u => cell (2^j) G (common n e*u)=c)

private theorem grid_row (n q e G : ℕ) (he : 0 < e) (hG : 0 < G) (W : ℕ → ℕ → ℂ) :
    (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ p ∈ primeBox n q G j c,
        ∑ u ∈ uCell n e G j c,W p u := by
  let g := common n e
  calc
    _ = ∑ p ∈ largePrimes n,∑ u ∈ band n e,
        if includesCell n q p (dyadic (g*u)) G (cell (dyadic (g*u)) G (g*u)) then W p u else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext u
      constructor
      · intro hu
        exact mem_filter.mpr (mem_filter.mp hu).2
      · intro hu
        have hh : grid n G q e p u := mem_filter.mp hu
        exact mem_filter.mpr ⟨B33FrozenGridMasks.sharp_mem_cofactors he
          (large_specs hp).1.pos (grid_sharp hh),hh⟩
    _ = ∑ j ∈ dyadicRange n,∑ p ∈ largePrimes n,∑ u ∈ cofactorsAt n e j,
        if includesCell n q p (2^j) G (cell (2^j) G (g*u)) then W p u else 0 := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [←sum_fiberwise_of_maps_to (fun u hu => dyadic_index he hu)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u hu
      unfold dyadic
      rw [(mem_filter.mp hu).2]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      exact grid_sum n q g (2^j) G hG (largePrimes n) (cofactorsAt n e j)
        (fun u hu => dyadic_upper hu) W

set_option maxHeartbeats 800000 in
private theorem discarded_row (n q e G k : ℕ) (he : 0 < e) (hG : 0 < G)
    (hcut : B33LowConductorSum.cutoff n < q*e) :
    (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (discardedMask n G (productFloor n k) q e p),
      B33CenteredGrid.weight n p q e u)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ ip ∈ indices n,
        lowSelector n k ip j*B33DyadicCoarseRectangle.rectangleAt n q e G j c (2^ip) := by
  let W := fun p u => if 4*(2^p.log2)*(2^(common n e*u).log2) ≤ productFloor n k then
    B33CenteredGrid.weight n p q e u else 0
  have hpRow (p : ℕ) :
      (∑ u ∈ (cofactors n e).filter (discardedMask n G (productFloor n k) q e p),
        B33CenteredGrid.weight n p q e u)=
      ∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u := by
    simp only [sum_filter]
    apply sum_congr rfl
    intro u _
    dsimp only [discardedMask,W]
    by_cases hgrid : grid n G q e p u <;>
      simp only [hgrid,hcut,true_and,false_and,ite_true,ite_false]
  calc
    _ = ∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u :=
      sum_congr rfl (fun p _ => hpRow p)
    _ = ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ p ∈ primeBox n q G j c,
        ∑ u ∈ uCell n e G j c,W p u := grid_row n q e G he hG W
    _ = _ := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro c _
      have hpSub : primeBox n q G j c ⊆ Ioc 0 n := by
        intro p hp
        have hs := large_specs (mem_filter.mp hp).1
        exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.2⟩
      rw [sum_by_dyadic n (primeBox n q G j c) hpSub (fun p => ∑ u ∈ uCell n e G j c,W p u)]
      apply sum_congr rfl
      intro ip _
      have hRect : B33DyadicCoarseRectangle.rectangleAt n q e G j c (2^ip)=
          ∑ p ∈ (primeBox n q G j c).filter (fun p => p ∈ box ip),
            ∑ u ∈ uCell n e G j c,B33CenteredGrid.weight n p q e u := rfl
      rw [hRect,mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      have hpPos : 0 < p := (by positivity : (0:ℕ) < 2^ip).trans_le
        (mem_Ico.mp (mem_filter.mp hp).2).1
      have hpLog := (log2_eq_iff_box hpPos).2 (mem_filter.mp hp).2
      have huLog : (common n e*u).log2=j := (mem_filter.mp (mem_filter.mp hu).1).2
      dsimp only [W]
      rw [hpLog,huLog]
      unfold lowSelector
      by_cases hl : 4*(2^ip)*(2^j) ≤ productFloor n k
      · rw [if_pos hl,if_neg (not_lt_of_ge hl),one_mul]
      · rw [if_neg hl,if_pos (lt_of_not_ge hl),zero_mul]

set_option maxHeartbeats 800000 in

theorem discarded_rectangle (n k : ℕ) :
    selectorRectangle n (lowSelector n k)=discardedCentered n (mesh n) (productFloor n k) := by
  have hmesh : 0 < mesh n := by
    unfold mesh
    apply Nat.ceil_pos.mpr
    have hL : 0 < B33RHKernelMain.L n := by
      unfold B33RHKernelMain.L
      linarith [Real.log_natCast_nonneg n]
    positivity
  rw [selector_rectangle_rows]
  unfold discardedCentered
  rw [centered_kernel n (smallPrimes n) (largePrimes n) (discardedMask n (mesh n) (productFloor n k))
    (fun _ _ _ _ _ _ _ h => sharp_lt (grid_sharp h.1))]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q _
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  conv_lhs => rw [actualE,sum_filter]
  apply sum_congr rfl
  intro e he
  by_cases hcut : B33LowConductorSum.cutoff n < q*e
  · rw [if_pos hcut]
    apply congrArg (fun z : ℂ => (moebius e:ℂ)*z)
    exact (discarded_row n q e (mesh n) k (mem_Ioc.mp he).1 hmesh hcut).symm
  · rw [if_neg hcut]
    have hz :
        (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter
          (discardedMask n (mesh n) (productFloor n k) q e p),B33CenteredGrid.weight n p q e u)=0 := by
      apply sum_eq_zero
      intro p _
      apply sum_eq_zero
      intro u hu
      exact False.elim (hcut (mem_filter.mp hu).2.2.1)
    rw [hz,mul_zero]

end
end B33DiscardedRectangle

end

section

namespace B33MiddleHighReduction

open Finset Filter Real B33DyadicSelectorSource B33DyadicCoarseTotal B33DiscardedRectangle
open B33OriginalDiscardedBoxes B33OriginalProductBoxes B33RetainedMiddleN
open B33FineDispersionReduction B33TargetBridge B33FrozenGridReduction
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def highRemainder (n : ℕ) : ℂ := selectorFine n (highSelector n 70)

theorem low_selector_norm (n k ip j : ℕ) : ‖lowSelector n k ip j‖ ≤ 1 := by
  unfold lowSelector
  split_ifs <;> norm_num

theorem low_fine_error (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖selectorFine n (lowSelector n 70)‖ ≤
        12*(n:ℝ)/(L n)+C*(n:ℝ)^(507/512:ℝ)*(L n)^79 := by
  obtain ⟨C,hC,hcoarse⟩ := selector_coarse_power hGRH
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoarse,discarded_log_rates 1,eventually_ge_atTop (1:ℕ)] with n hc hs hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hV : (productFloor n 70:ℝ) ≤ (n:ℝ)/(L n)^70 := Nat.floor_le (by positivity)
  have hShell : ‖discardedCentered n (mesh n) (productFloor n 70)‖ ≤ 12*(n:ℝ)/(L n) := by
    simpa only [pow_one,show 2*1+68=70 by norm_num] using hs (mesh n) (productFloor n 70) hV
  have hCoarse := hc (lowSelector n 70) (fun ip _ j _ => low_selector_norm n 70 ip j)
  have he : selectorFine n (lowSelector n 70)=
      discardedCentered n (mesh n) (productFloor n 70)-selectorCoarse n (lowSelector n 70) := by
    rw [←discarded_rectangle n 70,selector_split]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hShell hCoarse)

theorem fine_minus_high_error (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖projectedSum n B33CoarseRectangleGRH.fineAt-highRemainder n‖ ≤
        12*(n:ℝ)/(L n)+C*(n:ℝ)^(507/512:ℝ)*(L n)^79+(n:ℝ)^(1-1/8192:ℝ) := by
  obtain ⟨C,hC,hLow⟩ := low_fine_error hGRH
  refine ⟨C,hC,?_⟩
  filter_upwards [hLow,retained_middle_power 70,eventually_ge_atTop (1:ℕ)] with n hl hm hn
  have he : projectedSum n B33CoarseRectangleGRH.fineAt-highRemainder n=
      selectorFine n (lowSelector n 70)+retainedMiddle n 70 := by
    rw [projected_fine_partition n 70 hn]
    dsimp only [highRemainder]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hl hm)

theorem frozen_iff_high (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall highRemainder := by
  apply (frozen_iff_fine hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  obtain ⟨C,hC,hError⟩ := fine_minus_high_error hGRH
  have hlog : ∀ᶠ n : ℕ in atTop,36/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (36/ε)
  filter_upwards [hError,hlog,B33LogPower.eventually_log_le_rpow 79
      (s:=5/512) (c:=ε/(3*C)) (by norm_num) (by positivity),
    B33LogPower.eventually_log_le_rpow 0 (s:=1/8192) (c:=ε/3)
      (by norm_num) (by positivity),eventually_ge_atTop (2:ℕ)] with n he hlog hCoarse hMiddle hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hLn : 36/ε ≤ L n := by unfold L; linarith only [hlog]
  have hnum : 12 ≤ (ε/3)*L n := by
    have hh := (div_le_iff₀ hε).1 hLn
    nlinarith only [hh]
  have hLow : 12*(n:ℝ)/(L n) ≤ (ε/3)*(n:ℝ) := calc
    _ = (12/(L n))*(n:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).2 hnum) hn₀.le
  have hCterm : C*(n:ℝ)^(507/512:ℝ)*(L n)^79 ≤ (ε/3)*(n:ℝ) := calc
    _ ≤ C*(n:ℝ)^(507/512:ℝ)*(ε/(3*C)*(n:ℝ)^(5/512:ℝ)) :=
      mul_le_mul_of_nonneg_left hCoarse (by positivity)
    _ = (ε/3)*((n:ℝ)^(507/512:ℝ)*(n:ℝ)^(5/512:ℝ)) := by field_simp <;> ring
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  have hMterm : (n:ℝ)^(1-1/8192:ℝ) ≤ (ε/3)*(n:ℝ) := by
    simp only [pow_zero] at hMiddle
    calc
      _ = 1*(n:ℝ)^(1-1/8192:ℝ) := by ring
      _ ≤ (ε/3*(n:ℝ)^(1/8192:ℝ))*(n:ℝ)^(1-1/8192:ℝ) :=
        mul_le_mul_of_nonneg_right hMiddle (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hn₀]; norm_num
  exact he.trans (by linarith only [hLow,hCterm,hMterm])

end
end B33MiddleHighReduction

end

section

namespace B33SelectorMaskSource

open Finset ArithmeticFunction B33DyadicSelectorSource B33OriginalProductBoxes
open B33OriginalDyadicSource B33OriginalRowGrouping B33FineAtCommonRectangle
open B33FrozenRectangles B33FrozenGridReduction B33FrozenGridMasks B33MixedConductorForm
open B33MovingBoundaryGrid B33FrozenData B33CenteredMixed B33BoundaryAssemble
open B33BoundaryReindex (cofactors)
open scoped Classical
noncomputable section

def selector (choose : ℕ → ℕ → Prop) (ip j : ℕ) : ℂ := if choose ip j then 1 else 0

def selectedMask (n H : ℕ) (choose : ℕ → ℕ → Prop) : Mask := fun q e p u =>
  grid n H q e p u ∧ B33LowConductorSum.cutoff n<q*e ∧ choose p.log2 (common n e*u).log2

def uCell (n e G j c : ℕ) : Finset ℕ :=
  (cofactorsAt n e j).filter (fun u => cell (2^j) G (common n e*u)=c)

theorem point_grid_sum (n q e G : ℕ) (he : 0 < e) (hG : 0 < G) (W : ℕ → ℕ → ℂ) :
    (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ p ∈ primeBox n q G j c,
        ∑ u ∈ uCell n e G j c,W p u := by
  let g := common n e
  calc
    _ = ∑ p ∈ largePrimes n,∑ u ∈ band n e,
        if includesCell n q p (dyadic (g*u)) G (cell (dyadic (g*u)) G (g*u)) then W p u else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext u
      constructor
      · intro hu
        exact mem_filter.mpr (mem_filter.mp hu).2
      · intro hu
        have hh : grid n G q e p u := mem_filter.mp hu
        exact mem_filter.mpr ⟨sharp_mem_cofactors he (large_specs hp).1.pos (grid_sharp hh),hh⟩
    _ = ∑ j ∈ dyadicRange n,∑ p ∈ largePrimes n,∑ u ∈ cofactorsAt n e j,
        if includesCell n q p (2^j) G (cell (2^j) G (g*u)) then W p u else 0 := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [←sum_fiberwise_of_maps_to (fun u hu => dyadic_index he hu)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u hu
      unfold dyadic
      rw [(mem_filter.mp hu).2]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      exact grid_sum n q g (2^j) G hG (largePrimes n) (cofactorsAt n e j)
        (fun u hu => dyadic_upper hu) W

theorem selected_row (n q e G : ℕ) (choose : ℕ → ℕ → Prop)
    (he : 0 < e) (hG : 0 < G) (hcut : B33LowConductorSum.cutoff n<q*e) :
    (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (selectedMask n G choose q e p),
      B33CenteredGrid.weight n p q e u)=
      ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ ip ∈ indices n,
        selector choose ip j*B33DyadicCoarseRectangle.rectangleAt n q e G j c (2^ip) := by
  let W := fun p u => if choose p.log2 (common n e*u).log2 then
    B33CenteredGrid.weight n p q e u else 0
  have hpRow (p : ℕ) :
      (∑ u ∈ (cofactors n e).filter (selectedMask n G choose q e p),
        B33CenteredGrid.weight n p q e u)=
      ∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u := by
    simp only [sum_filter]
    apply sum_congr rfl
    intro u _
    dsimp only [selectedMask,W]
    by_cases hgrid : grid n G q e p u <;>
      simp only [hgrid,hcut,true_and,false_and,ite_true,ite_false]
  calc
    _ = ∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter (grid n G q e p),W p u :=
      sum_congr rfl (fun p _ => hpRow p)
    _ = ∑ j ∈ dyadicRange n,∑ c ∈ range (4*G),∑ p ∈ primeBox n q G j c,
        ∑ u ∈ uCell n e G j c,W p u := point_grid_sum n q e G he hG W
    _ = _ := by
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro c _
      have hpSub : primeBox n q G j c ⊆ Ioc 0 n := by
        intro p hp
        have hs := large_specs (mem_filter.mp hp).1
        exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.2⟩
      rw [sum_by_dyadic n (primeBox n q G j c) hpSub (fun p => ∑ u ∈ uCell n e G j c,W p u)]
      apply sum_congr rfl
      intro ip _
      have hRect : B33DyadicCoarseRectangle.rectangleAt n q e G j c (2^ip)=
          ∑ p ∈ (primeBox n q G j c).filter (fun p => p ∈ box ip),
            ∑ u ∈ uCell n e G j c,B33CenteredGrid.weight n p q e u := rfl
      rw [hRect,mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      have hpPos : 0 < p := (by positivity : (0:ℕ) < 2^ip).trans_le
        (mem_Ico.mp (mem_filter.mp hp).2).1
      have hpLog := (log2_eq_iff_box hpPos).2 (mem_filter.mp hp).2
      have huLog : (common n e*u).log2=j := (mem_filter.mp (mem_filter.mp hu).1).2
      dsimp only [W]
      rw [hpLog,huLog]
      unfold selector
      split_ifs <;> simp only [one_mul,zero_mul]

theorem selector_rectangle_mask (n : ℕ) (choose : ℕ → ℕ → Prop) :
    selectorRectangle n (selector choose)=
      (2:ℂ)*(centered n (smallPrimes n) (largePrimes n)
        (selectedMask n (mesh n) choose):ℂ) := by
  have hmesh : 0 < mesh n := by
    unfold mesh
    apply Nat.ceil_pos.mpr
    have hL : 0 < B33RHKernelMain.L n := by
      unfold B33RHKernelMain.L
      linarith [Real.log_natCast_nonneg n]
    positivity
  rw [selector_rectangle_rows,centered_kernel n (smallPrimes n) (largePrimes n)
    (selectedMask n (mesh n) choose) (fun _ _ _ _ _ _ _ h => sharp_lt (grid_sharp h.1))]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q _
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  conv_lhs => rw [actualE,sum_filter]
  apply sum_congr rfl
  intro e he
  by_cases hcut : B33LowConductorSum.cutoff n<q*e
  · rw [if_pos hcut]
    apply congrArg (fun z : ℂ => (moebius e:ℂ)*z)
    exact (selected_row n q e (mesh n) choose (mem_Ioc.mp he).1 hmesh hcut).symm
  · rw [if_neg hcut]
    have hz : (∑ p ∈ largePrimes n,∑ u ∈ (cofactors n e).filter
        (selectedMask n (mesh n) choose q e p),B33CenteredGrid.weight n p q e u)=0 := by
      apply sum_eq_zero
      intro p _
      apply sum_eq_zero
      intro u hu
      exact False.elim (hcut (mem_filter.mp hu).2.2.1)
    rw [hz,mul_zero]

def highChoice (n k ip j : ℕ) : Prop := productFloor n k<4*(2^ip)*(2^j) ∧
  ¬ (((2^ip:ℕ):ℝ) ≤ (n:ℝ)^(9/16-1/256+1/4096:ℝ))

def highCentered (n : ℕ) : ℂ := (2:ℂ)*(centered n (smallPrimes n) (largePrimes n)
  (selectedMask n (mesh n) (highChoice n 70)):ℂ)

theorem high_source_split (n : ℕ) :
    highCentered n=B33MiddleHighReduction.highRemainder n+
      B33DyadicCoarseTotal.selectorCoarse n (highSelector n 70) := by
  have hsel : selector (highChoice n 70)=highSelector n 70 := by
    funext ip j
    norm_num [selector,highChoice,highSelector]
  rw [highCentered,←selector_rectangle_mask,hsel,selector_split]
  rfl

end
end B33SelectorMaskSource

end

section

namespace B33RankinSmoothSource

open Finset ArithmeticFunction B33BoundaryAssemble B33FrozenData B33DivisorMoment
open B33RankinGeometrySource B33RankinPrincipalSource B33RankinSmoothGeometry B33SmoothRankin
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem original_smooth_principal (n A D : ℕ) (hn : 1 ≤ n) (hAN : A ≤ n)
    (Q P : Finset ℕ) (mask : Mask) (hQ : Q ⊆ Ioc 0 n)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |principal n Q P (badMask n (badDivisors (U n) A D) mask)| ≤
      2*(n:ℝ)*(L n)^5*Real.sqrt
        ((harmonic n:ℝ)^16*((harmonic n:ℝ)*smoothTail (U n) n D)) := by
  let B := badDivisors (U n) A D
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hMass : (∑ q ∈ Q,vonMangoldt q/(q:ℝ)) ≤ (L n)^2 := by
    apply B33WeightedMain.prime_mass_bound hn Q
    intro q hqQ
    obtain ⟨hq₀,hqn⟩ := mem_Ioc.mp (hQ hqQ)
    exact mem_Icc.mpr ⟨hq₀,hqn⟩
  have hHU : (harmonic (U n):ℝ) ≤ L n :=
    (real_harmonic_mono (B33ScaleLoss.U_le hn)).trans (harmonic_le_one_add_log n)
  have hcoef : 2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2 ≤
      2*(n:ℝ)*(L n)^5 := by
    calc
      _ ≤ 2*(n:ℝ)*L n*(L n)^2*(L n)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMass (by positivity))
          (pow_le_pow_left₀ (real_harmonic_nonneg _) hHU 2)
          (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsqrt : Real.sqrt ((harmonic n:ℝ)^16*((harmonic n:ℝ)*(∑ s ∈ B,1/(s:ℝ)))) ≤
      Real.sqrt ((harmonic n:ℝ)^16*((harmonic n:ℝ)*smoothTail (U n) n D)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bad_divisor_reciprocal (U n) A D n hAN)
        (real_harmonic_nonneg n)) (pow_nonneg (real_harmonic_nonneg n) 16)
  exact (original_bad_principal n Q P B mask hq hp
    (fun s hs => bad_divisor_positive (U n) A D s hs) hMask).trans
      (mul_le_mul hcoef hsqrt (Real.sqrt_nonneg _) (by positivity))

theorem original_smooth_centered (n Qmax A D : ℕ) (hn : 1 ≤ n)
    (Q P : Finset ℕ) (mask : Mask) (hQ : Q ⊆ Ioc 0 Qmax)
    (hQN : Qmax ≤ n) (hAN : A ≤ n) (hDU : D ≤ U n)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |centered n Q P (badMask n (badDivisors (U n) A D) mask)| ≤
      (L n)^2*Real.sqrt
        (((n:ℝ)*(harmonic n:ℝ)*smoothTail (U n) n D+(Qmax:ℝ)*(A:ℝ))*
          ((n:ℝ)*(harmonic n:ℝ)^63))+
      2*(n:ℝ)*(L n)^5*Real.sqrt
        ((harmonic n:ℝ)^16*((harmonic n:ℝ)*smoothTail (U n) n D)) := by
  unfold centered
  exact (abs_sub _ _).trans (add_le_add
    (original_smooth_geometry n Qmax A D Q P mask hQ hQN hAN hDU hq hp hMask)
    (original_smooth_principal n A D hn hAN Q P mask
      (hQ.trans (Ioc_subset_Ioc_right hQN)) hq hp hMask))

end
end B33RankinSmoothSource

end

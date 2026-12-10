import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix7

section

namespace B33OriginalLongLower

open Finset B33FrozenData B33FrozenGridReduction B33MovingBoundaryGrid
open B33FineAtCommonRectangle B33OriginalThinBoundary B33OriginalProductWindow
open B33RamareCellRectangle B33WeightedLongCoefficient
open scoped Classical
noncomputable section

theorem endpoint_dyadic_lower (n j k : ℕ) (hB : 0 < B2 n) (hbox : (j,k) ∈ activeBoxes n) :
    2^j ≤ 2*(endpoints n (j,k)).1 := by
  have hs := endpoint_specs n (j,k) hbox
  have hl : 0 < (endpoints n (j,k)).1 := hB.trans_le hs.1
  have hfirst : (endpoints n (j,k)).1+1 ∈ cofactorBox n 1 (mesh n) j k := by
    rw [hs.2.2.2]
    exact mem_Ioc.mpr ⟨Nat.lt_succ_self _,hs.2.2.1⟩
  have hlog : ((endpoints n (j,k)).1+1).log2=j := by
    simpa only [one_mul] using (mem_filter.mp (mem_filter.mp hfirst).1).2
  have hA : 2^j ≤ (endpoints n (j,k)).1+1 := by
    have ht := Nat.log2_self_le (n:=(endpoints n (j,k)).1+1) (Nat.succ_ne_zero _)
    simpa only [hlog] using ht
  omega

theorem point_product_lower (n g j k rj fine P p v : ℕ) (hg : 0 < g)
    (hB : 0 < B2 n) (hbox : (j,k) ∈ activeBoxes n)
    (hL : 0 < left (2^rj) (fineMesh n) fine)
    (hR : 0 < right (2^rj) (fineMesh n) fine)
    (hLY : left (2^rj) (fineMesh n) fine ≤ 2*(2^rj)) (hp : P ≤ p)
    (hv : v ∈ longBox n g j k rj fine) :
    P*(2^j) ≤ 4*g*((p*v)*(2^rj)) := by
  have hA := endpoint_dyadic_lower n j k hB hbox
  have hs := (long_interval_iff (endpoints n (j,k)).1 (endpoints n (j,k)).2 g _ _ v hg hL hR).mp hv
  calc
    _ ≤ P*(2*(endpoints n (j,k)).1) := Nat.mul_le_mul_left P hA
    _ = (2*P)*(endpoints n (j,k)).1 := by ring
    _ ≤ (2*P)*(left (2^rj) (fineMesh n) fine*(g*v)) := Nat.mul_le_mul_left (2*P) hs.1.le
    _ ≤ (2*p)*((2*(2^rj))*(g*v)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) (Nat.mul_le_mul_right (g*v) hLY)
    _ = _ := by ring

theorem coefficient_product_lower (n g j k rj fine P₀ U r₀ m : ℕ)
    (P : Finset ℕ) (w : ℕ → ℕ → ℂ) (hg : 0 < g)
    (hB : 0 < B2 n) (hbox : (j,k) ∈ activeBoxes n)
    (hL : 0 < left (2^rj) (fineMesh n) fine)
    (hR : 0 < right (2^rj) (fineMesh n) fine)
    (hLY : left (2^rj) (fineMesh n) fine ≤ 2*(2^rj))
    (hP : ∀ p ∈ P,P₀ ≤ p)
    (hc : coefficient P (longBox n g j k rj fine) U g r₀ m w≠0) :
    P₀*(2^j) ≤ 4*g*(m*(2^rj)) := by
  by_contra hnot
  apply hc
  unfold coefficient
  apply sum_eq_zero
  intro p hp
  by_cases hs : p ∈ P ∧ m/p ∈ longBox n g j k rj fine
  · have hb := point_product_lower n g j k rj fine P₀ p (m/p) hg hB hbox hL hR hLY (hP p hs.1) hs.2
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hp)] at hb
    exact (hnot hb).elim
  · rw [if_neg hs]

theorem coefficient_dyadic_lower (n g j k rj fine P₀ U r₀ m M : ℕ)
    (P : Finset ℕ) (w : ℕ → ℕ → ℂ) (hg : 0 < g)
    (hB : 0 < B2 n) (hbox : (j,k) ∈ activeBoxes n)
    (hL : 0 < left (2^rj) (fineMesh n) fine)
    (hR : 0 < right (2^rj) (fineMesh n) fine)
    (hLY : left (2^rj) (fineMesh n) fine ≤ 2*(2^rj))
    (hP : ∀ p ∈ P,P₀ ≤ p)
    (hc : coefficient P (longBox n g j k rj fine) U g r₀ m w≠0) (hm : m < 2*M) :
    P₀*(2^j) ≤ 8*g*(M*(2^rj)) := by
  apply (coefficient_product_lower n g j k rj fine P₀ U r₀ m P w hg hB hbox hL hR hLY hP hc).trans
  calc
    _ ≤ 4*g*((2*M)*(2^rj)) := Nat.mul_le_mul_left (4*g) (Nat.mul_le_mul_right (2^rj) hm.le)
    _ = _ := by ring

end
end B33OriginalLongLower

end

section

namespace B33RamareCellPartition

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33FineAtCommonRectangle B33OriginalThinBoundary B33RamareShortIntervals
open B33RamareCellRectangle B33RamareCellExpansion B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def rectangle (n q e g j k P rj coarse fine : ℕ) : ℂ :=
  ∑ r ∈ shortPrimes n g rj coarse fine,
    ∑ p ∈ B33DyadicPrimeWindow.primes n q (2^j) (mesh n) k P,
      ∑ v ∈ longBox n g j k rj fine,
        (vonMangoldt p:ℂ)*longWeight n g v*
          (B33HighPrimeLongCoefficient.shortDifference (U n) g
            (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) v:ℂ)*
          B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n q e) (n/g) p ((r*v:ℕ):ℤ)

theorem cell_partition (n q e g j k P : ℕ) (hn : 1 ≤ n) (hg : 0 < g) (hgN : g ∣ n)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hC : 0 < B33AbsoluteTailScales.primeMesh 1 n) (hF : 0 < fineMesh n)
    (hbox : (j,k) ∈ activeBoxes n) :
    B33ShrunkCellSource.cell n q e g j k P=
      ∑ rj ∈ B33OriginalDyadicSource.indices n,
        ∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
          ∑ fine ∈ range (4*fineMesh n),rectangle n q e g j k P rj coarse fine := by
  rw [cell_reindex n q e g j k P hn hgN]
  simp_rw [B33RamarePrimeCells.sum_by_cells n g hn hD hC hF]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro rj hrj
  rw [sum_comm]
  apply sum_congr rfl
  intro coarse hc
  rw [sum_comm]
  apply sum_congr rfl
  intro fine hf
  rw [sum_comm]
  unfold rectangle
  apply sum_congr rfl
  intro r hr
  have hrG := short_mem_global n g rj coarse fine r hr
  have ht := (short_mem_on_global n g rj coarse fine r hD hrG).mp hr
  have hr₀ : 0 < r := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hrG).1).1
  apply sum_congr rfl
  intro p hp
  rw [←mul_sum,retained_sum n g j k r rj coarse fine hn hg hr₀ hbox ht.2.1 ht.2.2.1 ht.2.2.2,mul_sum]
  apply sum_congr rfl
  intro v hv
  ring

theorem inactive_cell (n q e g j k P : ℕ) (hg : 0 < g)
    (hj : j ∈ B33FrozenRectangles.dyadicRange n) (hk : k ∈ range (4*mesh n))
    (hbox : (j,k) ∉ activeBoxes n) : B33ShrunkCellSource.cell n q e g j k P=0 := by
  have he : cofactorBox n g (mesh n) j k=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro u hu
    have hscaled := (B33OriginalProductWindow.cofactor_box_scaled n g (mesh n) j k u hg).mp hu
    exact hbox (mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,⟨g*u,hscaled⟩⟩))
  unfold B33ShrunkCellSource.cell
  simp only [he,sum_empty,sum_const_zero]

end
end B33RamareCellPartition

end

section

namespace B33RamareWindowSource

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33FineAtCommonRectangle B33OriginalThinBoundary B33RamareShortIntervals
open B33RamareCellRectangle B33RamareCellExpansion B33MovingBoundaryGrid
open B33RamareCellPartition B33OriginalCellGate B33OriginalLongCutoff
open B33ActualWindowBlock
open scoped Classical
noncomputable section

def weight (n g rj : ℕ) : ℕ → ℕ → ℂ :=
  cutWeight n g (2^rj) (fun _ v => longWeight n g v)

theorem weight_bound (n g rj p v : ℕ) : ‖weight n g rj p v‖ ≤ 1 :=
  cutWeight_bound n g (2^rj) _ (fun _ v => longWeight_bound n g v) p v

theorem rectangle_gated (n q e g j k P rj coarse fine : ℕ)
    (hg : 0 < g) (hcommon : B33MixedConductorForm.common n e=g)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n) (hbox : (j,k) ∈ activeBoxes n) :
    rectangle n q e g j k P rj coarse fine=
      ∑ r ∈ shortPrimes n g rj coarse fine,∑ p ∈ primeSet n P,
        ∑ v ∈ longBox n g j k rj fine,
          if includesCell n q p (2^j) (mesh n) k then
            (vonMangoldt p:ℂ)*
              (B33HighPrimeLongCoefficient.shortDifference (U n) g
                (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) v:ℂ)*
              weight n g rj p v*
              B33CenteredRectangleKernel.error (B33MixedConductorForm.modulus n q e)
                (B33MixedConductorForm.residue n e) p ((r*v:ℕ):ℤ)
          else 0 := by
  unfold rectangle
  rw [moving_primes]
  apply sum_congr rfl
  intro r hr
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hinc : includesCell n q p (2^j) (mesh n) k
  · simp only [if_pos hinc]
    apply sum_congr rfl
    intro v hv
    have hw := cutWeight_on_rectangle n q g j k rj coarse fine p r v hg hD hbox hr hinc hv
      (fun _ v => longWeight n g v)
    rw [weight,hw,residue_common n e g hcommon]
    ring
  · simp only [if_neg hinc,sum_const_zero]

def lambda (n : ℕ) (z : ℕ×ℕ) : ℂ :=
  ((vonMangoldt z.2:ℂ)/(B33RHKernelMain.L n:ℂ))*(moebius z.1:ℂ)

theorem lambda_bound (n g : ℕ) (hn : 1 ≤ n) (z : ℕ×ℕ)
    (hz : z ∈ B33ActualMPModuli.labels n g) : ‖lambda n z‖ ≤ 1 := by
  exact mangoldt_label_bound n z.2 z.1 hn (mem_product.mp (mem_filter.mp hz).1).2

theorem labels_windowed (n g j k P rj coarse fine : ℕ) (hn : 1 ≤ n) (hg : 0 < g)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n) (hbox : (j,k) ∈ activeBoxes n)
    (S : Finset (ℕ×ℕ)) (hS : S ⊆ B33ActualMPModuli.labels n g) :
    (∑ z ∈ S,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*
      rectangle n z.2 z.1 g j k P rj coarse fine)=
      (B33RHKernelMain.L n:ℂ)*
        windowedBlock n g (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) j k
          S (shortPrimes n g rj coarse fine) (primeSet n P) (longBox n g j k rj fine)
          (lambda n) (weight n g rj) := by
  have hL : (B33RHKernelMain.L n:ℂ)≠0 := by
    apply Complex.ofReal_ne_zero.mpr
    have h : 0<B33RHKernelMain.L n := by
      unfold B33RHKernelMain.L
      linarith [Real.log_natCast_nonneg n]
    exact h.ne'
  unfold windowedBlock
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  have hcommon := (mem_filter.mp (hS hz)).2.1
  rw [rectangle_gated n z.2 z.1 g j k P rj coarse fine hg hcommon hD hbox]
  unfold lambda
  field_simp

end
end B33RamareWindowSource

end

section

namespace B33ShrunkCommonSource

open Finset ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33FrozenGridReduction B33FrozenRectangles B33OriginalDyadicSource
open B33SelectorMaskSource B33OriginalRowGrouping B33ShrunkCellSource
open scoped Classical
noncomputable section

def commonLabels (n : ℕ) : Finset ℕ := n.divisors.filter (fun g => g ≤ U n)

def originalLabels (n : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc 0 (U n)).product (smallPrimes n)).filter (fun z =>
    B33LowConductorSum.cutoff n<z.2*z.1 ∧ moebius z.1≠0)

theorem sum_rows_by_common (n : ℕ) (hn : 0 < n) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*F q e (common n e))=
      ∑ g ∈ commonLabels n,∑ z ∈ B33ActualMPModuli.labels n g,
        (vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*F z.2 z.1 g := by
  have hpair :
      (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ actualE n q,(moebius e:ℂ)*F q e (common n e))=
        ∑ z ∈ originalLabels n,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*F z.2 z.1 (common n z.1) := by
    unfold actualE originalLabels
    simp only [sum_filter,mul_sum]
    calc
      _ = ∑ q ∈ smallPrimes n,∑ e ∈ Ioc 0 (U n),
          if B33LowConductorSum.cutoff n<q*e ∧ moebius e≠0 then
            (vonMangoldt q:ℂ)*(moebius e:ℂ)*F q e (common n e) else 0 := by
        apply sum_congr rfl
        intro q hq
        apply sum_congr rfl
        intro e he
        by_cases hc : B33LowConductorSum.cutoff n<q*e
        · rw [if_pos hc]
          by_cases hμ : moebius e=0
          · rw [if_neg (fun h => h.2 hμ),hμ,Int.cast_zero,zero_mul,mul_zero]
          · rw [if_pos ⟨hc,hμ⟩]
            ring
        · rw [if_neg hc,if_neg (fun h => hc h.1),mul_zero]
      _ = _ := (Finset.sum_product_right (Ioc 0 (U n)) (smallPrimes n)
        (fun z : ℕ×ℕ => if B33LowConductorSum.cutoff n<z.2*z.1 ∧ moebius z.1≠0 then
          (vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*F z.2 z.1 (common n z.1) else 0)).symm
  rw [hpair]
  have hmap (z : ℕ×ℕ) (hz : z ∈ originalLabels n) : common n z.1 ∈ commonLabels n := by
    have he := (mem_product.mp (mem_filter.mp hz).1).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n z.1,hn.ne'⟩,
      (Nat.gcd_le_right n (mem_Ioc.mp he).1).trans (mem_Ioc.mp he).2⟩
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro g hg
  have heq : (originalLabels n).filter (fun z => common n z.1=g)=B33ActualMPModuli.labels n g := by
    ext z
    simp only [originalLabels,B33ActualMPModuli.labels,mem_filter,mem_product]
    tauto
  rw [heq]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2.1]

theorem original_by_common (n : ℕ) (hn : 0 < n) (hH : 0 < mesh n) :
    B33ShrunkFrozenReduction.shrunkFrozen n=(2:ℂ)*
      ∑ g ∈ commonLabels n,∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
        selector (highChoice n 70) ip j*
          ∑ z ∈ B33ActualMPModuli.labels n g,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*
            cell n z.2 z.1 g j k (2^ip) := by
  rw [original_cells n hH]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  rw [sum_rows_by_common n hn (fun q e g =>
    ∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
      selector (highChoice n 70) ip j*cell n q e g j k (2^ip))]
  apply sum_congr rfl
  intro g hg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  apply sum_congr rfl
  intro ip hip
  apply sum_congr rfl
  intro z hz
  ring

end
end B33ShrunkCommonSource

end

section

namespace B33OriginalPieceRange

open Finset Filter B33FrozenData B33FrozenGridReduction B33MovingBoundaryGrid
open B33OriginalThinBoundary B33RamareCellRectangle B33OriginalShortGeometry
open B33OriginalFourierCoefficient B33OriginalConductorBlocks B33OriginalCellGate
open B33OriginalProductBoxes B33ShrunkCommonSource B33OriginalDyadicSource
open B33WeightedLongCoefficient B33OriginalLongLower
open scoped Classical
noncomputable section

def primeWeight (n g : ℕ) (h : ZMod (n+1)) : ℕ → ℕ → ℂ :=
  B33ActualWindowBlock.phaseWeight n h (fun _ v => B33RamareCellExpansion.longWeight n g v)

def longLabels (n g j k ip rj coarse fine im : ℕ) (h : ZMod (n+1)) : Finset ℕ :=
  (activeLong n g (2^rj)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse)
    (primeSet n (2^ip)) (longBox n g j k rj fine) (primeWeight n g h)).filter
      (fun m => m ∈ box im)

private theorem eventual_floor_lower (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) ≤ 2*(productFloor n k:ℝ)*(B33RHKernelMain.L n)^k := by
  filter_upwards [B33LogPower.eventually_log_le_rpow k (s:=1) (c:=1/2)
    (by norm_num) (by norm_num)] with n hn
  have hL : 0 < B33RHKernelMain.L n := by
    unfold B33RHKernelMain.L
    linarith [Real.log_natCast_nonneg n]
  have hsmall : 2 ≤ (n:ℝ)/(B33RHKernelMain.L n)^k := by
    apply (le_div_iff₀ (pow_pos hL k)).mpr
    simp only [Real.rpow_one] at hn
    linarith only [hn]
  have hfloor := B33ScaleFacts.floor_ge_half hsmall
  change (n:ℝ)/(B33RHKernelMain.L n)^k/2 ≤ (productFloor n k:ℝ) at hfloor
  have hh := (div_le_iff₀ (pow_pos hL k)).mp
    ((show (n:ℝ)/(B33RHKernelMain.L n)^k ≤ 2*(productFloor n k:ℝ) by linarith only [hfloor]))
  exact hh.trans_eq (by ring)

set_option maxRecDepth 2048 in

theorem eventually_actual_parameters : ∀ᶠ n : ℕ in atTop,
    ∀ (g j k ip rj coarse fine ic im : ℕ) (h : ZMod (n+1)),
      g ∈ commonLabels n → (j,k) ∈ activeBoxes n → 0 < B2 n →
      2 ≤ B33SmoothRankinBudget.smoothCut n →
      productFloor n 70 < 4*(2^ip)*(2^j) →
      (B33RamareShortIntervals.shortPrimes n g rj coarse fine).Nonempty →
      (conductorLabels n g ic).Nonempty →
      (longLabels n g j k ip rj coarse fine im h).Nonempty →
      B33HighPrimeOriginalRange.Parameters n g (2^ic) (2^rj) (2^im:ℕ) := by
  filter_upwards [eventual_floor_lower 70,B33HighPrimeOriginalRange.eventually_parameters]
    with n hfloor hparams
  intro g j k ip rj coarse fine ic im h hg hbox hB hD hkeep hI hC hA
  have hgD := (mem_filter.mp hg).1
  have hgU := (mem_filter.mp hg).2
  have hg₀ := Nat.pos_of_mem_divisors hgD
  have hn₀ := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hgD).2
  obtain ⟨m,hm⟩ := hA
  have hma := mem_filter.mp hm
  have hboxM := mem_Ico.mp hma.2
  have hα := (mem_filter.mp hma.1).2
  have hsup := B33OriginalLongCutoff.coefficient_support n g (2^rj) (U n)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) m
    (primeSet n (2^ip)) (longBox n g j k rj fine) (primeWeight n g h) hα
  have hupper : (2^im:ℕ)*(2^rj) ≤ n/g :=
    (Nat.mul_le_mul_right (2^rj) hboxM.1).trans hsup
  obtain ⟨hleft,hright,hleftY⟩ := short_fine_geometry n g rj coarse fine hD hI
  have hlow := coefficient_dyadic_lower n g j k rj fine (2^ip) (U n)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) m (2^im)
    (primeSet n (2^ip))
    (B33OriginalLongCutoff.cutWeight n g (2^rj) (primeWeight n g h)) hg₀ hB hbox
    hleft hright hleftY (fun p hp => (primeSet_specs n (2^ip) p hp).2.1) hα hboxM.2
  have hP : (productFloor n 70:ℝ) ≤ 32*(g:ℝ)*((2^im:ℕ)*(2^rj):ℕ) := by
    have hstep : 4*((2^ip)*(2^j)) ≤ 4*(8*g*((2^im)*(2^rj))) :=
      Nat.mul_le_mul_left 4 hlow
    have hN : productFloor n 70 ≤ 32*g*((2^im)*(2^rj)) :=
      calc
        _ ≤ 4*(2^ip)*(2^j) := hkeep.le
        _ = 4*((2^ip)*(2^j)) := by ring
        _ ≤ 4*(8*g*((2^im)*(2^rj))) := hstep
        _ = _ := by ring
    exact_mod_cast hN
  have hN : (n:ℝ) ≤ 64*(g:ℝ)*(((2^im:ℕ):ℝ)*((2^rj:ℕ):ℝ))*(B33RHKernelMain.L n)^70 := by
    have hL : 0 ≤ (B33RHKernelMain.L n)^70 := by positivity
    apply hfloor.trans
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 2)) hL).trans_eq
      (by push_cast; ring)
  obtain ⟨z,hz⟩ := hC
  have hc := (mem_filter.mp hz).2
  have hcg := B33ActualModulusGeometry.conductor_scaled_upper n g (2^ic) hn₀
    (conductorLabels n g ic) (filter_subset _ _) z hz hc
  exact hparams g (2^ic) (2^rj) (2^im:ℕ) hgD hgU (by positivity) hN
    (by exact_mod_cast hupper) (short_scale_upper n g rj coarse fine hI) hcg
    (short_cutoff n g rj coarse fine hI)

end
end B33OriginalPieceRange

end

section

namespace B33OriginalWindowSource

open Finset ArithmeticFunction B33FrozenData B33FrozenGridReduction B33FrozenRectangles
open B33FineAtCommonRectangle B33OriginalThinBoundary B33RamareShortIntervals
open B33RamareCellRectangle B33RamareCellExpansion B33MovingBoundaryGrid
open B33RamareCellPartition B33RamareWindowSource B33ActualWindowBlock
open B33ShrunkCommonSource B33SelectorMaskSource
open scoped Classical
noncomputable section

def block (n g j k P rj coarse fine : ℕ) : ℂ :=
  windowedBlock n g (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) j k
    (B33ActualMPModuli.labels n g) (shortPrimes n g rj coarse fine)
    (B33OriginalCellGate.primeSet n P) (longBox n g j k rj fine)
    (B33RamareWindowSource.lambda n) (B33RamareWindowSource.weight n g rj)

def sourceCell (n g j k P : ℕ) : ℂ :=
  if (j,k) ∈ activeBoxes n then
    (B33RHKernelMain.L n:ℂ)*∑ rj ∈ B33OriginalDyadicSource.indices n,
      ∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∑ fine ∈ range (4*fineMesh n),block n g j k P rj coarse fine
  else 0

theorem labels_cell (n g j k P : ℕ) (hn : 1 ≤ n) (hg : 0 < g) (hgN : g ∣ n)
    (hj : j ∈ dyadicRange n) (hk : k ∈ range (4*mesh n))
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hC : 0 < B33AbsoluteTailScales.primeMesh 1 n) (hF : 0 < fineMesh n) :
    (∑ z ∈ B33ActualMPModuli.labels n g,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*
      B33ShrunkCellSource.cell n z.2 z.1 g j k P)=sourceCell n g j k P := by
  by_cases hbox : (j,k) ∈ activeBoxes n
  · have ht := sum_congr rfl (fun (z : ℕ×ℕ) (_hz : z ∈ B33ActualMPModuli.labels n g) =>
      congrArg (fun a : ℂ => (vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*a)
        (cell_partition n z.2 z.1 g j k P hn hg hgN hD hC hF hbox))
    rw [ht]
    unfold sourceCell
    rw [if_pos hbox]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro rj hrj
    rw [sum_comm]
    apply sum_congr rfl
    intro coarse hc
    rw [sum_comm]
    apply sum_congr rfl
    intro fine hf
    exact labels_windowed n g j k P rj coarse fine hn hg hD hbox _ (fun _ h => h)
  · have he (z : ℕ×ℕ) : B33ShrunkCellSource.cell n z.2 z.1 g j k P=0 :=
      inactive_cell n z.2 z.1 g j k P hg hj hk hbox
    simp only [he,mul_zero,sum_const_zero,sourceCell,if_neg hbox]

theorem original_source (n : ℕ) (hn : 0 < n) (hH : 0 < mesh n)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hC : 0 < B33AbsoluteTailScales.primeMesh 1 n) (hF : 0 < fineMesh n) :
    B33ShrunkFrozenReduction.shrunkFrozen n=(2:ℂ)*
      ∑ g ∈ commonLabels n,∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),
        ∑ ip ∈ B33OriginalDyadicSource.indices n,
          selector (highChoice n 70) ip j*sourceCell n g j k (2^ip) := by
  rw [original_by_common n hn hH]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro g hg
  have hgD := (Nat.mem_divisors.mp (mem_filter.mp hg).1).1
  have hg₀ := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro ip hip
  rw [labels_cell n g j k (2^ip) (by omega) hg₀ hgD hj hk hD hC hF]

end
end B33OriginalWindowSource

end

section

namespace B33OriginalPieceBound

open Finset Filter B33FrozenData B33FrozenGridReduction B33MovingBoundaryGrid
open B33OriginalThinBoundary B33RamareCellRectangle B33OriginalShortGeometry
open B33OriginalFourierCoefficient B33OriginalConductorBlocks B33OriginalCellGate
open B33ShrunkCommonSource B33OriginalDyadicSource B33WeightedLongCoefficient
open B33OriginalPieceRange B33ActualMPBlock B33OriginalEnergyBudget
open scoped Classical
noncomputable section

def alpha (n g j k ip rj coarse fine : ℕ) (h : ZMod (n+1)) (m : ℕ) : ℂ :=
  coefficient (primeSet n (2^ip)) (longBox n g j k rj fine) (U n) g
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) m
    (B33OriginalLongCutoff.cutWeight n g (2^rj) (primeWeight n g h))

def lambda (n j k : ℕ) (h : ZMod (n+1)) : (ℕ×ℕ) → ℂ :=
  B33ActualWindowBlock.labelWeight n j k (B33RamareWindowSource.lambda n) h

def piece (n g j k ip rj coarse fine ic im : ℕ) (h : ZMod (n+1)) : ℂ :=
  ∑ m ∈ longLabels n g j k ip rj coarse fine im h,
    alpha n g j k ip rj coarse fine h m*
      labelRow n g (conductorLabels n g ic)
        (B33RamareShortIntervals.shortPrimes n g rj coarse fine) (lambda n j k h) m

theorem eventually_piece_bound (hGRH : TwistedGRH.GRHH) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (g j k ip rj coarse fine ic im : ℕ) (h : ZMod (n+1)),
      g ∈ commonLabels n → (j,k) ∈ activeBoxes n → 0 < B2 n →
      2 ≤ B33SmoothRankinBudget.smoothCut n →
      B33OriginalProductBoxes.productFloor n 70 < 4*(2^ip)*(2^j) →
      ‖piece n g j k ip rj coarse fine ic im h‖ ≤
        4*B33MovingBoundaryMass.tau g*((n/g:ℕ):ℝ)*(L₂ n)^9*(L₂ n)^(-A) := by
  filter_upwards [eventually_actual_parameters,B33HighPrimeMP.eventually_mp hGRH A 100 (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hRange hMP hn
  intro g j k ip rj coarse fine ic im h hg hbox hB hD hkeep
  let I := B33RamareShortIntervals.shortPrimes n g rj coarse fine
  let Sc := conductorLabels n g ic
  let Am := longLabels n g j k ip rj coarse fine im h
  let w := B33OriginalLongCutoff.cutWeight n g (2^rj) (primeWeight n g h)
  have hL₂ : 0 < L₂ n := by
    unfold L₂
    linarith [Real.log_natCast_nonneg n]
  have hnonneg : 0 ≤ 4*B33MovingBoundaryMass.tau g*((n/g:ℕ):ℝ)*(L₂ n)^9*(L₂ n)^(-A) := by
    unfold B33MovingBoundaryMass.tau
    positivity
  by_cases hI : I.Nonempty
  swap
  · have hIe : I=∅ := not_nonempty_iff_eq_empty.mp hI
    have he : piece n g j k ip rj coarse fine ic im h=0 := by
      unfold piece labelRow
      change (∑ m ∈ Am,alpha n g j k ip rj coarse fine h m*
        ∑ z ∈ Sc,lambda n j k h z*∑ r ∈ I,_)=0
      simp only [hIe,sum_empty,mul_zero,sum_const_zero]
    rw [he,norm_zero]
    exact hnonneg
  by_cases hSc : Sc.Nonempty
  swap
  · have hSe : Sc=∅ := not_nonempty_iff_eq_empty.mp hSc
    have he : piece n g j k ip rj coarse fine ic im h=0 := by
      unfold piece labelRow
      change (∑ m ∈ Am,alpha n g j k ip rj coarse fine h m*∑ z ∈ Sc,_)=0
      simp only [hSe,sum_empty,mul_zero,sum_const_zero]
    rw [he,norm_zero]
    exact hnonneg
  by_cases hAm : Am.Nonempty
  swap
  · have hAe : Am=∅ := not_nonempty_iff_eq_empty.mp hAm
    have he : piece n g j k ip rj coarse fine ic im h=0 := by
      change (∑ m ∈ Am,_)=0
      rw [hAe,sum_empty]
    rw [he,norm_zero]
    exact hnonneg
  have par := hRange g j k ip rj coarse fine ic im h hg hbox hB hD hkeep hI hSc hAm
  have hS : Sc ⊆ B33ActualMPModuli.labels n g := filter_subset _ _
  have hLam (z : ℕ×ℕ) (hz : z ∈ Sc) : ‖lambda n j k h z‖ ≤ 1 :=
    B33ActualWindowBlock.labelWeight_bound n j k Sc (B33RamareWindowSource.lambda n)
      (fun z hz => B33RamareWindowSource.lambda_bound n g hn z (hS hz)) h z hz
  let lam := B33ActualMPModuli.coefficient n Sc (lambda n j k h)
  have hl (c : ℕ) (_hc : c ∈ Ioc (2^ic) (2*(2^ic))) : ‖lam c‖ ≤ 1 :=
    B33ActualMPModuli.coefficient_norm n g Sc hS _ hLam c
  have hsupp (c : ℕ) (_hc : c ∈ Ioc (2^ic) (2*(2^ic))) (hc : lam c≠0) :
      (n/g).Coprime c ∧ Squarefree c := by
    have hs := B33ActualMPModuli.active_support n g Sc hS _ c hc
    exact ⟨hs.2,hs.1⟩
  have hmBox (m : ℕ) (hm : m ∈ Am) : (2^im:ℕ) ≤  m ∧ m < 2*(2^im) :=
    mem_Ico.mp (mem_filter.mp hm).2
  have hAlong (m : ℕ) (hm : m ∈ Am) : ((2^im:ℕ):ℝ) ≤  m ∧ (m:ℝ) ≤ 3*((2^im:ℕ):ℝ) := by
    have hh := hmBox m hm
    constructor
    · exact_mod_cast hh.1
    · exact_mod_cast hh.2.le.trans (by omega : 2*(2^im) ≤ 3*(2^im))
  have hgeom := short_window_geometry n g rj coarse fine hI
  have hhia := B33RamareShortIntervals.short_hi_target n g rj coarse fine par.gPositive par.cofactorProduct
  have hbound := hMP (n/g) (2^ic) (2^rj)
    (B33RamareShortIntervals.shortLo n rj coarse fine)
    (B33RamareShortIntervals.shortHi n rj coarse fine) (2^im:ℕ) par.longPositive
    (by positivity) par.aPositive par.shortPositive par.aUpper par.productUpper par.productLower
    par.modulusUpper (short_cutoff n g rj coarse fine hI) par.shortUpper par.shiftRatio
    hgeom.1 hgeom.2.1 hgeom.2.2 hhia Am (alpha n g j k ip rj coarse fine h) lam hAlong hl hsupp
  have heq : piece n g j k ip rj coarse fine ic im h=
      ∑ m ∈ Am,alpha n g j k ip rj coarse fine h m*
        B33HighPrimeDispersion.sourceRow (Ioc (2^ic) (2*(2^ic))) I lam (fun _ => 1) ((n/g:ℕ):ℤ) m := by
    apply sum_congr rfl
    intro m hm
    rw [B33ActualMPModuli.row_full_interval n g (2^ic) Sc hS (conductor_image n g ic)]
  have hV (v : ℕ) (hv : v ∈ longBox n g j k rj fine) : 0 < v :=
    (Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1
  have hP : primeSet n (2^ip) ⊆ Icc 1 n := by
    intro p hp
    have hh := primeSet_specs n (2^ip) p hp
    exact mem_Icc.mpr ⟨(large_specs hh.1).1.pos,hh.2.2.2⟩
  obtain ⟨m,hm⟩ := hAm
  have hma := mem_filter.mp hm
  have hc := (mem_filter.mp hma.1).2
  have hup := B33OriginalLongCutoff.coefficient_support n g (2^rj) (U n)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) m
    (primeSet n (2^ip)) (longBox n g j k rj fine) (primeWeight n g h) hc
  have hmY : m ≤ m*(2^rj) := by
    calc
      m = m*1 := by ring
      _ ≤ m*(2^rj) := Nat.mul_le_mul_left m (by
        have hp : 0 < (2:ℕ)^rj := by positivity
        omega)
  have hMN : 2^im ≤ n :=
    (hmBox m hm).1.trans (hmY.trans (hup.trans (Nat.div_le_self _ _)))
  have hXa : ((2^im:ℕ):ℝ)*((2^rj:ℕ):ℝ) ≤ ((n/g:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^rj) (hmBox m hm).1).trans hup
  have hwBase (p v : ℕ) : ‖primeWeight n g h p v‖ ≤ 1 := by
    rw [primeWeight,B33ActualWindowBlock.phaseWeight_norm]
    exact B33RamareCellExpansion.longWeight_bound n g v
  have hw (p v : ℕ) : ‖w p v‖ ≤ 1 :=
    B33OriginalLongCutoff.cutWeight_bound n g (2^rj) _ hwBase p v
  have henergy := energy_root n g (2^im)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse) par.gPositive (by positivity) hMN
    (primeSet n (2^ip)) (longBox n g j k rj fine) Am hP
    (fun m hm => mem_Ioc.mpr ⟨(by positivity : 0 < 2^im).trans_le (hmBox m hm).1, (hmBox m hm).2.le⟩) w hw
  rw [heq]
  apply hbound.trans
  calc
    _  ≤  (4*B33MovingBoundaryMass.tau g*Real.sqrt ((2^im:ℕ):ℝ)*(L₂ n)^9)*
        Real.sqrt ((2^im:ℕ):ℝ)*((2^rj:ℕ):ℝ)*(L₂ n)^(-A) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right henergy (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _)) (Real.rpow_nonneg hL₂.le _)
    _ = 4*B33MovingBoundaryMass.tau g*(((2^im:ℕ):ℝ)*((2^rj:ℕ):ℝ))*(L₂ n)^9*(L₂ n)^(-A) := by
      rw [show (4*B33MovingBoundaryMass.tau g*Real.sqrt ((2^im:ℕ):ℝ)*(L₂ n)^9)*
          Real.sqrt ((2^im:ℕ):ℝ)*((2^rj:ℕ):ℝ)*(L₂ n)^(-A)=
        4*B33MovingBoundaryMass.tau g*(Real.sqrt ((2^im:ℕ):ℝ))^2*((2^rj:ℕ):ℝ)*(L₂ n)^9*(L₂ n)^(-A) by ring,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    _  ≤  _ := by
      gcongr <;> (unfold B33MovingBoundaryMass.tau; positivity)

end
end B33OriginalPieceBound

end

section

namespace B33OriginalExpandedSource

open Finset ArithmeticFunction B33FrozenData B33FrozenGridReduction B33FrozenRectangles
open B33FineAtCommonRectangle B33OriginalThinBoundary B33RamareShortIntervals
open B33RamareCellRectangle B33RamareCellExpansion B33MovingBoundaryGrid
open B33OriginalWindowSource B33ActualWindowBlock B33OriginalConductorBlocks
open B33OriginalFourierCoefficient B33OriginalPieceRange B33OriginalPieceBound
open B33ShrunkCommonSource B33SelectorMaskSource B33OriginalDyadicSource
open B33IntervalFourierWeights
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

theorem block_as_pieces (n g j k ip rj coarse fine : ℕ) (hn : 1 ≤ n) :
    block n g j k (2^ip) rj coarse fine=
      ∑ h : ZMod (n+1),(majorant h:ℂ)*∑ ic ∈ indices n,∑ im ∈ indices n,
        piece n g j k ip rj coarse fine ic im h := by
  unfold block
  rw [window_conductors n g _ j k _ _ _ _ _ hn
    (fun p hp => (B33OriginalCellGate.primeSet_specs n (2^ip) p hp).2.2.2)]
  apply sum_congr rfl
  intro h hh
  apply congrArg (fun z : ℂ => (majorant h:ℂ)*z)
  apply sum_congr rfl
  intro ic hic
  have hphase : phaseWeight n h (B33RamareWindowSource.weight n g rj)=
      B33OriginalLongCutoff.cutWeight n g (2^rj) (primeWeight n g h) :=
    phase_cut n g (2^rj) h (fun _ v => longWeight n g v)
  rw [hphase]
  have hS (z : ℕ×ℕ) (hz : z ∈ conductorLabels n g ic) :=
    B33ActualModulusGeometry.label_specs n g z (mem_filter.mp hz).1
  have hP : B33OriginalCellGate.primeSet n (2^ip) ⊆ B33CenteredMixed.largePrimes n := by
    intro p hp
    exact (B33OriginalCellGate.primeSet_specs n (2^ip) p hp).1
  have hV (v : ℕ) (hv : v ∈ longBox n g j k rj fine) : 0 < v :=
    (Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1
  exact physical_dyadic n g (2^rj)
    (left (2^rj) (B33AbsoluteTailScales.primeMesh 1 n) coarse)
    (conductorLabels n g ic) (shortPrimes n g rj coarse fine)
    (B33OriginalCellGate.primeSet n (2^ip)) (longBox n g j k rj fine)
    (lambda n j k h) (primeWeight n g h) hn (by
      have hp : 0 < (2:ℕ)^rj := by positivity
      omega) hS hP hV

def expandedCell (n g j k ip : ℕ) : ℂ :=
  if (j,k) ∈ activeBoxes n then
    (B33RHKernelMain.L n:ℂ)*∑ rj ∈ indices n,
      ∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∑ fine ∈ range (4*fineMesh n),
          ∑ h : ZMod (n+1),(majorant h:ℂ)*∑ ic ∈ indices n,∑ im ∈ indices n,
            piece n g j k ip rj coarse fine ic im h
  else 0

theorem sourceCell_expansion (n g j k ip : ℕ) (hn : 1 ≤ n) :
    sourceCell n g j k (2^ip)=expandedCell n g j k ip := by
  unfold sourceCell expandedCell
  split_ifs
  · simp_rw [block_as_pieces n g j k ip _ _ _ hn]
  · rfl

theorem original_expansion (n : ℕ) (hn : 0 < n) (hH : 0 < mesh n)
    (hD : 2 ≤ B33SmoothRankinBudget.smoothCut n)
    (hC : 0 < B33AbsoluteTailScales.primeMesh 1 n) (hF : 0 < fineMesh n) :
    B33ShrunkFrozenReduction.shrunkFrozen n=(2:ℂ)*
      ∑ g ∈ commonLabels n,∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
        selector (highChoice n 70) ip j*expandedCell n g j k ip := by
  rw [original_source n hn hH hD hC hF]
  simp_rw [sourceCell_expansion n _ _ _ _ (by omega)]

end
end B33OriginalExpandedSource

end

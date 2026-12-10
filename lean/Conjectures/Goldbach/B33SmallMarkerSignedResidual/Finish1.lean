import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix7
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Matrix8
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough7
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared17
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared24
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9

section

namespace B33HighPrimeOuterCounts

open Finset B33FrozenData B33FrozenGridReduction B33FrozenRectangles
open B33OriginalDyadicSource B33OriginalThinBoundary B33ShrunkCommonSource
open B33IntervalFourierWeights
open B33MovingBoundaryMass (tau)
open B33RHKernelMain (L)
open B33OriginalEnergyBudget (L₂)
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

def rawCount (n : ℕ) : ℝ :=
  2*((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ)*((indices n).card:ℝ)^4*L n*
    ((range (4*B33AbsoluteTailScales.primeMesh 1 n)).card:ℝ)*((range (4*fineMesh n)).card:ℝ)*
      (∑ h : ZMod (n+1),majorant h)

theorem log_scales (n : ℕ) : 1 ≤ L n ∧ L n ≤ L₂ n ∧ 1 ≤ L₂ n := by
  unfold L L₂
  have hh := Real.log_natCast_nonneg n
  constructor
  · linarith
  · constructor <;> linarith

set_option maxRecDepth 4096 in
theorem prime_mesh_count (a n : ℕ) :
    ((range (4*B33AbsoluteTailScales.primeMesh a n)).card:ℝ) ≤
      36*(L₂ n)^(2*(a+40)+2) := by
  have hL := log_scales n
  have hp : 1 ≤ (L n)^(2*(a+40)+2) := one_le_pow₀ hL.1
  have hp₀ : (0:ℝ) ≤ (L n)^(2*(a+40)+2) := zero_le_one.trans hp
  have hc := Nat.ceil_lt_add_one (a:=8*(L n)^(2*(a+40)+2))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hp₀)
  change (B33AbsoluteTailScales.primeMesh a n:ℝ) < 8*(L n)^(2*(a+40)+2)+1 at hc
  rw [card_range,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 36*(L n)^(2*(a+40)+2) := by linarith only [hc,hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hL.1) hL.2.1 _) (by norm_num)

theorem majorant_count (n : ℕ) (hn : 1 ≤ n) :
    (∑ h : ZMod (n+1),majorant h) ≤ 5*L₂ n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hq : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(n+1:ℕ)) hq
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hnR.ne'] at hh
  have hm := B33IntervalFourierWeights.majorant_mass (M:=n+1)
  unfold L₂
  linarith only [hm,hh,hlog2,Real.log_natCast_nonneg n]

theorem divisor_mass (n : ℕ) :
    (∑ g ∈ commonLabels n,tau g*((n/g:ℕ):ℝ)) ≤ (n:ℝ)*(L₂ n)^2 := by
  have hsub : commonLabels n ⊆ Ioc 0 n := by
    intro g hg
    have hd := (mem_filter.mp hg).1
    exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)⟩
  have hH : (harmonic n:ℝ) ≤ L₂ n := by
    have hh := harmonic_le_one_add_log n
    unfold L₂
    linarith only [hh]
  calc
    _ ≤ ∑ g ∈ commonLabels n,(n:ℝ)*(g.divisors.card:ℝ)*(g:ℝ)⁻¹ := by
      apply sum_le_sum
      intro g hg
      have hh := mul_le_mul_of_nonneg_left
        (Nat.cast_div_le : ((n/g:ℕ):ℝ) ≤ (n:ℝ)/(g:ℝ))
        (show 0 ≤ tau g by unfold tau; positivity)
      exact hh.trans_eq (by unfold tau; ring)
    _ = (n:ℝ)*∑ g ∈ commonLabels n,(g.divisors.card:ℝ)*(g:ℝ)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ (n:ℝ)*∑ g ∈ Ioc 0 n,(g.divisors.card:ℝ)*(g:ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (Nat.cast_nonneg n)
    _ ≤ (n:ℝ)*(harmonic n:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (B33DivisorHarmonicBudget.divisor_harmonic n) (Nat.cast_nonneg n)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (B33DivisorMoment.real_harmonic_nonneg n) hH 2) (Nat.cast_nonneg n)

private theorem raw_algebra (x : ℝ) :
    2*(3*x)*(12*x^70)*(3*x)^4*x*(36*x^84)*(36*x^282)*(5*x)=37791360*x^443 := by ring

theorem raw_count_bound (n : ℕ) (hn : 1 ≤ n) : rawCount n ≤ 37791360*(L₂ n)^443 := by
  have hL := log_scales n
  have hJ : ((dyadicRange n).card:ℝ) ≤ 3*L₂ n :=
    (B33LowConductorSum.dyadic_count hn).trans (mul_le_mul_of_nonneg_left hL.2.1 (by norm_num))
  have hK : ((range (4*mesh n)).card:ℝ) ≤ 12*(L₂ n)^70 :=
    (B33LowConductorSum.mesh_count n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hL.1) hL.2.1 70) (by norm_num))
  have hI : ((indices n).card:ℝ) ≤ 3*L₂ n :=
    (B33OriginalDyadicSource.indices_card hn).trans (mul_le_mul_of_nonneg_left hL.2.1 (by norm_num))
  have hC : ((range (4*B33AbsoluteTailScales.primeMesh 1 n)).card:ℝ) ≤ 36*(L₂ n)^84 :=
    prime_mesh_count 1 n
  have hF : ((range (4*fineMesh n)).card:ℝ) ≤ 36*(L₂ n)^282 := prime_mesh_count 100 n
  have hW := majorant_count n hn
  have hW₀ : 0 ≤ ∑ h : ZMod (n+1),majorant h := sum_nonneg (fun h hh => (majorant_pos h).le)
  have hL₀ : 0 ≤ L n := zero_le_one.trans hL.1
  have hL₂ : 0 ≤ L₂ n := zero_le_one.trans hL.2.2
  have hLL : L n ≤ L₂ n := hL.2.1
  calc
    _ ≤ 2*(3*L₂ n)*(12*(L₂ n)^70)*(3*L₂ n)^4*L₂ n*
        (36*(L₂ n)^84)*(36*(L₂ n)^282)*(5*L₂ n) := by unfold rawCount; gcongr
    _ = _ := raw_algebra (L₂ n)

private theorem ceil_positive {x : ℝ} (hx : 0 < x) : 0 < ⌈x⌉₊ := by
  have hh : (0:ℝ) < (⌈x⌉₊:ℝ) := hx.trans_le (Nat.le_ceil _)
  exact_mod_cast hh

theorem prime_mesh_positive (a n : ℕ) : 0 < B33AbsoluteTailScales.primeMesh a n := by
  have hL : 0 < L n := zero_lt_one.trans_le (log_scales n).1
  exact ceil_positive (by positivity : (0:ℝ) < 8*(L n)^(2*(a+40)+2))

theorem basic_scales (n : ℕ) (hn : 1 ≤ n) :
    0 < B2 n ∧ 0 < mesh n ∧ 2 ≤ B33SmoothRankinBudget.smoothCut n ∧
      0 < B33AbsoluteTailScales.primeMesh 1 n ∧ 0 < fineMesh n := by
  have hL : 0 < L n := zero_lt_one.trans_le (log_scales n).1
  have hb : 0 < B2 n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num : (0:ℝ) ≤ 1/3))
  have hm : 0 < mesh n := ceil_positive (by positivity : (0:ℝ) < 2*(L n)^70)
  have he : (1:ℝ) ≤ Real.exp ((B33SmoothRankinBudget.t n)^12) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
      (by positivity : (0:ℝ) ≤ (B33SmoothRankinBudget.t n)^12)
  have hD : 2 ≤ B33SmoothRankinBudget.smoothCut n := by
    have hh : (2:ℝ) ≤ (B33SmoothRankinBudget.smoothCut n:ℝ) :=
      (by linarith only [he] : (2:ℝ) ≤ 2*Real.exp ((B33SmoothRankinBudget.t n)^12)).trans (Nat.le_ceil _)
    exact_mod_cast hh
  exact ⟨hb,hm,hD,prime_mesh_positive 1 n,prime_mesh_positive 100 n⟩

end
end B33HighPrimeOuterCounts

end

section

namespace B33HighPrimeOuterTriangle

open Finset B33FrozenGridReduction B33FrozenRectangles B33OriginalDyadicSource
open B33OriginalThinBoundary B33ShrunkCommonSource B33IntervalFourierWeights
open B33SelectorMaskSource B33HighPrimeOuterCounts
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

abbrev Pieces (n : ℕ) := ∀ (g j k ip rj coarse fine ic im : ℕ),ZMod (n+1) → ℂ

def cell (n : ℕ) (b : Pieces n) (g j k ip : ℕ) : ℂ :=
  if (j,k) ∈ activeBoxes n then
    (L n:ℂ)*∑ rj ∈ indices n,∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
      ∑ fine ∈ range (4*fineMesh n),∑ h : ZMod (n+1),(majorant h:ℂ)*
        ∑ ic ∈ indices n,∑ im ∈ indices n,b g j k ip rj coarse fine ic im h
  else 0

def family (n : ℕ) (b : Pieces n) : ℂ :=
  (2:ℂ)*∑ g ∈ commonLabels n,∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
    selector (highChoice n 70) ip j*cell n b g j k ip

def cellCount (n : ℕ) : ℝ :=
  L n*((indices n).card:ℝ)^3*((range (4*B33AbsoluteTailScales.primeMesh 1 n)).card:ℝ)*
    ((range (4*fineMesh n)).card:ℝ)*(∑ h : ZMod (n+1),majorant h)

private theorem finite_norm {ι : Type*} (S : Finset ι) (f : ι → ℂ) (T : ℝ)
    (hf : ∀ i ∈ S,‖f i‖ ≤ T) : ‖∑ i ∈ S,f i‖ ≤ (S.card:ℝ)*T := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ S,T := sum_le_sum hf
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem weighted_norm {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℂ) (T : ℝ)
    (hw : ∀ i,0 ≤ w i) (hf : ∀ i,‖f i‖ ≤ T) :
    ‖∑ i,(w i:ℂ)*f i‖ ≤ (∑ i,w i)*T := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i,w i*T := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = _ := by rw [sum_mul]

theorem cellCount_nonneg (n : ℕ) : 0 ≤ cellCount n := by
  have hL : 0 ≤ L n := zero_le_one.trans (log_scales n).1
  have hW : 0 ≤ ∑ h : ZMod (n+1),majorant h := sum_nonneg (fun h hh => (majorant_pos h).le)
  unfold cellCount
  positivity

theorem inner_bound (n : ℕ) (b : Pieces n) (g j k ip rj coarse fine : ℕ) (T : ℝ)
    (hb : ∀ h : ZMod (n+1),∀ ic ∈ indices n,∀ im ∈ indices n,
      ‖b g j k ip rj coarse fine ic im h‖ ≤ T) :
    ‖∑ h : ZMod (n+1),(majorant h:ℂ)*∑ ic ∈ indices n,∑ im ∈ indices n,
        b g j k ip rj coarse fine ic im h‖ ≤
      (∑ h : ZMod (n+1),majorant h)*(((indices n).card:ℝ)*(((indices n).card:ℝ)*T)) := by
  apply weighted_norm _ _ _ (fun h => (majorant_pos h).le)
  intro h
  apply finite_norm
  intro ic hic
  exact finite_norm _ _ T (fun im him => hb h ic hic im him)

theorem cell_bound (n : ℕ) (b : Pieces n) (g j k ip : ℕ) (T : ℝ)
    (ha : (j,k) ∈ activeBoxes n)
    (hb : ∀ rj ∈ indices n,∀ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
      ∀ fine ∈ range (4*fineMesh n),∀ h : ZMod (n+1),∀ ic ∈ indices n,∀ im ∈ indices n,
        ‖b g j k ip rj coarse fine ic im h‖ ≤ T) : ‖cell n b g j k ip‖ ≤ cellCount n*T := by
  have hsum : ‖∑ rj ∈ indices n,∑ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
      ∑ fine ∈ range (4*fineMesh n),∑ h : ZMod (n+1),(majorant h:ℂ)*
        ∑ ic ∈ indices n,∑ im ∈ indices n,b g j k ip rj coarse fine ic im h‖ ≤
      ((indices n).card:ℝ)*(((range (4*B33AbsoluteTailScales.primeMesh 1 n)).card:ℝ)*
        (((range (4*fineMesh n)).card:ℝ)*((∑ h : ZMod (n+1),majorant h)*
          (((indices n).card:ℝ)*(((indices n).card:ℝ)*T))))) := by
    apply finite_norm
    intro rj hrj
    apply finite_norm
    intro coarse hc
    apply finite_norm
    intro fine hf
    exact inner_bound n b g j k ip rj coarse fine T (hb rj hrj coarse hc fine hf)
  have hL : 0 ≤ L n := zero_le_one.trans (log_scales n).1
  unfold cell
  rw [if_pos ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
  apply (mul_le_mul_of_nonneg_left hsum hL).trans_eq
  unfold cellCount
  ring

theorem selected_cell_bound (n : ℕ) (b : Pieces n) (g j k ip : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hb : highChoice n 70 ip j → (j,k) ∈ activeBoxes n →
      ∀ rj ∈ indices n,∀ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∀ fine ∈ range (4*fineMesh n),∀ h : ZMod (n+1),∀ ic ∈ indices n,∀ im ∈ indices n,
          ‖b g j k ip rj coarse fine ic im h‖ ≤ T) :
    ‖selector (highChoice n 70) ip j*cell n b g j k ip‖ ≤ cellCount n*T := by
  have hnonneg := mul_nonneg (cellCount_nonneg n) hT
  by_cases hc : highChoice n 70 ip j
  · rw [selector,if_pos hc,one_mul]
    by_cases ha : (j,k) ∈ activeBoxes n
    · exact cell_bound n b g j k ip T ha (hb hc ha)
    · rw [cell,if_neg ha,norm_zero]
      exact hnonneg
  · rw [selector,if_neg hc,zero_mul,norm_zero]
    exact hnonneg

theorem family_bound (n : ℕ) (b : Pieces n) (T : ℕ → ℝ)
    (hT : ∀ g ∈ commonLabels n,0 ≤ T g)
    (hb : ∀ g ∈ commonLabels n,∀ j ∈ dyadicRange n,∀ k ∈ range (4*mesh n),∀ ip ∈ indices n,
      highChoice n 70 ip j → (j,k) ∈ activeBoxes n →
      ∀ rj ∈ indices n,∀ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∀ fine ∈ range (4*fineMesh n),∀ h : ZMod (n+1),∀ ic ∈ indices n,∀ im ∈ indices n,
          ‖b g j k ip rj coarse fine ic im h‖ ≤ T g) :
    ‖family n b‖ ≤ rawCount n*∑ g ∈ commonLabels n,T g := by
  have hg (g : ℕ) (hg : g ∈ commonLabels n) :
      ‖∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
        selector (highChoice n 70) ip j*cell n b g j k ip‖ ≤
      ((dyadicRange n).card:ℝ)*(((range (4*mesh n)).card:ℝ)*
        (((indices n).card:ℝ)*(cellCount n*T g))) := by
    apply finite_norm
    intro j hj
    apply finite_norm
    intro k hk
    apply finite_norm
    intro ip hip
    exact selected_cell_bound n b g j k ip (T g) (hT g hg) (hb g hg j hj k hk ip hip)
  unfold family
  rw [norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ 2*∑ g ∈ commonLabels n,‖∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),∑ ip ∈ indices n,
        selector (highChoice n 70) ip j*cell n b g j k ip‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ 2*∑ g ∈ commonLabels n,((dyadicRange n).card:ℝ)*(((range (4*mesh n)).card:ℝ)*
        (((indices n).card:ℝ)*(cellCount n*T g))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hg) (by norm_num)
    _ = _ := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro g hg
      unfold rawCount cellCount
      ring

end
end B33HighPrimeOuterTriangle

end

section

namespace B33HighPrimeOuterBudget

open Finset B33FrozenGridReduction B33FrozenRectangles B33OriginalDyadicSource
open B33OriginalThinBoundary B33ShrunkCommonSource B33SelectorMaskSource
open B33HighPrimeOuterCounts B33HighPrimeOuterTriangle
open B33MovingBoundaryMass (tau)
open B33OriginalEnergyBudget (L₂)
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

private theorem budget_algebra (x N A : ℝ) (hx : 0 < x) :
    (37791360*x^443)*((4*x^9*x^(-A))*(N*x^2))=151165440*N*x^(454-A) := by
  calc
    _ = 151165440*N*(x^454*x^(-A)) := by ring
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_add hx]
      simp only [Nat.cast_ofNat,sub_eq_add_neg]

theorem family_log_bound (n : ℕ) (hn : 1 ≤ n) (A : ℝ) (b : Pieces n)
    (hb : ∀ g ∈ commonLabels n,∀ j ∈ dyadicRange n,∀ k ∈ range (4*mesh n),∀ ip ∈ indices n,
      highChoice n 70 ip j → (j,k) ∈ activeBoxes n →
      ∀ rj ∈ indices n,∀ coarse ∈ range (4*B33AbsoluteTailScales.primeMesh 1 n),
        ∀ fine ∈ range (4*fineMesh n),∀ h : ZMod (n+1),∀ ic ∈ indices n,∀ im ∈ indices n,
          ‖b g j k ip rj coarse fine ic im h‖ ≤
            4*tau g*((n/g:ℕ):ℝ)*(L₂ n)^9*(L₂ n)^(-A)) :
    ‖family n b‖ ≤ 151165440*(n:ℝ)*(L₂ n)^(454-A) := by
  let T : ℕ → ℝ := fun g => 4*tau g*((n/g:ℕ):ℝ)*(L₂ n)^9*(L₂ n)^(-A)
  have hL : 0 < L₂ n := zero_lt_one.trans_le (log_scales n).2.2
  have hT (g : ℕ) (_hg : g ∈ commonLabels n) : 0 ≤ T g := by
    dsimp only [T]
    unfold tau
    positivity
  have hf := family_bound n b T hT hb
  have hsum : (∑ g ∈ commonLabels n,T g) ≤
      (4*(L₂ n)^9*(L₂ n)^(-A))*((n:ℝ)*(L₂ n)^2) := by
    calc
      _ = (4*(L₂ n)^9*(L₂ n)^(-A))*∑ g ∈ commonLabels n,tau g*((n/g:ℕ):ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro g hg
        dsimp only [T]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (divisor_mass n) (by positivity)
  calc
    _ ≤ rawCount n*∑ g ∈ commonLabels n,T g := hf
    _ ≤ (37791360*(L₂ n)^443)*((4*(L₂ n)^9*(L₂ n)^(-A))*((n:ℝ)*(L₂ n)^2)) :=
      mul_le_mul (raw_count_bound n hn) hsum (sum_nonneg hT) (by positivity)
    _ = _ := budget_algebra (L₂ n) (n:ℝ) A hL

end
end B33HighPrimeOuterBudget

end

section

namespace B33HighPrimeShrunkBudget

open Filter Finset B33HighPrimeOuterCounts B33HighPrimeOuterTriangle B33HighPrimeOuterBudget
open B33OriginalExpandedSource B33OriginalPieceBound
open B33OriginalEnergyBudget (L₂)
open scoped Classical
noncomputable section

local instance period_neZero (n : ℕ) : NeZero (n+1) := ⟨by omega⟩

theorem original_family (n : ℕ) (hn : 1 ≤ n) :
    B33ShrunkFrozenReduction.shrunkFrozen n=family n (piece n) := by
  have hs := basic_scales n hn
  rw [original_expansion n (by omega) hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2]
  rfl

theorem eventually_shrunk_bound (hGRH : TwistedGRH.GRHH) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,‖B33ShrunkFrozenReduction.shrunkFrozen n‖ ≤
      151165440*(n:ℝ)*(L₂ n)^(454-A) := by
  filter_upwards [eventually_piece_bound hGRH A,eventually_ge_atTop (1:ℕ)] with n hp hn
  have hs := basic_scales n hn
  rw [original_family n hn]
  apply family_log_bound n hn A (piece n)
  intro g hg j hj k hk ip hip hselect hactive rj hrj coarse hc fine hf h ic hic im him
  exact hp g j k ip rj coarse fine ic im h hg hactive hs.1 hs.2.2.1 hselect.1

theorem eventually_shrunk_600 (hGRH : TwistedGRH.GRHH) :
    ∀ᶠ n : ℕ in atTop,‖B33ShrunkFrozenReduction.shrunkFrozen n‖ ≤
      151165440*(n:ℝ)*(L₂ n)^(-146:ℝ) := by
  simpa only [show (454:ℝ)-600=(-146:ℝ) by norm_num] using eventually_shrunk_bound hGRH 600

end
end B33HighPrimeShrunkBudget

end

section

namespace B33OriginalFinalRate

open Filter
noncomputable section

theorem eventually_scaled_log_rate (C s ε : ℝ) (hC : 0 ≤ C) (hs : 1 ≤ s) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      C*(n:ℝ)*(2+Real.log (n:ℝ))^(-s) ≤ ε*(n:ℝ) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C/ε)
  filter_upwards [hlog] with n hn
  change C/ε ≤ Real.log (n:ℝ) at hn
  have hL : 1 ≤ 2+Real.log (n:ℝ) := by linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 < 2+Real.log (n:ℝ) := zero_lt_one.trans_le hL
  have hbig : C/ε ≤ 2+Real.log (n:ℝ) := by linarith only [hn]
  have hp : (2+Real.log (n:ℝ))^(-s) ≤ (2+Real.log (n:ℝ))⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show -s ≤ (-1:ℝ) by linarith only [hs])
  have hratio : C/(2+Real.log (n:ℝ)) ≤ ε := by
    apply (div_le_iff₀ hL₀).mpr
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hbig
  calc
    _ ≤ C*(n:ℝ)*(2+Real.log (n:ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC (Nat.cast_nonneg n))
    _ = (C/(2+Real.log (n:ℝ)))*(n:ℝ) := by ring
    _ ≤ ε*(n:ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg n)

theorem final_degree_rate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (151165440:ℝ)*(n:ℝ)*(2+Real.log (n:ℝ))^(-146:ℝ) ≤ ε*(n:ℝ) :=
  eventually_scaled_log_rate 151165440 146 ε (by norm_num) (by norm_num) hε

end
end B33OriginalFinalRate

end

section

namespace B33OriginalShrunkFinish

open Filter
noncomputable section

theorem shrunk_norm_small (hGRH : TwistedGRH.GRHH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖B33ShrunkFrozenReduction.shrunkFrozen n‖ ≤ ε*(n:ℝ) := by
  filter_upwards [B33HighPrimeShrunkBudget.eventually_shrunk_600 hGRH,
    B33OriginalFinalRate.final_degree_rate ε hε] with n hbound hrate
  exact hbound.trans (by simpa only [B33OriginalEnergyBudget.L₂] using hrate)

theorem shrunk_lowerSmall (hGRH : TwistedGRH.GRHH) :
    B33TargetBridge.lowerSmall B33ShrunkFrozenReduction.shrunkFrozen := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shrunk_norm_small hGRH ε hε)
  refine ⟨N,?_⟩
  intro n hn _heven
  have hre := (Complex.abs_re_le_norm (B33ShrunkFrozenReduction.shrunkFrozen n)).trans (hN n hn)
  exact (abs_le.mp hre).1

end
end B33OriginalShrunkFinish

end

section

namespace B33Solved
noncomputable section

theorem original_frozen (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    B33TargetBridge.FrozenTarget :=
  B33FrozenNormAssembly.frozen_of_norm_bounds hRH hGRH
    (B33HighPrimeRoughFinish.rough_norm_small hRH hGRH)
    (B33OriginalShrunkFinish.shrunk_norm_small hGRH)

theorem solved : B33TargetBridge.FrozenTarget :=
  original_frozen riemannHypothesis LFunction_ne_zero_of_half_lt_re

end
end B33Solved

end

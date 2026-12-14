import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part092
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part091
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part090
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part087
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part086
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024

section
namespace GoldbachDot.HinzColemanInductionGlue
open HinzColemanActualPartition HinzColemanActualCells HinzColemanActualFar HinzColemanExactStep
open HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanInductionSlack
open HinzColemanLargeParam HinzColemanUpperStop HinzColemanProfile HinzColemanProfileFloor
open HinzColemanDirectWitness HinzColemanDirectCertificate HinzColemanInductionStep
open HinzColemanTailAbsorption HinzSieveDimensionOne HinzVaughan HinzDivisorMoment
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def slidingHeight (D : ℝ) : ℝ := 30*(1+Real.log (Real.log D))
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def endGrid (D : ℝ) : ℕ := ⌊24*slidingHeight D⌋₊+72
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def highConstant (r s : ℝ) : ℝ := 16*(levelConstant r s)^5
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
noncomputable def initialConstant (r s : ℝ) : ℝ := highConstant r s + farConstant r s

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem slidingHeight_bounds {D : ℝ} (hLog : 1≤ Real.log D) (even : Bool) :
    tableSize≤ endGrid D ∧ slidingHeight D+1≤ cellNode even (endGrid D) ∧
      cellNode even (endGrid D)≤ slidingHeight D+6 := by
  have hH : 30≤ slidingHeight D := by
    unfold slidingHeight
    linarith [Real.log_nonneg hLog]
  unfold endGrid
  have h0 : 0≤24*slidingHeight D := by linarith
  have hf := Nat.floor_le h0
  have hf' := Nat.lt_floor_add_one (24*slidingHeight D)
  refine ⟨?_,?_,?_⟩
  · unfold tableSize
    have hh : 720≤⌊24*slidingHeight D⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  · unfold cellNode cellBase
    push_cast
    cases even <;> norm_num <;> linarith only [hf']
  · unfold cellNode cellBase
    push_cast
    cases even <;> norm_num <;> linarith only [hf]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem meshIndex_le_height (even : Bool) {s H : ℝ} (hb : parentBase even≤ s) (hH : s≤ H) :
    ((meshIndex even s:ℕ):ℝ)≤24*H := by
  unfold meshIndex
  have h := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ)≤24) (sub_nonneg.mpr hb))
  linarith [base_ge_one even]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
def LargeConditions (r s D : ℝ) : Prop :=
  8< D ∧ 2≤ Real.log D ∧ slidingHeight D+6≤ Real.log D ∧
  150*initialConstant r s≤(1/200:ℝ)*(1/100000)*slidingHeight D ∧
  initialConstant r s≤(1/200000:ℝ)*slidingHeight D ∧
  9*sieveDensityConstant r s/Real.log D≤1/200000 ∧
  ∀ {u v : ℝ},1≤ u → u≤ v → v-u≤1/24 → v≤ slidingHeight D+6 →
    (1+sieveDensityConstant r s*u/Real.log D)*(v-u+sieveDensityConstant r s*v^2/Real.log D)
      ≤(1001/1000:ℝ)*(1/24)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem initialConstant_nonneg {r s : ℝ} (ht : r+s=1) (hr : 1< r) :
    0≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant highConstant farConstant
  positivity

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem farConstant_le_initial {r s : ℝ} (ht : r+s=1) (hr : 1< r) :
    farConstant r s≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant highConstant
  exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem highConstant_le_initial {r s : ℝ} (ht : r+s=1) (hr : 1< r) :
    highConstant r s≤ initialConstant r s := by
  have h := levelConstant_pos ht hr
  unfold initialConstant farConstant
  exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem actual_large_step {r s D x C : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1< r)
    (even : Bool) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=>normI q≤ normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤ x) (hx : 3≤ x) (hC : 0≤ C) (hCond : LargeConditions r s D)
    (hbase : parentBase even≤ sieveParam D x)
    (hIH : ∀ z∈suffixRows L, cellBase even≤ sieveParam D (normI z.1) →
      normalizedLoss (D/normI z.1) (normI z.1) (!even) z.2≤
        recAmp C (D/normI z.1)*stateProfile (!even) (sieveParam (D/normI z.1) (normI z.1))) :
    normalizedLoss D x even L≤ recAmp C D*stateProfile even (sieveParam D x) := by
  obtain ⟨hD8,hLog,hY0,hTailK,hTailAbs,hSeed,hGrid⟩ := hCond
  let S := sieveParam D x
  let H := slidingHeight D
  let N := endGrid D
  let R := stateProfile even S
  let A := recAmp C D
  have hR := stateProfile_ge_zero even S
  have hD : 1< D := by linarith
  have hx1 : 1< x := by linarith
  have hLog1 : 1≤ Real.log D := by linarith
  have hS1 : 1≤ S := (base_ge_one even).trans hbase
  have hxD := (param_le_iff hD hx1).mp hS1
  have hH : 1≤ H := by unfold H slidingHeight; linarith [Real.log_nonneg hLog1]
  have hA : 1≤ A := recAmp_ge_one hC hD
  have hK := initialConstant_nonneg ht hr
  have hBound {m : ℝ} (hm : H≤ m) (hi : ((meshIndex even S:ℕ):ℝ)≤24*m) :
      initialConstant r s*Real.exp (-m)≤(1/200:ℝ)*R := by
    have hh := exponential_tail_floor (hH.trans hm) hK (by norm_num : (0:ℝ)<1/200)
      (hTailK.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) (meshIndex even S) hi
    cases even
    · exact hh.2
    · exact hh.1
  by_cases hSH : H≤ S
  · have h := direct_normalized_high ht hn hr hx hxD hLog1 even L hL hP hNx hSH
    change normalizedLoss D x even L≤ A*R
    calc
      _ ≤ highConstant r s*Real.exp (-S)/Real.log D := h
      _ ≤ highConstant r s*Real.exp (-S) := div_le_self
        (mul_nonneg (by unfold highConstant; positivity [levelConstant_pos ht hr]) (Real.exp_nonneg _)) hLog1
      _ ≤ initialConstant r s*Real.exp (-S) :=
        mul_le_mul_of_nonneg_right (highConstant_le_initial ht hr) (Real.exp_nonneg _)
      _ ≤ (1/200:ℝ)*R := hBound hSH (meshIndex_le_height even hbase le_rfl)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (1/200:ℝ)≤1).trans hA) hR
  · have hSH' : S≤ H := le_of_not_ge hSH
    obtain ⟨hN,hNlo,hNhi⟩ := slidingHeight_bounds hLog1 even
    have hlog2 : Real.log 2<1 := by
      have hh := Real.log_lt_sub_one_of_pos (x:=2) (by norm_num) (by norm_num)
      linarith
    have hY : 2< D^((cellNode even N)⁻¹) := by
      apply (Real.lt_rpow_iff_log_lt (by norm_num : (0:ℝ)<2) (zero_lt_one.trans hD)).mpr
      rw [←div_eq_inv_mul]
      have he : 1≤ Real.log D/(cellNode even N) := by
        apply (le_div_iff₀ (cellNode_pos even N)).mpr
        rw [one_mul]
        exact hNhi.trans hY0
      exact hlog2.trans_le he
    have hBulk := medium_bulk_bound ht hn hr even N L hL hord hP hNx hx1 hD hC hY
      (fun hu huv hw hv=>hGrid hu huv hw (hv.trans hNhi)) hIH
    have hFar := scaledFarRows_actual_bound ht hn hr even N L hL hP hNx hord hx hD hLog
      (show 30*(1+Real.log (Real.log D))≤ H from le_rfl) hNlo
    have hFar1 : scaledFarRows D x even N L (fun z=>childNormalized D even z.1 z.2)≤(1/200:ℝ)*R :=
      hFar.trans ((mul_le_mul_of_nonneg_right (farConstant_le_initial ht hr) (Real.exp_nonneg _)).trans
        (hBound le_rfl (meshIndex_le_height even hbase hSH')))
    have hFar2 : scaledFarRows D x even N L (fun z=>childNormalized D even z.1 z.2)≤1/200000 := by
      refine hFar.trans ?_
      have hExp : 1+H≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have he : farConstant r s≤ initialConstant r s := farConstant_le_initial ht hr
      linarith only [hTailAbs,hExp,he]
    have hg := gridMass_profile_upper even S N hN
    have hG0 := gridMass_nonneg even S N
    have hAB : 0≤ A := zero_le_one.trans hA
    rw [normalizedLoss_grid_decomp D x even hD L hP hbase hNx N]
    by_cases he : even=false ∧ meshIndex even S< tableSize
    · obtain ⟨he,hi⟩ := he
      subst even
      have hs : stopPart D x false L≤ seed (meshIndex false S)+1/200000 :=
        upper_stop_table_bound ht hn hr hD8 hx1 L hL hord hP hNx hbase hSeed
      have hSeedR : parentSeed false S=seed (meshIndex false S)+1/100000 := by simp [parentSeed,hi]
      have hSeed0 : 0≤ parentSeed false S := by rw [hSeedR]; exact add_nonneg (le_max_left _ _) (by norm_num)
      calc
        _ ≤ (seed (meshIndex false S)+1/200000) +
              (199/200:ℝ)*A*gridMass false S N +1/200000 :=
          ( add_le_add (add_le_add hs hBulk) hFar2)
        _ ≤ A*(parentSeed false S+gridMass false S N) := by
          rw [mul_add,hSeedR]
          have h1 := mul_le_mul_of_nonneg_right hA
            (show 0≤seed (meshIndex false S)+1/100000 by rwa [←hSeedR])
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (199/200:ℝ)≤1) hAB) hG0
          nlinarith only [h1,h2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hg hAB
    · have hzero : stopPart D x even L=0 ∧ parentSeed even S=0 := by
        cases even
        · have hi : tableSize≤ meshIndex false S := by simpa using (show ¬meshIndex false S< tableSize from fun h=>he ⟨rfl,h⟩)
          have h3 := upper_high_seed_zero hbase hi
          refine ⟨upper_stop_eq_zero_of_three D x hD L hP hNx h3,?_⟩
          have hk : (288:ℝ)≤(meshIndex false S:ℕ) := by exact_mod_cast (show 288≤ meshIndex false S from hi)
          have hZ : seed (meshIndex false S)=0 := max_eq_left (by linarith)
          simp [parentSeed,hZ,not_lt_of_ge hi]
        · simp [stopPart,parentSeed]
      rw [hzero.1,zero_add]
      have hG : gridMass even S N≤ R := by rw [hzero.2,zero_add] at hg; exact hg
      have hSl : (1/200:ℝ)≤(1/200:ℝ)*A := by
        have h := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤1/200)
        simpa only [mul_one] using h
      calc
        _ ≤ (199/200:ℝ)*A*gridMass even S N+(1/200:ℝ)*R := add_le_add hBulk hFar1
        _ ≤ (199/200:ℝ)*A*R+(1/200:ℝ)*A*R := add_le_add
          (mul_le_mul_of_nonneg_left hG (by positivity))
          (mul_le_mul_of_nonneg_right hSl hR)
        _ = _ := by change _ = A*R; ring
end GoldbachDot.HinzColemanInductionGlue

end

section
namespace GoldbachDot.HinzColemanInduction
open HinzColemanActualPartition HinzColemanActualCells HinzColemanActualFar HinzColemanExactStep
open HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanInductionSlack
open HinzColemanLargeParam HinzColemanProfile HinzColemanProfileFloor
open HinzColemanInductionStep HinzColemanInductionGlue
open HinzRosserTotalRecurrence HinzRosserFirstBreach HinzSieveDimensionOne
open HinzVaughan HinzDivisorMoment
open Filter Asymptotics
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
private theorem kappa_nonneg {r s : ℝ} (ht : r+s=1) (hr : 1<r) :
    0≤sieveDensityConstant r s := by
  unfold sieveDensityConstant
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc := HinzMertensSecond.mertensC_nonneg ht hr
  exact mul_nonneg h2.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem largeConditions_eventual {r s : ℝ} (ht : r+s=1) (hr : 1<r) :
    ∀ᶠ D : ℝ in atTop,LargeConditions r s D := by
  let K := sieveDensityConstant r s
  let C := initialConstant r s
  have hK : 0≤K := kappa_nonneg ht hr
  obtain ⟨Y,hY,hGrid⟩ := grid_slack_for_induction hK
    (by norm_num : (0:ℝ)<1/24) (by norm_num : (1/24:ℝ)≤1) (by norm_num : (0:ℝ)<40)
  have hSmall := (Real.isLittleO_log_id_atTop).def (by norm_num : (0:ℝ)<1/100)
  have hL0 := Real.tendsto_log_atTop.eventually_ge_atTop (max 100 (1800000*K))
  have hLog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (max (1000000000*C) (200000*C))
  filter_upwards [eventually_gt_atTop (8:ℝ),eventually_ge_atTop Y,hL0,hLog,
    Real.tendsto_log_atTop.eventually hSmall] with D hD hY0 hL hH hS
  have hL100 : (100:ℝ)≤Real.log D := (le_max_left _ _).trans hL
  have hL1 : 1≤Real.log D := by linarith
  have h0 := Real.log_nonneg hL1
  have hHC : (1000000000:ℝ)*C≤Real.log (Real.log D) := (le_max_left _ _).trans hH
  have hHe : (200000:ℝ)*C≤Real.log (Real.log D) := (le_max_right _ _).trans hH
  simp only [id_eq] at hS
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (zero_le_one.trans hL1)] at hS
  refine ⟨hD,by linarith,?_ ,?_ ,?_ ,?_ ,?_⟩
  · unfold slidingHeight
    linarith
  · unfold slidingHeight
    linarith only [hHC,show (0:ℝ)≤C from initialConstant_nonneg ht hr]
  · unfold slidingHeight
    linarith only [hHe,show (0:ℝ)≤C from initialConstant_nonneg ht hr]
  · change 9*K/Real.log D≤_
    apply (div_le_iff₀ (zero_lt_one.trans_le hL1)).mpr
    have hh : 1800000*K≤Real.log D := (le_max_right _ _).trans hL
    linarith only [hh]
  · intro u v hu huv hw hv
    exact hGrid D hY0 hu huv hw (hv.trans (by unfold slidingHeight; linarith))

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem suffixRow_length_lt {L : List Id} {z : Row} (hz : z∈suffixRows L) :
    z.2.length<L.length := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    rcases hz with rfl|hz
    · simp
    · exact (ih hz).trans (by simp)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
noncomputable def boundedFloor (H : ℝ) : ℝ :=
  (1/100000)*Real.exp (-(4/5)*H)/(2+H)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem boundedFloor_pos {H : ℝ} (hH : 0≤H) : 0<boundedFloor H := by
  unfold boundedFloor
  positivity

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem profile_ge_boundedFloor (even : Bool) {S H : ℝ}
    (hbase : parentBase even≤S) (hSH : S≤H) :
    boundedFloor H≤stateProfile even S := by
  let i := meshIndex even S
  have hN := meshIndex_le_height even hbase hSH
  have hH : 0≤H := (zero_le_one.trans (base_ge_one even)).trans (hbase.trans hSH)
  have he : boundedFloor H≤(1/100000:ℝ)*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24) := by
    unfold boundedFloor
    have hx : Real.exp (-(4/5:ℝ)*H)≤Real.exp (-(i:ℝ)/30) :=
      Real.exp_le_exp.mpr (by linarith only [hN])
    have hDen : 2+(i:ℝ)/24≤2+H := by linarith only [hN]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)
  cases even
  · exact he.trans (uProfile_positive_floor i)
  · exact he.trans (lProfile_positive_floor i)

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem bounded_actual_profile {r s D₀ : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD₀ : 1<D₀) :
    ∃ C : ℝ, 0<C ∧ ∀ D x : ℝ,1<D → D≤ D₀ → 3≤ x →
      ∀ (even : Bool) (L : List Id),L.Nodup → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤sieveParam D x →
      normalizedLoss D x even L≤recAmp C D*stateProfile even (sieveParam D x) := by
  let Dlog := Real.log D₀
  let H := Dlog/Real.log 3
  let E := highConstant r s*Dlog^5
  let C := E*Dlog^(1/1000:ℝ)/boundedFloor H+1
  have hDlog := Real.log_pos hD₀
  have hH : 0≤H := by
    have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
    exact div_nonneg hDlog.le h3.le
  have hFloor := boundedFloor_pos hH
  have hConst := levelConstant_pos ht hr
  have hE : 0≤E := by unfold E highConstant; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro D x hD hDD hx even L hL hP hNx hbase
  have hx1 : 1<x := by linarith
  have hxD := (param_le_iff hD hx1).mp ((base_ge_one even).trans hbase)
  have hL' := Real.log_pos hD
  have hLle : Real.log D≤ Dlog := Real.log_le_log (zero_lt_one.trans hD) hDD
  have hS : 0≤sieveParam D x := (zero_le_one.trans (base_ge_one even)).trans hbase
  have hSle : sieveParam D x≤H := by
    unfold sieveParam H
    refine (div_le_div_of_nonneg_right hLle (Real.log_nonneg hx1.le)).trans ?_
    exact div_le_div_of_nonneg_left hDlog.le (Real.log_pos (by norm_num : (1:ℝ)<3))
      (Real.log_le_log (by norm_num) hx)
  have hUpper := direct_normalized_exp ht hn hr hx hxD even L hL hP hNx
  have hExp : Real.exp (-(4/3:ℝ)*sieveParam D x)≤1 := Real.exp_le_one_iff.mpr
    (by linarith only [hS])
  have hLoss : normalizedLoss D x even L≤E := by
    exact hUpper.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans
      (by unfold E highConstant; rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL'.le hLle _) (by positivity)))
  have hf := profile_ge_boundedFloor even hbase hSle
  have hPos : 0≤stateProfile even (sieveParam D x) := stateProfile_ge_zero _ _
  have hPower : 0<Dlog^(1/1000:ℝ) := Real.rpow_pos_of_pos hDlog _
  have hRatio : C/Dlog^(1/1000:ℝ)≤recAmp C D := by
    unfold recAmp
    exact (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hL' _)
      (Real.rpow_le_rpow hL'.le hLle (by norm_num))).trans (le_add_of_nonneg_left zero_le_one)
  have he : E≤C/Dlog^(1/1000:ℝ)*boundedFloor H := by
    have hh : E*Dlog^(1/1000:ℝ)/boundedFloor H≤C := le_add_of_nonneg_right zero_le_one
    have hh' := (div_le_iff₀ hFloor).mp hh
    calc
      E ≤ C*boundedFloor H/Dlog^(1/1000:ℝ) := (le_div_iff₀ hPower).mpr hh'
      _ = _ := by ring
  exact hLoss.trans (he.trans (mul_le_mul hRatio hf hFloor.le (zero_le_one.trans (recAmp_ge_one hC.le hD))))

 
set_option maxHeartbeats 1150000 in
set_option maxRecDepth 4500 in
theorem actual_normalized_profile {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ,0<C ∧ ∀ D x : ℝ,1<D → 1<x → ∀ (even : Bool) (L : List Id),
      L.Nodup → L.Pairwise (fun p q=>normI q≤normI p) → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤sieveParam D x →
      normalizedLoss D x even L≤recAmp C D*stateProfile even (sieveParam D x) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (largeConditions_eventual ht hr)
  let D₀ := max 2 X
  have hD₀ : 1<D₀ := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  obtain ⟨C,hC,hSmall⟩ := bounded_actual_profile ht hn hr hD₀
  refine ⟨C,hC,?_⟩
  have main (n : ℕ) : ∀ D x : ℝ,1<D → 1<x → ∀ (even : Bool) (L : List Id),
      L.length=n → L.Nodup → L.Pairwise (fun p q=>normI q≤normI p) → (∀ p∈L,Prime p) →
      (∀ p∈L,normI p≤ x) → parentBase even≤sieveParam D x →
      normalizedLoss D x even L≤recAmp C D*stateProfile even (sieveParam D x) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro D x hD hx even L hn' hL hord hP hNx hBase
      by_cases hx3 : 3≤ x
      · by_cases hSmall' : D≤ D₀
        · exact hSmall D x hD hSmall' hx3 even L hL hP hNx hBase
        · have hCond : LargeConditions r s D := hX D ((le_max_right _ _).trans (le_of_not_ge hSmall'))
          apply actual_large_step ht hn hr even L hL hord hP hNx hx3 hC.le hCond hBase
          intro z hz hv
          obtain ⟨hp,hSub⟩ := suffixRow_mem hz
          have hp' := hP z.1 hp
          have hP3 := HinzTotientCharge.three_le_norm hp'
          obtain ⟨hchild,_,hDchild⟩ := continuation_child_bounds even hD hp' hv
          have hlen := suffixRow_length_lt hz
          rw [hn'] at hlen
          exact ih z.2.length hlen (D/normI z.1) (normI z.1) hDchild (by linarith) (!even) z.2
            rfl (hL.sublist hSub) (hord.sublist hSub) (fun p hp=>hP p (hSub.subset hp))
            (suffixRow_order hord hz) hchild
      · have hEmpty : L=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro p hp
          exact hx3 ((HinzTotientCharge.three_le_norm (hP p hp)).trans (hNx p hp))
        subst L
        simp only [normalizedLoss,totalLoss,firstBreaches,List.map_nil,List.sum_nil,zero_div,mul_zero]
        exact mul_nonneg (zero_le_one.trans (recAmp_ge_one hC.le hD)) (stateProfile_ge_zero _ _)
  exact fun D x hD hx even L => main L.length D x hD hx even L rfl

end GoldbachDot.HinzColemanInduction

end

section
namespace GoldbachDot.HinzColemanActualLevels
open HinzColemanInductionStep Filter
open scoped Topology

 

theorem recAmp_uniform_on_seventh {C ε : ℝ} (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop,∀ D : ℝ, Real.log x/7≤Real.log D →
      recAmp C D≤1+ε := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop (C/ε))
  let A := max 1 T
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (7*A)] with x hx
  intro D hD
  have hD' : A≤Real.log D := (show A≤Real.log x/7 by linarith).trans hD
  have hLog : 0<Real.log D := zero_lt_one.trans_le ((le_max_left _ _).trans hD')
  have he := hT (Real.log D) ((le_max_right _ _).trans hD')
  unfold recAmp
  refine add_le_add le_rfl ?_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hLog _)).mpr
  exact ((div_le_iff₀ hε).mp he).trans_eq (mul_comm _ _)

end GoldbachDot.HinzColemanActualLevels

end

section
namespace GoldbachDot.HinzColemanEdgeMass
open HinzColemanDirectWitness HinzColemanDirectCertificate HinzColemanActualPartition
open HinzColemanTailMoment HinzSieveTailMass HinzSieveDimensionOne HinzRosserMainRecurrence
open GoldenDirectSieve HinzVaughan HinzDivisorMoment GoldenTypeI
open scoped Classical BigOperators

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeParam (x : ℝ) (p : Id) : ℝ :=
  5-10*(Real.log (normI p)/Real.log x)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeIndex (x : ℝ) (p : Id) : ℕ := meshIndex false (edgeParam x p)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeWeight (i : ℕ) : ℝ :=
  1+uReal (i-1)/(1+((i-1:ℕ):ℝ)/24)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
noncomputable def edgeCell (ξ : GZ) (x : ℝ) (i : ℕ) : Finset Id :=
  (lemma2PaperPrimes ξ x).filter (fun p=>edgeIndex x p=i)

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeWeight_nonneg (i : ℕ) : 0≤ edgeWeight i := by
  unfold edgeWeight uReal
  positivity

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_data {x : ℝ} {ξ : GZ} {p : Id} (hp : p∈lemma2PaperPrimes ξ x) :
    Prime p ∧ lemma2PaperZ x< normI p ∧ normI p< x^(1/3:ℝ) :=
  let h := (Finset.mem_filter.mp hp).2
  ⟨h.1,h.2.1,h.2.2.1⟩

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeParam_range {x : ℝ} (hx : 1< x) (p : Id)
    (hp : lemma2PaperZ x< normI p) (hNp : normI p< x^(1/3:ℝ)) :
    (5/3:ℝ)< edgeParam x p ∧ edgeParam x p<4 := by
  have hx0 := zero_lt_one.trans hx
  have hD := Real.log_pos hx
  have hz := Real.rpow_pos_of_pos hx0 (1/10:ℝ)
  have hz' : 0< normI p := hz.trans hp
  have ha := Real.log_lt_log hz hp
  have hb := Real.log_lt_log hz' hNp
  change Real.log (x^(1/10:ℝ))<Real.log (normI p) at ha
  rw [Real.log_rpow hx0] at ha
  rw [Real.log_rpow hx0] at hb
  have hh := ((lt_div_iff₀ hD).mpr (by linarith only [ha]) : (1/10:ℝ)< Real.log (normI p)/Real.log x)
  have hu := ((div_lt_iff₀ hD).mpr (by linarith only [hb]) : Real.log (normI p)/Real.log x<(1/3:ℝ))
  unfold edgeParam
  constructor <;> linarith only [hh,hu]

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeIndex_range {x : ℝ} (hx : 1< x) {ξ : GZ} {p : Id} (hp : p∈lemma2PaperPrimes ξ x) :
    edgeIndex x p∈Finset.Ico 16 72 := by
  obtain ⟨_,hpz,hpx⟩ := edgeCell_data hp
  obtain ⟨ha,hb⟩ := edgeParam_range hx p hpz hpx
  change ⌊24*(edgeParam x p-1)⌋₊∈Finset.Ico 16 72
  have h0 : 0≤24*(edgeParam x p-1) := by linarith
  exact Finset.mem_Ico.mpr ⟨Nat.le_floor (by push_cast; linarith),(Nat.floor_lt h0).mpr (by push_cast; linarith)⟩

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_log_bounds {x : ℝ} (hx : 1< x) {ξ : GZ} {p : Id} {i : ℕ}
    (hp : p∈edgeCell ξ x i) :
    (95-(i:ℝ))/240*Real.log x < Real.log (normI p) ∧
      Real.log (normI p)≤(96-(i:ℝ))/240*Real.log x := by
  obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hpz,hpx⟩ := edgeCell_data hp
  have he := (edgeParam_range hx p hpz hpx).1
  have h0 : 0≤24*(edgeParam x p-1) := by linarith
  have hf : ⌊24*(edgeParam x p-1)⌋₊=i := hi
  obtain ⟨h1,h2⟩ := (Nat.floor_eq_iff h0).mp hf
  unfold edgeParam at h1 h2
  have hL := Real.log_pos hx
  have hL' := div_mul_cancel₀ (Real.log (normI p)) hL.ne'
  have h1' := mul_le_mul_of_nonneg_right h1 hL.le
  have h2' := mul_lt_mul_of_pos_right h2 hL
  constructor <;> nlinarith only [h1',h2',hL']

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem sieveDensityConstant_nonneg_of_roots {r s : ℝ} (ht : r+s=1) (hr : 1< r) :
    0≤ sieveDensityConstant r s := by
  unfold sieveDensityConstant
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc := HinzMertensSecond.mertensC_nonneg ht hr
  exact mul_nonneg h2.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg (by linarith) h2.le)))

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeCell_density_upper {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1< r)
    (hx : 1< x) (hX : 2< lemma2PaperZ x) (ξ : GZ) (i : ℕ) (hi : i∈Finset.Ico 16 72) :
    ∑ p∈edgeCell ξ x i,directDensity p≤1/(95-(i:ℝ))+10*sieveDensityConstant r s/Real.log x := by
  let a := x^((95-(i:ℝ))/240)
  let b := x^((96-(i:ℝ))/240)
  let S := edgeCell ξ x i
  let K := sieveDensityConstant r s
  have hK := sieveDensityConstant_nonneg_of_roots (s:=s) ht hr
  have hx0 := zero_lt_one.trans hx
  have hLog := Real.log_pos hx
  have hi0 : (16:ℝ)≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
  have hi1 : (i:ℝ)≤71 := by exact_mod_cast (show i≤71 by have h := (Finset.mem_Ico.mp hi).2; omega)
  have hab : a≤ b := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have ha : 2< a := hX.trans_le (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  have ha1 : 1< a := by linarith
  have hb1 := ha1.trans_le hab
  have haL : Real.log a=(95-(i:ℝ))/240*Real.log x := Real.log_rpow hx0 _
  have hbL : Real.log b=(96-(i:ℝ))/240*Real.log x := Real.log_rpow hx0 _
  have hP (p) (hp : p∈S) : Prime p := (edgeCell_data (Finset.mem_filter.mp hp).1).1
  have hpN (p) (hp : p∈S) : a< normI p ∧ normI p≤ b := by
    obtain ⟨h1,h2⟩ := edgeCell_log_bounds hx hp
    have hp0 := (by norm_num : (0:ℝ)<3).trans_le (HinzTotientCharge.three_le_norm (hP p hp))
    exact ⟨(Real.log_lt_log_iff (zero_lt_one.trans ha1) hp0).mp (haL.symm ▸ h1),
      (Real.log_le_log_iff hp0 (zero_lt_one.trans hb1)).mp (hbL.symm ▸ h2)⟩
  let L := S.toList
  have hL : L.Nodup := Finset.nodup_toList S
  have hpL (p) (hp : p∈L) : Prime p := hP p (Finset.mem_toList.mp hp)
  have hV := positive_exactMass L hpL
  have ht' := direct_prime_mass_le_neg_log L hpL
  have hTV : (exactMass directDensity L)⁻¹≤ Real.log b/Real.log a*(1+K/Real.log a) := by
    rw [reciprocal_mass_of_list L hL]
    change (∏ p∈S.toList.toFinset, localRatio p)≤_
    rw [Finset.toList_toFinset]
    exact sieve_dimension_ratio_inclusive ht hn hr ha hab S
      (fun p hp=>⟨hP p hp,(hpN p hp).1.le,(hpN p hp).2⟩)
  have hPos := inv_pos.mpr hV
  have hh := Real.log_le_log hPos hTV
  rw [Real.log_inv] at hh
  have hRat : Real.log b/Real.log a = 1+1/(95-(i:ℝ)) := by
    rw [haL,hbL]
    field_simp [hLog.ne',show 95-(i:ℝ)≠0 by linarith]
    ring
  have hp1c : 0<1+1/(95-(i:ℝ)) := by
    have h : 0<95-(i:ℝ) := by linarith
    positivity
  have hp2c : 0<1+K/Real.log a := by positivity [Real.log_pos ha1]
  rw [hRat,Real.log_mul hp1c.ne' hp2c.ne'] at hh
  have h1 := Real.log_le_sub_one_of_pos hp1c
  have h2 := Real.log_le_sub_one_of_pos hp2c
  have hkA : K/Real.log a≤10*K/Real.log x := by
    have hL' : Real.log x/10≤ Real.log a := by rw [haL]; nlinarith only [hi1,hLog]
    exact (div_le_div_of_nonneg_left hK (by positivity) hL').trans_eq (by ring)
  have hs : (∑ p∈S,directDensity p)=(L.map directDensity).sum := by
    rw [←List.sum_toFinset _ hL]
    change _ = ∑ p∈S.toList.toFinset,directDensity p
    rw [Finset.toList_toFinset]
  change (∑ p∈S,directDensity p)≤1/(95-(i:ℝ))+10*K/Real.log x
  rw [hs]
  linarith only [ht',hh,h1,h2,hkA]

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeUpper_cast :
    (edgeUpper:ℝ)=∑ i∈Finset.Ico 16 72,edgeWeight i/(95-(i:ℝ)) := by
  unfold edgeUpper edgeWeight Uq uReal
  push_cast
  rfl

set_option maxHeartbeats 950000 in
set_option maxRecDepth 3500 in
theorem edgeWeighted_grid_sum {r s x : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1< r)
    (hx : 1< x) (hX : 2< lemma2PaperZ x) (ξ : GZ) :
    (∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p))≤
      (edgeUpper:ℝ)+
       (10*sieveDensityConstant r s/Real.log x)*(∑ i∈Finset.Ico 16 72,edgeWeight i) := by
  let A := lemma2PaperPrimes ξ x
  let J := Finset.Ico 16 72
  have hEq :
      (∑ p∈A,directDensity p*edgeWeight (edgeIndex x p))=
        ∑ i∈J,edgeWeight i*(∑ p∈edgeCell ξ x i,directDensity p) := by
    calc
      _ = ∑ p∈A,∑ i∈J,if edgeIndex x p=i then edgeWeight i*directDensity p else 0 := by
        refine Finset.sum_congr rfl fun p hp=>?_
        rw [Finset.sum_ite_eq,ite_eq_left (edgeIndex_range hx hp),mul_comm]
      _ = ∑ i∈J,∑ p∈A,if edgeIndex x p=i then edgeWeight i*directDensity p else 0 :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun i hi=>?_
        rw [edgeCell,Finset.mul_sum,Finset.sum_filter]
  rw [hEq,edgeUpper_cast]
  calc
    _ ≤ ∑ i∈J,edgeWeight i*(1/(95-(i:ℝ))+10*sieveDensityConstant r s/Real.log x) :=
      Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left
        (edgeCell_density_upper ht hn hr hx hX ξ i hi) (edgeWeight_nonneg i))
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring

end GoldbachDot.HinzColemanEdgeMass

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open HinzColemanExactStep HinzColemanRecursionIntegral HinzColemanActualPartition
  HinzColemanInduction HinzColemanInductionStep HinzColemanActualLevels HinzColemanEdgeMass
  HinzColemanDirectCertificate HinzSieveDimensionOne
  HinzRosserPruning HinzRosserMainRecurrence HinzRosserTotalRecurrence HinzSieveTailMass
  HinzVaughan HinzDivisorMoment HinzRosserPrimeBox HinzIdealRosser GoldenTypeI GoldenDirectSieve
  HinzSwitch Filter
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem lemma2_top_norm : normI (⊤:Id)=1 := by
  unfold normI
  rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]

 

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5000 in
theorem actualRosserLossBounds_verified {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) : ActualRosserLossBounds := by
  intro ε hε
  obtain ⟨C,hC,hProfile⟩ := actual_normalized_profile ht hn hr
  let B := 10*sieveDensityConstant r s*(∑ i∈Finset.Ico 16 72,edgeWeight i)
  let δ := ε/(1+ε)
  have hε1 : 0<1+ε := by linarith
  have hδ : 0<δ := div_pos hε hε1
  have hδe : (1+ε)*δ=ε := by unfold δ; field_simp
  have hB : 0≤B := by
    unfold B
    exact mul_nonneg (mul_nonneg (by norm_num) (sieveDensityConstant_nonneg_of_roots ht hr))
      (Finset.sum_nonneg fun i _=>edgeWeight_nonneg i)
  have hsmall : ∀ᶠ x : ℝ in atTop, B/Real.log x≤δ := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (B/δ),eventually_gt_atTop (1:ℝ)] with x hx hx1
    apply (div_le_iff₀ (Real.log_pos hx1)).mpr
    exact ((div_le_iff₀ hδ).mp hx).trans_eq (mul_comm _ _)
  have hz2 : ∀ᶠ x : ℝ in atTop, 2<lemma2PaperZ x :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_gt_atTop 2)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (paper_cutoff_normalized_two_sided.and
    ((recAmp_uniform_on_seventh hC.le hε).and (hsmall.and hz2)))
  refine ⟨max 2 Y,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro x hx ξ hξ hN zL V
  obtain ⟨⟨hx1,hCut⟩,hAmp,hGrid,hz⟩ := hY x ((le_max_right _ _).trans hx)
  let z := lemma2PaperZ x
  let L := rosserPrimes ξ z
  let V := exactMass directDensity L
  have hz1 : 1<z := (by norm_num : (1:ℝ)<2).trans hz
  have hz0 : 0≤z := (zero_lt_one.trans hz1).le
  have hLP (p : Id) (hp : p∈L) : Prime p ∧ normI p≤z := by
    have h := (mem_lemma2SmallPrimes hz0).1 (Finset.mem_filter.mp (mem_rosserPrimes.mp hp)).1
    exact ⟨h.1,h.2.le⟩
  have hLnd := rosser_nodup ξ z
  have hOrd := rosserPrimes_order ξ z
  have hProps (D : ℝ) (even : Bool) (hD : 1<D) (hDL : Real.log x/7≤Real.log D)
      (hs : parentBase even≤sieveParam D z) :
      normalizedLoss D z even L≤(1+ε)*stateProfile even (sieveParam D z) :=
    (hProfile D z hD hz1 even L hLnd hOrd (fun p hp=>(hLP p hp).1)
      (fun p hp=>(hLP p hp).2) hs).trans
        (mul_le_mul_of_nonneg_right (hAmp D hDL) (stateProfile_ge_zero even (sieveParam D z)))
  constructor
  · let D := lemma2Cutoff x 147 (⊤:Id)
    have htopx : normI (⊤:Id)≤x^(1/3:ℝ) := by
      rw [lemma2_top_norm]
      exact Real.one_le_rpow hx1.le (by norm_num)
    obtain ⟨_,hzD,hDL,hLower,hUpper⟩ := hCut (⊤:Id) lemma2_top_norm.ge htopx
    simp only [lemma2_top_norm,Real.log_one,zero_div,mul_zero,sub_zero] at hLower hUpper
    have hs : 5-1/24≤sieveParam D z ∧ sieveParam D z≤5 := ⟨hLower,hUpper⟩
    have hb : parentBase true≤sieveParam D z := by
      change (2:ℝ)≤sieveParam D z
      linarith only [hs.1]
    have hq := hProps D true (hz1.trans_le hzD) hDL hb
    exact root_loss_from_actual_profile hε.le ξ hs hq
  · have hrow (p : Id) (hp : p∈lemma2PaperPrimes ξ x) :
        1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/V ≤
          (1+ε)*edgeWeight (edgeIndex x p) := by
      obtain ⟨hpP,hpz,hpx⟩ := edgeCell_data hp
      let D := lemma2Cutoff x 147 p
      let v := edgeParam x p
      obtain ⟨hv,hv'⟩ := edgeParam_range hx1 p hpz hpx
      obtain ⟨_,hzD,hDL,hLower,hUpper⟩ :=
        hCut p (HinzDivisorEnergy.normI_ge_one hpP.ne_zero) hpx.le
      have hs1 : v-1/24≤sieveParam D z := hLower
      have hs2 : sieveParam D z≤v := hUpper
      have hb : parentBase false≤sieveParam D z := by
        change (1:ℝ)≤sieveParam D z
        linarith only [hv,hs1]
      have hq := hProps D false (hz1.trans_le hzD) hDL hb
      have hh := bound_each_edge_loss hε.le ξ p ⟨hv,hv',hs1,hs2⟩ hq
      exact hh
    have hWeights : (∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p))≤
        (edgeUpper:ℝ)+δ := by
      have h := edgeWeighted_grid_sum ht hn hr hx1 hz ξ
      have heq : (10*sieveDensityConstant r s/Real.log x)*(∑ i∈Finset.Ico 16 72,edgeWeight i) =
          B/Real.log x := by unfold B; ring
      rw [heq] at h
      exact h.trans (by linarith only [hGrid])
    change (∑ p∈lemma2PaperPrimes ξ x,directDensity p*
      (1+totalLoss directDensity (normStop idealSize (lemma2Cutoff x 147 p)) false 1 L/V))≤_
    calc
      _ ≤ ∑ p∈lemma2PaperPrimes ξ x,directDensity p*((1+ε)*edgeWeight (edgeIndex x p)) := by
        refine Finset.sum_le_sum (fun p hp=>?_ )
        apply mul_le_mul_of_nonneg_left (hrow p hp)
        unfold directDensity
        have hN := HinzTotientCharge.three_le_norm (edgeCell_data hp).1
        exact inv_nonneg.mpr (by linarith)
      _ = (1+ε)*(∑ p∈lemma2PaperPrimes ξ x,directDensity p*edgeWeight (edgeIndex x p)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _=>by ring)
      _ ≤ (1+ε)*((edgeUpper:ℝ)+δ) := mul_le_mul_of_nonneg_left hWeights hε1.le
      _ = _ := by rw [mul_add,hδe]

end
end GoldbachDot.HinzWeightedFinalBridge

end

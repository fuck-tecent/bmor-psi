import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part090
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part089
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part083
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part088

section
namespace GoldbachDot.HinzColemanTailAbsorption
open HinzColemanProfile HinzColemanProfileFloor

set_option maxHeartbeats 380000 in
theorem exponential_tail_floor {H C ε : ℝ} (hH : 1≤H) (hC : 0≤C) (hε : 0<ε)
    (hK : 150*C≤ε*(1/100000)*H)
    (i : ℕ) (hi : (i:ℝ)≤24*H) :
    C*Real.exp (-H)≤ε*lProfile i ∧
    C*Real.exp (-H)≤ε*uProfile i := by
  have hH0 := zero_lt_one.trans_le hH
  let δ : ℝ := 1/100000
  have hδ : 0<δ := by norm_num [δ]
  have hExp : H^2/50≤Real.exp (H/5) := by
    have h := Real.pow_div_factorial_le_exp (H/5) (by positivity) 2
    norm_num at h
    nlinarith only [h]
  have hMaj : C*(2+H)≤ε*δ*Real.exp (H/5) := by
    calc
      _ ≤ C*(3*H) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ ε*δ*(H^2/50) := by
        have he := mul_le_mul_of_nonneg_right hK (by positivity : 0≤H/50)
        dsimp only [δ] at *
        nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp (by positivity)
  have he : C*Real.exp (-H)≤ε*δ*Real.exp (-(4/5)*H)/(2+H) := by
    rw [show -H= -(4/5)*H-H/5 by ring,Real.exp_sub,←mul_div_assoc]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hMaj (Real.exp_nonneg (-(4/5)*H))
    linarith only [h]
  have hf : C*Real.exp (-H)≤ε*(δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24)) := by
    refine he.trans ?_
    change ε*δ*Real.exp (-(4/5:ℝ)*H)/(2+H)≤_
    have hX : Real.exp (-(4/5:ℝ)*H)≤Real.exp (-(i:ℝ)/30) :=
      Real.exp_le_exp.mpr (by linarith only [hi])
    have hDen : 2+(i:ℝ)/24≤2+H := by linarith only [hi]
    have hD : 0<2+(i:ℝ)/24 := by positivity
    have hN : 0≤ε*δ*Real.exp (-(i:ℝ)/30) := by positivity
    calc
      _ ≤ (ε*δ)*Real.exp (-(i:ℝ)/30)/(2+H) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity)) (by positivity)
      _ ≤ ε*δ*Real.exp (-(i:ℝ)/30)/(2+(i:ℝ)/24) := div_le_div_of_nonneg_left hN hD hDen
      _ = _ := by ring
  exact ⟨hf.trans (mul_le_mul_of_nonneg_left (lProfile_positive_floor i) hε.le),
         hf.trans (mul_le_mul_of_nonneg_left (uProfile_positive_floor i) hε.le)⟩

end GoldbachDot.HinzColemanTailAbsorption

end

section
namespace GoldbachDot.HinzColemanActualPartition
open HinzColemanExactStep HinzColemanGridGeometry HinzColemanRecursionIntegral HinzColemanPrimeMeasure
open HinzRosserPruning HinzRosserUpperBase HinzSieveTailMass HinzRosserMainRecurrence
open HinzRosserTotalRecurrence HinzSieveFactorialMass HinzIdealRosser
open HinzVaughan HinzDivisorMoment HinzSwitch
open scoped Classical BigOperators

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
abbrev Row := Id×List Id

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def rowSum (L : List Id) (f : Row→ℝ) : ℝ :=
  ((suffixRows L).map f).sum

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_add (L : List Id) (f g : Row→ℝ) :
    rowSum L (fun z=>f z+g z)=rowSum L f+rowSum L g :=
  List.sum_map_add

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_smul (L : List Id) (f : Row→ℝ) (c : ℝ) :
    rowSum L (fun z=>c*f z)=c*rowSum L f :=
  List.sum_map_mul_left _ _ _

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_congr (L : List Id) {f g : Row→ℝ}
    (h : ∀ z∈suffixRows L,f z=g z) :
    rowSum L f=rowSum L g :=
  congrArg List.sum (List.map_congr_left h)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem rowSum_mono (L : List Id) {f g : Row→ℝ}
    (h : ∀ z∈suffixRows L,f z≤g z) :
    rowSum L f≤rowSum L g := by
  have hh (A : List Row) (hA : ∀ z∈A,f z≤g z) : (A.map f).sum≤(A.map g).sum := by
    induction A with
    | nil => simp
    | cons p A ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (hA p List.mem_cons_self) (ih (fun z hz=>hA z (List.mem_cons_of_mem _ hz)))
  exact hh (suffixRows L) h

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem positive_rowMeasure (L : List Id) (hP : ∀ p∈L,Prime p)
    {z : Row} (hz : z∈suffixRows L) : 0≤suffixMeasure L z := by
  obtain ⟨hp,ht⟩ := suffixRow_mem hz
  have hN := HinzTotientCharge.three_le_norm (hP z.1 hp)
  have hPos := positive_exactMass z.2 (fun p hp=>hP p (ht.subset hp))
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith : 0≤normI z.1-1)) hPos.le)
    (positive_exactMass L hP).le

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem row_measure_sum (L : List Id) :
    rowSum L (suffixMeasure L)=(1-exactMass directDensity L)/exactMass directDensity L := by
  let V := exactMass directDensity L
  have he (A : List Id) : ((suffixRows A).map (fun z=>directDensity z.1*exactMass directDensity z.2)).sum =
      primeTailMass directDensity A := by
    induction A with
    | nil => rfl
    | cons p A ih => simp only [suffixRows,List.map_cons,List.sum_cons,ih,primeTailMass]
  have hf (A : List Id) :
      ((suffixRows A).map (fun z=>(directDensity z.1*exactMass directDensity z.2)/V)).sum =
      (((suffixRows A).map (fun z=>directDensity z.1*exactMass directDensity z.2)).sum)/V := by
    induction A with
    | nil => simp [suffixRows]
    | cons p A ih => simp only [suffixRows,List.map_cons,List.sum_cons,ih,add_div]
  change ((suffixRows L).map (fun z=>directDensity z.1*exactMass directDensity z.2/V)).sum = (1-V)/V
  rw [hf,he,primeTailMass_telescope]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def parentBase (even : Bool) : ℝ := if even then 2 else 1
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def cellBase (even : Bool) : ℝ := if even then 2 else 3
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def cellNode (even : Bool) (j : ℕ) : ℝ := cellBase even+(j:ℝ)/24
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def meshIndex (even : Bool) (s : ℝ) : ℕ := ⌊24*(s-parentBase even)⌋₊
set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def childCell (even : Bool) (s : ℝ) : ℕ := ⌊24*(s-cellBase even)⌋₊

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem childBase_succ (even : Bool) : cellBase even=parentBase (!even)+1 := by
  cases even <;> norm_num [cellBase,parentBase]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem child_index_exact (even : Bool) {D p : ℝ} (hD : 0<D) (hp : 1<p) :
    meshIndex (!even) (sieveParam (D/p) p) = childCell even (sieveParam D p) := by
  rw [←sieveParam_child hD hp,meshIndex,childCell,childBase_succ]
  congr 2
  ring

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem stop_iff (D : ℝ) (p : Id) (hD : 1<D) (hp : Prime p) :
    normStop idealSize D p p=true ↔ sieveParam D (normI p)<3 := by
  have hp1 : 1<normI p := (by norm_num : (1:ℝ)<3).trans_le (HinzTotientCharge.three_le_norm hp)
  have hN0 := zero_lt_one.trans hp1
  have hD0 := zero_lt_one.trans hD
  have hNp := Real.log_pos hp1
  simp only [normStop,decide_eq_true_eq]
  change D<normI p*(normI p)^2 ↔ Real.log D/Real.log (normI p)<3
  rw [div_lt_iff₀ hNp,show normI p*(normI p)^2=(normI p)^3 by ring]
  have hh : Real.log ((normI p)^3)=3*Real.log (normI p) := by rw [Real.log_pow]; norm_num
  rw [←hh]
  exact (Real.log_lt_log_iff hD0 (pow_pos hN0 _)).symm

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem continuation_of_domain (even : Bool) {D : ℝ} (hD : 1<D) {p : Id} (hp : Prime p)
    (hv : cellBase even≤sieveParam D (normI p)) :
    (even || !(normStop idealSize D p p))=true := by
  cases even
  · have hh : ¬normStop idealSize D p p=true := fun h=>
      (not_lt_of_ge hv) ((stop_iff D p hD hp).mp h)
    cases he : normStop idealSize D p p <;> simp_all
  · rfl

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem continuation_child_bounds (even : Bool) {D : ℝ} (hD : 1<D) {p : Id} (hp : Prime p)
    (hv : cellBase even≤sieveParam D (normI p)) :
    parentBase (!even)≤sieveParam (D/normI p) (normI p) ∧
      Real.log D/2≤Real.log (D/normI p) ∧ 1<D/normI p := by
  have hp1 : 1<normI p := (by norm_num : (1:ℝ)<3).trans_le (HinzTotientCharge.three_le_norm hp)
  have h := child_level_bounds hD hp1 (show 1<cellBase even by cases even <;> norm_num [cellBase]) hv
  refine ⟨?_,?_,h.2.2⟩
  · have hh := h.1
    cases even <;> norm_num [cellBase,parentBase] at hh ⊢ <;> linarith
  · refine le_trans ?_ h.2.1
    have hlog := Real.log_nonneg hD.le
    cases even <;> norm_num [cellBase] <;> linarith

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem row_early_mass (L : List Id) (y : ℝ) :
    ((suffixRows L).map (fun z=>if y<normI z.1 then
      directDensity z.1*exactMass directDensity z.2 else 0)).sum =
      upperMass idealNatNorm directDensity y L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [suffixRows,List.map_cons,List.sum_cons,upperMass,ih]
    rfl

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
noncomputable def stopPart (D x : ℝ) (even : Bool) (L : List Id) : ℝ :=
  if even then 0 else
    sieveParam D x*(lossAtLength directDensity (normStop idealSize D) false 1 L 1/
      exactMass directDensity L)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem upper_stop_is_rowSum (D x : ℝ) (hD : 1<D) (L : List Id) (hP : ∀ p∈L,Prime p) :
    stopPart D x false L =
      sieveParam D x*rowSum L (fun z=>if sieveParam D (normI z.1)<3 then suffixMeasure L z else 0) := by
  let Y := D^(1/3:ℝ)
  have hD0 := zero_lt_one.trans hD
  have hY : 1<Y := Real.one_lt_rpow hD (by norm_num)
  have h3 : Y^3=D := by
    unfold Y
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have he (z : Row) (hz : z∈suffixRows L) :
      (sieveParam D (normI z.1)<3) ↔ Y<normI z.1 := by
    rw [←stop_iff D z.1 hD (hP z.1 (suffixRow_mem hz).1),normStop,decide_eq_true_eq]
    change D<normI z.1*(normI z.1)^2 ↔ Y<normI z.1
    rw [←h3,show normI z.1*(normI z.1)^2=(normI z.1)^3 by ring]
    exact pow_lt_pow_iff_left₀ (zero_lt_one.trans hY).le (Nat.cast_nonneg _) (by decide)
  have hh (A : List Id) :
      ((suffixRows A).map (fun z=>if Y<normI z.1 then suffixMeasure L z else 0)).sum =
        upperMass idealNatNorm directDensity Y A/exactMass directDensity L := by
    induction A with
    | nil => simp [suffixRows,upperMass]
    | cons p A ih =>
      simp only [suffixRows,List.map_cons,List.sum_cons,upperMass,ih,add_div]
      change (if Y<normI p then suffixMeasure L (p,A) else 0)+_ =
        (if Y<normI p then directDensity p*exactMass directDensity A else 0)/_+_
      by_cases hp : Y<normI p <;> simp [hp,suffixMeasure]
  unfold stopPart
  dsimp
  rw [←h3,upper_one_loss_eq_upperMass _ _ (by linarith)]
  congr 1
  refine (hh L).symm.trans ?_
  apply rowSum_congr
  intro z hz
  rw [h3]
  by_cases hs : Y<normI z.1
  · simp [hs,(he z hz).mpr hs]
  · have hn : ¬sieveParam D (normI z.1)<3 := fun h=>hs ((he z hz).mp h)
    simp [hs,hn]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3500 in
theorem normalizedLoss_continue_split (D x : ℝ) (even : Bool) (hD : 1<D)
    (L : List Id) (hP : ∀ p∈L,Prime p)
    (hbase : parentBase even≤sieveParam D x)
    (hNx : ∀ p∈L,normI p≤x) :
    normalizedLoss D x even L =
      stopPart D x even L +
        sieveParam D x*rowSum L (fun z=>
          if cellBase even≤sieveParam D (normI z.1) then
            suffixMeasure L z*childNormalized D even z.1 z.2 else 0) := by
  rw [normalizedLoss_exact_step D x even L hP]
  change rowSum L _ = _
  rw [←rowSum_smul]
  cases even
  · rw [upper_stop_is_rowSum D x hD L hP,←rowSum_smul,←rowSum_add]
    apply rowSum_congr
    intro z hz
    by_cases he : sieveParam D (normI z.1)<3
    · have hb := (stop_iff D z.1 hD (hP z.1 (suffixRow_mem hz).1)).mpr he
      rw [childNormalized_breach D z.1 z.2 (fun p hp=>hP p ((suffixRow_mem hz).2.subset hp)) hb]
      simp [he,cellBase,not_le_of_gt he]
    · simp [he,cellBase,le_of_not_gt he,mul_assoc]
  · simp only [stopPart,ite_true,zero_add]
    apply rowSum_congr
    intro z hz
    have hN := HinzTotientCharge.three_le_norm (hP z.1 (suffixRow_mem hz).1)
    have hb : 2≤sieveParam D x := hbase
    have hg := hb.trans (sieveParam_antitone hD (by linarith : 1<normI z.1)
      (hNx z.1 (suffixRow_mem hz).1))
    simp [cellBase,hg,mul_assoc]

end GoldbachDot.HinzColemanActualPartition

end

section
namespace GoldbachDot.HinzColemanActualCells
open HinzColemanActualPartition HinzColemanExactStep HinzColemanGridGeometry
open HinzColemanRecursionIntegral HinzColemanCell HinzSieveDimensionOne HinzColemanInductionSlack
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem childCell_start (even : Bool) (s : ℝ) :
    childCell even s = if even then meshIndex even s else meshIndex even s-48 := by
  cases even
  · change ⌊24*(s-3)⌋₊=⌊24*(s-1)⌋₊-48
    rw [show (24:ℝ)*(s-3)=24*(s-1)-(48:ℕ) by norm_num; ring]
    exact Nat.floor_sub_natCast _ _
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem childCell_iff (even : Bool) {v : ℝ} (hv : cellBase even≤v) (j : ℕ) :
    childCell even v=j ↔ cellNode even j≤v ∧ v<cellNode even (j+1) := by
  unfold childCell cellNode
  rw [Nat.floor_eq_iff (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem cellNode_pos (even : Bool) (j : ℕ) : 0<cellNode even j := by
  cases even <;> simp [cellNode,cellBase] <;> positivity

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem cellNode_succ (even : Bool) (j : ℕ) : cellNode even (j+1)=cellNode even j+1/24 := by
  unfold cellNode
  push_cast
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem sieveParam_anti_strict {D y x : ℝ} (hD : 1<D) (hy : 1<y) (hyx : y<x) :
    sieveParam D x<sieveParam D y := by
  unfold sieveParam
  exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos hy)
    (Real.log_lt_log (zero_lt_one.trans hy) hyx)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem reciprocal_norm_cell_iff {D u v p : ℝ} (hD : 1<D) (hu : 0<u) (huv : u<v)
    (hp : 1<p) :
    (D^(v⁻¹)<p ∧ p≤D^(u⁻¹)) ↔ (u≤sieveParam D p ∧ sieveParam D p<v) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact reciprocal_norm_cell hD hu huv ha hb
  · rintro ⟨ha,hb⟩
    have hv := hu.trans huv
    have ha1 : 1<D^(v⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hv)
    have hb1 : 1<D^(u⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hu)
    refine ⟨lt_of_not_ge ?_,le_of_not_gt ?_⟩
    · intro hpa
      exact (not_lt_of_ge ((sieveParam_power_exact hD hv).symm.trans_le
        (sieveParam_antitone hD hp hpa))) hb
    · intro hbp
      exact (not_lt_of_ge ha) ((sieveParam_anti_strict hD hb1 hbp).trans_eq
        (sieveParam_power_exact hD hu))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem normCell_iff_index {D : ℝ} (hD : 1<D) (even : Bool) (j : ℕ) {p : ℝ} (hp : 1<p) :
    (D^((cellNode even (j+1))⁻¹)<p ∧ p≤D^((cellNode even j)⁻¹)) ↔
      (cellBase even≤sieveParam D p ∧ childCell even (sieveParam D p)=j) := by
  have hx := cellNode_pos even j
  have hy : cellNode even j<cellNode even (j+1) := by rw [cellNode_succ]; linarith
  rw [reciprocal_norm_cell_iff hD hx hy hp]
  constructor
  · intro ⟨h1,h2⟩
    have h0 : cellBase even≤sieveParam D p := (show cellBase even≤cellNode even j by
      unfold cellNode; linarith [Nat.cast_nonneg (α:=ℝ) j]).trans h1
    exact ⟨h0,(childCell_iff even h0 j).mpr ⟨h1,h2⟩⟩
  · rintro ⟨h0,hj⟩
    exact (childCell_iff even h0 j).mp hj

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
noncomputable def scaledCellRows (D x : ℝ) (even : Bool) (j : ℕ) (L : List Id) (F : Row→ℝ) : ℝ :=
  sieveParam D x*rowSum L (fun z=>
    if cellBase even≤sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j
    then suffixMeasure L z*F z else 0)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
noncomputable def scaledFarRows (D x : ℝ) (even : Bool) (N : ℕ) (L : List Id) (F : Row→ℝ) : ℝ :=
  sieveParam D x*rowSum L (fun z=>
    if cellBase even≤sieveParam D (normI z.1) ∧ N≤childCell even (sieveParam D (normI z.1))
    then suffixMeasure L z*F z else 0)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem rowSum_finset {α : Type*} (L : List Id) (A : Finset α) (F : α→Row→ℝ) :
    rowSum L (fun z=>∑ i∈A,F i z)=∑ i∈A,rowSum L (F i) := by
  induction A using Finset.induction_on with
  | empty => simp [rowSum]
  | insert j A hj ih =>
    simp only [Finset.sum_insert hj,rowSum_add,ih]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem normalizedLoss_grid_decomp (D x : ℝ) (even : Bool) (hD : 1<D)
    (L : List Id) (hP : ∀ p∈L,Prime p) (hbase : parentBase even≤sieveParam D x)
    (hNx : ∀ p∈L,normI p≤x) (N : ℕ) :
    let i := childCell even (sieveParam D x)
    let F := fun z : Row=>childNormalized D even z.1 z.2
    normalizedLoss D x even L =
      stopPart D x even L+(∑ j∈Finset.Ico i N,scaledCellRows D x even j L F)+
        scaledFarRows D x even N L F := by
  let i := childCell even (sieveParam D x)
  let F := fun z : Row=>childNormalized D even z.1 z.2
  let C (j : ℕ) (z : Row) :=
    if cellBase even≤sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j
    then suffixMeasure L z*F z else 0
  let T (z : Row) :=
    if cellBase even≤sieveParam D (normI z.1) ∧ N≤childCell even (sieveParam D (normI z.1))
    then suffixMeasure L z*F z else 0
  change normalizedLoss D x even L = stopPart D x even L+
    (∑ j∈Finset.Ico i N,sieveParam D x*rowSum L (C j))+sieveParam D x*rowSum L T
  rw [normalizedLoss_continue_split D x even hD L hP hbase hNx,←Finset.mul_sum,←rowSum_finset,
    (add_assoc),←mul_add,←rowSum_add]
  congr 2
  refine rowSum_congr L fun z hz=>?_
  have hn := HinzTotientCharge.three_le_norm (hP z.1 (suffixRow_mem hz).1)
  have hm := sieveParam_antitone hD (by linarith : 1<normI z.1) (hNx z.1 (suffixRow_mem hz).1)
  have hj : i≤childCell even (sieveParam D (normI z.1)) := by
    unfold i childCell
    apply Nat.floor_mono
    linarith
  dsimp only [C,T,F]
  by_cases ha : cellBase even≤sieveParam D (normI z.1)
  · simp only [ha,true_and,ite_eq_left]
    rw [Finset.sum_ite_eq]
    by_cases ht : N≤childCell even (sieveParam D (normI z.1))
    · simp [ht,Finset.mem_Ico,hj,not_lt_of_ge ht]
    · simp [ht,Finset.mem_Ico,hj,lt_of_not_ge ht]
  · simp [ha]

 

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3500 in
theorem scaledCellRows_bound {r s D x E M : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (even : Bool) (j : ℕ) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=>normI q≤normI p)) (hP : ∀ p∈L,Prime p)
    (hNx : ∀ p∈L,normI p≤x) (hD : 1<D) (hx : 1<x)
    (hY : 2<D^((cellNode even (j+1))⁻¹)) (hM : 0≤M)
    (hcell : ∀ {u v : ℝ},1≤u → u≤v → v-u≤1/24 → v≤cellNode even (j+1) →
      (1+sieveDensityConstant r s*u/Real.log D)*
         (v-u+sieveDensityConstant r s*v^2/Real.log D)≤E)
    (hE : 0≤E) (F : Row→ℝ)
    (hF : ∀ z∈suffixRows L,cellBase even≤sieveParam D (normI z.1) →
          childCell even (sieveParam D (normI z.1))=j → F z≤M) :
    scaledCellRows D x even j L F≤M*E := by
  let a := D^((cellNode even (j+1))⁻¹)
  let b := min x (D^((cellNode even j)⁻¹))
  have hNx' (z : Row) (hz : z∈suffixRows L) : 1<normI z.1 :=
    (by norm_num : (1:ℝ)<3).trans_le (HinzTotientCharge.three_le_norm (hP z.1 (suffixRow_mem hz).1))
  have he (z : Row) (hz : z∈suffixRows L) :
      (cellBase even≤sieveParam D (normI z.1) ∧ childCell even (sieveParam D (normI z.1))=j) ↔
      (a<normI z.1 ∧ normI z.1≤b) := by
    rw [←normCell_iff_index hD even j (hNx' z hz)]
    simp only [a,b,le_min_iff]
    exact ⟨fun h=>⟨h.1,hNx z.1 (suffixRow_mem hz).1,h.2⟩,fun h=>⟨h.1,h.2.2⟩⟩
  unfold scaledCellRows
  have eSum :
      rowSum L (fun z=>if cellBase even≤sieveParam D (normI z.1) ∧
         childCell even (sieveParam D (normI z.1))=j then suffixMeasure L z*F z else 0) =
      rowSum L (fun z=>if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z*F z else 0) := by
    apply rowSum_congr
    intro z hz
    simp only [he z hz]
  rw [eSum]
  by_cases hab : a≤b
  · have hb1 : 1<b := (by linarith : 1<a).trans_le hab
    have huv := sieveParam_antitone hD (by linarith : 1<a) hab
    have hbU : cellNode even j≤sieveParam D b :=
      (sieveParam_power_exact hD (cellNode_pos even j)).symm.trans_le
        (sieveParam_antitone hD hb1 (min_le_right _ _))
    have haU : sieveParam D a=cellNode even (j+1) :=
      sieveParam_power_exact hD (cellNode_pos even (j+1))
    have hu1 : 1≤sieveParam D b := by
      have hn' : 1≤cellNode even j := by cases even <;> simp [cellNode,cellBase] <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
      exact hn'.trans hbU
    have hW : sieveParam D a-sieveParam D b≤1/24 := by rw [haU,cellNode_succ]; linarith
    exact (actual_child_cell_bound ht hn hr L hL hord hP hNx hY hab (min_le_left _ _) hD hM F
      (fun z hz ha hb=>let h := (he z hz).mpr ⟨ha,hb⟩; hF z hz h.1 h.2)).trans
      (mul_le_mul_of_nonneg_left (hcell hu1 huv hW haU.le) hM)
  · have hz : rowSum L (fun z=>if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z*F z else 0)=0 := by
      calc
        _ = rowSum L (fun _=>0) := rowSum_congr L (fun z _=>ite_eq_right (fun h=>hab (h.1.le.trans h.2)))
        _ = _ := by simp [rowSum]
    rw [hz,mul_zero]
    exact mul_nonneg hM hE

end GoldbachDot.HinzColemanActualCells

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open Filter GoldenTypeI GoldenDirectSieve HinzVaughan HinzDivisorMoment
open scoped Topology

theorem paper_cutoff_normalized_uniform :
    ∀ᶠ x : ℝ in atTop, 1<x ∧ ∀ q : Id,1≤normI q → normI q≤x^(1/3:ℝ) →
      5-10*(Real.log (normI q)/Real.log x)-1/24 ≤
        Real.log (lemma2Cutoff x 147 q)/Real.log (lemma2PaperZ x) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((141120:ℝ)^2))] with x hx hLog
  refine ⟨hx,?_⟩
  intro q hq hqx
  let L := Real.log x
  let P := normI q
  let t := Real.sqrt x/P
  have hx0 := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hP := zero_lt_one.trans_le hq
  have ht := div_pos (Real.sqrt_pos.mpr hx0) hP
  have hs : Real.log (Real.sqrt x)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    unfold L
    ring
  have htLog : Real.log t=L/2-Real.log P := by
    unfold t
    rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' hP.ne',hs]
  have hPlog : Real.log P≤L/3 := by
    have hh := Real.log_le_log hP hqx
    rw [Real.log_rpow hx0] at hh
    unfold L
    linarith
  have htl : 0<Real.log t := by rw [htLog]; linarith [hPlog,hL]
  have htlU : Real.log t≤L := by rw [htLog]; linarith [Real.log_nonneg hq,hL]
  have hloglog := Real.log_le_log htl htlU
  rw [htLog] at hloglog
  have hLog' : 294*Real.log L≤L/240 := by
    have hsqrt : (141120:ℝ)≤Real.sqrt L := Real.le_sqrt_of_sq_le hLog
    have hlog2 : Real.log L≤2*Real.sqrt L := by
      have hh := Real.log_le_rpow_div hL.le (by norm_num : (0:ℝ)<1/2)
      rw [←Real.sqrt_eq_rpow] at hh
      linarith
    have hh := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg L)
    nlinarith only [hlog2,hh,Real.sq_sqrt hL.le]
  have hCut : t*(Real.log t)^(-(2*(147:ℝ)))≤lemma2Cutoff x 147 q := le_max_right _ _
  have hCt : 0<t*(Real.log t)^(-(2*(147:ℝ))) := mul_pos ht (Real.rpow_pos_of_pos htl _)
  have hh := Real.log_le_log hCt hCut
  rw [Real.log_mul ht.ne' (Real.rpow_pos_of_pos htl _).ne',Real.log_rpow htl,htLog] at hh
  have hlogM : L/2-Real.log P-L/240≤Real.log (lemma2Cutoff x 147 q) := by
    nlinarith only [hh,hloglog,hLog']
  have hZ : Real.log (lemma2PaperZ x)=L/10 := by unfold lemma2PaperZ L; rw [Real.log_rpow hx0]; ring
  rw [hZ]
  apply (le_div_iff₀ (by positivity : 0<L/10)).mpr
  have he : (5-10*(Real.log P/L)-1/24)*(L/10)=L/2-Real.log P-L/240 := by
    field_simp [show L≠0 from hL.ne'] <;> ring
  change (5-10*(Real.log P/L)-1/24)*(L/10)≤_
  rwa [he]

theorem paper_cutoff_normalized_two_sided :
    ∀ᶠ x : ℝ in atTop, 1<x ∧ ∀ q : Id,1≤normI q → normI q≤x^(1/3:ℝ) →
      let z := lemma2PaperZ x
      let D := lemma2Cutoff x 147 q
      let S := 5-10*(Real.log (normI q)/Real.log x)
      1<z ∧ z≤D ∧ Real.log x/7≤Real.log D ∧
        S-1/24≤Real.log D/Real.log z ∧ Real.log D/Real.log z≤S := by
  filter_upwards [paper_cutoff_normalized_uniform,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (6:ℝ))] with x ⟨hx,hLow⟩ hLog
  refine ⟨hx,?_⟩
  intro q hq hqx
  let L := Real.log x
  let P := normI q
  let z := lemma2PaperZ x
  let D := lemma2Cutoff x 147 q
  let S := 5-10*(Real.log P/L)
  let t := Real.sqrt x/P
  have hx0 := zero_lt_one.trans hx
  have hP := zero_lt_one.trans_le hq
  have hL : 0<L := Real.log_pos hx
  have ht := div_pos (Real.sqrt_pos.mpr hx0) hP
  have hs : Real.log (Real.sqrt x)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx0]
    unfold L
    ring
  have htLog : Real.log t=L/2-Real.log P := by unfold t; rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' hP.ne',hs]
  have hPlog : Real.log P≤L/3 := by
    have hh := Real.log_le_log hP hqx
    rw [Real.log_rpow hx0] at hh
    unfold L
    linarith
  have htl : 1≤Real.log t := by rw [htLog]; linarith
  have ht1 : 1≤t := (Real.log_le_log_iff zero_lt_one ht).mp (by simp; linarith)
  have hD : D≤t := by
    unfold D lemma2Cutoff
    exact max_le ht1 (mul_le_of_le_one_right ht.le
      (Real.rpow_le_one_of_one_le_of_nonpos htl (by norm_num)))
  have hDpos : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  have hdU := Real.log_le_log hDpos hD
  rw [htLog] at hdU
  have hZ : Real.log z=L/10 := by unfold z lemma2PaperZ L; rw [Real.log_rpow hx0]; ring
  have hz1 : 1<z := Real.one_lt_rpow hx (by norm_num)
  have hzL : 0<Real.log z := Real.log_pos hz1
  have hu : Real.log D/Real.log z≤S := by
    rw [hZ]
    apply (div_le_iff₀ (by positivity : 0<L/10)).mpr
    have he : S*(L/10)=L/2-Real.log P := by unfold S; field_simp [hL.ne'] <;> ring
    exact hdU.trans_eq he.symm
  have hl := hLow q hq hqx
  have hLogD : L/7≤Real.log D := by
    change S-1/24≤Real.log D/Real.log z at hl
    rw [hZ] at hl
    have h := (le_div_iff₀ (by positivity : 0<L/10)).mp hl
    have he : (S-1/24)*(L/10)=L/2-Real.log P-L/240 := by unfold S; field_simp [hL.ne'] <;> ring
    rw [he] at h
    linarith only [h,hPlog,hL]
  have hzD : z≤D := (Real.log_le_log_iff (zero_lt_one.trans hz1) hDpos).mp (by
    rw [hZ]
    linarith [hLogD,hL])
  exact ⟨hz1,hzD,hLogD,hLow q hq hqx,hu⟩

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzColemanPointwiseTable
open HinzColemanDirectCertificate HinzColemanDirectWitness HinzColemanProfile HinzColemanActualPartition

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem upper_finite_adjacent : ∀ i : Fin 72, U ((i:ℕ)+1)≤U i := by decide +kernel

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem upper_finite_antitone {i k : ℕ} (hik : i≤k) (hk : k≤72) : uReal k≤uReal i := by
  have h : U k≤U i := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k hki ih =>
      have hk' : k<72 := by omega
      exact (upper_finite_adjacent ⟨k,hk'⟩).trans (ih (by omega))
  unfold uReal
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [massScale])

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem edge_pointwise_score {v s : ℝ}
    (hv₁ : (5:ℝ)/3<v) (hv₂ : v<4) (hs₁ : v-1/24≤s) (hs₂ : s≤v) :
    let i := ⌊24*(v-1)⌋₊
    16≤ i ∧ i<72 ∧
      uProfile (meshIndex false s)/s≤uReal (i-1)/(1+((i-1:ℕ):ℝ)/24) := by
  let i := ⌊24*(v-1)⌋₊
  let k := meshIndex false s
  have hs0 : 1<s := by linarith
  have hvi : (i:ℝ)≤24*(v-1) := Nat.floor_le (by linarith)
  have hi₁ : 16≤ i := Nat.le_floor (by norm_num; linarith)
  have hi₂ : i<72 := by
    by_contra! hh
    have hf : (72:ℝ)≤ i := by exact_mod_cast hh
    linarith
  have hK : k=⌊24*(s-1)⌋₊ := rfl
  have hkLe : (k:ℝ)≤24*(s-1) := hK ▸ Nat.floor_le (by linarith)
  have hk₀ : k≤72 := by
    by_contra! hh
    have hf : (72:ℝ)≤k := by exact_mod_cast hh.le
    linarith
  have hiCast : ((i-1:ℕ):ℝ)=(i:ℝ)-1 := Nat.cast_sub (by omega)
  have hk₁ : i-1≤k := by
    rw [hK]
    apply Nat.le_floor
    rw [hiCast]
    linarith
  have hDen : 1+((i-1:ℕ):ℝ)/24≤s := by rw [hiCast]; linarith
  have hDen0 : 0<1+((i-1:ℕ):ℝ)/24 := by positivity
  have hkTable : k<tableSize := by unfold tableSize; omega
  refine ⟨hi₁,hi₂,?_⟩
  change uProfile k/s≤_
  rw [uProfile,if_pos hkTable]
  have hU : 0≤uReal (i-1) := by unfold uReal; positivity
  exact (div_le_div_of_nonneg_right (upper_finite_antitone hk₁ hk₀) (by linarith)).trans
    (div_le_div_of_nonneg_left hU hDen0 hDen)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
theorem top_pointwise_score {s : ℝ} (hs₁ : 5-1/24≤s) (hs₂ : s≤5) :
    lProfile (meshIndex true s)/s≤lReal 71/(5-1/24) := by
  let k := meshIndex true s
  have hK : k=⌊24*(s-2)⌋₊ := rfl
  have hk₁ : 71≤k := by rw [hK]; exact Nat.le_floor (by norm_num; linarith)
  have hk₂ : k≤72 := by
    have hh : (k:ℝ)≤24*(s-2) := hK ▸ Nat.floor_le (by linarith)
    by_contra! h
    have h' : (73:ℝ)≤k := by exact_mod_cast h
    linarith
  have hkTable : k<tableSize := by unfold tableSize; omega
  have hVal : lReal k≤lReal 71 := by
    have hk : k=71 ∨ k=72 := by omega
    rcases hk with hk | hk
    · rw [hk]
    · rw [hk]
      unfold lReal
      have hh : L 72≤L 71 := by decide +kernel
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num [massScale])
  change lProfile k/s≤_
  rw [lProfile,if_pos hkTable]
  have hS : 0≤s := by linarith
  have hV : 0≤lReal 71 := by unfold lReal; positivity
  exact (div_le_div_of_nonneg_right hVal hS).trans
    (div_le_div_of_nonneg_left hV (by norm_num) hs₁)

end GoldbachDot.HinzColemanPointwiseTable

end

import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part088
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part028
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part086
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part026
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Logarithmic growth estimate adapted from AntQgold5HinzObstructionFreeChen.Part072
by aesisverystrong (614d6d9b1). -/
namespace RootTwoDot
open Filter Asymptotics

theorem coleman_eventually_log_pow_le (n : ℕ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ x : ℝ in atTop,(1+Real.log x)^n≤x^a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) ha).def
    (show 0<((2:ℝ)^n)⁻¹ by positivity)
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
      eventually_ge_atTop (0:ℝ)] with x hx hlog hx0
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hlog) n),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx
  calc
    _ ≤ (2*Real.log x)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = (2:ℝ)^n*(Real.log x)^n := mul_pow _ _ _
    _ ≤ (2:ℝ)^n*(((2:ℝ)^n)⁻¹*x^a) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end RootTwoDot

section
namespace RootTwoDot.HinzRosserTotalRecurrence
open HinzRosserPruning HinzRosserFirstBreach HinzRosserPositiveLoss HinzRosserMainRecurrence
open HinzRosserLevelRecursion
open scoped Classical
variable {M : Type*} [Monoid M]

noncomputable def totalLoss (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) : ℝ :=
  ((firstBreaches stop even d L).map (positiveLoss w)).sum

private theorem scale_sum {α : Type*} (c : ℝ) (f : α→ℝ) (L : List α) :
    (L.map (fun t => c*f t)).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih,mul_add]

theorem totalLoss_cons (w : M→ℝ) (stop : M→M→Bool) (even : Bool) (d p : M) (L : List M) :
    totalLoss w stop even d (p::L) =
      totalLoss w stop even d L +
        if even || !(stop (d*p) p) then w p*totalLoss w stop (!even) (d*p) L
        else w p*exactMass w L := by
  unfold totalLoss
  simp only [firstBreaches,List.map_append,List.sum_append]
  congr 1
  cases even || !(stop (d*p) p)
  · simp [positiveLoss]
  · simp only [ite_true,List.map_map,Function.comp_def,positiveLoss,List.map_cons,List.prod_cons]
    simp_rw [mul_assoc]
    rw [scale_sum]; rfl



theorem lower_totalLoss_cons (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M} (hp : 0<size p)
    (L : List M) :
    totalLoss w (normStop size D) true 1 (p::L) =
      totalLoss w (normStop size D) true 1 L +
        w p*totalLoss w (normStop size (D/size p)) false 1 L := by
  rw [totalLoss_cons]
  simp only [Bool.true_or,ite_true,Bool.not_true,one_mul]
  unfold totalLoss
  have h := breaches_scale size D hp false 1 L
  rw [mul_one] at h
  rw [h]

theorem upper_totalLoss_cons_of_cube_le (w : M→ℝ) (size : M→*ℝ) (D : ℝ) {p : M}
    (hp : 0<size p) (hD : (size p)^3≤D) (L : List M) :
    totalLoss w (normStop size D) false 1 (p::L) =
      totalLoss w (normStop size D) false 1 L +
        w p*totalLoss w (normStop size (D/size p)) true 1 L := by
  rw [totalLoss_cons]
  have he : ¬ D < size p*(size p)^2 := not_lt_of_ge (by rw [←pow_succ']; exact hD)
  simp only [Bool.false_or,one_mul,normStop,he,decide_false,Bool.not_false,ite_true]
  unfold totalLoss
  have h := breaches_scale size D hp true 1 L
  rw [mul_one] at h
  rw [h]

end RootTwoDot.HinzRosserTotalRecurrence

end

section
namespace RootTwoDot.HinzColemanExactStep
open HinzRosserPruning HinzRosserFirstBreach HinzRosserMainRecurrence
open HinzRosserPositiveLoss HinzRosserTotalRecurrence HinzRosserLevelRecursion
open HinzColemanRecursionIntegral HinzColemanPrimeMeasure HinzColemanGrid HinzIdealRosser
open HinzSieveTailMass HinzVaughan HinzDivisorMoment HinzSwitch HinzIdealMertens
open scoped Classical BigOperators

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
def suffixRows {α : Type*} : List α→List (α×List α)
  | [] => []
  | p::L => (p,L)::suffixRows L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixRow_mem {α : Type*} {L : List α} {z : α×List α}
    (hz : z∈suffixRows L) : z.1∈L ∧ z.2.Sublist L := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact ⟨List.mem_cons_self,(List.Sublist.refl _).cons _⟩
    · obtain ⟨hp,hs⟩ := ih hz
      exact ⟨List.mem_cons_of_mem _ hp,hs.cons _⟩

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixRow_order {α : Type*} {R : α→α→Prop} {L : List α}
    (hL : L.Pairwise R) {z : α×List α} (hz : z∈suffixRows L) :
    ∀ p∈z.2,R z.1 p := by
  induction L with
  | nil => simp [suffixRows] at hz
  | cons p L ih =>
    rw [suffixRows,List.mem_cons] at hz
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hL
    rcases hz with rfl|hz
    · exact h1
    · exact ih h2 hz

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def rawChild (D : ℝ) (even : Bool) (p : Id) (L : List Id) : ℝ :=
  if even || !(normStop idealSize D p p) then
    totalLoss directDensity (normStop idealSize (D/normI p)) (!even) 1 L
  else exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem rawChild_eq_divided (D : ℝ) (even : Bool) (p : Id) (L : List Id) (hp : Prime p) :
    rawChild D even p L =
      (if even || !(normStop idealSize D p p) then
        totalLoss directDensity (normStop idealSize D) (!even) p L
       else exactMass directDensity L) := by
  have h3 := HinzBadPrimePowers.two_le_prime_norm hp
  unfold rawChild
  split
  · unfold totalLoss
    have h := breaches_scale idealSize D (show 0 < idealSize p by change 0 < normI p; linarith)
      (!even) (1:Id) L
    rw [mul_one] at h
    rw [h]
    rfl
  · rfl

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem totalLoss_eq_suffix_rows (D : ℝ) (even : Bool) (L : List Id) (hP : ∀ p∈L,Prime p) :
    totalLoss directDensity (normStop idealSize D) even 1 L =
      ((suffixRows L).map (fun z=>directDensity z.1*rawChild D even z.1 z.2)).sum := by
  induction L with
  | nil => simp [totalLoss,firstBreaches,suffixRows]
  | cons p L ih =>
    rw [totalLoss_cons,one_mul,ih (fun q hq=>hP q (List.mem_cons_of_mem _ hq))]
    simp only [suffixRows,List.map_cons,List.sum_cons]
    rw [add_comm]
    have hp := hP p List.mem_cons_self
    rw [rawChild_eq_divided D even p L hp]
    split <;> simp_all

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def normalizedLoss (D x : ℝ) (even : Bool) (L : List Id) : ℝ :=
  sieveParam D x*(totalLoss directDensity (normStop idealSize D) even 1 L/exactMass directDensity L)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def childNormalized (D : ℝ) (even : Bool) (p : Id) (L : List Id) : ℝ :=
  rawChild D even p L / exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
noncomputable def suffixMeasure (L : List Id) (z : Id×List Id) : ℝ :=
  directDensity z.1 * exactMass directDensity z.2 / exactMass directDensity L

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem normalizedLoss_exact_step (D x : ℝ) (even : Bool) (L : List Id) (hP : ∀ p∈L,Prime p) :
    normalizedLoss D x even L =
      ((suffixRows L).map (fun z=>sieveParam D x*suffixMeasure L z*childNormalized D even z.1 z.2)).sum := by
  unfold normalizedLoss
  rw [totalLoss_eq_suffix_rows D even L hP]
  have h0 := (positive_exactMass L hP).ne'
  let f (z : Id×List Id) := directDensity z.1*rawChild D even z.1 z.2
  let c := sieveParam D x/exactMass directDensity L
  have he : ∀ z∈suffixRows L,
      sieveParam D x*suffixMeasure L z*childNormalized D even z.1 z.2 = c*f z := by
    intro z hz
    have hz0 := (positive_exactMass z.2 (fun p hp=>hP p ((suffixRow_mem hz).2.subset hp))).ne'
    dsimp [suffixMeasure,childNormalized,c,f]
    field_simp [h0,hz0]
  rw [List.map_congr_left he]
  have hh : ∀ A : List (Id×List Id), (A.map (fun z=>c*f z)).sum=c*(A.map f).sum := by
    intro A
    induction A with
    | nil => simp
    | cons z A ih => simp [ih,mul_add]
  rw [hh]
  dsimp only [c,f]
  ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem childNormalized_breach (D : ℝ) (p : Id) (L : List Id)
    (hP : ∀ q∈L,Prime q) (hb : normStop idealSize D p p=true) :
    childNormalized D false p L=1 := by
  simp [childNormalized,rawChild,hb,(positive_exactMass L hP).ne']

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem childNormalized_continue (D : ℝ) (even : Bool) (p : Id) (L : List Id)
    (ha : (even || !(normStop idealSize D p p))=true)
    (h : sieveParam (D/normI p) (normI p)≠0) :
    childNormalized D even p L =
      normalizedLoss (D/normI p) (normI p) (!even) L / sieveParam (D/normI p) (normI p) := by
  simp only [childNormalized,rawChild,ha,ite_true,normalizedLoss]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 3000 in
theorem suffixCoeff_exact (L : List Id) (n : ℕ) :
    normalizedPrimeCoeff L n =
      ((suffixRows L).map (fun z=>if idealNatNorm z.1=n then suffixMeasure L z else 0)).sum := by
  let V := exactMass directDensity L
  have he (A : List Id) :
      normCoeff idealNatNorm directDensity A n/V =
      ((suffixRows A).map (fun z=>if idealNatNorm z.1=n then
        directDensity z.1*exactMass directDensity z.2/V else 0)).sum := by
    induction A with
    | nil => simp [normCoeff,suffixRows]
    | cons p A ih =>
      simp only [normCoeff,suffixRows,List.map_cons,List.sum_cons,add_div,ih]
      split <;> simp_all
  exact he L

end RootTwoDot.HinzColemanExactStep

end

section
namespace RootTwoDot.HinzColemanCell
open HinzColemanExactStep HinzColemanGrid HinzColemanRecursionIntegral
open HinzColemanPrimeMeasure HinzIdealMertens HinzSieveTailMass HinzSieveDimensionOne
open HinzRosserMainRecurrence HinzVaughan HinzDivisorMoment HinzSwitch
open Filter
open scoped Classical BigOperators Topology

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem prefix_eq_suffix_measure (L : List Id) {t : ℝ} (ht : 0≤t) :
    realPrefix (normalizedPrimeCoeff L) t =
      ((suffixRows L).map (fun z=>if normI z.1≤t then suffixMeasure L z else 0)).sum := by
  let V := exactMass directDensity L
  have he (A : List Id) :
      realPrefix (normCoeff idealNatNorm directDensity A) t/V =
      ((suffixRows A).map (fun z=>if normI z.1≤t then directDensity z.1*exactMass directDensity z.2/V else 0)).sum := by
    induction A with
    | nil => simp [realPrefix,normCoeff,suffixRows]
    | cons p A ih =>
      rw [realPrefix_normCoeff_cons idealNatNorm directDensity ht]
      simp only [add_div,ih,suffixRows,List.map_cons,List.sum_cons]
      change (if normI p≤t then directDensity p*exactMass directDensity A else 0)/V + _ = _
      split <;> simp_all
  rw [normalized_prefix_def]
  exact he L

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem prefix_diff_eq_suffix_cell (L : List Id) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    realPrefix (normalizedPrimeCoeff L) b-realPrefix (normalizedPrimeCoeff L) a =
      ((suffixRows L).map (fun z=>if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z else 0)).sum := by
  rw [prefix_eq_suffix_measure L (ha.trans hab),prefix_eq_suffix_measure L ha]
  let f (z : Id×List Id) := if normI z.1≤b then suffixMeasure L z else 0
  let g (z : Id×List Id) := if normI z.1≤a then suffixMeasure L z else 0
  have he (z : Id×List Id) :
      f z-g z=(if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z else 0) := by
    dsimp [f,g]
    by_cases ha' : normI z.1≤a
    · simp [ha',ha'.trans hab,not_lt_of_ge ha']
    · by_cases hb' : normI z.1≤b <;> simp [ha',hb',lt_of_not_ge ha']
  have hh (A : List (Id×List Id)) :
      (A.map f).sum-(A.map g).sum=(A.map (fun z=> f z-g z)).sum := by
    induction A with
    | nil => simp
    | cons z A ih =>
      simp only [List.map_cons,List.sum_cons,←ih]
      ring
  rw [hh]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun z _=>he z

set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
private theorem suffixMeasure_nonneg (L : List Id) (hP : ∀ p∈L,Prime p)
    {z : Id×List Id} (hz : z∈suffixRows L) : 0≤suffixMeasure L z := by
  obtain ⟨_,h2⟩ := suffixRow_mem hz
  have hPos := positive_exactMass z.2 (fun p hp=>hP p (h2.subset hp))
  exact div_nonneg (mul_nonneg (HinzColemanTailMoment.direct_nonneg z.1) hPos.le)
    (positive_exactMass L hP).le




set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem actual_child_cell_bound {r s D x b a C : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (L : List Id) (hL : L.Nodup) (hord : L.Pairwise (fun p q=>normI q≤normI p))
    (hP : ∀ p∈L,Prime p) (hNx : ∀ p∈L,normI p≤x)
    (ha : 2<a) (hab : a≤b) (hbx : b≤x) (hD : 1<D) (hC : 0≤C)
    (F : Id×List Id→ℝ)
    (hF : ∀ z∈suffixRows L, a<normI z.1 → normI z.1≤b → F z≤C) :
    let K := sieveDensityConstant r s
    let u := sieveParam D b
    let v := sieveParam D a
    sieveParam D x *
      ((suffixRows L).map (fun z=>if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z*F z else 0)).sum≤
        C*((1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)) := by
  have hx1 : 1<x := by linarith [ha,hab,hbx]
  have hs := (sieveParam_pos hD hx1).le
  let RR := suffixRows L
  let B (z : Id×List Id) := if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z else 0
  let Q (z : Id×List Id) := if a<normI z.1 ∧ normI z.1≤b then suffixMeasure L z*F z else 0
  have hB : ∀ z∈RR,Q z≤C*B z := by
    intro z hz
    by_cases hi : a<normI z.1 ∧ normI z.1≤b
    · simp only [Q,B,ite_eq_left hi]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hF z hz hi.1 hi.2) (suffixMeasure_nonneg L hP hz)
    · simp [Q,B,hi]
  have hSum : (RR.map Q).sum≤C*(RR.map B).sum := by
    have hh (T : List (Id×List Id)) (hd : T.Sublist RR) : (T.map Q).sum≤C*(T.map B).sum := by
      induction T with
      | nil => simp
      | cons z T ih =>
        simp only [List.map_cons,List.sum_cons,mul_add]
        exact add_le_add (hB z (hd.subset List.mem_cons_self)) (ih ((List.sublist_cons_self _ _).trans hd))
    exact hh RR (List.Sublist.refl _)
  have hN := normalizedPrimeCoeff_scaled_bin ht hn hr L hL hord hP hNx ha hab hbx hD
  rw [prefix_diff_eq_suffix_cell L (by linarith) hab] at hN
  refine (mul_le_mul_of_nonneg_left hSum hs).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hN hC




set_option maxHeartbeats 650000 in
set_option maxRecDepth 3500 in
theorem grid_slack_sliding {K h S : ℝ} (hK : 0≤K) (hh : 0<h) (hh1 : h≤1) (_hS : 0<S) :
    ∃ D₀ : ℝ, 1<D₀ ∧ ∀ D≥D₀, ∀ {u v : ℝ},
      1≤u → u≤v → v-u≤h → v≤S*(1+Real.log (Real.log D)) →
      (1+K*u/Real.log D)*(v-u+K*v^2/Real.log D)≤(101/100:ℝ)*h := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (coleman_eventually_log_pow_le 2 (by norm_num : (0:ℝ)<1/2))
  let R := max 1 (300*K*S^2/h)
  let D₀ := Real.exp (max X (R^2))
  have hR : 1≤R := le_max_left _ _
  have hD₀ : 1<D₀ := by
    unfold D₀
    apply Real.one_lt_exp_iff.mpr
    exact (pow_pos (zero_lt_one.trans_le hR) 2).trans_le (le_max_right _ _)
  refine ⟨D₀,hD₀,?_⟩
  intro D hD u v hu huv hw hv
  let T := Real.log D
  have hT : max X (R^2)≤T := by
    simpa only [D₀,Real.log_exp,T] using Real.log_le_log (Real.exp_pos (max X (R^2))) hD
  have hTR : R^2≤T := (le_max_right _ _).trans hT
  have hR0 := zero_lt_one.trans_le hR
  have hT0 := (sq_pos_of_pos hR0).trans_le hTR
  have hTv : (1+Real.log T)^2≤Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    exact hX T ((le_max_left _ _).trans hT)
  have hRS : R≤Real.sqrt T := Real.le_sqrt_of_sq_le hTR
  have hv1 := hu.trans huv
  have hvc : v^2≤S^2*Real.sqrt T := by
    exact (pow_le_pow_left₀ (zero_le_one.trans hv1) hv 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hTv (sq_nonneg _))
  have hPc : K*S^2≤(h/300)*Real.sqrt T := by
    have hk := (div_le_iff₀ hh).mp ((le_max_right 1 (300*K*S^2/h)).trans hRS)
    nlinarith only [hk]
  have he : K*v^2/T≤h/300 := by
    apply (div_le_iff₀ hT0).mpr
    calc
      _ ≤ K*(S^2*Real.sqrt T) := mul_le_mul_of_nonneg_left hvc hK
      _ = (K*S^2)*Real.sqrt T := by ring
      _ ≤ (h/300)*Real.sqrt T*Real.sqrt T := mul_le_mul_of_nonneg_right hPc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,←pow_two,Real.sq_sqrt hT0.le]
  have h1 : K*u/T≤h/300 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (huv.trans ?_) hK) hT0.le).trans he
    exact le_self_pow₀ hv1 (by decide : (2:ℕ)≠0)
  calc
    _ ≤ (1+h/300)*(h+h/300) := mul_le_mul (add_le_add le_rfl h1) (add_le_add hw he)
      (by positivity [sub_nonneg.mpr huv]) (by positivity)
    _ ≤ _ := by
      have hh2 : h*h≤h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hh.le
      nlinarith only [hh2,hh]

end RootTwoDot.HinzColemanCell

end

section
namespace RootTwoDot.HinzColemanGridGeometry
open HinzColemanRecursionIntegral

set_option maxHeartbeats 500000 in
theorem sieveParam_antitone {D y x : ℝ} (hD : 1<D) (hy : 1<y) (hyx : y≤x) :
    sieveParam D x≤sieveParam D y := by
  unfold sieveParam
  exact div_le_div_of_nonneg_left (Real.log_pos hD).le (Real.log_pos hy)
    (Real.log_le_log (zero_lt_one.trans hy) hyx)

set_option maxHeartbeats 500000 in
theorem sieveParam_power_exact {D u : ℝ} (hD : 1<D) (hu : 0<u) :
    sieveParam D (D^(u⁻¹)) = u := by
  unfold sieveParam
  rw [Real.log_rpow (zero_lt_one.trans hD)]
  field_simp [(Real.log_pos hD).ne',hu.ne']

set_option maxHeartbeats 500000 in
theorem child_level_bounds {D p k : ℝ} (hD : 1<D) (hp : 1<p) (hk : 1<k)
    (hs : k≤sieveParam D p) :
    k-1≤sieveParam (D/p) p ∧ (1-k⁻¹)*Real.log D≤Real.log (D/p) ∧ 1<D/p := by
  have hD0 := zero_lt_one.trans hD
  have hp0 := zero_lt_one.trans hp
  have hpL := Real.log_pos hp
  have hDL := Real.log_pos hD
  have hk0 := zero_lt_one.trans hk
  have hle : Real.log p ≤ Real.log D/k :=
    (le_div_iff₀ hk0).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ hpL).mp hs))
  have he := sieveParam_child hD0 hp
  refine ⟨he ▸ sub_le_sub_right hs 1,?_ ,?_⟩
  · rw [Real.log_div hD0.ne' hp0.ne']
    rw [sub_mul,one_mul,←div_eq_inv_mul]
    linarith only [hle]
  · have hK : Real.log D/k < Real.log D := by
      apply (div_lt_iff₀ hk0).mpr
      exact (by simpa only [mul_one] using mul_lt_mul_of_pos_left hk hDL :
        Real.log D < Real.log D*k)
    have hLp : Real.log p<Real.log D := hle.trans_lt hK
    have hlog : 0<Real.log (D/p) := by rw [Real.log_div hD0.ne' hp0.ne']; linarith
    exact (Real.log_pos_iff (div_pos hD0 hp0).le).mp hlog



set_option maxHeartbeats 500000 in
theorem reciprocal_norm_cell {D u v p : ℝ} (hD : 1<D) (hu : 0<u) (huv : u<v)
    (ha : D^(v⁻¹)<p) (hb : p≤D^(u⁻¹)) :
    u≤sieveParam D p ∧ sieveParam D p<v := by
  have hv := hu.trans huv
  have ha1 : 1<D^(v⁻¹) := Real.one_lt_rpow hD (inv_pos.mpr hv)
  have hp := ha1.trans ha
  refine ⟨?_ ,?_⟩
  · rw [←sieveParam_power_exact hD hu]
    exact sieveParam_antitone hD hp hb
  · rw [←sieveParam_power_exact hD hv]
    unfold sieveParam
    have hLog := Real.log_lt_log (zero_lt_one.trans ha1) ha
    exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos ha1) hLog

end RootTwoDot.HinzColemanGridGeometry

end

section
namespace RootTwoDot.HinzRosserUpperBase
open HinzColemanPrimeMeasure HinzSieveTailMass HinzRosserPruning HinzRosserMainRecurrence HinzIdealRosser
open HinzSieveFactorialMass HinzSieveDimensionOne
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenTypeI HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ



theorem upper_one_loss_eq_upperMass (w : Id→ℝ) (L : List Id) {y : ℝ} (hy : 0≤y) :
    lossAtLength w (normStop idealSize (y^3)) false 1 L 1 =
      upperMass idealNatNorm w y L := by
  induction L with
  | nil => simp [lossAtLength,upperMass]
  | cons p L ih =>
    have hp : 0≤normI p := Nat.cast_nonneg _
    have he : (y^3 < idealSize (1*p)*(idealSize p)^2) ↔ y < normI p := by
      change y^3 < normI (1*p)*(normI p)^2 ↔ _
      rw [one_mul,show normI p*(normI p)^2=(normI p)^3 by ring]
      exact pow_lt_pow_iff_left₀ hy hp (by norm_num : (3:ℕ)≠0)
    rw [one_mul] at he
    have hz : lossAtLength w (normStop idealSize (y^3)) true p L 0=0 := by cases L <;> rfl
    rw [lossAtLength,ih,upperMass]
    by_cases h : y < normI p
    · have hh := not_le_of_gt (he.mpr h)
      simp [normStop,hh,add_comm,show y<(idealNatNorm p:ℝ) from h]
    · have hh : idealSize p*(idealSize p)^2≤y^3 := le_of_not_gt (fun g=>h (he.mp g))
      simp [normStop,hh,hz,add_comm,show ¬y<(idealNatNorm p:ℝ) from h]

theorem upper_one_normalized_bound {r s x y : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 2<y) (hyx : y≤x) (L : List Id) (hL : L.Nodup)
    (hord : L.Pairwise (fun p q=>normI q≤normI p)) (hP : ∀ p∈L,Prime p)
    (hx : ∀ p∈L,normI p≤x) :
    lossAtLength directDensity (normStop idealSize (y^3)) false 1 L 1 /
      exactMass directDensity L ≤
      (Real.log x/Real.log y)*(1+sieveDensityConstant r s/Real.log y)-1 := by
  rw [upper_one_loss_eq_upperMass _ _ (by linarith)]
  have ho : L.Pairwise (fun p q=>idealNatNorm q ≤ idealNatNorm p) := by
    apply hord.imp
    intro p q h
    change (idealNatNorm q:ℝ) ≤ (idealNatNorm p:ℝ) at h
    exact_mod_cast h
  obtain ⟨A,B,he,ha,hb⟩ := norm_window_split idealNatNorm L y ho
  rw [he,upperMass_eq_window idealNatNorm directDensity A B y ha hb]
  apply primeWindow_normalized_upper ht hn hr hy hyx A B (he ▸ hL).of_append_left (he ▸ hP)
  intro p hp
  exact ⟨(ha p hp).le,hx p (he.symm ▸ List.mem_append.mpr (Or.inl hp))⟩

end RootTwoDot.HinzRosserUpperBase

end

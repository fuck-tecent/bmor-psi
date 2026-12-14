import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ColorFamily
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Strata
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SignedActions
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Near
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.PairFields

section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

abbrev Ink := Bool × Bool

abbrev Components := Ink → ℝ

def inkLine (c : Ink) : ℝ →+ Components where
  toFun t d := if c = d then t else 0
  map_zero' := by ext d; simp
  map_add' x y := by ext d; by_cases h : c = d <;> simp [h]

theorem inkLine_measurable (c : Ink) : Measurable (inkLine c) := by
  apply Measurable.of_eval
  intro d
  by_cases h : c = d <;> simp [inkLine,h] <;> exact measurable_id

def inkDegree (c : Ink) : ℕ := if c.1 = c.2 then 0 else 1

def inkLift (c : Ink) : ℝ →+ (Components × ℕ) := (inkLine c).prod 0

def inkAtom (c : Ink) : Components × ℕ := (0,inkDegree c)

def inkOrder : List Ink := [(false,false),(true,true),(false,true),(true,false)]

theorem inkOrder_nodup : inkOrder.Nodup := by decide

theorem inkOrder_full : inkOrder.toFinset = Finset.univ := by decide

theorem inkLift_measurable (c : Ink) : Measurable (inkLift c) :=
  (inkLine_measurable c).prodMk measurable_const

theorem inkSign (c : Ink) : colorSign c = (-1 : ℝ)^inkDegree c := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> norm_num [colorSign,inkDegree]

def inkProfile (f : ℝ → ℝ) (w : Components) :=
  f (w (true,true) + w (true,false)) * f (w (true,true) + w (false,true))

def inkValue (f : ℝ → ℝ) (w : Components × ℕ) := (-1 : ℝ)^w.2 * inkProfile f w.1

theorem inkValue_measurable {f : ℝ → ℝ} (hf : Measurable f) : Measurable (inkValue f) := by
  have hpow : Measurable (fun n : ℕ ↦ (-1 : ℝ)^n) := Measurable.of_discrete
  unfold inkValue inkProfile
  fun_prop

theorem inkSum {n : ℕ} (χ : Fin n → Ink) (x : Fin n → ℝ) :
    (∑ i, (inkLift (χ i) (x i) + inkAtom (χ i))) =
      (colorSum χ x, ∑ i, inkDegree (χ i)) := by
  apply Prod.ext
  · funext d
    simp [Prod.fst_sum,inkLift,inkAtom,inkLine,Finset.sum_apply,colorSum]
  · simp [Prod.snd_sum,inkLift,inkAtom]

theorem square_eq_ink {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    (diff f x)^2 = ∑ χ : Fin n → Ink, inkValue f (∑ i, (inkLift (χ i) (x i) + inkAtom (χ i))) := by
  rw [sq,diff_mul_colors]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [inkSign, Finset.prod_pow_eq_pow_sum, inkSum,inkValue,inkProfile]

theorem ofReal_balance {ι : Type*} [Fintype ι] (F : ι → ℝ) (hF : 0 ≤ ∑ i, F i) :
    ENNReal.ofReal (∑ i, F i) + ∑ i, ENNReal.ofReal (-F i) = ∑ i, ENNReal.ofReal (F i) := by
  have he (G : ι → ℝ) : (∑ i, ENNReal.ofReal (G i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ ↦ ENNReal.ofReal_ne_top)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,he _⟩) (he _)).mp
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (he _),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal hF]
  simp only [ENNReal.toReal_ofReal',← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (F i) with h | h <;> simp [max_def] <;> split_ifs <;> linarith

def energyTest (f : ℝ → ℝ) (s : ℝ) (w : Components × ℕ) := ENNReal.ofReal (s * inkValue f w)

theorem energyTest_measurable {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (energyTest f s) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (inkValue_measurable hf))

def energyWeights (c a : ℝ) (_ : Ink) := floorWeight c (ENNReal.ofReal a)

theorem allWords_common {n : ℕ} (b : ℝ → ℝ≥0∞) (θ : Ink → ℝ → Components × ℕ)
    (H : Components × ℕ → ℝ≥0∞) (x : Fin n → ℝ) :
    allWords (fun _ ↦ b) θ H x =
      (∏ i, b (x i)) * ∑ χ : Fin n → Ink, H (∑ i, θ (χ i) (x i)) := by
  simp only [allWords,wordValue,Finset.mul_sum]

theorem squareField_ink (k : ℕ) (c : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ)
    (x : Fin (k+1) → ℝ) :
    squareField k c a f x +
      allWords (energyWeights c a) (fun d t ↦ inkLift d t + inkAtom d) (energyTest f (-1)) x =
      allWords (energyWeights c a) (fun d t ↦ inkLift d t + inkAtom d) (energyTest f 1) x := by
  let T := fun χ : Fin (k+1) → Ink ↦ inkValue f (∑ i, (inkLift (χ i) (x i) + inkAtom (χ i)))
  have ht : (diff f x)^2 = ∑ χ, T χ := square_eq_ink _ _
  rw [show energyWeights c a = fun _ ↦ floorWeight c (ENNReal.ofReal a) from rfl,
    allWords_common, allWords_common]
  simp only [energyTest,neg_one_mul,one_mul]
  by_cases hx : x ∈ above c
  · have hprod : (∏ i, floorWeight c (ENNReal.ofReal a) (x i)) = ENNReal.ofReal (a^(k+1)) := by
      have hu (i) : x i ∈ Ici c := hx i
      simp [floorWeight,hu,ENNReal.ofReal_pow ha]
    rw [squareField,Set.indicator_of_mem hx,ENNReal.ofReal_mul (pow_nonneg ha _),hprod,← mul_add]
    congr 1
    rw [ht]
    exact ofReal_balance T (ht ▸ sq_nonneg _)
  · have hprod : (∏ i, floorWeight c (ENNReal.ofReal a) (x i)) = 0 := by
      obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, c ≤ x i from hx)
      exact Finset.prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)
    simp only [squareField,Set.indicator_of_notMem hx,hprod,zero_mul,zero_add]

def energyJoint (R c a : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  jointActs (energyWeights c a) inkLift inkAtom (energyTest f s) R inkOrder

theorem squareMass_balance {c R a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Measurable f) :
    squareMass c R a f + energyJoint R c a f (-1) = energyJoint R c a f 1 := by
  let b := energyWeights c a
  let θ := fun d t ↦ inkLift d t + inkAtom d
  have hm : maskWeight inkOrder.toFinset b = b := by funext d; simp [maskWeight,inkOrder_full]
  have he (s : ℝ) : energyJoint R c a f s =
      ∑' k, rankMass (k := k) R (allWords b θ (energyTest f s)) := by
    have hj := allWords_joint b inkLift inkAtom (fun _ ↦ floorWeight_measurable _ _)
      inkLift_measurable (energyTest_measurable hf s) R inkOrder inkOrder_nodup
    simpa only [hm,energyJoint,b,θ] using hj.symm
  rw [he,he,squareMass,← tsum_add]
  apply tsum_congr
  intro k
  rw [squareTerm,← rankMass_add R (squareField_measurable k c a hf)]
  exact congrArg (rankMass R) (funext (squareField_ink k c ha f))

end AquilaSpline

end
end

section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

def boundedE {D : Type*} [MeasurableSpace D] (P : D → ℝ≥0∞) :=
  Measurable P ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ x, P x ≤ A

theorem boundedE.cap {D : Type*} [MeasurableSpace D] {P N : D → ℝ≥0∞}
    (hP : boundedE P) (hN : boundedE N) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ (∀ z, P z ≤ A) ∧ ∀ z, N z ≤ A := by
  obtain ⟨B,hB,hb⟩ := hP.2
  obtain ⟨E,hE,he⟩ := hN.2
  exact ⟨B+E, ENNReal.add_ne_top.mpr ⟨hB,hE⟩,fun z ↦ (hb z).trans le_self_add,
    fun z ↦ (he z).trans le_add_self⟩

theorem boundedE.finite {D : Type*} [MeasurableSpace D] {P : D → ℝ≥0∞}
    (hP : boundedE P) (z : D) : P z ≠ ⊤ := by
  obtain ⟨A,hA,h⟩ := hP.2
  exact ne_top_of_le_ne_top hA (h z)

theorem localActs_bounded {D C : Type*} [MeasurableSpace D] [AddCommMonoid D] [MeasurableAdd₂ D]
    {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ) (L : C → ℝ →+ D)
    (hL : ∀ j, Measurable (L j)) (v : C → D) {P : D → ℝ≥0∞} (hP : boundedE P) (cs : List C) :
    boundedE (localActs R (fun _ ↦ layerWeight c a) L v P cs) := by
  induction cs with
  | nil => exact hP
  | cons j js ih =>
    let G := localActs R (fun _ ↦ layerWeight c a) L v P js
    have hm : Measurable G := ih.1
    obtain ⟨B,hB,hb⟩ := ih.2
    constructor
    · change Measurable (fun z ↦ G (z + L j 0 + 0 • v j) +
        ∑' k, ∫⁻ t in Ioo 0 R, listTerm k (layerWeight c a) t * G (z + L j t + (k+1) • v j))
      apply Measurable.add (by simpa using hm)
      apply Measurable.tsum
      intro k
      have ht : Measurable (fun p : D × ℝ ↦ listTerm k (layerWeight c a) p.2 *
          G (p.1 + L j p.2 + (k+1) • v j)) :=
        ((listTerm_measurable k (floorWeight_measurable _ _)).comp measurable_snd).mul
          (hm.comp ((measurable_fst.add ((hL j).comp measurable_snd)).add measurable_const))
      exact ht.lintegral_prod_right'
    · refine ⟨B+(ENNReal.ofReal (a/c)*B)*volume (Ioo 0 R),
        ENNReal.add_ne_top.mpr ⟨hB,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
          (by simp)⟩, fun z ↦ ?_⟩
      exact localAction_bound hc ha ha' R (fun t n ↦ hb (z+L j t+n•v j))

def realActs {C E : Type*} [AddCommMonoid E] (R : ℝ) (u : C → ℝ → ℝ)
    (M : C → ℝ →+ E) (F : E → ℝ) : List C → E → ℝ
  | [], z => F z
  | j::js,z => kernelAct R (u j) (fun t ↦ realActs R u M F js (z+M j t))

theorem kernelAct_const_mul (R A : ℝ) (u F : ℝ → ℝ) :
    kernelAct R u (fun t ↦ A*F t) = A*kernelAct R u F := by
  simp only [kernelAct,mul_left_comm (u _),integral_const_mul,mul_add]

theorem localActs_project {D E C : Type*} [MeasurableSpace D] [AddCommMonoid D] [MeasurableAdd₂ D]
    [AddCommMonoid E] {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    (L : C → ℝ →+ D) (hL : ∀ j, Measurable (L j)) (v : C → D)
    (M : C → ℝ →+ E) (π : D →+ E) (d : D →+ ℕ) (m : C → ℕ)
    (hπL : ∀ j t, π (L j t) = M j t) (hπv : ∀ j, π (v j) = 0)
    (hdL : ∀ j t, d (L j t) = 0) (hdv : ∀ j, d (v j) = m j)
    {P N : D → ℝ≥0∞} (hP : boundedE P) (hN : boundedE N) {F : E → ℝ}
    (hf : ∀ z, (P z).toReal - (N z).toReal = (-1 : ℝ)^(d z) * F (π z))
    (cs : List C) (z : D) :
    (localActs R (fun _ ↦ layerWeight c a) L v P cs z).toReal -
      (localActs R (fun _ ↦ layerWeight c a) L v N cs z).toReal =
      (-1 : ℝ)^(d z) * realActs R (fun j ↦ hardDensity c (((-1 : ℝ)^(m j))*a)) M F cs (π z) := by
  induction cs generalizing z with
  | nil => exact hf z
  | cons j js ih =>
    let PP := localActs R (fun _ ↦ layerWeight c a) L v P js
    let NN := localActs R (fun _ ↦ layerWeight c a) L v N js
    let FF := realActs R (fun j ↦ hardDensity c (((-1 : ℝ)^(m j))*a)) M F js
    have hp : boundedE PP := localActs_bounded hc ha ha' R L hL v hP js
    have hn : boundedE NN := localActs_bounded hc ha ha' R L hL v hN js
    obtain ⟨B,hB,hbP,hbN⟩ := hp.cap hn
    have hp' (n : ℕ) : Measurable (fun t ↦ PP (z+L j t+n•v j)) :=
      hp.1.comp ((measurable_const.add (hL j)).add measurable_const)
    have hn' (n : ℕ) : Measurable (fun t ↦ NN (z+L j t+n•v j)) :=
      hn.1.comp ((measurable_const.add (hL j)).add measurable_const)
    have he (t : ℝ) (n : ℕ) :
        (PP (z+L j t+n•v j)).toReal - (NN (z+L j t+n•v j)).toReal =
          ((-1 : ℝ)^m j)^n * ((-1 : ℝ)^d z * FF (π z+M j t)) := by
      have hx := ih (z+L j t+n•v j)
      simp only [map_add,map_nsmul,hdL,hdv,hπL,hπv,nsmul_zero,add_zero,
        nsmul_eq_mul,Nat.cast_id,pow_add,pow_mul'] at hx
      exact hx.trans (by dsimp only [FF]; ring)
    rw [localActs,localActs,realActs]
    calc
      _ = kernelAct R (hardDensity c (((-1 : ℝ)^m j)*a))
          (fun t ↦ (-1 : ℝ)^d z * FF (π z+M j t)) :=
        localAction_project hc ha ha' R _ hp' hn' hB
          (fun t n ↦ hbP (z+L j t+n•v j)) (fun t n ↦ hbN (z+L j t+n•v j)) he
      _ = _ := kernelAct_const_mul _ _ _ _

end AquilaSpline

end
end

section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace AquilaSpline

abbrev inkSpace := (Components × ℕ) × ℝ

def eraseGrade : inkSpace →+ (Components × ℝ) where
  toFun z := (z.1.1,z.2)
  map_zero' := rfl
  map_add' _ _ := rfl

def readGrade : inkSpace →+ ℕ where
  toFun z := z.1.2
  map_zero' := rfl
  map_add' _ _ := rfl

def inkKernel (c a : ℝ) (d : Ink) := hardDensity c (((-1 : ℝ)^inkDegree d)*a)

def pinEnergy (R c a : ℝ) (f : ℝ → ℝ) (s : ℝ) (d : Ink) (z : inkSpace) :=
  scalarPin (layerWeight c a) (R-z.2) (fun t n ↦ energyTest f s (z.1 + inkLift d t + n • inkAtom d))

def pinValue (R c a : ℝ) (f : ℝ → ℝ) (d : Ink) (z : Components × ℝ) :=
  inkKernel c a d (R-z.2) * inkProfile f (z.1 + inkLine d (R-z.2))

theorem energyTest_bounded {f : ℝ → ℝ} (hf : boundedField f) (s : ℝ) :
    boundedE (energyTest f s) := by
  obtain ⟨hm,B,hB⟩ := hf
  refine ⟨energyTest_measurable hm s,ENNReal.ofReal (|s| * (|B| * |B|)),ENNReal.ofReal_ne_top,
    fun z ↦ ENNReal.ofReal_le_ofReal ?_⟩
  apply (le_abs_self _).trans
  simp only [inkValue,inkProfile,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ((hB _).trans (le_abs_self _)) ((hB _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)

theorem energyTest_project (f : ℝ → ℝ) (z : Components × ℕ) :
    (energyTest f 1 z).toReal - (energyTest f (-1) z).toReal = inkValue f z := by
  simp only [energyTest,one_mul,neg_one_mul,ENNReal.toReal_ofReal']
  rcases le_total 0 (inkValue f z) with h | h <;> simp [max_def] <;> split_ifs <;> linarith

theorem pinEnergy_bounded {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (s : ℝ) (d : Ink) : boundedE (pinEnergy R c a f s d) := by
  have hp := energyTest_bounded hf s
  obtain ⟨B,hB,hb⟩ := hp.2
  constructor
  · apply Measurable.tsum
    intro n
    have hθ := inkLift_measurable d
    exact ((listTerm_measurable n (floorWeight_measurable c (ENNReal.ofReal a))).comp
      (measurable_const.sub measurable_snd)).mul (hp.1.comp ((measurable_fst.add
        (hθ.comp (measurable_const.sub measurable_snd))).add measurable_const))
  · exact ⟨ENNReal.ofReal (a/c)*B,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB,fun z ↦
      scalarPin_bound hc ha ha' (R-z.2) (fun t n ↦ hb (z.1+inkLift d t+n•inkAtom d))⟩

theorem pinEnergy_project {c a : ℝ} (hc : 0<c) (ha : 0≤a) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (d : Ink) (z : inkSpace) :
    (pinEnergy R c a f 1 d z).toReal - (pinEnergy R c a f (-1) d z).toReal =
      (-1 : ℝ)^readGrade z * pinValue R c a f d (eraseGrade z) := by
  obtain ⟨B,hB,hp,hn⟩ := (energyTest_bounded hf 1).cap (energyTest_bounded hf (-1))
  let t := R-z.2
  have he (n : ℕ) :
      (energyTest f 1 (z.1+inkLift d t+n•inkAtom d)).toReal -
        (energyTest f (-1) (z.1+inkLift d t+n•inkAtom d)).toReal =
      ((-1 : ℝ)^inkDegree d)^n *
        ((-1 : ℝ)^readGrade z * inkProfile f (z.1.1+inkLine d t)) := by
    rw [energyTest_project]
    change (-1 : ℝ)^(z.1.2+0+n•inkDegree d) * inkProfile f (z.1.1+inkLine d t+n•(0 : Components)) =
      ((-1 : ℝ)^inkDegree d)^n * ((-1 : ℝ)^z.1.2 * inkProfile f (z.1.1+inkLine d t))
    simp only [nsmul_zero,add_zero,nsmul_eq_mul,Nat.cast_id,pow_add,pow_mul']
    ring
  have h := scalarPin_project hc ha t ((-1 : ℝ)^inkDegree d)
    (P := fun x n ↦ energyTest f 1 (z.1+inkLift d x+n•inkAtom d))
    (N := fun x n ↦ energyTest f (-1) (z.1+inkLift d x+n•inkAtom d))
    hB (fun n ↦ hp _) (fun n ↦ hn _) he
  exact h.trans (by dsimp [pinValue,inkKernel,eraseGrade,t]; ring)

theorem freeActs_reverse {X C : Type*} [MeasurableSpace X] [AddCommMonoid X] [MeasurableAdd₂ X]
    (b : C → ℝ → ℝ≥0∞) (L : C → ℝ →+ X) (v : C → X)
    (hb : ∀ c, Measurable (b c)) (hL : ∀ c, Measurable (L c))
    {H : X → ℝ≥0∞} (hH : Measurable H) (cs : List C) (z : X) :
    freeActs b L v H cs z = freeActs b L v H cs.reverse z := by
  rw [← listMeasure_actions b L v hb hL hH cs z,← listMeasure_actions b L v hb hL hH cs.reverse z]
  simp [listMeasure]

def localInkRow (R c a : ℝ) (f : ℝ → ℝ) (s : ℝ) (d : Ink) (ds : List Ink) :=
  localActs R (fun _ ↦ layerWeight c a) (fun j ↦ sumLine (inkLift j))
    (fun j ↦ (inkAtom j,0)) (pinEnergy R c a f s d) ds.reverse 0

def realInkRow (R c a : ℝ) (f : ℝ → ℝ) (d : Ink) (ds : List Ink) :=
  realActs R (inkKernel c a) (fun j ↦ sumLine (inkLine j)) (pinValue R c a f d) ds.reverse 0

def realInkJoint (R c a : ℝ) (f : ℝ → ℝ) : List Ink → ℝ
  | [] => 0
  | j::js => realInkRow R c a f j js + realInkJoint R c a f js

theorem inkRow_local {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (s : ℝ) (d : Ink) (ds : List Ink) :
    freeActs (energyWeights c a) (fun j ↦ sumLine (inkLift j)) (fun j ↦ (inkAtom j,0))
      (pinEnergy R c a f s d) ds 0 = localInkRow R c a f s d ds := by
  have hl (j : Ink) : Measurable (sumLine (inkLift j)) := (inkLift_measurable j).prodMk measurable_id
  rw [freeActs_reverse (energyWeights c a) (fun j ↦ sumLine (inkLift j)) (fun j ↦ (inkAtom j,0))
    (fun _ ↦ floorWeight_measurable _ _) hl (pinEnergy_bounded hc ha ha' R hf s d).1 ds 0,localInkRow]
  apply freeActs_local
  · intro z hz
    simp [pinEnergy,scalarPin,listTerm_nonpos _ _ (sub_nonpos.mpr hz)]
  · exact le_rfl

theorem localInkRow_finite {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (s : ℝ) (d : Ink) (ds : List Ink) :
    localInkRow R c a f s d ds ≠ ⊤ :=
  (localActs_bounded hc ha ha' R (fun j ↦ sumLine (inkLift j))
    (fun j ↦ (inkLift_measurable j).prodMk measurable_id) (fun j ↦ (inkAtom j,0))
    (pinEnergy_bounded hc ha ha' R hf s d) ds.reverse).finite 0

theorem localInkRow_project {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (d : Ink) (ds : List Ink) :
    (localInkRow R c a f 1 d ds).toReal - (localInkRow R c a f (-1) d ds).toReal =
      realInkRow R c a f d ds := by
  have h := localActs_project hc ha ha' R (fun j ↦ sumLine (inkLift j))
    (fun j ↦ (inkLift_measurable j).prodMk measurable_id) (fun j ↦ (inkAtom j,0))
    (fun j ↦ sumLine (inkLine j)) eraseGrade readGrade inkDegree
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (pinEnergy_bounded hc ha ha' R hf 1 d) (pinEnergy_bounded hc ha ha' R hf (-1) d)
    (pinEnergy_project hc ha R hf d) ds.reverse 0
  rw [show (fun j ↦ hardDensity c (((-1 : ℝ)^inkDegree j)*a)) = inkKernel c a from rfl] at h
  simpa only [map_zero,pow_zero,one_mul,localInkRow,realInkRow] using h

theorem inkJoint_project {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (ds : List Ink) :
    let E := fun s ↦ jointActs (energyWeights c a) inkLift inkAtom (energyTest f s) R ds
    E 1 ≠ ⊤ ∧ E (-1) ≠ ⊤ ∧ (E 1).toReal - (E (-1)).toReal = realInkJoint R c a f ds := by
  induction ds with
  | nil => simp [jointActs,realInkJoint]
  | cons d ds ih =>
    dsimp only at ih ⊢
    obtain ⟨hp,hn,he⟩ := ih
    have hj (s : ℝ) : jointActs (energyWeights c a) inkLift inkAtom (energyTest f s) R (d::ds) =
        localInkRow R c a f s d ds + jointActs (energyWeights c a) inkLift inkAtom (energyTest f s) R ds := by
      rw [jointActs,← inkRow_local hc ha ha' R hf s d ds]
      rfl
    rw [hj 1,hj (-1),realInkJoint]
    have hp' := localInkRow_finite hc ha ha' R hf 1 d ds
    have hn' := localInkRow_finite hc ha ha' R hf (-1) d ds
    refine ⟨ENNReal.add_ne_top.mpr ⟨hp',hp⟩,ENNReal.add_ne_top.mpr ⟨hn',hn⟩,?_⟩
    rw [ENNReal.toReal_add hp' hp,ENNReal.toReal_add hn' hn,add_sub_add_comm,he,
      localInkRow_project hc ha ha' R hf d ds]

theorem squareMass_real_joint {c a : ℝ} (hc : 0<c) (ha : 0≤a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) :
    squareMass c R a f ≠ ⊤ ∧ (squareMass c R a f).toReal = realInkJoint R c a f inkOrder := by
  have hbal := squareMass_balance (c := c) (R := R) ha hf.1
  obtain ⟨hp,hn,he⟩ := inkJoint_project hc ha ha' R hf inkOrder
  change energyJoint R c a f 1 ≠ ⊤ at hp
  change energyJoint R c a f (-1) ≠ ⊤ at hn
  change (energyJoint R c a f 1).toReal - (energyJoint R c a f (-1)).toReal = _ at he
  have hfin : squareMass c R a f ≠ ⊤ := ne_top_of_le_ne_top hp (hbal ▸ le_self_add)
  refine ⟨hfin,?_⟩
  have hreal := congrArg ENNReal.toReal hbal
  rw [ENNReal.toReal_add hfin hn] at hreal
  linarith

end AquilaSpline

end
end

section

noncomputable section

open MeasureTheory Set

namespace AquilaSpline

def boxDouble (R : ℝ) (q : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :=
  kernelAct R (fun x ↦ -q x) (fun b ↦ kernelAct R (fun x ↦ -q x) (F b))

theorem inkKernel_both (c a : ℝ) : inkKernel c a (true,true) = hardDensity c a := by
  simp [inkKernel,inkDegree]

theorem inkKernel_neither (c a : ℝ) : inkKernel c a (false,false) = hardDensity c a := by
  simp [inkKernel,inkDegree]

theorem inkKernel_first (c a : ℝ) : inkKernel c a (true,false) = fun x ↦ -qDensity c a x := by
  funext x
  simp [inkKernel,inkDegree,qDensity]

theorem inkKernel_second (c a : ℝ) : inkKernel c a (false,true) = fun x ↦ -qDensity c a x := by
  funext x
  simp [inkKernel,inkDegree,qDensity]

theorem kernelAct_congr (R : ℝ) (u : ℝ → ℝ) {F G : ℝ → ℝ} (h : ∀ t, F t = G t) :
    kernelAct R u F = kernelAct R u G := congrArg (kernelAct R u) (funext h)

def boxPairAtom (R : ℝ) (u f : ℝ → ℝ) (b d : ℝ) :=
  kernelAct R u (fun x ↦ u (R-x-b-d) * (f (x+b) * f (x+d)))

theorem neitherRow (R c a : ℝ) (f : ℝ → ℝ) :
    realInkRow R c a f (false,false) [(true,true),(false,true),(true,false)] =
      boxDouble R (qDensity c a) (boxPairAtom R (hardDensity c a) f) := by
  change kernelAct R (inkKernel c a (true,false)) _ = _
  rw [boxDouble,inkKernel_first]
  apply kernelAct_congr
  intro b
  change kernelAct R (inkKernel c a (false,true)) _ = _
  rw [inkKernel_second]
  apply kernelAct_congr
  intro d
  change kernelAct R (inkKernel c a (true,true)) _ = _
  rw [boxPairAtom,inkKernel_both]
  apply kernelAct_congr
  intro x
  simp [realActs,pinValue,inkKernel_neither,inkProfile,sumLine,inkLine,add_comm,add_left_comm]
  ring_nf
  simp

theorem bothRow (R c a : ℝ) (f : ℝ → ℝ) :
    realInkRow R c a f (true,true) [(false,true),(true,false)] =
      boxDouble R (qDensity c a) (rightAtom R (hardDensity c a) f) := by
  change kernelAct R (inkKernel c a (true,false)) _ = _
  rw [boxDouble,inkKernel_first]
  apply kernelAct_congr
  intro b
  change kernelAct R (inkKernel c a (false,true)) _ = _
  rw [inkKernel_second]
  apply kernelAct_congr
  intro d
  simp [realActs,pinValue,inkKernel_both,inkProfile,sumLine,inkLine,rightAtom]
  ring_nf

theorem secondRow (R c a : ℝ) (f : ℝ → ℝ) :
    realInkRow R c a f (false,true) [(true,false)] =
      kernelAct R (fun t ↦ -qDensity c a t) (fun b ↦ -qDensity c a (R-b) * (f b*f (R-b))) := by
  change kernelAct R (inkKernel c a (true,false)) _ = _
  rw [inkKernel_first]
  apply kernelAct_congr
  intro b
  simp [realActs,pinValue,inkKernel_second,inkProfile,sumLine,inkLine]

theorem firstRow (R c a : ℝ) (f : ℝ → ℝ) :
    realInkRow R c a f (true,false) [] = -qDensity c a R * (f R*f 0) := by
  simp [realInkRow,realActs,pinValue,inkKernel_first,inkProfile,sumLine,inkLine]

theorem realInkJoint_rows (R c a : ℝ) (f : ℝ → ℝ) :
    realInkJoint R c a f inkOrder =
      boxDouble R (qDensity c a) (boxPairAtom R (hardDensity c a) f) +
      boxDouble R (qDensity c a) (rightAtom R (hardDensity c a) f) +
      kernelAct R (fun t ↦ -qDensity c a t) (fun b ↦ -qDensity c a (R-b) * (f b*f (R-b))) -
      qDensity c a R * (f R*f 0) := by
  simp only [inkOrder,realInkJoint,neitherRow,bothRow,secondRow,firstRow]
  ring

end AquilaSpline

end
end

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AquilaSpline

theorem box_integral_full {R : ℝ} {G : ℝ → ℝ} (h : ∀ t ∉ Icc 0 R, G t = 0) :
    (∫ t in Ioo 0 R, G t) = ∫ t, G t := by
  rw [← integral_Icc_eq_integral_Ioo]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero h

theorem kernelAct_signed {R : ℝ} {q F G : ℝ → ℝ} (hq : ∀ x < 0, q x = 0)
    (h0 : F 0 = G 0) (hI : ∀ x ∈ Ioo 0 R, F x = G x)
    (ho : ∀ x, R < x → 0 ≤ x → G x = 0) :
    kernelAct R (fun x ↦ -q x) F = signedEval q G := by
  have he : (∫ x in Ioo 0 R, q x*F x) = ∫ x, q x*G x := by
    rw [setIntegral_congr_fun (g := fun x ↦ q x*G x) measurableSet_Ioo (fun x hx ↦ by rw [hI x hx])]
    apply box_integral_full
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · rw [hq x h,zero_mul]
    · rw [ho x (lt_of_not_ge (fun hR ↦ hx ⟨h,hR⟩)) h,mul_zero]
  simp only [kernelAct,signedEval,h0,neg_mul,integral_neg,he,sub_eq_add_neg]

theorem signedEval_off {q G : ℝ → ℝ} (hq : ∀ x < 0, q x = 0) (hG : ∀ x, 0 ≤ x → G x = 0) :
    signedEval q G = 0 := by
  have he (x : ℝ) : q x*G x = 0 := by
    rcases lt_or_ge x 0 with h | h
    · rw [hq x h,zero_mul]
    · rw [hG x h,mul_zero]
  simp [signedEval,hG 0 le_rfl,he]

theorem boxDouble_signed {R : ℝ} {q : ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    (hq : ∀ x < 0, q x = 0)
    (he : ∀ b d, 0 ≤ b → 0 ≤ d → F b d = G b d)
    (ho : ∀ b d, 0 ≤ b → 0 ≤ d → R < b ∨ R < d → G b d = 0) :
    boxDouble R q F = signedDouble q G := by
  have hB (b : ℝ) (hb : 0 ≤ b) : kernelAct R (fun x ↦ -q x) (F b) = signedEval q (G b) :=
    kernelAct_signed hq (he b 0 hb le_rfl) (fun x hx ↦ he b x hb hx.1.le)
      (fun x hR hx ↦ ho b x hb hx (Or.inr hR))
  exact kernelAct_signed hq (hB 0 le_rfl) (fun b hb ↦ hB b hb.1.le)
    (fun b hR hb ↦ signedEval_off hq (fun d hd ↦ ho b d hb hd (Or.inl hR)))

theorem boxPairAtom_eq {R : ℝ} {u f : ℝ → ℝ} (hu : ∀ x < 0, u x = 0) {b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) :
    boxPairAtom R u f b d = paired R u f b d + leftAtom R u f b d := by
  have he : (∫ x in Ioo 0 R, u x * (u (R-x-b-d) * (f (x+b)*f (x+d)))) =
      paired R u f b d := by
    rw [paired,← box_integral_full (R := R) (G := fun x ↦
      u x*u (R-x-b-d)*(f (x+b)*f (x+d))) (by
        intro x hx
        rcases lt_or_ge x 0 with h | h
        · rw [hu x h,zero_mul,zero_mul]
        · have hh := lt_of_not_ge (fun hR ↦ hx ⟨h,hR⟩)
          rw [hu _ (by linarith : R-x-b-d<0),mul_zero,zero_mul])]
    simp only [mul_assoc]
  rw [boxPairAtom,kernelAct,he,leftAtom]
  simp only [sub_zero,zero_add]
  ring

theorem paired_off_box {R : ℝ} {u f : ℝ → ℝ} (hu : ∀ x < 0, u x = 0) {b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : R < b ∨ R < d) :
    paired R u f b d = 0 := by
  have hbd : R-b-d < 0 := by rcases h with h | h <;> linarith
  have he (x : ℝ) : u x*u (R-x-b-d)*(f (x+b)*f (x+d)) = 0 := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [hu x hx,zero_mul,zero_mul]
    · rw [hu _ (by linarith : R-x-b-d<0),mul_zero,zero_mul]
  simp [paired,he]

theorem atom_pair_fields {u f : ℝ → ℝ} (hu : boundedField u) (hf : boundedField f) (R : ℝ) :
    pairField (leftAtom R u f) ∧ pairField (rightAtom R u f) := by
  obtain ⟨C,hC⟩ := hu.2
  obtain ⟨B,hB⟩ := hf.2
  have hP (x y z : ℝ) : |u x*f y*f z| ≤ C*B*B := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (hC _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))
      (hB _) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hC x)) ((abs_nonneg _).trans (hB y)))
  exact ⟨⟨((hu.1.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
      (hf.1.comp measurable_fst)).mul (hf.1.comp measurable_snd),C*B*B,fun _ _ ↦ hP _ _ _⟩,
    ⟨((hu.1.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
      (hf.1.comp (measurable_const.sub measurable_snd))).mul (hf.1.comp (measurable_const.sub measurable_fst)),
      C*B*B,fun _ _ ↦ hP _ _ _⟩⟩

theorem signedDouble_plus {c a : ℝ} (hc : 0<c) (ha : 0<a) (ha' : a≤1)
    {F G : ℝ → ℝ → ℝ} (hF : pairField F) (hG : pairField G) :
    signedDouble (qDensity c a) F + signedDouble (qDensity c a) G =
      signedDouble (qDensity c a) (fun b d ↦ F b d + G b d) := by
  let μ := absLaw c a
  let : IsFiniteMeasure μ := absLaw_finite hc ha ha'
  let p := fun z : ℝ × ℝ ↦ polarity z.1*polarity z.2
  let FF := fun z : ℝ × ℝ ↦ p z * F z.1 z.2
  let GG := fun z : ℝ × ℝ ↦ p z * G z.1 z.2
  have hi : Integrable FF (μ.prod μ) := hF.polarity.integrable
  have hj : Integrable GG (μ.prod μ) := hG.polarity.integrable
  rw [← eval_prod_polarity hc ha ha' hF.meas hF.bound,← eval_prod_polarity hc ha ha' hG.meas hG.bound,
    ← eval_prod_polarity hc ha ha' (hF.add hG).meas (hF.add hG).bound]
  change (∫ z, FF z ∂μ.prod μ) + (∫ z, GG z ∂μ.prod μ) = _
  rw [← integral_add hi hj]
  exact integral_congr_ae (ae_of_all _ (fun z ↦ (mul_add (p z) _ _).symm))

theorem fourRows_join {c a : ℝ} (hc : 0<c) (ha : 0<a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (hL : MemLp f 2) :
    boxDouble R (qDensity c a) (boxPairAtom R (hardDensity c a) f) +
      boxDouble R (qDensity c a) (rightAtom R (hardDensity c a) f) =
      signedDouble (qDensity c a) (withAtoms R (hardDensity c a) f) := by
  let u := hardDensity c a
  let q := qDensity c a
  have hu (x : ℝ) (hx : x<0) : u x = 0 := by simp [u,hardDensity, not_le_of_gt (hx.trans hc)]
  have hq (x : ℝ) (hx : x<0) : q x = 0 := by simp [q,qDensity,hardDensity,not_le_of_gt (hx.trans hc)]
  have hbd (b d : ℝ) (hb : 0≤b) (hd : 0≤d) (h : R<b ∨ R<d) : u (R-b-d) = 0 :=
    hu _ (by rcases h with h | h <;> linarith)
  have hleft : boxDouble R q (boxPairAtom R u f) =
      signedDouble q (fun b d ↦ paired R u f b d + leftAtom R u f b d) :=
    boxDouble_signed hq (fun _ _ hb hd ↦ boxPairAtom_eq hu hb hd) (fun b d hb hd h ↦ by
      simp [leftAtom,paired_off_box hu hb hd h,hbd b d hb hd h])
  have hright : boxDouble R q (rightAtom R u f) = signedDouble q (rightAtom R u f) :=
    boxDouble_signed hq (fun _ _ _ _ ↦ rfl) (fun b d hb hd h ↦ by simp [rightAtom,hbd b d hb hd h])
  change boxDouble R q (boxPairAtom R u f) + boxDouble R q (rightAtom R u f) = _
  rw [hleft,hright]
  have hU : boundedField u := hard_field hc ha.le ha'
  have hA := atom_pair_fields hU hf R
  exact signedDouble_plus hc ha ha' ((paired_field hU hf hL R).add hA.1) hA.2

theorem squareMass_four_values {c a : ℝ} (hc : 0<c) (ha : 0<a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (hL : MemLp f 2) :
    (squareMass c R a f).toReal = signedDouble (qDensity c a) (withAtoms R (hardDensity c a) f) +
      (∫ b in Ioo 0 R, qDensity c a b*qDensity c a (R-b)*(f b*f (R-b))) -
      2*qDensity c a R*f 0*f R := by
  rw [(squareMass_real_joint hc ha.le ha' R hf).2,realInkJoint_rows,fourRows_join hc ha ha' R hf hL]
  rw [kernelAct]
  simp only [sub_zero,neg_mul]
  ring_nf

theorem squareMass_four_colors {c a : ℝ} (hc : 0<c) (ha : 0<a) (ha' : a≤1) (R : ℝ)
    {f : ℝ → ℝ} (hf : boundedField f) (hL : MemLp f 2) (h0 : f 0 = 0) :
    squareMass c R a f = ENNReal.ofReal (signedDouble (qDensity c a) (withAtoms R (hardDensity c a) f) +
      ∫ b in Ioo 0 R, qDensity c a b*qDensity c a (R-b)*(f b*f (R-b))) := by
  rw [← ENNReal.ofReal_toReal (squareMass_real_joint hc ha.le ha' R hf).1,
    squareMass_four_values hc ha ha' R hf hL,h0,mul_zero,zero_mul,sub_zero]

end AquilaSpline

end
end

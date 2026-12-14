import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowSteps
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpanLimits
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeIndices
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentWindow

section

namespace AquilaSpline
namespace KernelCert

def windowValid (W : ℕ → ℤ → ℕ → ℤ) : Prop :=
  ∀ p < 6, ∀ N n, n ≤ 33 → W p N n = Packed.pack laneBase n (fun r ↦ cumMoment (min 2049 (N-r).toNat) p)

def coeffAt (p a : ℕ) (v y : ℤ) : ℤ :=
  spanSum (fun d ↦ d^a*cumMoment (cutCount (d*4194304-v) y) p)

def laneColumn (W : ℕ → ℤ → ℕ → ℤ) (n p a : ℕ) (v y e : ℤ) : ℤ :=
  spanSum (fun d ↦ d^a*stepWindowWith W p (d*4194304-v) y e n)

theorem span_pack_swap (a n : ℕ) (F : ℤ → ℕ → ℤ) :
    spanSum (fun d ↦ d^a*Packed.pack laneBase n (F d)) =
      Packed.pack laneBase n (fun r ↦ spanSum (fun d ↦ d^a*F d r)) := by
  rw [pack_span]
  congr 1
  funext d
  rw [Packed.pack_mul]

theorem laneColumn_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32*e ≤ y) :
    Packed.centeredDigit laneBase (laneColumn W n p a v y e) r = coeffAt p a (v+(y+e)*r) y := by
  unfold laneColumn
  simp_rw [stepWindow_correct W hW hp hn _ hy he hE]
  rw [span_pack_swap,Packed.centeredDigit_pack (by decide : 1 < laneBase) hr]
  · unfold coeffAt
    congr 1
    funext d
    rw [show d*4194304-v-(y+e)*r = d*4194304-(v+(y+e)*r) by ring]
  · intro i _
    exact span_column_bound ha (fun _ ↦ cumMoment_bound _ hp)

def fiveField (v y : ℤ) (C : ℕ → ℕ → ℤ) : ℤ :=
  -(Fit.evalFive 4194304 v (C 0)-
    5*y*(C 1 4*4194304^4-C 1 3*(4*4194304^3*v)+C 1 2*(6*4194304^2*v^2)-
      C 1 1*(4*4194304*v^3)+C 1 0*v^4)+
    10*y^2*(C 2 3*4194304^3-C 2 2*(3*4194304^2*v)+C 2 1*(3*4194304*v^2)-C 2 0*v^3)-
    10*y^3*(C 3 2*4194304^2-C 3 1*(2*4194304*v)+C 3 0*v^2)+
    5*y^4*(C 4 1*4194304-C 4 0*v)-y^5*C 5 0)

theorem fiveField_congr (v y : ℤ) {C D : ℕ → ℕ → ℤ}
    (h : ∀ p a, p+a ≤ 5 → C p a = D p a) : fiveField v y C = fiveField v y D := by
  unfold fiveField Fit.evalFive
  simp only [h _ _ (by decide : 0+0 ≤ 5),h _ _ (by decide : 0+1 ≤ 5),h _ _ (by decide : 0+2 ≤ 5),
    h _ _ (by decide : 0+3 ≤ 5),h _ _ (by decide : 0+4 ≤ 5),h _ _ (by decide : 0+5 ≤ 5),
    h _ _ (by decide : 1+0 ≤ 5),h _ _ (by decide : 1+1 ≤ 5),h _ _ (by decide : 1+2 ≤ 5),
    h _ _ (by decide : 1+3 ≤ 5),h _ _ (by decide : 1+4 ≤ 5),h _ _ (by decide : 2+0 ≤ 5),
    h _ _ (by decide : 2+1 ≤ 5),h _ _ (by decide : 2+2 ≤ 5),h _ _ (by decide : 2+3 ≤ 5),
    h _ _ (by decide : 3+0 ≤ 5),h _ _ (by decide : 3+1 ≤ 5),h _ _ (by decide : 3+2 ≤ 5),
    h _ _ (by decide : 4+0 ≤ 5),h _ _ (by decide : 4+1 ≤ 5),h _ _ (by decide : 5+0 ≤ 5)]

theorem fastTerm_five (x : ℤ) {y : ℤ} (hy : 0 < y) :
    fastTerm 5 x y = momentPoly 5 x y (cumMoment (cutCount x y)) := by
  rw [fastTerm_correct (fun _ h ↦ corrTable_eq h) (Or.inr rfl) _ hy,← cut_moment_poly (Or.inr rfl) _ hy]
  unfold momentPoly
  simp only [OfNat.ofNat_ne_one,ite_false,Fit.evalFive]
  have h (p : ℕ) (hp : p < 6) := cumMoment_correct (fun _ hh ↦ corrTable_eq hh) (cutCount_le x y) hp
  norm_num [h]

theorem fiveField_column (l t : ℤ) (hy : 0 < 4*(l/16)) :
    fiveField (4*t) (4*(l/16)) (fun p a ↦ coeffAt p a (4*t) (4*(l/16))) = fastSpec 5 l t := by
  unfold fastSpec fiveField Fit.evalFive coeffAt
  simp_rw [spanSum_pairs,fastTerm_five _ hy]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentPoly,OfNat.ofNat_ne_one,ite_false,Fit.evalFive]
  norm_num
  ring

end KernelCert
end AquilaSpline

end

section

namespace AquilaSpline
namespace KernelCert

def forceNat {α : Type*} (n : ℕ) (F : ℕ → α) : α :=
  match n with
  | 0 => F 0
  | k+1 => F (k+1)

def forceInt {α : Type*} (z : ℤ) (F : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNat n (fun k ↦ F (.ofNat k))
  | .negSucc n => forceNat n (fun k ↦ F (.negSucc k))

theorem forceNat_eq {α : Type*} (n : ℕ) (F : ℕ → α) : forceNat n F = F n := by cases n <;> rfl

theorem forceInt_eq {α : Type*} (z : ℤ) (F : ℤ → α) : forceInt z F = F z := by
  cases z <;> simp only [forceInt,forceNat_eq]

structure SixCols where
  z0 : ℤ
  z1 : ℤ
  z2 : ℤ
  z3 : ℤ
  z4 : ℤ
  z5 : ℤ

def SixCols.component (S : SixCols) : ℕ → ℤ
  | 0 => S.z0
  | 1 => S.z1
  | 2 => S.z2
  | 3 => S.z3
  | 4 => S.z4
  | 5 => S.z5
  | _ => 0

def sixZero : SixCols := ⟨0,0,0,0,0,0⟩

def addWindow (v d : ℤ) (A : SixCols) : SixCols :=
  ⟨A.z0+v,A.z1+v*d,A.z2+v*d^2,A.z3+v*d^3,A.z4+v*d^4,A.z5+v*d^5⟩

def foldColumns (g : ℤ → ℤ) : List (ℤ×ℤ) → SixCols → SixCols
  | [], acc => acc
  | (d,w)::xs, acc => forceInt (w*g d) (fun v ↦ foldColumns g xs (addWindow v d acc))

theorem sixZero_component {a : ℕ} (ha : a < 6) : sixZero.component a = 0 := by
  interval_cases a <;> rfl

theorem addWindow_component {a : ℕ} (ha : a < 6) (v d : ℤ) (A : SixCols) :
    (addWindow v d A).component a = A.component a+v*d^a := by
  interval_cases a <;> simp [SixCols.component,addWindow]

theorem foldColumns_component (g : ℤ → ℤ) (L : List (ℤ×ℤ)) (A : SixCols) {a : ℕ} (ha : a < 6) :
    (foldColumns g L A).component a = A.component a+(L.map (fun z ↦ z.2*(z.1^a*g z.1))).sum := by
  induction L generalizing A with
  | nil => simp [foldColumns]
  | cons z xs ih =>
    rcases z with ⟨d,w⟩
    rw [foldColumns,forceInt_eq,ih,addWindow_component ha]
    simp only [List.map_cons,List.sum_cons]
    ring

def forceSix {α : Type*} (S : SixCols) (F : SixCols → α) : α :=
  match S with
  | ⟨a,b,c,d,e,f⟩ =>
    forceInt a (fun p ↦ forceInt b (fun q ↦ forceInt c (fun r ↦ forceInt d (fun s ↦
    forceInt e (fun t ↦ forceInt f (fun u ↦ F ⟨p,q,r,s,t,u⟩))))))

theorem forceSix_eq {α : Type*} (S : SixCols) (F : SixCols → α) : forceSix S F = F S := by
  cases S
  simp [forceSix,forceInt_eq]

def rowOfCols (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) : SixCols :=
  foldColumns (fun d ↦ stepWindowWith W p (d*4194304-v) y e n) spanPairs sixZero

theorem rowOfCols_component (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) {a : ℕ} (ha : a < 6) :
    (rowOfCols W n p v y e).component a = laneColumn W n p a v y e := by
  rw [rowOfCols,foldColumns_component _ _ _ ha,sixZero_component ha,zero_add]
  rfl

def selectCols (a b c d e f : SixCols) : ℕ → SixCols
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def withColumns {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : α :=
  let R := fun p ↦ rowOfCols W n p v y e
  forceSix (R 0) (fun a ↦ forceSix (R 1) (fun b ↦ forceSix (R 2) (fun c ↦
  forceSix (R 3) (fun d ↦ forceSix (R 4) (fun e ↦ forceSix (R 5) (fun f ↦
  F (fun p ↦ (selectCols a b c d e f p).component)))))))

def actualCols (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ) (p a : ℕ) : ℤ :=
  (rowOfCols W n (min p 5) v y e).component a

theorem withColumns_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : withColumns W n v y e F = F (actualCols W n v y e) := by
  simp only [withColumns,forceSix_eq]
  apply congrArg F
  funext p a
  by_cases hp : p < 5
  · interval_cases p <;> rfl
  · have hy : min p 5 = 5 := min_eq_right (by omega)
    unfold actualCols
    rw [hy]
    obtain ⟨m,hm⟩ : ∃ m : ℕ, p=m+5 := ⟨p-5,by omega⟩
    subst p
    rfl

theorem actualCols_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32*e ≤ y) :
    Packed.centeredDigit laneBase (actualCols W n v y e p a) r = coeffAt p a (v+(y+e)*r) y := by
  rw [actualCols,min_eq_left (by omega),rowOfCols_component _ _ _ _ _ _ (by omega)]
  exact laneColumn_digit W hW hn hp ha hr v hy he hE

end KernelCert
end AquilaSpline

end

section

namespace AquilaSpline
namespace KernelCert

def ofColumns (s y : ℤ) (E O : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  let A := if j % 2=0 then E else O
  fiveField (4*(s*j)) y (fun p a ↦ Packed.centeredDigit laneBase (A p a) (j/2))

def listValues {α : Type*} (f : ℕ → ℤ) (F : List ℤ → α) : ℕ → List ℤ → α
  | 0, L => F L
  | n+1, L => forceInt (f n) (fun z ↦ listValues f F n (z::L))

theorem listValues_eq {α : Type*} (f : ℕ → ℤ) (F : List ℤ → α) (n : ℕ) (L : List ℤ) :
    listValues f F n L = F ((List.range n).map f ++ L) := by
  induction n generalizing L with
  | zero => simp [listValues]
  | succ n ih => rw [listValues,forceInt_eq,ih,List.range_succ,List.map_append,List.append_assoc]; rfl

def withGramSide {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (l S : ℤ) (F : (ℕ → ℤ) → α) : α :=
  let s := S/32
  let y := 4*(l/16)
  let e := 8*s-y
  withColumns W 33 0 y e (fun E ↦ withColumns W 32 (4*s) y e (fun O ↦
    listValues (ofColumns s y E O) (fun L ↦ F (fun j ↦ L[j]?.getD 0)) 65 []))

def sideFits (l S : ℤ) : Prop := 0 < 4*(l/16) ∧ 0 ≤ 8*(S/32)-4*(l/16) ∧
  32*(8*(S/32)-4*(l/16)) ≤ 4*(l/16)

theorem ofColumns_eval (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) (l s : ℤ)
    {y e : ℤ} (hy' : y=4*(l/16)) (he' : e=8*s-y) (hy : 0 < y) (he : 0 ≤ e) (hE : 32*e ≤ y)
    {j : ℕ} (hj : j < 65) :
    ofColumns s y (actualCols W 33 0 y e) (actualCols W 32 (4*s) y e) j = fastSpec 5 l (s*j) := by
  unfold ofColumns
  rw [← fiveField_column _ _ (hy' ▸ hy)]
  rw [← hy']
  apply fiveField_congr
  intro p a hpa
  have hp : p < 6 := by omega
  have ha : a ≤ 5 := by omega
  by_cases hb : j % 2 = 0
  · rw [if_pos hb,actualCols_digit W hW (by decide : 33 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j:ℤ) = 2*(j/2:ℕ) := by exact_mod_cast (show j=2*(j/2) by omega)
    rw [show 0+(y+e)*(j/2:ℕ) = 4*(s*(j:ℤ)) by rw [he',hd]; ring]
  · rw [if_neg hb,actualCols_digit W hW (by decide : 32 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j:ℤ) = 2*(j/2:ℕ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
    rw [show 4*s+(y+e)*(j/2:ℕ) = 4*(s*(j:ℤ)) by rw [he',hd]; ring]

theorem withGramSide_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    (l S : ℤ) (hf : sideFits l S) (F : (ℕ → ℤ) → α) :
    withGramSide W l S F = F (fun j ↦ if j < 65 then fastSpec 5 l ((S/32)*j) else 0) := by
  obtain ⟨hy,he,hE⟩ := hf
  simp only [withGramSide,withColumns_eq,listValues_eq,List.append_nil]
  apply congrArg F
  funext j
  by_cases h : j < 65
  · rw [if_pos h,List.getElem?_eq_getElem (by simpa using h),Option.getD_some,List.getElem_map,
      List.getElem_range]
    exact ofColumns_eval W hW _ _ rfl rfl hy he hE h
  · rw [if_neg h,List.getElem?_eq_none (by simpa using (le_of_not_gt h)),Option.getD_none]

end KernelCert
end AquilaSpline

end

section

noncomputable section

namespace AquilaSpline
namespace KernelCert

open NodeCert

def combGram (K : ℕ → ℤ) (j : ℕ) : ℤ :=
  4*(K 0-K j-K 32)+2*(K (32-j)+K (32+j))

def batchField (K : ℕ → ℤ) (l h S : ℤ) (cap j : ℕ) : ℕ :=
  let v := sampleV S j
  sizeTick l h S v 2 (sampleTick 5 l S v 2 false) (sampleTick 1 l S v 2 false)
    (rootTick (combGram K j) (rawNormDen 5 true)) cap

def batchSide (W : ℕ → ℤ → ℕ → ℤ) (l h S : ℤ) : ℕ :=
  withGramSide W l S (fun K ↦ forceNat (capTick l) (fun cap ↦
    hatTick (fun j ↦ batchField K l h S cap j)))

theorem sampleV_distribute {S : ℤ} (hd : 32 ∣ S) (j : ℕ) : sampleV S j = (S/32)*j := by
  have h := Int.ediv_mul_cancel hd
  have h' : S*j = ((S/32)*j)*32 := by linear_combination j * (-h)
  rw [sampleV,h',Int.mul_ediv_cancel _ (by decide : (32:ℤ) ≠ 0)]

theorem batch_comb {l S : ℤ} (hd : 32 ∣ S) {j : ℕ} (hj : j < 33) :
    combGram (fun i ↦ if i < 65 then fastSpec 5 l (S/32*i) else 0) j =
      rawNormNum 5 l S (sampleV S j) 2 true := by
  have h := Int.ediv_mul_cancel hd
  have hj₀ : j ≤ 32 := by omega
  let K := fun i : ℕ ↦ if i < 65 then fastSpec 5 l (S/32*i) else 0
  have hK (i : ℕ) (hi : i < 65) : K i = fastSpec 5 l (S/32*i) := if_pos hi
  change combGram K j = 4*(fastSpec 5 l 0-fastSpec 5 l (sampleV S j)-fastSpec 5 l S)+
    2*(fastSpec 5 l (S-sampleV S j)+fastSpec 5 l (S+sampleV S j))
  have hm : S/32*((32-j:ℕ):ℤ) = S-sampleV S j := by
    rw [Nat.cast_sub hj₀,sampleV_distribute hd,mul_sub]
    norm_num
    rw [h]
  have hp : S/32*((32+j:ℕ):ℤ) = S+sampleV S j := by
    rw [Nat.cast_add,sampleV_distribute hd,mul_add]
    norm_num
    rw [h]
  rw [combGram,hK 0 (by decide),hK j (by omega),hK 32 (by decide),hK (32-j) (by omega),
    hK (32+j) (by omega),hm,hp,sampleV_distribute hd]
  simp only [Nat.cast_zero,mul_zero,Nat.cast_ofNat,h]

theorem batchSide_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {l h S : ℤ}
    (hf : sideFits l S) (hd : 32 ∣ S) : batchSide W l h S = sideTick l h S := by
  rw [batchSide,withGramSide_eq W hW _ _ hf,forceNat_eq,sideTick,hatTick,hatTick]
  apply congrArg (fun a ↦ ceilDiv a normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  unfold batchField fieldTick
  have hg := batch_comb (l := l) hd (Finset.mem_range.mp hj)
  rw [hg]
  rfl

def rowFitsCheck (k : ℕ) : Prop :=
  sideFits (gridInt k) (gridInt k) ∧ sideFits (gridInt k) (gridInt (k+1))

instance rowFitsDec (k : ℕ) : Decidable (rowFitsCheck k) := by unfold rowFitsCheck sideFits; infer_instance

theorem rowFits_all : ∀ k : Fin 456, rowFitsCheck k.val := by decide +kernel

theorem batchLeft_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 456) :
    batchSide W (gridInt k) (gridInt (k+1)) (gridInt k) = calcLeft k :=
  batchSide_eq W hW (rowFits_all ⟨k,hk⟩).1 (gridInt_dvd k)

theorem batchRight_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 456) :
    batchSide W (gridInt k) (gridInt (k+1)) (gridInt (k+1)) = calcRight k :=
  batchSide_eq W hW (rowFits_all ⟨k,hk⟩).2 (gridInt_dvd (k+1))

end KernelCert
end AquilaSpline

end
end

section

namespace AquilaSpline
namespace KernelCert

open NodeCert

theorem window_verified : windowValid packedMomentWindow := fun _ hp N _ hn ↦ packedMomentWindow_correct hp N hn

noncomputable def sidePairTest (k : ℕ) : Bool :=
  decide (batchSide packedMomentWindow (gridInt k) (gridInt (k+1)) (gridInt k) ≤ Mesh.leftTick k) &&
    decide (batchSide packedMomentWindow (gridInt k) (gridInt (k+1)) (gridInt (k+1)) ≤ Mesh.rightTick k)

theorem sidePair_true {k : ℕ} (hk : k < 456) (hi : sidePairTest k = true) :
    calcLeft k ≤ Mesh.leftTick k ∧ calcRight k ≤ Mesh.rightTick k := by
  have ht := Bool.and_eq_true_iff.mp hi
  exact ⟨(batchLeft_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.1),
    (batchRight_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.2)⟩

end KernelCert
end AquilaSpline

end

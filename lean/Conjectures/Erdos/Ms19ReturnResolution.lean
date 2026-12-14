import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace ReturnCode
open Primrec Polynomial

abbrev Z := ℕ × ℕ
abbrev W := List Z

def diff (a : Z) : ℤ := a.1 - (a.2 : ℤ)
def plus (a b : Z) : Z := (a.1+b.1,a.2+b.2)
def times (a b : Z) : Z := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

theorem diff_plus (a b : Z) : diff (plus a b) = diff a + diff b := by
  simp only [diff,plus,Nat.cast_add]
  ring

theorem diff_times (a b : Z) : diff (times a b) = diff a * diff b := by
  simp only [diff,times,Nat.cast_add,Nat.cast_mul]
  ring

theorem diff_prim : Primrec diff := by
  apply Primrec.encode_iff.mp
  apply (Primrec.ite (nat_le.comp snd fst)
    (nat_double.comp (nat_sub.comp fst snd))
    (nat_double_succ.comp (pred.comp (nat_sub.comp snd fst)))).of_eq
  intro p
  split
  next h =>
    have e : diff p = Int.ofNat (p.1-p.2) := by
      change diff p = ((p.1-p.2 : ℕ) : ℤ)
      unfold diff; omega
    rw [e]
    rfl
  next h =>
    have e : diff p = Int.negSucc (p.2-p.1).pred := by
      rw [Int.negSucc_eq,Nat.pred_eq_sub_one]
      unfold diff; omega
    rw [e]
    rfl

theorem plus_prim : Primrec₂ plus :=
  Primrec₂.mk (pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (nat_add.comp (snd.comp fst) (snd.comp snd)))

theorem times_prim : Primrec₂ times :=
  Primrec₂.mk (pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd))))

def add (p q : W) : W := (List.range (p.length+q.length)).map
  fun i => plus (p.getD i (0,0)) (q.getD i (0,0))

def mul (p q : W) : W :=
  p.foldr (fun a t => add (q.map (times a)) ((0,0)::t)) []

theorem add_prim : Primrec₂ add := by
  unfold add
  apply Primrec₂.mk
  apply list_map (list_range.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd)))
  exact Primrec₂.mk (plus_prim.comp
    ((list_getD (0,0)).comp (fst.comp fst) snd)
    ((list_getD (0,0)).comp (snd.comp fst) snd))

theorem mul_prim : Primrec₂ mul := by
  unfold mul
  apply Primrec₂.mk
  apply list_foldr (h:=fun (p:W × W) (v:Z × W) => add (p.2.map (times v.1)) ((0,0)::v.2)) fst (const [])
  apply Primrec₂.mk
  apply add_prim.comp _ (list_cons.comp (const (0,0)) (snd.comp snd))
  apply list_map (snd.comp fst)
  exact Primrec₂.mk (times_prim.comp (fst.comp (snd.comp fst)) snd)

noncomputable def pol (p : W) : ℤ[X] := ofCoeffList (p.map diff)

theorem coeff (p : W) (i : ℕ) : (pol p).coeff i = diff (p.getD i (0,0)) := by
  simp only [pol,coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases p[i]? <;> rfl

theorem pol_add (p q : W) : pol (add p q) = pol p + pol q := by
  ext i
  rw [coeff,coeff_add,coeff,coeff]
  by_cases hi : i < p.length+q.length
  · simp [add,List.getD_eq_getElem?_getD,hi,diff_plus]
  · have hp : p.length ≤ i := by omega
    have hq : q.length ≤ i := by omega
    simp [add,List.getD_eq_getElem?_getD,hi,hp,hq,diff]

theorem pol_mul (p q : W) : pol (mul p q) = pol p * pol q := by
  induction p with
  | nil => simp [pol,mul]
  | cons a p ih =>
    have h : pol (q.map (times a)) = C (diff a) * pol q := by
      rw [pol,pol,List.map_map]
      rw [← ofCoeffList_map_mul,List.map_map]
      simp only [Function.comp_def,diff_times]
    change pol (add (q.map (times a)) ((0,0)::mul p q)) = _
    rw [pol_add,h]
    have hz (w : W) : pol ((0,0)::w) = X*pol w := by
      simp [pol,ofCoeffList_cons,diff]
    rw [hz,ih]
    change _ = ofCoeffList (diff a::p.map diff) * pol q
    rw [ofCoeffList_cons,add_mul,mul_assoc]
    rfl

end ReturnCode

namespace ReturnCode
open Primrec Polynomial

def alphabet (B : ℕ) : W :=
  (List.range (B+1)).flatMap fun a => (List.range (B+1)).map fun b => (a,b)

def words (B n : ℕ) : List W :=
  n.rec (motive:=fun _ => List W) [[]]
    fun _ ps => (alphabet B).flatMap (fun a => ps.map (fun p => a::p))

def blank (p : W) : Bool := p.all fun a => decide (a.1=a.2)

theorem alphabet_prim : Primrec alphabet := by
  unfold alphabet
  apply list_flatMap (list_range.comp succ)
  apply Primrec₂.mk
  apply list_map (list_range.comp (succ.comp fst))
  exact Primrec₂.mk (pair (snd.comp fst) snd)

theorem words_prim : Primrec₂ words := by
  unfold words
  apply nat_rec (g:=fun (b:ℕ) (z:ℕ × List W) =>
    (alphabet b).flatMap (fun a => z.2.map (fun p => a::p))) (const [[]])
  apply Primrec₂.mk
  apply list_flatMap (alphabet_prim.comp fst)
  apply Primrec₂.mk
  apply list_map (snd.comp (snd.comp fst))
  exact Primrec₂.mk (list_cons.comp (snd.comp fst) snd)

theorem blank_prim : Primrec blank :=
  list_all (p:=fun (_:W) (a:Z) => decide (a.1=a.2)) Primrec.id
    (Primrec₂.mk (Primrec.eq.comp (fst.comp snd) (snd.comp snd)).decide)

theorem blank_iff (p : W) : blank p = true ↔ pol p = 0 := by
  induction p with
  | nil => simp [blank,pol]
  | cons a p ih =>
    have hp : pol (a::p) = C (diff a) + X*pol p := by
      simp only [pol,List.map_cons,ofCoeffList_cons]
    have hb : blank (a::p) = (decide (a.1=a.2) && blank p) := rfl
    rw [hb,Bool.and_eq_true,decide_eq_true_eq,ih,hp]
    constructor
    · rintro ⟨h,h'⟩
      simp [diff,h,h']
    · intro h
      have ha : diff a = 0 := by
        have hh := congrArg (fun q : ℤ[X] => q.coeff 0) h
        simpa using hh
      rw [ha,map_zero,zero_add] at h
      exact ⟨by unfold diff at ha; omega,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

theorem cover (B : ℕ) (l : List ℤ) (hb : ∀ a ∈ l, |a| ≤ (B:ℤ)) :
    ∃ p ∈ words B l.length, p.map diff = l := by
  induction l with
  | nil => exact ⟨[],by simp [words],rfl⟩
  | cons a l ih =>
    have ha := abs_le.mp (hb a List.mem_cons_self)
    obtain ⟨p,hp,h⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
    let u : Z := (a.toNat,(-a).toNat)
    have hu : u ∈ alphabet B := by
      apply List.mem_flatMap.mpr
      exact ⟨a.toNat,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨(-a).toNat,List.mem_range.mpr (by omega),rfl⟩⟩
    have e : diff u = a := by unfold diff u; dsimp; omega
    refine ⟨u::p,?_,by rw [List.map_cons,h,e]⟩
    change u::p ∈ (alphabet B).flatMap (fun v => (words B l.length).map (fun q => v::q))
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

theorem covers {B D : ℕ} (P : ℤ[X]) (hd : P.natDegree ≤ D)
    (hb : ∀ j, |P.coeff j| ≤ (B:ℤ)) :
    ∃ w ∈ words B (D+1), pol w = P := by
  let l := (List.range (D+1)).map P.coeff
  have hh : ∀ a ∈ l, |a| ≤ (B:ℤ) := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact hb j
  obtain ⟨p,hp',he⟩ := cover B l hh
  rw [show l.length = D+1 by simp [l]] at hp'
  have hpol : pol p = P := by
    rw [pol,he]
    ext i
    rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD]
    by_cases hi : i < D+1
    · simp [l,hi]
    · rw [List.getElem?_eq_none (by simp [l]; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  exact ⟨p,hp',hpol⟩

end ReturnCode

namespace ReturnCode
open Primrec Polynomial

theorem allprim {α β : Type} [Primcodable α] [Primcodable β]
    {P : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (hp : PrimrecPred fun t : α × β => P t.1 t.2) :
    PrimrecPred fun x => ∀ a ∈ l x, P x a := by
  have h : PrimrecRel P := hp
  exact h.swap.forall_mem_list.comp hl Primrec.id

theorem prim_imp {α : Type} [Primcodable α] {P Q : α → Prop}
    (hp : PrimrecPred P) (hq : PrimrecPred Q) : PrimrecPred fun x => P x → Q x :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

def fromInt (n : ℤ) : Z := if (Encodable.encode n).bodd then
  (0,(Encodable.encode n).div2+1) else ((Encodable.encode n).div2,0)

theorem fromInt_prim : Primrec fromInt :=
  Primrec.ite (Primrec.eq.comp (nat_bodd.comp Primrec.encode) (const true))
    (pair (const 0) (succ.comp (nat_div2.comp Primrec.encode)))
    (pair (nat_div2.comp Primrec.encode) (const 0))

theorem diff_fromInt (n : ℤ) : diff (fromInt n) = n := by
  cases n with
  | ofNat a =>
    have e : Encodable.encode (Int.ofNat a) = Nat.bit false a := rfl
    rw [fromInt,e,Nat.bodd_bit,Nat.div2_bit]; simp [diff]
  | negSucc a =>
    have e : Encodable.encode (Int.negSucc a) = Nat.bit true a := rfl
    rw [fromInt,e,Nat.bodd_bit,Nat.div2_bit]; simp [diff,Int.negSucc_eq,add_comm]

def input (l : List ℤ) := l.map fromInt

theorem input_prim : Primrec input :=
  list_map (g:=fun _ => fromInt) Primrec.id (Primrec₂.mk (fromInt_prim.comp snd))

theorem input_spec (l : List ℤ) : (input l).map diff = l := by
  simp [input,List.map_map,Function.comp_def,diff_fromInt]

theorem pol_single (a : Z) : pol [a] = C (diff a) := by
  simp [pol,ofCoeffList_cons]

theorem pol_zero : PrimrecPred fun p : W => pol p = 0 :=
  (Primrec.eq.comp blank_prim (const true)).of_eq blank_iff

theorem pol_eq : PrimrecRel fun p q : W => pol p = pol q := by
  apply (pol_zero.comp (add_prim.comp (fst (α:=W) (β:=W))
    (mul_prim.comp (const [(0,1)]) snd))).of_eq
  intro t
  rw [pol_add,pol_mul,pol_single,show diff (0,1) = -1 from rfl,map_neg,map_one,
    neg_one_mul,← sub_eq_add_neg,sub_eq_zero]

theorem pol_unit : PrimrecPred fun p : W => IsUnit (pol p) := by
  apply ((pol_eq.comp Primrec.id (const [(1,0)])).or
    (pol_eq.comp Primrec.id (const [(0,1)]))).of_eq
  intro p
  rw [Polynomial.isUnit_iff,pol_single,pol_single,show diff (0,1) = -1 from rfl,
    show diff (1,0) = 1 from rfl]
  constructor
  · rintro (h|h)
    · exact ⟨1,isUnit_one,h.symm⟩
    · exact ⟨-1,isUnit_one.neg,h.symm⟩
  · rintro ⟨a,ha,e⟩; change pol p = _ ∨ pol p = _; rw [← e]
    rcases Int.isUnit_iff.mp ha with rfl|rfl <;> simp

theorem pol_nonconst : PrimrecPred fun p : W => (pol p).natDegree ≠ 0 := by
  apply PrimrecPred.not
  apply (pol_eq.comp Primrec.id (list_cons.comp ((list_getD (0,0)).comp Primrec.id (const 0))
    (const []))).of_eq
  intro p
  rw [pol_single,← coeff,eq_C_coeff_zero_iff_natDegree_eq_zero]
  rfl

def weight (p : W) : ℕ := p.foldr (fun v n => v.1+v.2+n) 0

theorem weight_prim : Primrec weight :=
  list_foldr (h:=fun (_:W) (v:Z × ℕ) => v.1.1+v.1.2+v.2)
    Primrec.id (const 0) (Primrec₂.mk (nat_add.comp
      (nat_add.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))) (snd.comp snd)))

theorem coeff_weight (p : W) (i : ℕ) : |(pol p).coeff i| ≤ (weight p : ℤ) := by
  rw [coeff]
  induction p generalizing i with
  | nil => simp [weight,List.getD_eq_getElem?_getD,diff]
  | cons v p ih =>
    have e : weight (v::p) = v.1+v.2+weight p := rfl
    rw [e]
    cases i with
    | zero =>
      change |diff v| ≤ _
      unfold diff
      rw [abs_le]
      omega
    | succ i =>
      change |diff (p.getD i (0,0))| ≤ _
      have h := ih i
      omega

theorem degree_le (p : W) : (pol p).natDegree ≤ p.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [coeff,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : p.length ≤ n),diff]

theorem exists_code (P : ℤ[X]) : ∃ p : W, pol p = P := by
  refine ⟨input ((List.range (P.natDegree+1)).map P.coeff),?_⟩
  rw [pol,input_spec]
  ext i
  rw [coeff_ofCoeffList,List.getD_eq_getElem?_getD]
  by_cases hi : i < P.natDegree+1
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

end ReturnCode

namespace ReturnCode
open Primrec Polynomial

def pool (p : W) := words (2^p.length * ((p.length+1)*weight p)) (p.length+1)

theorem pool_prim : Primrec pool := by
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact words_prim.comp (nat_mul.comp (hp.comp (const 2) list_length)
    (nat_mul.comp (succ.comp list_length) weight_prim)) (succ.comp list_length)

theorem measure_bound (p : W) :
    ((pol p).map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((p.length:ℝ)+1) * weight p := by
  let f := (pol p).map (Int.castRingHom ℂ)
  refine f.mahlerMeasure_le_sum_norm_coeff.trans ?_
  rw [Polynomial.sum_def]
  have hr : f.support ⊆ Finset.range (p.length+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans
      (natDegree_map_le.trans (degree_le p))))
  calc
    _ ≤ ∑ _i ∈ f.support, (weight p:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [f]
      rw [coeff_map,Int.coe_castRingHom]
      dsimp only
      norm_cast
      exact coeff_weight p i
    _ ≤ ∑ _i ∈ Finset.range (p.length+1), (weight p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hr (by intros; positivity)
    _ = _ := by simp

theorem factor_mem (p : W) (hp : pol p ≠ 0) (A : ℤ[X]) (ha : A ∣ pol p) :
    ∃ a ∈ pool p, pol a = A := by
  have hd := (natDegree_le_of_dvd ha hp).trans (degree_le p)
  obtain ⟨B,h⟩ := ha
  have hb : B ≠ 0 := fun e => hp (by rw [h,e,mul_zero])
  apply covers A hd
  intro i
  have hh := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (A.map (Int.castRingHom ℂ)) _ (one_le_mahlerMeasure_of_ne_zero hb)
  rw [← Polynomial.map_mul,← h,coeff_map,Int.coe_castRingHom] at hh
  have he := (Nat.choose_le_two_pow (A.map (Int.castRingHom ℂ)).natDegree i).trans
     (Nat.pow_le_pow_right (by decide : 0 < 2) ((natDegree_map_le (f := Int.castRingHom ℂ)).trans hd))
  have hv := hh.trans (mul_le_mul (Nat.cast_le.mpr he)
    (measure_bound p) (mahlerMeasure_nonneg _) (Nat.cast_nonneg _))
  dsimp only at hv
  norm_cast at hv

def good (p : W) := (pol p).natDegree ≠ 0 ∧ Irreducible (pol p)

theorem good_prim : PrimrecPred good := by
  have hl : PrimrecPred fun p : W => ∀ a ∈ pool p, ∀ b ∈ pool p,
      pol p = pol a * pol b → IsUnit (pol a) ∨ IsUnit (pol b) := by
    apply allprim pool_prim
    apply allprim (pool_prim.comp fst)
    apply prim_imp _ ((pol_unit.comp (snd.comp fst)).or (pol_unit.comp snd))
    apply (pol_eq.comp (fst.comp fst) (mul_prim.comp (snd.comp fst) snd)).of_eq
    intro p
    rw [pol_mul]
  refine (pol_nonconst.and hl).of_eq ?_
  intro p
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun hu => hn (natDegree_eq_zero_of_isUnit hu),?_⟩
    intro a b he
    have hp : pol p ≠ 0 := by intro e; exact hn (by rw [e,natDegree_zero])
    obtain ⟨a',ha,rfl⟩ := factor_mem p hp a ⟨b,he⟩
    obtain ⟨b',hb,rfl⟩ := factor_mem p hp b ⟨_,he.trans (mul_comm _ _)⟩
    exact h a' ha b' hb he
  · exact fun ⟨hn,h⟩ => ⟨hn,fun _ _ _ _ he => h.2 he⟩

theorem good_irred {p : W} (h : good p) :
    Irreducible ((pol p).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (h.2.isPrimitive h.1)).mp h.2

end ReturnCode

namespace ReturnCode
open Primrec MvPolynomial

abbrev Ix := Fin 3
abbrev V := MvPolynomial Ix ℚ
abbrev E := ℕ × ℕ × ℕ
abbrev Term := Z × E
abbrev Raw := List Term
abbrev Form := ℕ × Raw

noncomputable def ex (d : E) : Ix →₀ ℕ :=
  Finsupp.single 0 d.1 + Finsupp.single 1 d.2.1 + Finsupp.single 2 d.2.2

theorem ex_eq (d e : E) : ex d = ex e ↔ d = e := by
  refine ⟨fun h => ?_,congrArg ex⟩
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  simp [ex] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

def tmul (a b : Term) : Term :=
  (times a.1 b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)

def rmul (p q : Raw) : Raw := p.flatMap (fun a => q.map (tmul a))

noncomputable def mon (a : Term) : V := monomial (ex a.2) (diff a.1 : ℚ)
noncomputable def raw (p : Raw) : V := (p.map mon).sum

theorem mon_eq (a : Term) :
    mon a = C (diff a.1 : ℚ) * X 0 ^ a.2.1 * X 1 ^ a.2.2.1 * X 2 ^ a.2.2.2 := by
  simp only [mon,C_apply,X_pow_eq_monomial,monomial_mul_monomial,zero_add,mul_one,ex]

theorem mon_tmul (a b : Term) : mon (tmul a b) = mon a * mon b := by
  simp only [mon_eq,tmul,diff_times,Int.cast_mul,map_mul,pow_add]
  ring

theorem raw_nil : raw [] = 0 := rfl

theorem raw_cons (a : Term) (p : Raw) : raw (a::p) = mon a + raw p := by
  simp [raw]

theorem raw_append (p q : Raw) : raw (p ++ q) = raw p + raw q := by
  simp [raw]

theorem raw_rmul (p q : Raw) : raw (rmul p q) = raw p * raw q := by
  have h (a : Term) : raw (q.map (tmul a)) = mon a * raw q := by
    induction q with
    | nil => simp [raw_nil]
    | cons b q ih => rw [List.map_cons,raw_cons,mon_tmul,ih,raw_cons,mul_add]
  induction p with
  | nil => simp [rmul,raw_nil]
  | cons a p ih =>
    change raw (q.map (tmul a) ++ rmul p q) = _
    rw [raw_append,h,ih,raw_cons,add_mul]

def rtally (p : Raw) (d : E) : Z :=
  p.foldr (fun a r => if a.2 = d then plus a.1 r else r) (0,0)

theorem coeff_tally (p : Raw) (d : E) :
    (raw p).coeff (ex d) = (diff (rtally p d) : ℚ) := by
  induction p with
  | nil => simp [raw_nil,rtally,diff]
  | cons a p ih =>
    have h : rtally (a::p) d = if a.2 = d then plus a.1 (rtally p d) else rtally p d := rfl
    rw [raw_cons,AddMonoidAlgebra.coeff_add, Finsupp.add_apply,ih,h,mon,coeff_monomial]
    simp only [ex_eq]
    split
    · rw [diff_plus,Int.cast_add]
    · rw [zero_add]

theorem coef_zero (d : Ix →₀ ℕ) : (0 : V).coeff d = 0 := rfl

theorem raw_zero_iff (p : Raw) :
    raw p = 0 ↔ ∀ a ∈ p, diff (rtally p a.2) = 0 := by
  constructor
  · intro h a _
    have e := coeff_tally p a.2
    rw [h,coef_zero] at e
    exact_mod_cast e.symm
  · intro h
    ext d
    rw [coef_zero]
    by_cases he : ∃ a ∈ p, ex a.2 = d
    · obtain ⟨a,ha,rfl⟩ := he
      rw [coeff_tally,h a ha,Int.cast_zero]
    · clear h
      induction p with
      | nil => rw [raw_nil,coef_zero]
      | cons a p ih =>
        rw [raw_cons,AddMonoidAlgebra.coeff_add, Finsupp.add_apply,mon,coeff_monomial,
          ite_eq_right (fun e => he ⟨a,List.mem_cons_self,e⟩),zero_add]
        exact ih (fun ⟨b,hb,e⟩ => he ⟨b,List.mem_cons_of_mem a hb,e⟩)

def rconst (a : Z) : Raw := [(a,0,0,0)]
def scal (d : ℕ) : Raw := rconst (d+1,0)
def num (a : Z) : Form := (0,rconst a)
def uinv (d : ℕ) : Form := (d,rconst (1,0))
def varA : Form := (0,[((1,0),1,0,0)])
def varB : Form := (0,[((1,0),0,1,0)])
def varT : Form := (0,[((1,0),0,0,1)])
def vzero := num (0,0)
def vone := num (1,0)
def den (d e : ℕ) := d * e + d + e
def vadd (p q : Form) : Form :=
  (den p.1 q.1,rmul (scal q.1) p.2 ++ rmul (scal p.1) q.2)
def vmul (p q : Form) : Form := (den p.1 q.1,rmul p.2 q.2)
def vsub (p q : Form) : Form := vadd p (vmul (num (0,1)) q)
def vpow (p : Form) (n : ℕ) := n.rec (motive:=fun _ => Form) vone fun _ q => vmul p q

noncomputable def val (p : Form) : V := C ((p.1:ℚ)+1)⁻¹ * raw p.2

theorem raw_rconst (a : Z) : raw (rconst a) = C (diff a : ℚ) := by
  simp [rconst,raw_cons,raw_nil,mon_eq]

theorem raw_scal (d : ℕ) : raw (scal d) = C ((d:ℚ)+1) := by
  simp [scal,raw_rconst,diff]

theorem val_num (a : Z) : val (num a) = C (diff a : ℚ) := by
  simp [val,num,raw_rconst]

theorem val_inv (d : ℕ) : val (uinv d) = C ((d:ℚ)+1)⁻¹ := by
  simp [val,uinv,raw_rconst,diff]

theorem val_A : val varA = X 0 := by simp [val,varA,raw_cons,raw_nil,mon_eq,diff]
theorem val_B : val varB = X 1 := by simp [val,varB,raw_cons,raw_nil,mon_eq,diff]
theorem val_T : val varT = X 2 := by simp [val,varT,raw_cons,raw_nil,mon_eq,diff]
theorem val_zero : val vzero = 0 := by simp [vzero,val_num,diff]
theorem val_one : val vone = 1 := by simp [vone,val_num,diff]

theorem val_zero_iff (p : Form) : val p = 0 ↔ raw p.2 = 0 := by
  have h : ((p.1:ℚ)+1) ≠ 0 := by positivity
  simp [val,h]

theorem den_eq (d e : ℕ) : (den d e:ℚ) + 1 = ((d:ℚ)+1)*((e:ℚ)+1) := by
  simp only [den,Nat.cast_add,Nat.cast_mul]
  ring

theorem val_mul (p q : Form) : val (vmul p q) = val p * val q := by
  simp only [val,vmul,raw_rmul,den_eq,mul_inv,map_mul]
  ring

theorem val_add (p q : Form) : val (vadd p q) = val p + val q := by
  simp only [val,vadd,raw_append,raw_rmul,raw_scal,den_eq]
  rw [mul_add,← mul_assoc,← map_mul,← mul_assoc (C _) (C _) (raw q.2),← map_mul]
  have h (d e : ℕ) : (((d:ℚ)+1)*((e:ℚ)+1))⁻¹ * ((e:ℚ)+1) = ((d:ℚ)+1)⁻¹ := by
    field_simp
  rw [h,mul_comm ((p.1:ℚ)+1),h]

theorem val_sub (p q : Form) : val (vsub p q) = val p - val q := by
  rw [vsub,val_add,val_mul,val_num,show diff (0,1) = -1 from rfl]
  simp [sub_eq_add_neg]

theorem val_pow (p : Form) (n : ℕ) : val (vpow p n) = val p ^ n := by
  induction n with
  | zero => exact val_one.trans (pow_zero _).symm
  | succ n ih =>
    change val (vmul p (vpow p n)) = _
    rw [val_mul,ih,pow_succ']

theorem val_surj (p : V) : ∃ a, val a = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨(a.den-1,rconst (fromInt a.num)),?_⟩
    rw [val,raw_rconst,diff_fromInt,← map_mul]
    have hd : 0 < a.den := a.den_pos
    rw [Nat.cast_sub hd,Nat.cast_one,sub_add_cancel,mul_comm,← div_eq_mul_inv,Rat.num_div_den]
  | add p q ih jh =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := jh
    exact ⟨vadd a b,val_add _ _⟩
  | mul_X p i ih =>
    obtain ⟨a,rfl⟩ := ih
    have h : ∃ b, val b = X i := by
      fin_cases i
      · exact ⟨_,val_A⟩
      · exact ⟨_,val_B⟩
      · exact ⟨_,val_T⟩
    obtain ⟨b,hb⟩ := h
    exact ⟨vmul a b,by rw [val_mul,hb]⟩

end ReturnCode

namespace ReturnCode
open Primrec

theorem tmul_prim : Primrec₂ tmul := by
  apply Primrec₂.mk
  exact pair (times_prim.comp (fst.comp fst) (fst.comp snd))
    (pair (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
    (pair (nat_add.comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp (snd.comp snd))))
      (nat_add.comp (snd.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp snd))))))

theorem rmul_prim : Primrec₂ rmul := by
  unfold rmul
  apply Primrec₂.mk
  apply list_flatMap fst
  apply Primrec₂.mk
  apply list_map (snd.comp fst)
  exact Primrec₂.mk (tmul_prim.comp (snd.comp fst) snd)

theorem rtally_prim : Primrec₂ rtally := by
  unfold rtally
  apply Primrec₂.mk
  apply list_foldr (h:=fun (q:Raw × E) (v:Term × Z) =>
    if v.1.2=q.2 then plus v.1.1 v.2 else v.2) fst (const (0,0))
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (snd.comp fst))
    (plus_prim.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)

theorem vzero_prim : PrimrecPred fun p => val p = 0 := by
  have h : PrimrecPred fun p : Form => ∀ a ∈ p.2, diff (rtally p.2 a.2) = 0 := by
    apply allprim snd
    exact Primrec.eq.comp (diff_prim.comp (rtally_prim.comp (snd.comp fst) (snd.comp snd))) (const 0)
  exact h.of_eq fun p => ((val_zero_iff p).trans (raw_zero_iff _)).symm

theorem rconst_prim : Primrec rconst :=
  list_cons.comp (pair Primrec.id (const (0,0,0))) (const [])

theorem scal_prim : Primrec scal := rconst_prim.comp (pair succ (const 0))
theorem num_prim : Primrec num := pair (const 0) rconst_prim
theorem uinv_prim : Primrec uinv := pair Primrec.id (const _)
theorem den_prim : Primrec₂ den :=
  Primrec₂.mk (nat_add.comp (nat_add.comp (nat_mul.comp fst snd) fst) snd)

theorem vadd_prim : Primrec₂ vadd :=
  Primrec₂.mk (pair (den_prim.comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (rmul_prim.comp (scal_prim.comp (fst.comp snd)) (snd.comp fst))
      (rmul_prim.comp (scal_prim.comp (fst.comp fst)) (snd.comp snd))))

theorem vmul_prim : Primrec₂ vmul :=
  Primrec₂.mk (pair (den_prim.comp (fst.comp fst) (fst.comp snd))
    (rmul_prim.comp (snd.comp fst) (snd.comp snd)))

theorem vsub_prim : Primrec₂ vsub :=
  Primrec₂.mk (vadd_prim.comp fst (vmul_prim.comp (const _) snd))

theorem vpow_prim : Primrec₂ vpow :=
  nat_rec (g:=fun (p:Form) (v:ℕ × Form) => vmul p v.2) (const vone)
    (Primrec₂.mk (vmul_prim.comp fst (snd.comp snd)))

theorem veq_prim : PrimrecRel fun p q => val p = val q := by
  apply (vzero_prim.comp (vsub_prim.comp fst snd)).of_eq
  intro p
  rw [val_sub,sub_eq_zero]

end ReturnCode

namespace ReturnCode
open Primrec Filter

variable {α β : Type} [Primcodable α] [Primcodable β]
def unc [Inhabited β] (k : ℕ) : β := (Encodable.decode k).getD default
theorem unc_prim [Inhabited β] : Primrec (unc (β:=β)) :=
  Primrec.option_getD_default.comp Primrec.decode
theorem unc_enc [Inhabited β] (b : β) : unc (Encodable.encode b) = b := by
  simp [unc]

def Scan (P : α → Prop) : Prop := ∃ R : α → ℕ → Prop, PrimrecRel R ∧
  (∀ x k, R x k → P x) ∧ (∀ x, P x → ∀ᶠ k in atTop, R x k)

namespace Scan

variable {P Q : α → Prop}

theorem iff' (hp : Scan P) (e : ∀ a, P a ↔ Q a) : Scan Q :=
  (funext fun a => propext (e a) : P = Q) ▸ hp

theorem ofPrim (h : PrimrecPred P) : Scan P :=
  ⟨fun x _ => P x,h.comp fst,fun _ _ e => e,fun _ e => Eventually.of_forall fun _ => e⟩

theorem and (h : Scan P) (g : Scan Q) : Scan fun x => P x ∧ Q x := by
  obtain ⟨R,hR,h1,h2⟩ := h
  obtain ⟨S,hS,g1,g2⟩ := g
  exact ⟨fun x k => R x k ∧ S x k, PrimrecPred.and hR hS,
    fun x k e => ⟨h1 x k e.1,g1 x k e.2⟩,fun x e => (h2 x e.1).and (g2 x e.2)⟩

theorem or (h : Scan P) (g : Scan Q) : Scan fun x => P x ∨ Q x := by
  obtain ⟨R,hR,h1,h2⟩ := h
  obtain ⟨S,hS,g1,g2⟩ := g
  refine ⟨fun x k => R x k ∨ S x k, PrimrecPred.or hR hS,
    fun x k e => e.imp (h1 x k) (g1 x k),?_⟩
  rintro x (e|e)
  · exact (h2 x e).mono fun _ hm => Or.inl hm
  · exact (g2 x e).mono fun _ hm => Or.inr hm

theorem all {H : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (h : Scan fun q : α × β => H q.1 q.2) : Scan fun x => ∀ b ∈ l x, H x b := by
  obtain ⟨R,hR,h1,h2⟩ := h
  refine ⟨fun x k => ∀ b ∈ l x, R (x,b) k,?_,fun x k e b hb => h1 _ _ (e b hb),?_⟩
  · exact allprim (P:=fun (v:α × ℕ) b => R (v.1,b) v.2) (hl.comp fst)
      (hR.comp (pair (fst.comp fst) snd) (snd.comp fst))
  intro x e
  change ∀ᶠ k in atTop, ∀ b ∈ l x, R (x,b) k
  generalize l x = ts at e ⊢
  induction ts with
  | nil => simp
  | cons b bs ih =>
    have g1 := h2 (x,b) (e b List.mem_cons_self)
    have g2 := ih (fun t ht => e t (List.mem_cons_of_mem b ht))
    exact (g1.and g2).mono fun k h t ht => by
      rcases List.mem_cons.mp ht with rfl|ht
      · exact h.1
      · exact h.2 _ ht

theorem any [Inhabited β] {H : α → β → Prop}
    (h : PrimrecRel H) : Scan fun x => ∃ b, H x b := by
  have u : PrimrecRel fun (k : ℕ) (x : α) => H x (unc k) := h.comp snd (unc_prim.comp fst)
  refine ⟨fun x n => ∃ k ∈ List.range n, H x (unc k),u.exists_mem_list.comp (list_range.comp snd) fst,
    fun _ _ ⟨k,_,hk⟩ => ⟨_,hk⟩,?_⟩
  rintro x ⟨b,hb⟩
  exact (eventually_ge_atTop (Encodable.encode b+1)).mono fun n hn =>
    ⟨Encodable.encode b,List.mem_range.mpr hn,by rwa [unc_enc]⟩

theorem select [Inhabited β] {H : α → β → Prop}
    (h : Scan fun p : α × β => H p.1 p.2) (ex : ∀ x, ∃ b, H x b) :
    ∃ f, Computable f ∧ ∀ x, H x (f x) := by
  classical
  obtain ⟨R,hR,h1,h2⟩ := h
  let d : ℕ → β × ℕ := unc
  have hd : Primrec d := unc_prim
  let A (x : α) (n : ℕ) := R (x,(d n).1) (d n).2
  have hA : PrimrecRel A := hR.comp (pair fst (fst.comp (hd.comp snd))) (snd.comp (hd.comp snd))
  have hx : ∀ x, ∃ n, A x n := by
    intro x
    obtain ⟨b,hb⟩ := ex x
    obtain ⟨k,hk⟩ := (h2 (x,b) hb).exists
    refine ⟨Encodable.encode (b,k),?_⟩
    unfold A d
    rwa [unc_enc]
  have hC : ComputablePred fun p : α × ℕ => A p.1 p.2 := by
    obtain ⟨a,ha⟩ := hA
    exact ⟨a,ha.to_comp⟩
  refine ⟨fun x => (d (Nat.find (hx x))).1,
    (fst.comp hd).to_comp.comp (Computable.find (P:=A) hC hx),?_⟩
  exact fun x => h1 _ _ (Nat.find_spec (hx x))

end Scan
end ReturnCode

namespace ReturnCode
open Primrec MvPolynomial

abbrev Pt := Ix → ℂ

noncomputable def ev (x : Pt) (p : Form) := aeval x (val p)

theorem ev_add (x : Pt) (p q : Form) : ev x (vadd p q) = ev x p + ev x q := by
  rw [ev,val_add,map_add]; rfl
theorem ev_mul (x : Pt) (p q : Form) : ev x (vmul p q) = ev x p * ev x q := by
  rw [ev,val_mul,map_mul]; rfl
theorem ev_sub (x : Pt) (p q : Form) : ev x (vsub p q) = ev x p - ev x q := by
  rw [ev,val_sub,map_sub]; rfl
theorem ev_pow (x : Pt) (p : Form) (n : ℕ) : ev x (vpow p n) = ev x p ^ n := by
  rw [ev,val_pow,map_pow]; rfl
theorem ev_num (x : Pt) (a : Z) : ev x (num a) = (diff a:ℂ) := by
  simp [ev,val_num]
theorem ev_inv (x : Pt) (d : ℕ) : ev x (uinv d) = ((d:ℂ)+1)⁻¹ := by
  simp [ev,val_inv]
theorem ev_zero (x : Pt) : ev x vzero = 0 := by rw [ev,val_zero,map_zero]
theorem ev_one (x : Pt) : ev x vone = 1 := by rw [ev,val_one,map_one]
theorem ev_A (x : Pt) : ev x varA = x 0 := by rw [ev,val_A,aeval_X]
theorem ev_B (x : Pt) : ev x varB = x 1 := by rw [ev,val_B,aeval_X]
theorem ev_T (x : Pt) : ev x varT = x 2 := by rw [ev,val_T,aeval_X]

def Weak (a b c : Form) : Prop := ∀ x : Pt, ev x a = 0 → ev x b = 0 → ev x c = 0

abbrev Witness := ℕ × Form × Form
def Witnessed (a b c : Form) (w : Witness) : Prop :=
  val (vadd (vmul w.2.1 a) (vmul w.2.2 b)) = val (vpow c w.1)

theorem witnessed_iff (a b c : Form) : (∃ w, Witnessed a b c w) ↔ Weak a b c := by
  let I := Ideal.span ({val a,val b} : Set V)
  have hi : (∃ w, Witnessed a b c w) ↔ val c ∈ I.radical := by
    rw [Ideal.mem_radical_iff]
    constructor
    · rintro ⟨⟨n,r,s⟩,h⟩
      refine ⟨n,Ideal.mem_span_pair.mpr ⟨val r,val s,?_⟩⟩
      simpa only [Witnessed,val_add,val_mul,val_pow] using h
    · rintro ⟨n,hm⟩
      obtain ⟨f,g,hfg⟩ := Ideal.mem_span_pair.mp hm
      obtain ⟨r,rfl⟩ := val_surj f
      obtain ⟨s,rfl⟩ := val_surj g
      exact ⟨(n,r,s),by simpa only [Witnessed,val_add,val_mul,val_pow] using hfg⟩
  rw [hi,← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ), mem_vanishingIdeal_iff]
  unfold I
  rw [zeroLocus_span]
  simp only [Set.mem_ofPred_eq,Set.forall_mem_insert,Set.forall_mem_singleton,Weak,ev,and_imp]

theorem weak_scan {α : Type} [Primcodable α] {a b c : α → Form}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Scan fun x => Weak (a x) (b x) (c x) := by
  have h : PrimrecRel fun (x:α) (w:Witness) => Witnessed (a x) (b x) (c x) w :=
    veq_prim.comp
      (vadd_prim.comp (vmul_prim.comp (fst.comp (snd.comp snd)) (ha.comp fst))
        (vmul_prim.comp (snd.comp (snd.comp snd)) (hb.comp fst)))
      (vpow_prim.comp (hc.comp fst) (fst.comp snd))
  exact (Scan.any h).iff' fun _ => witnessed_iff _ _ _

end ReturnCode

namespace ReturnCode
open Primrec

noncomputable def poly (p : W) := (pol p).map (Int.castRingHom ℚ)
noncomputable def hit (p : W) (a : ℂ) := Polynomial.aeval a (poly p)

theorem fold_map (l : List ℤ) :
    l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ) =
    (Polynomial.ofCoeffList l).map (Int.castRingHom ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change Polynomial.C (a:ℚ) + Polynomial.X * l.foldr (fun x p => Polynomial.C (x : ℚ) + Polynomial.X * p)
        (0 : Polynomial ℚ) = _
    rw [ih,Polynomial.ofCoeffList_cons,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_C]
    rfl

def uni (p : W) (a : Form) : Form :=
  p.foldr (fun z t => vadd (num z) (vmul a t)) vzero

theorem uni_prim : Primrec₂ uni := by
  unfold uni
  apply Primrec₂.mk
  apply list_foldr (h:=fun (q:W × Form) (v:Z × Form) =>
    vadd (num v.1) (vmul q.2 v.2)) fst (const vzero)
  exact Primrec₂.mk (vadd_prim.comp (num_prim.comp (fst.comp snd))
    (vmul_prim.comp (snd.comp fst) (snd.comp snd)))

theorem ev_uni (x : Pt) (p : W) (a : Form) : ev x (uni p a) = hit p (ev x a) := by
  induction p with
  | nil => simp [uni,ev_zero,hit,poly,pol]
  | cons z p ih =>
    change ev x (vadd (num z) (vmul a (uni p a))) = _
    rw [ev_add,ev_num,ev_mul,ih]
    simp [hit,poly,pol,Polynomial.ofCoeffList_cons]

def orbit (a b : Form) (m : ℕ) : Form :=
  m.rec (motive:=fun _ => Form) b fun _ t => vadd (vpow t 2) a

def arc (mn : ℕ × ℕ) (a b : Form) : Form :=
  vsub (orbit a b (mn.1+mn.2)) (orbit a b mn.1)

noncomputable def ret (mn : ℕ × ℕ) (c z : ℂ) :=
    (fun w : ℂ => w^2+c)^[mn.1+mn.2] z - (fun w : ℂ => w^2+c)^[mn.1] z

theorem ev_orbit (x : Pt) (a b : Form) (m : ℕ) :
    ev x (orbit a b m) = (fun w : ℂ => w^2 + ev x a)^[m] (ev x b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ev x (vadd (vpow (orbit a b m) 2) a) = _
    rw [ev_add,ev_pow,ih,Function.iterate_succ_apply']

theorem ev_arc (x : Pt) (mn : ℕ × ℕ) (a b : Form) :
    ev x (arc mn a b) = ret mn (ev x a) (ev x b) := by
  rw [arc,ev_sub,ev_orbit,ev_orbit,ret]

variable {α : Type} [Primcodable α]

theorem pr_orbit {a b : α → Form} {m : α → ℕ} (ha : Primrec a) (hb : Primrec b)
    (hm : Primrec m) : Primrec fun x => orbit (a x) (b x) (m x) :=
  (nat_rec (g:=fun x (v:ℕ × Form) => vadd (vpow v.2 2) (a x)) hb
    (Primrec₂.mk (vadd_prim.comp (vpow_prim.comp (snd.comp snd) (const 2))
      (ha.comp fst)))).comp Primrec.id hm

theorem pr_arc {t : α → ℕ × ℕ} {a b : α → Form} (ht : Primrec t) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => arc (t x) (a x) (b x) :=
  vsub_prim.comp (pr_orbit ha hb (nat_add.comp (fst.comp ht) (snd.comp ht)))
    (pr_orbit ha hb (fst.comp ht))

def imageTerm (t : Term) (a b : Form) : Form :=
  vmul (vmul (vmul (num t.1) (vpow a t.2.1)) (vpow b t.2.2.1)) (vpow vzero t.2.2.2)

def imageRaw (p : Raw) (a b : Form) : Form :=
  p.foldr (fun t u => vadd (imageTerm t a b) u) vzero

def plug (p a b : Form) : Form := vmul (uinv p.1) (imageRaw p.2 a b)

noncomputable def codeAt (p : Form) (c z : ℂ) := ev ![c,z,0] p

theorem ev_imageRaw (x : Pt) (p : Raw) (a b : Form) :
    ev x (imageRaw p a b) = MvPolynomial.aeval ![ev x a,ev x b,(0:ℂ)] (raw p) := by
  induction p with
  | nil => rw [raw_nil,map_zero]; exact ev_zero x
  | cons t p ih =>
    change ev x (vadd (imageTerm t a b) (imageRaw p a b)) = _
    rw [raw_cons,map_add,ev_add,ih,imageTerm,ev_mul,ev_mul,ev_mul,ev_num,ev_pow,ev_pow,
      ev_pow,ev_zero,mon_eq]
    simp

theorem ev_plug (x : Pt) (p a b : Form) :
    ev x (plug p a b) = codeAt p (ev x a) (ev x b) := by
  rw [plug,ev_mul,ev_inv,ev_imageRaw,codeAt]
  simp [ev,val]

theorem pr_imageTerm {t : α → Term} {a b : α → Form} (ht : Primrec t) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => imageTerm (t x) (a x) (b x) :=
  vmul_prim.comp (vmul_prim.comp
    (vmul_prim.comp (num_prim.comp (fst.comp ht)) (vpow_prim.comp ha (fst.comp (snd.comp ht))))
    (vpow_prim.comp hb (fst.comp (snd.comp (snd.comp ht)))))
    (vpow_prim.comp (const vzero) (snd.comp (snd.comp (snd.comp ht))))

theorem pr_plug {p a b : α → Form} (hp : Primrec p) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => plug (p x) (a x) (b x) := by
  apply vmul_prim.comp (uinv_prim.comp (fst.comp hp))
  unfold imageRaw
  apply list_foldr (h:=fun x (v:Term × Form) =>
    vadd (imageTerm v.1 (a x) (b x)) v.2) (snd.comp hp) (const vzero)
  exact Primrec₂.mk (vadd_prim.comp
    (pr_imageTerm (fst.comp snd) (ha.comp fst) (hb.comp fst)) (snd.comp snd))

end ReturnCode

namespace ReturnCode
open Primrec

abbrev Query := W × ℕ × ℕ
abbrev Row := W × W × W × ℕ × Form

def Sol (i : Query) (c z : ℂ) : Prop := hit i.1 c = 0 ∧ ret i.2 c z = 0

def base (r : Row) := r.1
def lhs (r : Row) := r.2.1
def rhs (r : Row) := r.2.2.1
def denom (r : Row) := r.2.2.2.1
def param (r : Row) := r.2.2.2.2

noncomputable def pointA (r : Row) (t : ℂ) := hit (lhs r) t / ((denom r:ℂ)+1)
noncomputable def pointB (r : Row) (t : ℂ) := hit (rhs r) t / ((denom r:ℂ)+1)

def Sound (i : Query) (r : Row) : Prop := good (base r) ∧
  ∀ t : ℂ, hit (base r) t = 0 →
    Sol i (pointA r t) (pointB r t) ∧ codeAt (param r) (pointA r t) (pointB r t) = t

def Represents (r : Row) (c z : ℂ) : Prop :=
  let t := codeAt (param r) c z
  hit (base r) t = 0 ∧ c = pointA r t ∧ z = pointB r t

def Covers (i : Query) (rs : List Row) : Prop :=
  ∀ c z, Sol i c z → ∃ r ∈ rs, Represents r c z

def readA (r : Row) (a : Form) := vmul (uni (lhs r) a) (uinv (denom r))
def readB (r : Row) (a : Form) := vmul (uni (rhs r) a) (uinv (denom r))

theorem ev_readA (x : Pt) (r : Row) (a : Form) :
    ev x (readA r a) = pointA r (ev x a) := by
  rw [readA,ev_mul,ev_uni,ev_inv,pointA,div_eq_mul_inv]

theorem ev_readB (x : Pt) (r : Row) (a : Form) :
    ev x (readB r a) = pointB r (ev x a) := by
  rw [readB,ev_mul,ev_uni,ev_inv,pointB,div_eq_mul_inv]

theorem base_prim : Primrec base := fst
theorem lhs_prim : Primrec lhs := fst.comp snd
theorem rhs_prim : Primrec rhs := fst.comp (snd.comp snd)
theorem denom_prim : Primrec denom := fst.comp (snd.comp (snd.comp snd))
theorem param_prim : Primrec param := snd.comp (snd.comp (snd.comp snd))

theorem readA_prim : Primrec₂ readA := Primrec₂.mk
  (vmul_prim.comp (uni_prim.comp (lhs_prim.comp fst) snd)
    (uinv_prim.comp (denom_prim.comp fst)))
theorem readB_prim : Primrec₂ readB := Primrec₂.mk
  (vmul_prim.comp (uni_prim.comp (rhs_prim.comp fst) snd)
    (uinv_prim.comp (denom_prim.comp fst)))

def GoodRow (i : Query) (r : Row) :=
  let a := readA r varT
  let b := readB r varT
  let p := uni (base r) varT
  good (base r) ∧ Weak p vzero (uni i.1 a) ∧ Weak p vzero (arc i.2 a b) ∧
    Weak p vzero (vsub (plug (param r) a b) varT)

theorem goodrow_iff (i : Query) (r : Row) : GoodRow i r ↔ Sound i r := by
  simp only [GoodRow,Weak,ev_zero,ev_uni,ev_T,ev_arc,ev_sub,ev_plug,ev_readA,ev_readB,
    sub_eq_zero,true_implies]
  constructor
  · rintro ⟨hg,h₁,h₂,h₃⟩
    exact ⟨hg,fun t ht => ⟨⟨h₁ ![0,0,t] ht,h₂ ![0,0,t] ht⟩,h₃ ![0,0,t] ht⟩⟩
  · rintro ⟨hg,h⟩
    exact ⟨hg,fun x hx => (h (x 2) hx).1.1,fun x hx => (h (x 2) hx).1.2,
      fun x hx => (h (x 2) hx).2⟩

theorem sound_scan {α : Type} [Primcodable α] {i : α → Query} {r : α → Row}
    (hi : Primrec i) (hr : Primrec r) : Scan fun x => Sound (i x) (r x) := by
  have ha := readA_prim.comp hr (const varT)
  have hb := readB_prim.comp hr (const varT)
  have hp := uni_prim.comp (base_prim.comp hr) (const varT)
  have h : Scan fun x => GoodRow (i x) (r x) :=
    (Scan.ofPrim (good_prim.comp (base_prim.comp hr))).and
      ((weak_scan hp (const vzero) (uni_prim.comp (fst.comp hi) ha)).and
        ((weak_scan hp (const vzero) (pr_arc (snd.comp hi) ha hb)).and
          (weak_scan hp (const vzero) (vsub_prim.comp
            (pr_plug (param_prim.comp hr) ha hb) (const varT)))))
  exact h.iff' fun x => goodrow_iff _ _

end ReturnCode

namespace ReturnCode
open Primrec Polynomial

def marker (r : Row) : Form :=
  let t := plug (param r) varA varB
  vadd (uni (base r) t) (vmul varT (vadd (vsub varA (readA r t))
    (vmul varT (vsub varB (readB r t)))))

def marks (rs : List Row) : Form := rs.foldr (fun r f => vmul (marker r) f) vone

theorem marker_prim : Primrec marker := by
  have ht := pr_plug param_prim (const varA) (const varB)
  exact vadd_prim.comp (uni_prim.comp base_prim ht)
    (vmul_prim.comp (const varT) (vadd_prim.comp
      (vsub_prim.comp (const varA) (readA_prim.comp Primrec.id ht))
      (vmul_prim.comp (const varT)
        (vsub_prim.comp (const varB) (readB_prim.comp Primrec.id ht)))))

theorem marks_prim : Primrec marks :=
  list_foldr (h:=fun (_:List Row) (v:Row × Form) => vmul (marker v.1) v.2)
    Primrec.id (const vone)
    (Primrec₂.mk (vmul_prim.comp (marker_prim.comp (fst.comp snd)) (snd.comp snd)))

noncomputable def tracePoly (c z : ℂ) (r : Row) : ℂ[X] :=
  let t := codeAt (param r) c z
  ofCoeffList [hit (base r) t, c - pointA r t, z - pointB r t]

theorem trace_zero (c z : ℂ) (r : Row) :
    tracePoly c z r = 0 ↔ Represents r c z := by
  unfold tracePoly Represents
  dsimp only
  constructor
  · intro h
    have h0 := congrArg (fun q : ℂ[X] => q.coeff 0) h
    have h1 := congrArg (fun q : ℂ[X] => q.coeff 1) h
    have h2 := congrArg (fun q : ℂ[X] => q.coeff 2) h
    simp [coeff_ofCoeffList,List.getD_eq_getElem?_getD,sub_eq_zero] at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  · rintro ⟨h0,h1,h2⟩
    simp [ofCoeffList_cons,h0,sub_eq_zero.mpr h1,sub_eq_zero.mpr h2]

theorem ev_marker (x : Pt) (r : Row) :
    ev x (marker r) = (tracePoly (x 0) (x 1) r).eval (x 2) := by
  simp [marker,ev_add,ev_mul,ev_sub,ev_readA,ev_readB,ev_plug,ev_uni,ev_A,ev_B,ev_T,
    tracePoly,ofCoeffList_cons]

theorem ev_marks (x : Pt) (rs : List Row) :
    ev x (marks rs) = (rs.map (tracePoly (x 0) (x 1))).prod.eval (x 2) := by
  induction rs with
  | nil => simp [marks,ev_one]
  | cons r rs ih =>
    change ev x (vmul (marker r) (marks rs)) = _
    rw [ev_mul,ev_marker,ih,List.map_cons,List.prod_cons,eval_mul]

theorem cover_iff (i : Query) (rs : List Row) :
    Weak (uni i.1 varA) (arc i.2 varA varB) (marks rs) ↔ Covers i rs := by
  simp only [Weak,ev_uni,ev_arc,ev_marks,ev_A,ev_B]
  constructor
  · intro h c z e
    have hp : (rs.map (tracePoly c z)).prod = 0 := by
      apply Polynomial.funext
      intro u
      rw [eval_zero]
      exact h ![c,z,u] e.1 e.2
    obtain ⟨r,hr,hm⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hp)
    exact ⟨r,hr,(trace_zero _ _ _).mp hm⟩
  · intro h x h1 h2
    obtain ⟨r,hr,e⟩ := h (x 0) (x 1) ⟨h1,h2⟩
    have hp : (rs.map (tracePoly (x 0) (x 1))).prod = 0 :=
      List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨r,hr,(trace_zero _ _ _).mpr e⟩)
    rw [hp,eval_zero]

def Answer (i : Query) (rs : List Row) :=
  (∀ r ∈ rs, Sound i r) ∧ Covers i rs

def Invalid (i : Query) := pol i.1 = 0 ∨ i.2.2 = 0

theorem answer_scan : Scan fun p : Query × List Row => Invalid p.1 ∨ Answer p.1 p.2 := by
  apply Scan.or
  · exact Scan.ofPrim ((pol_zero.comp (fst.comp fst)).or
      (Primrec.eq.comp (snd.comp (snd.comp fst)) (const 0)))
  apply Scan.and
  · apply Scan.all snd
    exact sound_scan (fst.comp fst) snd
  · exact (weak_scan (uni_prim.comp (fst.comp fst) (const varA))
      (pr_arc (snd.comp fst) (const varA) (const varB))
      (marks_prim.comp snd)).iff' fun _ => cover_iff _ _

end ReturnCode

namespace ReturnCode
open Polynomial IntermediateField

noncomputable def iterateP {K : Type} [Field K] (a : K) (n : ℕ) : K[X] :=
  (fun w : K[X] => w^2 + C a)^[n] X

theorem iterate_degree {K : Type} [Field K] (a : K) (n : ℕ) :
    (iterateP a n).natDegree = 2^n := by
  induction n with
  | zero => simp [iterateP]
  | succ n ih =>
    have eq : iterateP a (n+1) = iterateP a n ^ 2 + C a := Function.iterate_succ_apply' _ _ _
    have hl : (C a).natDegree < (iterateP a n ^ 2).natDegree := by
      rw [natDegree_C,natDegree_pow,ih]
      positivity
    rw [eq,natDegree_add_eq_left_of_natDegree_lt hl,natDegree_pow,ih,pow_succ,mul_comm]

theorem iterate_eval {K : Type} [Field K] [Algebra K ℂ] (a : K) (n : ℕ) (z : ℂ) :
    aeval z (iterateP a n) = (fun w : ℂ => w^2 + algebraMap K ℂ a)^[n] z := by
  induction n with
  | zero => simp [iterateP]
  | succ n ih =>
    have eq : iterateP a (n+1) = iterateP a n ^ 2 + C a := Function.iterate_succ_apply' _ _ _
    rw [eq,map_add,map_pow,aeval_C,ih,Function.iterate_succ_apply']

noncomputable def fiberP (c : ℂ) (mn : ℕ × ℕ) : (ℚ⟮c⟯)[X] :=
  let a : ℚ⟮c⟯ := ⟨c,mem_adjoin_simple_self ℚ c⟩
  iterateP a (mn.1+mn.2) - iterateP a mn.1

theorem fiber_ne (c : ℂ) (mn : ℕ × ℕ) (hn : mn.2 ≠ 0) : fiberP c mn ≠ 0 := by
  unfold fiberP
  dsimp only
  apply sub_ne_zero.mpr
  intro e
  have h := congrArg natDegree e
  rw [iterate_degree,iterate_degree] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : mn.1 < mn.1+mn.2)).ne h.symm

theorem fiber_hit (c z : ℂ) (mn : ℕ × ℕ) : aeval z (fiberP c mn) = ret mn c z := by
  unfold fiberP
  dsimp only
  rw [map_sub,iterate_eval,iterate_eval]
  rfl

theorem param_ne {i : Query} (h : ¬Invalid i) : poly i.1 ≠ 0 :=
  (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr (fun e => h (.inl e))

theorem integral_sol {i : Query} (hi : ¬Invalid i) {c z : ℂ} (h : Sol i c z) :
    IsIntegral ℚ c ∧ IsIntegral ℚ z := by
  have hc : IsAlgebraic ℚ c := ⟨poly i.1,param_ne hi,h.1⟩
  have hz : IsAlgebraic ℚ⟮c⟯ z :=
    ⟨fiberP c i.2,fiber_ne c i.2 (fun e => hi (.inr e)),(fiber_hit c z i.2).trans h.2⟩
  let := isAlgebraic_adjoin_simple hc.isIntegral
  exact ⟨hc.isIntegral,(hz.restrictScalars ℚ).isIntegral⟩

theorem finite_sol (i : Query) (hi : ¬Invalid i) :
    {p : ℂ × ℂ | Sol i p.1 p.2}.Finite := by
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply ((poly i.1).rootSet_finite ℂ).subset
    rintro _ ⟨⟨c,z⟩,h,rfl⟩
    exact mem_rootSet.mpr ⟨param_ne hi,h.1⟩
  intro c _
  apply ((Set.finite_singleton c).prod ((fiberP c i.2).rootSet_finite ℂ)).subset
  rintro ⟨a,z⟩ ⟨h,ha⟩
  change a = c at ha
  subst a
  exact ⟨rfl,mem_rootSet.mpr ⟨fiber_ne c i.2 (fun e => hi (.inr e)),
    (fiber_hit c z i.2).trans h.2⟩⟩

end ReturnCode

namespace ReturnCode
open Polynomial IntermediateField

theorem code_mem (g : Form) (c z : ℂ) : codeAt g c z ∈ ℚ⟮c,z⟯ := by
  let x : Pt := ![c,z,0]
  have h : Algebra.adjoin ℚ (Set.range x) ≤ (ℚ⟮c,z⟯).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change x i ∈ ℚ⟮c,z⟯
    fin_cases i
    · exact mem_adjoin_pair_left _ _ _
    · exact mem_adjoin_pair_right _ _ _
    · exact zero_mem _
  rw [← MvPolynomial.aeval_range] at h
  exact h ⟨val g,rfl⟩

theorem decoder_mem (a : W) (t : ℂ) (d : ℕ) :
    hit a t / ((d:ℂ)+1) ∈ ℚ⟮t⟯ := by
  apply IntermediateField.div_mem
  · apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨poly a,rfl⟩
  · exact add_mem (IntermediateField.natCast_mem _ d) (one_mem _)

theorem joint_eq {i : Query} {r : Row} (hr : Sound i r) {t : ℂ} (ht : hit (base r) t = 0) :
    ℚ⟮pointA r t,pointB r t⟯ = ℚ⟮t⟯ := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro x (h|h)
    · exact h.symm ▸ decoder_mem (lhs r) t (denom r)
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ decoder_mem (rhs r) t (denom r)
  · apply adjoin_simple_le_iff.mpr
    have h := code_mem (param r) (pointA r t) (pointB r t)
    rwa [(hr.2 t ht).2] at h

theorem base_min_dvd {p : W} (hp : good p) {t : ℂ} (ht : hit p t = 0) :
    IsIntegral ℚ t ∧ poly p ∣ minpoly ℚ t := by
  have hi : Irreducible (poly p) := good_irred hp
  have ha : IsAlgebraic ℚ t := ⟨poly p,hi.ne_zero,ht⟩
  exact ⟨ha.isIntegral,(minpoly.irreducible ha.isIntegral).dvd_symm hi (minpoly.dvd ℚ t ht)⟩

theorem degree_exact {i : Query} {r : Row} (hr : Sound i r) {t : ℂ} (ht : hit (base r) t = 0) :
    Module.finrank ℚ ℚ⟮pointA r t,pointB r t⟯ = (poly (base r)).natDegree := by
  obtain ⟨hi,hd⟩ := base_min_dvd hr.1 ht
  rw [joint_eq hr ht,adjoin.finrank hi]
  exact le_antisymm (natDegree_le_of_dvd (minpoly.dvd ℚ t ht) (good_irred hr.1).ne_zero)
    (natDegree_le_of_dvd hd (minpoly.ne_zero hi))

theorem generator {c z : ℂ} (hc : IsIntegral ℚ c) (hz : IsIntegral ℚ z) :
    ∃ t : ℂ, IsIntegral ℤ t ∧ ℚ⟮t⟯ = ℚ⟮c,z⟯ := by
  let K := ℚ⟮c,z⟯
  let : FiniteDimensional ℚ K := finiteDimensional_adjoin_pair hc hz
  obtain ⟨u,hu⟩ := Field.exists_primitive_element ℚ K
  have he : ℚ⟮K.val u⟯ = K := by
    have h := congrArg (IntermediateField.map K.val) hu
    rwa [adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,fieldRange_val] at h
  have hi : IsIntegral ℚ (K.val u) := (IsIntegral.of_finite ℚ u).map K.val
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨d,hd,h⟩ := (hi.isAlgebraic.restrictScalars ℤ).exists_integral_multiple
  refine ⟨d • K.val u,h,?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have e : d • K.val u = K.val u * algebraMap ℚ ℂ (d:ℚ) := by
    rw [zsmul_eq_mul,mul_comm,map_intCast]
  rw [e,adjoin_simple_mul_algebraMap _ _ hd',he]

theorem encode_gen {c z t : ℂ} (hc : IsIntegral ℚ c) (hz : IsIntegral ℚ z)
    (he : ℚ⟮t⟯ = ℚ⟮c,z⟯) : ∃ g : Form, codeAt g c z = t := by
  let x : Pt := ![c,z,0]
  have h : t ∈ (ℚ⟮c,z⟯).toSubalgebra := by
    rw [← he]; exact mem_adjoin_simple_self _ _
  have ha : ∀ u ∈ ({c,z} : Set ℂ), IsAlgebraic ℚ u := by
    simp [hc.isAlgebraic,hz.isAlgebraic]
  rw [adjoin_toSubalgebra_of_isAlgebraic ha] at h
  have hm : ({c,z} : Set ℂ) ⊆ Set.range x := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  have hh : t ∈ (MvPolynomial.aeval (R:=ℚ) x).range := by
    rw [MvPolynomial.aeval_range]
    exact Algebra.adjoin_mono hm h
  obtain ⟨f,hf⟩ := hh
  obtain ⟨g,rfl⟩ := val_surj f
  exact ⟨g,hf⟩

theorem encode_base {t : ℂ} (ht : IsIntegral ℤ t) : ∃ p, good p ∧ hit p t = 0 := by
  obtain ⟨p,hp⟩ := exists_code (minpoly ℤ t)
  refine ⟨p,?_,?_⟩
  · rw [good,hp]
    exact ⟨(minpoly.natDegree_pos ht).ne',minpoly.irreducible ht⟩
  · rw [hit,poly,hp,← algebraMap_int_eq,aeval_map_algebraMap,minpoly.aeval]

end ReturnCode

namespace ReturnCode
open Polynomial IntermediateField

theorem clear_single {t x : ℂ} (ht : IsIntegral ℤ t) (hx : x ∈ ℚ⟮t⟯) :
    ∃ (b : ℤ), b ≠ 0 ∧ ∃ P : ℤ[X], aeval t P = (b:ℂ) * x := by
  have ht' : IsIntegral ℚ t := ht.tower_top
  change x ∈ ℚ⟮t⟯.toSubalgebra at hx
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ht'.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p,hp⟩ := hx
  change aeval t p = x at hp
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp hb,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) p,?_⟩
  rw [← aeval_map_algebraMap ℚ,he,map_zsmul,hp,zsmul_eq_mul]

theorem scale_code {t x : ℂ} {p : ℤ[X]} {b : ℤ} (h : aeval t p = (b:ℂ) * x)
    (u : ℤ) (d : ℕ) (hd : (d:ℤ)+1 = u*b) :
    ∃ w : W, hit w t / ((d:ℂ)+1) = x := by
  obtain ⟨w,hw⟩ := exists_code (C u * p)
  have he : ((d:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hh : ((d:ℂ)+1) = (u:ℂ) * b := by exact_mod_cast hd
  refine ⟨w,?_⟩
  rw [hit,poly,hw,← algebraMap_int_eq,aeval_map_algebraMap,map_mul,aeval_C,
    algebraMap_int_eq,Int.coe_castRingHom,h,div_eq_iff he,hh]
  dsimp only
  ring

theorem clear_both {c z t : ℂ} (ht : IsIntegral ℤ t) (he : ℚ⟮t⟯ = ℚ⟮c,z⟯) :
    ∃ (x y : W) (d : ℕ), hit x t / ((d:ℂ)+1) = c ∧ hit y t / ((d:ℂ)+1) = z := by
  have hc : c ∈ ℚ⟮t⟯ := he.symm ▸ mem_adjoin_pair_left ℚ c z
  have hz : z ∈ ℚ⟮t⟯ := he.symm ▸ mem_adjoin_pair_right ℚ c z
  obtain ⟨a,ha,A,hA⟩ := clear_single ht hc
  obtain ⟨b,hb,B,hB⟩ := clear_single ht hz
  let d := ((a*b)^2-1).toNat
  have hd : (d:ℤ)+1 = (a*b)^2 := by
    have hh := sq_pos_of_ne_zero (mul_ne_zero ha hb)
    unfold d; omega
  obtain ⟨x,hx⟩ := scale_code hA (a*b*b) d (by rw [hd]; ring)
  obtain ⟨y,hy⟩ := scale_code hB (a*b*a) d (by rw [hd]; ring)
  exact ⟨x,y,d,hx,hy⟩

end ReturnCode

namespace ReturnCode
open Polynomial

noncomputable def specialize (f : Form) : ℚ[X] :=
  MvPolynomial.aeval ![0,0,(X:ℚ[X])] (val f)

theorem specialize_eval (f : Form) (t : ℂ) :
    aeval t (specialize f) = ev ![0,0,t] f := by
  let x : Ix → ℚ[X] := ![0,0,X]
  change ((aeval t).comp (MvPolynomial.aeval x)) (val f) = _
  rw [MvPolynomial.comp_aeval]
  have h : (fun i => aeval t (x i)) = (![0,0,t] : Pt) := by
    funext i
    fin_cases i <;> simp [x]
  rw [h]; rfl

theorem transfer_zero {p : W} {t u : ℂ} (hp : good p) (ht : hit p t = 0)
    (hu : hit p u = 0) (f : Form) (he : ev ![0,0,t] f = 0) :
    ev ![0,0,u] f = 0 := by
  rw [← specialize_eval] at he ⊢
  exact aeval_eq_zero_of_dvd_aeval_eq_zero
    (dvd_trans (base_min_dvd hp ht).2 (minpoly.dvd ℚ t he)) hu

theorem sound_at {i : Query} {r : Row} {t : ℂ} (hp : good (base r))
    (ht : hit (base r) t = 0) (he : Sol i (pointA r t) (pointB r t))
    (hg : codeAt (param r) (pointA r t) (pointB r t) = t) : Sound i r := by
  refine ⟨hp,?_⟩
  intro u hu
  have h₁ := transfer_zero hp ht hu (uni i.1 (readA r varT))
  have h₂ := transfer_zero hp ht hu (arc i.2 (readA r varT) (readB r varT))
  have h₃ := transfer_zero hp ht hu
    (vsub (plug (param r) (readA r varT) (readB r varT)) varT)
  simp only [ev_uni,ev_readA,ev_readB,ev_arc,ev_sub,ev_plug,ev_T,sub_eq_zero] at h₁ h₂ h₃
  exact ⟨⟨h₁ he.1,h₂ he.2⟩,h₃ hg⟩

end ReturnCode

namespace ReturnCode
open Primrec

theorem row_exists {i : Query} (hi : ¬ Invalid i) {c z : ℂ} (h : Sol i c z) :
    ∃ r, Sound i r ∧ Represents r c z := by
  obtain ⟨hc,hz⟩ := integral_sol hi h
  obtain ⟨t,ht,he⟩ := generator hc hz
  obtain ⟨p,hp,hpt⟩ := encode_base ht
  obtain ⟨g,hg⟩ := encode_gen hc hz he
  obtain ⟨x,y,d,hx,hy⟩ := clear_both ht he
  let r : Row := (p,x,y,d,g)
  have ha : pointA r t = c := hx
  have hb : pointB r t = z := hy
  have hgen : codeAt (param r) c z = t := hg
  refine ⟨r,sound_at (t:=t) hp hpt (by rwa [ha,hb]) (by rwa [ha,hb]),?_⟩
  unfold Represents
  rw [hgen]
  exact ⟨hpt,ha.symm,hb.symm⟩

theorem answer_exists (i : Query) : ∃ rs, Invalid i ∨ Answer i rs := by
  classical
  by_cases h : Invalid i
  · exact ⟨[],.inl h⟩
  let S := {p : ℂ × ℂ | Sol i p.1 p.2}
  let : Fintype S := (finite_sol i h).fintype
  have he : ∀ p : S, ∃ r, Sound i r ∧ Represents r p.1.1 p.1.2 := fun p =>
    row_exists h p.2
  choose f hf using he
  refine ⟨(Finset.univ : Finset S).toList.map f,.inr ⟨?_,?_⟩⟩
  · intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact (hf p).1
  · intro c z hcz
    let p : S := ⟨(c,z),hcz⟩
    exact ⟨f p,List.mem_map.mpr ⟨p,by simp,rfl⟩,(hf p).2⟩

abbrev Payload := List ℤ × List ℤ × List ℤ × ℕ
abbrev Req := List ℤ × ℕ × ℕ
def output (r : Row) : Payload :=
  ((base r).map diff,(lhs r).map diff,(rhs r).map diff,denom r)
def query (x : Req) : Query := (input x.1,x.2)

theorem output_prim : Primrec output := by
  have h : Primrec (fun p : W => p.map diff) :=
    list_map (g:=fun _ => diff) Primrec.id (Primrec₂.mk (diff_prim.comp snd))
  exact pair (h.comp base_prim) (pair (h.comp lhs_prim) (pair (h.comp rhs_prim) denom_prim))

theorem send_prim : Primrec fun rs : List Row => rs.map output :=
  list_map (g:=fun _ => output) Primrec.id (Primrec₂.mk (output_prim.comp snd))

theorem query_prim : Primrec query := pair (input_prim.comp fst) snd

noncomputable def fromList (l : List ℤ) :=
  l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)

theorem fromList_input (l : List ℤ) : fromList l = poly (input l) := by
  rw [fromList,fold_map,poly,pol,input_spec]

theorem fromList_output (p : W) : fromList (p.map diff) = poly p := fold_map _

def Decodes (r : Payload) (c z : ℂ) :=
  ∃ t : ℂ, Polynomial.aeval t (fromList r.1) = 0 ∧
    c = Polynomial.aeval t (fromList r.2.1) / ((r.2.2.2 : ℂ)+1) ∧
    z = Polynomial.aeval t (fromList r.2.2.1) / ((r.2.2.2 : ℂ)+1)

theorem decodes_out (r : Row) (c z : ℂ) :
    Decodes (output r) c z ↔ ∃ t, hit (base r) t = 0 ∧ c = pointA r t ∧ z = pointB r t := by
  simp only [Decodes,output,fromList_output,hit,pointA,pointB]

end ReturnCode

open ReturnCode in
theorem Conjectures.Erdos.Ms19ReturnResolution : (
by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    let dec := fun (r : (List ℤ × List ℤ × List ℤ × ℕ)) (c z : ℂ) =>
      ∃ t : ℂ, Polynomial.aeval t (P r.1) = 0 ∧
        c = Polynomial.aeval t (P r.2.1) / ((r.2.2.2 : ℂ)+1) ∧
        z = Polynomial.aeval t (P r.2.2.1) / ((r.2.2.2 : ℂ)+1)
    ∃ F : List ℤ × ℕ × ℕ → List (List ℤ × List ℤ × List ℤ × ℕ), Computable F ∧
    ∀ l : List ℤ, P l ≠ 0 → ∀ m n : ℕ, 1 ≤ n →
    let S := F (l,m,n)
    (∀ r ∈ S, Irreducible (P r.1) ∧ ∀ c z : ℂ, dec r c z →
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({c,z} : Set ℂ)) = (P r.1).natDegree) ∧
    ∀ c z : ℂ, ((∃ r ∈ S, dec r c z) ↔
      Polynomial.aeval c (P l) = 0 ∧
      (fun w : ℂ => w^2+c)^[m+n] z = (fun w : ℂ => w^2+c)^[m] z)
) := by
  classical
  obtain ⟨f,hf,h⟩ := Scan.select (H:=fun i rs => Invalid i ∨ Answer i rs) answer_scan answer_exists
  refine ⟨fun x => (f (query x)).map output,
    send_prim.to_comp.comp (hf.comp query_prim.to_comp),?_⟩
  intro l hl m n hn
  let i := query (l,m,n)
  have he : fromList l = poly i.1 := fromList_input l
  have hv : ¬ Invalid i := by
    rintro (hz|hz)
    · apply hl
      change fromList l = 0
      rw [he,poly,hz,Polynomial.map_zero]
    · exact (Nat.ne_of_gt hn) hz
  obtain ⟨hs,hc⟩ := (h i).resolve_left hv
  constructor
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hr' := hs r hr
    constructor
    · change Irreducible (fromList ((base r).map diff))
      rw [fromList_output]
      exact good_irred hr'.1
    · intro c z hd
      obtain ⟨t,ht,rfl,rfl⟩ := (decodes_out r c z).mp hd
      change _ = (fromList ((base r).map diff)).natDegree
      rw [fromList_output]
      exact degree_exact hr' ht
  intro c z
  change (∃ a ∈ (f i).map output, Decodes a c z) ↔ Polynomial.aeval c (fromList l) = 0 ∧ _
  rw [he]
  conv_rhs => rhs; rw [← sub_eq_zero]
  change (∃ a ∈ (f i).map output, Decodes a c z) ↔ Sol i c z
  constructor
  · rintro ⟨a,ha,hd⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,rfl,rfl⟩ := (decodes_out r c z).mp hd
    exact ((hs r hr).2 t ht).1
  · intro hcz
    obtain ⟨r,hr,hrep⟩ := hc c z hcz
    exact ⟨output r,List.mem_map.mpr ⟨r,hr,rfl⟩,(decodes_out r c z).mpr
      ⟨codeAt (param r) c z,hrep⟩⟩

import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PriceEvaluator
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry

/-! Join the local results. A price row is shared by all class assignments
of the same band multiset. Multiplicity and the sign are applied only
when matching the original certificate. -/
namespace Disc35.Replay
open Cert Grid Model Spline Pack Cover Source Quote
open Label (precision)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
structure Cost where
  p : Word
  lo : ℕ
  hi : ℕ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def priceNum (u : Bool) (p : Word) :=
  if p = [] then rate u 966 else prInt u p
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def priceDen (u : Bool) (p : Word) :=
  if p = [] then 1 else prDiv u p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def validCost (t : Cost) :=
  let p := t.p
  (p.all fun i => Nat.blt i 14) &&
  (p.isEmpty || (prOK false p && prOK true p)) &&
  Nat.ble (t.lo * 10000000000 * priceDen false p) (priceNum false p * precision) &&
  Nat.ble (priceNum true p * precision) (t.hi * 10000000000 * priceDen true p)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def matchesCost (ts : List Cost) (code l h : ℕ) :=
  let a := decode code
  ts.any (fun t => t.p == a.map forget &&
    Nat.ble (l * precision * denom a) (t.lo * scale) &&
    Nat.ble (t.hi * scale) (h * precision * denom a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def link (ts : List Cost) :=
  terms.all (fun r => matchesCost ts r.code r.lo r.hi) &&
  auxiliary.zipIdx.all (fun r => matchesCost ts r.2 0 r.1.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem price_local (t : Cost) (ht : validCost t = true) :
    (t.lo:ℝ) * 10000000000 ≤ rawPrice false t.p * precision ∧
    rawPrice true t.p * precision ≤ (t.hi:ℝ) * 10000000000 := by
  simp only [validCost,Bool.and_eq_true,Nat.ble_eq, List.all_eq_true,Nat.blt_eq] at ht
  have h (u : Bool) : Encl (priceDen false t.p) (priceDen true t.p)
      (rawPrice u t.p) (priceNum u t.p) := by
    by_cases hp : t.p = []
    · rw [priceDen,priceDen,priceNum,rawPrice,hp]
      exact ⟨by decide,by decide, Nat.cast_nonneg _,by simp,by simp⟩
    have hh := ht.1.1.2
    have hx : t.p.isEmpty = false := by cases he : t.p <;> simp_all
    rw [hx,Bool.false_or,Bool.and_eq_true] at hh
    rw [priceDen,priceDen,priceNum,ite_eq_right hp,ite_eq_right hp,ite_eq_right hp]
    exact price_interval _ ht.1.1.1 hp u (by cases u; exact hh.1; exact hh.2)
  have hl : (t.lo:ℝ)*10000000000*priceDen false t.p ≤ (priceNum false t.p:ℝ)*precision :=
    by exact_mod_cast ht.1.2
  have hu : (priceNum true t.p:ℝ)*precision ≤ (t.hi:ℝ)*10000000000*priceDen true t.p :=
    by exact_mod_cast ht.2
  constructor
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < priceDen false t.p by exact_mod_cast (h false).ap)
    exact hl.trans ((mul_le_mul_of_nonneg_right (h false).lo
      (Nat.cast_nonneg precision)).trans_eq (by ring))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < priceDen true t.p by exact_mod_cast (h true).bp)
  refine le_trans ?_ hu
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (h true).hi (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem prec_pos : (0:ℝ) < precision := by exact_mod_cast (by decide : 0 < precision)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem scale_pos : (0:ℝ) < scale := by exact_mod_cast (by decide : 0 < scale)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem unit_pos : (0:ℝ) < Cert.unit := by exact_mod_cast (by decide : 0 < Cert.unit)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem price_match {ts : List Cost} (ht : ts.all validCost = true)
    (i l h : ℕ) (he : matchesCost ts i l h = true) :
    (l:ℝ) ≤ quote false (decode i) * scale ∧ quote true (decode i)*scale ≤ h := by
  simp only [matchesCost,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at he
  obtain ⟨t,hm,⟨⟨he,hl⟩,hu⟩⟩ := he
  let a := decode i
  have hb := price_local t (List.all_eq_true.mp ht t hm)
  rw [he] at hb
  have hd : 0 < denom a := Nat.mul_pos (by positivity) (stab_pos a)
  have hd' : (0:ℝ) < 10000000000 * denom a := by positivity
  have hl' : (l:ℝ)*precision*denom a ≤ (t.lo:ℝ)*scale := by exact_mod_cast hl
  have hu' : (t.hi:ℝ)*scale ≤ (h:ℝ)*precision*denom a := by exact_mod_cast hu
  unfold quote
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd',div_le_iff₀ hd']
  constructor
  · apply le_of_mul_le_mul_right _ prec_pos
    have hh := mul_le_mul_of_nonneg_right hb.1 scale_pos.le
    unfold a at *
    linarith only [hh,hl']
  apply le_of_mul_le_mul_right _ prec_pos
  have hh := mul_le_mul_of_nonneg_right hb.2 scale_pos.le
  unfold a at *
  linarith only [hh,hu']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def credits (u : Bool) (r : Term) := if r.pos then r.weight*(if u then r.hi else r.lo) else 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def debits (u : Bool) (r : Term) := if r.pos then 0 else r.weight*(if u then r.lo else r.hi)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
noncomputable def balance (u : Bool) (rs : List Term) :=
  (↑(listSum (credits u) rs):ℝ) - ↑(listSum (debits u) rs)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem price_ledger {ts : List Cost} (ht : ts.all validCost = true)
    (rs : List Term) (hr : rs.all (fun r => matchesCost ts r.code r.lo r.hi) = true) :
    balance false rs ≤ listSum (signedTerm false) rs * scale ∧
    listSum (signedTerm true) rs * scale ≤ balance true rs := by
  induction rs with
  | nil => simp [balance]
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    have h := price_match ht r.code r.lo r.hi hr.1
    have hh := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) r.weight)
    have hk := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) r.weight)
    obtain ⟨ih1,ih2⟩ := ih hr.2
    unfold balance at *
    simp only [listSum_cons,Nat.cast_add]
    cases e : r.pos <;>
      simp only [credits,debits,signedTerm,e,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false,Nat.cast_zero,Nat.cast_mul] at * <;>
      constructor <;> linarith only [hh,hk,ih1,ih2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem aux_ledger {ts : List Cost} (ht : ts.all validCost = true)
    (rs : List ((ℕ × ℕ) × ℕ))
    (hr : rs.all (fun r => matchesCost ts r.2 0 r.1.2) = true) :
    listSum auxTerm rs * scale ≤ (↑(listSum (β:=ℕ) (fun r => r.1.1*r.1.2) rs):ℝ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    have h := (price_match ht _ _ _ hr.1).2
    rw [listSum_cons,listSum_cons,Nat.cast_add,Nat.cast_mul,add_mul,auxTerm,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (ih hr.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem ledger_numbers :
    listSum (credits false) terms = lower + listSum (debits false) terms ∧
    listSum (credits true) terms = upper + listSum (debits true) terms ∧
    listSum (β:=ℕ) (fun r => r.1.1*r.1.2) auxiliary.zipIdx = auxHi := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem prices_sound {ts : List Cost} (ht : ts.all validCost = true)
    (hl : link ts = true) :
    (lower:ℝ) ≤ price false * (scale*Cert.unit:ℝ) ∧
    price true * (scale*Cert.unit:ℝ) ≤ upper ∧
    auxPrice * (scale*Cert.unit:ℝ) ≤ auxHi := by
  rw [link,Bool.and_eq_true] at hl
  have h := price_ledger ht _ hl.1
  have ha := aux_ledger ht _ hl.2
  obtain ⟨h1,h2,h3⟩ := ledger_numbers
  have he (x : ℝ) : x / Cert.unit * (scale*Cert.unit:ℝ) = x * scale := by
    have := unit_pos
    field_simp
  rw [price,price,auxPrice,he,he,he]
  rw [balance,balance,h1,h2,Nat.cast_add,Nat.cast_add,add_sub_cancel_right,add_sub_cancel_right] at h
  rw [h3] at ha
  exact ⟨h.1,h.2,ha⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
/-- A checked subtree can be freely reordered with others, since the
order of addition of the exact real integrals is immaterial. -/
structure Chunk where
  s : Block
  result : Totals
  passed : check s result

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def add (a b : Totals) : Totals :=
  ⟨a.count+b.count,a.f+b.f,a.b+b.b,a.j+b.j⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def combine (cs : List Chunk) :=
  cs.foldr (fun c a => add c.result a) (⟨0,0,0,0⟩ : Totals)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
def roots (cs : List Chunk) := cs.flatMap Chunk.s

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem combine_sound (cs : List Chunk) :
    (combine cs).Encloses (enumerate (roots cs)) := by
  induction cs with
  | nil =>
    change Totals.Encloses ⟨0,0,0,0⟩ []
    constructor <;> simp
  | cons c cs ih =>
    have h := block_sound c.passed
    have e : enumerate (roots (c::cs)) = enumerate c.s ++ enumerate (roots cs) := by
      simp only [roots,enumerate,List.flatMap_cons,List.flatMap_append]
    rw [e,show combine (c::cs) = add c.result (combine cs) from rfl]
    constructor
    · rw [List.length_append,h.count_eq,ih.count_eq];rfl
    · simp only [add,Nat.cast_add,sum_append,add_mul]
      exact add_le_add h.source ih.source
    · rw [sum_append]
      exact add_nonneg h.err_nn ih.err_nn
    · simp only [add,Nat.cast_add,sum_append,add_mul]
      exact add_le_add h.err ih.err
    · rw [sum_append]
      exact add_nonneg h.sq_nn ih.sq_nn
    · simp only [add,Nat.cast_add,sum_append,add_mul]
      exact add_le_add h.sq ih.sq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem sum_perm {p q : Block} (h : p.Perm q) (f : Word → ℝ) :
    listSum f p = listSum f q := by
  have aux (l : Block) : listSum f l = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [aux,aux]
  exact (h.map f).sum_eq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem perm_cells (cs : List Chunk) (he : sorted (roots cs) = sorted seeds) :
    (enumerate (roots cs)).Perm cells := by
  have hp : (sorted (roots cs)).Perm (roots cs) := List.perm_insertionSort _ _
  have hq : (sorted seeds).Perm seeds := List.perm_insertionSort _ _
  rw [he] at hp
  exact (hp.symm.trans hq).flatMap_right branch

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem source_enclosures (cs : List Chunk) (he : sorted (roots cs) = sorted seeds) :
    (combine cs).Encloses cells := by
  have h := combine_sound cs
  have hp := perm_cells cs he
  obtain ⟨a,b,c,d,e,f⟩ := h
  rw [hp.length_eq] at a
  rw [sum_perm hp] at b c d e f
  exact ⟨a,b,c,d,e,f⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
structure Within (r : Totals) : Prop where
  n : r.count = 8984
  f : good * precision ≤ (precision + r.f) * scale
  b : r.b * scale ≤ bad * precision
  j : r.j * scale ≤ penalty * precision

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 15000 in
theorem replay_sound {cs : List Chunk} {ts : List Cost}
    (ht : ts.all validCost = true) (hl : link ts = true)
    (he : sorted (roots cs) = sorted seeds) (hw : Within (combine cs)) :
    Signed.Bounds (price false) (price true) auxPrice F B J := by
  obtain ⟨l,u,d⟩ := prices_sound ht hl
  have h := source_enclosures cs he
  obtain ⟨_,hf,hb,hj⟩ := hw
  have hf' : (good:ℝ)*precision ≤ ((precision:ℝ)+(combine cs).f)*scale := by exact_mod_cast hf
  have hb' : ((combine cs).b:ℝ)*scale ≤ (bad:ℝ)*precision := by exact_mod_cast hb
  have hj' : ((combine cs).j:ℝ)*scale ≤ (penalty:ℝ)*precision := by exact_mod_cast hj
  simp only [F,B,J,mass,zero_add]
  refine ⟨l,u,d,?_,?_,?_,h.err_nn,h.sq_nn⟩
  · apply le_of_mul_le_mul_right _ prec_pos
    have hh := mul_le_mul_of_nonneg_right h.source scale_pos.le
    linarith only [hh,hf']
  · apply le_of_mul_le_mul_right _ prec_pos
    have hh := mul_le_mul_of_nonneg_right h.err scale_pos.le
    linarith only [hh,hb']
  apply le_of_mul_le_mul_right _ prec_pos
  have hh := mul_le_mul_of_nonneg_right h.sq scale_pos.le
  linarith only [hh,hj']

end Disc35.Replay

namespace Disc35.Replay
open Cover Source

theorem all_clean (cs : List Chunk) {p : Word} (h : p ∈ enumerate (roots cs)) :
    clean p = true := by
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,hqc⟩ := List.mem_flatMap.mp hq
  exact List.all_eq_true.mp c.passed.1 p (List.mem_flatMap.mpr ⟨q,hqc,hp⟩)

end Disc35.Replay

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}
private abbrev Xb (d : ℕ) := Fin d → Bool
private abbrev MatB (d : ℕ) := Xb d → Xb d → ℝ
private def valB (x : Xb d) := ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
private def sn (a : Bool) (x : Xb d) : Xb (d+1) := Fin.snoc (α := fun _ => Bool) x a
private lemma vals (a : Bool) (x : Xb d) :
    valB (sn a x) = valB x + if a then 2^d else 0 := by
  unfold valB
  rw [Fin.sum_univ_castSucc]
  simp [sn]
private lemma vb (x : Xb d) : valB x < 2^d := by
  induction d with
  | zero => simp [valB]
  | succ d ih =>
    obtain ⟨⟨a,y⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (d+1) => Bool)).surjective x
    change valB (sn a y) < _
    rw [vals,pow_succ]
    specialize ih y
    split <;> omega
private lemma splitB (f : Xb (d+1) → ℝ) :
    ∑ x, f x = (∑ x : Xb d, f (sn false x)) + ∑ x : Xb d, f (sn true x) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (d+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl
private def massB (P : MatB d) := ∑ x, ∑ y, P x y
private def cutB (P : MatB d) := ∑ x, ∑ y, if valB x + valB y < 2^d then P x y else 0
private def blk (P : MatB (d+1)) (a b : Bool) : MatB d := fun x y => P (sn a x) (sn b y)
private lemma fourB (P : MatB (d+1)) :
    massB P = massB (blk P false false) + massB (blk P false true) +
      (massB (blk P true false) + massB (blk P true true)) := by
  unfold massB blk
  rw [splitB]
  simp only [splitB,sum_add_distrib]
private lemma cutRec (P : MatB (d+1)) :
    cutB P = massB (blk P false false) + cutB (blk P false true) +
      cutB (blk P true false) := by
  let F : MatB (d+1) := fun x y => if valB x + valB y < 2^(d+1) then P x y else 0
  change massB F = _
  have h (x y : Xb d) : valB x + valB y < 2^d * 2 := by have := vb x; have := vb y; omega
  have e (x y : Xb d) : valB x + (valB y + 2^d) < 2^d * 2 ↔ valB x + valB y < 2^d := by omega
  have g (x y : Xb d) : valB x + 2^d + valB y < 2^d * 2 ↔ valB x + valB y < 2^d := by omega
  have t (x y : Xb d) : ¬ valB x + 2^d + (valB y + 2^d) < 2^d * 2 := by omega
  rw [fourB]
  simp [massB,blk,F,vals,pow_succ,h,e,g,t,cutB]
private abbrev Bs (d : ℕ) := Finset (Fin d)
private abbrev hitB (A : Bs d) (u x : Xb d) := ∀ i ∈ A, x i = u i
private def cyB (P : MatB d) (A B : Bs d) (u v : Xb d) :=
  massB (fun x y => if hitB A u x ∧ hitB B v y then P x y else 0)
private def topB (A : Bs d) : Bs (d+1) := insert (Fin.last d) (A.map Fin.castSuccEmb)
private lemma topCard (A : Bs d) : (topB A).card = A.card + 1 := by
  unfold topB
  rw [card_insert_of_notMem,card_map]
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact Fin.castSucc_ne_last i hi
private lemma topHit (A : Bs d) (a b : Bool) (u x : Xb d) :
    hitB (topB A) (sn a u) (sn b x) ↔ b = a ∧ hitB A u x := by
  simp only [hitB,topB,forall_mem_insert,forall_mem_map,sn,Fin.snoc_last]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => by
    change Fin.snoc (α := fun _ : Fin (d+1) => Bool) x b i.castSucc = Fin.snoc (α := fun _ : Fin (d+1) => Bool) u a i.castSucc ↔ _
    rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
private lemma topCy (P : MatB (d+1)) (A B : Bs d) (a b : Bool) (u v : Xb d) :
    cyB P (topB A) (topB B) (sn a u) (sn b v) = cyB (blk P a b) A B u v := by
  unfold cyB
  rw [fourB]
  cases a <;> cases b <;> simp [massB,blk,topHit]
private def unifB (P : MatB d) (r : ℕ) (z : ℝ) :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ A B : Bs d, A.card+B.card ≤ 2*r → ∀ u v,
    cyB P A B u v = z / 2^(A.card+B.card)
private lemma uMass {P : MatB d} {r : ℕ} {z : ℝ} (h : unifB P r z) : massB P = z := by
  simpa [cyB,hitB] using h.2 ∅ ∅ (by simp) (fun _ => false) (fun _ => false)
private lemma uBlock {P : MatB (d+1)} {r : ℕ} {z : ℝ} (h : unifB P (r+1) z)
    (a b : Bool) : unifB (blk P a b) r (z/4) := by
  refine ⟨fun x y => h.1 _ _,?_⟩
  intro A B hc u v
  rw [← topCy,h.2 _ _ (by rw [topCard,topCard];omega),topCard,topCard,
      show A.card+1+(B.card+1) = A.card+B.card+2 by omega,pow_add]
  ring
private lemma uBound {P : MatB d} {r : ℕ} {z : ℝ} (h : unifB P r z) :
    0 ≤ cutB P ∧ cutB P ≤ z := by
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split <;> simp [h.1]
  · rw [← uMass h]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => by split <;> simp [h.1]
private lemma upperB {r : ℕ} {z : ℝ} {P Q : MatB d} (hd : r ≤ d)
    (hp : unifB P r z) (hq : unifB Q r z) : |cutB P - cutB Q| ≤ z / 2^r := by
  induction r generalizing d z with
  | zero =>
    rw [pow_zero,div_one,abs_sub_le_iff]
    constructor <;> linarith [(uBound hp).1,(uBound hp).2,(uBound hq).1,(uBound hq).2]
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      have a := abs_sub_le_iff.mp (ih (by omega : r ≤ d) (uBlock hp false true) (uBlock hq false true))
      have b := abs_sub_le_iff.mp (ih (by omega : r ≤ d) (uBlock hp true false) (uBlock hq true false))
      rw [cutRec,cutRec Q,uMass (uBlock hp false false),uMass (uBlock hq false false),
        abs_sub_le_iff,pow_succ]
      rw [show z / ((2:ℝ)^r*2) = z/4/2^r + z/4/2^r by ring]
      constructor <;> linarith [a.1,a.2,b.1,b.2]
private def lowB (A : Bs d) : Bs (d+1) := A.map Fin.castSuccEmb
private lemma lowHit (A : Bs d) (a : Bool) (u : Xb (d+1)) (x : Xb d) :
    hitB (lowB A) u (sn a x) ↔ hitB A (fun i => u i.castSucc) x := by
  simp only [hitB,lowB,forall_mem_map]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change Fin.snoc (α := fun _ : Fin (d+1) => Bool) x a i.castSucc = _ ↔ _
  rw [Fin.snoc_castSucc]
  rfl
private lemma topHit' (A : Bs d) (a : Bool) (u : Xb (d+1)) (x : Xb d) :
    hitB (topB A) u (sn a x) ↔ a = u (Fin.last d) ∧ hitB A (fun i => u i.castSucc) x := by
  change (∀ i ∈ insert (Fin.last d) (lowB A), sn a x i = u i) ↔ _
  rw [forall_mem_insert]
  exact and_congr (by simp [sn]) (lowHit A a u x)
private lemma maskCases (S : Bs (d+1)) : ∃ A : Bs d, S = lowB A ∨ S = topB A := by
  let A := univ.filter fun i : Fin d => i.castSucc ∈ S
  have e (i : Fin d) : i.castSucc ∈ lowB A ↔ i.castSucc ∈ S := by
    change Fin.castSuccEmb i ∈ A.map Fin.castSuccEmb ↔ _
    simp only [mem_map,EmbeddingLike.apply_eq_iff_eq,exists_eq_right]
    simp [A]
  have h : Fin.last d ∉ lowB A := by
    intro hm
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact Fin.castSucc_ne_last i hi
  refine ⟨A,?_⟩
  by_cases hs : Fin.last d ∈ S
  · right
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [topB,hs]
    · change j.castSucc ∈ S ↔ j.castSucc ∈ insert (Fin.last d) (lowB A)
      simp [e]
  · left
    ext i
    exact Fin.lastCases (by simp [hs,h] : Fin.last d ∈ S ↔ Fin.last d ∈ lowB A)
      (fun j => (e j).symm) i
private lemma countB (A : Bs d) (u : Xb d) :
    (∑ x : Xb d, if hitB A u x then (1:ℝ) else 0) = 2^d / 2^A.card := by
  induction d with
  | zero =>
    have ha : A = ∅ := by ext i; exact Fin.elim0 i
    simp [ha,hitB,Xb]
  | succ d ih =>
    obtain ⟨B,rfl|rfl⟩ := maskCases A
    · rw [splitB]
      simp only [lowHit,ih,pow_succ]
      rw [show (lowB B).card = B.card from card_map _]
      ring
    · rw [splitB,topCard]
      cases h : u (Fin.last d) <;>
        simp only [topHit',h,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,
          ite_false,sum_const_zero,zero_add,add_zero,ih,pow_succ] <;> ring
private lemma uniformCy (A B : Bs d) (u v : Xb d) :
    cyB (fun _ _ => 1) A B u v = (2:ℝ)^d * 2^d / 2^(A.card+B.card) := by
  have e (x y : Xb d) : (if hitB A u x ∧ hitB B v y then (1:ℝ) else 0) =
      (if hitB A u x then 1 else 0) * (if hitB B v y then 1 else 0) := by
    split_ifs <;> simp_all
  unfold cyB massB
  simp only [e,← mul_sum,← sum_mul,countB,pow_add]
  ring
private def diffB (P : MatB d) (f : ℤ → ℝ) :=
  massB (fun x y => f ((valB x:ℤ)-valB y)*P x y)
private def prevB (x : Xb (d+1)) : Xb d := fun i => x i.castSucc
private def upB (P : MatB d) : MatB (d+1) := fun x y =>
  if x (Fin.last d) = y (Fin.last d) then -P (prevB x) (prevB y) else P (prevB x) (prevB y)
private lemma prevSn (x : Xb d) (a : Bool) : prevB (sn a x) = x := by
  funext i; simp [prevB,sn]
private lemma upSn (P : MatB d) (a b : Bool) (x y : Xb d) :
    upB P (sn a x) (sn b y) = if a = b then -P x y else P x y := by
  simp only [upB,prevSn]
  simp [sn]
private lemma lastSn (x : Xb d) (a : Bool) : sn a x (Fin.last d) = a := by simp [sn]
private lemma negIf (p : Prop) [Decidable p] (z : ℝ) : (if p then -z else 0) = -(if p then z else 0) := by split <;> simp
private lemma upRow (P : MatB d) (x : Xb (d+1)) : ∑ y, upB P x y = 0 := by
  rw [splitB]
  cases e : x (Fin.last d) <;> simp [upB,e,lastSn,prevSn,sum_neg_distrib]
private lemma upCol (P : MatB d) (y : Xb (d+1)) : ∑ x, upB P x y = 0 := by
  rw [splitB]
  cases e : y (Fin.last d) <;> simp [upB,e,lastSn,prevSn,sum_neg_distrib]
private lemma upCy {P : MatB d} {r : ℕ}
    (h : ∀ A B : Bs d, A.card+B.card ≤ 2*r → ∀ u v, cyB P A B u v = 0)
    (A B : Bs (d+1)) (hc : A.card+B.card ≤ 2*(r+1)) (u v : Xb (d+1)) :
    cyB (upB P) A B u v = 0 := by
  obtain ⟨S,rfl|rfl⟩ := maskCases A <;> obtain ⟨T,rfl|rfl⟩ := maskCases B
  · unfold cyB
    rw [fourB]
    simp [massB,blk,lowHit,upSn,negIf,sum_neg_distrib]
  · unfold cyB
    rw [fourB]
    cases e : v (Fin.last d) <;>
      simp [massB,blk,lowHit,topHit',e,upSn,negIf,sum_neg_distrib]
  · unfold cyB
    rw [fourB]
    cases e : u (Fin.last d) <;>
      simp [massB,blk,lowHit,topHit',e,upSn,negIf,sum_neg_distrib]
  · rw [topCard,topCard] at hc
    have hh := h S T (by omega) (prevB u) (prevB v)
    unfold cyB at *
    rw [fourB]
    cases e : u (Fin.last d) <;> cases g : v (Fin.last d) <;>
      simp [massB,blk,topHit',e,g,upSn,negIf,sum_neg_distrib] <;>
      exact hh
private lemma upDiff {P : MatB d} (h : ∀ f, diffB P f = 0) (f : ℤ → ℝ) :
    diffB (upB P) f = 0 := by
  unfold diffB
  rw [fourB]
  have h1 := h f
  have h2 := h (fun z => f (z-(2:ℤ)^d))
  have h3 := h (fun z => f (z+(2:ℤ)^d))
  have e (a b c : ℤ) : a - (b+c) = a-b-c := by ring
  have g (a b c : ℤ) : a+c-b = a-b+c := by ring
  simp only [diffB,massB] at h1 h2 h3
  simp [massB,blk,upSn,vals,sub_add_eq_sub_sub,add_sub_add_right_eq_sub,
    mul_neg,sum_neg_distrib,h1,h2,h3,g]
private lemma upCut {P : MatB d} (h : massB P = 0) :
    cutB (upB P) = 2 * cutB P := by
  rw [cutRec]
  unfold massB at h
  simp [cutB,massB,blk,upSn,sum_neg_distrib,h,two_mul]
private def seedB (d : ℕ) : MatB (d+1) := fun x y =>
  if x (Fin.last d) = y (Fin.last d) then (if x (Fin.last d) then -1 else 1) else 0
private lemma seedDiff (f : ℤ → ℝ) : diffB (seedB d) f = 0 := by
  unfold diffB
  rw [fourB]
  simp [massB,blk,seedB,lastSn,vals,sum_neg_distrib]
private lemma seedCut : cutB (seedB d) = (2:ℝ)^d * 2^d := by
  rw [cutRec]
  simp [massB,blk,seedB,lastSn,cutB,Xb,Fintype.card_fun]
private def scaleB (d : ℕ) := (2:ℝ)^d * 2^d
private lemma sPos (d : ℕ) : 0 < scaleB d := by unfold scaleB; positivity
private lemma zeroMass {P : MatB d} (h : ∀ f, diffB P f = 0) : massB P = 0 := by
  simpa [diffB] using h (fun _ => 1)
private lemma buildB (r d : ℕ) (hd : r < d) :
    ∃ P : MatB d, (∀ x y, |P x y| ≤ 1) ∧ (∀ f, diffB P f = 0) ∧
      (∀ A B : Bs d, A.card+B.card ≤ 2*r → ∀ u v, cyB P A B u v = 0) ∧
      cutB P = scaleB d / (4*2^r) ∧
      (0 < r → ∀ x, (∑ y, P x y) = 0 ∧ (∑ y, P y x) = 0) := by
  induction r generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      refine ⟨seedB d,?_,seedDiff,?_,?_,by simp⟩
      · intro x y
        unfold seedB
        split_ifs <;> norm_num
      · intro A B h u v
        have ha : A = ∅ := card_eq_zero.mp (by omega)
        have hb : B = ∅ := card_eq_zero.mp (by omega)
        simpa [ha,hb,cyB,hitB] using (zeroMass (P := seedB d) seedDiff)
      · rw [seedCut]
        simp only [scaleB,pow_succ,pow_zero]
        ring
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨P,hp,hf,hc,he,_⟩ := ih d (by omega)
      refine ⟨upB P,?_,upDiff hf,upCy hc,?_,fun _ x => ⟨upRow P x,upCol P x⟩⟩
      · intro x y
        unfold upB
        split <;> simp [hp]
      · rw [upCut (zeroMass hf),he]
        simp only [scaleB,pow_succ]
        ring
private def lawB (P : MatB d) (r : ℕ) :=
  (∀ x y, 0 ≤ P x y) ∧
  (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
  ∀ A B : Bs d, A.card+B.card ≤ 2*r → ∀ u v,
    cyB P A B u v = 1/(2:ℝ)^(A.card+B.card)
private def plusB (P : MatB d) : MatB d := fun x y => (1 + P x y) / scaleB d
private lemma plusCy (P : MatB d) (A B : Bs d) (u v : Xb d) :
    cyB (plusB P) A B u v = (cyB (fun _ _ => 1) A B u v + cyB P A B u v) / scaleB d := by
  simp only [cyB,massB,plusB,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> simp
private lemma plusLaw {P : MatB d} {r : ℕ} (hp : ∀ x y, |P x y| ≤ 1)
    (hm : ∀ x, (∑ y, P x y) = 0 ∧ (∑ y, P y x) = 0)
    (hc : ∀ A B : Bs d, A.card+B.card ≤ 2*r → ∀ u v, cyB P A B u v = 0) :
    lawB (plusB P) r := by
  refine ⟨fun x y => div_nonneg (by linarith [(abs_le.mp (hp x y)).1]) (sPos d).le,?_,?_⟩
  · intro x
    simp only [plusB,div_eq_mul_inv,← sum_mul,sum_add_distrib,(hm x).1,(hm x).2]
    simp [Xb,scaleB]
    <;> field_simp
  · intro A B h u v
    rw [plusCy,hc A B h u v,uniformCy,add_zero]
    unfold scaleB
    field_simp
private def diagB (P : MatB d) (k : ℤ) :=
  ∑ x, ∑ y, if (valB x:ℤ)-valB y = k then P x y else 0
private lemma diagEq {P : MatB d} (hf : ∀ f, diffB P f = 0) (k : ℤ) :
    diagB (plusB P) k = diagB (plusB (fun _ _ => 0) : MatB d) k := by
  have h := hf (fun z => if z = k then 1 else 0)
  simp [diffB,massB] at h
  apply sub_eq_zero.mp
  conv_rhs => rw [← zero_div (scaleB d),← h]
  simp only [diagB,plusB,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> ring
private lemma cutEq (P : MatB d) :
    cutB (plusB P) - cutB (plusB (fun _ _ => 0) : MatB d) = cutB P / scaleB d := by
  simp only [cutB,plusB,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> ring

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Mbr13 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
let d := 10*r
let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
let ok := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 (∀ x y, 0 ≤ P x y) ∧
 (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
 ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Fin d → Bool,
 (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j) then P x y else 0) =
  1/(2:ℝ)^(A.card+B.card)
let D := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℤ) =>
 ∑ x, ∑ y, if (val x:ℤ)-val y = k then P x y else 0
let F := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 ∑ x, ∑ y, if val x + val y < 2^d then P x y else 0
let good := fun P Q => ok P ∧ ok Q ∧ ∀ k, D P k = D Q k
(∀ P Q, good P Q → |F P-F Q| ≤ C/(2:ℝ)^r) ∧
∃ P Q, good P Q ∧ c/(2:ℝ)^r ≤ |F P-F Q|) := by
  refine ⟨1/4,1,by norm_num,by norm_num,1,le_rfl,?_⟩
  intro r hr
  constructor
  · intro P Q h
    have hp : lawB P r := h.1
    have hq : lawB Q r := h.2.1
    exact upperB (d := 10*r) (r := r) (z := 1) (P := P) (Q := Q) (by omega)
      ⟨hp.1,hp.2.2⟩ ⟨hq.1,hq.2.2⟩
  · obtain ⟨W,hw,hf,hc,he,hm⟩ := buildB r (10*r) (by omega)
    have hq : lawB (plusB (fun _ _ => 0) : MatB (10*r)) r := by
      apply plusLaw
      · simp
      · simp
      · simp [cyB,massB]
    refine ⟨plusB W,plusB (fun _ _ => 0),⟨plusLaw hw (hm hr) hc,hq,diagEq hf⟩,?_⟩
    change (1:ℝ)/4/2^r ≤ |cutB (plusB W) - cutB (plusB (fun _ _ => 0) : MatB (10*r))|
    rw [cutEq,he,abs_of_pos (by have := sPos (10*r); positivity)]
    have := sPos (10*r)
    exact le_of_eq (by field_simp)

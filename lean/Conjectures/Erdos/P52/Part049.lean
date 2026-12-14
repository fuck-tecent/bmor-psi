import Mathlib
import Conjectures.Erdos.P52.Part007
import Conjectures.Erdos.P52.Part047
import Conjectures.Erdos.P52.Part048

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace HybridWords
noncomputable section
open Classical Finset SeparationCost
open Real (log)

variable {K X Y I J : Type} [Field K] [Fintype J] [DecidableEq J] [Fintype I]
  {A E G B : I → J → X → Y → K} {c d β : ℝ}

def work (J X : Type) [Fintype J] [Fintype X] : ℝ :=
  Fintype.card J * log (Fintype.card X)

set_option maxHeartbeats 4000000 in
lemma expand (u v : J → K) :
    (∏ j, (u j + v j)) = ∑ T : Finset J, ∏ j, if j ∈ T then u j else v j := by
  rw [Finset.prod_add, powerset_univ]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.prod_ite]
  simp [show (univ.filter fun j => j ∉ t) = univ \ t by ext;simp]

def letter (B E G : I → J → X → Y → K) (S T : Finset J)
    (i : I) (j : J) (x : X) (y : Y) :=
  if j ∈ T then (if j ∈ S then E i j x y else 0)
  else if j ∈ S then G i j x y else B i j x y

def full (B A : I → J → X → Y → K) (S : Finset J)
    (x : J → X) (y : I × (J → Y)) : K :=
  ∏ j, if j ∈ S then A y.1 j (x j) (y.2 j) else B y.1 j (x j) (y.2 j)

def pattern (B E G : I → J → X → Y → K) (S T : Finset J)
    (x : J → X) (y : I × (J → Y)) : K :=
  ∏ j, letter B E G S T y.1 j (x j) (y.2 j)

def tail (B A : I → J → X → Y → K) (β : ℝ) (x : J → X) (y : I × (J → Y)) : K :=
  ∑ S : Finset J, if β * Fintype.card J < (S.card:ℝ) then full B A S x y else 0

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma opened (h : ∀ i j x y, A i j x y = E i j x y + G i j x y) (S : Finset J)
    (x : J → X) (y : I × (J → Y)) : full B A S x y = ∑ T, pattern B E G S T x y := by
  let u (j : J) := if j ∈ S then E y.1 j (x j) (y.2 j) else 0
  let v (j : J) := if j ∈ S then G y.1 j (x j) (y.2 j) else B y.1 j (x j) (y.2 j)
  refine Eq.trans ?_ (expand u v)
  exact prod_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [u,v,h,hj]

set_option maxHeartbeats 4000000 in
lemma bits (J : Type) [Fintype J] :
    log (Fintype.card (Finset J)) = Fintype.card J * log 2 := by
  rw [Fintype.card_finset,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

set_option maxHeartbeats 4000000 in
lemma budget (S : Finset J) (a d : ℝ) :
    (∑ j, (a - if j ∈ S then d else 0)) = Fintype.card J * a - S.card * d := by
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul]

variable [Fintype X]

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma first (he : ∀ j, Bound (log (Fintype.card X) - c)
    (fun x (y : I × Y) => E y.1 j x y.2))
    (B G : I → J → X → Y → K) (S T : Finset J) :
    Bound (work J X - (S ∩ T).card * c) (pattern B E G S T) := by
  unfold pattern work
  rw [← budget (S ∩ T)]
  let F (j : J) (x : J → X) (y : I × (J → Y)) := letter B E G S T y.1 j (x j) (y.2 j)
  apply SeparationCost.product (F:=F)
  intro j
  by_cases hj : j ∈ S ∩ T
  · rw [ite_eq_left hj]
    have hw := (he j).pull (fun x : J → X => x j) (fun y : I × (J → Y) => (y.1,y.2 j))
    simpa only [F,letter,ite_eq_left (mem_inter.mp hj).1,ite_eq_left (mem_inter.mp hj).2] using hw
  · rw [ite_eq_right hj,sub_zero]
    exact (Bound.fore (fun x (y : I × Y) => letter B E G S T y.1 j x y.2)).pull
      (fun x : J → X => x j) (fun y : I × (J → Y) => (y.1,y.2 j))

set_option maxHeartbeats 4000000 in
lemma second (hg : ∀ i j, Bound (log (Fintype.card X) - d) (G i j))
    (B E : I → J → X → Y → K) (S T : Finset J) :
    Bound (log (Fintype.card I) + (work J X - (S \ T).card * d))
      (pattern B E G S T) := by
  unfold work
  rw [← budget (S \ T)]
  let F (i : I) (x : J → X) (y : J → Y) := ∏ j, letter B E G S T i j (x j) (y j)
  apply SeparationCost.stack (F:=F)
  intro i
  apply SeparationCost.product
    (F:=fun j (x:J → X) (y:J → Y) => letter B E G S T i j (x j) (y j))
  intro j
  by_cases hj : j ∈ S \ T
  · rw [ite_eq_left hj]
    have hw := (hg i j).pull (fun x : J → X => x j) (fun y : J → Y => y j)
    simpa only [letter,ite_eq_left (mem_sdiff.mp hj).1,ite_eq_right (mem_sdiff.mp hj).2] using hw
  · rw [ite_eq_right hj,sub_zero]
    exact (Bound.fore (letter B E G S T i j)).pull (fun x : J → X => x j) (fun y : J → Y => y j)

set_option maxHeartbeats 4000000 in
theorem horizontal (B : I → J → X → Y → K)
    (h : ∀ i j x y, A i j x y = E i j x y + G i j x y)
    (he : ∀ j, Bound (log (Fintype.card X) - c)
      (fun x (y : I × Y) => E y.1 j x y.2))
    (hg : ∀ i j, Bound (log (Fintype.card X) - d) (G i j))
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : log (Fintype.card I) ≤ β * Fintype.card J * (d-c)/2) :
    Bound (work J X - Fintype.card J * (β*c/2 - 2*log 2)) (tail B A β) := by
  let w := work J X - β * Fintype.card J * c / 2
  have aux (S T : Finset J) (hs : β*Fintype.card J < (S.card:ℝ)) :
      Bound w (pattern B E G S T) := by
    by_cases h0 : β * Fintype.card J / 2 ≤ ((S ∩ T).card:ℝ)
    · exact (first he B G S T).mono (by
        unfold w; linarith only [mul_le_mul_of_nonneg_right h0 hc])
    · have h1 : β * Fintype.card J / 2 ≤ ((S \ T).card:ℝ) := by
        have hu : ((S ∩ T).card:ℝ) + (S \ T).card = S.card := by
          exact_mod_cast S.card_inter_add_card_sdiff T
        linarith only [hs,hu,h0]
      exact (second hg B E S T).mono (by
        unfold w; linarith only [hi,mul_le_mul_of_nonneg_right h1 hd])
  let V (S : Finset J) (x : J → X) (y : I × (J → Y)) :=
    if β*Fintype.card J < (S.card:ℝ) then full B A S x y else 0
  have hp (S : Finset J) : Bound (log (Fintype.card (Finset J)) + w) (V S) := by
    by_cases hs : β*Fintype.card J < (S.card:ℝ)
    · simp only [V,ite_eq_left hs,opened h]
      exact SeparationCost.total (F:=pattern B E G S) fun t => aux S t hs
    · simp only [V,ite_eq_right hs]
      exact
        (Bound.zero (X:=J → X) (Y:=I × (J → Y)) (K:=K) (log (Fintype.card (Finset J)) + w))
  exact (SeparationCost.total hp).mono (by rw [bits];unfold w; exact le_of_eq (by ring))

end
end HybridWords
end

section
namespace SymbolCost
noncomputable section
open Classical Finset SeparationCost HybridWords Separate
open Real (log)

variable {K X Y I J D B V : Type} [Field K]
    [Fintype J] [DecidableEq J] [Fintype I]
    {A P : I → J → D × B → D × V → K} {a β : ℝ}

def cross (M : D × B → D × V → K) (z : B × V) (r : D × D) : K :=
  M (r.1,z.1) (r.2,z.2)

def pair (x : J → D) (u : J → B) := fun j => (x j,u j)

def upright (Q : (J → D × B) → I × (J → D × V) → K)
    (z : (J → B) × (J → V)) (r : I × (J → D) × (J → D)) : K :=
  Q (pair r.2.1 z.1) (r.1,pair r.2.2 z.2)

set_option maxHeartbeats 4000000 in
lemma vertical (hA : ∀ i j, Bound a (cross (A i j))) (hP : ∀ i j, Bound a (cross (P i j)))
    (β : ℝ) :
    Bound (log (Fintype.card I) + Fintype.card J * (a + log 2)) (upright (tail P A β)) := by
  let cost := Fintype.card J * a
  let term (i : I) (S : Finset J) (z : (J → B) × (J → V)) (r : (J → D) × (J → D)) :=
    if β * Fintype.card J < (S.card:ℝ) then upright (full P A S) z (i,r) else 0
  have hm (i : I) (S : Finset J) : Bound cost (term i S) := by
    by_cases h : β * Fintype.card J < (S.card:ℝ)
    · let F (j : J) (z : (J → B) × (J → V)) (r : (J → D) × (J → D)) :=
        cross (if j ∈ S then A i j else P i j) (z.1 j,z.2 j) (r.1 j,r.2 j)
      have hc (j : J) : Bound a (F j) := by
        have hd : Bound a (cross (if j ∈ S then A i j else P i j)) := by
          split
          · exact hA i j
          exact hP i j
        exact hd.pull (fun z : (J → B) × (J → V) => (z.1 j,z.2 j))
          (fun r : (J → D) × (J → D) => (r.1 j,r.2 j))
      have he : term i S = fun z r => ∏ j, F j z r := by
        funext z r
        simp only [term,ite_eq_left h,upright,full,pair]
        exact prod_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [F,cross,hj]
      rw [he]
      simpa only [sum_const,card_univ,nsmul_eq_mul,cost] using
        SeparationCost.product (c:=fun _ => a) hc
    · simp only [term,ite_eq_right h]
      exact Bound.zero _
  have hb := SeparationCost.stack (fun i => SeparationCost.total (hm i))
  exact hb.mono (by rw [bits];unfold cost;apply le_of_eq;ring)

variable [Fintype X] [Fintype Y]

set_option maxHeartbeats 4000000 in
lemma symbol (R : D → D → K) (mask : D × D → X) (F : X → V → B → K) :
    SumOf (Fintype.card X) (fun z : B × V =>
      fun r : D × D => R r.2 r.1 * F (mask r) z.2 z.1) := by
  refine ⟨X,inferInstance,le_rfl,fun z x => F x z.2 z.1,
    fun r x => if x = mask r then R r.2 r.1 else 0,?_⟩
  intro z r
  simp [mul_comm]

set_option maxHeartbeats 4000000 in
lemma symbols (R : D → D → K) (u : D → X) (v : D → Y)
    (F : X → V → B → K) (G : Y → V → B → K) :
    let c := log (Fintype.card (X ⊕ Y))
    Bound c (cross (fun (l : D × B) (r : D × V) =>
        R r.1 l.1 * (F (u l.1) r.2 l.2 - G (v r.1) r.2 l.2))) ∧
    Bound c (cross (fun (l : D × B) (r : D × V) => R r.1 l.1 * G (v r.1) r.2 l.2)) := by
  have hx := symbol R (u ∘ Prod.fst) F
  have hy := symbol R (v ∘ Prod.snd) G
  refine ⟨⟨_,card_exp (X ⊕ Y),?_⟩,⟨_,card_exp (X ⊕ Y),?_⟩⟩
  · rw [Fintype.card_sum]
    change SumOf _ (fun z : B × V => fun r : D × D =>
      R r.2 r.1 * (F (u r.1) z.2 z.1 - G (v r.2) z.2 z.1))
    simp only [sub_eq_add_neg,mul_add,mul_neg]
    exact hx.plus hy.neg
  · exact hy.mono (by rw [Fintype.card_sum];omega)

end
end SymbolCost
end

section
namespace PacketCosts
noncomputable section
open Classical Finset SeparationCost HybridWords SymbolCost
open Real (log exp)
variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

def bottom (i : I) (j : J) (u : D × w.B) (z : D × w.V) :=
  (A i j z.1 u.1 : ZMod p) * w.G i j (y z.1) z.2 u.2

def diff (i : I) (j : J) (u : D × w.B) (z : D × w.V) :=
  (A i j z.1 u.1 : ZMod p) * (w.F (x u.1) z.2 u.2 - w.G i j (y z.1) z.2 u.2)

def errors := tail (bottom w) (diff w) β

set_option maxHeartbeats 4000000 in
lemma dimension {n m c r : ℕ} (hm : 0 < m)
    (h : n*2^r ≤ c*m) {u : ℝ} (hc : (c:ℝ) ≤ exp (r*log 2-u)) :
    (n:ℝ) ≤ exp (log m-u) := by
  have he : (n:ℝ)*2^r ≤ (c:ℝ)*m := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^r)
  refine (he.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))).trans_eq ?_
  rw [show (r:ℝ)*log 2-u = (r:ℝ)*log 2 + (-u) by ring, Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_sub,Real.exp_log (by positivity), Real.exp_neg]
  ring

def gain (β c : ℝ) := β*c/2 - 2*log 2

variable [Fintype I] [Nonempty D]

set_option maxHeartbeats 4000000 in
theorem across {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : (k:ℝ) ≤ exp (r*log 2-c)) (hl : (l:ℝ) ≤ exp (v*log 2-d))
    (hi : log (Fintype.card I) ≤ β * Fintype.card J * (d-c)/2) :
    Bound (work J (D × w.B) - Fintype.card J * gain β c) (errors w) := by
  choose E G he hg hs using w.costs
  let P := fun i j (u : D × w.B) (z : D × w.V) => E j i z u
  let Q := fun i j (u : D × w.B) (z : D × w.V) => G j i z u
  refine horizontal (E:=P) (G:=Q) (bottom w) ?_ ?_ ?_ hc hd hi
  · intro i j u z
    exact congrArg (fun M => M z u) (he j i)
  · intro j
    refine ⟨_,dimension Fintype.card_pos (hg j) hk,?_⟩
    exact (Separate.of_matrix (MatrixCoding.stack (E j))).swap
  · intro i j
    exact ⟨_,dimension Fintype.card_pos (hs j i) hl,(Separate.of_matrix (G j i)).swap⟩

omit [Nonempty D] in
set_option maxHeartbeats 4000000 in
theorem up [Fintype X] [Fintype Y] :
    Bound (log (Fintype.card I) + Fintype.card J *
      (log (Fintype.card (X ⊕ Y)) + log 2)) (upright (errors w)) := by
  have h := fun i j => symbols (fun z u => (A i j z u:ZMod p)) x y
    (fun z a b => w.F z a b) (fun z a b => w.G i j z a b)
  exact vertical (A:=diff w) (P:=bottom w) (fun i j => (h i j).1) (fun i j => (h i j).2) β

end
end PacketCosts
end

section
namespace GoodTerms
noncomputable section
open Classical Finset PacketCosts HybridWords DecodingMatrices
open scoped Kronecker

variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)
variable (i : I) (u z : J → D)

 
def scalar (A : I → J → Matrix D D ℤ) (i : I) (u z : J → D) :=
  ∏ j, A i j (z j) (u j)

def slice (s : Finset J) (j : J) : Matrix w.V w.B (ZMod p) :=
  if j ∈ s then w.F (x (u j)) - w.G i j (y (z j)) else w.G i j (y (z j))

def block (s : Finset J) : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  (scalar A i u z:ZMod p) • together (slice w i u z s)

def raw : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  (scalar A i u z:ZMod p) • together (fun j => w.F (x (u j)))

def remainder : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  Matrix.of fun e b => errors w (SymbolCost.pair u b) (i,SymbolCost.pair z e)

set_option maxHeartbeats 4000000 in
lemma raw_sum : raw w i u z = ∑ s, block w i u z s := by
  unfold raw block
  rw [← Finset.smul_sum]
  congr 1
  ext a b
  rw [Matrix.sum_apply]
  let R (j : J) := w.G i j (y (z j)) (a j) (b j)
  let F (j : J) := w.F (x (u j)) (a j) (b j)
  have h := expand (fun j => F j - R j) R
  simp only [sub_add_cancel] at h
  refine h.trans (sum_congr rfl fun s _ => ?_)
  exact prod_congr rfl fun j _ => by by_cases hj : j ∈ s <;> simp [slice,hj,F,R]

set_option maxHeartbeats 4000000 in
lemma remainder_sum : remainder w i u z =
    ∑ s : Finset J, if β * Fintype.card J < (s.card:ℝ) then block w i u z s else 0 := by
  ext e b
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : β * Fintype.card J < (s.card:ℝ)
  · simp only [ite_eq_left hs,block,Matrix.smul_apply,smul_eq_mul,scalar,
      Int.cast_prod,together,Matrix.of_apply,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      by_cases hj : j ∈ s <;> simp [diff,bottom,hj,slice,SymbolCost.pair,Matrix.sub_apply]
  · simp [hs]

set_option maxHeartbeats 4000000 in
lemma kept : raw w i u z - remainder w i u z =
    ∑ s : Finset J, if (s.card:ℝ) ≤ β * Fintype.card J then block w i u z s else 0 := by
  rw [raw_sum,remainder_sum,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by
    rcases le_or_gt (s.card:ℝ) (β * Fintype.card J) with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]

end
end GoodTerms
end

section
namespace RestoreIdentity
noncomputable section
open Classical Finset PacketCosts DecodingMatrices GoodTerms
open scoped Kronecker

set_option maxHeartbeats 4000000 in
lemma sum_tensor {K I U V X Y : Type} [Field K] [Fintype I]
    (T : Matrix X Y K) (A : I → Matrix V U K) :
    (∑ i, A i) ⊗ₖ T = ∑ i, A i ⊗ₖ T := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,sum_mul]

set_option maxHeartbeats 4000000 in
lemma sub_tensor {K U V X Y : Type} [Field K]
    (T : Matrix X Y K) (A B : Matrix V U K) :
    (A-B) ⊗ₖ T = A ⊗ₖ T - B ⊗ₖ T := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

set_option maxHeartbeats 4000000 in
lemma projected (i : I) (u z : J → D) (s : Finset J) :
    together (fun j => w.π * GoodTerms.slice w i u z s j) =
      if s = ∅ then (1 : Matrix (J → w.B) (J → w.B) (ZMod p)) else 0 := by
  by_cases hs : s = ∅
  · rw [ite_eq_left hs,hs]
    ext a b
    simp only [together,Matrix.of_apply,GoodTerms.slice,notMem_empty,ite_false,w.post,
      Matrix.one_apply,prod_boole,mem_univ,true_implies]
    simp only [funext_iff]
  rw [ite_eq_right hs]
  ext a b
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  refine prod_eq_zero (mem_univ j) ?_
  simp [GoodTerms.slice,hj,Matrix.mul_sub,w.pre,w.post]

set_option maxHeartbeats 4000000 in
theorem restore (t : I) (hβ : 0 ≤ β) (m : J → Y) :
    ∃ D₀ : Matrix ((J → w.B) × W) ((J → w.V) × U) (ZMod p),
    ∀ (i : I) (u z : J → D), y ∘ z = m →
      (∀ g : L, D₀ * ((raw w i u z - remainder w i u z) ⊗ₖ
        (castMat (ZMod p) (S i q) - castMat (ZMod p) (S i g))) = 0) ∧
      (i = t → D₀ * ((raw w i u z - remainder w i u z) ⊗ₖ castMat (ZMod p) (S i q)) =
        (scalar A i u z : ZMod p) • 1) := by
  have e := Subsingleton.elim (inferInstance : DecidableEq J) (Classical.typeDecidableEq J)
  cases e
  obtain ⟨D₀,h⟩ := w.reads t m
  dsimp only at h
  refine ⟨D₀,fun i u z hm => ?_⟩
  have hk := fun s (hs : ((s : Finset J).card:ℝ) ≤ β * Fintype.card J) =>
    h i (GoodTerms.slice w i u z s) s hs (fun j hj => by simp [GoodTerms.slice,hj,← hm])
  rw [kept]
  constructor
  · intro g
    rw [sum_tensor,Matrix.mul_sum]
    refine sum_eq_zero fun s _ => ?_
    split
    · rename_i hs
      rw [block,Matrix.smul_kronecker,Matrix.mul_smul,(hk s hs).1 g,smul_zero]
    rw [Matrix.zero_kronecker,Matrix.mul_zero]
  · intro hi
    rw [sum_tensor,Matrix.mul_sum,sum_eq_single_of_mem ∅ (mem_univ _)]
    · have hs : ((∅:Finset J).card:ℝ) ≤ β*Fintype.card J := by
        simp only [card_empty,Nat.cast_zero]; positivity
      rw [ite_eq_left hs,block,Matrix.smul_kronecker,Matrix.mul_smul,
        (hk ∅ hs).2 hi,projected,ite_eq_left rfl,Matrix.one_kronecker_one]
    intro s _ hne
    split
    · rename_i hs
      rw [block,Matrix.smul_kronecker,Matrix.mul_smul,(hk s hs).2 hi,
        projected,ite_eq_right hne,Matrix.zero_kronecker,smul_zero]
    rw [Matrix.zero_kronecker,Matrix.mul_zero]

end
end RestoreIdentity
end

section
namespace IntegralCombination
noncomputable section
open Classical Finset
variable {b : Type} {g : b → ℕ} {e : ℕ}

set_option maxHeartbeats 4000000 in
lemma lcm_power {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (k : ℕ) :
    Nat.lcm a c ^ k = Nat.lcm (a ^ k) (c ^ k) := by
  apply Nat.eq_of_factorization_eq (pow_ne_zero k (Nat.lcm_ne_zero ha hc))
    (Nat.lcm_ne_zero (pow_ne_zero k ha) (pow_ne_zero k hc))
  intro p
  rw [Nat.factorization_pow, Nat.factorization_lcm ha hc,
    Nat.factorization_lcm (pow_ne_zero k ha) (pow_ne_zero k hc),
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul]
  exact mul_max_of_nonneg _ _ (Nat.zero_le k)

set_option maxHeartbeats 4000000 in
lemma split {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((Nat.lcm a c : ℕ):ℚ)⁻¹ =
    (a.gcdB c : ℚ) * (a:ℚ)⁻¹ + (a.gcdA c : ℚ) * (c:ℚ)⁻¹ := by
  have hs : (a.gcd c : ℚ) = (a:ℚ) * a.gcdA c + (c:ℚ) * a.gcdB c := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a c
  have ht : (a.gcd c : ℚ) * a.lcm c = (a:ℚ) * c := by
    exact_mod_cast Nat.gcd_mul_lcm a c
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hl : (a.lcm c : ℚ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero ha hc
  field_simp
  rw [hs] at ht
  linarith only [ht]

set_option maxHeartbeats 4000000 in
lemma raw (hg : ∀ i, 0 < g i) (e : ℕ) (s : Finset b) :
    ∃ (z : ℤ) (r : b → ℤ), (((s.lcm g)^e:ℕ):ℚ)⁻¹ =
      (z:ℚ) + ∑ i ∈ s, (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ => 0,by simp⟩
  | @insert j s hn ih =>
    obtain ⟨z,r,hr⟩ := ih
    have hj := (hg j).ne'
    have hs : s.lcm g ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (hg i).ne'
    let u := (g j^e).gcdA (s.lcm g^e)
    let v := (g j^e).gcdB (s.lcm g^e)
    refine ⟨u*z,fun i => if i=j then v else u*r i,?_⟩
    rw [lcm_insert,lcm_eq_nat_lcm,lcm_power hj hs,
      split (pow_ne_zero e hj) (pow_ne_zero e hs),hr,sum_insert hn]
    simp only [↓reduceIte]
    have he : ∑ i ∈ s, ((if i = j then v else u*r i : ℤ):ℚ) *
        ((g i^e:ℕ):ℚ)⁻¹ = u * ∑ i ∈ s, (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (show i ≠ j from fun e => hn (e ▸ hi)),Int.cast_mul,mul_assoc]
    rw [he,Int.cast_mul]
    unfold u v
    ring

variable [Fintype b]

 
structure Coeff (g : b → ℕ) (e : ℕ) where
  a : b → ℚ
  mem : ∀ i, a i ∈ Set.Ico (0:ℚ) 1
  whole : ∀ i, ∃ u : ℤ, a i * ((g i ^ e : ℕ):ℚ) = u
  remainder : ∃ z : ℤ, (((univ.lcm g)^e:ℕ):ℚ)⁻¹ = (z:ℚ) + ∑ i, a i

set_option maxHeartbeats 4000000 in
lemma exists_coeff (hg : ∀ i, 0 < g i) (e : ℕ) : Nonempty (Coeff g e) := by
  obtain ⟨z,r,hr⟩ := raw hg e univ
  let q := fun i => (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹
  refine ⟨fun i => Int.fract (q i),fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_,?_⟩
  · intro i
    refine ⟨r i - ⌊q i⌋ * (g i ^ e : ℕ),?_⟩
    have hp : ((g i ^ e : ℕ):ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero e (hg i).ne'
    rw [Int.fract,sub_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    simp only [q,inv_mul_cancel_right₀ hp]
  · refine ⟨z + ∑ i, ⌊q i⌋,?_⟩
    rw [hr, Int.cast_add, Int.cast_sum, add_assoc,add_comm (∑ _, _),← sum_add_distrib]
    simp only [Int.fract_add_floor,q]

def denom (g : b → ℕ) (e : ℕ) := univ.lcm g ^ e

set_option maxHeartbeats 4000000 in
lemma denom_pos (hg : ∀ i, 0 < g i) (e : ℕ) : 0 < denom g e := by
  exact pow_pos (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hg i).ne')) _

set_option maxHeartbeats 4000000 in
lemma log_denom (g : b → ℕ) (e : ℕ) : Real.log (denom g e) = e * Real.log (univ.lcm g : ℕ) := by
  rw [denom,Nat.cast_pow,Real.log_pow]

set_option maxHeartbeats 4000000 in
lemma Coeff.project (c : Coeff g e) (x : ℤ) (y : b → ℤ)
    (hy : ∀ i, (g i : ℤ)^e ∣ y i) :
    ∃ t : ℤ, (denom g e : ℚ)⁻¹ * x + ∑ i, c.a i * ((y i : ℚ)-x) = t := by
  choose u hu using c.whole
  choose d hd using hy
  obtain ⟨z,hz⟩ := c.remainder
  refine ⟨z*x + ∑ i, u i*d i,?_⟩
  have he (i : b) : c.a i * (y i : ℚ) = ((u i*d i : ℤ):ℚ) := by
    rw [hd,Int.cast_mul,Int.cast_mul,← mul_assoc,← hu]
    simp
  rw [denom,hz,add_mul,sum_mul,Int.cast_add,Int.cast_mul,Int.cast_sum,add_assoc,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [mul_sub,he];ring)

set_option maxHeartbeats 4000000 in
lemma Coeff.abs_le (c : Coeff g e) (i : b) : |(c.a i:ℝ)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := c.mem i
  rw [abs_of_nonneg (by exact_mod_cast hl : (0:ℝ) ≤ (c.a i:ℝ))]
  exact_mod_cast hu.le

end
end IntegralCombination
end

section
namespace DenseOffsets
noncomputable section
open Real (log exp sqrt)
variable {m : ℕ}

structure Code (m : ℕ) where
  J : Finset ℕ
  size : J ⊆ Finset.range m
  free : ThreeAPFree (J : Set ℕ)
  pos : Nonempty J
  large : log m - 4*√(log m) ≤ log J.card

instance instP52Codepos : (fun {α : Sort _} (_ : α) => α) (@Code.pos) := @Code.pos

set_option maxHeartbeats 4000000 in
lemma exists_code (hm : 0 < m) : Nonempty (Code m) := by
  obtain ⟨J,hJ,hj,hf⟩ := rothNumberNat_spec m
  have hb : m * exp (-4 * √(log m)) ≤ (J.card:ℝ) := by
    rw [hj]
    exact Behrend.roth_lower_bound
  have hp : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hb
  refine ⟨J,hJ,hf,(Finset.card_pos.mp (Nat.cast_pos.mp hp)).to_subtype,?_⟩
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  linarith only [hl]

namespace Code
variable (C : Code m)
set_option maxHeartbeats 4000000 in
lemma small (r : C.J) : (r:ℕ) < m := Finset.mem_range.mp (C.size r.property)

def plus (i : Fin m) (r : C.J) : Fin (2*m) :=
  ⟨i.val + r.val, by have := C.small r; omega⟩
def minus (i : Fin m) (r : C.J) : Fin (2*m) :=
  ⟨i.val + (m-r.val), by omega⟩

set_option maxHeartbeats 4000000 in
lemma read (i j : Fin m) (r : Fin 3 → C.J) :
    (C.plus i (r 0) = C.plus j (r 2) ∧ C.minus i (r 1) = C.minus j (r 2)) ↔
      i = j ∧ ∀ a b, r a = r b := by
  constructor
  · simp only [plus,minus,Fin.mk.injEq]
    rintro ⟨ha,hb⟩
    have hs := C.small (r 1)
    have ht := C.small (r 2)
    have he := C.free (r 0).property (r 2).property (r 1).property (by omega)
    have h (a : Fin 3) : r a = r 2 := by
      apply Subtype.ext
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
    exact ⟨Fin.ext (by omega),fun a b => (h a).trans (h b).symm⟩
  rintro ⟨rfl,hh⟩
  rw [hh 0 2,hh 1 2]
  exact ⟨rfl,rfl⟩

end Code

end
end DenseOffsets
end

section
namespace WordLength
noncomputable section
open Real (exp log)

structure Length (x : ℝ) (m N : ℕ) : Prop where
  pos : 0 < m
  height : 0 < N
  below : x ≤ log (↑m+1)
  above : log (↑m+1) ≤ 2*x
  room : log N ≤ 4*x
  slots : x*(↑m+1)+1 < N

set_option maxHeartbeats 4000000 in
theorem choose {x : ℝ} (hx : 2 ≤ x) : ∃ m N : ℕ, Length x m N := by
  let m := ⌈exp x⌉₊
  have hm : exp x ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h : x+1 ≤ (m:ℝ) := (Real.add_one_le_exp _).trans hm
  have hi : x ≤ log (↑m+1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hu : log (↑m+1) ≤ 2*x := by
    rw [Real.log_le_iff_le_exp (by positivity),two_mul,Real.exp_add]
    have he : 3 ≤ exp x := by linarith [Real.add_one_le_exp x]
    nlinarith [sq_nonneg (exp x-3)]
  refine ⟨m,(m+1)^2,Nat.ceil_pos.mpr (Real.exp_pos _),by positivity,hi,hu,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,Nat.cast_ofNat]
    linarith only [hu]
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  nlinarith

end
end WordLength
end

section
end

section
namespace Ledger
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Separate SeparationCost

abbrev Fits (p : ℕ) (W : ℝ) (e : ℕ) (D : Finset Plane)
    {X : Type} [Finite X] (B : Board Plane X) (u : X → ZMod p) (a : ℝ) :=
  Ledger.Lift charges p (temp W e) (withinSet D) B u a

namespace WireBudget
variable {X Y I : Type} [Finite I] {L : Board Plane I} {x y : Plane}
  {f : I → X} {g : I → Y} {p D : ℕ} [Fact p.Prime]
  {W a : ℝ} {S : Finset Plane}
  {A : X → Y → ZMod p}

omit [Finite I] in
set_option maxHeartbeats 4000000 in
lemma line_to_array {U : Type} [Fintype U] (left : X → U → ZMod p) (right : Y → U → ZMod p)
    (hx : L.At x f) (hy : L.At y g) :
    (Board.wire x y U).Res (wire U (ZMod p)) L
      (fun i => ∑ u, left (f i) u * right (g i) u) := by
  rw [Board.res_iff]
  let a := fun z : (U × U) × I => left (f z.2) z.1.1
  let b := fun z : (U × U) × I => right (g z.2) z.1.2
  have ha : ((Board.wire x y U).prod L).At x a := by
    intro i j h
    exact congrArg₂ left (hx _ _ h.2) (h.1.1 rfl)
  have hb : ((Board.wire x y U).prod L).At y b := by
    intro i j h
    exact congrArg₂ right (hy _ _ h.2) (h.1.2 rfl)
  refine ⟨_,ha.pure.mul hb.pure,fun i => ?_⟩
  rw [Fintype.sum_prod_type]
  simp [wire,a,b]

set_option maxHeartbeats 4000000 in
lemma matrix (hx : L.At x f) (hy : L.At y g) (h : Bound a A) :
    Fits p W D S L (fun i => A (f i) (g i)) (dist x y * a) := by
  obtain ⟨r,hr,U,ht,hu,left,right,he⟩ := h
  have heq : (fun i => A (f i) (g i)) =
      (fun i => ∑ u, left (f i) u * right (g i) u) := funext fun _ => he _ _
  rw [heq]
  rcases isEmpty_or_nonempty U with h|h
  · rw [show (fun i => ∑ u, left (f i) u * right (g i) u) = 0 by ext;simp]
    exact Lift.zero ..
  have hcost : log (Nat.card U) ≤ a := by
    rw [Nat.card_eq_fintype_card]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr ((Nat.cast_le.mpr hu).trans hr)
  exact ((Lift.line (ρ:=temp W D) (F:=withinSet S) ready.geom x y U).move (line_to_array left right hx hy)).mono
    (mul_le_mul_of_nonneg_left hcost dist_nonneg)

end WireBudget

end
end Ledger
end

section
namespace FourSites
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

variable {X Y U V : Type}

def quad (a b c d : Plane) (X Y U V : Type) : Board Plane (X × Y × U × V) :=
  (Board.atom a X).prod ((Board.atom b Y).prod ((Board.atom c U).prod (Board.atom d V)))

set_option maxHeartbeats 4000000 in
lemma on_sites {s : Finset Plane} {a b c d : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    (quad a b c d X Y U V).supp ⊆ s := by
  rintro z ⟨x,y,h⟩
  by_contra hz
  exact h ⟨fun e => (hz (e.symm ▸ ha)).elim,fun e => (hz (e.symm ▸ hb)).elim,
    fun e => (hz (e.symm ▸ hc)).elim,fun e => (hz (e.symm ▸ hd)).elim⟩

set_option maxHeartbeats 4000000 in
lemma pull {K : Type} [CommSemiring K] {R S : Type} [Finite R]
    {L : Board Plane R} {M : Board Plane S} {f : S → R} {g : S → K}
    {t : R → K} {u : S → K} (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ z, u z = t (f z) * g z) : L.Res t M u := by
  rw [funext he]
  exact Board.res_pull_mul t hf hg

set_option maxHeartbeats 4000000 in
lemma contract {K : Type} [CommSemiring K] {R S E : Type} [Finite R] [Fintype E]
    {L : Board Plane R} {M : Board Plane S} {N : Board Plane E}
    {f : S × E → R} {g : S × E → K} {t : R → K} {u : S → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ z, u z = ∑ e, t (f (z,e)) * g (z,e)) : L.Res t M u := by
  rw [funext he]
  exact Board.res_pull_contract t hf hg

end
end FourSites
end

section
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

variable [F : Drawing]

def pt (x y : ℝ) : Plane := x • axisX + y • axisY
def A := pt 0 0
def L (t : ℝ) := pt 1 t
def M (t : ℝ) := pt 2 t
def T (g : ℝ) := pt (2+g) 0
def sites (g t : ℝ) : Finset Plane := {T g,M t,L t,A}
def tri (t : ℝ) : Finset Plane := {A,M t,L t}
def pads (g t : ℝ) : Finset Plane := insert (M (2*t)) (insert (M 0) (insert (L 0) (sites g t)))
def fee (t : ℝ) := dist A (L t) + dist (M t) (L t)

variable {g t : ℝ}
@[simp] lemma amem : A ∈ sites g t := by simp [sites]
@[simp] lemma lmem : L t ∈ sites g t := by simp [sites]
@[simp] lemma mmem : M t ∈ sites g t := by simp [sites]
@[simp] lemma tmem : T g ∈ sites g t := by simp [sites]
set_option maxHeartbeats 4000000 in
lemma ne : (sites g t).Nonempty := ⟨_,amem⟩
set_option maxHeartbeats 4000000 in
lemma larger : sites g t ⊆ pads g t :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
set_option maxHeartbeats 4000000 in
lemma nonempty : (pads g t).Nonempty := ne.mono larger
@[simp] lemma apad : A ∈ pads g t := larger amem
@[simp] lemma lpad : L t ∈ pads g t := larger lmem
@[simp] lemma mpad : M t ∈ pads g t := larger mmem
@[simp] lemma tpad : T g ∈ pads g t := larger tmem
@[simp] lemma lflat : L 0 ∈ pads g t := by simp [pads]
@[simp] lemma mflat : M 0 ∈ pads g t := by simp [pads]
@[simp] lemma mtop : M (2*t) ∈ pads g t := by simp [pads]

set_option maxHeartbeats 4000000 in
lemma horiz (x y z : ℝ) : dist (pt x z) (pt y z) = |x-y| := by
  rw [pt,pt,dist_eq_norm,add_sub_add_right_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  rw [show ‖axisX‖ = 1 from F.one_u,mul_one]

set_option maxHeartbeats 4000000 in
lemma vert (x y z : ℝ) : dist (pt x y) (pt x z) = |y-z| := by
  rw [pt,pt,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  rw [show ‖axisY‖ = 1 from F.one_v,mul_one]

@[simp] lemma LM (t : ℝ) : dist (L t) (M t) = 1 := by norm_num [L,M,horiz]
@[simp] lemma AL₀ : dist A (L 0) = 1 := by norm_num [A,L,horiz]
@[simp] lemma AM₀ : dist A (M 0) = 2 := by norm_num [A,M,horiz]

set_option maxHeartbeats 4000000 in
lemma MT₀ (hg : 1 ≤ g) : dist (M 0) (T g) = g := by
  rw [M,T,horiz,show 2-(2+g) = -g by ring, abs_neg,abs_of_nonneg (by linarith)]

set_option maxHeartbeats 4000000 in
lemma AT (hg : 1 ≤ g) : dist A (T g) = 2+g := by
  rw [A,T,horiz,zero_sub,abs_neg,abs_of_nonneg (by linarith)]

end
end Ledger.Placement
end

section
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

variable [F : Drawing] {g t : ℝ}

set_option maxHeartbeats 4000000 in
lemma front (ht : 0 ≤ t) : dist A (L t) ≤ 1 + t := by
  have h := dist_triangle A (L 0) (L t)
  rw [AL₀,L,L,vert,zero_sub,abs_neg,abs_of_nonneg ht] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma back (hg : 1 ≤ g) (ht : 0 ≤ t) : dist (M t) (T g) ≤ g + t := by
  have h := dist_triangle (M t) (M 0) (T g)
  rw [MT₀ hg,M,M,vert,sub_zero,abs_of_nonneg ht,add_comm t] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma upper (hg : 1 ≤ g) (ht : 0 ≤ t) : width (pads g t) ≤ dist A (T g) + 6*t := by
  have h1 := ready.attach (D:={L t,A}) (s:=L t) (by simp) (M t)
  have h2 := ready.attach (D:={M t,L t,A}) (s:=M t) (by simp) (T g)
  rw [ready.pair,dist_comm (L t) A,dist_comm (M t) (L t),LM] at h1
  rw [dist_comm (T g)] at h2
  have h3 := ready.attach (D:=sites g t) lmem (L 0)
  have h4 := ready.attach (D:=insert (L 0) (sites g t)) (s:=M t)
    (Finset.mem_insert_of_mem mmem) (M 0)
  have h5 := ready.attach (D:=insert (M 0) (insert (L 0) (sites g t))) (s:=M t)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mmem)) (M (2*t))
  have e : dist (L 0) (L t) = t := by rw [L,L,vert,zero_sub,abs_neg,abs_of_nonneg ht]
  have f : dist (M 0) (M t) = t := by rw [M,M,vert,zero_sub,abs_neg,abs_of_nonneg ht]
  have q : dist (M (2*t)) (M t) = t := by rw [M,M,vert,show 2*t-t=t by ring,abs_of_nonneg ht]
  rw [e] at h3
  rw [f] at h4
  rw [q] at h5
  change charges.width (insert (M t) (insert (L t) {A})) ≤ _ at h1
  unfold pads sites at *
  unfold width charges at *
  rw [AT hg]
  linarith only [h1,h2,h3,h4,h5,front ht,back hg ht,ht]

set_option maxHeartbeats 4000000 in
lemma cheap (ht : 0 ≤ t) (hs : t ≤ 1) : width (tri t) ≤ fee t ∧ fee t ≤ 3 := by
  have h := ready.attach (D:={M t,L t}) (s:=L t) (by simp) A
  rw [ready.pair,add_comm] at h
  exact ⟨h,by rw [fee,dist_comm (M t),LM]; linarith only [front ht,hs]⟩

structure Advantage (g t : ℝ) : Prop where
  pos : 0 < flare
  small : flare ≤ 10*t
  left : dist A (L t) + dist A (L (-t)) ≤ 2 + flare
  right : dist (M t) (T g) + dist (M (-t)) (T g) ≤ 2*g + flare/g
  saving : dist A (T g) + flare/20 ≤ width (sites g t)+width (tri t)-fee t

end
end Ledger.Placement
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {A : Source} {g t : ℝ}

def profit (A : Source) (u v : A.E) (g t : ℝ) :=
  A.book.width {0,u+t • v,(2+g) • u}
    + A.book.width {0,(2:ℝ) • u+t • v,u+t • v} - (‖u+t • v‖+1) - (2+g)

def reach {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (g t : ℝ) :=
  ‖(1+g) • u - t • v‖ + ‖(2:ℝ) • u + t • v‖ - (3+g)

set_option maxHeartbeats 4000000 in
lemma reflected {u : A.E} (hu : ‖u‖ = 1) (v : A.E) (hg : 1 ≤ g) (t : ℝ) :
    reach u v g t ≤ profit A u v g t + profit A (-u) (-v) g t := by
  have h := A.ready.triangle 0 (u+t • v) ((2+g) • u)
  have k := A.ready.triangle 0 ((2:ℝ) • u+t • v) (u+t • v)
  have a : dist (u+t • v) ((2+g) • u) = ‖(1+g) • u - t • v‖ := by
    rw [dist_comm,dist_eq_norm,show (2+g) • u - (u+t • v) = (1+g) • u - t • v by module]
  have b : dist ((2+g) • u) 0 = 2+g := by
    rw [dist_zero_right,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg (by linarith),mul_one]
  have c : dist ((2:ℝ) • u+t • v) (u+t • v) = 1 := by
    rw [dist_eq_norm,add_sub_add_right_eq_sub,two_smul,add_sub_cancel_right,hu]
  rw [a,b,dist_zero_left,neg_zero] at h
  rw [c,dist_zero_left,dist_zero_right,neg_zero] at k
  unfold profit reach
  rw [smul_neg,smul_neg,smul_neg,← neg_add,← neg_add,norm_neg]
  linarith only [h,k]

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {f : ℤ → ℝ} {u : ℝ}

def gap (f : ℤ → ℝ) (n k : ℤ) := f (k+n) + f (k-n) - 2*f k
def slope (f : ℤ → ℝ) (k : ℤ) := f k - f (k-1)

set_option maxHeartbeats 4000000 in
lemma gap_one (f : ℤ → ℝ) (k : ℤ) : gap f 1 k = slope f (k+1)-slope f k := by
  unfold gap slope
  rw [add_sub_cancel_right]
  ring

set_option maxHeartbeats 4000000 in
lemma double (f : ℤ → ℝ) (n k : ℤ) :
    gap f (2*n) k = gap f n (k+n) + 2*gap f n k + gap f n (k+(-n)) := by
  unfold gap
  rw [show k+n+n = k+2*n by ring, show k + -n - n = k-2*n by ring, add_sub_cancel_right, show k + -n + n = k by ring,← sub_eq_add_neg]
  ring

set_option maxHeartbeats 4000000 in
lemma finite_total (hl : ∀ k, |slope f k| ≤ u) (hc : ∀ k, 0 ≤ gap f 1 k) :
    Summable (gap f 1) := by
  have hm : Monotone (slope f) := monotone_int_of_le_succ fun j =>
    sub_nonneg.mp ((gap_one f j) ▸ hc j)
  have aux (s : Finset ℤ) (z : ℤ) (h : ∀ j ∈ s, j < z) :
      ∑ j ∈ s, gap f 1 j ≤ slope f z + u := by
    induction s using Finset.induction_on_max generalizing z with
    | empty =>
      rw [Finset.sum_empty]
      linarith only [(abs_le.mp (hl z)).1]
    | insert j s he ih =>
      rw [Finset.sum_insert (show j ∉ s from fun e => (lt_irrefl j) (he j e)),gap_one]
      have hj := h j (Finset.mem_insert_self ..)
      linarith only [ih j he,hm (show j+1 ≤ z by omega)]
  refine summable_of_sum_le (c:=2*u) hc fun s => ?_
  obtain ⟨z,hz⟩ := s.finite_toSet.bddAbove
  have hs (j) (hj : j ∈ s) : j < z+1 := by have := hz hj; omega
  linarith only [aux s (z+1) hs,(abs_le.mp (hl (z+1))).2]

set_option maxHeartbeats 4000000 in
lemma twice_sum {n : ℤ} (h : Summable (gap f n)) :
    Summable (gap f (2*n)) ∧
      (∑' i, gap f (2*n) i) = 4*(∑' i, gap f n i) := by
  have hp : Summable (fun i => gap f n (i+n)) := (Equiv.addRight n).summable_iff.mpr h
  have hm : Summable (fun i => gap f n (i+(-n))) := (Equiv.addRight (-n)).summable_iff.mpr h
  have e : gap f (2*n) = fun i => gap f n (i+n)+2*gap f n i+gap f n (i+(-n)) :=
    funext (double f n)
  rw [e]
  refine ⟨(hp.add (h.mul_left 2)).add hm,?_⟩
  rw [Summable.tsum_add (hp.add (h.mul_left 2)) hm, Summable.tsum_add hp (h.mul_left 2),
    tsum_mul_left]
  have he (a : ℤ) : (∑' i, gap f n (i+a)) = ∑' i, gap f n i :=
    (Equiv.addRight a).tsum_eq _
  rw [he,he]
  ring

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable (A : Source) (r : ℝ)

def vec (k : ℤ) := A.offset + ((k:ℝ)*r) • A.axis
def value (k : ℤ) := ‖vec A r k‖

set_option maxHeartbeats 4000000 in
lemma away (k : ℤ) : 1 ≤ value A r k := A.sep _

set_option maxHeartbeats 4000000 in
lemma plus (k n : ℤ) : vec A r (k+n) = vec A r k + ((n:ℝ)*r) • A.axis := by
  rw [vec,vec,Int.cast_add,add_mul,add_smul,add_assoc]

set_option maxHeartbeats 4000000 in
lemma gap_nonneg (n k : ℤ) : 0 ≤ gap (value A r) n k := by
  have he : vec A r (k+n) + vec A r (k-n) = (2:ℝ) • vec A r k := by
    rw [plus,sub_eq_add_neg,plus,Int.cast_neg,neg_mul,neg_smul,two_smul]
    abel
  have hv := norm_add_le (vec A r (k+n)) (vec A r (k-n))
  rw [he,norm_smul,Real.norm_ofNat] at hv
  exact sub_nonneg.mpr hv

set_option maxHeartbeats 4000000 in
lemma gap_positive {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < gap (value A r) (2^n) 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3*‖A.offset‖/r) (show (1:ℝ)<2 by norm_num)
  refine ⟨n,?_⟩
  have ha := norm_sub_le (vec A r (2^n)) A.offset
  rw [vec,add_sub_cancel_left,norm_smul,A.unit,mul_one,Real.norm_eq_abs,
    Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)] at ha
  rw [gap,zero_add,show value A r 0 = ‖A.offset‖ by simp [value,vec]]
  unfold value
  have hh : (2:ℝ)^n*r ≤ ‖vec A r (2^n)‖ + ‖A.offset‖ := by
    simpa only [vec,Int.cast_pow,Int.cast_ofNat] using ha
  linarith only [hh,(div_lt_iff₀ hr).mp hn,norm_nonneg (vec A r (0-2^n))]

set_option maxHeartbeats 4000000 in
lemma slope_bound {r : ℝ} (hr : 0 < r) (k : ℤ) : |slope (value A r) k| ≤ r := by
  have h : vec A r k - vec A r (k-1) = r • A.axis := by
    rw [vec,vec,Int.cast_sub,Int.cast_one]
    module
  unfold slope value
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [h,norm_smul,A.unit,Real.norm_eq_abs,abs_of_pos hr,mul_one]

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def excess (u v : E) (h t : ℝ) := ‖h • u + t • v‖ + ‖h • u - t • v‖ - 2*h

set_option maxHeartbeats 4000000 in
lemma nonneg {u : E} (hu : ‖u‖ = 1) (v : E) (h t : ℝ) :
    0 ≤ excess u v h t := by
  have hv := norm_add_le (h • u + t • v) (h • u - t • v)
  rw [show h • u + t • v + (h • u - t • v) = (2*h) • u by module,
    norm_smul,hu,Real.norm_eq_abs,mul_one] at hv
  exact sub_nonneg.mpr ((le_abs_self _).trans hv)

set_option maxHeartbeats 4000000 in
lemma upper {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    excess u v 2 t ≤ 2*t := by
  have ha := norm_add_le ((2:ℝ) • u) (t • v)
  have hb := norm_sub_le ((2:ℝ) • u) (t • v)
  rw [norm_smul,norm_smul,Real.norm_ofNat,Real.norm_eq_abs,hu,hv,abs_of_nonneg ht] at ha hb
  unfold excess
  linarith only [ha,hb]

def aligned (A : Source) (r : ℝ) (k : ℤ) := (value A r k)⁻¹ • vec A r k

set_option maxHeartbeats 4000000 in
lemma normalized (A : Source) (r : ℝ) (k : ℤ) : ‖aligned A r k‖ = 1 := by
  have hp : 0 < value A r k := zero_lt_one.trans_le (away A r k)
  rw [aligned,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ hp.ne'

set_option maxHeartbeats 4000000 in
lemma normalized_gap (A : Source) (r : ℝ) (k n : ℤ) {h g : ℝ} (hh : 0 < h)
    (he : h*n = g) :
    excess (aligned A r k) A.axis h (g*r/value A r k) =
      h/value A r k * gap (value A r) n k := by
  let d := value A r k
  have hp : 0 < d := zero_lt_one.trans_le (away A r k)
  have e (j : ℤ) : h • aligned A r k + (h*j*r/d) • A.axis =
      (h/d) • vec A r (k+j) := by
    rw [plus,smul_add,aligned,smul_smul,smul_smul]
    change (h*d⁻¹) • vec A r k + _ = _
    rw [div_eq_mul_inv h d,show ((h*d⁻¹)*(j*r)) = h*j*r/d by ring]
  have e' : h • aligned A r k - (h*n*r/d) • A.axis =
      (h/d) • vec A r (k-n) := by
    rw [sub_eq_add_neg k, ← e, Int.cast_neg, mul_neg, neg_mul, neg_div, neg_smul,sub_eq_add_neg]
  rw [excess,← he,e,e',norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change h/d * value A r (k+n) + h/d*value A r (k-n) - 2*h =
    h/d * (value A r (k+n)+value A r (k-n) - 2*d)
  field_simp

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {f : ℤ → ℝ} {u : ℝ}

set_option maxHeartbeats 4000000 in
lemma dyadic (h : Summable (gap f 1)) (j : ℕ) :
    Summable (gap f (2^j)) ∧
      (∑' i, gap f (2^j) i) = ((2:ℝ)^j)^2 * (∑' i, gap f 1 i) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',pow_succ']
    obtain ⟨a,b⟩ := twice_sum ih.1
    rw [b,ih.2]
    exact ⟨a,by ring⟩

set_option maxHeartbeats 4000000 in
lemma suitable (hl : ∀ k, |slope f k| ≤ u) (hc : ∀ i j, 0 ≤ gap f i j)
    (hx : ∃ n : ℕ, 0 < gap f (2^n) 0) (j : ℕ) :
    ∃ k, gap f (2*2^j) k + (2*(2:ℝ)^j)^2 * gap f 1 k < 10 * gap f (2^j) k := by
  have h := finite_total hl (hc 1)
  obtain ⟨n,hn⟩ := hx
  have hp := (dyadic h n).1.tsum_pos (hc _) 0 hn
  rw [(dyadic h n).2] at hp
  have hq := pos_of_mul_pos_right hp (sq_nonneg _)
  obtain ⟨a,b⟩ := dyadic h j
  obtain ⟨c,d⟩ := twice_sum a
  by_contra! he
  have hi := (a.mul_left 10).tsum_le_tsum he (c.add (h.mul_left ((2*2^j)^2)))
  rw [Summable.tsum_add c (h.mul_left _),tsum_mul_left,tsum_mul_left,d,b] at hi
  linarith only [hi,show 0 < ((2:ℝ)^j)^2 * (∑' i, gap f 1 i) by positivity]

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Sample (u v : E) (g t b : ℝ) : Prop where
  unit : ‖u‖ = 1
  axis : ‖v‖ = 1
  positive : 0 < b
  limit : b ≤ 10*t
  low : excess u v 1 t ≤ b
  far : excess u v g t ≤ b/g
  saving : b ≤ 5*excess u v 2 t

set_option maxHeartbeats 4000000 in
lemma sample (A : Source) (j : ℕ) {g z : ℝ} (hg : g = 2*2^j) (hz : 0 < z) :
    ∃ u v : A.E, ∃ t b : ℝ, 0 < t ∧ t ≤ z ∧ Sample u v g t b := by
  have hp : 0 < g := hg.symm ▸ (by positivity : (0:ℝ)<2*2^j)
  let r := z/g
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk⟩ := suitable (slope_bound A hr) (gap_nonneg A r) (gap_positive A hr) j
  let d := value A r k
  let t := g*r/d
  let u := aligned A r k
  let b := 5*excess u A.axis 2 t
  have hd : 1 ≤ d := away A r k
  have hd' := zero_lt_one.trans_le hd
  have ht : 0 < t := by unfold t; positivity
  have hu : ‖u‖ = 1 := normalized A r k
  have h1 : excess u A.axis 1 t = 1/d * gap (value A r) (2*2^j) k :=
    normalized_gap _ _ _ _ one_pos (by push_cast;rw [one_mul,hg])
  have h2 : excess u A.axis 2 t = 2/d * gap (value A r) (2^j) k :=
    normalized_gap _ _ _ _ (by norm_num) (by push_cast;exact hg.symm)
  have h3 : excess u A.axis g t = g/d * gap (value A r) 1 k :=
    normalized_gap _ _ _ _ hp (by simp)
  have hb : excess u A.axis 1 t + g * excess u A.axis g t < b := by
    unfold b
    rw [h1,h2,h3]
    field_simp
    rw [hg]
    linarith only [hk]
  have hs := nonneg hu A.axis 1 t
  have hx := mul_nonneg hp.le (nonneg hu A.axis g t)
  refine ⟨u,A.axis,t,b,ht,?_,hu,A.unit,lt_of_le_of_lt (add_nonneg hs hx) hb,?_,
    by linarith only [hb,hx],?_,le_rfl⟩
  · have eq : g*r = z := mul_div_cancel₀ z hp.ne'
    rw [show t = g*r/d from rfl,eq]
    exact div_le_self hz.le hd
  · unfold b
    linarith only [upper hu A.unit ht.le]
  rw [le_div_iff₀ hp]
  linarith only [hb,hs]

end
end Ledger.Bend
end

section
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {g t b : ℝ}

set_option maxHeartbeats 4000000 in
lemma turn_y (u v : E) (h t : ℝ) : excess u (-v) h t = excess u v h t := by
  rw [excess,excess,smul_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

set_option maxHeartbeats 4000000 in
lemma turn_both (u v : E) (h t : ℝ) : excess (-u) (-v) h t = excess u v h t := by
  rw [excess,excess,smul_neg,smul_neg,← neg_add,neg_sub_neg,norm_neg,norm_sub_rev]

set_option maxHeartbeats 4000000 in
lemma Sample.flipped (s : Sample u v g t b) : Sample u (-v) g t b := by
  refine ⟨s.unit,by rw [norm_neg,s.axis],s.positive,s.limit,?_,?_,?_⟩ <;>
    rw [turn_y]
  exacts [s.low,s.far,s.saving]

set_option maxHeartbeats 4000000 in
lemma Sample.reversed (s : Sample u v g t b) : Sample (-u) (-v) g t b := by
  refine ⟨by rw [norm_neg,s.unit],by rw [norm_neg,s.axis],s.positive,s.limit,?_,?_,?_⟩ <;>
    rw [turn_both]
  exacts [s.low,s.far,s.saving]

set_option maxHeartbeats 4000000 in
lemma reach_sum (hu : ‖u‖ = 1) (v : E) (g t : ℝ) :
    excess u v 2 t ≤ reach u v g t + reach u (-v) g t := by
  have h := nonneg hu v (1+g) t
  unfold reach excess at *
  rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  linarith only [h]

set_option maxHeartbeats 4000000 in
lemma orient {A : Source} {x y : A.E} (s : Sample x y g t b) (hg : 1 ≤ g) :
    ∃ u v : A.E, Sample u v g t b ∧ b/20 ≤ profit A u v g t := by
  by_contra! he
  linarith only [he _ _ s,he _ _ s.reversed,he _ _ s.flipped,he _ _ s.flipped.reversed,
    reach_sum s.unit y g t,reflected (A:=A) s.unit y hg t,reflected (A:=A) s.unit (-y) hg t,
    s.saving]

end
end Ledger.Bend
end

section
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

open Bend
variable [F : Drawing] {g t : ℝ}

set_option maxHeartbeats 4000000 in
lemma AL (t : ℝ) : dist A (L t) = ‖axisX + t • axisY‖ := by
  simp only [A,L,pt,zero_smul,zero_add,one_smul,dist_zero_left]

set_option maxHeartbeats 4000000 in
lemma MT (g t : ℝ) : dist (M t) (T g) = ‖g • axisX - t • axisY‖ := by
  rw [dist_comm,M,T,pt,pt,dist_eq_norm]
  congr 1
  module

set_option maxHeartbeats 4000000 in
lemma saving_from_profit (hg : 1 ≤ g) (t : ℝ) :
    profit F.source axisX axisY g t ≤
      width (sites g t) + width (tri t) - fee t - dist A (T g) := by
  have hs : ({A,L t,T g} : Finset Plane) ⊆ sites g t := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp
  have hm := ready.mono (Finset.insert_nonempty ..) hs
  rw [AT hg,fee,dist_comm (M t),LM,AL]
  suffices he : profit F.source axisX axisY g t =
      width {A,L t,T g} + width (tri t) - (‖axisX + t • axisY‖+1) - (2+g) by
    rw [he]
    gcongr
  simp only [profit,tri,A,L,M,T,pt,zero_smul,add_zero,one_smul]

set_option maxHeartbeats 4000000 in
lemma benefit (hp : 1 ≤ g) (S : Sample axisX axisY g t flare)
    (h : flare/20 ≤ profit F.source axisX axisY g t) : Advantage g t := by
  refine ⟨S.positive,S.limit,?_,?_,?_⟩
  · rw [AL,AL,neg_smul,← sub_eq_add_neg]
    have h1 := S.low
    rw [excess,one_smul] at h1
    linarith only [h1]
  · rw [MT,MT,neg_smul,sub_neg_eq_add]
    have h2 := S.far
    rw [excess] at h2
    linarith only [h2]
  · linarith only [h.trans (saving_from_profit hp t)]

omit F in
set_option maxHeartbeats 4000000 in
theorem choose (q : Source) (j : ℕ) {g z : ℝ} (hg : g = 2*2^j) (hz : 0 < z) :
    ∃ F : Drawing, ∃ t : ℝ, 0 < t ∧ t ≤ z ∧ @Advantage F g t := by
  have hp : 1 ≤ g := by
    rw [hg]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num))
  obtain ⟨u,v,t,b,ht,ht',s⟩ := Bend.sample q j hg hz
  obtain ⟨x,y,S,hp'⟩ := Bend.orient (A:=q) s hp
  let D : Drawing := ⟨q,x,y,S.unit,S.axis,b⟩
  exact ⟨D,t,ht,ht',@benefit D g t hp S hp'⟩

end
end Ledger.Placement
end

section
namespace ListArrays
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Placement FourSites
variable {X D Y Q U W K : Type} {g t : ℝ}

abbrev Tile (X D Y : Type) := X × D × D × Y
abbrev Index (X D Y Q W U : Type) := Tile X D Y × Q × W × U

def board (g t : ℝ) (X D Y : Type) : Board Plane (Tile X D Y) :=
  quad A (L t) (M t) (T g) X D D Y

def layout (g t : ℝ) (X D Y Q W U : Type) : Board Plane (Index X D Y Q W U) :=
  (board g t X D Y).prod ((Board.atom (M t) Q).prod
    ((Board.atom (M t) W).prod (Board.atom (T g) U)))

set_option maxHeartbeats 4000000 in
lemma support :
    (layout g t X D Y Q W U).supp ⊆ sites g t := by
  refine (Board.supp_prod ..).trans (Set.union_subset
    (on_sites amem lmem mmem tmem) ((Board.supp_prod ..).trans ?_))
  exact Set.union_subset ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mmem))
    ((Board.supp_prod ..).trans (Set.union_subset
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mmem))
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr tmem))))

def tile [Zero K] (x : D → X) (y : D → Y) (R : Matrix D D K) (z : Tile X D Y) : K :=
  if z.1 = x z.2.1 ∧ z.2.2.2 = y z.2.2.1 then R z.2.2.1 z.2.1 else 0

def pile [MulZeroClass K] (x : D → X) (y : D → Y)
    (R : Q → Matrix D D K) (S : Q → Matrix U W K) (z : Index X D Y Q W U) : K :=
  tile x y (R z.2.1) z.1 * S z.2.1 z.2.2.2 z.2.2.1

variable {x : D → X} {y : D → Y}

omit F in
set_option maxHeartbeats 4000000 in
lemma cast_tile {R : Matrix D D ℤ} [CommRing K] :
    (Int.cast ∘ tile x y R : Tile X D Y → K) = tile x y (R.map Int.cast) := by
  ext
  simp [tile]

omit F in
set_option maxHeartbeats 4000000 in
lemma cast_pile {R : Q → Matrix D D ℤ} {S : Q → Matrix U W ℤ} [CommRing K] :
    (Int.cast ∘ pile x y R S : Index X D Y Q W U → K) =
    pile x y (fun q => (R q).map Int.cast) (fun q => (S q).map Int.cast) := by
  funext z
  simp [pile,tile]

def baseCost (g t : ℝ) (X D Y : Type) :=
  dist A (L t) * log (Nat.card X) + log (Nat.card D) + dist (M t) (T g) * log (Nat.card Y)

def floorCost (g t : ℝ) (X D Y W : Type) :=
  baseCost g t X D Y + dist (M t) (T g) * log (Nat.card W)

set_option maxHeartbeats 4000000 in
lemma tile_support : (board g t X D Y).supp ⊆ sites g t :=
  on_sites amem lmem mmem tmem

end
end ListArrays
end

section
namespace PacketAction
noncomputable section
open Classical Ledger
open Real (log exp)

open Placement ListArrays
open scoped Kronecker
variable {K I X Y D Q U W B V : Type} [CommSemiring K] [Fintype U] [Fintype V]

abbrev Result (X D Y Q W B : Type) := Index X D Y Q W W × B × B
abbrev Reader (Y B W V U K : Type) := Y → Matrix (B × W) (V × U) K

variable [F : Drawing] in
def disp (g t : ℝ) (X D Y Q W B : Type) : Board Plane (Result X D Y Q W B) :=
  (layout g t X D Y Q W W).prod (Board.wire A (T g) B)

def row (z : Index X D Y Q W W) (u : U) : Index X D Y Q W U :=
  (z.1,z.2.1,z.2.2.1,u)

def act (F : X → Matrix V B K) (Δ : Reader Y B W V U K)
    (R : Index X D Y Q W U → K) (z : Result X D Y Q W B) : K :=
  ∑ c : V × U, R (row z.1 c.2) *
    (F z.1.1.1 c.1 z.2.1 * Δ z.1.1.2.2.2 (z.2.2,z.1.2.2.2) c)

def residual (x : D → X) (y : D → Y) (i : Q → I)
    (E : I → D → D → Matrix V B K) (S : Q → Matrix U W K)
    (Δ : Reader Y B W V U K) (z : Result X D Y Q W B) : K :=
  if z.1.1.1 = x z.1.1.2.1 ∧ z.1.1.2.2.2 = y z.1.1.2.2.1 then
    (Δ z.1.1.2.2.2 * (E (i z.1.2.1) z.1.1.2.1 z.1.1.2.2.1 ⊗ₖ S z.1.2.1))
      (z.2.2,z.1.2.2.2) (z.2.1,z.1.2.2.1)
  else 0
set_option maxHeartbeats 4000000 in
lemma eval (x : D → X) (y : D → Y) (i : Q → I) (F : X → Matrix V B K)
    (Δ : Reader Y B W V U K)
    (A : I → Matrix D D K) (S : Q → Matrix U W K) :
    act F Δ (pile x y (A ∘ i) S) =
      residual x y i (fun l a b => A l b a • F (x a)) S Δ := by
  funext z
  by_cases he : z.1.1.1 = x z.1.1.2.1 ∧ z.1.1.2.2.2 = y z.1.1.2.2.1
  · simp [act,row,pile,tile,he.1,he.2,residual,Matrix.mul_apply,
      Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp [act,row,pile,tile,he,residual]

set_option maxHeartbeats 4000000 in
lemma linear {k : Type} [Field k] (x : D → X) (y : D → Y) (i : Q → I)
    (E E' : I → D → D → Matrix V B k) (S : Q → Matrix U W k) (Δ : Reader Y B W V U k) :
    residual x y i E S Δ - residual x y i E' S Δ =
      residual x y i (fun l a b => E l a b - E' l a b) S Δ := by
  funext z
  simp only [Pi.sub_apply,residual]
  split
  · have eq (M N : Matrix V B k) (L : Matrix U W k) :
        (M-N) ⊗ₖ L = M ⊗ₖ L - N ⊗ₖ L := by
      ext
      simp [Matrix.kroneckerMap_apply,sub_mul]
    rw [eq,Matrix.mul_sub,Matrix.sub_apply]
  exact sub_self _

end
end PacketAction
end

section
namespace MarkedWords
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Finset FourSites
variable {X K B : Type} {L : Board Plane X} {z : Plane} {m : ℕ}

abbrev Space (X : Type) (m : ℕ) := Fin m × (Fin m → X)

def marked (z : Plane) (L : Board Plane X) (m : ℕ) : Board Plane (Space X m) :=
  (Board.atom z (Fin m)).prod (L.pow m)

def word [CommMonoid K] (U Z : X → K) (m : ℕ) (x : Space X m) : K :=
  Z (x.2 x.1) * ∏ j ∈ univ.erase x.1, U (x.2 j)

set_option maxHeartbeats 4000000 in
lemma support {s : Finset Plane} (hz : z ∈ s) (hL : L.supp ⊆ s) :
    (marked z L m).supp ⊆ s :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr hz)) ((L.supp_pow m).trans hL))

omit F in
set_option maxHeartbeats 4000000 in
lemma cast_word (U Z : X → ℤ) (m : ℕ) [CommRing K] :
    (Int.cast ∘ word U Z m : Space X m → K) =
    word (Int.cast ∘ U) (Int.cast ∘ Z) m := by
  funext x
  simp [word]

variable [CommSemiring K] [Fintype B] {P U Z : X → K}

 
structure LocalChoice (L : Board Plane X) (z : Plane) (P U Z : X → K) (B : Type)
    [Fintype B] where
  old : X → K
  read : B → X → X
  weight : B → X → K
  atOld : L.At z old
  atWeight : ∀ b, L.At z (weight b)
  atRead : ∀ b x y, L.rel z x y → L.rel z (read b x) (read b y)
  fixed : ∀ b s, s ≠ z → ∀ x, L.rel s (read b x) x
  coefficient : ∀ x, P x * old x = U x
  new : ∀ x, ∑ b, P (read b x) * weight b x = Z x

set_option maxHeartbeats 4000000 in
lemma select [Finite X] (d : LocalChoice L z P U Z B) (m : ℕ) :
    (L.pow m).Res (tpow P m) (marked z L m) (word U Z m) := by
  let f (p : Space X m × B) (j : Fin m) :=
    if j = p.1.1 then d.read p.2 (p.1.2 j) else p.1.2 j
  let g (p : Space X m × B) := d.weight p.2 (p.1.2 p.1.1) *
    ∏ j ∈ univ.erase p.1.1, d.old (p.1.2 j)
  refine contract (N:=Board.atom z B) (f:=f) ?_ (g:=g) (Board.At.pure (s:=z) ?_) ?_
  · intro s p q h j
    by_cases he : s = z
    · subst s
      simp only [f,h.1.1 rfl,h.2 rfl]
      split
      · exact d.atRead _ _ _ (h.1.2 j)
      exact h.1.2 j
    have keep (u : Space X m × B) : L.rel s (f u j) (u.1.2 j) := by
      unfold f
      split
      · exact d.fixed _ _ he _
      exact L.refl _ _
    exact L.trans (keep p) (L.trans (h.1.2 j) (L.symm (keep q)))
  · intro p q h
    simp only [g,h.1.1 rfl,h.2 rfl]
    exact congrArg₂ (· * ·) (d.atWeight _ _ _ (h.1.2 _))
      (prod_congr rfl fun j _ => d.atOld _ _ (h.1.2 j))
  · intro x
    rw [word,← d.new,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [tpow_apply,← mul_prod_erase _ _ (mem_univ x.1)]
    have he : ∏ j ∈ univ.erase x.1, P (f (x,b) j) =
        ∏ j ∈ univ.erase x.1, P (x.2 j) :=
      prod_congr rfl fun j hj => by simp only [f,ite_eq_right (mem_erase.mp hj).1]
    rw [he]
    simp only [g,f,ite_eq_left rfl,← d.coefficient,prod_mul_distrib]
    ring

end
end MarkedWords
end

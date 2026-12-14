import Mathlib
import Conjectures.Erdos.P52.Part024

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}

set_option maxHeartbeats 4000000 in
lemma digits (n : ℕ) (x : ℤ) (h : |x| ≤ 2^n) :
    ∃ u : Fin (n+1) → ℤ, (∀ i, |u i| ≤ 1) ∧ x = ∑ i, 2^i.val * u i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,fun _ => by simpa using h,by simp⟩
  | succ n ih =>
    rw [pow_succ,abs_le] at h
    obtain ⟨a,ha,r⟩ := ih (x/2) (by rw [abs_le];omega)
    let u : Fin (n+2) → ℤ := Fin.cons (x % 2) a
    refine ⟨u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [u,Fin.cons_zero,abs_le];omega
      exact ha j
    rw [Fin.sum_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
      pow_succ',mul_assoc,← Finset.mul_sum,← r]
    omega

def Piece.small (t : Piece s) (b : ℕ) := ∀ v, (t.rule v).Small b
set_option maxHeartbeats 4000000 in
lemma Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small b) (e : b ≤ c) : t.small c :=
  fun i => (h i).mono e

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x):ℝ)

set_option maxHeartbeats 4000000 in
lemma card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp [Bdy,Msg,Label,two_mul,pow_add,pow_mul]

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Decoder

open Crossing
variable {w s d : ℕ}
open Node Network
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

set_option maxHeartbeats 4000000 in
lemma finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (e : ℤ) :
    ∃ t : Piece s, t.e = e ∧ t.small (3*d+2*w) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V,_,A,p,t,a,aw,ap,at',av,ae⟩ := h
  simp only [List.length_ofFn,List.map_ofFn,Function.comp_id] at at' av ae
  let f (i : Label d) := [diag i]
  let C := box f g
  have inj : Function.Injective f := fun _ _ k => diag_inj (List.cons.inj k).1
  let j : Network.Joint C A [] (port 0) [] p t := ⟨good _ _ (k:=1) (by decide),a⟩
  have wc : ∀ x, (C.rule x).Small (3*d+2*w) := by
    refine Node.small f g ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro i z hz
    rw [List.mem_singleton.mp hz]
    exact (fits_diag i).mono (by omega)
  have len : j.legs.length = s := by simp [Network.Joint.legs,at']
  have cnt : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum];omega
  obtain ⟨u,eu,wu,read⟩ := j.graft.to_piece j.good len (j.small wc aw) cnt e
  refine ⟨u,eu,wu,fun x => ?_⟩
  rw [read,← List.nil_append (List.ofFn _),← List.append_nil ([] ++ _),
    j.eval_graft diag diag_inj ap rfl (by simp [at'])]
  apply Finset.sum_congr rfl
  intro i _
  rw [ae,diag_swap]
  exact congrArg (· * L x i) (Node.eval f g (k:=1) (by decide) (fun _ => rfl) inj i)

end SumProductProof.Patch.Decoder

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

set_option maxHeartbeats 4000000 in
lemma Thin.fork (u : Thin τ d l) (v : Thin τ d r) (h : l.Disjoint r)
    (p : Spanned τ d (l++r)) : Thin τ d (l++r) := by
  obtain ⟨a,F,df,ef⟩ := u
  obtain ⟨b,G,dg,eg⟩ := v
  obtain ⟨c,q⟩ := p
  choose g hg eq using fun i j => q (splice l (a i) (b j))
  refine ⟨c,_,df.fork dg g hg,fun x y => ?_⟩
  have s : τ (splice (l++r) x y) =
      ∑ i, (∑ j, τ (splice (l++r) (splice l (a i) (b j)) y) * G x j) * F x i := by
    have z := splice_append l r x x y
    rw [splice_self] at z
    rw [← z,ef]
    apply Finset.sum_congr rfl
    intro i _
    rw [splice_comm h,eg]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [← splice_comm h,splice_append]
  rw [s]
  simp only [eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
lemma Thin.expand (h : Thin τ d (List.ofFn id)) (e : ℤ) (n : ℕ)
    (b : ∀ x, |τ x| ≤ 2^n) :
    ∃ t : Fin (n+1) → Piece s, (∀ k, (t k).small (3*d+2*w)) ∧
      (∀ k, (t k).e = e + k.val) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ k, (t k).term x := by
  obtain ⟨a,M,hM,basis⟩ := h
  choose f hf ef using fun i => digits n (τ (a i)) (b _)
  choose t ht st et using fun k => hM.finish (fun i => f i k) (fun i => hf i k) (e+k.val)
  refine ⟨t,st,ht,fun x => ?_⟩
  have use : ∀ u : Bdy w s, splice (List.ofFn id) u x = u := by
    intro u
    funext i
    simp [splice]
  have k : τ x = ∑ i : Fin (n+1), 2^i.val * (t i).eval (encode x) := by
    have r := basis x x
    simp only [use,ef,Finset.sum_mul] at r
    rw [r,Finset.sum_comm]
    simp only [et,Finset.mul_sum,mul_assoc]
  rw [k]
  simp only [Piece.term,ht,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Finset.mul_sum,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma wide (τ : Bdy w s → ℤ) (hs : 0 < s) : Thin τ (2*w*s) (List.ofFn id) := by
  have k (l : List (Fin s)) : Spanned τ (2*w*s) l := by
    apply Spanned.pad id card_bdy.le
    intro x
    refine ⟨fun j => if x = j then 1 else 0,fun i => ?_,fun y => ?_⟩
    · by_cases e : x = i <;> simp [e]
    simp
  suffices t : ∀ l : List (Fin s), l.Nodup → 0 < l.length → Thin τ (2*w*s) l from
    t _ (List.nodup_ofFn.mpr Function.injective_id) (by simpa)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h _
    have u := Thin.leaf i (k [i])
    by_cases a : l = []
    · rwa [a]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    have z : [i].Disjoint l := by
      intro j hj
      rwa [List.mem_singleton.mp hj]
    exact u.fork (ih hl (List.length_pos_iff.mpr a)) z (k _)

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

def Noncrossing (E : ℕ → ℕ → Prop) :=
  ∀ a i b j, a < i → i < b → b < j → E a b → E i j → False

def Allowed (E : ℕ → ℕ → Prop) (a b : ℕ) :=
  ∀ i j, E i j → (¬(a < i ∧ i < b ∧ b < j)) ∧ (¬(i < a ∧ a < j ∧ j < b))

variable {E : ℕ → ℕ → Prop} {a b m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Allowed.split (u : Allowed E a b) (h : Noncrossing E) (e : a+1 < b) :
    ∃ m, a < m ∧ m < b ∧ Allowed E a m ∧ Allowed E m b := by
  let S := (Finset.Icc (a+1) (b-1)).filter (fun i => i=a+1 ∨ E a i)
  have p : a+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,.inl rfl⟩
  let m := S.max' ⟨_,p⟩
  obtain ⟨v,w⟩ := Finset.mem_filter.mp (show m ∈ S from Finset.max'_mem ..)
  obtain ⟨left,right⟩ := Finset.mem_Icc.mp v
  have good : Allowed E a m := by
    intro i j hij
    rcases w with k|k
    · omega
    exact ⟨fun ⟨x,y,z⟩ => h _ _ _ _ x y z k hij,fun ⟨x,y,z⟩ => h _ _ _ _ x y z hij k⟩
  refine ⟨m,left,by omega,good,fun i j hij => ?_⟩
  have z := good i j hij
  have y := u i j hij
  refine ⟨by omega,fun t => ?_⟩
  have eq : i = a := by omega
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),Or.inr (eq ▸ hij)⟩
  exact (not_le.mpr t.2.1) (Finset.le_max' S j hj)

def interval (s a b : ℕ) : List (Fin s) := ((List.ofFn id).take b).drop a

set_option maxHeartbeats 4000000 in
lemma mem_interval (i : Fin s) : i ∈ interval s a b ↔ a ≤ i.val ∧ i.val < b := by
  rw [interval,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    simp only [List.getElem_take,List.getElem_ofFn,id_eq]
    rw [List.length_take,List.length_ofFn] at h
    omega
  rintro ⟨h,k⟩
  refine ⟨i.val-a,by rw [List.length_take,List.length_ofFn];omega,?_⟩
  simp only [List.getElem_take,List.getElem_ofFn,id_eq]
  exact Fin.ext (by dsimp;omega)

set_option maxHeartbeats 4000000 in
lemma interval_append (x : a ≤ m) (y : m ≤ b) :
    interval s a b = interval s a m ++ interval s m b := by
  conv_lhs => rw [← List.take_append_drop (m-a) (interval s a b)]
  simp only [interval,List.drop_take,List.take_take,min_eq_left (show m-a ≤ b-a by omega),
    List.drop_drop,Nat.add_sub_of_le x]
  rw [show b-a-(m-a) = b-m by omega]

set_option maxHeartbeats 4000000 in
lemma interval_thin {a b : ℕ} (h : Noncrossing E)
    (span : ∀ i j, Allowed E i j → Spanned τ d (interval s i j))
    (ha : a < s) (hab : a < b) (u : Allowed E a b) : Thin τ d (interval s a b) := by
  by_cases k : a+1 < b
  · obtain ⟨m,x,y,c,g⟩ := u.split h k
    have root := interval_thin h span ha x c
    by_cases hs : m < s
    · have second := interval_thin h span hs y g
      have z : (interval s a m).Disjoint (interval s m b) := by
        intro i hi hj
        exact (not_le.mpr ((mem_interval i).mp hi).2) ((mem_interval i).mp hj).1
      have top := span a b u
      rw [interval_append x.le y.le] at top ⊢
      exact root.fork second z top
    have emp : interval s m b = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [interval,List.length_drop,List.length_take,List.length_ofFn]
      omega
    rwa [interval_append x.le y.le,emp,List.append_nil]
  have e : (interval s a b).length = 1 := by
    simp only [interval,List.length_drop,List.length_take,List.length_ofFn]
    omega
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp e
  have p := span _ _ u
  rw [hi] at p ⊢
  exact Thin.leaf i p
termination_by b-a
decreasing_by all_goals omega

set_option maxHeartbeats 4000000 in
lemma triangulate {N : ℕ} (h : Noncrossing E) (hs : 0 < s) (hn : s ≤ N)
    (he : ∀ i j, E i j → j < N)
    (span : ∀ a b, Allowed E a b → Spanned τ d (interval s a b)) :
    Thin τ d (List.ofFn id) := by
  have k : Allowed E 0 N := fun i j e => by have := he i j e;omega
  have f := interval_thin h span hs (lt_of_lt_of_le hs hn) k
  rwa [interval,List.drop_zero,List.take_of_length_le (by simpa)] at f

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}

namespace Web
variable (W : Web N X) (S : Slice)

abbrev Tag := ∀ e : {e : Edge N // e.cuts S}, Label (W.d e)

def tag (x : X.el) : W.Tag S := fun e => (W.strand e).a x

set_option maxHeartbeats 4000000 in
lemma card_tag : Fintype.card (W.Tag S) = 2^(∑ e, if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  congr 1
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · exact fun e he => ite_eq_right fun h => he ⟨⟨e,h⟩,rfl⟩
  exact fun e => (ite_eq_left e.property).symm

set_option maxHeartbeats 4000000 in
lemma rect {t : W.Tag S} {x y : X.el}
    (h : W.Ok x ∧ W.tag S x = t) (k : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  have hx (e : Edge N) := show (W.strand e).a x = (W.strand e).b x from h.1 e
  have hy (e : Edge N) := show (W.strand e).a y = (W.strand e).b y from k.1 e
  constructor
  · intro e
    rw [Strand.Ok,(W.strand e).la,(W.strand e).lb,← hx,← hy]
    by_cases a : S e.src = S e.tgt
    · rw [a]
    have cut : Edge.cuts S e := by simpa [Edge.cuts] using a
    have b : (W.strand e).a x = (W.strand e).a y :=
      congrFun (h.2.trans k.2.symm) ⟨e,cut⟩
    simp [b]
  funext e
  change (W.strand e).a (X.mix S x y) = _
  rw [(W.strand e).la]
  split
  · exact congrFun h.2 e
  exact congrFun k.2 e

end Web

def hit (i j : ℕ) : ℕ := if i = j then 1 else 0
def inc (i : ℕ) (e : Edge N) := hit i e.src + hit i e.tgt
def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)
def potential (e : Edge N) := (e.tgt-e.src)*(N-(e.tgt-e.src))

set_option maxHeartbeats 4000000 in
lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    (∑ e, if Edge.cuts (band a b) e then W.d e else 0) ≤
      W.cost (inc a) + W.cost (inc b) + N*N*k := by
  have bound (e : Edge N) : (if e.cuts (band a b) then W.d e else 0) ≤
      W.d e * inc a e + W.d e * inc b e + k := by
    split
    next hc =>
      by_cases z : k ≤ W.d e
      · have f := h _ _ ⟨e,rfl,rfl,z⟩
        have u := e.le
        have r : ¬ ((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro ht
          simp [Edge.cuts,band,ht] at hc
        have cut : 0 < inc a e + inc b e := by
          unfold inc hit
          split_ifs <;> omega
        rw [← mul_add]
        exact (Nat.le_mul_of_pos_right _ cut).trans (Nat.le_add_right ..)
      omega
    exact Nat.zero_le _
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => bound e)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Finset.card_univ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X T : Type} [Fintype T] {b d : ℕ}

set_option maxHeartbeats 4000000 in
private lemma box_length (hd : 0 < d) :
    2 * ((2^d+1)*2^b)+1 ≤ (2:ℕ)^(b+d+2) := by
  have a : (2:ℕ) ≤ 2^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have c : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  rw [pow_add,pow_add]
  nlinarith only [c,Nat.mul_le_mul_right (2^b) a]

set_option maxHeartbeats 4000000 in
lemma max_rows (f : X → T → ℤ) [Fintype X] (h : ∀ x i, |f x i| ≤ 2^b)
    (a : (b+d+2)*Fintype.card T ≤ 2^d)
    (u : Finset (T → ℤ)) (sub : u ⊆ Finset.univ.image f) (hu : AddDissociated (u : Set (T → ℤ))) :
    u.card ≤ 2^d := by
  by_cases ht : Fintype.card T = 0
  · let _ : IsEmpty T := Fintype.card_eq_zero_iff.mp ht
    exact (show u.card ≤ 1 from Finset.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)).trans
      Nat.one_le_two_pow
  have hd : 0 < d := by
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,pow_zero] at a
    have := Nat.le_mul_of_pos_right (b+0+2) (Nat.pos_of_ne_zero ht)
    omega
  by_contra! k
  obtain ⟨v,hv,cv⟩ := Finset.exists_subset_card_eq (s:=u) (n:=2^d+1) k
  let m := (2^d+1)*2^b
  let S (s : ↥v.powerset) := ∑ y ∈ s.val, y
  have range (s : ↥v.powerset) (i : T) : |S s i| ≤ (m:ℤ) := by
    have z := Finset.mem_powerset.mp s.property
    rw [show S s i = ∑ y ∈ s.val, y i by simp [S,Finset.sum_apply]]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans (Finset.sum_le_card_nsmul _ _ ((2:ℤ)^b) ?_)
    · rw [nsmul_eq_mul]
      have d' := Finset.card_le_card z
      rw [cv] at d'
      exact_mod_cast Nat.mul_le_mul_right (2^b) d'
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (sub (hv (z hy)))
    exact h x i
  let code (s : ↥v.powerset) (i : T) : Fin (2*m+1) :=
    ⟨(S s i + m).toNat,by have := abs_le.mp (range s i); omega⟩
  have inj : Function.Injective code := by
    intro s t e
    apply Subtype.ext
    apply hu ((Finset.mem_powerset.mp s.property).trans hv)
      ((Finset.mem_powerset.mp t.property).trans hv)
    change S s = S t
    funext i
    have d₁ := (abs_le.mp (range s i)).1
    have d₂ := (abs_le.mp (range t i)).1
    have y : (S s i + m).toNat = (S t i + m).toNat := congrArg Fin.val (congrFun e i)
    omega
  have l := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Finset.card_powerset,Fintype.card_fun,Fintype.card_fin] at l
  have z := l.trans (Nat.pow_le_pow_left (box_length (b:=b) hd) _)
  rw [← pow_mul,pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at z
  omega

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {A : Type} [AddCommGroup A]
open Finset

set_option maxHeartbeats 4000000 in
lemma signed_basis (S : Finset A) :
    ∃ U ⊆ S, AddDissociated (U : Set A) ∧ ∀ x ∈ S, ∃ L ⊆ U, ∃ R ⊆ U,
      x = (∑ y ∈ L, y) - ∑ y ∈ R, y := by
  obtain ⟨U,h⟩ := (S.powerset.filter (fun t : Finset A => AddDissociated (t : Set A))).exists_maximal
    ⟨∅,by simp⟩
  simp only [mem_filter,mem_powerset] at h
  refine ⟨U,h.1.1,h.1.2,fun x hx => ?_⟩
  by_cases e : x ∈ U
  · exact ⟨{x},singleton_subset_iff.mpr e,∅,empty_subset _,by simp⟩
  have k : ¬AddDissociated (↑(insert x U) : Set A) := fun a =>
    h.not_gt ⟨insert_subset_iff.mpr ⟨hx,h.1.1⟩,a⟩ (ssubset_insert e)
  obtain ⟨B,C,hb,hc,d,ne,eq⟩ := not_addDissociated_iff_exists_disjoint.mp k
  rw [coe_subset] at hb hc
  by_cases a : x ∈ B
  · have f := disjoint_left.mp d a
    refine ⟨C,(subset_insert_iff_of_notMem f).mp hc,B.erase x,(subset_insert_iff.mp hb),?_⟩
    apply eq_sub_iff_add_eq.mpr
    rw [← eq,add_comm]
    exact sum_erase_add _ _ a
  have b := (subset_insert_iff_of_notMem a).mp hb
  by_cases z : x ∈ C
  · refine ⟨B,b,C.erase x,subset_insert_iff.mp hc,?_⟩
    apply eq_sub_iff_add_eq.mpr
    rw [eq,add_comm]
    exact sum_erase_add _ _ z
  exact (ne (h.1.2 b ((subset_insert_iff_of_notMem z).mp hc) eq)).elim

set_option maxHeartbeats 4000000 in
lemma rewrite_subset {L U : Finset A} (h : L ⊆ U) :
    ∑ y ∈ L, y = ∑ y ∈ U, if y ∈ L then y else 0 := by
  rw [← sum_filter]
  congr 1
  ext y
  exact ⟨fun hy => mem_filter.mpr ⟨h hy,hy⟩,fun hy => (mem_filter.mp hy).2⟩

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X T : Type} [Fintype T] {b d : ℕ}

set_option maxHeartbeats 4000000 in
lemma signed_family [Fintype X] (f : X → T → ℤ) (h : ∀ x i, |f x i| ≤ 2^b)
    (a : (b+d+2)*Fintype.card T ≤ 2^d) :
    ∃ (I : Type) (_ : Fintype I) (rep : I → X), Fintype.card I ≤ 2^d ∧
      ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧ ∀ t, f x t = ∑ i, f (rep i) t * c i := by
  obtain ⟨S,hS,hu,g⟩ := signed_basis (Finset.univ.image f)
  choose rep _ e using fun i : ↥S => Finset.mem_image.mp (hS i.property)
  have card : Fintype.card S ≤ 2^d := by rw [Fintype.card_coe];exact max_rows f h a S hS hu
  refine ⟨S,inferInstance,rep,card,fun x => ?_⟩
  obtain ⟨L,hl,R,hr,eq⟩ := g _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
  let c (i : S) : ℤ := (if i.val ∈ L then 1 else 0) - (if i.val ∈ R then 1 else 0)
  refine ⟨c,?_,fun t => ?_⟩
  · intro i
    unfold c
    split_ifs <;> norm_num
  rw [rewrite_subset hl,rewrite_subset hr,← Finset.sum_sub_distrib,← S.sum_attach] at eq
  rw [eq,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e]
  simp [c,Pi.sub_apply,ite_apply,mul_sub]

variable {w s : ℕ} {τ : Bdy w s → ℤ} {l : List (Fin s)}

set_option maxHeartbeats 4000000 in
lemma spanning (p : T → Bdy w s → ℤ)
    (hp : ∀ x, τ x = ∑ t, p t x) (hb : ∀ t x, |p t x| ≤ 2^b)
    (hr : ∀ t x y, p t (splice l x y) * p t (splice l y x) = p t x * p t y)
    (a : (b+d+2)*Fintype.card T ≤ 2^d) : Spanned τ d l := by
  let z (t : T) := if h : ∃ x, p t x ≠ 0 then h.choose else default
  let f (x : Bdy w s) (t : T) := p t (splice l x (z t))
  obtain ⟨I,_,r,hI,e⟩ := signed_family f (fun _ _ => hb ..) a
  apply Spanned.pad r hI
  intro x
  obtain ⟨c,hc,g⟩ := e x
  refine ⟨c,hc,fun y => ?_⟩
  simp only [hp,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases u : ∃ x, p t x ≠ 0
  · have ne : p t (z t) ≠ 0 := by simpa only [z,dite_eq_left u] using u.choose_spec
    have key (v : Bdy w s) :
        p t (splice l v y) * p t (z t) = f v t * p t (splice l (z t) y) := by
      rw [← hr]
      have a : splice l (splice l v y) (z t) = splice l v (z t) := by
        funext i; by_cases k : i ∈ l <;> simp [splice,k]
      have b : splice l (z t) (splice l v y) = splice l (z t) y := by
        funext i; by_cases k : i ∈ l <;> simp [splice,k]
      rw [a,b]
    apply mul_right_cancel₀ ne
    rw [key,g,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_right_comm _ (c i) _,← key,mul_right_comm]
  push Not at u
  simp [u]

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}

set_option maxHeartbeats 4000000 in
lemma potential_le (e : Edge N) : potential e ≤ N*N :=
  Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..)

set_option maxHeartbeats 4000000 in
lemma width_at (W : Web N X) (e : Edge N) : W.d e ≤ W.cost (inc e.src) := by
  have h : 0 < inc e.src e := by simp [inc,hit]
  exact (Nat.le_mul_of_pos_right _ h).trans (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun x => W.d x * inc e.src x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

set_option maxHeartbeats 4000000 in
lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  apply le_trans (Finset.sum_le_card_nsmul _ _ (d*(N*N)) ?_)
  · rw [smul_eq_mul,Finset.card_univ]
    exact Nat.mul_le_mul_right _ card_edge
  exact fun e _ => Nat.mul_le_mul ((width_at W e).trans (h e.src)) (potential_le e)

structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

def eval (P : Polygon N w s) (x : Bdy w s) :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

def energy (P : Polygon N w s) := P.web.cost potential

structure Small (P : Polygon N w s) (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ x, |P.g x| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 4*w

variable {P : Polygon N w s} {C : ℕ}

set_option maxHeartbeats 4000000 in
lemma Small.sum_bound (h : P.Small C) (p : P.Ω.el → Prop) [DecidablePred p] (x : Bdy w s) :
    |∑ y, if p y then P.g (x,y) else 0| ≤ 2^(2*C*w) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ ((2:ℤ)^(C*w)) ?_)
  · rw [Finset.card_univ,nsmul_eq_mul,two_mul C,add_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (by positivity)
  intro y _
  split
  · exact h.weight _
  rw [abs_zero];positivity

set_option maxHeartbeats 4000000 in
lemma Small.eval_bound (h : P.Small C) (x : Bdy w s) : |P.eval x| ≤ 2^(2*C*w) :=
  h.sum_bound (fun y => P.web.Ok (x,y)) x

set_option maxHeartbeats 4000000 in
lemma Small.cut (h : P.Small C) {k a b : ℕ}
    (hk : (N*N)*k ≤ w) (g : Allowed (P.web.Fat k) a b) :
    Fintype.card (P.web.Tag (band a b)) ≤ 2^(9*w) := by
  rw [Web.card_tag]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (thin_cut_bound _ g).trans
  have := h.load a
  have := h.load b
  omega
end Polygon

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

structure Quad (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ab : a < b
  bc : b < c
  cd : c < d
  bound : d < N

namespace Quad
variable {N k u v : ℕ} (q : Quad N)

def e12 : Edge N := ⟨q.a,q.b,q.ab.le,q.bc.trans (q.cd.trans q.bound)⟩
def e23 : Edge N := ⟨q.b,q.c,q.bc.le,q.cd.trans q.bound⟩
def e34 : Edge N := ⟨q.c,q.d,q.cd.le,q.bound⟩
def e14 : Edge N := ⟨q.a,q.d,((q.ab.trans q.bc).trans q.cd).le,q.bound⟩
def e13 : Edge N := ⟨q.a,q.c,(q.ab.trans q.bc).le,q.cd.trans q.bound⟩
def e24 : Edge N := ⟨q.b,q.d,(q.bc.trans q.cd).le,q.bound⟩

def cross (f : Edge N → ℕ) := f q.e13 + f q.e24
def horiz (f : Edge N → ℕ) := f q.e12 + f q.e34
def vert (f : Edge N → ℕ) := f q.e23 + f q.e14

set_option maxHeartbeats 4000000 in
lemma horiz_inc (i) : q.horiz (inc i) = q.cross (inc i) := by
  simp only [horiz,cross,inc,e12,e34,e13,e24]
  ac_rfl
set_option maxHeartbeats 4000000 in
lemma vert_inc (i) : q.vert (inc i) = q.cross (inc i) := by
  simp only [vert,cross,inc,e23,e14,e13,e24]
  ac_rfl

set_option maxHeartbeats 4000000 in
lemma energy_cast (e : Edge N) :
    (potential e:ℤ) = ((e.tgt:ℤ)-e.src)*(N-((e.tgt:ℤ)-e.src)) := by
  unfold potential
  rw [Nat.cast_mul,Nat.cast_sub ((Nat.sub_le ..).trans e.lt.le),Nat.cast_sub e.le]

set_option maxHeartbeats 4000000 in
lemma horiz_eq : q.cross potential = q.horiz potential + 2*(q.c-q.b)*(N-(q.d-q.a)) := by
  apply Int.ofNat_inj.mp
  have e := ((q.ab.trans q.bc).trans q.cd).le
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q.bc.le,
    Nat.cast_sub ((Nat.sub_le ..).trans q.bound.le),Nat.cast_sub e]
  simp only [cross,horiz,Nat.cast_add,energy_cast,e12,e34,e13,e24,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 4000000 in
lemma vert_eq : q.cross potential = q.vert potential + 2*(q.b-q.a)*(q.d-q.c) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q.ab.le,Nat.cast_sub q.cd.le]
  simp only [cross,vert,Nat.cast_add,energy_cast,e23,e14,e13,e24,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 4000000 in
lemma savings : q.horiz potential + 2 ≤ q.cross potential ∧
    q.vert potential + 2 ≤ q.cross potential := by
  have aux {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ 2*a*b :=
    (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hb)
  constructor
  · rw [q.horiz_eq]
    exact Nat.add_le_add_left (aux (Nat.sub_pos_of_lt q.bc)
      (Nat.sub_pos_of_lt ((Nat.sub_le ..).trans_lt q.bound))) _
  rw [q.vert_eq]
  exact Nat.add_le_add_left (aux (Nat.sub_pos_of_lt q.ab) (Nat.sub_pos_of_lt q.cd)) _

set_option maxHeartbeats 4000000 in
lemma drop (h : u+v ≤ k) : u*q.horiz potential + v*q.vert potential + 2*k ≤ k*q.cross potential := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr,add_mul,add_mul]
  have a := Nat.mul_le_mul_left u q.savings.1
  have b := Nat.mul_le_mul_left v q.savings.2
  have g : 2 ≤ q.cross potential := (Nat.le_add_left ..).trans q.savings.1
  have c := Nat.mul_le_mul_left r g
  rw [mul_add] at a b
  omega

end Quad

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Web

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}
variable (W : Web N X)

def put (t : Strand X e) : Web N X := ⟨Function.update W.strand e t⟩
@[simp] lemma here (t : Strand X e) : (W.put t).strand e = t := Function.update_self e t W.strand
set_option maxHeartbeats 4000000 in
lemma elsewhere (t : Strand X e) (p) (h : p ≠ e) : (W.put t).strand p = W.strand p :=
  Function.update_of_ne h ..

set_option maxHeartbeats 4000000 in
lemma changed {V : Web N X} (h : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : V.d e = W.d e + k) {P : X.el → Prop}
    (a : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k*f e) := by
  have c (x : X.el) (p : Edge N) :
      (V.strand p).Ok x ↔ (W.strand p).Ok x ∧ (p=e → P x) := by
    by_cases z : p = e
    · subst p;simpa using a x
    simp [z,h p z]
  have g (p) : V.d p = W.d p + if p=e then k else 0 := by
    by_cases z : p = e
    · subst p;simpa using hd
    simp [d,h p z,z]
  constructor
  · intro x
    simp only [Ok,c,forall_and,forall_eq]
  intro f
  simp [cost,g,add_mul,Finset.sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d*f e) := by
  let u := (W.strand e).merge t
  refine ⟨W.put u,W.changed (W.elsewhere u) ?_ ?_⟩
  · rw [d,here]
    rfl
  intro x
  rw [here]
  exact Strand.merge_ok ..

set_option maxHeartbeats 4000000 in
lemma split {k : ℕ} (h : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧ (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧ (∀ f, W.cost f = V.cost f + k*f e) := by
  obtain ⟨a,b,t,x,y,v,r⟩ := (W.strand e).peel h
  have u : W.d e = (W.put t).d e + k := by unfold d;rw [here];exact v
  have z (s) : (W.strand e).Ok s ↔ ((W.put t).strand e).Ok s ∧ a s = b s := by
    rw [here,r]
  exact ⟨a,b,W.put t,x,y,fun p hp => congrArg Strand.d (W.elsewhere t p hp),
    (W.put t).changed (fun p hp => (W.elsewhere t p hp).symm) u z⟩

end SumProductProof.Patch.Web

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok : ∀ x, P.web.Ok x ↔ core.Ok x ∧ a x = c x ∧ b x = d x
  cost : ∀ f, P.web.cost f = core.cost f + k*q.cross f

set_option maxHeartbeats 4000000 in
lemma spot (h : ¬Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  unfold Noncrossing at h
  push Not at h
  obtain ⟨_,_,_,_,u,v,w,⟨e,rfl,rfl,he⟩,⟨r,rfl,rfl,hr⟩,_⟩ := h
  have ne : r ≠ e := fun t => u.ne (congrArg Edge.src t.symm)
  obtain ⟨a,c,U,la,lc,rem,eq,co⟩ := P.web.split he
  obtain ⟨b,d,V,lb,ld,_,eq',co'⟩ := U.split (hr.trans_eq (rem _ ne).symm)
  let q : Quad N := ⟨_,_,_,_,u,v,w,r.lt⟩
  refine ⟨⟨q,a,b,c,d,la,lb,lc,ld,V,?_,?_⟩⟩
  · intro x
    rw [eq,eq']
    tauto
  intro f
  rw [co,co']
  change _ = V.cost f + k*(f e+f r)
  rw [mul_add]
  ac_rfl

namespace Spot

variable (j : P.Spot k)

include j in
set_option maxHeartbeats 4000000 in
lemma floor : 2*k ≤ P.energy := by
  have a : 2 ≤ j.q.cross potential := (Nat.le_add_left ..).trans j.q.savings.1
  rw [energy,j.cost,mul_comm 2]
  exact (Nat.mul_le_mul_left _ a).trans (Nat.le_add_left ..)

def kernel (z : P.All.el) : ℤ := if j.core.Ok z then P.g z else 0
def test (z : P.All.el) : ℤ := if j.a z = j.c z ∧ j.b z = j.d z then 1 else 0

set_option maxHeartbeats 4000000 in
lemma eval_test (x : Bdy w s) : P.eval x = ∑ y : P.Ω.el, j.kernel (x,y)*j.test (x,y) := by
  unfold eval
  apply Finset.sum_congr rfl
  intro y _
  simp only [kernel,test,mul_ite,mul_one,mul_zero,← ite_and]
  exact if_congr ((j.ok _).trans and_comm) rfl rfl

def resolved (t : Term k) (z : P.All.el) := t.contract (j.a z) (j.b z) (j.c z) (j.d z)

end Spot

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t
abbrev Inside := Label t.u × Label t.u × Label t.v × Label t.v

def aux : Space := (Space.atom (Color t) j.q.a).prod ((Space.atom (Color t) j.q.b).prod
  ((Space.atom (Color t) j.q.c).prod (Space.atom (Color t) j.q.d)))

def linked (r : Tuple t) :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) :=
  t.t₁ (j.a z) r.1.1 r.1.2 * t.t₂ (j.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (j.c z) r.2.2.1.1 r.2.2.1.2 * t.t₄ (j.d z) r.2.2.2.1 r.2.2.2.2

def place (u : Inside t) : Tuple t :=
  ((u.1,u.2.2.2),(u.1,u.2.2.1),(u.2.1,u.2.2.1),(u.2.1,u.2.2.2))

def recover (v : Tuple t) : Inside t := (v.1.1,v.2.2.1.1,v.2.1.2,v.1.2)

set_option maxHeartbeats 4000000 in
lemma linked_iff (v) : linked t v ↔ v ∈ Set.range (place t) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨recover t v,Prod.ext rfl (Prod.ext (Prod.ext a rfl)
      (Prod.ext (Prod.ext rfl c) (Prod.ext b d)))⟩
  rintro ⟨x,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
lemma contract (z : P.All.el) : j.resolved t z = ∑ r, if linked t r then j.weight t z r else 0 := by
  have e : Function.LeftInverse (recover t) (place t) := fun _ => rfl
  have f : j.resolved t z = ∑ u, j.weight t z (place t u) := by
    simp only [resolved,Term.contract,Fintype.sum_prod_type,place,weight]
  rw [f]
  apply Fintype.sum_of_injective _ e.injective
  · exact fun v hv => ite_eq_right (mt (linked_iff t v).mp hv)
  exact fun u => (ite_eq_left ((linked_iff t _).mpr ⟨u,rfl⟩)).symm

set_option maxHeartbeats 4000000 in
lemma aux_card : Fintype.card (j.aux t).el ≤ 2^(4*k) := by
  change Fintype.card (Tuple t) ≤ _
  simp only [Tuple,Color,Label,Fintype.card_prod,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.width;omega)

set_option maxHeartbeats 4000000 in
lemma weight_bound {B : ℕ} (h : t.Small B) (z : P.All.el) (r : Tuple t) :
    |j.weight t z r| ≤ 2^(4*(B*k)) := by
  obtain ⟨_,a,b,c,d⟩ := h
  unfold weight
  rw [abs_mul,abs_mul,abs_mul,show 4*(B*k) = B*k+B*k+B*k+B*k by omega,pow_add,pow_add,pow_add]
  gcongr
  · exact a ..
  · exact b ..
  · exact c ..
  exact d ..

end SumProductProof.Patch.Polygon.Spot

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

abbrev Extra := P.Ω.prod (j.aux t)
abbrev New := Joint w s (j.Extra t)
def old (z : (j.New t).el) : P.All.el := (z.1,z.2.1)
def legs (z : (j.New t).el) : Tuple t := z.2.2

set_option maxHeartbeats 4000000 in
lemma proj : Preserves (j.old t) := fun _ _ _ => rfl

set_option maxHeartbeats 4000000 in
lemma local_legs :
    Local j.q.a (fun z => (j.legs t z).1) ∧
    Local j.q.b (fun z => (j.legs t z).2.1) ∧
    Local j.q.c (fun z => (j.legs t z).2.2.1) ∧
    Local j.q.d (fun z => (j.legs t z).2.2.2) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def updated (z : (j.New t).el) := P.g (j.old t z) * j.weight t (j.old t z) (j.legs t z)

set_option maxHeartbeats 4000000 in
lemma sep : Separable (j.updated t) := by
  obtain ⟨a,b,c,d⟩ := j.local_legs t
  have h := j.proj t
  let f₁ := ((j.la.pull h).pair a).post (fun r => t.t₁ r.1 r.2.1 r.2.2)
  let f₂ := ((j.lb.pull h).pair b).post (fun r => t.t₂ r.1 r.2.1 r.2.2)
  let f₃ := ((j.lc.pull h).pair c).post (fun r => t.t₃ r.1 r.2.1 r.2.2)
  let f₄ := ((j.ld.pull h).pair d).post (fun r => t.t₄ r.1 r.2.1 r.2.2)
  exact (P.sep.pull h).mul (((f₁.separable.mul f₂.separable).mul f₃.separable).mul f₄.separable)

set_option maxHeartbeats 4000000 in
lemma sides :
    ∃ W : Web N (j.New t),
      (∀ z, W.Ok z ↔ j.core.Ok (j.old t z) ∧ linked t (j.legs t z)) ∧
      ∀ f, W.cost f = j.core.cost f + (t.u*j.q.horiz f + t.v*j.q.vert f) := by
  obtain ⟨a,b,c,d⟩ := j.local_legs t
  let top : Strand (j.New t) j.q.e12 := ⟨t.u,_,_,a.post Prod.fst,b.post Prod.fst⟩
  let bot : Strand (j.New t) j.q.e34 := ⟨t.u,_,_,c.post Prod.fst,d.post Prod.fst⟩
  let side : Strand (j.New t) j.q.e23 := ⟨t.v,_,_,b.post Prod.snd,c.post Prod.snd⟩
  let last : Strand (j.New t) j.q.e14 := ⟨t.v,_,_,a.post Prod.snd,d.post Prod.snd⟩
  obtain ⟨U,a₁,c₁⟩ := (j.core.pull (j.proj t)).add top
  obtain ⟨V,a₂,c₂⟩ := U.add bot
  obtain ⟨T,a₃,c₃⟩ := V.add side
  obtain ⟨W,a₄,c₄⟩ := T.add last
  refine ⟨W,?_,?_⟩
  · intro z
    simp only [a₄,a₃,a₂,a₁,Web.ok_pull,and_assoc]
    rfl
  intro f
  rw [c₄,c₃,c₂,c₁,Web.cost_pull]
  simp only [top,bot,side,last,Quad.horiz,Quad.vert,mul_add,add_assoc]

end SumProductProof.Patch.Polygon.Spot

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

set_option maxHeartbeats 4000000 in
lemma size {C B : ℕ} (hk : k ≤ w) (h : P.Small C) (g : t.Small B)
    (x : (j.New t).el) : |j.updated t x| ≤ 2^((C+4*B+4)*w) := by
  rw [updated,abs_mul]
  apply le_trans (mul_le_mul (h.weight _) (j.weight_bound t g ..) (abs_nonneg _) (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  have z := Nat.mul_le_mul_left (4*B) hk
  rw [add_mul,add_mul,← mul_assoc]
  omega

set_option maxHeartbeats 4000000 in
lemma child {C B : ℕ} (hk : k ≤ w) (h : P.Small C) (g : t.Small B) :
    ∃ Q : Polygon N w s, Q.Small (C+4*B+4) ∧ Q.energy+2*k ≤ P.energy ∧
      ∀ x, Q.eval x = ∑ y : P.Ω.el, j.kernel (x,y) * j.resolved t (x,y) := by
  obtain ⟨W,a,b⟩ := j.sides t
  let Q : Polygon N w s := ⟨j.Extra t,W,j.updated t,j.sep t⟩
  have lower : Q.energy + 2*k ≤ P.energy := by
    change W.cost _ + 2*k ≤ P.web.cost _
    rw [b,j.cost,add_assoc]
    exact Nat.add_le_add_left (j.q.drop t.width) _
  refine ⟨Q,⟨?_,j.size t hk h g,?_⟩,lower,?_⟩
  · change Fintype.card (P.Ω.el × (j.aux t).el) ≤ _
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul h.card (j.aux_card t)).trans
    rw [← pow_add,add_mul,add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i
    apply le_trans _ (h.load i)
    change W.cost (inc i) ≤ _
    rw [b,j.cost,Quad.horiz_inc,Quad.vert_inc,← add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ t.width) _
  intro x
  change (∑ y : P.Ω.el × Tuple t, if W.Ok (x,y) then
    P.g (x,y.1) * j.weight t (x,y.1) y.2 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  erw [j.contract t (x,y),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [kernel,ite_mul,zero_mul]
  simp only [mul_ite,mul_zero,← ite_and]
  exact if_congr (a (x,y,r)) rfl rfl

end SumProductProof.Patch.Polygon.Spot

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}

set_option maxHeartbeats 4000000 in
lemma Small.interval_span (h : P.Small C) {k a b : ℕ}
    (hk : N*N*k ≤ w) (u : Allowed (P.web.Fat k) a b)
    (slack : 2*C*w+100*w+2 ≤ 2^(35*w)) :
    Spanned P.eval (100*w) (interval s a b) := by
  let S := band a b
  let matchAt (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let entry (t : P.web.Tag S) z := if matchAt t z then P.g z else 0
  let part (t : P.web.Tag S) (x : Bdy w s) := ∑ y : P.Ω.el, entry t (x,y)
  have row (t : P.web.Tag S) : SeparableAt S (X:=terminal w s) (part t) := by
    have e : SeparableAt S (entry t) :=
      (P.sep S).mask (matchAt t) (fun a b => P.web.rect S a b)
    exact e.trace
  have eq (x y : Bdy w s) : splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if i ∈ interval s a b then x i else y i) = if S i.val then x i else y i
    simp [S,band,mem_interval]
  refine spanning part ?_ (fun t x => h.sum_bound (fun y => matchAt t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases e : P.web.Ok (x,y) <;> simp [entry,matchAt,e]
  · intro t x y
    rw [eq,eq]
    exact row t x y
  apply (Nat.mul_le_mul slack (h.cut hk u)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 4000000 in
lemma Small.thin (h : P.Small C) {k : ℕ} (hk : N*N*k ≤ w) (hs : 0 < s) (hn : s ≤ N)
    (slack : 2*C*w+100*w+2 ≤ 2^(35*w)) (u : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine triangulate u hs hn ?_ (fun _ _ g => h.interval_span hk g slack)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

def Almost (p : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above p z ∧ Below (-(p:ℤ)) (x-y-z)

namespace Almost

variable {m n j : ℕ} {x y z : ℝ}

set_option maxHeartbeats 4000000 in
lemma refl (n x) : Almost n x x := ⟨0, Above.zero _, by simpa using Below.zero (-(n:ℤ))⟩

set_option maxHeartbeats 4000000 in
lemma mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,ha.mono (by omega),ea.mono (by omega)⟩

set_option maxHeartbeats 4000000 in
lemma trans (a : Almost (n+1) x y) (b : Almost (n+1) y z) : Almost n x z := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,ht,et⟩ := b
  refine ⟨s+t,(hs.add ht).mono (by omega),?_⟩
  convert (es.add et).mono (l := -(n:ℤ)) (by omega) using 1
  ring

set_option maxHeartbeats 4000000 in
lemma scale (h : Almost m x y) (lo : Above (-(j:ℤ)) z) (hi : Below j z)
    (e : j+n ≤ m) : Almost n (z*x) (z*y) := by
  obtain ⟨s,hs,es⟩ := h
  refine ⟨z*s,(lo.mul hs).mono (by omega),?_⟩
  simpa only [mul_sub] using (hi.mul es).mono (l := -(n:ℤ)) (by omega)

set_option maxHeartbeats 4000000 in
lemma sum {I : Type} [Fintype I] {f g : I → ℝ}
    (a : Fintype.card I ≤ 2^j) (h : ∀ i, Almost (j+n) (f i) (g i)) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z hz ez using h
  refine ⟨∑ i, z i,(Above.sum hz).mono (by omega),?_⟩
  simpa only [Finset.sum_sub_distrib] using
    (Below.sum ez a).mono (l := -(n:ℤ)) (by omega)

end Almost

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}
variable {n m d : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧ (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

set_option maxHeartbeats 4000000 in
lemma Approx.leaf (u : Thin P.eval (100*w) (List.ofFn id)) (a : P.Small C)
    (h : 2*C*w+1 ≤ 2^d) : P.Approx n d := by
  obtain ⟨t,hb,_,eq⟩ := u.expand 0 _ a.eval_bound
  refine ⟨_,inferInstance,t,by simpa only [Fintype.card_fin] using h,
    fun i => (hb i).mono (by omega),fun x => ?_⟩
  rw [← eq,zpow_zero,one_mul]
  exact Almost.refl .. 

set_option maxHeartbeats 4000000 in
lemma Approx.join {I : Type} [Fintype I] {b c h : ℕ} (e : I → ℤ)
    (Q : I → Polygon N w s)
    (en : ∀ i, |e i| ≤ h) (card : Fintype.card I ≤ 2^b)
    (fc : ∀ i, (Q i).Approx m c)
    (fe : ∀ x, Almost (n+1) (P.eval x) (∑ i, (2:ℝ)^e i * ((Q i).eval x : ℝ)))
    (dc : b+c ≤ d) (loss : h+(b+(n+1)) ≤ m) :
    P.Approx n d := by
  choose J inst t ct st et using fc
  let addE (i : I) (p : Piece s) := { p with e := e i + p.e }
  let u (ij : Sigma J) := addE ij.1 (t ij.1 ij.2)
  refine ⟨Sigma J,inferInstance,u,?_,fun ij => st ij.1 ij.2,fun x => ?_⟩
  · rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : I, 2^c := Finset.sum_le_sum fun i _ => ct i
      _ = Fintype.card I * 2^c := by simp
      _ ≤ 2^b * 2^c := Nat.mul_le_mul_right _ card
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) dc
  apply (fe x).trans
  rw [Fintype.sum_sigma]
  apply Almost.sum card
  intro i
  have ueq (j : J i) : (u ⟨i,j⟩).term x = (2:ℝ)^e i * (t i j).term x := by
    simp only [u,addE,Piece.term,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
    rfl
  simp only [ueq,← Finset.mul_sum]
  obtain ⟨lo,hi⟩ := abs_le.mp (en i)
  exact (et i x).scale ((Above.pow _).mono lo) ((Below.pow _).mono hi) loss

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}
variable {k r B m n b c d p : ℕ}

set_option maxHeartbeats 4000000 in
lemma Spot.replace (a : P.Spot k) (h : P.Small C) (hk : k ≤ w)
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (he : ∀ z, Almost p (a.test z) (∑ i, (2:ℝ)^(t i).e * (a.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s, Q.Small (C+4*B+4) → Q.energy + 2*k ≤ P.energy →
      Q.Approx m c)
    (hr : r ≤ 2^b) (hd : b+c ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ p) (hm : B*k + (b + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ drop table using fun i => a.child (t i) hk h (ht i)
  refine Approx.join (fun i => (t i).e) Q (fun i => (ht i).1)
    (by simpa only [Fintype.card_fin] using hr) (fun i => ih _ (hQ i) (drop i)) ?_ hd hm
  intro x
  rw [a.eval_test]
  simp only [table, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Almost.sum h.card
  intro y
  have bnd : |a.kernel (x,y)| ≤ 2^(C*w) := by
    unfold kernel
    split
    · exact h.weight _
    simp
  have g := (he (x,y)).scale (n := C*w+(n+1))
    ((Above.int _).mono (by omega)) (Below.int bnd) hp
  simpa only [Finset.mul_sum,mul_left_comm (a.kernel (x,y) : ℝ)] using g

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Filter Crossing

set_option maxHeartbeats 4000000 in
theorem descent (cross : CrossingRule) (N J : ℕ) (hj : 0 < J)
    (hN : N*N ≤ J) (k : ℕ) :
    ∀ C A D : ℕ, 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N → ∀ P : Polygon N w s, P.Small C →
      P.energy < k*(2*(w/J)) → P.Approx (A*w) (w/D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro C A D hd
    let R := (2*C+A+2)*(2*J)
    have h2 : 0 < D*2 := by omega
    obtain ⟨B,hb⟩ := cross R (D*2) h2
    have recurse := ih (C+4*B+4) (B+A+2) (D*2) h2
    filter_upwards [(tendsto_div_const J hj).eventually hb,recurse,
      eventually_exp (2*C+100) 2 D hd,eventually_ge_atTop J] with w rule recw grow hw
    intro s hs sn P h e
    let b := w/J
    have small : b ≤ w := Nat.div_le_self .. 
    have pos : 0 < w := hj.trans_le hw
    by_cases plan : Noncrossing (P.web.Fat b)
    · have cuts := (Nat.mul_le_mul_right b hN).trans (Nat.mul_div_le ..)
      have a : w/D ≤ w := Nat.div_le_self ..
      have slack := grow.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      rw [add_mul] at grow slack
      exact Approx.leaf (h.thin cuts hs sn (by omega) plan) h (by omega)
    obtain ⟨z⟩ := spot plan
    obtain ⟨r,t,hr,ht,htest⟩ := rule
    refine z.replace h small (p:=R*b) (m:=(B+A+2)*w) (b:=b/(D*2)) (c:=w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro y
      obtain ⟨v,hv⟩ := htest (z.a y) (z.b y) (z.c y) (z.d y)
      refine ⟨_,⟨v,rfl⟩,?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hq drop
      apply recw s hs sn Q hq
      rw [Nat.succ_mul] at e
      exact Nat.lt_of_add_lt_add_right (drop.trans_lt e)
    · have le := Nat.div_le_div_right (c:=D*2) small
      rw [← Nat.div_div_eq_div_mul w] at le ⊢
      omega
    · have lower := Nat.mul_le_mul_left (2*C+A+2) (div_lower w J hj hw)
      rw [← mul_assoc (2*C+A+2) (2*J)] at lower
      apply le_trans _ lower
      rw [add_mul,add_mul,mul_assoc]
      omega
    · have h1 := Nat.mul_le_mul_left B small
      have h2' := (Nat.div_le_self b (D*2)).trans small
      rw [add_mul,add_mul]
      omega

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X : Space} {N i j w : ℕ} {u v : X.el → Signal}

def Alphabet (u : X.el → Signal) (w : ℕ) :=
  ∃ T : Finset Signal, T.card ≤ 2^w ∧ ∀ z, u z ∈ T

set_option maxHeartbeats 4000000 in
lemma Alphabet.encode (h : Alphabet u w) :
    ∃ (f : Signal → Label w) (A : Signal → Prop), ∀ x z, u x = z ↔ f (u x) = f z ∧ A z := by
  obtain ⟨T,b,k⟩ := h
  obtain ⟨e⟩ : Nonempty (↥T ↪ Label w) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using b)
  let f (z : Signal) := if p : z ∈ T then e ⟨z,p⟩ else (0 : Label w)
  refine ⟨f,fun z => z ∈ T,fun x z => ⟨?_,?_⟩⟩
  · rintro rfl;exact ⟨rfl,k x⟩
  rintro ⟨eq,p⟩
  simp only [f,dite_eq_left (k x),dite_eq_left p] at eq
  exact congrArg Subtype.val (e.injective eq)

set_option maxHeartbeats 4000000 in
lemma Web.link (W : Web N X) (hi : i < N) (hj : j < N)
    (a : Local i u) (b : Local j v) (c : Alphabet u w) :
    ∃ (Z : Web N X) (A : X.el → Prop), Stable A ∧
      (∀ x, Z.Ok x ∧ A x ↔ W.Ok x ∧ u x = v x) ∧
      ∀ p, Z.cost (inc p) = W.cost (inc p) + w * (hit p i + hit p j) := by
  obtain ⟨f,A,g⟩ := c.encode
  rcases le_total i j with k|k
  · let e : Edge N := ⟨i,j,k,hj⟩
    let t : Strand X e := ⟨w,_,_,a.post f,b.post f⟩
    obtain ⟨Z,h,d⟩ := W.add t
    refine ⟨Z,_,b.test A,fun x => ?_,fun p => d _⟩
    rw [h,g,and_assoc]
    rfl
  let e : Edge N := ⟨j,i,k,hi⟩
  let t : Strand X e := ⟨w,_,_,b.post f,a.post f⟩
  obtain ⟨Z,h,d⟩ := W.add t
  refine ⟨Z,_,b.test A,fun x => ?_,fun p => ?_⟩
  · rw [h,g,and_assoc]
    exact and_congr_right fun _ => and_congr_left fun _ => eq_comm
  rw [add_comm (hit p i)]
  exact d _

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X : Space} {N i j w : ℕ} {u v : X.el → Signal}
variable {I : Type}

set_option maxHeartbeats 4000000 in
lemma Web.links (W : Web N X) (D : Finset I) (p q : I → ℕ) (a b : I → X.el → Signal)
    (hp : ∀ i ∈ D, p i < N) (hq : ∀ i ∈ D, q i < N)
    (ha : ∀ i ∈ D, Local (p i) (a i)) (hb : ∀ i ∈ D, Local (q i) (b i))
    (hc : ∀ i ∈ D, Alphabet (a i) w) :
    ∃ (Z : Web N X) (A : X.el → Prop), Stable A ∧
      (∀ x, Z.Ok x ∧ A x ↔ W.Ok x ∧ ∀ i ∈ D, a i x = b i x) ∧
      ∀ z, Z.cost (inc z) =
        W.cost (inc z) + w * ∑ i ∈ D, (hit z (p i) + hit z (q i)) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨W,fun _ => True,by intro _ _ _ _ _;trivial,by simp,by simp⟩
  | @insert r D hr ih =>
    have m : ∀ i ∈ D, i ∈ insert r D := fun _ => Finset.mem_insert_of_mem
    have e := Finset.mem_insert_self r D
    obtain ⟨Z,A,k,l,g⟩ := ih (fun i h => hp _ (m i h)) (fun i h => hq _ (m i h))
      (fun i h => ha _ (m i h)) (fun i h => hb _ (m i h)) (fun i h => hc _ (m i h))
    obtain ⟨V,B,t,c,s⟩ := Z.link (hp _ e) (hq _ e) (ha _ e) (hb _ e) (hc _ e)
    refine ⟨V,_,t.and k,fun x => ?_,fun z => ?_⟩
    · rw [← and_assoc,c,Finset.forall_mem_insert]
      have := l x
      tauto
    simp only [s,g,Finset.sum_insert hr,mul_add]
    ac_rfl

set_option maxHeartbeats 4000000 in
lemma few_hits {f : I → Dart ℕ} (h : Function.Injective f) (D : Finset I) (p : ℕ) :
    ∑ i ∈ D, hit p (f i).1 ≤ 4 := by
  let T := D.filter fun x => p = (f x).1
  have g : Function.Injective (fun x : ↥T => (f x).2) := by
    intro x y eq
    have a := (Finset.mem_filter.mp x.property).2
    have b := (Finset.mem_filter.mp y.property).2
    exact Subtype.ext (h (Prod.ext (a.symm.trans b) eq))
  have z := Fintype.card_le_of_injective _ g
  rw [Fintype.card_coe,Fintype.card_fin] at z
  unfold hit
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact z

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Fintype V] {s : ℕ}
    (G : Map V) (pos : V → ℕ) (leg : Fin s → Dart V)

def forward := Finset.univ.filter fun d : Dart V => pos d.1 < pos (G.flip d).1
@[simp] lemma forward_iff {d : Dart V} :
    d ∈ forward G pos ↔ pos d.1 < pos (G.flip d).1 := by simp [forward]

set_option maxHeartbeats 4000000 in
lemma incidence (hp : Function.Injective pos) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) (k : ℕ) :
    (∑ d ∈ forward G pos, (hit k (pos d.1) + hit k (pos (G.flip d).1))) +
      (∑ i, hit k (pos (leg i).1)) ≤ 4 := by
  let A := forward G pos
  let B := A.image G.flip
  let D := Finset.univ.image leg
  let f (d : Dart V) := hit k (pos d.1)
  have a (d) (hd : d ∈ A) : pos d.1 < pos (G.flip d).1 := (forward_iff ..).mp hd
  have b (d) (hd : d ∈ B) : pos (G.flip d).1 < pos d.1 := by
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hd
    rw [G.flip_flip]
    exact a x h
  have e : Disjoint A B := Finset.disjoint_left.mpr fun d ha hb => (a d ha).not_ge (b d hb).le
  have z : Disjoint (A ∪ B) D := by
    apply Finset.disjoint_left.mpr
    intro d hd hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hd with h|h
    · simpa [hf] using a _ h
    simpa [hf] using b _ h
  have inj : Function.Injective (onDart pos) := by
    intro x y h
    exact Prod.ext (hp (congrArg Prod.fst h)) (congrArg (fun d : Dart ℕ => d.2) h)
  have bound := few_hits inj (A ∪ B ∪ D) k
  change ∑ d ∈ A ∪ B ∪ D, f d ≤ 4 at bound
  rw [Finset.sum_union z,Finset.sum_union e] at bound
  unfold B D at bound
  rw [Finset.sum_image G.involutive.injective.injOn,Finset.sum_image hi.injOn] at bound
  rw [Finset.sum_add_distrib]
  exact bound

set_option maxHeartbeats 4000000 in
lemma load_bound (hp : Function.Injective pos) (hs : ∀ v, s ≤ pos v) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) (k : ℕ) :
    (∑ d ∈ forward G pos, (hit k (pos d.1) + hit k (pos (G.flip d).1))) +
      (∑ i : Fin s, (hit k (pos (leg i).1) + hit k i.val)) ≤ 4 := by
  rw [Finset.sum_add_distrib (s:=Finset.univ)]
  rcases lt_or_ge k s with h|h
  · have no (v : V) : hit k (pos v) = 0 := ite_eq_right (h.trans_le (hs v)).ne
    have inj : Function.Injective (fun i : Fin s => (i.val,(0:Port))) :=
      fun _ _ e => Fin.ext (congrArg Prod.fst e)
    simpa only [no,zero_add,Finset.sum_const_zero] using few_hits inj Finset.univ k
  have no (i : Fin s) : hit k i.val = 0 := ite_eq_right (i.isLt.trans_le h).ne'
  simpa only [no,Finset.sum_const_zero,add_zero] using incidence G pos leg hp hi hf k

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Fintype V] {s w N : ℕ} {X : Space}
    (G : Map V) (pos : V → ℕ) (leg : Fin s → Dart V)

def loopTest (m : Dart V → Signal) :=
  ∀ d, d ∉ Set.range leg → (G.flip d).1 = d.1 → m d = (m (G.flip d)).swap

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma loop_stable {m : Dart V → X.el → Signal} (l : ∀ d, Local (pos d.1) (m d)) :
    Stable (fun x => loopTest G leg (fun d => m d x)) := by
  intro s x y h k d a b
  beta_reduce
  rw [l d,l (G.flip d),b]
  split
  · exact h _ a b
  exact k _ a b

set_option maxHeartbeats 4000000 in
lemma directed (hp : Function.Injective pos) (hf : ∀ i, G.flip (leg i) = leg i)
    (m : Dart V → Signal) (x : Fin s → Signal) :
    G.Matched leg x m ↔
      ((∀ d ∈ forward G pos, m d = (m (G.flip d)).swap) ∧ (∀ i, m (leg i) = x i))
        ∧ loopTest G leg m := by
  constructor
  · intro a
    have t (d) (hd : d ∉ Set.range leg) : m d = (m (G.flip d)).swap := by
      rw [a.flip d hd,Prod.swap_swap]
    refine ⟨⟨fun d h => t d ?_,a.leg⟩,fun d e _ => t d e⟩
    rintro ⟨i,rfl⟩
    rw [forward_iff,hf] at h
    exact (lt_irrefl _) h
  rintro ⟨⟨k,p⟩,z⟩
  refine ⟨fun d hd => ?_,p⟩
  rcases lt_trichotomy (pos d.1) (pos (G.flip d).1) with u|u|u
  · exact (congrArg Prod.swap (k d ((forward_iff ..).mpr u))).symm
  · exact (congrArg Prod.swap (z d hd (hp u.symm))).symm
  have h := k (G.flip d) (by rw [forward_iff,G.flip_flip];exact u)
  rwa [G.flip_flip] at h

set_option maxHeartbeats 4000000 in
lemma wireframe (hp : Function.Injective pos) (hs : ∀ v, s ≤ pos v) (hn : ∀ v, pos v < N)
    (hi : Function.Injective leg) (hf : ∀ i, G.flip (leg i) = leg i) (hN : s ≤ N)
    (m : Dart V → X.el → Signal) (a : ∀ d, Local (pos d.1) (m d))
    (c : ∀ d, Alphabet (m d) w) (b : Fin s → X.el → Signal) (hb : ∀ i, Local i.val (b i)) :
    ∃ (W : Web N X) (P : X.el → Prop), Stable P ∧
      (∀ x, W.Ok x ∧ P x ↔ G.Matched leg (fun i => b i x) (fun d => m d x)) ∧
      ∀ i, W.cost (inc i) ≤ 4*w := by
  obtain ⟨L,A,t,e,h⟩ := (Web.blank N X).links (forward G pos) (fun d => pos d.1)
    (fun d => pos (G.flip d).1) m (fun d x => (m (G.flip d) x).swap)
    (fun _ _ => hn _) (fun _ _ => hn _) (fun d _ => a d)
    (fun d _ => (a _).post Prod.swap) (fun d _ => c d)
  obtain ⟨W,B,r,v,k⟩ := L.links Finset.univ (fun i => pos (leg i).1)
    (fun i => i.val) (fun i => m (leg i)) b (fun _ _ => hn _) (fun i _ => i.isLt.trans_le hN)
    (fun _ _ => a _) (fun i _ => hb i) (fun _ _ => c _)
  refine ⟨W,_,(r.and t).and (loop_stable G pos leg a),fun x => ?_,fun i => ?_⟩
  · rw [directed G pos leg hp hf,← and_assoc,← and_assoc,v]
    have f := e x
    rw [and_iff_right (Web.blank_ok _)] at f
    simp only [Finset.mem_univ,forall_const]
    tauto
  rw [k,h,Web.blank_cost,zero_add,← mul_add,mul_comm 4]
  exact Nat.mul_le_mul_left _ (load_bound G pos leg hp hs hi hf i)

end SumProductProof.Patch

end
end

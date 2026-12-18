import Mathlib
import Conjectures.Erdos.P617.Part053
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section
variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}
namespace Juniper
open Bloom
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}
open Packet617.Willow
theorem Near.small_case (N : Near G X C 24 1 3 x) (M : Core G 24 X a)
    (l : L ⊆ insert x C) (nl : 19 ≤ L.card)
    (one : ∀ y ∈ L,deg G (X\insert x C) y ≤ 1) : False := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have la : L ⊆ A := l
  have o : ∀ y ∈ L,deg G (X\A) y ≤ 1 := one
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have sq (P) (sp : P ⊆ I) : 2*cnt G P A ≤ 4*P.card+6 := N.dual M (sp.trans si)
  have ha := M.half17 (by decide)
  obtain rfl : a=11 := by have := sq I (Subset.refl _);omega
  let K := marks G (X\A) L
  have q : K ⊆ I := fixed sub M la o si na b.ind
  have u : 8 ≤ K.card := by
    have h : L.card ≤ cnt G L K := by
      rw [← mul_one L.card,← smul_eq_mul,← sum_const,cnt]
      refine sum_le_sum fun y hy => ?_
      have p := M.cap.dominates b.sub b.ind na
        (mem_sdiff.mpr ⟨sub (la hy),fun u => (mem_sdiff.mp (si u)).2 (la hy)⟩)
      obtain ⟨j,hj⟩ := card_pos.mp p
      obtain ⟨ji,e⟩ := mem_filter.mp hj
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨si ji,y,hy,e⟩,e⟩⟩
    rw [symm_cnt] at h
    have v := h.trans (sum_le_sum (s:=K) (fun i _ => show deg G L i ≤ deg G A i from
      card_le_card (filter_subset_filter _ la)))
    change L.card ≤ cnt G K A at v
    have := sq K q
    omega
  obtain ⟨J,jk,nj⟩ := K.exists_subset_card_eq u
  have sj := jk.trans q
  have cap (j) (hj : j ∈ J) : IndepCap G ((X\A).erase j) 10 := forced sub M la o (jk hj)
  have k := card_sdiff_add_card_eq_card sub
  have sz := M.n
  have ny : (X\A).card=241 := by omega
  have paid := cap_sum M (show X\A ⊆ X from sdiff_subset) ny (N.mass_out M)
    si na b.ind sj nj cap
  have low := near_rows M n N.small si na b f sq cover sj nj cap
  have e := row_total (show Base G (X\A) I from ⟨si,b.ind,b.cap.mono sdiff_subset⟩)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,ny] at e
  unfold cnt at paid
  omega


lemma mixed (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A) :
    2*cnt G I A ≤ I.card+I.card^2+2*d := by
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have hr := M.hr
  have g := M.pal.mixed dj (d:=0) (by omega) 1
  linarith only [g,mass_upper Gᶜ I,small]

lemma ten (M : Core G 24 X a) (za : 3*a < 24) (pa : 6 ≤ a)
    (sub : A ⊆ X) (n : A.card=24) (small : mass Gᶜ A ≤ 2*10)
    (mi : ∀ i ∈ X,24+3 ≤ deg G X i+1)
    (inner : 24 ≤ (∑ j ∈ A,tax G X 24 3 j)+2*3+1) : False := by
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have pr := pressure M sub n si na b mi inner cover
  have h : limit 24 3 a+(a+2)*3 ≤ 97 := by
    have : a=6 ∨ a=7 := by omega
    rcases this with rfl|rfl <;> decide
  let R i := (row G (X\A) I i).card + deg G A i
  have tot : 24*a ≤ (∑ i ∈ I,R i)+72 := by
    unfold R
    rw [sum_add_distrib]
    unfold cnt at pr
    omega
  let P := I.filter (fun i => 2 ≤ deg G A i)
  let Q := P.filter (fun i => 3 ≤ deg G A i)
  let U := Q.filter (fun i => 7 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have sq : Q ⊆ P := filter_subset ..
  have su : U ⊆ Q := filter_subset ..
  have low (i) (hi : i ∈ I\P) : deg G A i ≤ 1 := by
    by_contra! u
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have e : (∑ i ∈ I\P,R i) ≤ (I\P).card*24 := by
    apply sum_le_card_nsmul
    intro i hi
    have u := M.cl _ ((row_sub G _ _ _).trans sdiff_subset) (w.row_cl (mem_sdiff.mp hi).1)
    have := low _ hi
    unfold R
    omega
  have reg (i) (hi : i ∈ P) : R i ≤ 12 :=
    row_bound M n small si b f (sp hi) (mem_filter.mp hi).2
  have k := sum_sdiff (f:=R) sp
  have ce := card_sdiff_add_card_eq_card sp
  have lp : 5 ≤ P.card := by
    have l := mixed M n small (sp.trans si)
    have m := cnt_sdiff (G:=G) sp A
    have u := cnt_ub G (I\P) A _ low
    by_contra! z
    have p : P.card^2 ≤ 4*P.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have up : P.card ≤ 6 := by
    have o : (∑ i ∈ P,R i) ≤ P.card*12 := sum_le_card_nsmul _ _ _ reg
    omega
  have lq : 4 ≤ Q.card := by
    have l := mixed M n small ((sq.trans sp).trans si)
    have m := cnt_sdiff (G:=G) sp A
    have j := cnt_sdiff (G:=G) sq A
    have s := card_sdiff_add_card_eq_card sq
    have u := cnt_ub G (I\P) A _ low
    have v := cnt_ub G (P\Q) A 2 fun i hi => by
      by_contra! z
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,z⟩)
    by_contra! z
    have p : Q.card^2 ≤ 3*Q.card := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have pairwise (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) (ne : i ≠ j) :
      deg G A i+deg G A j ≤ 13 := by
    have sub : ({i,j}:Finset V) ⊆ Q := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have l := mixed M n small (((sub.trans sq).trans sp).trans si)
    simp only [cnt,sum_insert (show i ∉ ({j}:Finset V) by simp [ne]),
      sum_singleton,card_pair ne] at l
    omega
  have lu : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have l := pairwise i (su hi) j (su hj) ne
    have g := (mem_filter.mp hi).2
    have h := (mem_filter.mp hj).2
    omega
  have mx (i : V) (hi : i ∈ Q) : deg G A i ≤ 10 := by
    have c := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (Q.erase i).card by omega)
    have t := pairwise j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
    have := (mem_filter.mp (mem_erase.mp hj).2).2
    omega
  have e₁ : (∑ i ∈ U,R i) ≤ U.card*11 := by
    apply sum_le_card_nsmul
    intro i hi
    have v := mx i (su hi)
    have p := (mem_filter.mp hi).2
    have c := Bloom.charge M n small si b f (sp (sq (su hi)))
    unfold R
    interval_cases deg G A i <;> omega
  have e₂ : (∑ i ∈ Q\U,R i) ≤ (Q\U).card*8 := by
    apply sum_le_card_nsmul
    intro i hi
    obtain ⟨iq,ni⟩ := mem_sdiff.mp hi
    have p := (mem_filter.mp iq).2
    have z : deg G A i < 7 := by
      by_contra! t
      exact ni (mem_filter.mpr ⟨iq,t⟩)
    have c := Bloom.charge M n small si b f (sp (sq iq))
    unfold R
    interval_cases deg G A i <;> omega
  have e₃ : (∑ i ∈ P\Q,R i) ≤ (P\Q).card*12 :=
    sum_le_card_nsmul _ _ _ (fun _ hi => reg _ (mem_sdiff.mp hi).1)
  have z₁ := sum_sdiff (f:=R) su
  have z₂ := sum_sdiff (f:=R) sq
  have z₃ := card_sdiff_add_card_eq_card su
  have z₄ := card_sdiff_add_card_eq_card sq
  omega

end Juniper

end
end Local617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Palm
variable {C L J P R : Finset V} {Z m n K u v p q h E : ℕ}

lemma gram {T : Type} [DecidableEq T] {U : Finset T} {l : V → Finset T} (w : V → ℕ)
    (sub : ∀ i ∈ X,l i ⊆ U)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → (l i ∩ l j).card ≤ 1) :
    (∑ i ∈ X,(l i).card*w i)^2 ≤
    U.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,((l i).card-1)*(w i)^2)) := by
  let f (i : V) (c : T) := if c ∈ l i then w i else 0
  have h (i : V) (hi : i ∈ X) : ∑ c ∈ U,f i c=(l i).card*w i := by
    unfold f
    rw [← sum_filter,show U.filter (fun c => c ∈ l i)=l i from filter_mem_eq_inter.trans
      (inter_eq_right.mpr (sub i hi)),sum_const,smul_eq_mul]
  have e (i : V) (hi : i ∈ X) (j : V) :
      (∑ c ∈ U,f i c*f j c)=(l i ∩ l j).card*(w i*w j) := by
    have a : l i ∩ l j ⊆ U := inter_subset_left.trans (sub i hi)
    calc
      _ = ∑ c ∈ U,if c ∈ l i ∩ l j then w i*w j else 0 := by
        apply sum_congr rfl
        intro c _
        simp only [f,mem_inter]
        split_ifs <;> simp_all only [mul_zero,zero_mul] <;> tauto
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr a,sum_const,smul_eq_mul]
  have upper (i : V) (hi : i ∈ X) :
      (∑ j ∈ X,∑ c ∈ U,f i c*f j c) ≤ (∑ j ∈ X,w i*w j)+((l i).card-1)*(w i)^2 := by
    rw [← add_sum_erase X _ hi,← add_sum_erase X (fun j => w i*w j) hi,
      e i hi,inter_self,add_right_comm (w i*w i),pow_two]
    apply Nat.add_le_add
    · rw [← one_add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply sum_le_sum
    intro j hj
    rw [e i hi]
    exact mul_le_of_le_one_left (Nat.zero_le _) (sep _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  rw [← sum_congr rfl h,sum_comm]
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  apply Nat.mul_le_mul_left
  simp only [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  simpa only [pow_two,mul_comm] using upper i hi

lemma bound (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (dj : Disjoint C X) (w : V → ℕ) :
    (∑ i ∈ X,deg G C i*w i)^2 ≤
    C.card*((∑ i ∈ X,w i)^2+(∑ i ∈ X,(deg G C i-1)*(w i)^2)) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega

  have hh (i : V) : ∃ L ⊆ W i,i ∈ X → L.card=deg G C i := by
    by_cases hi : i ∈ X
    · obtain ⟨L,h,e⟩ := (W i).exists_subset_card_eq (ext i (disjoint_right.mp dj hi))
      exact ⟨L,h,fun _ => e⟩
    exact ⟨∅,empty_subset _,fun h => (hi h).elim⟩
  choose l sub eq using hh
  have u := gram (X:=X) (U:=A) (l:=l) w (fun i _ => (sub i).trans (filter_subset ..)) (by
    intro i hi j hj ne
    apply card_le_one.mpr
    intro y hy z hz
    have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
    exact unique i j _ _ (g _ (sub i (mem_inter.mp hy).1) (sub j (mem_inter.mp hy).2))
      (g _ (sub i (mem_inter.mp hz).1) (sub j (mem_inter.mp hz).2)))
  rw [size,sum_congr rfl (fun i hi => congrArg (· * w i) (eq i hi)),
    sum_congr rfl (fun i hi => congrArg (fun m => (m-1)*(w i)^2) (eq i hi))] at u
  exact u

/-- A multiplicity profile for the already counted vertices. -/
structure Stats where
  v : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  H : ℕ
  T : ℕ

def weight (t : ℕ) := 420*(t-4)/(t-1)
def big (t : ℕ) := if 6 ≤ t then t else 0

def record (P : Finset V) (t : V → ℕ) : Stats :=
  ⟨∑ i ∈ P,t i,∑ i ∈ P,t i*weight (t i),∑ i ∈ P,weight (t i),
    ∑ i ∈ P,(t i-1)*weight (t i)^2,∑ i ∈ P,(t i)^2,∑ i ∈ P,big (t i),P.sup t⟩

def Stats.plus (x : Stats) (t : ℕ) : Stats :=
  ⟨t+x.v,t*weight t+x.a,weight t+x.b,(t-1)*weight t^2+x.c,
    t^2+x.w,big t+x.H,max t x.T⟩

lemma record_insert (t : V → ℕ) (hi : i ∉ P) :
    record (insert i P) t=(record P t).plus (t i) := by
  simp only [record,Stats.plus,sum_insert hi,sup_insert]

abbrev special (b n s : ℕ) : Prop := n=b ∧ n=23 ∧ s=21


def finish (n s : ℕ) (x : Stats) :=
  let r := 4*n-x.v
  decide ((r % 4 ≠ 0 ∧ x.w+4*r < n*s+3) ∨ x.H<n ∨
    (x.T≤7 ∧ x.H≤25 ∧ r≤2 ∧ x.H<n+2*r) ∨ (x.T≤6 ∧ 0 < r ∧ r≤2))

def test (b n s : ℕ) : ℕ → ℕ → Stats → Bool
  | 0,_,_ => false
  | d+1,h,x =>
    if n*s+h*x.v>x.w+h*(4*n) ∨ b*(x.b^2+x.c)<x.a^2 ∨
      (special b n s ∧ 4*n<x.v) then true
    else if h≤4 then decide (special b n s) && finish n s x
    else if 4*n≤x.v ∧ ¬special b n s then false
    else test b n s d (h-1) x && test b n s d h (x.plus h)

def verified (b n s T : ℕ) := test b n s 30 T ⟨0,0,0,0,0,0,0⟩



variable {t : V → ℕ} {F : V → Finset V}

structure Survey (R L : Finset V) (F : V → Finset V) (t : V → ℕ) (b n s : ℕ) : Prop where
  card : L.card=n
  sub : ∀ j ∈ L,F j ⊆ R
  size : ∀ j ∈ L,(F j).card=4
  floor : ∀ j ∈ L,s ≤ ∑ i ∈ F j,t i
  flow : ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) ≤ ∑ i ∈ R,t i*f (t i)
  exact : special b n s → ∀ f : ℕ → ℕ, (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,t i*f (t i)
  gram : ∀ P ⊆ R,(record P t).a^2 ≤ b*((record P t).b^2+(record P t).c)

namespace Survey

variable (D : Survey R L F t b n s)
include D

lemma cut (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h) :
    n*s+h*(record P t).v ≤ (record P t).w+h*(4*n) := by
  let f (u : ℕ) := u-h
  have row (j : V) (hj : j ∈ L) : s ≤ (∑ i ∈ F j,f (t i))+4*h := by
    refine (D.floor _ hj).trans ?_
    rw [← D.size _ hj,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold f; omega)
  have z : (∑ i ∈ R\P,t i*f (t i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [show f (t i)=0 from Nat.sub_eq_zero_of_le (le _ hi),mul_zero]
  have u := D.flow f
  rw [← sum_sdiff sp,z,zero_add] at u
  have a := sum_le_sum row
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,D.card] at a
  have g : (∑ i ∈ P,t i*f (t i))+h*(∑ i ∈ P,t i) = ∑ i ∈ P,(t i)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mul_comm h,← mul_add,Nat.sub_add_cancel (ge _ hi),pow_two]
  dsimp only [record]
  linarith only [u,a,g]

lemma amount (k : special b n s) (sp : P ⊆ R) :
    (∑ i ∈ R\P,t i)+(record P t).v=4*n := by
  have h := D.exact k (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at h
  rw [sum_congr rfl (fun j hj => D.size j hj),sum_const,smul_eq_mul,D.card] at h
  dsimp only [record]
  rw [sum_sdiff sp,← h,mul_comm]


def high (v : ℕ) := if 6 ≤ v then 1 else 0
def low (v : ℕ) := if v ≤ 2 then 1 else 0

lemma ample (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4) :
    n ≤ (record P t).H := by
  have s0 := k.2.2
  have row (j) (hj : j ∈ L) : 1 ≤ ∑ i ∈ F j,high (t i) := by
    by_contra! v
    have z : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from ite_eq_left h] at q
      omega
    have := D.floor _ hj
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_const,smul_eq_mul,D.card,mul_one,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp,u,zero_add] at x
  dsimp only [record]
  simpa only [high,big,mul_ite,mul_zero,mul_one] using x

lemma limit (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (small : 4*n-(record P t).v ≤ 2) :
    (record P t).T≤7 ∧ (record P t).H≤25 → n+2*(4*n-(record P t).v) ≤ (record P t).H := by
  rintro ⟨m,z⟩
  have s0 := k.2.2
  have p (i : V) (hi : i ∈ P) : t i ≤ 7 := (le_sup hi).trans m
  have l := D.ample k sp le
  have f : 4 ≤ ∑ i ∈ P,high (t i) := by
    have u : (∑ i ∈ P,big (t i)) ≤ 7*∑ i ∈ P,high (t i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := p i hi
      unfold big high
      split <;> omega
    change (record P t).H ≤ _ at u
    have := k.2.1
    omega
  have w : (∑ i ∈ R,(t i-6)) ≤ 1 := by
    have u : (∑ i ∈ R\P,(t i-6)) = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (by have := le i hi; omega)
    have c : 6*(∑ i ∈ P,high (t i))+(∑ i ∈ P,(t i-6))=(record P t).H := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold big high
      split <;> omega
    rw [← sum_sdiff sp,u,zero_add]
    omega
  have row (j) (hj : j ∈ L) : 1+2*(∑ i ∈ F j,low (t i)) ≤ ∑ i ∈ F j,high (t i) := by
    have u (i : V) (_ : i ∈ F j) : t i+3*low (t i) ≤ 5+high (t i)+(t i-6) := by
      unfold high low
      split_ifs <;> omega
    have y := sum_le_sum u
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
      D.size _ hj] at y
    have q := (sum_le_sum_of_subset (f:=fun i => t i-6) (D.sub _ hj)).trans w
    have h := D.floor _ hj
    by_cases v : 0 < (∑ i ∈ F j,high (t i))
    · omega
    have e : (∑ i ∈ F j,t i) ≤ (F j).card*5 := by
      apply sum_le_card_nsmul
      intro i hi
      have q := single_le_sum (f:=fun i => high (t i)) (fun _ _ => Nat.zero_le _) hi
      by_contra! h
      rw [show high (t i)=1 from ite_eq_left h] at q
      omega
    have := D.size _ hj
    omega
  have x := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,D.card,mul_one,← mul_sum,D.exact k low,D.exact k high] at x
  have u : (∑ i ∈ R\P,t i*high (t i)) = 0 :=
    sum_eq_zero fun i hi => by have := le i hi; simp [high,show ¬6 ≤ t i by omega]
  rw [← sum_sdiff sp (f:=fun i => t i*high (t i)),u,zero_add] at x
  have a := D.amount k sp
  have h : 4*n-(record P t).v ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    rw [show 4*n-(record P t).v = ∑ i ∈ R\P,t i by omega]
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,ite_eq_left (show t i ≤ 2 by omega),mul_one,le_refl]
  dsimp only [record] at h ⊢
  simpa only [high,big,mul_ite,mul_zero,mul_one] using
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) n) x)


lemma low_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (record P t).T ≤ 6) (small : 4*n-(record P t).v ≤ 2) :
    4*n-(record P t).v = 0 := by
  have p (i : V) (hi : i ∈ R) : t i ≤ 6 := by
    by_cases v : i ∈ P
    · exact (le_sup v).trans m
    exact (le _ (mem_sdiff.mpr ⟨hi,v⟩)).trans (by decide)
  have row (j) (hj : j ∈ L) : (∑ i ∈ F j,low (t i))=0 := by
    have g : (∑ i ∈ F j,(t i+4*low (t i))) ≤ (F j).card*6 := by
      apply sum_le_card_nsmul
      intro i hi
      have := p _ (D.sub _ hj hi)
      unfold low
      split <;> omega
    rw [sum_add_distrib,← mul_sum,D.size _ hj] at g
    have a := k.2.2
    have := D.floor _ hj
    omega
  have z : (∑ i ∈ R,t i*low (t i))=0 := (D.exact k low).symm.trans (sum_eq_zero row)
  have a := D.amount k sp
  have h : (∑ i ∈ R\P,t i) ≤ ∑ i ∈ R,t i*low (t i) := by
    apply le_trans _ (sum_le_sum_of_subset (show R\P ⊆ R from sdiff_subset))
    apply sum_le_sum
    intro i hi
    have g := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) hi
    simp only [low,ite_eq_left (show t i ≤ 2 by omega),mul_one,le_refl]
  omega

lemma rem_bound (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (m : (4*n-(record P t).v) % 4 ≠ 0) :
    n*s+3 ≤ (record P t).w+4*(4*n-(record P t).v) := by
  have a := D.amount k sp
  have e : (∑ i ∈ R\P,t i) = 4*n-(record P t).v := by omega
  have f : ∃ i ∈ R\P,0<t i ∧ t i<4 := by
    by_contra! none
    have p : 4 ∣ ∑ i ∈ R\P,t i :=
      dvd_sum fun i hi => by
        have u := le i hi
        by_cases g : 0 < t i
        · exact (le_antisymm u (none i hi g)).symm.dvd
        rw [show t i=0 by omega];exact dvd_zero _
    rw [e] at p
    omega
  obtain ⟨i,hi,l,r⟩ := f
  have bound (j : V) (hj : j ∈ R\P) : (t j)^2 ≤ 4*t j := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (le _ hj)
  have z := sum_le_sum (s:=(R\P).erase i) fun j hj => bound _ (mem_of_mem_erase hj)
  have v : (t i)^2+3 ≤ 4*t i := by interval_cases t i <;> decide
  have u : (∑ j ∈ R\P,(t j)^2)+3 ≤ 4*(4*n-(record P t).v) := by
    rw [← e,mul_sum,← add_sum_erase _ (fun j => (t j)^2) hi,
      ← add_sum_erase _ (fun j => 4*t j) hi]
    omega
  have h := sum_le_sum D.floor
  rw [sum_const,smul_eq_mul,D.card,D.exact k (fun z => z)] at h
  simp only [← pow_two] at h
  rw [← sum_sdiff sp] at h
  dsimp only [record] at u ⊢
  omega

lemma terminal (k : special b n s) (sp : P ⊆ R) (le : ∀ i ∈ R\P,t i ≤ 4)
    (f : finish n s (record P t)) : False := by
  unfold finish at f
  rcases of_decide_eq_true f with ⟨m,z⟩|z|⟨m,h,u,z⟩|⟨m,h,z⟩
  · exact z.not_ge (D.rem_bound k sp le m)
  · exact z.not_ge (D.ample k sp le)
  · exact z.not_ge (D.limit k sp le u ⟨m,h⟩)
  exact h.ne' (D.low_bound k sp le m z)


lemma check (sp : P ⊆ R) (ge : ∀ i ∈ P,h ≤ t i) (le : ∀ i ∈ R\P,t i ≤ h)
    (ok : test b n s d h (record P t)) : False := by
  induction d generalizing h P with
  | zero => simp [test] at ok
  | succ d ih =>
    rw [test] at ok
    split at ok
    · rename_i f
      rcases f with a|a|⟨k,a⟩
      · exact a.not_ge (D.cut sp ge le)
      · exact a.not_ge (D.gram _ sp)
      have := D.amount k sp
      omega
    split at ok
    · rename_i l
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact D.terminal ok.1 sp (fun i hi => (le _ hi).trans l) ok.2
    split at ok
    · contradiction
    rw [Bool.and_eq_true] at ok
    by_cases u : ∃ i ∈ R\P,t i=h
    · obtain ⟨i,hi,rfl⟩ := u
      obtain ⟨ir,ni⟩ := mem_sdiff.mp hi
      have z := ok.2
      rw [← record_insert t ni] at z
      apply ih (insert_subset_iff.mpr ⟨ir,sp⟩) _ _ z
      · intro j hj
        rcases mem_insert.mp hj with rfl|v
        · exact le_rfl
        exact ge _ v
      intro j hj
      exact le _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun v =>
        (mem_sdiff.mp hj).2 (mem_insert_of_mem v)⟩)
    exact ih sp (fun i hi => by have := ge i hi; omega) (fun i hi => by
      have := le i hi
      have v : t i ≠ h := fun e => u ⟨i,hi,e⟩
      omega) ok.1

theorem reject (le : ∀ i ∈ R,t i ≤ h) (ok : verified b n s h) : False := by
  refine D.check (P:=∅) (d:=30) (empty_subset _) (h:=h) (by simp)
    (fun i hi => le i (mem_sdiff.mp hi).1) ?_
  simpa [verified,record] using ok

end Survey

theorem exclude (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (sz : C.card+1=r) (lc : L ⊆ C) (nl : L.card=n)
    (size : ∀ j ∈ L,(block G X j\C).card=4)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ceil : ∀ i ∈ X\C,deg G C i ≤ h) (ok : verified C.card n s h) : False := by
  let R := X\C
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  let F j := block G X j\C
  let t i := deg G C i
  have flow (f : ℕ → ℕ) :
      (∑ j ∈ L,∑ i ∈ F j,f (t i)) = ∑ i ∈ R,deg G L i*f (t i) := by
    unfold F
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_congr rfl
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)]
  suffices Survey R L F t C.card n s from this.reject ceil ok
  refine ⟨nl,fun j hj => by unfold F; rw [equal j hj]; exact filter_subset ..,size,floor,?_,?_,?_⟩
  · intro f
    rw [flow]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ lc))
  · intro k f
    have e := eq_of_subset_of_card_le lc (nl.trans k.1).symm.le
    rw [flow,e]
  intro P sp
  exact bound pal cl sz (disjoint_sdiff_self_right.mono_right sp) (fun i => weight (t i))

end Palm

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}

theorem first_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  intro wc
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_,x,mem_filter.mpr ⟨v,by linarith⟩,ny,wc⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma first_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I ∧
      ∃ j ∈ C,(block N X j).card=r+Z ∧ Local N X (block N X j) r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact first_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact first_cluster P za ok hi j l


end Willow


namespace Larch
open Local617 Quartz Gem Cedar Maple
variable {N : SimpleGraph V} {Z H I m n T d S p q u : ℕ} {pay : Gate} {i j : V}

def low (N : SimpleGraph V) (X C : Finset V) (r Z : ℕ) :=
  C.filter fun j => (block N X j).card=r+Z

structure Scene (N : SimpleGraph V) (X C : Finset V) (i : V) (r Z H a I S d E : ℕ) (δ : ℝ)
    (pay : Gate) : Prop where
  P : Pivot N X r Z H a δ pay
  A : Cluster N X C r Z
  large : 17 ≤ r
  za : Z*a < r
  pa : Z+3 ≤ a
  peak : i ∈ X\C
  di : Gem.holes N C i=d
  tax : E=∑ j ∈ C,Willow.tax N X r Z j
  budget : ∃ j ∈ low N X C r Z,Willow.Local N X (block N X j) r Z I
  floor : ∀ j ∈ low N X C r Z,S ≤ cnt N (block N X j\C) C

def Support (r Z H I S d E : ℕ) (pay : Gate) : Prop :=
  ∃ (V : Type) (N : SimpleGraph V) (X C : Finset V) (i : V) (a : ℕ) (δ : ℝ),
    Scene N X C i r Z H a I S d E δ pay

variable {E : ℕ}
theorem gather (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I)
    (budget : ∃ j ∈ C,(block N X j).card=r+Z ∧ Willow.Local N X (block N X j) r Z I)
    (large : 17 ≤ r) (za : Z*a < r) (pa : Z+3 ≤ a) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Support r Z H I S d E pay ∧
      Economy r Z I H S T d E ∧ (∃ j ∈ X,block N X j=Y) := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
    intro j hj
    let D := Pool.holes (fromGraph N) C j
    have dc : D ⊆ C := filter_subset ..
    by_cases f : ∀ k ∈ D,(1:ℝ) ≤ excess N X r Z k
    · left
      change (D.card:ℝ) ≤ _
      have u : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,excess N X r Z k := sum_le_sum f
      simp only [sum_const,nsmul_eq_mul,mul_one] at u
      exact u.trans (sum_le_sum_of_subset_of_nonneg dc fun k hk _ => excess_nn P.mi k (A.sub hk))
    push Not at f
    obtain ⟨k,hk,w⟩ := f
    have kc := dc hk
    have u : (block N X k).card=r+Z := by
      rw [block_card]
      have lo := P.mi k (A.sub kc)
      unfold excess at w
      have d : deg N X k+1 < 1+(r+Z) := by exact_mod_cast (sub_lt_iff_lt_add.mp w)
      omega
    have no : j ∉ block N X k := by
      rw [← fromGraph_row N (A.sub kc)]
      exact fun h => (mem_filter.mp hk).2 ((fromGraph N).sym (mem_filter.mp h).2)
    have up := added P (orbit P A kc u) no
    have t := top k (mem_filter.mpr ⟨kc,u⟩)
    right
    omega

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,?_,⟨
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩,⟨i,A.sub ic,rfl⟩⟩
  · obtain ⟨j,hj,y,w⟩ := budget
    refine ⟨V,N,X,C,x,a,δ,P,A,large,za,pa,
      mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩,rfl,rfl,
      ⟨j,mem_filter.mpr ⟨hj,y⟩,w⟩,?_⟩
    intro k hk
    have v := top k hk
    have := orbit_sum (orbit P A (mem_filter.mp hk).1 (mem_filter.mp hk).2)
    omega
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega



namespace Scene
variable (B : Scene N X C i r Z H a I S d E δ pay)
include B

lemma pairwise : ∀ i ∈ C,∀ j ∈ C,i ≠ j → N.Adj i j :=
  fun i hi j hj ne => (B.A.cl i hi j hj).resolve_left ne

lemma count : r-1-E ≤ (low N X C r Z).card := by
  let L := low N X C r Z
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    rw [B.tax]
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := B.P.mi _ (B.A.sub c)
    unfold Willow.tax
    omega
  have := card_sdiff_add_card_eq_card lc
  have := B.A.size
  change _ ≤ L.card
  omega

lemma edge (hj : j ∉ C) : deg N C j+Gem.holes N C j=r-1 := by
  rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,deg_compl N hj]
  have := B.A.size
  omega

lemma strong (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j))
    (k : V) (hk : k ∈ low N X C r Z) : j ∈ block N X k\C := by
  refine mem_sdiff.mpr ⟨?_,hj⟩
  by_contra ne
  have O := orbit B.P B.A (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have u := added B.P O ne
  have s := B.floor _ hk
  have v := orbit_sum O
  have t := B.edge hj
  linarith only [t,u,s,v,large]

lemma many (hj : j ∉ C) (large : 2*(r-1)+(Z+1)*(Z+2)<2*(S+deg N C j)) :
    r-1-E ≤ deg N C j := by
  have t : low N X C r Z ⊆ C.filter (N.Adj j) := by
    intro k hk
    have h := (mem_filter.mp hk).1
    have e := (mem_sdiff.mp (B.strong hj large _ hk)).1
    refine mem_filter.mpr ⟨h,?_⟩
    rcases mem_insert.mp e with rfl|w
    · contradiction
    exact (mem_filter.mp w).2.symm
  exact B.count.trans (card_le_card t)

lemma near (p : 1 ≤ d) (u : d ≤ E) : Juniper.Near N X C r Z d i :=
  ⟨B.A.sub,B.pairwise,B.A.size,B.peak,
    (Pool.card_holes _ _ _).symm.trans B.di,p,B.P.mi,u.trans_eq B.tax⟩

end Scene

theorem Support.banned (b : Support r Z H I S d E pay) (p0 : 1 ≤ d) (u0 : d ≤ E)
    {v : ℕ} (ok : Juniper.ban r Z d p q u v) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  exact (B.near p0 u0).banned B.P.core B.za (B.P.core.half17 B.large) B.pa ok

theorem Support.ten (b : Support 24 3 H I S 10 E pay) (u0 : 10 ≤ E) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) u0
  obtain ⟨h,l⟩ := mem_sdiff.mp q.out
  exact Juniper.ten B.P.core B.za B.pa (insert_subset_iff.mpr ⟨h,q.sub⟩)
    ((card_insert_of_notMem l).trans q.n) q.small q.mi (q.inner B.P.core)

theorem Support.three (b : Support 24 1 H I S 3 E pay)
    (s : 21 ≤ S) (l : 3 ≤ E) (u : E ≤ 4) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  have q := B.near (by decide) l
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have n := B.A.size
  have large : 2*(24-1)+(1+1)*(1+2)<2*(S+deg N C i) := by omega
  refine q.small_case B.P.core (L:=low N X C 24 1)
    (fun _ hj => mem_insert_of_mem (mem_filter.mp hj).1)
    (by have := B.count; omega) ?_
  intro y hy
  have O := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have a := B.strong hi large _ hy
  have c := card_erase_add_one a
  have g := O.count
  refine le_trans (card_le_card (show (X\insert i C).filter (N.Adj y) ⊆
      (block N X y\C).erase i from ?_)) (by omega)
  intro j hj
  obtain ⟨k,e⟩ := mem_filter.mp hj
  obtain ⟨v,w⟩ := mem_sdiff.mp k
  simp only [mem_insert,not_or] at w
  exact mem_erase.mpr ⟨w.1,mem_sdiff.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨v,e⟩),w.2⟩⟩

lemma toll (B : Scene N X C i 24 3 8 a I S d E δ pay)
    (O : Orbit N X C Y F 24 3 8) (hj : j ∈ F) (u : E ≤ 15) :
    (deg N C j:ℝ) ≤ 6+excess N X 24 3 j := by
  let L := Pool.holes (fromGraph N) C j
  have sub : L ⊆ C := filter_subset ..
  have l : 8 ≤ L.card := O.small _ hj
  have m : ∃ y ∈ L,Willow.tax N X 24 3 y ≤ 1 := by
    by_contra! z
    have v : L.card*2 ≤ E := by
      apply le_trans _ ((sum_le_sum_of_subset (f:=Willow.tax N X 24 3) sub).trans B.tax.symm.le)
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun y hy => z _ hy
    omega
  obtain ⟨y,hy,k⟩ := m
  have p := Quartz.pair (Z:=3) B.P.core B.A.sub (O.sub (O.sf hj))
    (B.A.sub (sub hy)) (disjoint_left.mp O.sides hj) (mem_filter.mp hy).2 (B.A.cl y (sub hy))
  have a := B.edge (disjoint_left.mp O.sides hj)
  have e : excess N X 24 3 y ≤ 1 := by
    have v : deg N X y+1 ≤ 1+(24+3) := by unfold Willow.tax at k; omega
    unfold excess
    rw [sub_le_iff_le_add]
    exact_mod_cast v
  have v := B.A.size
  norm_num at a
  rify at v a
  unfold Gem.holes at a
  norm_num at p
  linarith only [a,v,p,e]


theorem Support.rich (b : Support 24 3 8 20 S d E pay)
    (s : 28 ≤ S) (l : 11 ≤ d) (u : d ≤ 13) (e : E ≤ 15) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨y,hy,w⟩ := B.budget
  let Y := block N X y
  let F := Y\C
  have O : Orbit N X C Y F 24 3 8 := orbit B.P B.A (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hi := (mem_sdiff.mp B.peak).2
  have x := B.edge hi
  rw [B.di] at x
  have v : i ∈ F := B.strong hi (by omega) _ hy
  have g : S ≤ cnt N F C := B.floor _ hy
  have k := O.count
  have c := card_erase_add_one v
  have h : ∃ j ∈ F.erase i,6 ≤ deg N C j := by
    by_contra! p
    have q := cnt_ub N (F.erase i) C 5 (fun j hj => by have := p j hj; omega)
    have := cnt_erase N C v
    omega
  obtain ⟨j,hj,p⟩ := h
  have jf := (mem_erase.mp hj).2
  have t := B.many (disjoint_left.mp O.sides jf) (by omega)
  let f := excess N X 24 3
  have a : (E:ℝ)=∑ j ∈ C,f j := by rw [B.tax]; exact tax_eq B.P B.A
  have r : (E:ℝ)+f i+f j<20 := by
    have tw : (∑ j ∈ Y,f j)<20 := by
      have := w.resolve_left (by decide)
      norm_num at this
      exact this
    rw [O.add,← a,← add_sum_erase F _ v] at tw
    have q := single_le_sum (f:=f) (s:=F.erase i)
      (fun z hz => excess_nn B.P.mi z (O.sub (O.sf (mem_of_mem_erase hz)))) hj
    linarith only [tw,q]
  have z : 33 ≤ (E:ℝ)+deg N C i+deg N C j := by exact_mod_cast (show 33 ≤ E+deg N C i+deg N C j by omega)
  unfold f at r
  linarith only [r,z,toll B O v e,toll B O jf e]


def test (b n s h p q u : ℕ) : Bool :=
  (List.range (b+1)).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  (List.range (b+1)).all (fun t => decide (t ≤ h ∨ b+10 < s+t ∨
      u*(b-t)*(b-t-1)+min n t*(p*t-q)<n*(p*s-q*4))) &&
  Palm.verified b n s h

lemma Support.trim {s h : ℕ} (b : Support r 3 H I S d E pay)
    (s₀ : s ≤ S) (e : E < H) (n₀ : n=r-1-E)
    (ok : test (r-1) n s h p q u) : False := by
  obtain ⟨_,N,X,C,i,a,δ,B⟩ := b
  obtain ⟨R,rl,rr⟩ := (low N X C r 3).exists_subset_card_eq (n₀.trans_le B.count)
  have lc : R ⊆ C := rl.trans (filter_subset ..)
  have c := B.A.size
  have eq : r-1=C.card := by omega
  rw [eq,test,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at ok
  have sz (k) (hk : k ∈ R) : (block N X k\C).card=4 :=
    (orbit B.P B.A (mem_filter.mp (rl hk)).1 (mem_filter.mp (rl hk)).2).count
  have floor (k) (hk : k ∈ R) : s ≤ cnt N (block N X k\C) C :=
    s₀.trans (B.floor k (rl hk))
  refine Palm.exclude B.P.core.pal B.pairwise c lc rr sz floor ?_ ok.2
  intro j hj
  have t : deg N C j ≤ C.card := card_filter_le ..
  have v := of_decide_eq_true (ok.1.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le t)))
  rcases v with y|y|y
  · exact y
  · obtain ⟨a,q⟩ := mem_sdiff.mp hj
    have w := B.many q (by omega)
    have sub := insert_subset_iff.mpr ⟨a,B.A.sub⟩
    have g := B.P.few _ sub ((card_insert_of_notMem q).trans c)
    rw [mass_insert _ q] at g
    have cl : mass Nᶜ C = 0 := indep_mass ((SimpleGraph.isIndepSet_compl N).mpr B.pairwise)
    have f := deg_compl N q
    omega
  have f := Birch.affine B.P.core.pal B.pairwise c lc hj sz floor (p:=p) (q:=q) (u:=u)
    (fun t ht => of_decide_eq_true (ok.1.1 _ (List.mem_range.mpr (Nat.lt_succ_of_le ht))))
  rw [rr] at f
  exact (y.not_ge f).elim


def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Support r Z H I S d E pay →
      Offer r Z H S d E pay ∨ r=25 ∧ Z=1 ∧ H=3 ∧ S ≤ 23 ∧ d=3 ∧ E=3)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (rescue : r=25 → Z=1 → ∀ {C Y F : Finset V} {i : V}, Pivot N X r Z 3 a δ pay →
      Orbit N X C Y F r Z 3 → (∃ j ∈ X,block N X j=Y) → i ∈ F →
      Gem.holes N C i=3 → 3=∑ j ∈ C,excess N X r Z j → cnt N F C ≤ 23 → False)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h,l,wc⟩ := Willow.first_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,y,e,cx⟩ := gather P h l wc hr za pa
  rcases c with c|c
  · exact c P o s
  rcases c S T d E e y with f|⟨rf,zf,hf,sf,df,ef⟩
  · exact f P o.toOrbit s hi di lo b t
  subst H E
  norm_num at b
  exact rescue rf zf P o.toOrbit cx hi (di.trans df) b (by omega)


open Ash (best lone)

lemma plan26 (p : 1 ≤ Z) (q : Z*(Z+3) < 26) : Plan 26 Z (Tundra.gate 26 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test26z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=24) (by omega) (by omega) (by omega) ⟨0x132e8,0x6f9c,0xef9,503,0x136513,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 15
      · have red := crop (m:=24) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=3) (m:=2) (l:=20) (by omega) (by omega) (by omega) ⟨0x12962,0x64ae,0x181f8,0x1c821a,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0x10a97,0x64ae,0x1632d,0x3a685c,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13112,0x50b6,0x174da,0x1525bf,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13123,0x435a,0x16701,0x151529,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1312f,0x39c9,0x15d19,0x150951,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test26z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · left; exact afford (e:=0) (L:=10) (M:=47) (by omega) (by omega) (by omega) ⟨0x12e08,0x7530,0xd7b,464,0x190ae6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=25) (n:=19) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=4) (l:=18) (by omega) (by omega) (by omega) ⟨0x12a5c,0x50b6,0x2f4c4,0x1c7a45,by decide +kernel⟩
      left; exact spear (e:=7) (by omega) ⟨0x11776,0x50b6,0x2e1de,0x2e4f57,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=25) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x12a6e,0x435a,0x2e6ec,0x1c6a13,by decide +kernel⟩
      left; exact spear (e:=10) (by omega) ⟨0x10e77,0x435a,0x2caf5,0x36e333,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=25) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=0) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x12a7a,0x39c9,0x2dd04,0x1c5e99,by decide +kernel⟩
      left; exact spear (e:=12) (by omega) ⟨0x10919,0x411b,0x28fb7,0x3c0882,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x12ca4,0xec10,0x38d1,0x2fb0,0x1e516,0x1b1e65,⟨0x9a90,0x69a,0x212b,756,0x2592,192⟩,by decide +kernel⟩
      left; exact spear (e:=17) (by omega) ⟨0xfe92,0x4e20,0x1e8f2,0x4630f3,by decide +kernel⟩
    · left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12ced,0xd913,0x33d3,0x2a5a,0x1aa6d,0x1ada36,⟨0xad8d,0x5ed,0x25e0,778,0x279e,202⟩,by decide +kernel⟩
    · left; exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x13021,0xcc9c,0x2eb2,0x2637,0x174a8,0x1a399d,⟨0xba04,0x5cd,0x27cd,783,0x28fa,224⟩,by decide +kernel⟩
  · refine ⟨6,70,Or.inr (by decide +kernel),Reed.test26z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x523d,0x1068,146,0x20a48e,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 5
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 10
      · have red := crop (m:=27) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=7) (m:=9) (by omega) (by omega) ⟨0x11ffc,0xda63,0x3cb4,0x2f22,0x2f7d5,0x344747,⟨0xac3d,0x7d5,0x29f0,911,0x34df,172⟩,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · have red := crop (m:=29) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=11) (by omega) (by omega) ⟨0x115fa,0xcefc,0x3f80,0x2ebc,0x2e058,0x3d6d8e,⟨0xb7a4,0x669,0x3126,880,0x3732,167⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=13) (by omega) (by omega) ⟨0x10be4,0xc525,0x4222,0x2e5c,0x2d69d,0x48bf2d,⟨0xc17b,0x57f,0x389a,886,0x3785,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 14
      · have red := crop (m:=29) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=12) (by omega) (by omega) ⟨0x11aa3,0xc2c8,0x38e4,0x29b8,0x29f7b,0x36aeb1,⟨0xc3d8,0x634,0x3319,879,0x3829,187⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=14) (by omega) (by omega) ⟨0x110f7,0xb9a1,0x3b45,0x296c,0x28d87,0x464c9e,⟨0xccff,0x563,0x3a64,881,0x397e,184⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x13130,0xad9d,0x15e0,285,0x20a48e,by decide +kernel⟩
      by_cases cost9 : E ≤ 14
      · have red := crop (m:=30) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=14) (by omega) (by omega) ⟨0x11971,0xb2c2,0x348a,0x2591,0x24c4c,0x38bbe1,⟨0xd3de,0x59f,0x38a5,853,0x3a8c,196⟩,by decide +kernel⟩
      left; exact best (e:=15) (m:=15) (by omega) (by omega) ⟨0x11475,0xaea2,0x359c,0x2573,0x2478f,0x4612ed,⟨0xd7fe,0x548,0x3c8f,897,0x3aa3,205⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x13130,0x9c40,0x1482,269,0x20a48e,by decide +kernel⟩
      left; exact best (e:=10) (m:=16) (by omega) (by omega) ⟨0x116d0,0xa41b,0x30d2,0x222f,0x1f79e,0x3ae6c1,⟨0xe285,0x52e,0x3efe,901,0x3c86,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x13130,0x8e0c,0x134d,257,0x20a48e,by decide +kernel⟩
      left; exact best (e:=11) (m:=17) (by omega) (by omega) ⟨0x117a8,0x9a03,0x2cac,0x1f74,0x1951d,0x3c92ef,⟨0xec9d,0x514,0x424c,922,0x3fad,217⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x13130,0x8236,0x123a,248,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=69) (by omega) (by omega) (by omega) ⟨0x11590,0x8236,0xc27,438,0x3a0b5c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=77) (by omega) (by omega) (by omega) ⟨0x13130,0x7832,0x1145,242,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x11222,0x7832,0xc27,402,0x3d3c56,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=76) (by omega) (by omega) (by omega) ⟨0x13130,0x6f9c,0x1068,239,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x10eba,0x6f9c,0xc27,345,0x406ad7,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · left; exact afford (e:=0) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x13130,0x682b,0xfa0,244,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x10b56,0x682b,0xc27,280,0x4396dc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · left; exact afford (e:=0) (L:=16) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x61a8,0xeea,263,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x107f8,0x61a8,0xc27,299,0x46c073,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=26) (n:=20) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x5bea,0xeea,235,0x20a48e,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x12100,0x5bea,0xe44,217,0x2f7598,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x1049e,0x5bea,0xc27,318,0x49e773,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=26) (n:=21) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=74) (by omega) (by omega) (by omega) ⟨0x13130,0x56cf,0xeea,133,0x20a48e,by decide +kernel⟩
      left; exact afford (e:=5) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1236c,0x56cf,0xdac,191,0x2d3b44,by decide +kernel⟩

lemma plan25 (p : 1 ≤ Z) (q : Z*(Z+3) < 25) : Plan 25 Z (Tundra.gate 25 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test25z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · left; exact afford (e:=0) (L:=7) (M:=23) (by omega) (by omega) (by omega) ⟨0x136ce,0x6f9c,0xe7e,657,0x122499,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=23) (n:=21) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        right; omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=23) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=2) (l:=19) (by omega) (by omega) (by omega) ⟨0x12980,0x64cf,0x181b3,0x1dc7bc,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x10cdc,0x64cf,0x1650f,0x373950,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134c2,0x50d2,0x1781a,0x13ed06,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134d5,0x4373,0x16a36,0x13dc38,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x134e3,0x39df,0x16049,0x13d026,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test25z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 13 ≤ d
    · left; exact afford (e:=0) (L:=13) (M:=45) (by omega) (by omega) (by omega) ⟨0x1323a,0x5a25,0xdf7,405,0x17d648,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      by_cases cost4 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=4) (m:=5) (l:=16) (by omega) (by omega) (by omega) ⟨0x1221a,0x50d2,0x2ec12,0x25a260,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x102c3,0x50d2,0x2ccbb,0x40f2de,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 14
      · have red := crop (m:=25) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=6) (l:=14) (by omega) (by omega) (by omega) ⟨0x11e87,0x4373,0x2da88,0x28b7ca,by decide +kernel⟩
      left; exact spear (e:=15) (by omega) ⟨0x100da,0x4373,0x2bcdb,0x42a307,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      left; exact best (e:=6) (m:=9) (by omega) (by omega) ⟨0x11f81,0xeeaa,0x4259,0x360c,0x1fe8b,0x28df2c,⟨0x97f6,0x665,0x24c6,850,0x26fd,197⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=24) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=7) (M:=48) (by omega) (by omega) (by omega) ⟨0x1323a,0xa76a,0xde4,690,0x17d648,by decide +kernel⟩
      left; exact afford (e:=10) (L:=7) (M:=45) (by omega) (by omega) (by omega) ⟨0x11d49,0xa76a,0xe27,623,0x29ca8a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=25) (n:=12) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=9) (by omega) (by omega) ⟨0x13363,0xdfe8,0x3195,0x2aa2,0x1aecb,0x1960c6,⟨0xa6b8,0x72f,0x21a8,774,0x2799,213⟩,by decide +kernel⟩
      left; exact afford (e:=13) (L:=8) (M:=45) (by omega) (by omega) (by omega) ⟨0x11484,0x927c,0xe3d,539,0x3164d9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=26) (n:=11) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x131b4,0xcc95,0x2dbc,0x2653,0x1663c,0x194ce6,⟨0xba0b,0x664,0x2730,822,0x2aa5,236⟩,by decide +kernel⟩
      left; exact afford (e:=14) (L:=9) (M:=45) (by omega) (by omega) (by omega) ⟨0x1100c,0x8236,0xe3d,460,0x354a7f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=26) (n:=12) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=10) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x7530,0xd1a,567,0x17d648,by decide +kernel⟩
      left; exact afford (e:=13) (L:=10) (M:=45) (by omega) (by omega) (by omega) ⟨0x110aa,0x7530,0xe3d,379,0x34bfe5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=26) (n:=13) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=46) (by omega) (by omega) (by omega) ⟨0x1323a,0x6a89,0xeb4,421,0x17d648,by decide +kernel⟩
      left; exact afford (e:=12) (L:=11) (M:=45) (by omega) (by omega) (by omega) ⟨0x111d7,0x6a89,0xe3d,362,0x33b94c,by decide +kernel⟩
    · left; exact best (e:=0) (m:=15) (by omega) (by omega) ⟨0x131f5,0xa34b,0x2368,0x1d9b,0x92d9,0x187191,⟨0xe355,0xb3c,0x3143,603,0x30c2,298⟩,by decide +kernel⟩
  · refine ⟨7,37,Or.inr (by decide +kernel),Reed.test25z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · left; exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x523d,0x1458,120,0x1f7db0,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=10) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 11
      · have red := crop (m:=27) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=8) (m:=11) (by omega) (by omega) ⟨0x11c5f,0xc2b5,0x37f4,0x29d6,0x2891f,0x359448,⟨0xc3eb,0x6e4,0x324d,905,0x3b0e,196⟩,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · have red := crop (m:=29) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=12) (m:=13) (by omega) (by omega) ⟨0x111f4,0xb8e1,0x3a7c,0x2985,0x27b2c,0x3ee37d,⟨0xcdbf,0x5e2,0x3a30,919,0x3bd0,203⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=14) (by omega) (by omega) ⟨0x10cbb,0xb46f,0x3bb4,0x295e,0x2719b,0x47b225,⟨0xd231,0x580,0x3e31,950,0x3c82,202⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=77) (by omega) (by omega) (by omega) ⟨0x13684,0xad9d,0x15ac,263,0x1f7db0,by decide +kernel⟩
      by_cases cost9 : E ≤ 12
      · have red := crop (m:=28) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=9) (m:=13) (by omega) (by omega) ⟨0x11a7a,0xb1d3,0x33b4,0x25a9,0x23657,0x37b680,⟨0xd4cd,0x625,0x3872,913,0x3d02,217⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=15) (by omega) (by omega) ⟨0x10ff0,0xa94f,0x35f2,0x2569,0x22663,0x410e0d,⟨0xdd51,0x563,0x40be,965,0x3ddc,225⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=76) (by omega) (by omega) (by omega) ⟨0x13684,0x9c40,0x143a,268,0x1f7db0,by decide +kernel⟩
      by_cases cost10 : E ≤ 12
      · have red := crop (m:=29) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x11765,0xa27e,0x300b,0x2243,0x1dd3f,0x39dff9,⟨0xe422,0x59a,0x3f30,965,0x3f24,241⟩,by decide +kernel⟩
      left; exact best (e:=13) (m:=16) (by omega) (by omega) ⟨0x111b9,0x9eaa,0x310e,0x2229,0x1cfd7,0x40b00b,⟨0xe7f6,0x548,0x43d9,0x3e9,0x4004,239⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x13684,0x8e0c,0x12e9,281,0x1f7db0,by decide +kernel⟩
      by_cases cost11 : E ≤ 11
      · have red := crop (m:=29) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=11) (m:=16) (by omega) (by omega) ⟨0x116bf,0x97ff,0x2be2,0x1f86,0x170e2,0x3b96f7,⟨0xeea1,0x579,0x43ff,975,0x42d1,241⟩,by decide +kernel⟩
      left; exact best (e:=12) (m:=17) (by omega) (by omega) ⟨0x113e0,0x9473,0x2cd0,0x1f71,0x16cfb,0x3df3ba,⟨0xf22d,0x6e7,0x45f0,884,0x42fe,261⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=74) (by omega) (by omega) (by omega) ⟨0x13684,0x8236,0x11aa,306,0x1f7db0,by decide +kernel⟩
      left; exact best (e:=12) (m:=18) (by omega) (by omega) ⟨0x1145c,0x8a9e,0x290c,0x1d22,0x126f8,0x3ddbc5,⟨0xfc02,0x6c5,0x4938,884,0x42f9,276⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x7832,0xfab,378,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=66) (by omega) (by omega) (by omega) ⟨0x113df,0x7832,0xc85,441,0x3c78a2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x6f9c,0x1059,324,0x1f7db0,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x125b4,0x6f9c,0x1046,262,0x2d7470,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=66) (by omega) (by omega) (by omega) ⟨0x11016,0x6f9c,0xc85,382,0x3faff5,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=23) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x682b,0x10c4,279,0x1f7db0,by decide +kernel⟩
      by_cases cost5 : E ≤ 14
      · left; exact afford (e:=5) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x12814,0x682b,0xf80,263,0x2b782c,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=66) (by omega) (by omega) (by omega) ⟨0x10c53,0x682b,0xc85,267,0x42e505,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=23) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x61a8,0x1100,233,0x1f7db0,by decide +kernel⟩
      by_cases cost3 : E ≤ 5
      · have red := crop (m:=25) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d9a,0x61a8,0xf80,267,0x26dee0,by decide +kernel⟩
      by_cases cost6 : E ≤ 15
      · left; exact afford (e:=6) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x124d5,0x61a8,0xecb,224,0x2e2ed8,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=66) (by omega) (by omega) (by omega) ⟨0x10895,0x61a8,0xc85,289,0x4617b4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=23) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x5bea,0x1121,182,0x1f7db0,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=24) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=2) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13070,0x5bea,0x1046,155,0x2484c4,by decide +kernel⟩
      by_cases cost3 : E ≤ 4
      · have red := crop (m:=25) (n:=20) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x12d6c,0x5bea,0xf80,193,0x27055d,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=26) (n:=19) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x12771,0x5bea,0xecb,172,0x2c00c0,by decide +kernel⟩
      by_cases cost6 : E ≤ 16
      · left; exact afford (e:=6) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12479,0x5bea,0xe27,173,0x2e7b96,by decide +kernel⟩
      left; exact afford (e:=17) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x104dd,0x5bea,0xd90,344,0x4947eb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=24) (h:=6) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=18) (M:=73) (by omega) (by omega) (by omega) ⟨0x13684,0x56cf,0x1121,101,0x1f7db0,by decide +kernel⟩
      left; exact afford (e:=1) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x1336a,0x56cf,0x1046,116,0x220daa,by decide +kernel⟩

lemma plan24 (p : 1 ≤ Z) (q : Z*(Z+3) < 24) : Plan 24 Z (Tundra.gate 24 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test24z1,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · left; exact afford (e:=0) (L:=9) (M:=22) (by omega) (by omega) (by omega) ⟨0x13b30,0x56cf,0x1036,426,0x10e1f4,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      by_cases cost3 : E ≤ 4
      · exact (sup.three (by omega) (by omega) (by omega)).elim
      by_cases cost5 : E ≤ 13
      · have red := crop (m:=22) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=2) (l:=18) (by omega) (by omega) (by omega) ⟨0x1295a,0x64f3,0x18121,0x1f161b,by decide +kernel⟩
      left; exact spear (e:=14) (by omega) ⟨0x10f7a,0x64f3,0x16741,0x3406eb,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138e5,0x50f1,0x17bc1,0x12b2f3,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x138fa,0x438e,0x16dd4,0x12a1f9,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x1390a,0x39f7,0x163e0,0x1295b1,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13915,0x32c3,0x15c60,0x128c99,by decide +kernel⟩
    · left; exact spear (e:=0) (by omega) ⟨0x13a14,0x411b,0xb7dc,0x11c30c,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test24z2,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 15 ≤ d
    · left; exact afford (e:=0) (L:=15) (M:=45) (by omega) (by omega) (by omega) ⟨0x13702,0x4e20,0x102c,175,0x16a196,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 3
      · omega
      exact (sup.banned (p:=1) (q:=0) (u:=0) (v:=18) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 4
      · omega
      by_cases cost5 : E ≤ 7
      · have red := crop (m:=23) (n:=16) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        left; exact lone (e:=5) (m:=5) (l:=14) (by omega) (by omega) (by omega) ⟨0x1211e,0x438e,0x2dc98,0x27a27b,by decide +kernel⟩
      left; exact spear (e:=8) (by omega) ⟨0x11702,0x438e,0x2d27c,0x2f95b1,by decide +kernel⟩
    · by_cases cost0 : E ≤ 5
      · omega
      by_cases cost6 : E ≤ 15
      · have red := crop (m:=25) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=6) (m:=8) (by omega) (by omega) ⟨0x121f9,0xf074,0x4124,0x3640,0x1f695,0x27b286,⟨0x962c,0x743,0x2383,925,0x2886,206⟩,by decide +kernel⟩
      left; exact spear (e:=16) (by omega) ⟨0xffc9,0x4e20,0x23849,0x42184f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · omega
      left; exact best (e:=7) (m:=10) (by omega) (by omega) ⟨0x122f7,0xdbc5,0x3aa5,0x2f6e,0x1ba61,0x29bcfe,⟨0xaadb,0x66a,0x2904,905,0x2a8c,230⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=23) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x135db,0xe163,0x305c,0x2ac9,0x1a713,0x186a58,⟨0xa53d,0x834,0x2069,838,0x28b8,211⟩,by decide +kernel⟩
      left; exact afford (e:=9) (L:=8) (M:=43) (by omega) (by omega) (by omega) ⟨0x11fd1,0x927c,0xebd,584,0x28a74f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · omega
      left; exact afford (e:=9) (L:=9) (M:=43) (by omega) (by omega) (by omega) ⟨0x11e27,0x8236,0xec4,514,0x29f5f3,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=53) (by omega) (by omega) (by omega) ⟨0x13702,0x7530,0x1a20,282,0x16a196,by decide +kernel⟩
      left; exact afford (e:=10) (L:=10) (M:=43) (by omega) (by omega) (by omega) ⟨0x11a06,0x7530,0xec4,430,0x2d34c0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · left; exact afford (e:=0) (L:=11) (M:=52) (by omega) (by omega) (by omega) ⟨0x13702,0x6a89,0x1843,262,0x16a196,by decide +kernel⟩
      left; exact afford (e:=11) (L:=11) (M:=43) (by omega) (by omega) (by omega) ⟨0x115f0,0x6a89,0xec4,343,0x306e98,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · left; exact afford (e:=0) (L:=12) (M:=51) (by omega) (by omega) (by omega) ⟨0x13702,0x61a8,0x16a5,244,0x16a196,by decide +kernel⟩
      left; exact afford (e:=12) (L:=12) (M:=43) (by omega) (by omega) (by omega) ⟨0x111e2,0x61a8,0xec4,366,0x33a3d2,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · left; exact afford (e:=0) (L:=13) (M:=50) (by omega) (by omega) (by omega) ⟨0x13702,0x5a25,0x153a,229,0x16a196,by decide +kernel⟩
      left; exact afford (e:=13) (L:=13) (M:=43) (by omega) (by omega) (by omega) ⟨0x10dde,0x5a25,0xec4,388,0x36d459,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · left; exact afford (e:=0) (L:=14) (M:=49) (by omega) (by omega) (by omega) ⟨0x13702,0x53b5,0x13fb,215,0x16a196,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=43) (by omega) (by omega) (by omega) ⟨0x109e3,0x53b5,0xec4,410,0x3a003f,by decide +kernel⟩
  · refine ⟨8,20,Or.inr (by decide +kernel),Reed.test24z3,by decide +kernel,?_⟩
    right
    intro S T d E body sup
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 18 ≤ d
    · left; exact afford (e:=0) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x56cf,0x142b,48,0x1e5afa,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 7
      · left; exact afford (e:=0) (L:=8) (M:=74) (by omega) (by omega) (by omega) ⟨0x13cad,0xc350,0x1579,404,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=1) (q:=1) (u:=5) (v:=9) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 8
      · left; exact afford (e:=0) (L:=9) (M:=73) (by omega) (by omega) (by omega) ⟨0x13cad,0xad9d,0x139b,424,0x1e5afa,by decide +kernel⟩
      exact (sup.banned (p:=10) (q:=3) (u:=24) (v:=106) (by decide) (by omega) (by decide +kernel)).elim
    · by_cases cost0 : E ≤ 9
      · left; exact afford (e:=0) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x9c40,0xe4f,587,0x1e5afa,by decide +kernel⟩
      exact (sup.ten (by omega)).elim
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8e0c,0x10b1,460,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 10
      · left; exact afford (e:=3) (L:=11) (M:=71) (by omega) (by omega) (by omega) ⟨0x13442,0x8e0c,0x1246,365,0x24a322,by decide +kernel⟩
      by_cases cost11 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact best (e:=11) (m:=15) (by omega) (by omega) ⟨0x11972,0x95dd,0x2afb,0x1f9b,0x1457a,0x3a286a,⟨0xf0c3,0x7e8,0x4233,923,0x46ed,278⟩,by decide +kernel⟩
      left; exact best (e:=16) (m:=17) (by omega) (by omega) ⟨0x10d2a,0x8ea0,0x2ce9,0x1f6e,0x13528,0x459f0c,⟨0xf800,0x709,0x4c8d,0x3f4,0x4778,290⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=20) (n:=21) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x8236,0x11f1,386,0x1e5afa,by decide +kernel⟩
      by_cases cost3 : E ≤ 11
      · left; exact afford (e:=3) (L:=12) (M:=70) (by omega) (by omega) (by omega) ⟨0x133d7,0x8236,0xf6d,466,0x24f2b5,by decide +kernel⟩
      by_cases cost12 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=12) (L:=12) (M:=65) (by omega) (by omega) (by omega) ⟨0x11a2b,0x8236,0xcbb,556,0x386201,by decide +kernel⟩
      left; exact afford (e:=16) (L:=12) (M:=63) (by omega) (by omega) (by omega) ⟨0x10f24,0x8236,0xbe7,591,0x40dc94,by decide +kernel⟩
    · by_cases cost0 : E ≤ 1
      · have red := crop (m:=20) (n:=22) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x7832,0x129d,336,0x1e5afa,by decide +kernel⟩
      by_cases cost2 : E ≤ 4
      · have red := crop (m:=22) (n:=19) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=12) (by omega) (by omega) ⟨0x13552,0x9439,0x1fa5,0x1b9e,0x11ed2,0x249806,⟨0xf267,0x7f9,0x31a9,857,0x4042,250⟩,by decide +kernel⟩
      by_cases cost5 : E ≤ 12
      · left; exact afford (e:=5) (L:=13) (M:=69) (by omega) (by omega) (by omega) ⟨0x12d73,0x7832,0x10a6,351,0x29bf66,by decide +kernel⟩
      by_cases cost13 : E ≤ 15
      · by_cases hit : 28 ≤ S
        · exact (sup.rich hit (by decide) (by decide) (by omega)).elim
        left; exact afford (e:=13) (L:=13) (M:=65) (by omega) (by omega) (by omega) ⟨0x115ee,0x7832,0xe07,414,0x3ba247,by decide +kernel⟩
      left; exact afford (e:=16) (L:=13) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d5c,0x7832,0xce8,463,0x423cdf,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have red := crop (m:=20) (n:=23) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x6f9c,0x1319,293,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 2
      · have red := crop (m:=21) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=14) (M:=71) (by omega) (by omega) (by omega) ⟨0x1397f,0x6f9c,0x10bf,383,0x20b901,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=22) (n:=20) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=14) (M:=70) (by omega) (by omega) (by omega) ⟨0x13331,0x6f9c,0x117b,312,0x256fa6,by decide +kernel⟩
      by_cases cost4 : E ≤ 5
      · have red := crop (m:=23) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=14) (M:=69) (by omega) (by omega) (by omega) ⟨0x13010,0x6f9c,0xf64,414,0x27c85b,by decide +kernel⟩
      by_cases cost6 : E ≤ 13
      · left; exact afford (e:=6) (L:=14) (M:=68) (by omega) (by omega) (by omega) ⟨0x129dc,0x6f9c,0xfe7,350,0x2c746a,by decide +kernel⟩
      left; exact afford (e:=14) (L:=14) (M:=63) (by omega) (by omega) (by omega) ⟨0x111b6,0x6f9c,0xbce,552,0x3ee06a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x682b,0x136b,253,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have red := crop (m:=21) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=15) (M:=71) (by omega) (by omega) (by omega) ⟨0x13968,0x682b,0x11a5,325,0x20c9c6,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have red := crop (m:=22) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=14) (by omega) (by omega) ⟨0x135b2,0x7d3f,0x1a59,0x184a,0xaa20,0x242d54,⟨0x10961,0x74f,0x3695,833,0x3f24,235⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=15) (M:=70) (by omega) (by omega) (by omega) ⟨0x132ee,0x682b,0x11cd,254,0x25a1a7,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have red := crop (m:=23) (n:=19) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=15) (M:=69) (by omega) (by omega) (by omega) ⟨0x12fb8,0x682b,0x1088,326,0x280ae0,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have red := crop (m:=24) (n:=18) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        left; exact best (e:=5) (m:=16) (by omega) (by omega) ⟨0x12bfe,0x7661,0x1bc4,0x1831,0x88b1,0x2b9d3e,⟨0x1103f,0x661,0x3ede,896,0x40d2,232⟩,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=15) (M:=68) (by omega) (by omega) (by omega) ⟨0x12959,0x682b,0x1022,299,0x2cd7ee,by decide +kernel⟩
      by_cases cost7 : E ≤ 14
      · left; exact afford (e:=7) (L:=15) (M:=67) (by omega) (by omega) (by omega) ⟨0x12630,0x682b,0xf2e,357,0x2f3bcd,by decide +kernel⟩
      left; exact afford (e:=15) (L:=15) (M:=63) (by omega) (by omega) (by omega) ⟨0x10d86,0x682b,0xce8,270,0x421c27,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x61a8,0x13aa,207,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=16) (M:=71) (by omega) (by omega) (by omega) ⟨0x13955,0x61a8,0x1250,270,0x20d859,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=15) (by omega) (by omega) ⟨0x135ae,0x7226,0x17e0,0x16ed,0x66ae,0x23ef34,⟨0x1147a,0x70c,0x3912,838,0x3f41,222⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=16) (M:=70) (by omega) (by omega) (by omega) ⟨0x132b4,0x61a8,0x11ed,200,0x25cd62,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=16) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f6a,0x61a8,0x10fb,250,0x284529,by decide +kernel⟩
      by_cases cost5 : E ≤ 5
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=18) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=5) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x12c25,0x61a8,0xe58,431,0x2abb0b,by decide +kernel⟩
      by_cases cost6 : E ≤ 6
      · have cut : S < 25 := by
          by_contra! bad
          exact sup.trim (n:=17) (h:=8) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=6) (L:=16) (M:=68) (by omega) (by omega) (by omega) ⟨0x128e5,0x61a8,0x1022,230,0x2d2f14,by decide +kernel⟩
      by_cases cost7 : E ≤ 7
      · have cut : S < 26 := by
          by_contra! bad
          exact sup.trim (n:=16) (h:=7) (p:=4) (q:=8) (u:=6) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=7) (L:=16) (M:=67) (by omega) (by omega) (by omega) ⟨0x125aa,0x61a8,0xf5d,281,0x2fa149,by decide +kernel⟩
      by_cases cost8 : E ≤ 15
      · left; exact best (e:=8) (m:=19) (by omega) (by omega) ⟨0x12247,0x6689,0x1a65,0x16c4,0x22c7,0x32bef0,⟨0x12017,0x58e,0x49f4,935,0x4272,220⟩,by decide +kernel⟩
      left; exact afford (e:=16) (L:=16) (M:=64) (by omega) (by omega) (by omega) ⟨0x1095d,0x61a8,0xd72,296,0x45559b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 0
      · have cut : S < 21 := by
          by_contra! bad
          exact sup.trim (n:=23) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=0) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x13cad,0x5bea,0x141b,111,0x1e5afa,by decide +kernel⟩
      by_cases cost1 : E ≤ 1
      · have cut : S < 22 := by
          by_contra! bad
          exact sup.trim (n:=22) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=1) (L:=17) (M:=71) (by omega) (by omega) (by omega) ⟨0x13944,0x5bea,0x12ca,187,0x20e538,by decide +kernel⟩
      by_cases cost2 : E ≤ 2
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=21) (h:=7) (p:=18) (q:=42) (u:=20) bad (by omega) (by omega) (by decide +kernel)
        left; exact best (e:=2) (m:=16) (by omega) (by omega) ⟨0x135a6,0x6728,0x1574,0x15b8,0x2277,0x23afde,⟨0x11f78,0x6d2,0x3b86,835,0x3f67,211⟩,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have cut : S < 23 := by
          by_contra! bad
          exact sup.trim (n:=20) (h:=8) (p:=10) (q:=22) (u:=12) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=3) (L:=17) (M:=70) (by omega) (by omega) (by omega) ⟨0x13280,0x5bea,0x11ed,115,0x25f404,by decide +kernel⟩
      by_cases cost4 : E ≤ 4
      · have cut : S < 24 := by
          by_contra! bad
          exact sup.trim (n:=19) (h:=7) (p:=28) (q:=68) (u:=30) bad (by omega) (by omega) (by decide +kernel)
        left; exact afford (e:=4) (L:=17) (M:=69) (by omega) (by omega) (by omega) ⟨0x12f26,0x5bea,0x10fb,132,0x28787b,by decide +kernel⟩
      left; exact afford (e:=5) (L:=17) (M:=68) (by omega) (by omega) (by omega) ⟨0x12bd0,0x5bea,0x1022,144,0x2afb2d,by decide +kernel⟩

lemma checked (hr : 24 ≤ r) (ur : r < 27) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan24 p q
  · exact plan25 p q
  · exact plan26 p q

end Larch

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Pecan
open Arcs Sprig
variable {R : W → W → Prop}
variable {c : ℝ} {i j : V}
def leads (D : Arcs V W) (i : V) (e f : W) : Prop := D.fst f=i → D.fst e=i

lemma early (D : Arcs V W) (i : V) : Early (leads D i) := by
  intro P ne
  by_cases h : ∃ e ∈ P,D.fst e=i
  · obtain ⟨e,he,g⟩ := h
    exact ⟨e,he,fun _ _ _ => g⟩
  obtain ⟨e,he⟩ := ne
  exact ⟨e,he,fun f hf w => (h ⟨f,hf,w⟩).elim⟩

def keep (D : Arcs V W) (G : Web V) (i : V) (e f : W) : ℝ :=
  if D.fst e=i then G.hit i (D.snd f) else 0

lemma edge (D : Arcs V W) (G : Web V) (i : V) (e f : W) :
    (D.ordered G (leads D i)).hit (.inr e) (.inr f)+keep D G i e f + keep D G i f e ≤
      G.hit (D.fst e) (D.fst f)+G.hit (D.fst e) (D.snd f)+G.hit (D.snd e) (D.fst f) := by
  unfold keep
  split_ifs with a b b
  · rw [a,b,Web.self,G.flip (D.snd e)]
    linarith only [(D.ordered G (leads D i)).ub (.inr e) (.inr f)]
  · have g := D.pair_count (R:=leads D i) (i:=e) (j:=f) G (fun t => b (t a))
    rw [a] at g ⊢
    linarith only [g]
  · have g := D.pair_count (R:=leads D i) (i:=f) (j:=e) G (fun t => a (t b))
    rw [Web.flip,G.flip (D.fst f),G.flip (D.snd f)] at g
    rw [b] at g ⊢
    rw [G.flip i (D.snd e)]
    linarith only [g]
  rw [add_zero,add_zero]
  have x := G.nn (D.fst e) (D.fst f)
  have y := G.nn (D.fst e) (D.snd f)
  have z := G.nn (D.snd e) (D.fst f)
  by_cases g : (D.ordered G (leads D i)).link (.inr e) (.inr f)
  · rw [Web.on g]
    rcases g with g|g|g
    · linarith only [Web.on g,y,z]
    · linarith only [Web.on g.2,x,z]
    linarith only [Web.on g.2,x,y]
  rw [Web.off g]
  exact add_nonneg (add_nonneg x y) z


lemma save (h : D.Ready G Y) (q : Scatter D F C c) (cl : Full G C)
    (dj : Disjoint F C) (hi : i ∈ F) :
    D.inside G (leads D i) D.wt + (D.total^2+2*D.pay i*load G C D.pay i) ≤
      sq G Y D.pay := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have left : D.pay i=p i := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.snd) (i:=i)
      (fun e he h => disjoint_left.mp dj hi (h ▸ q.back _ he)),add_zero]
  have right (j : V) (hj : j ∈ C) : D.pay j=s j := by
    rw [pay,both,Pi.add_apply,Pool.avoid D.wt (f:=D.fst) (i:=j)
      (fun e he h => disjoint_right.mp dj hj (h ▸ q.front _ he)),zero_add]
  have g : load G C D.pay i = ∑ e ∈ D.E,D.wt e*G.hit i (D.snd e) := by
    rw [load,sum_congr rfl fun j hj => by rw [right j hj]]
    exact gather_sum q.back _ _
  have e : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i e f)=D.pay i*load G C D.pay i := by
    rw [left,g]
    unfold p gather
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    by_cases h : D.fst e=i <;> simp [keep,h,mul_sum,mul_assoc]
  have f : (∑ e ∈ D.E,∑ f ∈ D.E,D.wt e*D.wt f*keep D G i f e)=D.pay i*load G C D.pay i := by
    rw [sum_comm,← e]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (D.wt _)]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have a : rect G Y Y s s=D.total^2 := by
    rw [rect_eq h.right h.right,total,pow_two,sum_mul]
    apply sum_congr rfl
    intro e he
    rw [mul_sum]
    exact sum_congr rfl fun f hf => by rw [G.on (cl _ (q.back _ he) _ (q.back _ hf)),mul_one]
  have b : sq G Y D.pay = rect G Y Y p p+rect G Y Y p s+rect G Y Y s p+D.total^2 := by
    change rect G Y Y (p+s) (p+s)=_
    rw [rect_add,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s (p+s),rect_add,a]
    ring
  rw [b]
  suffices D.inside G (leads D i) D.wt+D.pay i*load G C D.pay i+D.pay i*load G C D.pay i ≤
       rect G Y Y p p+rect G Y Y p s+rect G Y Y s p by linarith only [this]
  unfold p s
  nth_rw 1 [← e]
  rw [← f,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (edge D G i a b) (mul_nonneg (h.pos.nn _ ha) (h.pos.nn _ hb))


open Gem Quartz Local617 Sprig.Scatter
variable {N : SimpleGraph V} {pay : Gate} {Z H : ℕ}
def value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) :=
    (D.total^2+2*D.pay i*load G C D.pay i)+
      gone G Y ((fun _ => 1)-D.pay)+2*D.margin Y (fun _ => 1) w

lemma boost (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) (q : Scatter D F C 0.25807)
    (hi : i ∈ F) (hj : j ∈ F) (ne : j ≠ i)
    (di : Gem.holes N C i=3) (dj : 22 ≤ Gem.holes N C j)
    (v : (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ)
    (eq : D.total=1.76334) (lb : 0.77419 ≤ D.pay i) :
    19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let G := fromGraph N
  let w := excess N X 25 1
  let u := (fun _ : V => (1:ℝ))-D.pay
  let L := load G C D.pay
  let m k := ∑ j ∈ C,u j*(1-G.hit k j)
  have rd := ready P.pd v
  have nu : Nonneg Y u := fun k hk => sub_nonneg.mpr (Sprig.cap P.pd v hk)
  have nw : Nonneg Y w := (excess_nn P.mi).mono O.sub
  have z : 3=∑ j ∈ C,w j := fund
  have gap (k : V) (hk : k ∈ F) (t : ℕ) (pt : 0<t) (d : t ≤ Gem.holes N C k) :
      23-3/(t:ℝ)-1.76334+L k ≤ m k+w k := by
    obtain ⟨j,hj,n,l⟩ := Oak.average G O.sc nw pt d
    rw [← z] at l
    have p := Quartz.pair (Z:=1) P.core (O.sc.trans O.sub) (O.sub (O.sf hk))
      (O.sub (O.sc hj)) (disjoint_left.mp O.sides hk) n (O.cl _ hj)
    have b := O.size
    rify at b
    norm_num at p
    have a := Oak.owed G q O.sides k
    change ((Pool.holes G C k).card:ℝ)+L k=m k+D.total at a
    simp only [w,G] at a l ⊢
    linarith only [b,p,l,a,eq]
  have ui := nu i (O.sf hi)
  have uj := nu j (O.sf hj)
  have one : u i*(23-3/(3:ℝ)-1.76334+L i) ≤ u i*(m i+w i) :=
    mul_le_mul_of_nonneg_left (gap _ hi 3 (by decide) di.ge) ui
  have two' : u j*(23-3/(22:ℝ)-1.76334+L j) ≤ u j*(m j+w j) :=
    mul_le_mul_of_nonneg_left (gap _ hj 22 (by decide) dj) uj
  have pi : 0.98913 ≤ L i := by
    have h := Oak.earn q O.sides G i
    change D.total-0.25807*(Gem.holes N C i:ℝ) ≤ L i at h
    rw [di,eq] at h
    norm_num at h ⊢
    exact h
  have pj : 0 ≤ u j*L j := mul_nonneg uj (sum_nonneg fun k _ => mul_nonneg (rd.pay_nn _) (G.nn ..))
  have cost : (1-0.25807)*3 ≤ ∑ k ∈ C,u k*w k := by
    rw [z,mul_sum]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (q.top _ hk) _) (nw k (O.sc hk))
  have f : F={i,j} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    rw [card_pair ne.symm,O.count]
  have total := q.front_sum O.sides
  have x := two (G:=G) O (v:=u) nu
  have a : missing G F C u=∑ k ∈ F,u k*m k := by
    simp only [missing,m,mul_sum,mul_assoc]
  rw [a] at x
  have e : D.margin Y (fun _ => 1) w = (∑ k ∈ F,u k*w k)+∑ k ∈ C,u k*w k := by
    rw [margin,O.add]
    rfl
  have n : i ∉ ({j}:Finset V) := by simp [ne.symm]
  rw [f,sum_insert n,sum_singleton] at x e total
  change 19.13 ≤ D.total^2+2*D.pay i*L i+gone G Y u+2*D.margin Y (fun _ => 1) w
  rw [eq,e]
  dsimp only [u,Pi.sub_apply] at one two' pj cost total x ⊢
  linarith only [x,one,two',pi,pj,cost,total,eq,lb]


open Pool
def Exact (G : Web V) (Y F C : Finset V) (δ c p : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C c ∧
    (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=p

lemma realize {a b : ℝ} (pd : 0 < δ) (ud : δ ≤ 1) (pa : 0 < a) (la : a ≤ b)
    (x : Bunch G Y F C δ c b) : Exact G Y F C δ c a := by
  obtain ⟨W,v,D,q,h,u⟩ := x
  let s := a/D.total
  have p := pa.trans_le (la.trans u)
  have l : s ≤ 1 := (div_le_one p).mpr (la.trans u)
  refine ⟨_,v,D.scale s,q.cut (ready pd h) s l,?_,?_⟩
  · rw [exchange]
    exact h.scale_of ud (div_pos pa p) l
  rw [scale_total]
  exact div_mul_cancel₀ _ p.ne'

lemma fuse {I J : Finset V} {a b : ℝ}
    (x : Exact G Y F C δ c a) (y : Exact G Y I J δ c b)
    (sep : Disjoint (F∪C) (I∪J)) (dis : Disjoint F C) (si : F={i}) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D (F∪I) (C∪J) c ∧
      (D.scale δ).Valid G Y (fun _ => δ) δ ∧ D.total=a+b ∧ D.pay i=a := by
  obtain ⟨W,_,D,d,vD,d₀⟩ := x
  obtain ⟨U,_,E,u,vE,e₀⟩ := y
  have wd : Within D (F∪C) := fun e he =>
    ⟨mem_union_left _ (d.front _ he),mem_union_right _ (d.back _ he)⟩
  have we : Within E (I∪J) := fun e he =>
    ⟨mem_union_left _ (u.front _ he),mem_union_right _ (u.back _ he)⟩
  have g : join (D.scale δ) (E.scale δ)=(join D E).scale δ := by
    have z : Sum.elim (fun e => δ*D.wt e) (fun e => δ*E.wt e) =
        fun e => δ*Sum.elim D.wt E.wt e := by ext e; cases e <;> rfl
    simp only [scale,join,z]
  refine ⟨_,inferInstance,join D E,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rintro (i|i) hi
    · exact mem_union_left _ (d.front i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.front i (inr_mem_disjSum.mp hi))
  · rintro (i|i) hi
    · exact mem_union_left _ (d.back i (inl_mem_disjSum.mp hi))
    exact mem_union_right _ (u.back i (inr_mem_disjSum.mp hi))
  · intro j hj
    rw [Arcs.pay,join_load,Pi.add_apply]
    rcases mem_union.mp hj with h|h
    · rw [we.outside _ (disjoint_left.mp sep (mem_union_right _ h)),add_zero]
      exact d.top j h
    rw [wd.outside _ (disjoint_right.mp sep (mem_union_right _ h)),zero_add]
    exact u.top j h
  · rw [← g]
    exact join_valid vD vE wd we sep
  · rw [join_total,d₀,e₀]
  have di := d.front_sum dis
  rw [si,sum_singleton] at di
  rw [Arcs.pay,join_load,Pi.add_apply,
    we.outside _ (disjoint_left.mp sep (mem_union_left _ (show i ∈ F by simp [si]))),add_zero]
  exact di.trans d₀


theorem packet [Fintype V] (P : Pivot N X 25 1 3 a δ pay) (O : Orbit N X C Y F 25 1 3)
    (hi : i ∈ F) (di : Gem.holes N C i=3) (s : cnt N F C ≤ 23)
    (fund : 3=∑ j ∈ C,excess N X 25 1 j) :
    ∃ (W : Type) (_ : Fintype W) (D : Arcs V W), Scatter D F C 0.25807 ∧
      (D.scale δ).Valid (fromGraph N) Y (fun _ => δ) δ ∧ D.total=1.76334 ∧
      19.13 ≤ value D (fromGraph N) Y C (excess N X 25 1) i := by
  let S := Pool.holes (fromGraph N) C i
  let T := C\S
  let I := F.erase i
  have d₀ : S.card=3 := di
  have cc : C.card=24 := by have := O.size;omega
  have sc : S ⊆ C := filter_subset ..
  have n : I.card=1 := by
    have g := card_erase_add_one hi
    rw [O.count] at g
    exact Nat.succ.inj g
  obtain ⟨j,ij⟩ := card_eq_one.mp n
  have h : j ∈ I := by simp [ij]
  obtain ⟨ne,hj⟩ := mem_erase.mp h
  have dj : 22 ≤ Gem.holes N C j := by
    have g := Maple.orbit_sum O
    rw [Cedar.miss,← add_sum_erase _ _ hi,show F.erase i={j} from ij,sum_singleton,di] at g
    omega
  have u := Oak.portion P O (singleton_subset_iff.mpr hi) sc (by simp) (by simp [cc])
  have v := Oak.portion P O (S:=I) (T:=T) (erase_subset _ _) sdiff_subset (by omega) (by omega)
  have b := Oak.precise u (show (0:ℝ)<3 by norm_num) (c:=0.25807) (by
    intro t ht
    rw [mem_singleton] at ht
    have l : Pool.holes (fromGraph N) S i = S :=
      filter_eq_self.mpr fun _ h => (mem_filter.mp h).2
    rw [ht,l,d₀]
    norm_num) (by norm_num [unitCost,cc])
  have f : 19 ≤ (Pool.holes (fromGraph N) T j).card := by
    have sc : Pool.holes (fromGraph N) C j ⊆ Pool.holes (fromGraph N) T j ∪ S := by
      intro x hx
      obtain ⟨k,no⟩ := mem_filter.mp hx
      by_cases h : x ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,h⟩,no⟩)
    have w := (card_le_card sc).trans (card_union_le _ _)
    unfold Gem.holes at dj
    omega
  have a := Sprig.fixed v (show (0:ℝ)<19 by norm_num) (c:=0.25807)
    (by
      intro k hk
      rw [ij,mem_singleton] at hk
      rw [hk]
      exact_mod_cast f) (by norm_num [n])
  have sep : Disjoint ({i}∪S) (I∪T) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,O.sides.mono (singleton_subset_iff.mpr hi) sdiff_subset⟩,
      O.sides.symm.mono sc (erase_subset _ _),?_⟩
    · exact disjoint_singleton_left.mpr (notMem_erase _ _)
    exact disjoint_sdiff_self_right
  have w := fuse (realize P.pd P.ud (show (0:ℝ)<0.77419 by norm_num) (by norm_num [Sprig.star,cc]) b)
    (realize P.pd P.ud (show (0:ℝ)<0.98915 by norm_num) (by norm_num [Sprig.star,cc,n]) a)
    sep (O.sides.mono (singleton_subset_iff.mpr hi) sc) (i:=i) rfl
  rw [show {i} ∪ I = F by simp [I,hi],show S∪T=C by exact union_sdiff_of_subset sc] at w
  obtain ⟨W,inst,D,q,v,eq,l⟩ := w
  have eq' : D.total=1.76334 := by rw [eq]; norm_num
  exact ⟨W,inst,D,q,v,eq',boost P O fund q hi hj ne di dj v eq' l.ge⟩

lemma drop {score : ℝ} (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + score ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + score + gone G Y (w-D.pay) +
      2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  let t := w-D.pay
  have nt : (∑ i ∈ Y, t i) = (1+z)-2*D.total := by
    simp only [t,Pi.sub_apply,sum_sub_distrib,h.paid,n]
  have m : (1+z-2*D.total)*(1+z)+D.margin Y w (surplus G X w z) = rect G Y X t w := by
    rw [← nt,rect_load,sum_mul,margin,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by simp only [surplus,t,Pi.sub_apply]; ring
  rw [rect_right G sub] at m
  have e : rect G Y Y t w = rect G Y Y t t + rect G Y Y t D.pay := by
    rw [rect_sym,rect_sym G Y Y t D.pay]
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have d : rect G Y (X\Y) w w = rect G Y (X\Y) t w +
      rect G Y (X\Y) D.pay w := by
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have v := sq_add G Y t D.pay
  rw [show t + D.pay = w from sub_add_cancel ..] at v
  have k : gone G Y (w-D.pay) = ((1+z)-2*D.total)^2 - sq G Y t := by rw [← nt]; rfl
  have p := h.cross_le h.pos.nn (nw.mono (sdiff_subset (t:=Y)))
  unfold energy
  rw [ordered_sq,new_total D sub,n,sq_split G sub,Nat.cast_add,Nat.cast_one]
  have c : D.newW w ∘ Sum.inl = w := rfl
  have l : D.newW w ∘ Sum.inr = D.wt := rfl
  rw [c,l]
  change D.cross G (X\Y) D.wt w ≤ rect G Y (X\Y) D.pay w at p
  change rect G Y Y t w = sq G Y t + rect G Y Y t D.pay at e
  linarith only [e,m,d,v,k,p,save]



lemma scale_value (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (i : V) (δ : ℝ) :
    let E := D.scale δ
    δ^2*value D G Y C w i =
      (E.total^2+2*E.pay i*load G C E.pay i)+gone G Y ((fun _ => δ)-E.pay)+
        2*E.margin Y (fun _ => δ) (fun k => δ*w k) := by
  intro E
  have l : load G C E.pay i=δ*load G C D.pay i := by
    simp only [E,load,scale_pay,mul_sum,mul_assoc]
  have x : gone G Y ((fun _ => δ)-E.pay)=δ^2*gone G Y ((fun _ => 1)-D.pay) := by
    simp only [gone_rows,E,Pi.sub_apply,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h : E.margin Y (fun _ => δ) (fun k => δ*w k)=δ^2*D.margin Y (fun _ => 1) w := by
    simp only [margin,E,scale_pay,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [l,x,h,value]
  simp only [E,scale_pay,scale_total]
  ring

end Pecan

namespace Tundra
open Arcs Glacier Wall
open Bay.Slate (Span)
variable {Z H A c k : ℕ} {z u b t : ℝ}

theorem lead (cert : Certified δ) [Fintype V] [Fintype W] (h : WeightSys G X w l δ (a+1))
    (box : Box G X w l δ) (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (p : Span δ) (rate : (r:ℝ)*δ=1)
    (en : energy G X w (a+1) ≤ 1-δ+δ^2) (lt : lengthCost X w l = 0)
    (size : (∑ i ∈ X,w i) = ((a+1:ℕ):ℝ)+δ)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (z0 : z=(Z:ℝ)*δ) (ok : price r Z A c k)
    (v : D.Valid G (row G X x) w δ)
    (eq : D.total = z+unit A*δ)
    {R : W → W → Prop} (er : Early R) {score : ℝ}
    (s : D.inside G R D.wt + score ≤ sq G (row G X x) D.pay)
    (bonus : (4-unit c)*D.total^2 + unit k*δ^2 ≤
      score+gone G (row G X x) (w-D.pay)+
      2*D.margin (row G X x) w (surplus G X w z)) : False := by
  have sub := row_sub G X x
  have t := v.ordered_step h hx er
  obtain ⟨u,uc⟩ := check p rate ok (t.energy_nn pa) z0 eq (by
    linarith only [Pecan.drop v sub h.pos.nn a n (R:=R) s,bonus,en])
  have line := v.new_length sub w l
  have ef := Climb.def_le h sub v
  have nt := v.defect_nn (fun i hi => h.len _ (sub hi))
  rw [lt] at line ef
  rw [le_antisymm ef nt,zero_add,sub_zero] at line
  have norm : ((a+1:ℕ):ℝ)+δ-(1+z)+D.total-(a:ℝ)=(1+unit A)*δ := by
    rw [eq,Nat.cast_add,Nat.cast_one]
    ring
  have b := holds p cert a t (v.box box sub R) (gap.update v.toReady sub) (ir.step v.toReady sub h.len R) pa (by
    unfold Safe
    rw [line,D.new_total sub,size,n,norm]
    exact ⟨by linarith only [u,show 0 ≤ (1+unit A)*δ by unfold unit; have := p.pd; positivity],u⟩)
  have claim := b.2
  rw [line,D.new_total sub,size,n,norm] at claim
  exact (not_le.mpr (mul_lt_mul_of_pos_left uc p.pd)) (by linarith only [claim])





open Gem Local617 Quartz
variable {N : SimpleGraph V} {i : V}

theorem rescue (cert : Certified δ) [Fintype V] (p : Span δ) (pa : 0 < a)
    (P : Pivot N X 25 1 3 (a+1) δ (gate 25 1))
    (O : Orbit N X C Y F 25 1 3)
    (h : ∃ j ∈ X,block N X j=Y) (hi : i ∈ F)
    (di : Gem.holes N C i=3) (fund : 3=∑ j ∈ C,excess N X 25 1 j)
    (s : cnt N F C ≤ 23) : False := by
  obtain ⟨x,hx,e⟩ := h
  rw [← fromGraph_row N hx] at e
  subst Y
  obtain ⟨W,inst,D,q,v,eq,w⟩ := Pecan.packet P O hi di s fund
  let M := P.core
  have rate := P.rate
  obtain ⟨sys,size,L,en⟩ := initial M rate
  have n : (Packet617.row (fromGraph N) X x).card=25+1 := by
    rw [← O.whole,card_union_of_disjoint O.sides]
    have := O.size
    have := O.count
    omega
  have count : (∑ _j ∈ Packet617.row (fromGraph N) X x,δ) = 1+(↑(1:ℕ):ℝ)*δ := by
    rw [sum_const,nsmul_eq_mul,n,Nat.cast_add,add_mul,rate]
  have valid : price 25 1 0x12a2e 0x61a80 0x1d30a8 := by decide +kernel
  have sub := Pecan.save v.toReady (q.cut (Sprig.ready P.pd v) δ P.ud) O.cl O.sides hi
  refine lead cert sys ((Initial.density M.pal (by decide) rate).box X)
    (Sharp.Gap.one _) (Iris.root M P.pd rate) pa p rate en L size hx count rfl valid v ?_
      (Pecan.early _ _) sub ?_
  · rw [scale_total,eq]
    norm_num [Wall.unit]
    ring
  rw [show Wall.unit 0x61a80=4 by norm_num [Wall.unit],sub_self,zero_mul,zero_add]
  have e : (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
      (surplus (fromGraph N) X (fun _ => δ) ((↑(1:ℕ):ℝ)*δ)) =
      (D.scale δ).margin (Packet617.row (fromGraph N) X x) (fun _ => δ)
        (fun i => δ*excess N X 25 1 i) := by
    exact sum_congr rfl fun i hi => by rw [excess_eq rate (row_sub _ _ _ hi)]
  rw [e,mul_comm (Wall.unit 0x1d30a8),show Wall.unit 0x1d30a8=19.13 by norm_num [Wall.unit]]
  exact (mul_le_mul_of_nonneg_left w (sq_nonneg δ)).trans_eq (Pecan.scale_value ..)

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 24 ≤ r) (ur : r < 35) : False := by
  by_cases w : 27 ≤ r
  · exact Ash.impossible c₄ c₅ M w ur
  have lo := M.lo
  have rp : (24:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  refine Larch.run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) ?_ (Larch.checked hr (by omega) loz gap)
  intro rf zf
  subst r Z
  intro _ _ _ _
  exact rescue (Tundra.certify c₄ c₅) ⟨ld,ud⟩ (by omega)

theorem twentyFour (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 24 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur



end Tundra

end
end Packet617

end Bounty

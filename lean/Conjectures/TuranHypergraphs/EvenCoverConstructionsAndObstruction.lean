import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace TuranEven
open Finset

abbrev V (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (V n)
variable {n m : ℕ} {A B C D e S : V n}

def mix (A B : V n) : Fam n :=
  (A.powersetCard 2 ×ˢ B).image (fun t => insert t.2 t.1)

def piece (A B : V n) : Fam n :=
  ((A ∪ B).powersetCard 3).filter (fun e => 2 ≤ (e ∩ A).card)

def covers (F : Fam n) : Prop :=
  ∀ S ∈ (univ : V n).powersetCard 5, ∃ e ∈ F, e ⊆ S

lemma sizeSum (ab : Disjoint A B) (sub : S ⊆ A ∪ B) :
    (S ∩ A).card + (S ∩ B).card = S.card := by
  rw [← card_union_of_disjoint (ab.mono
        (show S ∩ A ⊆ A from inter_subset_right)
        (show S ∩ B ⊆ B from inter_subset_right)), ← inter_union_distrib_left,
        inter_eq_left.mpr sub]

lemma mixMem (ab : Disjoint A B) :
    e ∈ mix A B ↔ e ⊆ A ∪ B ∧ e.card = 3 ∧ (e ∩ A).card = 2 := by
  constructor
  · intro h
    obtain ⟨⟨u,b⟩,hub,rfl⟩ := mem_image.mp h
    simp only [mem_product,mem_powersetCard] at hub
    obtain ⟨⟨hu,cu⟩,hb⟩ := hub
    have ba := disjoint_left.mp ab.symm hb
    have t : insert b u ∩ A = u := by
      ext z
      simp only [mem_inter,mem_insert]
      exact ⟨fun hz => hz.1.resolve_left (by rintro rfl; exact ba hz.2),
        fun hz => ⟨Or.inr hz,hu hz⟩⟩
    refine ⟨insert_subset_iff.mpr ⟨mem_union.mpr (.inr hb),hu.trans subset_union_left⟩,?_,?_⟩
    · rw [card_insert_of_notMem (fun h' => ba (hu h')),cu]
    · rw [t,cu]
  · rintro ⟨hs,hc,ha⟩
    have hb : (e ∩ B).card = 1 := by have := sizeSum ab hs; omega
    obtain ⟨b,hb⟩ := card_eq_one.mp hb
    have bm := mem_inter.mp (show b ∈ e ∩ B by rw [hb]; simp)
    refine mem_image.mpr ⟨(e ∩ A,b),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,ha⟩,bm.2⟩,?_⟩
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨bm.1,inter_subset_left⟩)
    change e.card ≤ (insert b (e ∩ A)).card
    rw [hc,card_insert_of_notMem (fun h' => disjoint_left.mp ab.symm bm.2 (mem_inter.mp h').2),ha]

lemma mixCount (ab : Disjoint A B) :
    (mix A B).card = A.card.choose 2 * B.card := by
  unfold mix
  rw [card_image_of_injOn]
  · simp only [card_product,card_powersetCard]
  · rintro ⟨u,b⟩ hu ⟨v,c⟩ hv he
    simp only [mem_coe,mem_product,mem_powersetCard] at hu hv
    change insert b u = insert c v at he
    have bc : b = c := by
      have hb : b ∈ insert c v := he ▸ mem_insert_self b u
      exact (mem_insert.mp hb).resolve_right (fun h => disjoint_left.mp ab.symm hu.2 (hv.1.1 h))
    subst c
    have x := congrArg (fun s : V n => s.erase b) he
    have ba := disjoint_left.mp ab.symm hu.2
    have bu : b ∉ u := fun h => ba (hu.1.1 h)
    have bv : b ∉ v := fun h => ba (hv.1.1 h)
    simp [bu,bv] at x
    exact Prod.ext x rfl

lemma pieceMem :
    e ∈ piece A B ↔ (e ⊆ A ∪ B ∧ e.card = 3) ∧ 2 ≤ (e ∩ A).card := by
  simp only [piece,mem_filter,mem_powersetCard]

lemma pieceCount (ab : Disjoint A B) :
    (piece A B).card = A.card.choose 3 + A.card.choose 2 * B.card := by
  have eq : piece A B = A.powersetCard 3 ∪ mix A B := by
    ext e
    rw [pieceMem,mem_union,mem_powersetCard,mixMem ab]
    constructor
    · rintro ⟨⟨hs,he⟩,ha⟩
      by_cases hx : (e ∩ A).card = 2
      · exact .inr ⟨hs,he,hx⟩
      have hh := eq_of_subset_of_card_le (show e ∩ A ⊆ e from inter_subset_left) (by omega)
      exact .inl ⟨hh ▸ (show e ∩ A ⊆ A from inter_subset_right),he⟩
    · rintro (⟨hs,he⟩|⟨hs,he,ha⟩)
      · exact ⟨⟨hs.trans subset_union_left,he⟩,by rw [inter_eq_left.mpr hs,he]; decide⟩
      · exact ⟨⟨hs,he⟩,ha.ge⟩
  have hd : Disjoint (A.powersetCard 3) (mix A B) := by
    apply disjoint_left.mpr
    intro e he hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hh := ((mixMem ab).mp hx).2.2
    rw [inter_eq_left.mpr hs,hc] at hh
    contradiction
  rw [eq,card_union_of_disjoint hd,card_powersetCard,mixCount ab]

lemma sep (ac : Disjoint A C) : Disjoint (piece A B) (piece C D) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨⟨_,hc⟩,ha⟩ := pieceMem.mp he
  have hb := (pieceMem.mp hf).2
  have hu := card_le_card (show (e ∩ A) ∪ (e ∩ C) ⊆ e from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint (ac.mono inter_subset_right inter_subset_right)] at hu
  omega

lemma both (ab : Disjoint A B) : piece A B ∪ piece B A = (A ∪ B).powersetCard 3 := by
  ext e
  rw [mem_union,pieceMem,pieceMem,mem_powersetCard,union_comm B A]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    have := sizeSum ab h.1
    by_cases ha : 2 ≤ (e ∩ A).card
    · exact Or.inl ⟨h,ha⟩
    · exact Or.inr ⟨h,by have := h.2; omega⟩


lemma halves {U : V n} (hs : U.card = 2*m) :
    ∃ A B : V n, A.card = m ∧ B.card = m ∧ Disjoint A B ∧ A ∪ B = U := by
  obtain ⟨A,sub,ca⟩ := exists_subset_card_eq (s := U) (n := m) (by omega)
  refine ⟨A,U \ A,ca,?_,?_,?_⟩
  · rw [card_sdiff_of_subset sub,hs,ca]; omega
  · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  · rw [union_comm,sdiff_union_of_subset sub]

def twin (A B : V n) := A.powersetCard 3 ∪ B.powersetCard 3

lemma twinCover (ab : Disjoint A B) (un : A ∪ B = univ) : covers (twin A B) := by
  intro S hS
  obtain ⟨ss,cs⟩ := mem_powersetCard.mp hS
  have eq := sizeSum ab (show S ⊆ A ∪ B by rw [un]; exact ss)
  by_cases ha : 3 ≤ (S ∩ A).card
  · obtain ⟨e,h,c⟩ := exists_subset_card_eq ha
    exact ⟨e,mem_union.mpr (.inl (mem_powersetCard.mpr ⟨h.trans inter_subset_right,c⟩)),
      h.trans inter_subset_left⟩
  · obtain ⟨e,h,c⟩ := exists_subset_card_eq (show 3 ≤ (S ∩ B).card by omega)
    exact ⟨e,mem_union.mpr (.inr (mem_powersetCard.mpr ⟨h.trans inter_subset_right,c⟩)),
      h.trans inter_subset_left⟩

lemma twinSize (ab : Disjoint A B) :
    (twin A B).card = A.card.choose 3 + B.card.choose 3 := by
  have dis : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact disjoint_left.mp ab (ha hx) ((mem_powersetCard.mp hf).1 hx)
  rw [twin,card_union_of_disjoint dis,card_powersetCard,card_powersetCard]

lemma twinSub : twin A B ⊆ (univ : V n).powersetCard 3 := by
  intro e he
  rcases mem_union.mp he with ha|hb
  · exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ha).2⟩
  · exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hb).2⟩

lemma balanced (m : ℕ) : ∃ F : Fam (2*m),
    (∀ e ∈ F, e.card = 3) ∧
    (∀ S : V (2*m), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) ∧
    F.card = m ^ 2 * (m - 1) := by
  obtain ⟨U,W,cu,cw,d,u⟩ := halves (m := m) (U := (univ : V (2*m))) (by simp)
  let F := mix U W ∪ mix W U
  have dis : Disjoint (mix U W) (mix W U) := by
    apply disjoint_left.mpr
    intro e h1 h2
    obtain ⟨hs,hc,ha⟩ := (mixMem d).mp h1
    have hb := ((mixMem d.symm).mp h2).2.2
    have := sizeSum d hs
    omega
  refine ⟨F,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact ((mixMem d).mp h).2.1
    · exact ((mixMem d.symm).mp h).2.1
  · intro S hS sub
    obtain ⟨e,he,se⟩ := twinCover d u S (mem_powersetCard.mpr ⟨subset_univ _,hS⟩)
    have c := (mem_powersetCard.mp (twinSub he)).2
    have sum := sizeSum d (show e ⊆ U ∪ W by rw [u];exact subset_univ _)
    have either : (e ∩ U).card = 3 ∨ (e ∩ W).card = 3 := by
      rcases mem_union.mp he with h | h
      · left;rw [inter_eq_left.mpr (mem_powersetCard.mp h).1,c]
      · right;rw [inter_eq_left.mpr (mem_powersetCard.mp h).1,c]
    rcases mem_union.mp (sub (mem_powersetCard.mpr ⟨se,c⟩)) with h | h
    · have := ((mixMem d).mp h).2.2; omega
    · have := ((mixMem d.symm).mp h).2.2; omega
  · have aux := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at aux
    unfold F
    rw [card_union_of_disjoint dis,mixCount d,mixCount d.symm,cu,cw,
      ← Nat.two_mul, ← Nat.mul_assoc,Nat.mul_comm 2,aux,pow_two,
      Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (m-1) m]


lemma pieceCov (ab : Disjoint A B) (ha : 2 ≤ (S ∩ A).card)
    (hb : 3 ≤ (S ∩ A).card + (S ∩ B).card) : ∃ e ∈ piece A B, e ⊆ S := by
  obtain ⟨t,st,ct⟩ := exists_subset_card_eq ha
  have cu : 3 ≤ (S ∩ (A ∪ B)).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint (ab.mono inter_subset_right inter_subset_right)]
    exact hb
  have su : t ⊆ S ∩ (A ∪ B) := by
    rw [inter_union_distrib_left]; exact st.trans subset_union_left
  obtain ⟨e,te,eu,ce⟩ := exists_subsuperset_card_eq su (by omega : t.card ≤ 3) cu
  have ta : t ⊆ e ∩ A := subset_inter te (st.trans inter_subset_right)
  exact ⟨e,pieceMem.mpr ⟨⟨eu.trans inter_subset_right,ce⟩,
    by rw [← ct]; exact card_le_card ta⟩, eu.trans inter_subset_left⟩

structure Four (A B C D : V n) (m : ℕ) : Prop where
  a : A.card = m
  b : B.card = m
  c : C.card = m
  d : D.card = m
  ab : Disjoint A B
  cd : Disjoint C D
  half : Disjoint (A ∪ B) (C ∪ D)
  full : (A ∪ B) ∪ (C ∪ D) = univ

lemma Four.ac (h : Four A B C D m) : Disjoint A C :=
  h.half.mono subset_union_left subset_union_left
lemma Four.bc (h : Four A B C D m) : Disjoint B C :=
  h.half.mono subset_union_right subset_union_left
lemma Four.da (h : Four A B C D m) : Disjoint D A :=
  h.half.symm.mono subset_union_right subset_union_left
lemma Four.db (h : Four A B C D m) : Disjoint D B :=
  h.half.symm.mono subset_union_right subset_union_right

lemma fourSplit (m : ℕ) : ∃ A B C D : V (4*m), Four A B C D m := by
  obtain ⟨U,W,cu,cw,dis,full⟩ := halves (m := 2*m) (U := (univ : V (4*m))) (by simp;omega)
  obtain ⟨A,B,a,b,ab,rfl⟩ := halves cu
  obtain ⟨C,D,c,d,cd,rfl⟩ := halves cw
  exact ⟨A,B,C,D,⟨a,b,c,d,ab,cd,dis,full⟩⟩

def cycle (A B C D : V n) : Fam n :=
  (piece A B ∪ piece B C) ∪ (piece C D ∪ piece D A)

lemma Four.cycleSize (h : Four A B C D m) :
    (cycle A B C D).card = 2 * (2 * m).choose 3 := by
  have sum : (piece A B).card + (piece B A).card = (2*m).choose 3 := by
    rw [← card_union_of_disjoint (sep h.ab),both h.ab,card_powersetCard,
      card_union_of_disjoint h.ab,h.a,h.b,Nat.two_mul]
  have dis : Disjoint (piece A B ∪ piece B C) (piece C D ∪ piece D A) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep h.ac,sep h.da.symm⟩,
      disjoint_union_right.mpr ⟨sep h.bc,sep h.db.symm⟩⟩
  rw [cycle,card_union_of_disjoint dis,card_union_of_disjoint (sep h.ab),
    card_union_of_disjoint (sep h.cd),pieceCount h.ab,pieceCount h.bc,
    pieceCount h.cd,pieceCount h.da,h.a,h.b,h.c,h.d]
  rw [pieceCount h.ab,pieceCount h.ab.symm,h.a,h.b] at sum
  omega

lemma Four.cycleCover (h : Four A B C D m) : covers (cycle A B C D) := by
  intro S hs
  have cs := (mem_powersetCard.mp hs).2
  have t := sizeSum h.half (S := S) (by rw [h.full]; exact subset_univ _)
  rw [inter_union_distrib_left,inter_union_distrib_left,
    card_union_of_disjoint (h.ab.mono inter_subset_right inter_subset_right),
    card_union_of_disjoint (h.cd.mono inter_subset_right inter_subset_right)] at t
  have alt : (2 ≤ (S ∩ A).card ∧ 3 ≤ (S ∩ A).card + (S ∩ B).card) ∨
      (2 ≤ (S ∩ B).card ∧ 3 ≤ (S ∩ B).card + (S ∩ C).card) ∨
      (2 ≤ (S ∩ C).card ∧ 3 ≤ (S ∩ C).card + (S ∩ D).card) ∨
      (2 ≤ (S ∩ D).card ∧ 3 ≤ (S ∩ D).card + (S ∩ A).card) := by omega
  simp only [cycle,mem_union]
  rcases alt with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · obtain ⟨e,he,es⟩ := pieceCov h.ab p q; exact ⟨e,.inl (.inl he),es⟩
  · obtain ⟨e,he,es⟩ := pieceCov h.bc p q; exact ⟨e,.inl (.inr he),es⟩
  · obtain ⟨e,he,es⟩ := pieceCov h.cd p q; exact ⟨e,.inr (.inl he),es⟩
  · obtain ⟨e,he,es⟩ := pieceCov h.da p q; exact ⟨e,.inr (.inr he),es⟩

lemma cycleSub : cycle A B C D ⊆ (univ : V n).powersetCard 3 := by
  intro e he
  simp only [cycle,mem_union] at he
  refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
  rcases he with (h|h)|(h|h) <;> exact (pieceMem.mp h).1.2


lemma twinClosure (dis : Disjoint A B) (σ : Equiv.Perm (Fin n)) {U W T : V n}
    (u : U ∈ (twin A B).image (fun v => v.image σ))
    (w : W ∈ (twin A B).image (fun v => v.image σ)) (meet : ¬ Disjoint U W)
    (t : T ⊆ U ∪ W) (ct : T.card = 3) :
    T ∈ (twin A B).image (fun v => v.image σ) := by
  obtain ⟨P,pm,rfl⟩ := mem_image.mp u
  obtain ⟨Q,qm,rfl⟩ := mem_image.mp w
  have nd : ¬ Disjoint P Q := by
    intro d
    apply meet
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hy
    exact disjoint_left.mp d ha (σ.injective he ▸ hb)
  have side : P ∪ Q ⊆ A ∨ P ∪ Q ⊆ B := by
    simp only [twin,mem_union,mem_powersetCard] at pm qm
    rcases pm with ⟨pa,_⟩|⟨pb,_⟩ <;> rcases qm with ⟨qa,_⟩|⟨qb,_⟩
    · exact .inl (union_subset pa qa)
    · exact False.elim (nd (dis.mono pa qb))
    · exact False.elim (nd (dis.symm.mono pb qa))
    · exact .inr (union_subset pb qb)
  have pre : (T.image σ.symm).image σ = T := by
    rw [image_image]; simp
  have sb : T.image σ.symm ⊆ P ∪ Q := by
    apply (image_subset_image_iff σ.injective).mp
    rw [pre,image_union]
    exact t
  have cpre : (T.image σ.symm).card = 3 := by rw [card_image_of_injective _ σ.symm.injective,ct]
  refine mem_image.mpr ⟨T.image σ.symm,?_,pre⟩
  rcases side with h|h
  · exact mem_union.mpr (.inl (mem_powersetCard.mpr ⟨sb.trans h,cpre⟩))
  · exact mem_union.mpr (.inr (mem_powersetCard.mpr ⟨sb.trans h,cpre⟩))

lemma Four.different (h : Four A B C D m) (hm : 2 ≤ m) :
    ¬ ∃ σ : Equiv.Perm (Fin n), cycle A B C D =
      (twin (A ∪ B) (C ∪ D)).image (fun e => e.image σ) := by
  rintro ⟨σ,eq⟩
  obtain ⟨u,ua,cu⟩ := exists_subset_card_eq (show 2 ≤ A.card by rw [h.a];exact hm)
  obtain ⟨v,vb,cv⟩ := exists_subset_card_eq (show 2 ≤ B.card by rw [h.b];exact hm)
  obtain ⟨x,xu⟩ := card_pos.mp (show 0 < u.card by omega)
  obtain ⟨y,yv⟩ := card_pos.mp (show 0 < v.card by omega)
  obtain ⟨z,zc⟩ := card_pos.mp (show 0 < C.card by rw [h.c];omega)
  have xa := ua xu
  have yb := vb yv
  have one : insert y u ∈ cycle A B C D := by
    have mm : insert y u ∈ mix A B :=
      mem_image.mpr ⟨(u,y),mem_product.mpr ⟨mem_powersetCard.mpr ⟨ua,cu⟩,yb⟩,rfl⟩
    obtain ⟨s,c,i⟩ := (mixMem h.ab).mp mm
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (pieceMem.mpr ⟨⟨s,c⟩,i.ge⟩))))
  have two : insert z v ∈ cycle A B C D := by
    have mm : insert z v ∈ mix B C :=
      mem_image.mpr ⟨(v,z),mem_product.mpr ⟨mem_powersetCard.mpr ⟨vb,cv⟩,zc⟩,rfl⟩
    obtain ⟨s,c,i⟩ := (mixMem h.bc).mp mm
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (pieceMem.mpr ⟨⟨s,c⟩,i.ge⟩))))
  have meet : ¬ Disjoint (insert y u) (insert z v) :=
    fun d => disjoint_left.mp d (mem_insert_self y u) (mem_insert_of_mem yv)
  have sub : ({x,y,z} : V n) ⊆ insert y u ∪ insert z v := by
    simp [insert_subset_iff,xu]
  have xy : x ≠ y := by rintro rfl; exact disjoint_left.mp h.ab xa yb
  have xz : x ≠ z := by rintro rfl; exact disjoint_left.mp h.ac xa zc
  have yz : y ≠ z := by rintro rfl; exact disjoint_left.mp h.bc yb zc
  have ct : ({x,y,z} : V n).card = 3 := by simp [xy,xz,yz]
  rw [eq] at one two
  have bad := twinClosure h.half σ one two meet sub ct
  rw [← eq] at bad
  have fail : ∀ E F : V n, ∀ t ∈ ({x,y,z} : V n), t ∉ E → t ∉ F →
      ({x,y,z} : V n) ∉ piece E F := by
    intro E F t ht te tf he
    exact (mem_union.mp ((pieceMem.mp he).1.1 ht)).elim te tf
  simp only [cycle,mem_union] at bad
  rcases bad with (b|b)|(b|b)
  · exact fail A B z (by simp) (disjoint_left.mp h.ac.symm zc) (disjoint_left.mp h.bc.symm zc) b
  · exact fail B C x (by simp) (disjoint_left.mp h.ab xa) (disjoint_left.mp h.ac xa) b
  · exact fail C D x (by simp) (disjoint_left.mp h.ac xa) (disjoint_left.mp h.da.symm xa) b
  · exact fail D A y (by simp) (disjoint_left.mp h.db.symm yb) (disjoint_left.mp h.ab.symm yb) b


def lines : Fam 9 := {{0,1,2},{3,4,5},{6,7,8},{0,3,6},{1,4,7},{2,5,8},
  {0,4,8},{1,5,6},{2,3,7},{0,5,7},{1,3,8},{2,4,6}}

set_option maxHeartbeats 3000000 in
lemma affine : lines ⊆ (univ : V 9).powersetCard 3 ∧ covers lines ∧ lines.card = 12 := by
  unfold covers
  decide +kernel

end TuranEven
open TuranEven Finset

theorem Conjectures.TuranHypergraphs.EvenCoverConstructionsAndObstruction : (by
  classical
  exact
    (∀ n : ℕ, ∃ F : Finset (Finset (Fin (2 * n))),
      (∀ e ∈ F, e.card = 3) ∧
      (∀ S : Finset (Fin (2 * n)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) ∧
      F.card = n ^ 2 * (n - 1)) ∧
    (∀ m : ℕ, 2 ≤ m → ∃ C1 C2 : Finset (Finset (Fin (4 * m))),
      C1 ⊆ (Finset.univ : Finset (Fin (4 * m))).powersetCard 3 ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (4 * m))).powersetCard 5, ∃ e ∈ C1, e ⊆ S) ∧
      C1.card = 2 * (2 * m).choose 3 ∧
      C2 ⊆ (Finset.univ : Finset (Fin (4 * m))).powersetCard 3 ∧
      (∀ S ∈ (Finset.univ : Finset (Fin (4 * m))).powersetCard 5, ∃ e ∈ C2, e ⊆ S) ∧
      C2.card = 2 * (2 * m).choose 3 ∧
      ¬ ∃ σ : Equiv.Perm (Fin (4 * m)), C2 = C1.image (fun e => e.image σ)) ∧
    (∃ C : Finset (Finset (Fin 9)),
      C ⊆ (Finset.univ : Finset (Fin 9)).powersetCard 3 ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5, ∃ e ∈ C, e ⊆ S) ∧
      C.card = 12)) := by
  refine ⟨balanced,?_,⟨lines,affine⟩⟩
  intro m hm
  obtain ⟨A,B,C,D,h⟩ := fourSplit m
  refine ⟨twin (A ∪ B) (C ∪ D),cycle A B C D,twinSub,twinCover h.half h.full,?_,
    cycleSub,h.cycleCover,h.cycleSize,h.different hm⟩
  rw [twinSize h.half,card_union_of_disjoint h.ab,card_union_of_disjoint h.cd,
      h.a,h.b,h.c,h.d,Nat.two_mul,Nat.two_mul m]



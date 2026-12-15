import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
namespace TuranSharp
open Finset


variable {n : ℕ}
abbrev V (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (V n)

def merge (t : V n × V n × V n) := t.1 ∪ t.2.1 ∪ t.2.2

def box (A B C : V n) (i j k : ℕ) : Fam n :=
  (A.powersetCard i ×ˢ (B.powersetCard j ×ˢ C.powersetCard k)).image merge

structure Parts (A B C : V n) : Prop where
  ab : Disjoint A B
  bc : Disjoint B C
  ca : Disjoint C A
  all : A ∪ B ∪ C = univ

variable {A B C : V n}

lemma Parts.count (h : Parts A B C) (e : V n) :
    (e ∩ A).card + (e ∩ B).card + (e ∩ C).card = e.card := by
  have d1 : Disjoint (e ∩ A) (e ∩ B) := h.ab.mono inter_subset_right inter_subset_right
  have d2 : Disjoint ((e ∩ A) ∪ (e ∩ B)) (e ∩ C) :=
    disjoint_union_left.mpr ⟨h.ca.symm.mono inter_subset_right inter_subset_right,
      h.bc.mono inter_subset_right inter_subset_right⟩
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2,
    ← inter_union_distrib_left, ← inter_union_distrib_left, h.all, inter_univ]

lemma Parts.recover (h : Parts A B C) {i j k : ℕ} {t : V n × V n × V n}
    (ht : t ∈ A.powersetCard i ×ˢ (B.powersetCard j ×ˢ C.powersetCard k)) :
    (merge t ∩ A = t.1) ∧ (merge t ∩ B = t.2.1) ∧ (merge t ∩ C = t.2.2) := by
  obtain ⟨u,v,w⟩ := t
  simp only [mem_product,mem_powersetCard] at ht
  obtain ⟨⟨ua,_⟩,⟨vb,_⟩,wc,_⟩ := ht
  have ab := disjoint_left.mp h.ab
  have bc := disjoint_left.mp h.bc
  have ca := disjoint_left.mp h.ca
  simp only [subset_iff] at ua vb wc
  refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [merge,mem_inter,mem_union] <;> grind

lemma Parts.boxCard (h : Parts A B C) (i j k : ℕ) :
    (box A B C i j k).card =
      A.card.choose i * (B.card.choose j * C.card.choose k) := by
  unfold box
  rw [card_image_of_injOn]
  · simp only [card_product,card_powersetCard]
  · intro t ht u hu he
    obtain ⟨a,b,c⟩ := h.recover (mem_coe.mp ht)
    obtain ⟨d,e,f⟩ := h.recover (mem_coe.mp hu)
    rw [he] at a b c
    exact Prod.ext (a.symm.trans d) (Prod.ext (b.symm.trans e) (c.symm.trans f))

lemma Parts.shape (h : Parts A B C) {i j k : ℕ} {e : V n} (he : e ∈ box A B C i j k) :
    (e ∩ A).card = i ∧ (e ∩ B).card = j ∧ (e ∩ C).card = k := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  obtain ⟨a,b,c⟩ := h.recover ht
  rw [a,b,c]
  simp only [mem_product,mem_powersetCard] at ht
  exact ⟨ht.1.2,ht.2.1.2,ht.2.2.2⟩

lemma Parts.sep (h : Parts A B C) {i j k u v w : ℕ}
    (hne : ¬ (i = u ∧ j = v ∧ k = w)) :
    Disjoint (box A B C i j k) (box A B C u v w) := by
  apply disjoint_left.mpr
  intro e h1 h2
  obtain ⟨a,b,c⟩ := h.shape h1
  obtain ⟨d,f,g⟩ := h.shape h2
  exact hne ⟨a.symm.trans d,b.symm.trans f,c.symm.trans g⟩

def cyclic (A B C : V n) := box A B C 1 1 1 ∪ box A B C 2 1 0 ∪
  box A B C 0 2 1 ∪ box A B C 1 0 2

def good (a b c : ℕ) := (a=1 ∧ b=1 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) ∨
  (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2)

lemma Parts.valid (h : Parts A B C) {e : V n} (he : e ∈ cyclic A B C) :
    good (e ∩ A).card (e ∩ B).card (e ∩ C).card := by
  simp only [cyclic,mem_union] at he
  rcases he with ((h1 | h2) | h3) | h4
  · exact .inl (h.shape h1)
  · exact .inr (.inl (h.shape h2))
  · exact .inr (.inr (.inl (h.shape h3)))
  · exact .inr (.inr (.inr (h.shape h4)))


lemma Parts.card (h : Parts A B C) {m : ℕ}
    (ha : A.card = m) (hb : B.card = m) (hc : C.card = m) :
    2 * (cyclic A B C).card = m ^ 2 * (5 * m - 3) := by
  unfold cyclic
  have d1 : Disjoint (box A B C 1 1 1) (box A B C 2 1 0) := h.sep (by decide)
  have d2 : Disjoint (box A B C 1 1 1 ∪ box A B C 2 1 0) (box A B C 0 2 1) :=
    disjoint_union_left.mpr ⟨h.sep (by decide),h.sep (by decide)⟩
  have d3 : Disjoint (box A B C 1 1 1 ∪ box A B C 2 1 0 ∪ box A B C 0 2 1)
      (box A B C 1 0 2) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h.sep (by decide),h.sep (by decide)⟩,
      h.sep (by decide)⟩
  rw [card_union_of_disjoint d3,card_union_of_disjoint d2,card_union_of_disjoint d1]
  simp only [h.boxCard,ha,hb,hc,Nat.choose_one_right,Nat.choose_zero_right,
      Nat.one_mul,Nat.mul_one]
  have eq : 2 * (m.choose 2 * m) = m * (m * m) - m * m := by
    have aux := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at aux
    rw [← Nat.mul_assoc,Nat.mul_comm 2,aux,Nat.mul_sub_left_distrib, Nat.mul_one,
        Nat.sub_mul, Nat.mul_assoc]
  rw [Nat.mul_comm m (m.choose 2),pow_two,Nat.mul_sub_left_distrib,
      ← Nat.mul_assoc (m*m) 5 m,Nat.mul_comm (m*m) 5,Nat.mul_assoc 5, Nat.mul_assoc m m m]
  have mn : m*m ≤ m*(m*m) := by
    rw [← Nat.mul_assoc]
    by_cases e : m = 0
    · simp [e]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)
  omega


lemma Parts.triples (h : Parts A B C) (e : V n) (he : e ∈ cyclic A B C) : e.card = 3 := by
  have g := h.valid he
  have ha := h.count e
  unfold good at g
  rcases g with g | g | g | g <;> omega

lemma Parts.free (h : Parts A B C) (S : V n) (hs : S.card = 4) :
    ¬ S.powersetCard 3 ⊆ cyclic A B C := by
  intro sub
  have hx : ∀ x ∈ S, good ((S ∩ A).erase x).card ((S ∩ B).erase x).card ((S ∩ C).erase x).card := by
    intro x hm
    have e := h.valid (sub (mem_powersetCard.mpr
      ⟨erase_subset x S,by rw [card_erase_of_mem hm,hs]⟩))
    rw [erase_inter,erase_inter,erase_inter] at e
    exact e
  have a : 0 < (S ∩ A).card → good ((S ∩ A).card - 1) (S ∩ B).card (S ∩ C).card := by
    intro hp
    obtain ⟨x,hm⟩ := card_pos.mp hp
    obtain ⟨xs,xa⟩ := mem_inter.mp hm
    have t := hx x xs
    rw [card_erase_of_mem hm,erase_eq_of_notMem (show x ∉ S ∩ B from fun z => disjoint_left.mp h.ab xa (mem_inter.mp z).2),
        erase_eq_of_notMem (show x ∉ S ∩ C from fun z => disjoint_left.mp h.ca.symm xa (mem_inter.mp z).2)] at t
    exact t
  have b : 0 < (S ∩ B).card → good (S ∩ A).card ((S ∩ B).card - 1) (S ∩ C).card := by
    intro hp
    obtain ⟨x,hm⟩ := card_pos.mp hp
    obtain ⟨xs,xb⟩ := mem_inter.mp hm
    have t := hx x xs
    rw [card_erase_of_mem hm,erase_eq_of_notMem (show x ∉ S ∩ A from fun z => disjoint_left.mp h.ab.symm xb (mem_inter.mp z).2),
        erase_eq_of_notMem (show x ∉ S ∩ C from fun z => disjoint_left.mp h.bc xb (mem_inter.mp z).2)] at t
    exact t
  have c : 0 < (S ∩ C).card → good (S ∩ A).card (S ∩ B).card ((S ∩ C).card - 1) := by
    intro hp
    obtain ⟨x,hm⟩ := card_pos.mp hp
    obtain ⟨xs,xc⟩ := mem_inter.mp hm
    have t := hx x xs
    rw [card_erase_of_mem hm,erase_eq_of_notMem (show x ∉ S ∩ A from fun z => disjoint_left.mp h.ca xc (mem_inter.mp z).2),
        erase_eq_of_notMem (show x ∉ S ∩ B from fun z => disjoint_left.mp h.bc.symm xc (mem_inter.mp z).2)] at t
    exact t
  have count := h.count S
  unfold good at a b c
  omega

lemma splitInto (m : ℕ) : ∃ A B C : V (3*m), Parts A B C ∧ A.card = m ∧ B.card = m ∧ C.card = m := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : V (3*m))) (n := m) (by simp; omega)
  obtain ⟨B,bm,hb⟩ := exists_subset_card_eq (s := Aᶜ) (n := m) (by rw [card_compl,ha]; simp; omega)
  have ab : Disjoint A B := disjoint_left.mpr (fun _ hx hy => mem_compl.mp (bm hy) hx)
  refine ⟨A,B,(A ∪ B)ᶜ,⟨ab,?_,?_,?_⟩,ha,hb,?_⟩
  · exact disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (mem_union.mpr (.inr hx))
  · exact disjoint_left.mpr fun _ hx hy => mem_compl.mp hx (mem_union.mpr (.inl hy))
  · ext; simp; grind
  · rw [card_compl,card_union_of_disjoint ab,ha,hb]
    simp
    omega

abbrev V9 := Finset (Fin 9)
abbrev F9 := Finset V9

def keep (z : ℕ) (e : V9) := z.testBit (∑ i ∈ e, 2^i.val)
def net (z : ℕ) := (univ : V9).powersetCard 3 |>.filter (fun e => keep z e)
def clean (z : ℕ) : Prop :=
  ∀ S ∈ (univ : V9).powersetCard 4, ∃ e ∈ S.powersetCard 3, keep z e = false

def leftWord : ℕ := 866844136320678542717130629724253116867284006262525016979843049825032109444333628782742046519903357645647481561180160
def rightWord : ℕ := 10953757722597665221060564895361018250908411709812173471919344755031744741352682488621471380537621424823822559914518528

def one := net leftWord
def two := net rightWord

def coDeg (F : F9) (p q : Fin 9) := (F.filter (fun e => p ∈ e ∧ q ∈ e)).card

lemma tri (z : ℕ) : ∀ e ∈ net z, e.card = 3 :=
  fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma freeOf (z : ℕ) (h : clean z) (S : V9) (hs : S.card = 4) :
    ¬ S.powersetCard 3 ⊆ net z := by
  obtain ⟨e,he,hn⟩ := h S (mem_powersetCard.mpr ⟨subset_univ _,hs⟩)
  intro sub
  have he' : keep z e = true := (mem_filter.mp (sub he)).2
  rw [hn] at he'
  contradiction

set_option maxHeartbeats 2000000 in
lemma leftFree : clean leftWord := by
  unfold clean
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma rightFree : clean rightWord := by
  unfold clean
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma cardData : one.card = 54 ∧ two.card = 54 ∧ coDeg two 0 1 = 4 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma pairData : ∀ p q, coDeg one p q ≠ 4 := by
  decide +kernel

lemma permCo (F : F9) (σ : Equiv.Perm (Fin 9)) (p q : Fin 9) :
    coDeg (F.image (fun e => e.image σ)) p q = coDeg F (σ.symm p) (σ.symm q) := by
  unfold coDeg
  rw [filter_image,card_image_of_injective _ (image_injective σ.injective)]
  congr 1
  apply filter_congr
  intro e _
  simp [mem_image, ← σ.eq_symm_apply]

lemma apart : ¬ ∃ σ : Equiv.Perm (Fin 9), two = one.image (fun e => e.image σ) := by
  rintro ⟨σ,h⟩
  have ht := cardData.2.2
  rw [h,permCo] at ht
  exact pairData _ _ ht

end TuranSharp
open TuranSharp Finset

theorem Conjectures.TuranHypergraphs.TetrahedronSharpConstructions : (by
  classical
  exact
    (∀ n : ℕ, ∃ F : Finset (Finset (Fin (3 * n))),
      (∀ e ∈ F, e.card = 3) ∧
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) ∧
      2 * F.card = n ^ 2 * (5 * n - 3)) ∧
    (∃ F1 F2 : Finset (Finset (Fin 9)),
      (∀ e ∈ F1, e.card = 3) ∧
      (∀ S : Finset (Fin 9), S.card = 4 → ¬ S.powersetCard 3 ⊆ F1) ∧
      F1.card = 54 ∧
      (∀ e ∈ F2, e.card = 3) ∧
      (∀ S : Finset (Fin 9), S.card = 4 → ¬ S.powersetCard 3 ⊆ F2) ∧
      F2.card = 54 ∧
      ¬ ∃ σ : Equiv.Perm (Fin 9), F2 = F1.image (fun e => e.image σ))) := by
  constructor
  · intro n
    obtain ⟨A,B,C,h,ha,hb,hc⟩ := splitInto n
    exact ⟨cyclic A B C,h.triples,h.free,h.card ha hb hc⟩
  · exact ⟨one,two,tri leftWord,freeOf leftWord leftFree,cardData.1,
      tri rightWord,freeOf rightWord rightFree,cardData.2.1,apart⟩

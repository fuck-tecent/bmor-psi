import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TuranCodegreeSupport
open Finset
open scoped Classical BigOperators
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def subsets (k : ℕ) : Finset (Finset V) := (univ : Finset V).powersetCard k

def link (F : Finset (Finset V)) (p : Finset V) :=
  (univ : Finset V).filter (fun w => w ∉ p ∧ insert w p ∈ F)

theorem sum_filter_flip {A B : Type} (S : Finset A) (T : Finset B) (R : A → B → Prop) :
    (∑ x ∈ S, (T.filter (R x)).card) =
      ∑ y ∈ T, (S.filter (fun x => R x y)).card := by
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, if R x y then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      exact (sum_boole (R x) T).symm
    _ = ∑ y ∈ T, ∑ x ∈ S, if R x y then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      exact sum_boole (fun x => R x y) S

theorem sum_flip {A B : Type} (S : Finset A) (T : Finset B)
    (L : A → Finset B) (R : B → Finset A) (P : A → B → Prop)
    (hL : ∀ x ∈ S, ∀ y, y∈L x ↔ y∈T ∧ P x y)
    (hR : ∀ y ∈ T, ∀ x, x∈R y ↔ x∈S ∧ P x y) :
    (∑ x ∈ S,(L x).card) = ∑ y ∈ T,(R y).card := by
  refine (sum_congr rfl (fun x hx => ?_)).trans ((sum_filter_flip S T P).trans
    (sum_congr rfl (fun y hy => ?_)))
  · exact congrArg card (ext fun y => (hL x hx y).trans mem_filter.symm)
  · exact congrArg card (ext fun x => mem_filter.trans (hR y hy x).symm)

theorem link_card (F : Finset (Finset V)) (hF : ∀ e∈F, e.card=3)
    (p : Finset V) (hp : p.card=2) :
    (link F p).card = (F.filter (fun e => p ⊆ e)).card := by
  have he : (link F p).image (fun w => insert w p) = F.filter (fun e => p ⊆ e) := by
    ext e
    simp only [mem_image,link,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨w,⟨_,hw⟩,rfl⟩
      exact ⟨hw,subset_insert _ _⟩
    · rintro ⟨he,hpe⟩
      have hd : (e\p).card = 1 := by rw [card_sdiff_of_subset hpe,hF e he,hp]
      obtain ⟨w,hw⟩ := card_eq_one.mp hd
      have hwp : w ∉ p := (mem_sdiff.mp (by rw [hw]; exact mem_singleton_self _)).2
      have hu : insert w p = e := by
        calc
          _ = {w} ∪ p := by simp
          _ = (e\p) ∪ p := by rw [hw]
          _ = _ := sdiff_union_of_subset hpe
      exact ⟨w,⟨hwp,hu.symm ▸ he⟩,hu⟩
  have hi : Set.InjOn (fun w : V => insert w p) (↑(link F p) : Set V) := by
    intro x hx y _ hxy
    change insert x p = insert y p at hxy
    have hw : x ∈ insert y p := hxy ▸ mem_insert_self _ _
    exact (mem_insert.mp hw).resolve_right ((mem_filter.mp (show x ∈ link F p from hx)).2.1)
  rw [←he,card_image_of_injOn hi]


end
end TuranCodegreeSupport

namespace TuranCodegreeProof
open Finset TuranCodegreeSupport
open scoped Classical BigOperators
noncomputable section

theorem codegree_sum (N : ℕ) (F : Finset (Finset (Fin N))) (hF : ∀ e∈F, e.card=3) :
    (∑ p ∈ subsets 2,(link F p).card)=3*F.card := by
  calc
    _ = ∑ p ∈ subsets 2,(F.filter (fun e => p⊆e)).card := by
      apply sum_congr rfl
      intro p hp
      exact link_card F hF p (mem_powersetCard.mp hp).2
    _ = ∑ e ∈ F,((subsets 2).filter (fun p => p⊆e)).card :=
      sum_flip (subsets 2) F _ _ (fun p e => p⊆e)
        (fun _ _ _ => mem_filter) (fun _ _ _ => mem_filter)
    _ = ∑ _e ∈ F,(3:ℕ) := by
      apply sum_congr rfl
      intro e he
      have hp : ((subsets 2).filter (fun p => p⊆e)) = e.powersetCard 2 := by
        ext p
        simp [subsets,mem_powersetCard]
        tauto
      rw [hp,card_powersetCard,hF e he]
      decide
    _ = _ := by simp [Nat.mul_comm]

theorem link_insert {N : ℕ} (F : Finset (Finset (Fin N))) (u v : Fin N) :
    link F {u,v} = (univ : Finset (Fin N)).filter (fun w =>
      w≠u ∧ w≠v ∧ ({u,v,w} : Finset (Fin N)) ∈ F) := by
  ext w
  simp only [link,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,not_or]
  have he : ({w,u,v} : Finset (Fin N)) = {u,v,w} := by
    ext x
    simp only [mem_insert,mem_singleton]
    tauto
  rw [he]
  tauto

theorem averaging (N d p q : ℕ) (F : Finset (Finset (Fin N))) (hn : 3≤N)
    (hF : ∀ e∈F, e.card=3) :
    (∑ pair ∈ (univ : Finset (Fin N)).powersetCard 2,
      ((univ : Finset (Fin N)).filter (fun w => w∉pair ∧ insert w pair∈F)).card) = 3*F.card ∧
    ((∀ u v : Fin N, u≠v → d≤((univ : Finset (Fin N)).filter
      (fun w => w≠u ∧ w≠v ∧ ({u,v,w} : Finset (Fin N))∈F)).card) →
      d*N.choose 2 ≤ 3*F.card ∧ (q*F.card≤p*N.choose 3 → q*d≤p*(N-2))) := by
  have hsum := codegree_sum N F hF
  refine ⟨?_,?_⟩
  · exact hsum
  intro hd
  have hlow : d*N.choose 2 ≤ 3*F.card := by
    rw [←hsum]
    calc
      _ = ∑ _pair ∈ subsets (V:=Fin N) 2, d := by
        rw [sum_const,subsets,card_powersetCard,card_univ,Fintype.card_fin]
        simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro pair hp
        obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
        rw [link_insert]
        exact hd u v huv
  refine ⟨hlow,?_⟩
  intro hUp
  have hChoose : N.choose 3 * 3 = N.choose 2 * (N-2) :=
    Nat.choose_succ_right_eq N 2
  have hProd : (q*d)*N.choose 2 ≤ (p*(N-2))*N.choose 2 := by
    calc
      _ = q*(d*N.choose 2) := Nat.mul_assoc _ _ _
      _ ≤ q*(3*F.card) := Nat.mul_le_mul_left _ hlow
      _ = (q*F.card)*3 := by ring
      _ ≤ (p*N.choose 3)*3 := Nat.mul_le_mul_right _ hUp
      _ = p*(N.choose 3*3) := Nat.mul_assoc _ _ _
      _ = _ := by rw [hChoose];ring
  exact Nat.le_of_mul_le_mul_right hProd (Nat.choose_pos (by omega))

end
end TuranCodegreeProof

namespace TuranCodegreeProof
open Finset TuranCodegreeSupport
open scoped Classical BigOperators
noncomputable section

def color {m : ℕ} (x : Fin (3*m)) : Fin 3 := ⟨x.val % 3,Nat.mod_lt _ (by decide)⟩

def part {m : ℕ} (i : Fin 3) : Finset (Fin (3*m)) :=
  univ.filter (fun x => color x=i)

theorem part_card {m : ℕ} (i : Fin 3) : (part (m:=m) i).card=m := by
  let f : Fin m → Fin (3*m) := fun j => ⟨3*j.val+i.val, by omega⟩
  have hi : Function.Injective f := by
    intro j k h
    have he := congrArg Fin.val h
    change 3*j.val+i.val = 3*k.val+i.val at he
    exact Fin.ext (by omega)
  have hs : part i = univ.image f := by
    ext x
    simp only [part,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hx
      have he := congrArg Fin.val hx
      change x.val % 3=i.val at he
      refine ⟨⟨x.val/3,by omega⟩,?_⟩
      apply Fin.ext
      change 3*(x.val/3)+i.val=x.val
      omega
    · rintro ⟨j,rfl⟩
      apply Fin.ext
      change (3*j.val+i.val) % 3=i.val
      omega
  rw [hs,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem part_disjoint {m : ℕ} {i j : Fin 3} (h : i≠j) : Disjoint (part (m:=m) i) (part j) := by
  rw [disjoint_left]
  intro x hx hy
  exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

def graph (m : ℕ) : Finset (Finset (Fin (3*m))) :=
  (subsets 3).filter (fun E => (E.image color).card=2)

theorem mem_graph {m : ℕ} {E : Finset (Fin (3*m))} :
    E ∈ graph m ↔ E.card=3 ∧ (E.image color).card=2 := by
  simp [graph,subsets,mem_powersetCard]

private theorem single_color_at_most_two {m : ℕ} {S : Finset (Fin (3*m))}
    (hS : S.powersetCard 3 ⊆ graph m) (i : Fin 3) :
    (S.filter (fun x => color x=i)).card ≤ 2 := by
  by_contra! hn
  obtain ⟨E,he,hE⟩ := exists_subset_card_eq (by omega : 3≤(S.filter (fun x => color x=i)).card)
  have hmem : E ∈ S.powersetCard 3 :=
    mem_powersetCard.mpr ⟨he.trans (filter_subset _ _),hE⟩
  have hCard := (mem_graph.mp (hS hmem)).2
  have hs : E.image color ⊆ {i} := fun j hj => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_singleton.mpr (mem_filter.mp (he hx)).2
  have hle := card_le_card hs
  simp [hCard] at hle

theorem K5_free {m : ℕ} {S : Finset (Fin (3*m))} (hc : S.card=5) :
    ¬ S.powersetCard 3 ⊆ graph m := by
  intro hS
  have hMissing : ∃ i : Fin 3, ∀ x∈S, color x≠i := by
    by_contra! h
    choose f hf hcolor using h
    have hinj : Function.Injective f := by
      intro x y he
      exact (hcolor x).symm.trans ((congrArg color he).trans (hcolor y))
    let E := univ.image f
    have h3 : E.card=3 := by rw [show E=univ.image f from rfl,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    have hEs : E⊆S := fun x hx => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hf j
    have he : E.image color = (univ : Finset (Fin 3)) := by
      ext i
      simp [E,image_image,Function.comp_def,hcolor]
    have h2 := (mem_graph.mp (hS (mem_powersetCard.mpr ⟨hEs,h3⟩))).2
    rw [he,card_univ,Fintype.card_fin] at h2
    omega
  obtain ⟨i,hi⟩ := hMissing
  have hsum : (∑ j : Fin 3, (S.filter (fun x => color x=j)).card) = S.card := by
    have hFlip :
        (∑ x∈S, ((univ : Finset (Fin 3)).filter (fun j => color x=j)).card) =
          ∑ j : Fin 3, (S.filter (fun x => color x=j)).card :=
      sum_flip S (univ : Finset (Fin 3)) _ _ (fun x j => color x=j)
        (fun _ _ _ => mem_filter) (fun _ _ _ => mem_filter)
    rw [←hFlip]
    calc
      _ = ∑ _x ∈ S, 1 := by
        apply sum_congr rfl
        intro x _
        have he : (univ : Finset (Fin 3)).filter (fun y => color x=y) = {color x} := by
          ext j
          simp [eq_comm]
        simp [he]
      _ = _ := by simp
  have hle : (∑ j : Fin 3, (S.filter (fun x => color x=j)).card) ≤
      ∑ j : Fin 3, if j=i then 0 else 2 := by
    apply sum_le_sum
    intro j _
    by_cases hj : j=i
    · subst j
      rw [ite_eq_left rfl]
      exact (card_filter_eq_zero_iff.mpr (fun x hx => hi x hx)).le
    · rw [ite_eq_right hj]
      exact single_color_at_most_two hS j
  have h43 : (∑ j : Fin 3, if j=i then 0 else 2)=4 := by fin_cases i <;> decide
  rw [hsum,hc,h43] at hle
  omega

def neighbors {m : ℕ} (F : Finset (Finset (Fin (3*m)))) (u v : Fin (3*m)) :
    Finset (Fin (3*m)) :=
  univ.filter (fun w => w≠u ∧ w≠v ∧ ({u,v,w} : Finset (Fin (3*m)))∈F)

private theorem triple_card {m : ℕ} {u v w : Fin (3*m)} (huv : u≠v) (hwu : w≠u) (hwv : w≠v) :
    ({u,v,w} : Finset (Fin (3*m))).card=3 := by
  rw [card_insert_of_notMem (by simp [huv,hwu.symm]),card_pair hwv.symm]

theorem lower (m : ℕ) (u v : Fin (3*m)) (huv : u≠v) :
    2*m-2 ≤ (neighbors (graph m) u v).card := by
  by_cases hc : color u=color v
  · let s := (univ : Finset (Fin (3*m))).filter (fun x => color x ≠ color u)
    have hcard : s.card = 2*m := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (3*m))))
        (fun x => color x=color u)
      change (part (color u)).card + s.card = _ at h
      rw [part_card,card_univ,Fintype.card_fin] at h
      omega
    have hs : s⊆neighbors (graph m) u v := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hwu : w≠u := fun h => hw' (congrArg color h)
      have hwv : w≠v := fun h => hw' ((congrArg color h).trans hc.symm)
      apply mem_filter.mpr
      refine ⟨mem_univ _,hwu,hwv,mem_graph.mpr ⟨triple_card huv hwu hwv,?_⟩⟩
      simp only [image_insert,image_singleton,←hc,insert_idem]
      exact card_pair hw'.symm
    exact (Nat.sub_le _ _).trans (hcard ▸ card_le_card hs)
  · let B : Finset (Fin (3*m)) := part (color u) ∪ part (color v)
    let s := B\{u,v}
    have huB : u∈B := mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    have hvB : v∈B := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    have hsub : ({u,v} : Finset (Fin (3*m)))⊆B := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
    have hcard : s.card = 2*m-2 := by
      rw [show s=B\{u,v} from rfl,card_sdiff_of_subset hsub,card_pair huv,
          show B=part (color u) ∪ part (color v) from rfl,card_union_of_disjoint (part_disjoint hc),
        part_card,part_card]
      omega
    have hs : s⊆neighbors (graph m) u v := by
      intro w hw
      obtain ⟨hwB,hwN⟩ := mem_sdiff.mp hw
      have hwu : w≠u := fun h => hwN (by simp [h])
      have hwv : w≠v := fun h => hwN (by simp [h])
      apply mem_filter.mpr
      refine ⟨mem_univ _,hwu,hwv,mem_graph.mpr ⟨triple_card huv hwu hwv,?_⟩⟩
      simp only [image_insert,image_singleton]
      rcases mem_union.mp hwB with hwc|hwc
      · have he := (mem_filter.mp hwc).2
        have hh : ({color u,color v,color w} : Finset (Fin 3)) = {color u,color v} := by
          rw [he]
          ext z
          simp only [mem_insert,mem_singleton]
          tauto
        rw [hh]
        exact card_pair hc
      · have he := (mem_filter.mp hwc).2
        have hh : ({color u,color v,color w} : Finset (Fin 3)) = {color u,color v} := by
          rw [he]
          ext z
          simp only [mem_insert,mem_singleton]
          tauto
        rw [hh]
        exact card_pair hc
    exact hcard ▸ card_le_card hs

end
end TuranCodegreeProof

/- The balanced partition is Falgas-Ravry (2013), Construction 12
   specialised to five vertices in the forbidden clique. -/
theorem Conjectures.TuranHypergraphs.FiveCliqueCodegreeLowerBound : (by
  classical
  exact
    (∀ (N d p q : ℕ) (F : Finset (Finset (Fin N))),
      3 ≤ N →
      (∀ e ∈ F, e.card = 3) →
      let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
      (∑ pair ∈ Pairs, ((Finset.univ : Finset (Fin N)).filter (fun w => w ∉ pair ∧ insert w pair ∈ F)).card) = 3 * F.card ∧
      ((∀ u v : Fin N, u ≠ v →
        d ≤ ((Finset.univ : Finset (Fin N)).filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin N)) ∈ F)).card) →
        d * N.choose 2 ≤ 3 * F.card ∧ (q * F.card ≤ p * N.choose 3 → q * d ≤ p * (N - 2)))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ F : Finset (Finset (Fin (3 * m))),
        (∀ e ∈ F, e.card = 3) ∧
        (∀ S : Finset (Fin (3 * m)), S.card = 5 → ¬ S.powersetCard 3 ⊆ F) ∧
        ∀ u v : Fin (3 * m), u ≠ v →
          2 * m - 2 ≤ ((Finset.univ : Finset (Fin (3 * m))).filter (fun w =>
            w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset (Fin (3 * m))) ∈ F)).card)) := by
  classical
  refine ⟨TuranCodegreeProof.averaging,?_⟩
  intro m _
  refine ⟨TuranCodegreeProof.graph m, ?_, ?_, ?_⟩
  · intro e he
    exact (TuranCodegreeProof.mem_graph.mp he).1
  · intro S hS
    exact TuranCodegreeProof.K5_free hS
  · intro u v huv
    exact TuranCodegreeProof.lower m u v huv

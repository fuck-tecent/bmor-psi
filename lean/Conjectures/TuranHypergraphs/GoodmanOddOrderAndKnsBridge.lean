import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

namespace TuranOddAux
open Finset
open scoped BigOperators Classical

def baseline (m : ℕ) : ℕ := (2*m+1)*m*(m-2)
def bench (m : ℕ) : ℕ :=
  if m % 2=0 then (2*m+1)*m*(m-2) else (2*m-3)*(m-1)*(m+1)

private theorem sixChoose (m : ℕ) :
    6*m.choose 3 = m*(m-1)*(m-2) := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
  change 6*m.choose 3 = m.descFactorial 3 at h
  rw [h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero]
  ring

private theorem oddBench (m : ℕ) (hm : 2≤m) (ho : m % 2≠0) :
    bench m = baseline m+3 := by
  rw [bench,ite_eq_right ho,baseline]
  zify [hm, show 1≤m by omega, show 3≤2*m by omega]
  ring

private theorem baseModulo (m : ℕ) (hm : 2≤m) (ho : m % 2≠0) :
    baseline m % 6 = 3 := by
  have hsplit : m % 6=1 ∨ m % 6=3 ∨ m % 6=5 := by omega
  have hd : (m-2) % 6 = (m % 6+4) % 6 := by omega
  have hN : (2*m+1) % 6 = (2*(m % 6)+1) % 6 := by omega
  rw [baseline,Nat.mul_mod ((2*m+1)*m) (m-2) 6,
      Nat.mul_mod (2*m+1) m 6,hN,hd]
  rcases hsplit with h | h | h <;> simp [h]

private theorem productBelow (a b m : ℕ) (ha : a≤m) (h : a+b≤2*m) :
    a*b≤m*m ∧ (a≠m → a*b+1≤m*m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hb : b≤a+2*k := by omega
  have hprod := Nat.mul_le_mul_left a hb
  refine ⟨by nlinarith,?_⟩
  intro hn
  have hk : 0<k := by omega
  have hk2 : 1≤k*k := by exact Nat.mul_pos hk hk
  nlinarith

private theorem productBoth (a b m : ℕ) (h : a+b=2*m) :
    a*b≤m*m ∧ (a≠m → a*b+1≤m*m) := by
  by_cases ha : a≤m
  · exact productBelow a b m ha h.le
  · have q := productBelow b a m (by omega) (by omega)
    rw [mul_comm b a] at q
    exact ⟨q.1,fun hne => q.2 (by omega)⟩

/- Mixed triangle incidence proof adapted for odd order from
   Goldbach Proofs, GoodmanMonochromaticTriangles.lean (Apache-2.0). -/
set_option maxHeartbeats 2000000 in
theorem oddGoodman (m : ℕ) (hm : 2≤m)
    (G : Fin (2*m+1) → Fin (2*m+1) → Prop)
    (hirr : ∀ x, ¬ G x x) (hsymm : ∀ x y, G x y → G y x) :
    let Mono : Finset (Finset (Fin (2*m+1))) :=
      ((univ : Finset (Fin (2*m+1))).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
    bench m≤6*Mono.card := by
  classical
  intro Mono
  set P : Finset (Fin (2*m+1)) → Prop := fun e =>
    (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v) with hP
  set NM : Finset (Finset (Fin (2*m+1))) :=
    ((univ : Finset (Fin (2*m+1))).powersetCard 3).filter (fun e => ¬P e) with hNM
  have hsplit : Mono.card + NM.card = (2*m+1).choose 3 := by
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2*m+1))).powersetCard 3) P
    rw [card_powersetCard,card_univ,Fintype.card_fin] at h
    exact h
  set A : Fin (2*m+1) → Finset (Fin (2*m+1)) := fun v => univ.filter (fun a => G v a) with hA
  set B : Fin (2*m+1) → Finset (Fin (2*m+1)) :=
    fun v => univ.filter (fun b => b≠v ∧ ¬G v b) with hB
  set T : Finset (Σ _ : Fin (2*m+1), Fin (2*m+1) × Fin (2*m+1)) :=
    (univ : Finset (Fin (2*m+1))).sigma (fun v => A v ×ˢ B v) with hT
  set f : (Σ _ : Fin (2*m+1), Fin (2*m+1) × Fin (2*m+1)) → Finset (Fin (2*m+1)) :=
    fun p => {p.1,p.2.1,p.2.2} with hf
  have hAB (v : Fin (2*m+1)) : (A v).card + (B v).card = 2*m := by
    have hdis : Disjoint (A v) (B v) := by
      rw [disjoint_left]
      intro x hx hy
      have x₁ : G v x := (mem_filter.mp hx).2
      have x₂ : ¬G v x := (mem_filter.mp hy).2.2
      exact x₂ x₁
    have heq : A v ∪ B v = univ.erase v := by
      ext x
      simp only [hA,hB,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
      by_cases h : G v x
      · have hh : x≠v := fun e => hirr v (e ▸ h)
        simp [h,hh]
      · simp [h]
    rw [← card_union_of_disjoint hdis,heq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hprod (v : Fin (2*m+1)) : (A v ×ˢ B v).card≤m*m ∧
      ((A v).card≠m → (A v ×ˢ B v).card+1≤m*m) := by
    rw [card_product]
    exact productBoth _ _ _ (hAB v)
  have hsumEq : (∑ _v : Fin (2*m+1),m*m) = (2*m+1)*(m*m) := by simp
  have hTle : T.card ≤ (2*m+1)*(m*m) := by
    rw [hT, card_sigma, ← hsumEq]
    exact sum_le_sum (fun v _ => (hprod v).1)
  have hTlt (ho : m % 2≠0) : T.card+1 ≤ (2*m+1)*(m*m) := by
    have hv : ∃ v : Fin (2*m+1), (A v).card≠m := by
      by_contra! hall
      let G' : SimpleGraph (Fin (2*m+1)) := ⟨G,⟨hsymm⟩,⟨hirr⟩⟩
      have hG' (v : Fin (2*m+1)) : G'.degree v = (A v).card := by
        rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
      have hh := G'.sum_degrees_eq_twice_card_edges
      simp only [hG',hall,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hh
      have hm' : m % 2=1 := by omega
      have hn' : (2*m+1) % 2=1 := by omega
      have he : ((2*m+1)*m) % 2=1 := by rw [Nat.mul_mod,hm',hn']
      omega
    obtain ⟨v,hv⟩ := hv
    have hs : (∑ v ∈ (univ : Finset (Fin (2*m+1))), (A v ×ˢ B v).card) <
        ∑ _v ∈ (univ : Finset (Fin (2*m+1))), m*m :=
      sum_lt_sum (fun x _ => (hprod x).1) ⟨v,mem_univ _,by have h := (hprod v).2 hv; omega⟩
    rw [hT,card_sigma, ← hsumEq]
    omega
  have hfib : ∀ e ∈ NM, 2 ≤ (T.filter (fun p => f p = e)).card := by
    intro e he
    rw [hNM, Finset.mem_filter, Finset.mem_powersetCard] at he
    obtain ⟨⟨-, hc⟩, hnP⟩ := he
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
    have key : ∀ a b c : Fin (2 * m + 1), ({a, b, c} : Finset (Fin (2 * m + 1))) = {x, y, z} →
        a ≠ c → G a b → ¬ G a c →
        (⟨a, (b, c)⟩ : Σ _ : Fin (2 * m + 1), Fin (2 * m + 1) × Fin (2 * m + 1)) ∈
          T.filter (fun p => f p = {x, y, z}) := by
      intro a b c habc hac h1 h2
      simp only [hT, hf, hA, hB, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
        Finset.mem_product, true_and]
      exact ⟨⟨h1, hac.symm, h2⟩, habc⟩
    have hyx := hxy.symm
    have hzx := hxz.symm
    have hzy := hyz.symm
    have e1 : ({x, z, y} : Finset (Fin (2 * m + 1))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e2 : ({y, x, z} : Finset (Fin (2 * m + 1))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e3 : ({y, z, x} : Finset (Fin (2 * m + 1))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e4 : ({z, x, y} : Finset (Fin (2 * m + 1))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have e5 : ({z, y, x} : Finset (Fin (2 * m + 1))) = {x, y, z} := by
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have two : ∀ p q : (Σ _ : Fin (2 * m + 1), Fin (2 * m + 1) × Fin (2 * m + 1)),
        p ∈ T.filter (fun p => f p = {x, y, z}) → q ∈ T.filter (fun p => f p = {x, y, z}) →
        p.1 ≠ q.1 → 2 ≤ (T.filter (fun p => f p = {x, y, z})).card := by
      intro p q hp hq hpq
      exact Finset.one_lt_card.mpr ⟨p, hp, q, hq, fun h => hpq (by rw [h])⟩
    have sxy : G x y ↔ G y x := ⟨hsymm _ _, hsymm _ _⟩
    have sxz : G x z ↔ G z x := ⟨hsymm _ _, hsymm _ _⟩
    have syz : G y z ↔ G z y := ⟨hsymm _ _, hsymm _ _⟩
    by_cases gxy : G x y <;> by_cases gxz : G x z <;> by_cases gyz : G y z
    · exfalso; apply hnP; left
      have := sxy.mp gxy; have := sxz.mp gxz; have := syz.mp gyz
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption
    · -- xy, xz, ¬yz
      exact two _ _ (key y x z e2 hyz (sxy.mp gxy) gyz)
        (key z x y e4 hzy (sxz.mp gxz) (fun h => gyz (syz.mpr h))) hyz
    · -- xy, ¬xz, yz
      exact two _ _ (key x y z rfl hxz gxy gxz)
        (key z y x e5 hzx (syz.mp gyz) (fun h => gxz (sxz.mpr h))) hxz
    · -- xy, ¬xz, ¬yz
      exact two _ _ (key x y z rfl hxz gxy gxz)
        (key y x z e2 hyz (sxy.mp gxy) gyz) hxy
    · -- ¬xy, xz, yz
      exact two _ _ (key x z y e1 hxy gxz gxy)
        (key y z x e3 hyx gyz (fun h => gxy (sxy.mpr h))) hxy
    · -- ¬xy, xz, ¬yz
      exact two _ _ (key x z y e1 hxy gxz gxy)
        (key z x y e4 hzy (sxz.mp gxz) (fun h => gyz (syz.mpr h))) hxz
    · -- ¬xy, ¬xz, yz
      exact two _ _ (key y z x e3 hyx gyz (fun h => gxy (sxy.mpr h)))
        (key z y x e5 hzx (syz.mp gyz) (fun h => gxz (sxz.mpr h))) hyz
    · exfalso; apply hnP; right
      have := fun h => gxy (sxy.mpr h); have := fun h => gxz (sxz.mpr h)
      have := fun h => gyz (syz.mpr h)
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | assumption
  have hNMle : 2 * NM.card ≤ T.card := by
    calc 2 * NM.card = ∑ _e ∈ NM, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ NM, (T.filter (fun p => f p = e)).card := Finset.sum_le_sum hfib
      _ = (T.filter (fun p => f p ∈ NM)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ T.card := Finset.card_filter_le _ _

  have hPoly : 6*(2*m+1).choose 3 = baseline m+3*((2*m+1)*(m*m)) := by
    rw [sixChoose,baseline]
    zify [hm,show 1≤2*m+1 by omega,show 2≤2*m+1 by omega]
    ring
  by_cases he : m % 2=0
  · rw [bench,ite_eq_left he]
    change baseline m≤6*Mono.card
    omega
  · rw [oddBench m hm he]
    have ht := hTlt he
    omega


private theorem restrictCover (m : ℕ) (v : Fin (2*m+1))
    (C : Finset (Finset (Fin (2*m+1))))
    (hC : C ⊆ (univ : Finset (Fin (2*m+1))).powersetCard 3)
    (hCover : ∀ S ∈ (univ : Finset (Fin (2*m+1))).powersetCard 5, ∃ e ∈ C, e ⊆ S)
    (hsmall : ∀ B : Finset (Finset (Fin (2*m))),
      B ⊆ (univ : Finset (Fin (2*m))).powersetCard 3 →
      (∀ S ∈ (univ : Finset (Fin (2*m))).powersetCard 5, ∃ e ∈ B, e ⊆ S) →
      2*m.choose 3 ≤ B.card) :
    2*m.choose 3 ≤ (C.filter (fun e => v ∉ e)).card := by
  classical
  let T := (univ : Finset (Fin (2*m+1))).erase v
  have hT : T.card=2*m := by
    simp [T,card_erase_of_mem]
  let f : Fin (2*m) ↪ Fin (2*m+1) := (T.orderEmbOfFin hT).toEmbedding
  have hf : (univ : Finset (Fin (2*m))).map f = T := map_orderEmbOfFin_univ T hT
  let B := ((univ : Finset (Fin (2*m))).powersetCard 3).filter (fun e => e.map f ∈ C)
  have hlower : 2*m.choose 3 ≤ B.card := by
    apply hsmall B (filter_subset _ _)
    intro S hS
    have hS' : S.map f ∈ (univ : Finset (Fin (2*m+1))).powersetCard 5 :=
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map,(mem_powersetCard.mp hS).2]⟩
    obtain ⟨e,he,heS⟩ := hCover _ hS'
    have h3 := (mem_powersetCard.mp (hC he)).2
    have he' : e ∈ (S.map f).powersetCard 3 := mem_powersetCard.mpr ⟨heS,h3⟩
    rw [powersetCard_map,mem_map] at he'
    obtain ⟨g,hg,rfl⟩ := he'
    obtain ⟨hgS,hg3⟩ := mem_powersetCard.mp hg
    exact ⟨g,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hg3⟩,he⟩,hgS⟩
  apply hlower.trans
  rw [← card_map (Finset.mapEmbedding f).toEmbedding]
  apply card_le_card
  intro e he
  obtain ⟨g,hg,rfl⟩ := mem_map.mp he
  have hh : g.map f ⊆ T := by
    rw [← hf]
    exact map_subset_map.mpr (subset_univ _)
  refine mem_filter.mpr ⟨(mem_filter.mp hg).2,?_⟩
  intro hv
  exact (mem_erase.mp (hh hv)).1 rfl

private theorem roundCover (m c : ℕ) (hm : 2≤m)
    (h : baseline m ≤ 6*c) : bench m≤6*c := by
  by_cases he : m % 2=0
  · simpa only [bench,ite_eq_left he,baseline] using h
  · rw [oddBench m hm he]
    have hmod := baseModulo m hm he
    omega

theorem oddCover (m : ℕ) (hm : 2≤m)
    (hsmall : ∀ B : Finset (Finset (Fin (2*m))),
      B ⊆ (univ : Finset (Fin (2*m))).powersetCard 3 →
      (∀ S ∈ (univ : Finset (Fin (2*m))).powersetCard 5, ∃ e ∈ B, e ⊆ S) →
      2*m.choose 3 ≤ B.card)
    (C : Finset (Finset (Fin (2*m+1))))
    (hC : C ⊆ (univ : Finset (Fin (2*m+1))).powersetCard 3)
    (hCover : ∀ S ∈ (univ : Finset (Fin (2*m+1))).powersetCard 5, ∃ e ∈ C, e ⊆ S) :
    bench m≤6*C.card := by
  classical
  have hlocal : ∀ v : Fin (2*m+1), 2*m.choose 3 ≤ (C.filter (fun e => v∉e)).card :=
    fun v => restrictCover m v C hC hCover hsmall
  have hraw : (2*m+1)*(2*m.choose 3) ≤ ∑ v : Fin (2*m+1), (C.filter (fun e => v∉e)).card := by
    simpa using (sum_le_sum (s := (univ : Finset (Fin (2*m+1)))) (fun v _ => hlocal v))
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=C) (t:=(univ : Finset (Fin (2*m+1)))) (fun e v => v∉e)
  simp only [bipartiteAbove,bipartiteBelow] at hd
  have hneq (e : Finset (Fin (2*m+1))) (he : e ∈ C) :
      ((univ : Finset (Fin (2*m+1))).filter (fun v => v∉e)).card = 2*m+1-3 := by
    have heq : ((univ : Finset (Fin (2*m+1))).filter (fun v => v∉e)) = eᶜ := by
      ext v
      simp
    rw [heq,card_compl,Fintype.card_fin,(mem_powersetCard.mp (hC he)).2]
  rw [← hd, sum_congr rfl hneq, sum_const, nsmul_eq_mul,Nat.cast_id,mul_comm C.card (2*m+1-3)] at hraw
  have hcancel : (m-1)*baseline m ≤ (m-1)*(6*C.card) := calc
    _ = (2*m+1)*(6*m.choose 3) := by rw [sixChoose,baseline]; ring
    _ = 3*((2*m+1)*(2*m.choose 3)) := by ring
    _ ≤ 3*((2*m+1-3)*C.card) := Nat.mul_le_mul_left 3 hraw
    _ = _ := by rw [show 2*m+1-3=2*(m-1) by omega]; ring
  exact roundCover m C.card hm (Nat.le_of_mul_le_mul_left hcancel (by omega))

end TuranOddAux

theorem Conjectures.TuranHypergraphs.GoodmanOddOrderAndKnsBridge : (by
  classical
  let M6 : ℕ → ℕ := fun m =>
    if m % 2 = 0 then (2 * m + 1) * m * (m - 2) else (2 * m - 3) * (m - 1) * (m + 1)
  exact
    (∀ (m : ℕ), 2 ≤ m →
      ∀ G : Fin (2 * m + 1) → Fin (2 * m + 1) → Prop,
        (∀ x, ¬ G x x) →
        (∀ x y, G x y → G y x) →
        let Mono : Finset (Finset (Fin (2 * m + 1))) :=
          ((Finset.univ : Finset (Fin (2 * m + 1))).powersetCard 3).filter (fun e =>
            (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G u v) ∨ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G u v))
        M6 m ≤ 6 * Mono.card) ∧
    (∀ (m : ℕ), 2 ≤ m →
      (∀ C : Finset (Finset (Fin (2 * m))),
        C ⊆ (Finset.univ : Finset (Fin (2 * m))).powersetCard 3 →
        (∀ S ∈ (Finset.univ : Finset (Fin (2 * m))).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
        2 * m.choose 3 ≤ C.card) →
      ∀ C : Finset (Finset (Fin (2 * m + 1))),
        C ⊆ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard 3 →
        (∀ S ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
        M6 m ≤ 6 * C.card)) := by
  exact ⟨TuranOddAux.oddGoodman,TuranOddAux.oddCover⟩

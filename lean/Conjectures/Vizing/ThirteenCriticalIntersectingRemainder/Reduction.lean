import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Foundation
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/- Modified for order thirteen from Transfer by the goldbach-proofs contributors.
   Apache 2.0. Upstream CGandGameEngineLearner/goldbach-proofs,
   d9c12be172f775f229c925a9acfad4811f14a6f3, Vizing/TwelveVertexRankFourAllPartners.
   The bit-routing method follows Hacker’s Delight, second edition, section 7-4. -/
section

open Finset
open scoped Classical

namespace Vizing13Inter

theorem cvr_relabel {G : SimpleGraph V} (e : Equiv.Perm V) {u v : V} :
    Cvr (relabel G e) u v ↔ Cvr G (e u) (e v) := by
  change (u = v ∨ G.Adj (e u) (e v)) ↔ (e u = e v ∨ G.Adj (e u) (e v))
  exact or_congr e.injective.eq_iff.symm Iff.rfl

private theorem cvr_relabel_edge (G : SimpleGraph V) (e : Equiv.Perm V) (x y u v : V) :
    Cvr (relabel G e ⊔ SimpleGraph.edge x y) u v ↔
      Cvr (G ⊔ SimpleGraph.edge (e x) (e y)) (e u) (e v) := by
  simp only [Cvr, relabel, SimpleGraph.sup_adj, SimpleGraph.comap_adj,
    SimpleGraph.edge_adj, Equiv.apply_eq_iff_eq, ne_eq]

theorem good_relabel {G : SimpleGraph V} (e : Equiv.Perm V) (h : Good G) :
    Good (relabel G e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, ha, hb, hc⟩ := h.1 (e x) (e y) (e z)
    exact ⟨e.symm a, fun h' => ha (by simpa using (cvr_relabel e).mp h'),
      fun h' => hb (by simpa using (cvr_relabel e).mp h'),
      fun h' => hc (by simpa using (cvr_relabel e).mp h')⟩
  · intro x y hn
    obtain ⟨a, b, c, hs⟩ := h.2.1 (e x) (e y) (fun hr => hn ((cvr_relabel e).mpr hr))
    refine ⟨e.symm a, e.symm b, e.symm c, fun t => ?_⟩
    simp only [cvr_relabel_edge, Equiv.apply_symm_apply]
    exact hs (e t)
  · have hm (x y : V) : Meet G (e x) (e y) → Meet (relabel G e) x y := by
      rintro ⟨a, ha, hb⟩
      exact ⟨e.symm a, (cvr_relabel e).mpr (by simpa using ha),
        (cvr_relabel e).mpr (by simpa using hb)⟩
    intro x y
    exact hm x y (h.2.2 (e x) (e y))
theorem transfer_relabel {G : SimpleGraph V} (e : Equiv.Perm V) (h : Transfer (relabel G e)) :
    Transfer G := by
  intro W _ H S hS k hk
  let T (w : W) := (S w).map e.symm.toEmbedding
  have ht : ∀ w x, (∀ y ∈ T w, ¬ Cvr (relabel G e) y x) → ∃ w', H.Adj w w' ∧ x ∈ T w' := by
    intro w x hx
    have hn (y : V) (hy : y ∈ S w) (hcov : Cvr G y (e x)) : False :=
      hx (e.symm y) (mem_map.mpr ⟨y, hy, rfl⟩)
        ((cvr_relabel e).mpr (by simpa using hcov))
    obtain ⟨w', hww, hmem⟩ := hS w (e x) hn
    exact ⟨w', hww, mem_map.mpr ⟨e x, hmem, by simp⟩⟩
  simpa only [T, card_map] using h W H T ht k hk

end Vizing13Inter

end
section

open Finset
open scoped Classical

namespace Vizing13Inter

noncomputable section

def neighbors (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (G.Adj x)

def closed (G : SimpleGraph V) (x : V) : Finset V :=
  univ.filter (Cvr G x)

theorem mem_neighbors {G : SimpleGraph V} {x y : V} :
    y ∈ neighbors G x ↔ G.Adj x y := by simp [neighbors]

theorem mem_closed {G : SimpleGraph V} {x y : V} :
    y ∈ closed G x ↔ Cvr G x y := by simp [closed]

theorem card_closed (G : SimpleGraph V) (x : V) :
    (closed G x).card = degree G x + 1 := by
  have he : closed G x = insert x (neighbors G x) := by
    ext y
    simp only [mem_closed, mem_insert, mem_neighbors, Cvr]
    rw [eq_comm]
  rw [he, card_insert_of_notMem (fun h => G.irrefl (mem_neighbors.mp h))]
  rfl

private theorem perm_of_card {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    (h : (univ.filter P).card = (univ.filter Q).card) :
    ∃ e : Equiv.Perm V, ∀ x, Q (e x) ↔ P x := by
  have hcard : Fintype.card {x // P x} = Fintype.card {x // Q x} := by
    simpa only [Fintype.card_subtype] using h
  let g : {x // P x} ≃ {x // Q x} := Fintype.equivOfCardEq hcard
  let gn : {x // ¬ P x} ≃ {x // ¬ Q x} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl P Q hcard)
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr g gn).trans (Equiv.sumCompl Q))
  refine ⟨e, fun x => ?_⟩
  by_cases hx : P x
  · apply iff_of_true _ hx
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    exact (g ⟨x,hx⟩).property
  · apply iff_of_false _ hx
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx]
    exact (gn ⟨x,hx⟩).property

theorem degree_relabel (G : SimpleGraph V) (e : Equiv.Perm V) (x : V) :
    degree (relabel G e) x = degree G (e x) := by
  have h : (neighbors (relabel G e) x).map e.toEmbedding = neighbors G (e x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      have hadj : (relabel G e).Adj x z := mem_neighbors.mp hz
      exact mem_neighbors.mpr hadj
    · intro hy
      apply mem_map.mpr
      refine ⟨e.symm y, mem_neighbors.mpr ?_, by simp⟩
      change G.Adj (e x) (e (e.symm y))
      simpa using mem_neighbors.mp hy
  change (neighbors (relabel G e) x).card = (neighbors G (e x)).card
  rw [← h, card_map]

theorem lower_degree {G : SimpleGraph V} (hg : Good G) (x : V) : 4 ≤ degree G x := by
  have near (y : V) : ∃ z ∈ neighbors G x, Cvr G y z := by
    obtain ⟨w, hx, hy⟩ := hg.2.2 x y
    rcases hx with he|he
    · subst w
      rcases hy with h|h
      · subst y
        obtain ⟨b, hb, _, _⟩ := hg.1 x x x
        obtain ⟨a, ha, hc⟩ := hg.2.2 x b
        have hax := ha.resolve_left (fun hx => hb (by rw [hx]; exact cvr_symm hc))
        exact ⟨a, mem_neighbors.mpr hax, ha⟩
      · exact ⟨y, mem_neighbors.mpr h.symm, .inl rfl⟩
    · exact ⟨w, mem_neighbors.mpr he, hy⟩
  by_contra! h
  have hcard : (neighbors G x).card ≤ 3 := Nat.le_of_lt_succ h
  obtain ⟨T, ht, _, hc⟩ := exists_subsuperset_card_eq (subset_univ _) hcard
    (by simp [V] : 3 ≤ (univ : Finset V).card)
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hc
  obtain ⟨y, hy, hz, hw⟩ := hg.1 a b c
  obtain ⟨z, hz', hm⟩ := near y
  have hmem := ht hz'
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact hy (cvr_symm hm)
  · exact hz (cvr_symm hm)
  · exact hw (cvr_symm hm)

theorem three_miss {G : SimpleGraph V} (hg : Good G) (x y : V) :
    3 ≤ (univ.filter fun z : V => ¬ Cvr G x z ∧ ¬ Cvr G y z).card := by
  obtain ⟨a, ha, ha', _⟩ := hg.1 x y y
  obtain ⟨b, hb, hb', hba⟩ := hg.1 x y a
  obtain ⟨w, hw, hw'⟩ := hg.2.2 a b
  obtain ⟨c, hc, hc', hcw⟩ := hg.1 x y w
  have h : ({a,b,c} : Finset V).card = 3 := card_eq_three.mpr
    ⟨a,b,c,fun h => hba (.inl h),fun h => hcw (h ▸ cvr_symm hw),
      fun h => hcw (h ▸ cvr_symm hw'),rfl⟩
  rw [← h]
  apply card_le_card
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases hz with rfl|rfl|rfl
  · exact ⟨ha,ha'⟩
  · exact ⟨hb,hb'⟩
  · exact ⟨hc,hc'⟩

theorem upper_degree {G : SimpleGraph V} (hg : Good G) (x : V) : degree G x ≤ 6 := by
  let s := univ.filter fun y : V => ¬ Cvr G x y
  let t := (univ : Finset V).erase x
  have hs : s.card + (degree G x + 1) = 13 := by
    rw [← card_closed, Nat.add_comm]
    simpa [closed,s,V] using card_filter_add_card_filter_not (Cvr G x) (s := univ)
  have ht : t.card = 12 := by simp [t,V]
  have lower : ∀ a ∈ s, 5 ≤ (t.bipartiteAbove (Cvr G) a).card := by
    intro a ha
    have e : t.bipartiteAbove (Cvr G) a = closed G a := by
      ext z
      simp only [mem_bipartiteAbove,t,mem_erase,mem_univ,and_true,mem_closed, and_iff_right_iff_imp]
      intro hz hzx
      subst z
      exact (mem_filter.mp ha).2 (cvr_symm hz)
    rw [e,card_closed]
    exact Nat.succ_le_succ (lower_degree hg a)
  have upper : ∀ b ∈ t, (s.bipartiteBelow (Cvr G) b).card ≤ s.card - 3 := by
    intro b _
    have e : s.filter (fun a => ¬ Cvr G a b) =
        univ.filter (fun a => ¬ Cvr G x a ∧ ¬ Cvr G b a) := by
      ext z
      simp [s, cvr_comm (x := z) (y := b)]
    have h := card_filter_add_card_filter_not (fun a => Cvr G a b) (s := s)
    rw [e] at h
    have h' := three_miss hg x b
    unfold bipartiteBelow
    omega
  have h := card_mul_le_card_mul (Cvr G) lower upper
  rw [ht] at h
  have he := three_miss hg x x
  have he' : 3 ≤ s.card := by simpa [s] using he
  omega

theorem root_relabel (G : SimpleGraph V) (r : V) (m : ℕ) (hm : m ≤ 6)
    (hdeg : degree G r = m) :
    ∃ e : Equiv.Perm V, e 12 = r ∧ ∀ x : V, Cvr G r (e x) ↔ x.val < m ∨ x = 12 := by
  let A := univ.filter (fun x : V => x.val < m)
  have hA : A.card = m := by
    unfold A
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hroot : (12 : V) ∉ A := by
    simp [A]; omega
  have hh : (univ.filter fun x : V => x.val < m ∨ x = 12).card = (closed G r).card := by
    have e : (univ.filter fun x : V => x.val < m ∨ x = 12) = insert 12 A := by
      ext x
      simp [A, or_comm]
    rw [e,card_insert_of_notMem hroot,hA,card_closed,hdeg]
  obtain ⟨f,hf⟩ := perm_of_card (P := fun x => x.val < m ∨ x = 12) (Q := Cvr G r) hh
  have hLf : Cvr G r (f 12) := (hf 12).mpr (.inr rfl)
  let e := f.trans (Equiv.swap (f 12) r)
  have htransport (x : V) : Cvr G r (Equiv.swap (f 12) r x) ↔ Cvr G r x := by
    by_cases hx : x = f 12
    · subst x
      rw [Equiv.swap_apply_left]
      exact iff_of_true (.inl rfl) hLf
    · by_cases hy : x = r
      · subst x
        rw [Equiv.swap_apply_right]
        exact iff_of_true hLf (.inl rfl)
      · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  exact ⟨e, Equiv.swap_apply_left _ _, fun x => (htransport (f x)).trans (hf x)⟩
end
end Vizing13Inter

end

section

open Finset
open scoped Classical

namespace Vizing13Inter

noncomputable section

private def upperEdges (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun a => a.1 < a.2 ∧ Cvr G a.1 a.2)

private theorem mem_upperEdges (G : SimpleGraph V) (a : V × V) :
    a ∈ upperEdges G ↔ a.1 < a.2 ∧ Cvr G a.1 a.2 := by
  simp [upperEdges]

private def score (m : ℕ) (G : SimpleGraph V) : ℕ :=
  ∑ a ∈ upperEdges G, 170 ^ wt m a.1.val a.2.val

private theorem higher_loss {m : ℕ} {G F : SimpleGraph V}
    (hle : score m F ≤ score m G) {i j : V}
    (hij : i < j) (hG : ¬ Cvr G i j) (hF : Cvr F i j) :
    ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr G a b ∧ ¬ Cvr F a b := by
  let s := upperEdges G
  let t := upperEdges F
  let p (a : V × V) : ℕ := 170 ^ wt m a.1.val a.2.val
  have hadded : (i,j) ∈ t \ s := mem_sdiff.mpr
    ⟨(mem_upperEdges F (i,j)).mpr ⟨hij,hF⟩, fun h => hG ((mem_upperEdges G (i,j)).mp h).2⟩
  have hadd : p (i,j) ≤ ∑ a ∈ t \ s, p a := by
    exact single_le_sum (fun _ _ => Nat.zero_le _) hadded
  change (∑ a ∈ t, p a) ≤ ∑ a ∈ s, p a at hle
  have hsplit (A B : Finset (V × V)) :
      (∑ a ∈ A \ B, p a) + (∑ a ∈ A ∩ B, p a) = ∑ a ∈ A, p a := by
    have he : A \ (A ∩ B) = A \ B := by
      ext a
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← he]
    exact sum_sdiff inter_subset_left
  have hdiff : (∑ a ∈ t \ s, p a) ≤ ∑ a ∈ s \ t, p a := by
    have h1 := hsplit s t
    have h2 := hsplit t s
    rw [inter_comm t s] at h2
    omega
  by_contra hnone
  have hsmall (a : V × V) (ha : a ∈ s \ t) : wt m a.1.val a.2.val < wt m i j := by
    apply lt_of_not_ge
    intro hweight
    obtain ⟨his,hit⟩ := mem_sdiff.mp ha
    obtain ⟨hab,hG'⟩ := (mem_upperEdges G a).mp his
    exact hnone ⟨a.1,a.2,hab,hweight,hG',fun hf' => hit ((mem_upperEdges F a).mpr ⟨hab,hf'⟩)⟩
  have hcount : (s \ t).card ≤ 169 := by
    simpa using card_le_card (subset_univ (s \ t))
  have hbudget : 170 * (∑ a ∈ s \ t, p a) ≤ 169 * p (i,j) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _a ∈ s \ t, p (i,j) := by
        refine sum_le_sum fun a ha => ?_
        have hp : wt m a.1.val a.2.val + 1 ≤ wt m i j := hsmall a ha
        simp only [p]
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hp
      _ = (s \ t).card * p (i,j) := by simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ hcount
  have hpos : 0 < p (i,j) := Nat.pow_pos (by decide)
  omega

theorem normalize_order (G : SimpleGraph V) (m : ℕ) :
    ∃ k : Equiv.Perm V, k 12 = 12 ∧ (∀ x : V, (k x).val < m ↔ x.val < m) ∧
      ∀ e : Equiv.Perm V, e 12 = 12 →
        (∀ x : V, (e x).val < m ↔ x.val < m) →
        ∀ i j : V, i < j → ¬ Cvr (relabel G k) i j → Cvr (relabel G k) (e i) (e j) →
          ∃ a b : V, a < b ∧ wt m i j ≤ wt m a b ∧ Cvr (relabel G k) a b ∧
            ¬ Cvr (relabel G k) (e a) (e b) := by
  let perms := (univ : Finset (Equiv.Perm V)).filter
    (fun e => e 12 = 12 ∧ ∀ x : V, (e x).val < m ↔ x.val < m)
  have hne : perms.Nonempty := ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, rfl, fun _ => Iff.rfl⟩⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image perms (fun f => score m (relabel G f)) hne
  obtain ⟨hkr, hkpart⟩ := (mem_filter.mp hk).2
  refine ⟨k,hkr,hkpart,fun e he hpart i j hij hn hy => ?_⟩
  have hcomp : e.trans k ∈ perms := mem_filter.mpr ⟨mem_univ _,
    by simpa only [Equiv.trans_apply, he] using hkr, fun x => (hkpart (e x)).trans (hpart x)⟩
  have hle : score m (relabel (relabel G k) e) ≤ score m (relabel G k) := hmax _ hcomp
  obtain ⟨a,b,hab,hw,ha,hb⟩ := higher_loss hle hij hn ((cvr_relabel e).mpr hy)
  exact ⟨a,b,hab,hw,ha,fun hc => hb ((cvr_relabel e).mpr hc)⟩

end

end Vizing13Inter

end

section

open Finset
open scoped Classical

namespace Vizing13Inter

theorem reduction_normal
    (hn : ∀ (G : SimpleGraph V) (m : ℕ), 4 ≤ m → m ≤ 6 → Good G → Normal G m → Transfer G)
    (G : SimpleGraph V) (hg : Good G) : Transfer G := by
  obtain ⟨r, _, hr⟩ := exists_min_image (univ : Finset V) (degree G) ⟨0, mem_univ _⟩
  let m := degree G r
  have hm₁ := lower_degree hg r
  have hm₂ := upper_degree hg r
  obtain ⟨f, hf, hfroot⟩ := root_relabel G r m hm₂ rfl
  let F := relabel G f
  have hFr (x : V) : Cvr F 12 x ↔ x.val < m ∨ x = 12 := by
    rw [cvr_relabel f,hf]
    exact hfroot x
  obtain ⟨k,hk,hcut,horder⟩ := normalize_order F m
  have hroot (x : V) : Cvr (relabel F k) 12 x ↔ x.val < m ∨ x = 12 := by
    rw [cvr_relabel k,hk,hFr,hcut x]
    exact or_congr Iff.rfl (by rw [← k.injective.eq_iff (a := x) (b := 12), hk])
  have hmin (x : V) : m ≤ degree (relabel F k) x := by
    rw [degree_relabel]
    change m ≤ degree (relabel G f) (k x)
    rw [degree_relabel]
    exact hr _ (mem_univ _)
  have hg' := good_relabel k (good_relabel f hg)
  exact transfer_relabel f (transfer_relabel k
    (hn _ m hm₁ hm₂ hg' ⟨hroot, upper_degree hg', hmin, horder⟩))

end Vizing13Inter
end

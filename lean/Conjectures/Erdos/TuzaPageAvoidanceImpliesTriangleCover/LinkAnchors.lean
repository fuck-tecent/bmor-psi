import Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForest
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.LinkAnchors

section Anchors

variable {V : Type} [DecidableEq V]

def supp (F : Finset (Finset V)) : Finset V :=
  F.biUnion (fun e => e)

def deg (F : Finset (Finset V)) (x : V) : ℕ :=
  (F.filter (fun e => x ∈ e)).card

def high (F : Finset (Finset V)) : Finset V :=
  (supp F).filter (fun x => 3 ≤ deg F x)

private lemma exists_neighbor_of_deg_ge (F : Finset (Finset V)) (S : Finset V)
    (h2 : ∀ e ∈ F, e.card = 2) (hsub : supp F ⊆ S) (x : V)
    (T : Finset V) (hdeg : T.card < deg F x) :
    ∃ y ∈ S, y ≠ x ∧ y ∉ T ∧ ({x, y} : Finset V) ∈ F := by
  by_contra hall
  push Not at hall
  have hsub_T : F.filter (fun e => x ∈ e) ⊆ T.image (fun y => ({x, y} : Finset V)) := by
    intro e he
    have heF := (Finset.mem_filter.mp he).1
    have hxe := (Finset.mem_filter.mp he).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2 e heF)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · have hvS : v ∈ S := hsub (Finset.mem_biUnion.mpr ⟨{x, v}, heF, by simp⟩)
      have hvT : v ∈ T := by by_contra hnot; exact hall v hvS huv.symm hnot heF
      exact Finset.mem_image.mpr ⟨v, hvT, rfl⟩
    · have huS : u ∈ S := hsub (Finset.mem_biUnion.mpr ⟨{u, x}, heF, by simp⟩)
      have huv' : ({x, u} : Finset V) ∈ F := by rw [Finset.pair_comm]; exact heF
      have huT : u ∈ T := by by_contra hnot; exact hall u huS huv hnot huv'
      exact Finset.mem_image.mpr ⟨u, huT, by rw [Finset.pair_comm]⟩
  have hc := Finset.card_le_card hsub_T
  have hc2 := Finset.card_image_le (s := T) (f := fun y => ({x, y} : Finset V))
  change deg F x ≤ (T.image (fun y => ({x, y} : Finset V))).card at hc
  omega

private lemma disjoint_pair_of_ne {a b c d : V} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset V) ({c, d} : Finset V) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl
  · exact h3 rfl
  · exact h4 rfl

def cert (L M : Finset (Finset V)) (C : Finset V) : Prop :=
  M.Nonempty ∧ M ⊆ L ∧ C ⊆ supp L ∧ C.card ≤ M.card ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
  (∀ e ∈ L \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty)

-- Helper: extract a simple cycle from any nonempty 2-uniform D with min degree ≥ 2
private lemma exists_cycle_of_min_deg_two (D : Finset (Finset V))
    (hDne : D.Nonempty) (hD2 : ∀ e ∈ D, e.card = 2)
    (hDdeg : ∀ x ∈ supp D, 2 ≤ deg D x) :
    ∃ (k : ℕ) (v : Fin k → V), 3 ≤ k ∧ Function.Injective v ∧
      ∀ i : Fin k, ({v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩} : Finset V) ∈ D := by
  classical
  -- Induct on (supp D).card - L.length for any simple path L with length ≥ 2
  have hwalk : ∀ (rem : ℕ) (L : List V),
      L.Nodup → 2 ≤ L.length → (∀ x ∈ L, x ∈ supp D) →
      (∀ i (hi : i + 1 < L.length), ({L[i], L[i + 1]} : Finset V) ∈ D) →
      (supp D).card - L.length ≤ rem →
      ∃ (k : ℕ) (v : Fin k → V), 3 ≤ k ∧ Function.Injective v ∧
        ∀ i : Fin k, ({v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩} : Finset V) ∈ D := by
    intro rem
    induction rem with
    | zero =>
      intro L hnod hlen hmem hadj hrem
      have hLcard : L.length ≤ (supp D).card := by
        have hsub : L.toFinset ⊆ supp D := fun x hx => hmem x (List.mem_toFinset.mp hx)
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnod] at hc
        exact hc
      have hu_in : L[L.length - 1] ∈ supp D := hmem _ (List.getElem_mem _)
      have hprev_lt : L.length - 2 < L.length := by omega
      let u := L[L.length - 1]
      let prev := L[L.length - 2]
      obtain ⟨w, hwD, hwu, hwnot, huw⟩ := exists_neighbor_of_deg_ge D (supp D) hD2 (Finset.Subset.refl _) u {prev}
        (by rw [Finset.card_singleton]; have := hDdeg u hu_in; omega)
      have hw_prev : w ≠ prev := fun h => hwnot (by simp [h])
      have hwL : w ∈ L := by
        by_contra hnot
        have hsub : (w :: L).toFinset ⊆ supp D := by
          intro x hx
          rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxL
          · exact hwD
          · exact hmem x hxL
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnot, hnod⟩), List.length_cons] at hc
        omega
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwL
      have hidx_ne1 : idx ≠ L.length - 1 := fun h => hwu (by rw [← hidx_eq]; dsimp only [u]; congr 1)
      have hidx_ne2 : idx ≠ L.length - 2 := fun h => hw_prev (by rw [← hidx_eq]; dsimp only [prev]; congr 1)
      have hk3 : 3 ≤ L.length - idx := by omega
      let k := L.length - idx
      let v : Fin k → V := fun i => L[idx + i.val]'(by omega)
      refine ⟨k, v, hk3, ?_, ?_⟩
      · intro i j hij
        have heq := (List.Nodup.getElem_inj_iff hnod).mp hij
        ext; omega
      · intro i
        by_cases hlast : i.val + 1 < k
        · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
          have hv2 : v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = L[idx + i.val + 1]'(by omega) := by
            dsimp only [v]; congr 1; omega
          rw [hv2]
          exact hadj (idx + i.val) (by omega)
        · have hi_eq : i.val + 1 = k := by omega
          have hmod : (i.val + 1) % k = 0 := by rw [hi_eq, Nat.mod_self]
          have hv1 : v i = u := by dsimp only [v, u]; congr 1; omega
          have hv2 : v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = w := by
            dsimp only [v]; rw [← hidx_eq]; congr 1; omega
          rw [hv1, hv2]; exact huw
    | succ m ih =>
      intro L hnod hlen hmem hadj hrem
      have hu_in : L[L.length - 1] ∈ supp D := hmem _ (List.getElem_mem _)
      let u := L[L.length - 1]
      let prev := L[L.length - 2]
      obtain ⟨w, hwD, hwu, hwnot, huw⟩ := exists_neighbor_of_deg_ge D (supp D) hD2 (Finset.Subset.refl _) u {prev}
        (by rw [Finset.card_singleton]; have := hDdeg u hu_in; omega)
      have hw_prev : w ≠ prev := fun h => hwnot (by simp [h])
      by_cases hwL : w ∈ L
      · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwL
        have hidx_ne1 : idx ≠ L.length - 1 := fun h => hwu (by rw [← hidx_eq]; dsimp only [u]; congr 1)
        have hidx_ne2 : idx ≠ L.length - 2 := fun h => hw_prev (by rw [← hidx_eq]; dsimp only [prev]; congr 1)
        have hk3 : 3 ≤ L.length - idx := by omega
        let k := L.length - idx
        let v : Fin k → V := fun i => L[idx + i.val]'(by omega)
        refine ⟨k, v, hk3, ?_, ?_⟩
        · intro i j hij
          have heq := (List.Nodup.getElem_inj_iff hnod).mp hij
          ext; omega
        · intro i
          by_cases hlast : i.val + 1 < k
          · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
            have hv2 : v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = L[idx + i.val + 1]'(by omega) := by
              dsimp only [v]; congr 1; omega
            rw [hv2]
            exact hadj (idx + i.val) (by omega)
          · have hi_eq : i.val + 1 = k := by omega
            have hmod : (i.val + 1) % k = 0 := by rw [hi_eq, Nat.mod_self]
            have hv1 : v i = u := by dsimp only [v, u]; congr 1; omega
            have hv2 : v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = w := by
              dsimp only [v]; rw [← hidx_eq]; congr 1; omega
            rw [hv1, hv2]; exact huw
      · -- Extend path L ++ [w]
        let L' := L ++ [w]
        have hL'_nod : L'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton w, fun x hxL y hy => by
            rw [List.mem_singleton.mp hy]; exact fun h => hwL (h ▸ hxL)⟩
        have hL'_len : L'.length = L.length + 1 := by simp [L']
        have hL'_mem : ∀ x ∈ L', x ∈ supp D := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · exact hmem x h1
          · rw [List.mem_singleton.mp h2]; exact hwD
        have hL'_adj : ∀ i (hi : i + 1 < L'.length), ({L'[i], L'[i + 1]} : Finset V) ∈ D := by
          intro i hi
          by_cases hilt : i + 1 < L.length
          · have h1 : L'[i] = L[i] := List.getElem_append_left (by omega)
            have h2 : L'[i + 1] = L[i + 1] := List.getElem_append_left hilt
            rw [h1, h2]; exact hadj i hilt
          · have hi_eq : i = L.length - 1 := by omega
            have h1 : L'[i] = u := by
              rw [List.getElem_append_left (by omega)]; dsimp only [u]; congr 1
            have h2 : L'[i + 1] = w := by
              have : i + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2]; exact huw
        exact ih L' hL'_nod (by omega) hL'_mem hL'_adj (by omega)
  obtain ⟨e0, he0⟩ := hDne
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hD2 e0 he0)
  have hnod : ([a, b] : List V).Nodup := by simp [hab]
  have hmem : ∀ x ∈ ([a, b] : List V), x ∈ supp D := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx1 | hx2
    · rw [hx1]; exact Finset.mem_biUnion.mpr ⟨{a, b}, he0, by simp⟩
    · rw [hx2]; exact Finset.mem_biUnion.mpr ⟨{a, b}, he0, by simp⟩
  have hadj : ∀ i (hi : i + 1 < ([a, b] : List V).length), ({([a, b] : List V)[i], ([a, b] : List V)[i + 1]} : Finset V) ∈ D := by
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact he0
  exact hwalk ((supp D).card) [a, b] hnod (by simp) hmem hadj (by omega)

-- Helper: build cert E M C from any simple cycle with no high-high edge
private lemma cert_of_cycle {E : Finset (Finset V)}
    (_hE2 : ∀ e ∈ E, e.card = 2) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (k : ℕ) (v : Fin k → V) (hk3 : 3 ≤ k) (hvinj : Function.Injective v)
    (hvedge : ∀ i : Fin k, ({v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩} : Finset V) ∈ E)
    (hvnoHH : ∀ i : Fin k, ¬ (v i ∈ high E ∧ v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ high E)) :
    ∃ M C, cert E M C := by
  classical
  let H := high E
  let next (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prev (i : Fin k) : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin k, next (prev i) = i := by
    intro i; ext; dsimp only [next, prev]
    by_cases hi0 : i.val = 0
    · rw [hi0]; simp only [zero_add]
      rw [Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      have h1 : k - 1 + 1 = k := by omega
      rw [h1, Nat.mod_self]
    · have h1 : i.val + k - 1 = k + (i.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]
  have hprev_ne_next : ∀ i : Fin k, prev i ≠ next i := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp only [prev, next] at hv
    by_cases hi0 : i.val = 0
    · rw [hi0] at hv; simp at hv
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
      omega
    · by_cases hil : i.val + 1 = k
      · rw [hil, Nat.mod_self] at hv
        have h1 : i.val + k - 1 = k + (i.val - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · have h1 : i.val + k - 1 = k + (i.val - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hne_next : ∀ i : Fin k, i ≠ next i := by
    intro i h; have hv := congrArg Fin.val h; dsimp only [next] at hv
    by_cases hil : i.val + 1 = k
    · rw [hil, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  -- Key property of low cycle vertex: any edge e ∈ E containing v i (with v i ∉ H) must be {v (prev i), v i} or {v i, v (next i)}
  have hlow_inc : ∀ i : Fin k, v i ∉ H → ∀ e ∈ E, v i ∈ e →
      e = {v (prev i), v i} ∨ e = {v i, v (next i)} := by
    intro i hnotH e heE hve
    have hviS : v i ∈ supp E := Finset.mem_biUnion.mpr ⟨_, hvedge i, by simp⟩
    have hdeg_eq2 : deg E (v i) = 2 := by
      have hge := hdeg2 (v i) hviS
      have hlt : ¬ (3 ≤ deg E (v i)) := fun h => hnotH (Finset.mem_filter.mpr ⟨hviS, h⟩)
      omega
    have he1 : ({v (prev i), v i} : Finset V) ∈ E := by
      have h1 : ({v (prev i), v (next (prev i))} : Finset V) ∈ E := hvedge (prev i)
      rwa [hnext_prev i] at h1
    have he2 : ({v i, v (next i)} : Finset V) ∈ E := hvedge i
    have hne12 : ({v (prev i), v i} : Finset V) ≠ {v i, v (next i)} := fun h => by
      have : v (prev i) ∈ ({v i, v (next i)} : Finset V) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h2
      · have hpi := hvinj h1; exact hne_next (prev i) (by rw [hnext_prev i]; exact hpi)
      · exact hprev_ne_next i (hvinj h2)
    have hsub : ({({v (prev i), v i} : Finset V), {v i, v (next i)}} : Finset (Finset V)) ⊆ E.filter (fun f => v i ∈ f) := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
    have heq : E.filter (fun f => v i ∈ f) = {{v (prev i), v i}, {v i, v (next i)}} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; exact le_of_eq hdeg_eq2)).symm
    have hm : e ∈ E.filter (fun f => v i ∈ f) := Finset.mem_filter.mpr ⟨heE, hve⟩
    rw [heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
  -- Standard alternating matching M = {{v (2*i), v (2*i+1)} | i < m} for any m with 2 * m ≤ k and m ≥ 1
  have hbuild_alt : ∀ (w : Fin k → V) (m : ℕ) (hm1 : 1 ≤ m) (h2mk : 2 * m ≤ k),
      Function.Injective w →
      (∀ i : Fin k, ({w i, w (next i)} : Finset V) ∈ E) →
      let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image (fun j => ({w ⟨2 * j.val, by omega⟩, w ⟨2 * j.val + 1, by omega⟩} : Finset V))
      M.Nonempty ∧ M ⊆ E ∧ M.card = m ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      ∀ z ∈ supp M, ∃ j : Fin m, z = w ⟨2 * j.val, by omega⟩ ∨ z = w ⟨2 * j.val + 1, by omega⟩ := by
    intro w m hm1 h2mk hwinj hwedge
    dsimp only
    let pair (j : Fin m) : Finset V := {w ⟨2 * j.val, by omega⟩, w ⟨2 * j.val + 1, by omega⟩}
    let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image pair
    have hpw : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (pair j₁) (pair j₂) := by
      intro j₁ j₂ hne
      have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      refine disjoint_pair_of_ne ?_ ?_ ?_ ?_ <;> (intro h; have h1 := congrArg Fin.val (hwinj h); dsimp only at h1; omega)
    have hinj_p : Set.InjOn pair (Finset.univ : Finset (Fin m)) := by
      intro j₁ _ j₂ _ heq
      by_contra hne
      have h1 : w ⟨2 * j₁.val, by omega⟩ ∈ pair j₁ := by simp [pair]
      have h2 : w ⟨2 * j₁.val, by omega⟩ ∈ pair j₂ := by rw [← heq]; exact h1
      exact Finset.disjoint_left.mp (hpw j₁ j₂ hne) h1 h2
    refine ⟨⟨pair ⟨0, hm1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      have h1 := hwedge ⟨2 * j.val, by omega⟩
      have hmod : (2 * j.val + 1) % k = 2 * j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have heq : next ⟨2 * j.val, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := by ext; simp [next, hmod]
      rwa [heq] at h1
    · rw [Finset.card_image_of_injOn hinj_p, Finset.card_univ, Fintype.card_fin]
    · intro e he f hf hef
      rcases Finset.mem_image.mp he with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hf with ⟨j₂, _, rfl⟩
      exact hpw j₁ j₂ (fun h => hef (by rw [h]))
    · intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨e, heM, hze⟩
      rcases Finset.mem_image.mp heM with ⟨j, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      exact ⟨j, hze⟩
  -- Split by parity of k
  rcases Nat.even_or_odd k with ⟨m, hkm⟩ | ⟨m, hkm⟩
  · -- Even k = 2 * m (m ≥ 2)
    have hm2 : 2 ≤ m := by omega
    have h2mk : 2 * m = k := by omega
    obtain ⟨hMne, hME, hMcard, hMpw, hMsupp⟩ := hbuild_alt v m (by omega) (by omega) hvinj hvedge
    let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image (fun j => ({v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩} : Finset V))
    let pickC (j : Fin m) : V :=
      let a : Fin k := ⟨2 * j.val + 1, by omega⟩
      let b : Fin k := next a
      if v a ∈ H then v a else v b
    let C : Finset V := (Finset.univ : Finset (Fin m)).image pickC
    have hC_sub : C ⊆ supp E := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      dsimp only [pickC]
      split_ifs
      · exact Finset.mem_biUnion.mpr ⟨_, hvedge ⟨2 * j.val + 1, by omega⟩, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨_, hvedge (next ⟨2 * j.val + 1, by omega⟩), by simp⟩
    have hC_card : C.card ≤ M.card := by
      rw [hMcard]; calc C.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hC_hits_uncov : ∀ j : Fin m,
        pickC j ∈ ({v ⟨2 * j.val + 1, by omega⟩, v (next ⟨2 * j.val + 1, by omega⟩)} : Finset V) := by
      intro j; dsimp only [pickC]; split_ifs <;> simp
    have hH_in_C : ∀ i : Fin k, v i ∈ H → v i ∈ C := by
      intro i hiH
      rcases Nat.even_or_odd i.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- i = 2 * r: v i = v (next (2 * ((r + m - 1) % m) + 1))
        let j : Fin m := ⟨(r + m - 1) % m, Nat.mod_lt _ (by omega)⟩
        have hnext_eq : next ⟨2 * j.val + 1, by omega⟩ = i := by
          ext; dsimp only [next, j]
          by_cases hr0 : r = 0
          · have hj : (r + m - 1) % m = m - 1 := by rw [hr0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            rw [hj]; have : 2 * (m - 1) + 1 + 1 = k := by omega
            rw [this, Nat.mod_self]; omega
          · have hj : (r + m - 1) % m = r - 1 := by
              have : r + m - 1 = m + (r - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hj]; have : 2 * (r - 1) + 1 + 1 = i.val := by omega
            rw [this, Nat.mod_eq_of_lt i.isLt]
        have hnotH : v ⟨2 * j.val + 1, by omega⟩ ∉ H := fun h => by
          have h2 : v ⟨(2 * j.val + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ H := by
            change v (next ⟨2 * j.val + 1, by omega⟩) ∈ H
            rw [hnext_eq]; exact hiH
          exact hvnoHH ⟨2 * j.val + 1, by omega⟩ ⟨h, h2⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [pickC]; simp [hnotH, hnext_eq]
      · -- i = 2 * r + 1: pickC ⟨r, _⟩ = v i
        let j : Fin m := ⟨r, by omega⟩
        have hi_eq : (⟨2 * j.val + 1, by omega⟩ : Fin k) = i := by ext; dsimp only [j]; omega
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [pickC]; simp [hi_eq, hiH]
    refine ⟨M, C, hMne, hME, hC_sub, hC_card, hMpw, ?_⟩
    intro e he ⟨z, hz⟩
    have heE := (Finset.mem_sdiff.mp he).1
    have heM := (Finset.mem_sdiff.mp he).2
    have hze := (Finset.mem_inter.mp hz).1
    have hzM := (Finset.mem_inter.mp hz).2
    obtain ⟨j, hzj⟩ := hMsupp z hzM
    have hex_i : ∃ i : Fin k, z = v i ∧ (i.val = 2 * j.val ∨ i.val = 2 * j.val + 1) := by
      rcases hzj with rfl | rfl
      · exact ⟨⟨2 * j.val, by omega⟩, rfl, Or.inl rfl⟩
      · exact ⟨⟨2 * j.val + 1, by omega⟩, rfl, Or.inr rfl⟩
    obtain ⟨i, rfl, hi_val⟩ := hex_i
    by_cases hiH : v i ∈ H
    · exact ⟨v i, Finset.mem_inter.mpr ⟨hze, hH_in_C i hiH⟩⟩
    · rcases hlow_inc i hiH e heE hze with rfl | rfl
      · -- e = {v (prev i), v i}
        rcases hi_val with h2j | h2j1
        · -- i = 2 * j: prev i = 2 * ((j + m - 1) % m) + 1
          let j' : Fin m := ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hp_eq : prev i = ⟨2 * j'.val + 1, by omega⟩ := by
            ext; dsimp only [prev, j']
            by_cases hj0 : j.val = 0
            · have : i.val = 0 := by omega
              rw [this]; simp [hj0, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
            · have hj' : (j.val + m - 1) % m = j.val - 1 := by
                have : j.val + m - 1 = m + (j.val - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hj']
              have : i.val + k - 1 = k + (2 * (j.val - 1) + 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hnext_j' : next ⟨2 * j'.val + 1, by omega⟩ = i := by rw [← hp_eq, hnext_prev i]
          refine ⟨pickC j', Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j')⟩⟩
          have hm := hC_hits_uncov j'
          rwa [hp_eq, ← hnext_j']
        · -- i = 2 * j + 1: prev i = 2 * j, so e = {v (2*j), v (2*j+1)} ∈ M, contradiction!
          exfalso; apply heM
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hp_eq : prev i = ⟨2 * j.val, by omega⟩ := by
            ext; dsimp only [prev]
            have : i.val + k - 1 = k + 2 * j.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by ext; exact h2j1
          have h1 : v ⟨2 * j.val, by omega⟩ = v (prev i) := congrArg v hp_eq.symm
          have h2 : v ⟨2 * j.val + 1, by omega⟩ = v i := congrArg v hi_eq.symm
          rw [h1, h2]
      · -- e = {v i, v (next i)}
        rcases hi_val with h2j | h2j1
        · -- i = 2 * j: next i = 2 * j + 1, so e ∈ M, contradiction!
          exfalso; apply heM
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hi_eq : i = ⟨2 * j.val, by omega⟩ := by ext; exact h2j
          have hn_eq : next i = ⟨2 * j.val + 1, by omega⟩ := by
            ext; dsimp only [next]; rw [h2j, Nat.mod_eq_of_lt (by omega)]
          have h1 : v ⟨2 * j.val, by omega⟩ = v i := congrArg v hi_eq.symm
          have h2 : v ⟨2 * j.val + 1, by omega⟩ = v (next i) := congrArg v hn_eq.symm
          rw [h1, h2]
        · -- i = 2 * j + 1: e = {v (2*j+1), v (next (2*j+1))}, hit by pickC j!
          have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by ext; exact h2j1
          refine ⟨pickC j, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
          rw [hi_eq]; exact hC_hits_uncov j
  · -- Odd k = 2 * m + 1 (m ≥ 1)
    have hm1 : 1 ≤ m := by omega
    -- Choose rotation shift s0 so that either v (s0 + 2m) ∈ H (if any cycle vertex is in H), or all cycle vertices ∉ H
    have hshift : ∃ w : Fin k → V, Function.Injective w ∧
        (∀ i : Fin k, ({w i, w (next i)} : Finset V) ∈ E) ∧
        (∀ i : Fin k, ¬ (w i ∈ H ∧ w (next i) ∈ H)) ∧
        (w ⟨0, by omega⟩ ∉ H ∧ w ⟨2 * m - 1, by omega⟩ ∉ H) := by
      by_cases hexH : ∃ j : Fin k, v j ∈ H
      · obtain ⟨j, hjH⟩ := hexH
        let w : Fin k → V := fun i => v ⟨(j.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩
        have hwnext : ∀ i : Fin k, w (next i) = v (next ⟨(j.val + 1 + i.val) % k, Nat.mod_lt _ (by omega)⟩) := by
          intro i; dsimp only [w, next]; congr 1; ext; dsimp only
          conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact congrArg (· % k) (by omega)
        have hwinj : Function.Injective w := by
          intro a b hab
          have heq := congrArg Fin.val (hvinj hab)
          have h1 : (j.val + 1 + a.val) % k = (j.val + 1 + b.val) % k := heq
          have hmod : a.val % k = b.val % k := by
            have := Nat.ModEq.add_left_cancel' (j.val + 1) h1
            exact this
          rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
          exact Fin.ext hmod
        have hw_last : w ⟨2 * m, by omega⟩ = v j := by
          dsimp only [w]; congr 1; ext; dsimp only
          have hsum : j.val + 1 + 2 * m = j.val + k := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hnext_last : next ⟨2 * m, by omega⟩ = ⟨0, by omega⟩ := by
          ext; dsimp only [next]
          have hsum : 2 * m + 1 = k := by omega
          rw [hsum, Nat.mod_self]
        have hnext_prevlast : next ⟨2 * m - 1, by omega⟩ = ⟨2 * m, by omega⟩ := by
          ext; dsimp only [next]
          have hsum : 2 * m - 1 + 1 = 2 * m := by omega
          rw [hsum, Nat.mod_eq_of_lt (by omega)]
        refine ⟨w, hwinj, fun i => by rw [hwnext i]; exact hvedge _, fun i => by rw [hwnext i]; exact hvnoHH _, ?_, ?_⟩
        · intro h0; apply hvnoHH ⟨(j.val + 1 + 2 * m) % k, Nat.mod_lt _ (by omega)⟩
          have h1 : w ⟨2 * m, by omega⟩ ∈ H := by rw [hw_last]; exact hjH
          have h2 : w (next ⟨2 * m, by omega⟩) ∈ H := by rw [hnext_last]; exact h0
          rw [hwnext] at h2; exact ⟨h1, h2⟩
        · intro hlast; apply hvnoHH ⟨(j.val + 1 + (2 * m - 1)) % k, Nat.mod_lt _ (by omega)⟩
          have h2 : w (next ⟨2 * m - 1, by omega⟩) ∈ H := by rw [hnext_prevlast, hw_last]; exact hjH
          rw [hwnext] at h2; exact ⟨hlast, h2⟩
      · push Not at hexH
        exact ⟨v, hvinj, hvedge, hvnoHH, hexH _, hexH _⟩
    obtain ⟨w, hwinj, hwedge, hwnoHH, hw0not, hwlastnot⟩ := hshift
    -- Low incidence lemma for w
    have hw_low_inc : ∀ i : Fin k, w i ∉ H → ∀ e ∈ E, w i ∈ e →
        e = {w (prev i), w i} ∨ e = {w i, w (next i)} := by
      intro i hnotH e heE hwe
      have hwiS : w i ∈ supp E := Finset.mem_biUnion.mpr ⟨_, hwedge i, by simp⟩
      have hdeg_eq2 : deg E (w i) = 2 := by
        have hge := hdeg2 (w i) hwiS
        have hlt : ¬ (3 ≤ deg E (w i)) := fun h => hnotH (Finset.mem_filter.mpr ⟨hwiS, h⟩)
        omega
      have he1 : ({w (prev i), w i} : Finset V) ∈ E := by
        have := hwedge (prev i); rwa [hnext_prev i] at this
      have he2 : ({w i, w (next i)} : Finset V) ∈ E := hwedge i
      have hne12 : ({w (prev i), w i} : Finset V) ≠ {w i, w (next i)} := fun h => by
        have : w (prev i) ∈ ({w i, w (next i)} : Finset V) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h2
        · have hpi := hwinj h1; exact hne_next (prev i) (by rw [hnext_prev i]; exact hpi)
        · exact hprev_ne_next i (hwinj h2)
      have hsub : ({({w (prev i), w i} : Finset V), {w i, w (next i)}} : Finset (Finset V)) ⊆ E.filter (fun f => w i ∈ f) := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
      have heq : E.filter (fun f => w i ∈ f) = {{w (prev i), w i}, {w i, w (next i)}} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; exact le_of_eq hdeg_eq2)).symm
      have hm : e ∈ E.filter (fun f => w i ∈ f) := Finset.mem_filter.mpr ⟨heE, hwe⟩
      rw [heq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    obtain ⟨hMne, hME, hMcard, hMpw, hMsupp⟩ := hbuild_alt w m hm1 (by omega) hwinj hwedge
    let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image (fun j => ({w ⟨2 * j.val, by omega⟩, w ⟨2 * j.val + 1, by omega⟩} : Finset V))
    let pickC (j : Fin m) : V :=
      if hj : j.val + 1 < m then
        let a : Fin k := ⟨2 * j.val + 1, by omega⟩
        let b : Fin k := ⟨2 * j.val + 2, by omega⟩
        if w a ∈ H then w a else w b
      else w ⟨2 * m, by omega⟩
    let C : Finset V := (Finset.univ : Finset (Fin m)).image pickC
    have hC_sub : C ⊆ supp E := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      dsimp only [pickC]
      split_ifs
      · exact Finset.mem_biUnion.mpr ⟨_, hwedge ⟨2 * j.val + 1, by omega⟩, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨_, hwedge ⟨2 * j.val + 2, by omega⟩, by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨_, hwedge ⟨2 * m, by omega⟩, by simp⟩
    have hC_card : C.card ≤ M.card := by
      rw [hMcard]; calc C.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hlast_in_C : w ⟨2 * m, by omega⟩ ∈ C := by
      refine Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [pickC]; simp [show ¬ (m - 1 + 1 < m) by omega]
    have hH_in_C : ∀ i : Fin k, i.val < 2 * m → w i ∈ H → w i ∈ C := by
      intro i hilt hiH
      have hi_gt0 : 0 < i.val := by
        by_contra h0; have hi0 : i = ⟨0, by omega⟩ := by ext; dsimp only; omega
        rw [hi0] at hiH; exact hw0not hiH
      have hi_lt_last : i.val < 2 * m - 1 := by
        by_contra hge; have hilast : i = ⟨2 * m - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hilast] at hiH; exact hwlastnot hiH
      rcases Nat.even_or_odd i.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- i = 2 * r with 1 ≤ r < m: j = r - 1 has j + 1 < m and 2*j + 2 = 2*r = i
        let j : Fin m := ⟨r - 1, by omega⟩
        have hjlt : j.val + 1 < m := by dsimp only [j]; omega
        have hb_eq : (⟨2 * j.val + 2, by omega⟩ : Fin k) = i := by ext; dsimp only [j]; omega
        have hnext_a : next ⟨2 * j.val + 1, by omega⟩ = i := by
          ext; dsimp only [next, j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hanot : w ⟨2 * j.val + 1, by omega⟩ ∉ H := fun h => hwnoHH ⟨2 * j.val + 1, by omega⟩ ⟨h, by rwa [hnext_a]⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [pickC]; simp [hjlt, hanot, hb_eq]
      · -- i = 2 * r + 1 with r + 1 < m
        let j : Fin m := ⟨r, by omega⟩
        have hjlt : j.val + 1 < m := by dsimp only [j]; omega
        have ha_eq : (⟨2 * j.val + 1, by omega⟩ : Fin k) = i := by ext; dsimp only [j]; omega
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [pickC]; simp [hjlt, ha_eq, hiH]
    refine ⟨M, C, hMne, hME, hC_sub, hC_card, hMpw, ?_⟩
    intro e he ⟨z, hz⟩
    have heE := (Finset.mem_sdiff.mp he).1
    have heM := (Finset.mem_sdiff.mp he).2
    have hze := (Finset.mem_inter.mp hz).1
    have hzM := (Finset.mem_inter.mp hz).2
    obtain ⟨j, hzj⟩ := hMsupp z hzM
    have hex_i : ∃ i : Fin k, i.val < 2 * m ∧ z = w i ∧ (i.val = 2 * j.val ∨ i.val = 2 * j.val + 1) := by
      rcases hzj with rfl | rfl
      · exact ⟨⟨2 * j.val, by omega⟩, by dsimp only; omega, rfl, Or.inl rfl⟩
      · exact ⟨⟨2 * j.val + 1, by omega⟩, by dsimp only; omega, rfl, Or.inr rfl⟩
    obtain ⟨i, hilt, rfl, hi_val⟩ := hex_i
    by_cases hiH : w i ∈ H
    · exact ⟨w i, Finset.mem_inter.mpr ⟨hze, hH_in_C i hilt hiH⟩⟩
    · rcases hw_low_inc i hiH e heE hze with rfl | rfl
      · rcases hi_val with h2j | h2j1
        · by_cases hj0 : j.val = 0
          · have hp_last : prev i = ⟨2 * m, by omega⟩ := by
              ext; dsimp only [prev]; have : i.val = 0 := by omega
              rw [this]; simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
            rw [hp_last]
            exact ⟨w ⟨2 * m, by omega⟩, Finset.mem_inter.mpr ⟨by simp, hlast_in_C⟩⟩
          · let j' : Fin m := ⟨j.val - 1, by omega⟩
            have hj'lt : j'.val + 1 < m := by dsimp only [j']; omega
            have hp_eq : prev i = ⟨2 * j'.val + 1, by omega⟩ := by
              ext; dsimp only [prev, j']
              have : i.val + k - 1 = k + (2 * (j.val - 1) + 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hi_eq : i = ⟨2 * j'.val + 2, by omega⟩ := by ext; dsimp only [j']; omega
            refine ⟨pickC j', Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j')⟩⟩
            have h1 : w (prev i) = w ⟨2 * j'.val + 1, by omega⟩ := congrArg w hp_eq
            have h2 : w i = w ⟨2 * j'.val + 2, by omega⟩ := congrArg w hi_eq
            dsimp only [pickC]; simp only [hj'lt, dite_true]; rw [h1, h2]; split_ifs <;> simp
        · exfalso; apply heM
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hp_eq : prev i = ⟨2 * j.val, by omega⟩ := by
            ext; dsimp only [prev]
            have : i.val + k - 1 = k + 2 * j.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by ext; exact h2j1
          have h1 : w ⟨2 * j.val, by omega⟩ = w (prev i) := congrArg w hp_eq.symm
          have h2 : w ⟨2 * j.val + 1, by omega⟩ = w i := congrArg w hi_eq.symm
          rw [h1, h2]
      · rcases hi_val with h2j | h2j1
        · exfalso; apply heM
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hi_eq : i = ⟨2 * j.val, by omega⟩ := by ext; exact h2j
          have hn_eq : next i = ⟨2 * j.val + 1, by omega⟩ := by
            ext; dsimp only [next]; rw [h2j, Nat.mod_eq_of_lt (by omega)]
          have h1 : w ⟨2 * j.val, by omega⟩ = w i := congrArg w hi_eq.symm
          have h2 : w ⟨2 * j.val + 1, by omega⟩ = w (next i) := congrArg w hn_eq.symm
          rw [h1, h2]
        · by_cases hjlast : j.val + 1 < m
          · have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by ext; exact h2j1
            have hn_eq : next i = ⟨2 * j.val + 2, by omega⟩ := by
              ext; dsimp only [next]; rw [h2j1, Nat.mod_eq_of_lt (by omega)]
            refine ⟨pickC j, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
            have h1 : w i = w ⟨2 * j.val + 1, by omega⟩ := congrArg w hi_eq
            have h2 : w (next i) = w ⟨2 * j.val + 2, by omega⟩ := congrArg w hn_eq
            dsimp only [pickC]; simp only [hjlast, dite_true]; rw [h1, h2]; split_ifs <;> simp
          · have hn_last : next i = ⟨2 * m, by omega⟩ := by
              ext; dsimp only [next]; have : i.val + 1 = 2 * m := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hn_last]
            exact ⟨w ⟨2 * m, by omega⟩, Finset.mem_inter.mpr ⟨by simp, hlast_in_C⟩⟩

-- Main theorem: FourHighLinkAnchors (by strong induction on E.card!)
theorem four_high_link_anchors [Fintype V] (E : Finset (Finset V))
    (hEne : E.Nonempty) (hE2 : ∀ e ∈ E, e.card = 2)
    (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x) (hH4 : (high E).card ≤ 4) :
    ∃ M C, cert E M C := by
  classical
  induction hn : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    -- Case 1: Is there a nonempty subgraph D ⊆ E with no high-high edge and min deg ≥ 2?
    by_cases hfor : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
        (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1
    · -- Forest! Check whether low-low edges are pairwise disjoint
      by_cases hLL : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
          Disjoint e (high E) → Disjoint f (high E) → Disjoint e f
      · -- Base case: apply TuzaShortForestMatchingCover!
        obtain ⟨M, C, hMne, hME, hCsupp, hCcard, hMpw, hCcov⟩ :=
          Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.ShortForest.short_forest_matching_cover E ⟨hEne, hE2, hdeg2, hfor⟩ hH4 hLL
        exact ⟨M, C, hMne, hME, hCsupp, hCcard, hMpw, fun e he _ => hCcov e he⟩
      · -- Two distinct low-low edges share a vertex b: contract u - a - b - c - v to u - a - v!
        push Not at hLL
        obtain ⟨e₁, he1E, e₂, he2E, he12, hd1, hd2, hnotd⟩ := hLL
        obtain ⟨b, hb1, hb2⟩ := Finset.not_disjoint_iff.mp hnotd
        have he1_er : (e₁.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb1, hE2 e₁ he1E]
        have he2_er : (e₂.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb2, hE2 e₂ he2E]
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp he1_er
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp he2_er
        have hab : a ≠ b := (Finset.mem_erase.mp (by rw [ha_eq]; simp)).1
        have hcb : c ≠ b := (Finset.mem_erase.mp (by rw [hc_eq]; simp)).1
        have he1_eq : e₁ = {a, b} := by
          have := (Finset.insert_erase hb1).symm; rw [ha_eq] at this; rw [this, Finset.pair_comm]
        have he2_eq : e₂ = {b, c} := by
          have := (Finset.insert_erase hb2).symm; rw [hc_eq] at this; exact this
        subst he1_eq; subst he2_eq
        have hac : a ≠ c := fun h => he12 (by rw [h, Finset.pair_comm])
        have haS : a ∈ supp E := Finset.mem_biUnion.mpr ⟨{a, b}, he1E, by simp⟩
        have hbS : b ∈ supp E := Finset.mem_biUnion.mpr ⟨{a, b}, he1E, by simp⟩
        have hcS : c ∈ supp E := Finset.mem_biUnion.mpr ⟨{b, c}, he2E, by simp⟩
        have ha_notH : a ∉ high E := fun h => Finset.disjoint_left.mp hd1 (by simp) h
        have hb_notH : b ∉ high E := fun h => Finset.disjoint_left.mp hd1 (by simp) h
        have hc_notH : c ∉ high E := fun h => Finset.disjoint_left.mp hd2 (by simp) h
        have hdeg_a : deg E a = 2 := by
          have := hdeg2 a haS; have : ¬ (3 ≤ deg E a) := fun h => ha_notH (Finset.mem_filter.mpr ⟨haS, h⟩); omega
        have hdeg_b : deg E b = 2 := by
          have := hdeg2 b hbS; have : ¬ (3 ≤ deg E b) := fun h => hb_notH (Finset.mem_filter.mpr ⟨hbS, h⟩); omega
        have hdeg_c : deg E c = 2 := by
          have := hdeg2 c hcS; have : ¬ (3 ≤ deg E c) := fun h => hc_notH (Finset.mem_filter.mpr ⟨hcS, h⟩); omega
        -- Find a's other neighbor u and c's other neighbor v
        obtain ⟨u, huS, hua, hunotb, hau_E⟩ := exists_neighbor_of_deg_ge E (supp E) hE2 (Finset.Subset.refl _) a {b}
          (by rw [Finset.card_singleton]; omega)
        obtain ⟨v, hvS, hvc, hvnotb, hcv_E⟩ := exists_neighbor_of_deg_ge E (supp E) hE2 (Finset.Subset.refl _) c {b}
          (by rw [Finset.card_singleton]; omega)
        have hub : u ≠ b := fun h => hunotb (by simp [h])
        have hvb : v ≠ b := fun h => hvnotb (by simp [h])
        -- Helper: no cycle in J
        have hno_cyc_J : ∀ D ⊆ E, D.Nonempty → (∀ e ∈ D, ¬ e ⊆ high E) → (∀ x ∈ supp D, 2 ≤ deg D x) → False := by
          intro D hDE hDne hDno hDmin
          obtain ⟨x, hx, hx1⟩ := hfor D hDE hDne hDno
          have := hDmin x hx; omega
        -- u ≠ c (else a-b-c-a is a 3-cycle in J)
        have huc : u ≠ c := by
          intro h; subst h
          let D : Finset (Finset V) := {{a, b}, {b, u}, {a, u}}
          have h12 : ({a, b} : Finset V) ≠ {b, u} := he12
          have h13 : ({a, b} : Finset V) ≠ {a, u} := fun hh => hub (by
            have : u ∈ ({a, b} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact False.elim (hua rfl); rfl])
          have h23 : ({b, u} : Finset V) ≠ {a, u} := fun hh => hab (by
            have : a ∈ ({b, u} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [rfl; exact False.elim (hua rfl)])
          apply hno_cyc_J D (by intro f hf; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl | rfl <;> assumption)
            ⟨{a, b}, by simp [D]⟩
            (by intro f hf hsub; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl | rfl <;> [exact ha_notH (hsub (by simp)); exact hb_notH (hsub (by simp)); exact ha_notH (hsub (by simp))])
          intro w hw
          have hwc : w = a ∨ w = b ∨ w = u := by
            rcases Finset.mem_biUnion.mp hw with ⟨f, hf, hwf⟩
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hwf; rcases hwf with rfl | rfl <;> simp)
          dsimp only [deg]
          rcases hwc with hwa | hwb | hwu
          · rw [hwa]; have hle := Finset.card_le_card (show ({({a, b} : Finset V), {a, u}} : Finset (Finset V)) ⊆ D.filter (fun f => a ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h13] at hle; exact hle
          · rw [hwb]; have hle := Finset.card_le_card (show ({({a, b} : Finset V), {b, u}} : Finset (Finset V)) ⊆ D.filter (fun f => b ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h12] at hle; exact hle
          · rw [hwu]; have hle := Finset.card_le_card (show ({({b, u} : Finset V), {a, u}} : Finset (Finset V)) ⊆ D.filter (fun f => u ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h23] at hle; exact hle
        -- v ≠ a (else a-b-c-a is a 3-cycle in J)
        have hva : v ≠ a := by
          intro h; subst h
          have hca_E : ({v, c} : Finset V) ∈ E := by rw [Finset.pair_comm]; exact hcv_E
          let D : Finset (Finset V) := {{v, b}, {b, c}, {v, c}}
          have h12 : ({v, b} : Finset V) ≠ {b, c} := he12
          have h13 : ({v, b} : Finset V) ≠ {v, c} := fun hh => hcb (by
            have : c ∈ ({v, b} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact False.elim (hac rfl); rfl])
          have h23 : ({b, c} : Finset V) ≠ {v, c} := fun hh => hab (by
            have : v ∈ ({b, c} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [rfl; exact False.elim (hac rfl)])
          apply hno_cyc_J D (by intro f hf; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl | rfl <;> assumption)
            ⟨{v, b}, by simp [D]⟩
            (by intro f hf hsub; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl | rfl <;> [exact ha_notH (hsub (by simp)); exact hb_notH (hsub (by simp)); exact ha_notH (hsub (by simp))])
          intro w hw
          have hwc : w = v ∨ w = b ∨ w = c := by
            rcases Finset.mem_biUnion.mp hw with ⟨f, hf, hwf⟩
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hwf; rcases hwf with rfl | rfl <;> simp)
          dsimp only [deg]
          rcases hwc with hwv | hwb | hwc'
          · rw [hwv]; have hle := Finset.card_le_card (show ({({v, b} : Finset V), {v, c}} : Finset (Finset V)) ⊆ D.filter (fun f => v ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h13] at hle; exact hle
          · rw [hwb]; have hle := Finset.card_le_card (show ({({v, b} : Finset V), {b, c}} : Finset (Finset V)) ⊆ D.filter (fun f => b ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h12] at hle; exact hle
          · rw [hwc']; have hle := Finset.card_le_card (show ({({b, c} : Finset V), {v, c}} : Finset (Finset V)) ⊆ D.filter (fun f => c ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair h23] at hle; exact hle
        -- u ≠ v (else u-a-b-c-u is a 4-cycle in J)
        have huv : u ≠ v := by
          intro h; subst h
          let D : Finset (Finset V) := {{a, u}, {a, b}, {b, c}, {c, u}}
          have hn1 : ({a, u} : Finset V) ≠ {a, b} := fun hh => hub (by
            have : u ∈ ({a, b} : Finset V) := by rw [← hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact False.elim (hua rfl); rfl])
          have hn2 : ({a, u} : Finset V) ≠ {c, u} := fun hh => hac (by
            have : a ∈ ({c, u} : Finset V) := by rw [← hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [rfl; exact False.elim (hua rfl)])
          have hn3 : ({b, c} : Finset V) ≠ {c, u} := fun hh => hub (by
            have : u ∈ ({b, c} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [rfl; exact False.elim (huc rfl)])
          apply hno_cyc_J D (by intro f hf; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl | rfl | rfl <;> assumption)
            ⟨{a, b}, by simp [D]⟩
            (by intro f hf hsub; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
                rcases hf with rfl | rfl | rfl | rfl <;> [exact ha_notH (hsub (by simp)); exact ha_notH (hsub (by simp)); exact hb_notH (hsub (by simp)); exact hc_notH (hsub (by simp))])
          intro w hw
          have hwc : w = u ∨ w = a ∨ w = b ∨ w = c := by
            rcases Finset.mem_biUnion.mp hw with ⟨f, hf, hwf⟩
            simp only [D, Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl | rfl | rfl <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hwf; rcases hwf with rfl | rfl <;> simp)
          dsimp only [deg]
          rcases hwc with hwu | hwa | hwb | hwc'
          · rw [hwu]; have hle := Finset.card_le_card (show ({({a, u} : Finset V), {c, u}} : Finset (Finset V)) ⊆ D.filter (fun f => u ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair hn2] at hle; exact hle
          · rw [hwa]; have hle := Finset.card_le_card (show ({({a, u} : Finset V), {a, b}} : Finset (Finset V)) ⊆ D.filter (fun f => a ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair hn1] at hle; exact hle
          · rw [hwb]; have hle := Finset.card_le_card (show ({({a, b} : Finset V), {b, c}} : Finset (Finset V)) ⊆ D.filter (fun f => b ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair he12] at hle; exact hle
          · rw [hwc']; have hle := Finset.card_le_card (show ({({b, c} : Finset V), {c, u}} : Finset (Finset V)) ⊆ D.filter (fun f => c ∈ f) by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf; rcases hf with rfl | rfl <;> simp [D])
            rw [Finset.card_pair hn3] at hle; exact hle
        -- Exact incident edges of a, b, c in E
        have ha_edges : E.filter (fun f => a ∈ f) = {{a, u}, {a, b}} := by
          have hne : ({a, u} : Finset V) ≠ {a, b} := fun hh => hub (by
            have : u ∈ ({a, b} : Finset V) := by rw [← hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact False.elim (hua rfl); rfl])
          have hsub : ({({a, u} : Finset V), {a, b}} : Finset (Finset V)) ⊆ E.filter (fun f => a ∈ f) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq hdeg_a)).symm
        have hb_edges : E.filter (fun f => b ∈ f) = {{a, b}, {b, c}} := by
          have hsub : ({({a, b} : Finset V), {b, c}} : Finset (Finset V)) ⊆ E.filter (fun f => b ∈ f) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair he12]; exact le_of_eq hdeg_b)).symm
        have hc_edges : E.filter (fun f => c ∈ f) = {{b, c}, {c, v}} := by
          have hne : ({b, c} : Finset V) ≠ {c, v} := fun hh => hvb (by
            have : v ∈ ({b, c} : Finset V) := by rw [hh]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [rfl; exact False.elim (hvc rfl)])
          have hsub : ({({b, c} : Finset V), {c, v}} : Finset (Finset V)) ⊆ E.filter (fun f => c ∈ f) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq hdeg_c)).symm
        have hav_notE : ({a, v} : Finset V) ∉ E := by
          intro hmem
          have hm : ({a, v} : Finset V) ∈ E.filter (fun f => a ∈ f) := Finset.mem_filter.mpr ⟨hmem, by simp⟩
          rw [ha_edges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · have : v ∈ ({a, u} : Finset V) := by rw [← h1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hva rfl; exact huv rfl]
          · have : v ∈ ({a, b} : Finset V) := by rw [← h2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hva rfl; exact hvb rfl]
        -- Contract: E' = insert {a, v} (E \ {{a, b}, {b, c}, {c, v}})
        let remE : Finset (Finset V) := {{a, b}, {b, c}, {c, v}}
        let E' : Finset (Finset V) := insert {a, v} (E \ remE)
        have hrem_sub : remE ⊆ E := by
          intro f hf; simp only [remE, Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl <;> assumption
        have hrem_card : remE.card = 3 := by
          have h13 : ({a, b} : Finset V) ≠ {c, v} := fun h => by
            have : a ∈ ({c, v} : Finset V) := by rw [← h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hac rfl; exact hva rfl]
          have h23 : ({b, c} : Finset V) ≠ {c, v} := fun h => by
            have : v ∈ ({b, c} : Finset V) := by rw [h]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hvb rfl; exact hvc rfl]
          dsimp only [remE]; rw [Finset.card_insert_of_notMem (by simp [he12, h13]), Finset.card_pair h23]
        have hE'_card : E'.card < n := by
          have hnot : ({a, v} : Finset V) ∉ E \ remE := fun h => hav_notE (Finset.mem_sdiff.mp h).1
          have h3le : 3 ≤ E.card := by rw [← hrem_card]; exact Finset.card_le_card hrem_sub
          dsimp only [E']; rw [Finset.card_insert_of_notMem hnot, Finset.card_sdiff, Finset.inter_eq_left.mpr hrem_sub, hrem_card]
          omega
        have hE'_2 : ∀ e ∈ E', e.card = 2 := by
          intro e he; rcases Finset.mem_insert.mp he with rfl | he'
          · exact Finset.card_pair hva.symm
          · exact hE2 e (Finset.mem_sdiff.mp he').1
        have hb_not_E' : ∀ e ∈ E', b ∉ e := by
          intro e he hbe
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hbe
            rcases hbe with rfl | rfl <;> [exact hab rfl; exact hvb rfl]
          · have hm : e ∈ E.filter (fun f => b ∈ f) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he').1, hbe⟩
            rw [hb_edges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact (Finset.mem_sdiff.mp he').2 (by rcases hm with rfl | rfl <;> simp [remE])
        have hc_not_E' : ∀ e ∈ E', c ∉ e := by
          intro e he hce
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hce
            rcases hce with rfl | rfl <;> [exact hac rfl; exact hvc rfl]
          · have hm : e ∈ E.filter (fun f => c ∈ f) := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he').1, hce⟩
            rw [hc_edges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact (Finset.mem_sdiff.mp he').2 (by rcases hm with rfl | rfl <;> simp [remE])
        have hsupp_E'_sub : supp E' ⊆ supp E := by
          intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨e, he, hze⟩
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
            rcases hze with rfl | rfl <;> assumption
          · exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_sdiff.mp he').1, hze⟩
        have hdeg_E'_eq : ∀ x : V, x ≠ b → x ≠ c → deg E' x = deg E x := by
          intro x hxb hxc
          by_cases hxa : x = a
          · subst hxa
            have h1 : E'.filter (fun f => x ∈ f) = {{x, u}, {x, v}} := by
              ext f; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | ⟨hfE, hfnot⟩, hxf⟩
                · exact Or.inr rfl
                · have hm : f ∈ E.filter (fun g => x ∈ g) := Finset.mem_filter.mpr ⟨hfE, hxf⟩
                  rw [ha_edges] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · exact Or.inl rfl
                  · exact False.elim (hfnot (by simp [remE]))
              · rintro (rfl | rfl)
                · refine ⟨Or.inr ⟨hau_E, ?_⟩, by simp⟩
                  simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                  rintro (h1 | h2 | h3)
                  · have : u ∈ ({x, b} : Finset V) := by rw [← h1]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact hua rfl; exact hub rfl]
                  · have : x ∈ ({b, c} : Finset V) := by rw [← h2]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact hab rfl; exact hac rfl]
                  · have : x ∈ ({c, v} : Finset V) := by rw [← h3]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact hac rfl; exact hva rfl]
                · exact ⟨Or.inl rfl, by simp⟩
            have hne : ({x, u} : Finset V) ≠ {x, v} := fun h => huv (by
              have : u ∈ ({x, v} : Finset V) := by rw [← h]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> [exact False.elim (hua rfl); rfl])
            dsimp only [deg]; rw [h1, Finset.card_pair hne]; exact hdeg_a.symm
          · by_cases hxv : x = v
            · subst hxv
              have hcv_in : ({c, x} : Finset V) ∈ E.filter (fun f => x ∈ f) := Finset.mem_filter.mpr ⟨hcv_E, by simp⟩
              have hav_not : ({a, x} : Finset V) ∉ (E.filter (fun f => x ∈ f)).erase {c, x} := fun h =>
                hav_notE (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
              have h1 : E'.filter (fun f => x ∈ f) = insert {a, x} ((E.filter (fun f => x ∈ f)).erase {c, x}) := by
                ext f; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨hfE, hfnot⟩, hxf⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨fun h => hfnot (by rw [h]; simp [remE]), hfE, hxf⟩
                · rintro (rfl | ⟨hne, hfE, hxf⟩)
                  · exact ⟨Or.inl rfl, by simp⟩
                  · refine ⟨Or.inr ⟨hfE, ?_⟩, hxf⟩
                    simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                    rintro (rfl | rfl | rfl)
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxf; rcases hxf with rfl | rfl <;> [exact hva rfl; exact hvb rfl]
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxf; rcases hxf with rfl | rfl <;> [exact hvb rfl; exact hvc rfl]
                    · exact hne rfl
              dsimp only [deg]
              rw [h1, Finset.card_insert_of_notMem hav_not, Finset.card_erase_of_mem hcv_in]
              have hpos : 1 ≤ (E.filter (fun f => x ∈ f)).card := Finset.card_pos.mpr ⟨_, hcv_in⟩
              omega
            · have h1 : E'.filter (fun f => x ∈ f) = E.filter (fun f => x ∈ f) := by
                ext f; simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff]
                constructor
                · rintro ⟨rfl | ⟨hfE, _⟩, hxf⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hxf; rcases hxf with rfl | rfl <;> [exact False.elim (hxa rfl); exact False.elim (hxv rfl)]
                  · exact ⟨hfE, hxf⟩
                · rintro ⟨hfE, hxf⟩
                  refine ⟨Or.inr ⟨hfE, ?_⟩, hxf⟩
                  simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                  rintro (rfl | rfl | rfl) <;> (simp only [Finset.mem_insert, Finset.mem_singleton] at hxf; rcases hxf with rfl | rfl <;> contradiction)
              dsimp only [deg]; rw [h1]
        have hE'_deg2 : ∀ x ∈ supp E', 2 ≤ deg E' x := by
          intro x hx
          have hxb : x ≠ b := fun h => by
            rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩; exact hb_not_E' e he (h ▸ hxe)
          have hxc : x ≠ c := fun h => by
            rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩; exact hc_not_E' e he (h ▸ hxe)
          rw [hdeg_E'_eq x hxb hxc]; exact hdeg2 x (hsupp_E'_sub hx)
        have hE'_H4 : (high E').card ≤ 4 := by
          have hsub : high E' ⊆ high E := by
            intro x hx
            have hxS := (Finset.mem_filter.mp hx).1
            have hx3 := (Finset.mem_filter.mp hx).2
            have hxb : x ≠ b := fun h => by rcases Finset.mem_biUnion.mp hxS with ⟨e, he, hxe⟩; exact hb_not_E' e he (h ▸ hxe)
            have hxc : x ≠ c := fun h => by rcases Finset.mem_biUnion.mp hxS with ⟨e, he, hxe⟩; exact hc_not_E' e he (h ▸ hxe)
            rw [hdeg_E'_eq x hxb hxc] at hx3
            exact Finset.mem_filter.mpr ⟨hsupp_E'_sub hxS, hx3⟩
          exact le_trans (Finset.card_le_card hsub) hH4
        obtain ⟨M', C', hM'ne, hM'sub, hC'sub, hC'card, hM'pw, hC'cov⟩ :=
          ih E'.card hE'_card E' ⟨{a, v}, by simp [E']⟩ hE'_2 hE'_deg2 hE'_H4 rfl
        have hb_not_M' : b ∉ supp M' := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨e, he, hbe⟩; exact hb_not_E' e (hM'sub he) hbe
        have hc_not_M' : c ∉ supp M' := fun h => by
          rcases Finset.mem_biUnion.mp h with ⟨e, he, hce⟩; exact hc_not_E' e (hM'sub he) hce
        have hM'rest_sub : M'.erase {a, v} ⊆ E := by
          intro e he
          have hene := (Finset.mem_erase.mp he).1
          have heE' := hM'sub (Finset.mem_erase.mp he).2
          rcases Finset.mem_insert.mp heE' with h1 | h2
          · exact False.elim (hene h1)
          · exact (Finset.mem_sdiff.mp h2).1
        -- Lift (M', C') from E' back to E!
        by_cases hav_in_M' : ({a, v} : Finset V) ∈ M'
        · -- Subcase A: {a, v} ∈ M' -> M = (M'.erase {a, v}) ∪ {{a, b}, {c, v}}, C = insert b C'
          let M : Finset (Finset V) := insert {a, b} (insert {c, v} (M'.erase {a, v}))
          let C : Finset V := insert b C'
          have hd_ab_cv : Disjoint ({a, b} : Finset V) ({c, v} : Finset V) :=
            disjoint_pair_of_ne hac hva.symm hcb.symm hvb.symm
          have hd_ab_M' : ∀ e ∈ M'.erase {a, v}, Disjoint ({a, b} : Finset V) e := by
            intro e he
            have hne := (Finset.mem_erase.mp he).1
            have heM' := (Finset.mem_erase.mp he).2
            have hd_av := hM'pw {a, v} hav_in_M' e heM' hne.symm
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact Finset.disjoint_left.mp hd_av (by simp) hz2
            · exact hb_not_E' e (hM'sub heM') hz2
          have hd_cv_M' : ∀ e ∈ M'.erase {a, v}, Disjoint ({c, v} : Finset V) e := by
            intro e he
            have hne := (Finset.mem_erase.mp he).1
            have heM' := (Finset.mem_erase.mp he).2
            have hd_av := hM'pw {a, v} hav_in_M' e heM' hne.symm
            rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact hc_not_E' e (hM'sub heM') hz2
            · exact Finset.disjoint_left.mp hd_av (by simp) hz2
          have hM_card : M.card = M'.card + 1 := by
            have hnot1 : ({c, v} : Finset V) ∉ M'.erase {a, v} := fun h =>
              hc_not_E' {c, v} (hM'sub (Finset.mem_erase.mp h).2) (by simp)
            have hnot2 : ({a, b} : Finset V) ∉ insert {c, v} (M'.erase {a, v}) := by
              simp only [Finset.mem_insert]; rintro (h | h)
              · have h1 : a ∈ ({a, b} : Finset V) := by simp
                have h2 : a ∈ ({c, v} : Finset V) := by rw [← h]; exact h1
                exact Finset.disjoint_left.mp hd_ab_cv h1 h2
              · exact hb_not_E' {a, b} (hM'sub (Finset.mem_erase.mp h).2) (by simp)
            dsimp only [M]
            rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1, Finset.card_erase_of_mem hav_in_M']
            have hpos : 1 ≤ M'.card := Finset.card_pos.mpr ⟨_, hav_in_M'⟩
            omega
          refine ⟨M, C, ⟨{a, b}, by simp [M]⟩, ?_, ?_, by have h1 : C.card ≤ C'.card + 1 := Finset.card_insert_le b C'; omega, ?_, ?_⟩
          · intro e he; simp only [M, Finset.mem_insert] at he
            rcases he with rfl | rfl | he' <;> [exact he1E; exact hcv_E; exact hM'rest_sub he']
          · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hbS
            · exact hsupp_E'_sub (hC'sub hz')
          · intro e he f hf hef
            simp only [M, Finset.mem_insert] at he hf
            rcases he with rfl | rfl | he' <;> rcases hf with rfl | rfl | hf'
            · exact False.elim (hef rfl)
            · exact hd_ab_cv
            · exact hd_ab_M' f hf'
            · exact hd_ab_cv.symm
            · exact False.elim (hef rfl)
            · exact hd_cv_M' f hf'
            · exact (hd_ab_M' e he').symm
            · exact (hd_cv_M' e he').symm
            · exact hM'pw e (Finset.mem_erase.mp he').2 f (Finset.mem_erase.mp hf').2 hef
          · intro e he ⟨z, hz⟩
            have heE := (Finset.mem_sdiff.mp he).1
            have heM := (Finset.mem_sdiff.mp he).2
            have hze := (Finset.mem_inter.mp hz).1
            have hzM := (Finset.mem_inter.mp hz).2
            by_cases heb : b ∈ e
            · exact ⟨b, Finset.mem_inter.mpr ⟨heb, by simp [C]⟩⟩
            · have he_not_rem : e ∉ remE := by
                simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl | rfl)
                · exact heb (by simp)
                · exact heb (by simp)
                · exact heM (by simp [M])
              have heE' : e ∈ E' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨heE, he_not_rem⟩)
              have he_not_M' : e ∉ M' := by
                intro hm
                by_cases h1 : e = {a, v}
                · exact hav_notE (h1 ▸ heE)
                · exact heM (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1, hm⟩)))
              have hz_in_M' : z ∈ supp M' := by
                rcases Finset.mem_biUnion.mp hzM with ⟨f, hfM, hzf⟩
                simp only [M, Finset.mem_insert] at hfM
                rcases hfM with rfl | rfl | hf'
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
                  rcases hzf with hz1 | hz2
                  · rw [hz1]; exact Finset.mem_biUnion.mpr ⟨{a, v}, hav_in_M', by simp⟩
                  · exact False.elim (heb (hz2 ▸ hze))
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
                  rcases hzf with hz1 | hz2
                  · exact False.elim (hc_not_E' e heE' (hz1 ▸ hze))
                  · rw [hz2]; exact Finset.mem_biUnion.mpr ⟨{a, v}, hav_in_M', by simp⟩
                · exact Finset.mem_biUnion.mpr ⟨f, (Finset.mem_erase.mp hf').2, hzf⟩
              obtain ⟨w, hw⟩ := hC'cov e (Finset.mem_sdiff.mpr ⟨heE', he_not_M'⟩) ⟨z, Finset.mem_inter.mpr ⟨hze, hz_in_M'⟩⟩
              exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩
        · -- {a, v} ∉ M', so M' ⊆ E!
          have hM'_sub_E : M' ⊆ E := fun e he => hM'rest_sub (Finset.mem_erase.mpr ⟨fun h => hav_in_M' (h ▸ he), he⟩)
          -- Helper: adding {b, c} to M' and either b or c to C'
          have hadd_bc : ∀ x0 : V, (x0 = b ∨ x0 = c) →
              (∀ e ∈ ({({a, b} : Finset V), {c, v}} : Finset (Finset V)),
                (e ∩ insert x0 C').Nonempty) →
              ∃ M C, cert E M C := by
            intro x0 hx0 hcov_ab_cv
            let M : Finset (Finset V) := insert {b, c} M'
            let C : Finset V := insert x0 C'
            have hbc_not : ({b, c} : Finset V) ∉ M' := fun h => hb_not_E' {b, c} (hM'sub h) (by simp)
            have hbc_disj : ∀ e ∈ M', Disjoint ({b, c} : Finset V) e := by
              intro e he; rw [Finset.disjoint_left]; intro z hz1 hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
              rcases hz1 with rfl | rfl
              · exact hb_not_E' e (hM'sub he) hz2
              · exact hc_not_E' e (hM'sub he) hz2
            refine ⟨M, C, ⟨{b, c}, by simp [M]⟩, ?_, ?_, ?_, ?_, ?_⟩
            · intro e he; rcases Finset.mem_insert.mp he with rfl | he' <;> [exact he2E; exact hM'_sub_E he']
            · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · rcases hx0 with rfl | rfl <;> assumption
              · exact hsupp_E'_sub (hC'sub hz')
            · dsimp only [M, C]; rw [Finset.card_insert_of_notMem hbc_not]; linarith [Finset.card_insert_le x0 C']
            · intro e he f hf hef
              rcases Finset.mem_insert.mp he with rfl | he' <;> rcases Finset.mem_insert.mp hf with rfl | hf'
              · exact False.elim (hef rfl)
              · exact hbc_disj f hf'
              · exact (hbc_disj e he').symm
              · exact hM'pw e he' f hf' hef
            · intro e he ⟨z, hz⟩
              have heE := (Finset.mem_sdiff.mp he).1
              have heM := (Finset.mem_sdiff.mp he).2
              have hze := (Finset.mem_inter.mp hz).1
              have hzM := (Finset.mem_inter.mp hz).2
              by_cases h1 : e = {a, b}
              · subst h1; exact hcov_ab_cv {a, b} (by simp)
              · by_cases h2 : e = {c, v}
                · subst h2; exact hcov_ab_cv {c, v} (by simp)
                · have he_not_rem : e ∉ remE := by
                    simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                    rintro (rfl | rfl | rfl)
                    · exact h1 rfl
                    · exact heM (by simp [M])
                    · exact h2 rfl
                  have heE' : e ∈ E' := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨heE, he_not_rem⟩)
                  have he_not_M' : e ∉ M' := fun hm => heM (Finset.mem_insert_of_mem hm)
                  have hz_in_M' : z ∈ supp M' := by
                    rcases Finset.mem_biUnion.mp hzM with ⟨f, hfM, hzf⟩
                    rcases Finset.mem_insert.mp hfM with rfl | hf'
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
                      rcases hzf with rfl | rfl <;> [exact False.elim (hb_not_E' e heE' hze); exact False.elim (hc_not_E' e heE' hze)]
                    · exact Finset.mem_biUnion.mpr ⟨f, hf', hzf⟩
                  obtain ⟨w, hw⟩ := hC'cov e (Finset.mem_sdiff.mpr ⟨heE', he_not_M'⟩) ⟨z, Finset.mem_inter.mpr ⟨hze, hz_in_M'⟩⟩
                  exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2⟩⟩
          -- Check if {a, b} or {c, v} can be left uncovered by (M', C') directly!
          by_cases hkeep : (a ∈ supp M' → a ∈ C') ∧ (v ∈ supp M' → v ∈ C')
          · -- Keep (M', C') unchanged!
            refine ⟨M', C', hM'ne, hM'_sub_E, Finset.Subset.trans hC'sub hsupp_E'_sub, hC'card, hM'pw, ?_⟩
            intro e he ⟨z, hz⟩
            have heE := (Finset.mem_sdiff.mp he).1
            have heM' := (Finset.mem_sdiff.mp he).2
            have hze := (Finset.mem_inter.mp hz).1
            have hzM' := (Finset.mem_inter.mp hz).2
            by_cases h1 : e = {a, b}
            · subst h1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hze
              rcases hze with hza | hzb
              · rw [hza] at hzM'; exact ⟨a, Finset.mem_inter.mpr ⟨by simp, hkeep.1 hzM'⟩⟩
              · rw [hzb] at hzM'; exact False.elim (hb_not_M' hzM')
            · by_cases h2 : e = {b, c}
              · subst h2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hze
                rcases hze with hzb | hzc
                · rw [hzb] at hzM'; exact False.elim (hb_not_M' hzM')
                · rw [hzc] at hzM'; exact False.elim (hc_not_M' hzM')
              · by_cases h3 : e = {c, v}
                · subst h3
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hze
                  rcases hze with hzc | hzv
                  · rw [hzc] at hzM'; exact False.elim (hc_not_M' hzM')
                  · rw [hzv] at hzM'; exact ⟨v, Finset.mem_inter.mpr ⟨by simp, hkeep.2 hzM'⟩⟩
                · have he_not_rem : e ∉ remE := by
                    simp only [remE, Finset.mem_insert, Finset.mem_singleton]
                    rintro (rfl | rfl | rfl) <;> contradiction
                  exact hC'cov e (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨heE, he_not_rem⟩), heM'⟩)
                    ⟨z, Finset.mem_inter.mpr ⟨hze, hzM'⟩⟩
          · -- Either (a ∈ supp M' ∧ a ∉ C') OR (v ∈ supp M' ∧ v ∉ C'): in BOTH cases {a, v} ∈ E' \ M' meets C'!
            have hav_hit : ({a, v} : Finset V) ∈ E' \ M' := Finset.mem_sdiff.mpr ⟨by simp [E'], hav_in_M'⟩
            have hcase_or : (a ∈ supp M' ∧ a ∉ C') ∨ (v ∈ supp M' ∧ v ∉ C') := by tauto
            rcases hcase_or with ⟨haM', hanotC'⟩ | ⟨hvM', hvnotC'⟩
            · obtain ⟨w, hw⟩ := hC'cov {a, v} hav_hit ⟨a, Finset.mem_inter.mpr ⟨by simp, haM'⟩⟩
              have hwav := (Finset.mem_inter.mp hw).1
              have hwC' := (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwav
              have hvC' : v ∈ C' := by rcases hwav with rfl | rfl <;> [exact False.elim (hanotC' hwC'); exact hwC']
              exact hadd_bc b (Or.inl rfl) (by
                intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact ⟨b, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩
                · exact ⟨v, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem hvC'⟩⟩)
            · obtain ⟨w, hw⟩ := hC'cov {a, v} hav_hit ⟨v, Finset.mem_inter.mpr ⟨by simp, hvM'⟩⟩
              have hwav := (Finset.mem_inter.mp hw).1
              have hwC' := (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwav
              have haC' : a ∈ C' := by rcases hwav with rfl | rfl <;> [exact hwC'; exact False.elim (hvnotC' hwC')]
              exact hadd_bc c (Or.inr rfl) (by
                intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · exact ⟨a, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem haC'⟩⟩
                · exact ⟨c, Finset.mem_inter.mpr ⟨by simp, by simp⟩⟩)
    · -- Case 1: Not a forest -> there exists nonempty D ⊆ E with no high-high edge and ∀ x ∈ supp D, deg D x ≠ 1 (hence ≥ 2!)
      push Not at hfor
      obtain ⟨D, hDE, hDne, hDnoHH, hDne1⟩ := hfor
      have hDdeg2 : ∀ x ∈ supp D, 2 ≤ deg D x := by
        intro x hx
        have hpos : 0 < deg D x := by
          rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hxe⟩⟩
        have hne1 := hDne1 x hx
        omega
      obtain ⟨k, v, hk3, hvinj, hvedge⟩ := exists_cycle_of_min_deg_two D hDne (fun e he => hE2 e (hDE he)) hDdeg2
      refine cert_of_cycle hE2 hdeg2 k v hk3 hvinj (fun i => hDE (hvedge i)) ?_
      intro i ⟨h1, h2⟩
      apply hDnoHH _ (hvedge i)
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption

end Anchors

end Conjectures.Erdos.TuzaPageAvoidanceImpliesTriangleCover.LinkAnchors

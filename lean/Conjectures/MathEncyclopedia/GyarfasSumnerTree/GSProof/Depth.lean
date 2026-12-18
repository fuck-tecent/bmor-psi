import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.GS

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS

 


theorem depthPath (a j H : ℕ) (big : (a+1)^j < H) (rel : ℕ → ℕ → Prop)
    (consec : ∀ i, i < H → rel i (i+1))
    (few : ∀ i, i ≤ H → ∀ X : Finset ℕ, (∀ x ∈ X, x < i ∧ rel x i) → X.card ≤ a) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ p j ≤ H ∧
      ∀ i k, i < k → k ≤ j → (rel (p i) (p k) ↔ k = i+1) := by
  classical
  let N := fun i => insert i ((Finset.range i).filter (fun x => rel x i))
  let B : ℕ → Finset ℕ := Nat.rec {H} (fun _ S => S.biUnion N)
  have step (x n : ℕ) : x ∈ B (n+1) ↔ ∃ y ∈ B n, x = y ∨ x < y ∧ rel x y := by
    change x ∈ (B n).biUnion N ↔ _
    simp [N]
  have mono : Monotone B := monotone_nat_of_le_succ fun n x hx =>
    (step x n).mpr ⟨x,hx,Or.inl rfl⟩
  have bound (n x : ℕ) (hx : x ∈ B n) : x ≤ H := by
    induction n generalizing x with
    | zero => exact le_of_eq (Finset.mem_singleton.mp hx)
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := (step _ _).mp hx
      exact le_trans (e.elim le_of_eq (fun e => e.1.le)) (ih _ hy)
  have card (n : ℕ) : (B n).card ≤ (a+1)^n := by
    induction n with
    | zero => change ({H} : Finset ℕ).card ≤ _; simp
    | succ n ih =>
      rw [pow_succ]
      refine le_trans (Finset.card_biUnion_le_card_mul (B n) N (a+1) ?_)
        (Nat.mul_le_mul_right _ ih)
      intro i hi
      refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (few i (bound n i hi) _ ?_) _)
      intro x hx
      simpa using hx
  have far : ∃ x, x < H ∧ x ∉ B j := by
    apply Classical.byContradiction
    intro bad
    push Not at bad
    have sub : Finset.range H ⊆ B j := fun x hx => bad x (Finset.mem_range.mp hx)
    have sz := (Finset.card_le_card sub).trans (card j)
    rw [Finset.card_range] at sz
    exact big.not_ge sz
  have reach (x : ℕ) (hx : x ≤ H) : ∃ n, x ∈ B n := by
    induction hx using Nat.decreasingInduction with
    | self => exact ⟨0,Finset.mem_singleton.mpr rfl⟩
    | of_succ x hx ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,(step _ _).mpr ⟨x+1,hn,Or.inr ⟨by omega,consec x hx⟩⟩⟩
  have build (n x : ℕ) (hx : x ∈ B n) (minim : ∀ m, x ∈ B m → n ≤ m) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ p 0 = x ∧
        (∀ i, i ≤ n → p i ∈ B (n-i)) ∧
        ∀ i k, i < k → k ≤ n → (rel (p i) (p k) ↔ k = i+1) := by
    induction n generalizing x with
    | zero =>
      refine ⟨fun i => x+i,fun i k lt => by dsimp; omega,rfl,?_,fun i k lt le => by omega⟩
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hx
    | succ n ih =>
      obtain ⟨y,hy,hxy⟩ := (step _ _).mp hx
      rcases hxy with e | ⟨lt,ed⟩
      · subst y
        exact False.elim (Nat.not_succ_le_self _ (minim n hy))
      have ym (m : ℕ) (hm : y ∈ B m) : n ≤ m :=
        Nat.le_of_succ_le_succ (minim (m+1) ((step _ _).mpr ⟨y,hm,Or.inr ⟨lt,ed⟩⟩))
      obtain ⟨q,hq,qy,qB,qrel⟩ := ih y hy ym
      let p : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i x q
      have hp : StrictMono p := by
        apply strictMono_nat_of_lt_succ
        rintro (_|i)
        · change x < q 0
          rwa [qy]
        · exact hq (Nat.lt_succ_self i)
      refine ⟨p,hp,rfl,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        · simpa [p] using qB i (by omega)
      · rintro (_|i) (_|k) hik hk
        · omega
        · change rel x (q k) ↔ _
          constructor
          · intro e
            have lt' : x < q k := lt.trans_le (qy ▸ hq.monotone (Nat.zero_le k))
            have low := minim (n-k+1) ((step _ _).mpr
              ⟨q k,qB k (by omega),Or.inr ⟨lt',e⟩⟩)
            omega
          · intro e
            have : k = 0 := by omega
            rwa [this,qy]
        · omega
        · exact (qrel i k (by omega) (by omega)).trans (by omega)
  obtain ⟨x,hx,farx⟩ := far
  have least (P : ℕ → Prop) (ex : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  obtain ⟨n,hn,hm⟩ := least (fun i => x ∈ B i) (reach x hx.le)
  obtain ⟨p,hp,_,pB,pe⟩ := build n x hn hm
  have large : j ≤ n := by
    by_contra! lt
    exact farx (mono lt.le hn)
  exact ⟨p,hp,bound _ _ (pB j large),fun i k h h' => pe i k h (h'.trans large)⟩

end GS

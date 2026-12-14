import Mathlib

/-!
From simultaneous prime pairs to disjoint clusters. Put the starting points into
residue classes modulo H+1. In one class the intervals [n,n+H] are disjoint,
so their reflections about N also have no common points.
-/

namespace FixedCluster

def good (m H B X N : ℕ) : Prop :=
  ∃ A : Finset (Finset ℕ),
    X ≤ A.card * (1 + Nat.log 2 X)^B ∧
    (∀ S ∈ A, S.card = m ∧
      (∀ p ∈ S, p.Prime ∧ (N-p).Prime ∧ N ≤ 9*p ∧ 2*p < N) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≤ q + H)) ∧
    (∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T)

def pairHits (K U N n : ℕ) : Finset ℕ :=
  (Finset.range K).filter fun i => (N-(n+U*i)).Prime ∧ (n+U*i).Prime

theorem mem_pairHits {K U N n i : ℕ} :
    i ∈ pairHits K U N n ↔ i < K ∧ (N-(n+U*i)).Prime ∧ (n+U*i).Prime := by
  simp only [pairHits, Finset.mem_filter, Finset.mem_range]

def Hits (m K U N n : ℕ) : Prop :=
  m ≤ ((pairHits K U N n).filter fun i =>
    N ≤ 9*(N-(n+U*i)) ∧ 2*(N-(n+U*i)) < N).card

theorem block_bounds {K U H X N₀ N n i : ℕ}
    (hX : 100 ≤ X) (hx : X ≤ N₀) (hN : N₀ ≤ N) (hN' : N ≤ N₀+X/40)
    (hn : 6*N₀/10 ≤ n) (hn' : n ≤ 7*N₀/10)
    (hU : U*K ≤ H) (hH : H ≤ X/100) (hi : i < K) :
    0 < N-(n+U*i) ∧ N ≤ 9*(N-(n+U*i)) ∧ 2*(N-(n+U*i)) < N := by
  have hstep : U*i ≤ H := (Nat.mul_le_mul_left U hi.le).trans hU
  omega

theorem block_prime_range {K U H X N₀ N n i : ℕ}
    (hX : 100 ≤ X) (hx : X ≤ N₀) (hN : N₀ ≤ N) (hN' : N ≤ N₀+X/40)
    (hn : 6*N₀/10 ≤ n) (hn' : n ≤ 7*N₀/10)
    (hU : U*K ≤ H) (hH : H ≤ X/100) (hi : i < K) (hNX : N ≤ 2*X) :
    0 < N-(n+U*i) ∧ N-(n+U*i) ≤ 2*X :=
  ⟨(block_bounds hX hx hN hN' hn hn' hU hH hi).1, (Nat.sub_le _ _).trans hNX⟩

theorem hits_of_block {m K U H X N₀ N n : ℕ}
    (hX : 100 ≤ X) (hx : X ≤ N₀) (hN : N₀ ≤ N) (hN' : N ≤ N₀+X/40)
    (hn : 6*N₀/10 ≤ n) (hn' : n ≤ 7*N₀/10)
    (hU : U*K ≤ H) (hH : H ≤ X/100) (hh : m ≤ (pairHits K U N n).card) :
    Hits m K U N n := by
  refine hh.trans (Finset.card_le_card ?_)
  intro i hi
  exact Finset.mem_filter.mpr
    ⟨hi,(block_bounds hX hx hN hN' hn hn' hU hH (mem_pairHits.mp hi).1).2⟩

private theorem pick {m K U H N n : ℕ} (hU : 0 < U) (hH : U*K ≤ H)
    (hs : Hits m K U N n) :
    ∃ S : Finset ℕ, S.card = m ∧ ∀ p ∈ S,
      (p.Prime ∧ (N-p).Prime ∧ N ≤ 9*p ∧ 2*p < N) ∧ n ≤ N-p ∧ N-p ≤ n+H := by
  unfold Hits at hs
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq hs
  let f (i : ℕ) := N-(n+U*i)
  have restore (i : ℕ) (hi : i ∈ t) : N-f i = n+U*i := by
    have hpos := (mem_pairHits.mp (Finset.mem_filter.mp (ht hi)).1).2.1.pos
    unfold f
    omega
  have hinj : Set.InjOn f (t : Set ℕ) := by
    intro i hi j hj he
    apply Nat.eq_of_mul_eq_mul_left hU
    apply Nat.add_left_cancel (n := n)
    rw [← restore i hi, ← restore j hj, he]
  refine ⟨t.image f, (Finset.card_image_iff.mpr hinj).trans htcard, ?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hi',hloc⟩ := Finset.mem_filter.mp (ht hi)
  obtain ⟨hiK,hp,hq⟩ := mem_pairHits.mp hi'
  rw [restore i hi]
  exact ⟨⟨hp,hq,hloc⟩,Nat.le_add_right _ _,
    Nat.add_le_add_left ((Nat.mul_le_mul_left U hiK.le).trans hH) n⟩

theorem extract {m K U H X N B : ℕ} {s : Finset ℕ}
    (hm : 2 ≤ m) (hU : 0 < U) (hH : U*K ≤ H)
    (hs : ∀ n ∈ s, Hits m K U N n)
    (hc : X*(H+1) ≤ s.card*(1+Nat.log 2 X)^B) : good m H B X N := by
  classical
  let L := (1 + Nat.log 2 X)^B
  let color (n : ℕ) := n % (H+1)
  have maps : ∀ n ∈ s, color n ∈ Finset.range (H+1) :=
    fun n _ => Finset.mem_range.mpr (Nat.mod_lt n (Nat.succ_pos _))
  have hw : (Finset.range (H+1)).card • X ≤ ∑ _ ∈ s, L := by
    rw [Finset.card_range, Finset.sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm (H+1)]
    exact hc
  obtain ⟨r,_,hr⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (w := fun _ => L) maps (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero H)) hw
  rw [Finset.sum_const, smul_eq_mul] at hr
  let t := s.filter fun n => color n = r
  have ht (n : ℕ) (hn : n ∈ t) := pick hU hH (hs n (Finset.mem_filter.mp hn).1)
  choose! S hcard hS using ht
  have common {n k p : ℕ} (hn : n ∈ t) (hk : k ∈ t)
      (hp : p ∈ S n) (hp' : p ∈ S k) : n = k := by
    have hcong : n ≡ k [MOD H+1] :=
      (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hk).2.symm
    have h1 := (hS n hn p hp).2
    have h2 := (hS k hk p hp').2
    exact Nat.le_antisymm (hcong.le_of_lt_add (by omega)) (hcong.symm.le_of_lt_add (by omega))
  have hinj : Set.InjOn S (t : Set ℕ) := by
    intro n hn k hk he
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (S n).card by rw [hcard n hn]; omega)
    exact common hn hk hp (he ▸ hp)
  refine ⟨t.image S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj]
    exact hr
  · intro A hA
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨hcard n hn, fun p hp => (hS n hn p hp).1, ?_⟩
    intro p hp q hq
    have h1 := hS n hn p hp
    have h2 := hS n hn q hq
    omega
  · intro A hA D hD hne
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.disjoint_left.mpr fun _ hp hp' => hne (congrArg S (common hn hk hp hp'))

end FixedCluster

import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Extract

namespace FixedCluster

theorem direct_bounds {K U H X N n i : ℕ}
    (hN : X ≤ N) (hN' : N ≤ 2*X) (hn : X/3 < n) (hn' : n ≤ 2*X/5)
    (hU : U*K ≤ H) (hH : H ≤ X/100) (hi : i < K) :
    N ≤ 9*(n+U*i) ∧ 2*(n+U*i) < N ∧ 0 < N-(n+U*i) ∧ N-(n+U*i) ≤ 2*X := by
  have hstep := (Nat.mul_le_mul_left U hi.le).trans hU
  omega

/-- Reversing both the base point and the slot order lets us also use
the smaller summand as the input of the first sieve. -/
theorem extract_direct {m K U H X N B : ℕ} {s : Finset ℕ}
    (hm : 2 ≤ m) (hU : 0 < U) (hK : U*K ≤ H) (hH : H ≤ X/100)
    (hN : X ≤ N) (hN' : N ≤ 2*X)
    (hs : ∀ n ∈ s, X/3 < n ∧ n ≤ 2*X/5 ∧ m ≤ (pairHits K U N n).card)
    (hc : X*(H+1) ≤ s.card*(1+Nat.log 2 X)^B) : good m H B X N := by
  let f (n : ℕ) := N-(n+U*(K-1))
  have end_le (n : ℕ) (hn : n ∈ s) : n+U*(K-1) ≤ N := by
    have hb := (hs n hn).2.1
    have hu := (Nat.mul_le_mul_left U (Nat.sub_le K 1)).trans hK
    omega
  have hf : Set.InjOn f (s : Set ℕ) := by
    intro n hn k hk he
    have h1 := end_le n hn
    have h2 := end_le k hk
    unfold f at he
    omega
  apply extract (s := s.image f) hm hU hK _ (by rw [Finset.card_image_iff.mpr hf]; exact hc)
  intro n' hn'
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hn'
  obtain ⟨hl,hu,hc'⟩ := hs n hn
  let g (i : ℕ) := K-1-i
  have hgi : Set.InjOn g (pairHits K U N n : Set ℕ) := by
    intro i hi j hj he
    have hiK := (mem_pairHits.mp hi).1
    have hjK := (mem_pairHits.mp hj).1
    unfold g at he
    omega
  unfold Hits
  refine hc'.trans ((Finset.card_image_iff.mpr hgi).symm.le.trans (Finset.card_le_card ?_))
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hiK,hp,hq⟩ := mem_pairHits.mp hi
  obtain ⟨h1,h2,h3,_⟩ := direct_bounds hN hN' hl hu hK hH hiK
  have hrev : i + g i = K-1 := by unfold g; omega
  have hstep : U*i + U*g i = U*(K-1) := by rw [← Nat.mul_add,hrev]
  have hsub := end_le n hn
  have hform : f n + U*g i = N-(n+U*i) := by unfold f; omega
  have hform' : N-(f n + U*g i) = n+U*i := by omega
  rw [Finset.mem_filter, mem_pairHits,hform',hform]
  exact ⟨⟨by omega,hq,hp⟩,h1,h2⟩

end FixedCluster

import Mathlib

theorem Conjectures.Goldbach.PortLinnikEighteenAllRangeAssembly : (by
  classical
  exact
    let binary : ℕ → Prop := fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q
      let exactRep : ℕ → Prop := fun n =>
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length=18 ∧
          (∀ k ∈ ks, 1 ≤ k) ∧ n=p+q+(ks.map (fun k => (2 : ℕ)^k)).sum
      let atMost : ℕ → Prop := fun n =>
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length≤18 ∧
          (∀ k ∈ ks, 1 ≤ k) ∧ n=p+q+(ks.map (fun k => (2 : ℕ)^k)).sum
      let cutoff : ℕ := (2^19-2)*2^61+4*10^18
      (∀ n : ℕ, 4 ≤ n → n ≤ 4*10^18 → Even n → binary n) →
      (∀ n : ℕ, cutoff < n → Even n → exactRep n) →
      (∀ n : ℕ, 40 ≤ n → Even n → exactRep n) ∧
      (∀ n : ℕ, 4 ≤ n → Even n → atMost n)) := by
  -- This all-range argument uses the finite-interval proof written by group B
  -- for L-goldbach-port-linnik-eighteen-empirical-bridge, reproduced in full.
  -- The finite and large even-number hypotheses remain explicit.
  -- Independent proof of the bridge named in Visio-Vanitas/buchstab-switching,
  -- Reduction.lean, binary_goldbach_bridge_18 (a477ae933c). No source code copied.
  classical
  intro binary exactRep atMost cutoff hbinary hlarge
  -- Consecutive translates overlap because the largest step is at most U - L.
  have cover (L U n r : ℕ) (hw : L + 2^r ≤ U)
      (hl : L + 2 ≤ n) (hi : n ≤ U + 2^(r+1)) :
      ∃ j : ℕ, 1 ≤ j ∧ L + 2^j ≤ n ∧ n ≤ U + 2^j := by
    induction r with
    | zero => exact ⟨1, le_rfl, hl, hi⟩
    | succ r ih =>
      by_cases h : n ≤ U + 2^(r+1)
      · apply ih _ h
        rw [pow_succ] at hw
        omega
      · refine ⟨r+1+1, by omega, ?_, hi⟩
        rw [pow_succ]
        omega
  have bridge (k : ℕ) (hk : k ≤ 18) (n : ℕ) (he : Even n)
      (hl : 4 + 2*k ≤ n) (hi : n + 2^62 ≤ 2^(k+62) + 4*10^18) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length=k ∧
        (∀ j ∈ ks, 1 ≤ j) ∧ n=p+q+(ks.map (fun j => (2 : ℕ)^j)).sum := by
    induction k generalizing n with
    | zero =>
      obtain ⟨_, p, q, hp, hq, hn⟩ := hbinary n (by omega) (by norm_num at hi ⊢; omega) he
      exact ⟨p, q, hp, hq, [], rfl, by simp, by simpa using hn⟩
    | succ k ih =>
      let U : ℕ := 2^(k+62) + 4*10^18 - 2^62
      have hpow : 2^61 ≤ (2:ℕ)^(k+61) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hw : 4 + 2*k + 2^(k+61) ≤ U := by
        unfold U
        rw [show k+62 = (k+61)+1 by omega, pow_succ (2:ℕ) (k+61)]
        omega
      have hU : U + 2^62 = 2^(k+62) + 4*10^18 := by
        apply Nat.sub_add_cancel
        exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 62 ≤ k+62))
          (Nat.le_add_right _ _)
      have hi' : n ≤ U + 2^(k+61+1) := by
        change n ≤ U + 2^(k+62)
        rw [show k.succ + 62 = k+62+1 by omega, pow_succ (2:ℕ) (k+62)] at hi
        omega
      obtain ⟨j, hj, hlo, hhi⟩ := cover _ _ n _ hw (by omega) hi'
      have hj2 : Even ((2:ℕ)^j) := by
        exact even_two.pow_of_ne_zero (by omega)
      have hev : Even (n-2^j) := he.tsub hj2
      obtain ⟨p,q,hp,hq,ks,hlen,hks,hrep⟩ :=
        ih (by omega) (n-2^j) hev (by omega) (by omega)
      refine ⟨p,q,hp,hq,j::ks, by simp [hlen], ?_, ?_⟩
      · simp only [List.mem_cons]
        rintro a (rfl|ha)
        · exact hj
        · exact hks a ha
      · simp only [List.map_cons, List.sum_cons]
        omega
  have allExact : ∀ n : ℕ, 40 ≤ n → Even n → exactRep n := by
    intro n hl he
    rcases le_or_gt n cutoff with hi | hi
    · unfold cutoff at hi
      exact bridge 18 le_rfl n he hl (by norm_num at hi ⊢; omega)
    · exact hlarge n hi he
  refine ⟨allExact, ?_⟩
  intro n hn he
  by_cases hl : 40 ≤ n
  · obtain ⟨p,q,hp,hq,ks,hlen,hks,hs⟩ := allExact n hl he
    exact ⟨p,q,hp,hq,ks,hlen.le,hks,hs⟩
  · obtain ⟨_,p,q,hp,hq,hs⟩ := hbinary n hn (by norm_num; omega) he
    exact ⟨p,q,hp,hq,[],by simp,by simp,by simpa using hs⟩

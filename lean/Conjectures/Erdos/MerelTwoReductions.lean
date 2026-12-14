import Mathlib

theorem Conjectures.Erdos.MerelTwoReductions : (by
  classical
  exact
    ∀ (G H J : Type) [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
      [Finite H] [Finite J] (f : G →+ H) (h : G →+ J),
    (∀ x, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 2 → f x = 0 → x = 0) →
    (∀ x, IsOfFinAddOrder x → Nat.Coprime (addOrderOf x) 3 → h x = 0 → x = 0) →
    Set.encard {x : G | IsOfFinAddOrder x} ≤ ((Nat.card H * Nat.card J : ℕ) : ENat)) := by
  classical
  intro G H J _ _ _ _ _ f h hf hh
  have ker (x : G) (hx : IsOfFinAddOrder x) (fx : f x = 0) (hx' : h x = 0) : x = 0 := by
    by_cases hp : 2 ∣ addOrderOf x
    · obtain ⟨k,hk⟩ := hp
      have ht : 2 • (k • x) = 0 := by
        rw [smul_smul,← hk,addOrderOf_nsmul_eq_zero]
      have hd := addOrderOf_dvd_of_nsmul_eq_zero ht
      have hz := hh (k • x) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,ht⟩)
        (Nat.Coprime.of_dvd_left hd (by decide : Nat.Coprime 2 3)) (by rw [map_nsmul,hx',smul_zero])
      have hy := addOrderOf_dvd_of_nsmul_eq_zero hz
      have := Nat.le_of_dvd (show 0 < k by have := hx.addOrderOf_pos; omega) hy
      have := hx.addOrderOf_pos
      omega
    exact hf x hx (Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr hp)) fx
  let F : G → H × J := fun x => (f x, h x)
  have hi : Set.InjOn F {x : G | IsOfFinAddOrder x} := by
    intro x hx y hy eq
    change IsOfFinAddOrder x at hx
    change IsOfFinAddOrder y at hy
    have hxy : IsOfFinAddOrder (x-y) := by
      obtain ⟨m,hm,hxm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
      obtain ⟨n,hn,hyn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
      have hx' : (m*n) • x = 0 := by rw [Nat.mul_comm m n, ← smul_smul, hxm, smul_zero]
      have hy' : (m*n) • y = 0 := by rw [← smul_smul, hyn, smul_zero]
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨m*n, Nat.mul_pos hm hn, by rw [nsmul_sub, hx', hy', sub_zero]⟩
    exact sub_eq_zero.mp (ker (x-y) hxy
      (by rw [map_sub,sub_eq_zero]; exact congrArg Prod.fst eq)
      (by rw [map_sub,sub_eq_zero]; exact congrArg Prod.snd eq))
  have le := Set.encard_le_encard_of_injOn (Set.mapsTo_univ _ _) hi
  simpa [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_prod] using le

import Mathlib

namespace Tr

theorem mod_aux_x (u V : ℕ) (a : ℤ) (h : Nat.Coprime V (u*(u+1))) :
    ∃ x : ℤ, (V:ℤ) ∣ u*x+a ∧ (↑(u+1:ℕ):ℤ) ∣ x-a-1 := by
  have hg : IsCoprime (V:ℤ) ((u:ℤ)*(u+1)) := by
    rw [Int.isCoprime_iff_nat_coprime]
    rw [show (u:ℤ)*(u+1) = ((u*(u+1):ℕ):ℤ) by simp,
      Int.natAbs_natCast, Int.natAbs_natCast]
    exact h
  obtain ⟨l,m,hlm⟩ := hg
  let d := (u:ℤ)*(a+1)+a
  refine ⟨a+1-(u+1)*m*d, ⟨l*d,?_⟩, ⟨-m*d,?_⟩⟩
  · unfold d
    linear_combination -((u:ℤ)*(a+1)+a)*hlm
  · push_cast
    ring

theorem mod_aux_two (U A C X : ZMod 2) : U+1 ≠ 0 → A+C = 0 →
    (U+1)*1 + U*X^2 + 2*A*X + (U+1)*C - A^2 ≠ 0 := by
  revert U A C X
  decide

theorem mod_aux_local (u : ℕ) (a c x : ℤ) (h : Odd u ∨ Even (a+c))
    (hx : (↑(u+1:ℕ):ℤ) ∣ x-a-1) (r : ℕ) (hr : r.Prime) :
    ∃ t : ZMod r, t ≠ 0 ∧
      ((u:ZMod r)+1)*t + u*x^2 + 2*a*x + ((u:ZMod r)+1)*c - a^2 ≠ 0 := by
  have : Fact r.Prime := ⟨hr⟩
  by_cases h1 : ((u:ZMod r)+1)*1 + u*x^2 + 2*a*x + ((u:ZMod r)+1)*c - a^2 = 0
  · have hu : (u:ZMod r)+1 ≠ 0 := by
      intro hz
      obtain ⟨m, hm⟩ := hx
      have hxm := congrArg (fun n : ℤ => (n : ZMod r)) hm
      push_cast at hxm
      rw [hz, zero_mul] at hxm
      apply one_ne_zero (α := ZMod r)
      linear_combination -h1 + (1+x^2+c)*hz - (x-a+1)*hxm
    have h2 : (2 : ZMod r) ≠ 0 := by
      intro e
      have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using e)
      have er : r = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hr.ne_one
      subst r
      rcases h with h | h
      · apply hu
        have he : 2 ∣ u+1 := by obtain ⟨j,hj⟩ := h; omega
        simpa using (ZMod.natCast_eq_zero_iff (u+1) 2).mpr he
      · have he := ZMod.intCast_eq_zero_iff_even.mpr h
        push_cast at he
        exact mod_aux_two _ _ _ _ hu he h1
    refine ⟨2,h2,fun e => hu ?_⟩
    linear_combination e - h1
  · exact ⟨1,one_ne_zero,h1⟩

theorem mod_aux_crt (u W : ℕ) (hW : 1 < W) (a c x : ℤ) (h : Odd u ∨ Even (a+c))
    (hx : (↑(u+1:ℕ):ℤ) ∣ x-a-1) :
    ∃ p0 : ℕ, 0 < p0 ∧ p0 < W ∧ Nat.Coprime p0 W ∧
      Nat.Coprime (((u:ℤ)+1)*p0+u*x^2+2*a*x+((u:ℤ)+1)*c-a^2).natAbs W := by
  classical
  have hloc (r : ℕ) : ∃ t : ZMod r, r.Prime → t ≠ 0 ∧
      ((u:ZMod r)+1)*t + u*x^2 + 2*a*x + ((u:ZMod r)+1)*c - a^2 ≠ 0 := by
    by_cases hr : r.Prime
    · obtain ⟨t,ht⟩ := mod_aux_local u a c x h hx r hr
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (hr h').elim⟩
  choose t ht using hloc
  obtain ⟨y,hy⟩ := Nat.chineseRemainderOfFinset (fun r => (t r).val) id W.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ ha _ hb h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr h)
  have hs (r : ℕ) (hr : r.Prime) (hd : r ∣ W) : ((y % W : ℕ) : ZMod r) = t r := by
    have : NeZero r := ⟨hr.ne_zero⟩
    have hmod : y % W ≡ y [MOD r] := Nat.mod_mod_of_dvd y hd
    exact ((ZMod.natCast_eq_natCast_iff _ _ r).mpr
      (hmod.trans (hy r (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)))).trans
        (ZMod.natCast_zmod_val _)
  have hp : Nat.Coprime (y % W) W := by
    refine Nat.coprime_of_dvd ?_
    intro r hr he hd
    exact (ht r hr).1 ((hs r hr hd).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr he))
  refine ⟨y % W,?_, Nat.mod_lt _ (by omega), hp, Nat.coprime_of_dvd ?_⟩
  · by_contra! he
    rw [show y % W = 0 by omega, Nat.coprime_zero_left] at hp
    omega
  · intro r hr he hd
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr he))
    generalize hm : y % W = p0 at he'
    push_cast at he'
    rw [← hm, hs r hr hd] at he'
    exact (ht r hr).2 he'

theorem choose_mod (u : ℕ) (hu : 0 < u) (a c : ℤ) (h : Odd u ∨ Even (a+c))
    (w : ℕ) (_hw : 5 ≤ w) :
    ∃ V : ℕ, 0 < V ∧ (∀ r : ℕ, r.Prime → r ≤ w → r ∣ (2*u*(u+1)*V^2)) ∧
      ∃ x : ℤ, ((V:ℤ) ∣ u*x+a) ∧ ((↑(u+1:ℕ):ℤ) ∣ x-a-1) ∧
      ∃ p0 : ℕ, 0 < p0 ∧ p0 < 2*u*(u+1)*V^2 ∧ Nat.Coprime p0 (2*u*(u+1)*V^2) ∧
      Nat.Coprime (((u:ℤ)+1)*p0+u*x^2+2*a*x+((u:ℤ)+1)*c-a^2).natAbs (2*u*(u+1)*V^2) := by
  let S := (Finset.range (w+1)).filter (fun r : ℕ => r.Prime ∧ ¬ r ∣ 2*u*(u+1))
  let V := ∏ r ∈ S, r
  have hV : 0 < V := Finset.prod_pos fun r hr => (Finset.mem_filter.mp hr).2.1.pos
  have hcop : Nat.Coprime V (u*(u+1)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨_,hr',hnot⟩ := Finset.mem_filter.mp hr
    apply hr'.coprime_iff_not_dvd.mpr
    intro hd
    apply hnot
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd 2
  have hW : 1 < 2*u*(u+1)*V^2 := by
    have hp : 0 < u*(u+1)*V^2 := by positivity
    rw [mul_assoc 2 u (u+1), mul_assoc 2 (u*(u+1))]
    omega
  obtain ⟨x,hx,hx'⟩ := mod_aux_x u V a hcop
  refine ⟨V,hV,?_,x,hx,hx',mod_aux_crt u _ hW a c x h hx'⟩
  intro r hr hw
  by_cases hd : r ∣ 2*u*(u+1)
  · exact dvd_mul_of_dvd_left hd _
  have hm : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr,hd⟩
  have hv : r ∣ V := Finset.dvd_prod_of_mem _ hm
  exact dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _

end Tr

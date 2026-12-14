import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Three

/-! Correctness of the three bitsets and the passage from a covered
interior word to a positive splitting. Some auxiliary bit identities
are adapted from the Tiny module of AlgfPolyPoscoeffEqualDegreeConjecture. -/

namespace CapelliSplit.Low
open Polynomial PosSplit PosSplit.Tiny PosSplit.Slab PosSplit.BitPoly

private theorem three_sound {b T i n t : ℕ} (hi : i < 2^b) (ps : List ℕ)
    (hx : exclusive n t ps = true) (hl : ∀ p ∈ ps, p < 2^b) :
    ((three b T ps).1.testBit i = true →
      ∃ p ∈ ps, T.testBit (i ^^^ p) = true) ∧
    ((three b T ps).2.1.testBit i = true →
      ∃ p ∈ ps, ∃ q ∈ ps, apart n t p q = true ∧
        T.testBit (i ^^^ p) = true ∧ T.testBit (i ^^^ q) = true) ∧
    ((three b T ps).2.2.testBit i = true →
      ∃ p ∈ ps, ∃ q ∈ ps, ∃ r ∈ ps,
        apart n t p q = true ∧ apart n t p r = true ∧ apart n t q r = true ∧
        T.testBit (i ^^^ p) = true ∧ T.testBit (i ^^^ q) = true ∧ T.testBit (i ^^^ r) = true) := by
  induction ps with
  | nil => simp [three]
  | cons p ps ih =>
    rw [exclusive,Bool.and_eq_true,List.all_eq_true] at hx
    obtain ⟨h₁, h₂, h₃⟩ := ih hx.2 (fun q hq => hl q (by simp [hq]))
    have he := perm_bit (T := T) (hl p (by simp)) hi
    have hmem (q : ℕ) (hq : q ∈ ps) : q ∈ p::ps := List.mem_cons_of_mem _ hq
    refine ⟨?_,?_,?_⟩
    · intro h
      change ((three b T ps).1 ||| perm b p T).testBit i = true at h
      rw [Nat.testBit_or,he,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨q,hq,hq'⟩ := h₁ h
        exact ⟨q,hmem q hq,hq'⟩
      · exact ⟨p,by simp,h⟩
    · intro h
      change ((three b T ps).2.1 ||| ((three b T ps).1 &&& perm b p T)).testBit i = true at h
      rw [Nat.testBit_or,Nat.testBit_and,he,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with h|⟨h,hp⟩
      · obtain ⟨q,hq,r,hr,hqr⟩ := h₂ h
        exact ⟨q,hmem q hq,r,hmem r hr,hqr⟩
      · obtain ⟨q,hq,hq'⟩ := h₁ h
        exact ⟨p,by simp,q,hmem q hq,hx.1 q hq,hp,hq'⟩
    · intro h
      change ((three b T ps).2.2 ||| ((three b T ps).2.1 &&& perm b p T)).testBit i = true at h
      rw [Nat.testBit_or,Nat.testBit_and,he,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with h|⟨h,hp⟩
      · obtain ⟨q,hq,r,hr,s,hs,hqrs⟩ := h₃ h
        exact ⟨q,hmem q hq,r,hmem r hr,s,hmem s hs,hqrs⟩
      · obtain ⟨q,hq,r,hr,hqr,hq',hr'⟩ := h₂ h
        exact ⟨p,by simp,q,hmem q hq,r,hmem r hr,hx.1 q hq,hx.1 r hr,hqr,hp,hq',hr'⟩

theorem apartNe {n t p q : ℕ} (h : apart n t p q = true) : code n t p ≠ code n t q := by
  intro he
  unfold apart at h
  rw [he] at h
  have hr (x : ℕ) : matchesSq x x = true := by
    change (let z := x ^^^ x; let y := (z >>> 1) &&& evenMask; (y &&& z) == y) = true
    simp
  simp only [hr,Bool.not_true,Bool.false_eq_true] at h

theorem threeDuo {n a b m x y z : ℕ}
    (hx : Choice n a b m x) (hy : Choice n a b m y) (hz : Choice n a b m z)
    (hxy : apart n m x y = true) (hxz : apart n m x z = true)
    (hyz : apart n m y z = true) (e : ℕ) : Duo n a b m e := by
  by_cases he : code n m x = e
  · subst e
    exact ⟨y,z,hy,hz,(apartNe hxy).symm,(apartNe hxz).symm,by simpa [apart] using hyz⟩
  by_cases he' : code n m y = e
  · subst e
    exact ⟨x,z,hx,hz,he,(apartNe hyz).symm,by simpa [apart] using hxz⟩
  exact ⟨x,y,hx,hy,he,he',by simpa [apart] using hxy⟩

private theorem get_line {n s T t j : ℕ} {us : List ℕ}
    (h : goodLines n s T t us = true) (hl : t ≤ j) (hu : j < 2^(n-1-s)) :
    ∃ u : ℕ, goodLine n s j T u = true := by
  induction us generalizing t with
  | nil =>
    have := beq_iff_eq.mp h
    omega
  | cons u us ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_ne t j with rfl | he
    · exact ⟨u,hx⟩
    · exact ih ht (by omega)

private theorem remove_low (m s : ℕ) :
    m ^^^ (m % 2^s) = (m >>> s) <<< s := by
  rw [← Nat.div_add_mod (m ^^^ (m % 2^s)) (2^s), Nat.xor_div_two_pow,
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.xor_zero, Nat.xor_mod_two_pow,
    Nat.mod_mod, Nat.xor_self, Nat.add_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mul_comm]

private theorem code_eq (n s m p : ℕ) :
    code n m ((m % 2^s) ^^^ p) = code n ((m >>> s) <<< s) p := by
  rw [Tiny.code, Tiny.code, ← Nat.xor_assoc m, remove_low]



theorem tableSound {n s : ℕ} {data : List ℕ} (hn : 2 ≤ n) (hu : n < 128)
    (hs : s ≤ n-1) (hc : tripleCheck n s data = true) {f : ℤ[X]} (hf : Good f n)
    (hsmall : ∃ k ≤ n, f.coeff k ≤ 6) : Solved f n := by
  obtain ⟨k,hk,he,h24⟩ := endpoint_mode hf
  obtain ⟨m,hm,hfits⟩ := exists_fits f n
  apply ofDuo hn hu hf hsmall he hfits
  have hhi : m >>> s < 2^(n-1-s) := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add,Nat.sub_add_cancel hs]
    exact hm
  let i := m % 2^s
  let t := (m >>> s) <<< s
  have hi : i < 2^s := Nat.mod_lt m (Nat.two_pow_pos _)
  obtain ⟨u,hr⟩ := get_line hc (Nat.zero_le _) hhi
  let ps := shifts s 64 0 u
  change (((ps.all fun p => p < 2^s && check n (code n t p)) &&
    exclusive n t ps) && ((three (s+2) (tab n s) ps).2.2 == 2^(2^(s+2)) - 1)) = true at hr
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at hr
  obtain ⟨⟨hg,hx⟩,hv⟩ := hr
  have hj : k * 2^s + i < 2^(s+2) := by
    rw [pow_add, show 2^2 = 4 by decide, mul_comm (2^s)]
    exact (Nat.add_lt_add_left hi _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hk)
  have hprim (p : ℕ) (hp : p ∈ ps) : p < 2^s ∧ decode (code n t p) ∈ primes n := by
    obtain ⟨hl, hcheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg p hp)
    exact ⟨of_decide_eq_true hl, check_sound hcheck⟩
  have hl (p : ℕ) (hp : p ∈ ps) : p < 2^(s+2) :=
    (hprim p hp).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfull : (three (s+2) (tab n s) ps).2.2.testBit (k * 2^s + i) = true := by
    rw [hv,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr,hp',hq',hr'⟩ :=
    (three_sound hj ps hx hl).2.2 hfull
  have hchoice (x : ℕ) (h : x ∈ ps) (h' : (tab n s).testBit ((k*2^s+i) ^^^ x) = true) :
      Choice n (Slab.left k) (Slab.right k) m (i ^^^ x) := by
    obtain ⟨hu',hcheck⟩ := hprim x h
    rw [tab_bit hi hk hu'] at h'
    refine ⟨?_,accepted_sound hn he.edges h24
      ((Nat.xor_lt_two_pow hi hu').trans_le (Nat.pow_le_pow_right (by decide) hs)) h'⟩
    unfold i
    rwa [code_eq]
  refine threeDuo (hchoice p hp hp') (hchoice q hq hq') (hchoice r hr hr') ?_ ?_ ?_ <;>
    unfold apart i <;> rw [code_eq,code_eq]
  · exact hpq
  · exact hpr
  · exact hqr

end CapelliSplit.Low

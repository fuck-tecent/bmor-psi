import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Colors
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Coverage

/-! Under a failed search every usable primitive complement must give
the same second square bits wherever the first bits agree. -/

namespace CapelliSplit.Mid
open Polynomial Finset PosSplit PosSplit.BitPoly PosSplit.Pack PosSplit.Middle
open scoped Classical

variable {n a data q i j l : ℕ}

private theorem earlier_sound (ht : testEarlier n a data q i l = true)
    (hj : j < l) : separate (Shift n) (word n a data i)
      (word n a data (i % q + q*j)) = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    change (testEarlier n a data q i l && separate (Shift n) (word n a data i)
      (word n a data (i % q + q*l))) = true at ht
    rw [Bool.and_eq_true] at ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact ih ht.1 h
    · exact ht.2

private theorem test_sound (ht : testRow n a data q l = true) (hi : i < l)
    (hj : j < i) (he : i % q = j % q) :
    separate (Shift n) (word n a data i) (word n a data j) = true := by
  have hu : j / q < i / q := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    have := Nat.mod_add_div i q
    have := Nat.mod_add_div j q
    omega
  induction l with
  | zero => omega
  | succ l ih =>
    change (testRow n a data q l && testEarlier n a data q l (l / q)) = true at ht
    rw [Bool.and_eq_true] at ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact ih ht.1 h
    · have hp := earlier_sound ht.2 hu
      rwa [he,Nat.mod_add_div] at hp

private theorem apart {x y d u v : ℕ} (h : separate d x y = true)
    (hu : u = x ∨ u = x ^^^ d) (hv : v = y ∨ v = y ^^^ d)
    (h₁ : u < 2^128) (h₂ : v < 2^128) (hc : Compatible (decode u) (decode v)) :
    False := by
  have ht := matchesSound h₁ h₂ hc
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp [separate,ht] at h

private theorem decode_lt {w m : ℕ} (h : (decode w).natDegree ≤ m) :
    w < 2^(m+1) := by
  by_cases hw : w = 0
  · rw [hw]; positivity
  have hdeg := (decode_degree (Nat.log2_self_le hw) (Nat.lt_log2_self (n := w))).2
  exact (Nat.lt_log2_self (n := w)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))


variable {f : ℤ[X]}

private theorem encodeSide {Y : R} (ha : 20 ≤ n) (hb : n < 128)
    (hr : Family n l (decode a) (decode 1806) (fun i => decode (lane data i)))
    (hi : i < l) (hy : Side (decode 1806) (fun i => decode (lane data i)) i Y) :
    ∃ u, (u = word n a data i ∨ u = word n a data i ^^^ Shift n) ∧ u < 2^128 ∧
      decode a + tpair n Y = decode u := by
  have hbi := (hr.bounds i hi _ (Or.inl rfl)).1
  have he : decode (word n a data i) = decode a + tpair n (decode (lane data i)) := by
    change decode (a ^^^ makeTFast n (lane data i)) = _
    rw [decode_xor,makeTFast_eq (decode_lt hbi)]
  have hd : (decode a + tpair n Y).natDegree = n :=
    (mem_monics.mp (mem_primes.mp (hr.prime i hi Y hy)).1).2
  have huv (u : ℕ) (hu : decode a + tpair n Y = decode u) : u < 2^128 :=
    (decode_lt (hu ▸ hd.le : (decode u).natDegree ≤ n)).trans_le
      (Nat.pow_le_pow_right (by decide) hb)
  rcases hy with rfl|rfl
  · exact ⟨_,Or.inl rfl,huv _ he.symm,he.symm⟩
  · have hshift : decode (Shift n) = tpair n (decode 1806) := by
      apply makeTFast_eq
      exact lt_of_lt_of_le (by decide : 1806 < 2^11) (Nat.pow_le_pow_right (by decide) (by omega))
    have hu : decode a + tpair n (decode (lane data i) + decode 1806) =
        decode (word n a data i ^^^ Shift n) := by
      rw [decode_xor,he,hshift,tpair_add,add_assoc]
    exact ⟨_,Or.inr rfl,huv _ hu,hu⟩

private theorem noClash (ha : 20 ≤ n) (hb : n < 128) (hf : Good f n)
    (hno : ¬Solved f n)
    (hr : Family n l (decode a) (decode 1806) (fun i => decode (lane data i)))
    (ht : testRow n a data q l = true)
    {Y Z : R} (hi : i < l) (hj : j < l)
    (hy : Side (decode 1806) (fun i => decode (lane data i)) i Y)
    (hz : Side (decode 1806) (fun i => decode (lane data i)) j Z)
    (hY : Usable f n (decode a + tpair n Y)) (hZ : Usable f n (decode a + tpair n Z))
    (hp : (f-liftH f n (decode a + tpair n Y)).IsPrimitive)
    (hr' : (f-liftH f n (decode a + tpair n Z)).IsPrimitive)
    (he : i % q = j % q) (hlt : j < i) : False := by
  obtain ⟨u,hu,hu',eu⟩ := encodeSide ha hb hr hi hy
  obtain ⟨v,hv,hv',ev⟩ := encodeSide ha hb hr hj hz
  have hc := liftCompat (by omega) hf hno hY hZ hp hr'
  rw [eu,ev] at hc
  exact apart (test_sound ht hi hlt he) hu hv hu' hv' hc


theorem survivors (ha : 20 ≤ n) (hb : n < 128) (hf : Good f n)
    (small : ∃ k ≤ n, f.coeff k ≤ 6) (hno : ¬Solved f n) (hq : 0 < q)
    (hr : Family n l (decode a) (decode 1806) (fun i => decode (lane data i)))
    (ht : testRow n a data q l = true) :
    ((range l).filter (fun i => ∃ Y, Side (decode 1806) (fun j => decode (lane data j)) i Y ∧
      Usable f n (decode a + tpair n Y))).card ≤ 1 + q := by
  let B := fun i => decode (lane data i)
  let G := fun Y => decode a + tpair n Y
  let good := fun i => ∃ Y, Side (decode 1806) B i Y ∧ Usable f n (G Y)
  let prim := fun i => ∃ Y, Side (decode 1806) B i Y ∧ Usable f n (G Y) ∧
    (f-liftH f n (G Y)).IsPrimitive
  let T := (range l).filter good
  change T.card ≤ 1 + q
  have hbad : (T.filter (fun i => ¬prim i)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,hpi⟩ := mem_filter.mp hi
    obtain ⟨hj,hpj⟩ := mem_filter.mp hj
    obtain ⟨hi,Y,hy,hY⟩ := mem_filter.mp hi
    obtain ⟨hj,Z,hz,hZ⟩ := mem_filter.mp hj
    have he := eqBadLift (by omega) hf small hY hZ
      (fun hp => hpi ⟨Y,hy,hY,hp⟩) (fun hp => hpj ⟨Z,hz,hZ,hp⟩)
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq := tpair_inj (hr.bounds i hi' Y hy).1 (hr.bounds j hj' Z hz).1
      (add_left_cancel he)
    exact hr.unique i hi' j hj' Z (eq ▸ hy) hz
  have hgood : (T.filter prim).card ≤ q := by
    refine le_trans ?_ (card_range q).le
    refine card_le_card_of_injOn (fun i => i % q) ?_ ?_
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
    · intro i hi j hj e
      obtain ⟨hi,Y,hy,hY,hp⟩ := mem_filter.mp hi
      obtain ⟨hj,Z,hz,hZ,hp'⟩ := mem_filter.mp hj
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact le_antisymm
        (le_of_not_gt (noClash ha hb hf hno hr ht hi' hj' hy hz hY hZ hp hp' e))
        (le_of_not_gt (noClash ha hb hf hno hr ht hj' hi' hz hy hZ hY hp' hp e.symm))
  have he := card_filter_add_card_filter_not (s := T) prim
  omega

end CapelliSplit.Mid

import Mathlib

private theorem cubicTracePerm {K : Type*} [Field K] [DecidableEq K]
    (f : K →+* K) (x y z : K) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : ∀ t ∈ ({x, y, z} : Finset K), f t ∈ ({x, y, z} : Finset K)) :
    let n := (({x, y, z} : Finset K).filter (fun t => f t = t)).card
    let d := (x - y) * (x - z) * (y - z)
    (n = 3 ∧ f d = d) ∨ (n = 0 ∧ f d = d) ∨ (n = 1 ∧ f d = -d) := by
  have hp :
      (f x = x ∧ f y = y ∧ f z = z) ∨
      (f x = y ∧ f y = z ∧ f z = x) ∨
      (f x = z ∧ f y = x ∧ f z = y) ∨
      (f x = x ∧ f y = z ∧ f z = y) ∨
      (f x = z ∧ f y = y ∧ f z = x) ∨
      (f x = y ∧ f y = x ∧ f z = z) := by
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    have hz := hs z (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    have h₁ := f.injective.ne hxy
    have h₂ := f.injective.ne hxz
    have h₃ := f.injective.ne hyz
    grind only
  simp only [Finset.filter_insert, Finset.filter_singleton, map_mul, map_sub]
  rcases hp with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · refine Or.inl ⟨?_, by rw [a, b, c]⟩
    rw [ite_eq_left a, ite_eq_left b, ite_eq_left c]
    exact Finset.card_triple_eq_three_iff.mpr ⟨hxy, hxz, hyz⟩
  · refine Or.inr (Or.inl ⟨?_, by rw [a, b, c]; ring⟩)
    rw [ite_eq_right (a.trans_ne hxy.symm), ite_eq_right (b.trans_ne hyz.symm),
      ite_eq_right (c.trans_ne hxz), Finset.card_empty]
  · refine Or.inr (Or.inl ⟨?_, by rw [a, b, c]; ring⟩)
    rw [ite_eq_right (a.trans_ne hxz.symm), ite_eq_right (b.trans_ne hxy),
      ite_eq_right (c.trans_ne hyz), Finset.card_empty]
  · refine Or.inr (Or.inr ⟨?_, by rw [a, b, c]; ring⟩)
    rw [ite_eq_left a, ite_eq_right (b.trans_ne hyz.symm), ite_eq_right (c.trans_ne hyz),
      Finset.insert_empty, Finset.card_singleton]
  · refine Or.inr (Or.inr ⟨?_, by rw [a, b, c]; ring⟩)
    rw [ite_eq_right (a.trans_ne hxz.symm), ite_eq_left b, ite_eq_right (c.trans_ne hxz),
      Finset.insert_empty, Finset.card_singleton]
  · refine Or.inr (Or.inr ⟨?_, by rw [a, b, c]; ring⟩)
    rw [ite_eq_right (a.trans_ne hxy.symm), ite_eq_right (b.trans_ne hxy), ite_eq_left c,
      Finset.card_singleton]

private theorem cubicTraceRoots (K : Type*) [Field K] [IsAlgClosed K] [DecidableEq K]
    (h229 : (229 : K) ≠ 0) :
    ∃ x y z : K, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ((x - y) * (x - z) * (y - z)) ^ 2 = 229 ∧
      ∀ t : K, t ∈ ({x, y, z} : Finset K) ↔ t ^ 3 + 1 = 4 * t := by
  let P : Cubic K := ⟨1, 0, -4, 1⟩
  have ha : P.a ≠ 0 := one_ne_zero
  have hd : P.discr = 229 := by
    dsimp only [P, Cubic.discr]
    ring
  obtain ⟨x, y, z, h⟩ :=
    (Cubic.splits_iff_roots_eq_three (φ := RingHom.id K) ha).mp (IsAlgClosed.splits _)
  obtain ⟨hxy, hxz, hyz⟩ :=
    (Cubic.discr_ne_zero_iff_roots_ne ha h).mp (hd.trans_ne h229)
  have hv := Cubic.discr_eq_prod_three_roots ha h
  change P.discr = (1 * 1 * (x - y) * (x - z) * (y - z)) ^ 2 at hv
  rw [hd, one_mul, one_mul] at hv
  refine ⟨x, y, z, hxy, hxz, hyz, hv.symm, ?_⟩
  intro t
  change P.roots = {x, y, z} at h
  have ht := Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero ha) t
  have he : P.a * t ^ 3 + P.b * t ^ 2 + P.c * t + P.d = t ^ 3 + 1 - 4 * t := by
    dsimp only [P]
    ring
  rw [h, he, sub_eq_zero] at ht
  simpa using ht

private theorem cubicTraceCount (r : ℕ) [Fact r.Prime] {K : Type*} [Field K]
    [DecidableEq K] (i : ZMod r →+* K) (f : K →+* K)
    (hf : ∀ t : K, f t = t ↔ ∃ u : ZMod r, i u = t)
    (T : Finset K) (hm : ∀ t : K, t ∈ T ↔ t ^ 3 + 1 = 4 * t) :
    ((Finset.range r).filter (fun a => (a ^ 3 + 1) % r = (4 * a) % r)).card =
      (T.filter (fun t => f t = t)).card := by
  have hc (a : ℕ) : (a ^ 3 + 1) % r = (4 * a) % r ↔ i (a : ZMod r) ∈ T := by
    have he := ZMod.natCast_eq_natCast_iff' (a ^ 3 + 1) (4 * a) r
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat (n := 4)] at he
    rw [← he, hm, ← i.injective.eq_iff, map_add, map_pow, map_one, map_mul, map_ofNat i 4]
  refine Finset.card_bij (fun (a : ℕ) _ => i (a : ZMod r)) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr
      ⟨(hc a).mp (Finset.mem_filter.mp ha).2, (hf _).mpr ⟨(a : ZMod r), rfl⟩⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hv := congrArg ZMod.val (i.injective hab)
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_filter.mp ht
    obtain ⟨u, hu⟩ := (hf t).mp ht₂
    have he : i (u.val : ZMod r) = t := by rw [ZMod.natCast_zmod_val, hu]
    refine ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr u.val_lt, ?_⟩, he⟩
    rw [hc, he]
    exact ht₁

private theorem cubicTraceSquare (r : ℕ) [Fact r.Prime] (hr : 2 < r)
    {K : Type*} [Field K] (i : ZMod r →+* K) (f : K →+* K)
    (hf : ∀ t : K, f t = t ↔ ∃ u : ZMod r, i u = t)
    (d : K) (hd : d ^ 2 = 229) :
    (∃ a ∈ Finset.range 229, a ^ 2 % 229 = r % 229) ↔ f d = d := by
  let : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have hp (a : ℕ) : a ^ 2 % 229 = r % 229 ↔ (r : ZMod 229) = (a : ZMod 229) ^ 2 := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, eq_comm]
  have hq : (∃ a ∈ Finset.range 229, a ^ 2 % 229 = r % 229) ↔ IsSquare (r : ZMod 229) := by
    rw [isSquare_iff_exists_sq]
    constructor
    · rintro ⟨a, _, ha⟩
      exact ⟨(a : ZMod 229), (hp a).mp ha⟩
    · rintro ⟨u, hu⟩
      refine ⟨u.val, Finset.mem_range.mpr u.val_lt, (hp _).mpr ?_⟩
      rw [ZMod.natCast_zmod_val, hu]
  rw [hq, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 229) (q := r)
    (by decide) (ne_of_gt hr), Nat.cast_ofNat (n := 229), isSquare_iff_exists_sq, hf]
  constructor
  · rintro ⟨u, hu⟩
    have he : d ^ 2 = i u ^ 2 := by rw [hd, ← map_pow, ← hu, map_ofNat i 229]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨-u, by rw [map_neg, h]⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, i.injective (by rw [map_ofNat i 229, map_pow, hu, hd])⟩

open scoped Classical in
private theorem cubicTraceAt (r : ℕ) [Fact r.Prime] (hr : 2 < r) (hne : r ≠ 229)
    (K : Type*) [Field K] [CharP K r] [IsAlgClosed K] :
    let n := ((Finset.range r).filter (fun a => (a ^ 3 + 1) % r = (4 * a) % r)).card
    6 * (if n = 3 then (1 : ℤ) else 0) - 1 =
      (if ∃ a ∈ Finset.range 229, a ^ 2 % 229 = r % 229 then (1 : ℤ) else -1) +
        2 * ((n : ℤ) - 1) := by
  let : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  let i : ZMod r →+* K := ZMod.castHom (m := r) dvd_rfl K
  let f : K →+* K := frobenius K r
  have hf (t : K) : f t = t ↔ ∃ u : ZMod r, i u = t := by
    change t ^ r = t ↔ _
    rw [← Subfield.mem_bot_iff_pow_eq_self K r, ← ZMod.fieldRange_castHom_eq_bot r,
      RingHom.mem_fieldRange]
  have h229 : (229 : K) ≠ 0 := by
    have h := (map_ne_zero i).mpr (ZMod.prime_ne_zero r 229 hne)
    rwa [map_natCast, Nat.cast_ofNat (n := 229)] at h
  obtain ⟨x, y, z, hxy, hxz, hyz, hd, hm⟩ := cubicTraceRoots K h229
  have hs : ∀ t ∈ ({x, y, z} : Finset K), f t ∈ ({x, y, z} : Finset K) := by
    intro t ht
    apply (hm _).mpr
    have h := congrArg f ((hm t).mp ht)
    rwa [map_add, map_pow, map_one, map_mul, map_ofNat f 4] at h
  let d := (x - y) * (x - z) * (y - z)
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K r]; exact ne_of_gt hr
  have hneg : -d ≠ d := by
    intro h
    have hzero := (Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp h
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
      (sub_ne_zero.mpr hyz) hzero
  have hq := cubicTraceSquare r hr i f hf d hd
  have hc := cubicTraceCount r i f hf {x, y, z} hm
  dsimp only
  rw [hc]
  rcases cubicTracePerm f x y z hxy hxz hyz hs with ⟨hn, he⟩ | ⟨hn, he⟩ | ⟨hn, he⟩
  · rewrite [hn, ite_eq_left (hq.mpr he)]
    norm_num
  · rewrite [hn, ite_eq_left (hq.mpr he)]
    norm_num
  · have hnfix : f d ≠ d := fun h => hneg (he.symm.trans h)
    rewrite [hn, ite_eq_right (mt hq.mp hnfix)]
    norm_num

theorem Conjectures.TwinPrimes.CubicSplitPairTraceIdentity : (by
  classical
  exact
    let roots := fun r : ℕ =>
      ((Finset.range r).filter (fun a => (a^3+1) % r = (4*a) % r)).card
    let χ := fun r : ℕ =>
      if ∃ a ∈ Finset.range 229, a^2 % 229 = r % 229 then (1:ℤ) else -1
    ∀ S : Finset (ℕ × ℕ),
      (∀ z ∈ S, z.1.Prime ∧ 2 < z.1 ∧ z.1 ≠ 229) →
      6 * (((S.filter (fun z => roots z.1 = 3)).card) : ℤ) - (S.card : ℤ) =
        (∑ z ∈ S, χ z.1) + 2 * ∑ z ∈ S, ((roots z.1 : ℤ)-1)) := by
  classical
  dsimp only
  intro S hS
  have hcard : (S.card : ℤ) = ∑ _z ∈ S, (1 : ℤ) := by
    rw [Finset.sum_const, nsmul_one]
  rw [Finset.natCast_card_filter, hcard, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro z hz
  obtain ⟨hp, hr, hne⟩ := hS z hz
  let : Fact z.1.Prime := ⟨hp⟩
  exact cubicTraceAt z.1 hr hne (AlgebraicClosure (ZMod z.1))

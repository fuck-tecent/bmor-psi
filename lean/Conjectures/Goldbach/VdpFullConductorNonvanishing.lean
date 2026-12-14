import Mathlib

namespace VdpFull
open Finset Complex Polynomial
open scoped ComplexConjugate

lemma rotate {s : Finset ℕ} {f : ℕ → ℂ} {N : ℕ} (hN : 0 < N)
    (hr : ∀ i ∈ s, f i ^ N = 1) (hz : ∑ i ∈ s, f i = 0)
    {k : ℕ} (hk : k.Coprime N) : ∑ i ∈ s, f i ^ k = 0 := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let w := exp (2 * (Real.pi : ℂ) * I / N)
  have hw : IsPrimitiveRoot w N := isPrimitiveRoot_exp N hN.ne'
  choose! e he using fun i hi => (hw.eq_pow_of_pow_eq_one (hr i hi)).imp (fun j h => h.2)
  let p : ℚ[X] := ∑ i ∈ s, X ^ e i
  have h : aeval w p = 0 := by
    unfold p
    simp only [map_sum, map_pow, aeval_X]
    exact (sum_congr rfl he).trans hz
  have ir := cyclotomic.irreducible_rat hN
  have dv := minpoly.dvd ℚ w h
  rw [← hw.minpoly_eq_cyclotomic_of_irreducible ir,
    (hw.pow_of_coprime k hk).minpoly_eq_cyclotomic_of_irreducible ir] at dv
  obtain ⟨q,hq⟩ := dv
  have l : aeval (w^k) p = 0 := by rw [hq, map_mul, minpoly.aeval, zero_mul]
  unfold p at l
  simp only [map_sum, map_pow, aeval_X] at l
  refine (sum_congr rfl ?_).trans l
  intro i hi
  rw [← he i hi, ← pow_mul, ← pow_mul, mul_comm]

lemma isolate {s : Finset ℕ} {f : ℕ → ℂ} {b h : ℕ} (hb : 0 < b)
    (hr : ∀ i ∈ s, f i ^ (b^h) = 1) (hz : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s with f i ^ b = 1, f i = 0 := by
  let N := b^h
  have hn : 0 < N := pow_pos hb _
  have he (k : ℕ) : ∑ i ∈ s, f i * (f i ^ b) ^ k = 0 := by
    simp only [← pow_mul, ← pow_succ']
    apply rotate hn hr hz
    apply Nat.Coprime.pow_right
    rw [add_comm, Nat.coprime_add_mul_left_left]
    simp
  have z : ∑ k ∈ range N, ∑ i ∈ s, f i * (f i ^ b) ^ k = 0 :=
    sum_eq_zero (fun k _ => he k)
  rw [sum_comm] at z
  apply mul_left_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hn.ne')
  rw [mul_zero, ← z, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  split_ifs with eq
  · simp [eq, mul_comm]
  · have l := geom_sum_mul (f i ^ b) N
    rw [← pow_mul, mul_comm b N, pow_mul, show f i ^ N = 1 from hr i hi, one_pow, sub_self] at l
    rw [(mul_eq_zero.mp l).resolve_right (sub_ne_zero.mpr eq), mul_zero, mul_zero]

lemma cubic (y d : ℤ) (n : ℕ) :
    ∃ z : ℤ, 2*((y+d)^(n+2) - y^(n+2)) =
      ((n:ℤ)+2) * (2*d*y^(n+1) + ((n:ℤ)+1)*d^2*y^n) + d^3*z := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(y+d)*z + ((n:ℤ)+2)*((n:ℤ)+1)*y^n, ?_⟩
    push_cast
    linear_combination (y+d)*hz

lemma liftPow {x y b n : ℕ} (hn : 1 ≤ n) (h : x ≡ y [MOD b^n]) :
    x^b ≡ y^b [MOD b^(n+1)] := by
  rw [Nat.modEq_iff_dvd] at *
  push_cast at *
  obtain ⟨d,hd⟩ := h
  obtain ⟨q,hq⟩ := sq_dvd_add_pow_sub_sub ((b:ℤ)^n*d) (x:ℤ) b
  rw [show (x:ℤ) + b^n*d = y by linear_combination -hd] at hq
  obtain ⟨k,hk⟩ := pow_dvd_pow (b:ℤ) (show n+1 ≤ n*2 by omega)
  rw [pow_mul] at hk
  refine ⟨(x:ℤ)^(b-1)*d + k*d^2*q, ?_⟩
  linear_combination hq + d^2*q*hk

lemma down {x y b n : ℕ} (bp : 0 < b) (hn : 2 ≤ n) (hx : x.Coprime b)
    (h : x ≡ y [MOD b^n]) (p : x^b ≡ y^b [MOD b^(n+2)]) : x ≡ y [MOD b^(n+1)] := by
  apply Nat.ModEq.cancel_left_of_coprime (c := x^(b-1)) ((hx.pow_left _).pow_right _).symm
  apply Nat.ModEq.mul_left_cancel' bp.ne'
  rw [← pow_succ, Nat.modEq_iff_dvd]
  rw [Nat.modEq_iff_dvd] at h p
  push_cast at *
  obtain ⟨d,hd⟩ := h
  obtain ⟨q,hq⟩ := sq_dvd_add_pow_sub_sub ((b:ℤ)^n*d) (x:ℤ) b
  rw [show (x:ℤ) + b^n*d = y by linear_combination -hd] at hq
  obtain ⟨k,hk⟩ := pow_dvd_pow (b:ℤ) (show n+2 ≤ n*2 by omega)
  rw [pow_mul] at hk
  obtain ⟨l,hl⟩ := p
  refine ⟨l - k*d^2*q, ?_⟩
  linear_combination hl - hq - d^2*q*hk + b*(x:ℤ)^(b-1)*hd

lemma double {x y b : ℕ} (hb : 3 ≤ b) (hx : x.Coprime b)
    (h : x ≡ y [MOD b]) (p : x^b ≡ y^b [MOD b^3]) : 2*x ≡ 2*y [MOD b^2] := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n+2 := ⟨b-2,by omega⟩
  apply Nat.ModEq.cancel_left_of_coprime (c := x^(n+1)) ((hx.pow_left _).pow_right _).symm
  apply Nat.ModEq.mul_left_cancel' (show n+2 ≠ 0 by omega)
  rw [← pow_succ', Nat.modEq_iff_dvd]
  rw [Nat.modEq_iff_dvd] at h p
  obtain ⟨d,hd⟩ := h
  obtain ⟨l,hl⟩ := p
  obtain ⟨q,hq⟩ := cubic x ((↑(n+2 : ℕ) : ℤ)*d) n
  rw [show (x:ℤ) + ↑(n+2 : ℕ)*d = y by linear_combination -hd] at hq
  push_cast at *
  refine ⟨2*l - d^3*q - ((n:ℤ)+1)*d^2*x^n, ?_⟩
  linear_combination 2*hl - hq + 2*((n:ℤ)+2)*(x:ℤ)^(n+1)*hd

lemma raised {x y b : ℕ} (h : x ≡ y [MOD b]) (n : ℕ) :
    x^(b^n) ≡ y^(b^n) [MOD b^(n+1)] := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ b n, pow_mul, pow_mul]
    exact liftPow (by omega) ih

lemma detect {b m : ℕ} (bp : 0 < b) (f : ℕ → ℂ) (p : ∀ x, f (x^b) = f x ^ b)
    (top : ∀ {x y}, Nat.Coprime x b → x ≡ y [MOD b^m] → f x = f y → x ≡ y [MOD b^(m+1)])
    {n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) {x y : ℕ} (hx : x.Coprime b)
    (h : x ≡ y [MOD b^n]) (e : f x = f y) : x ≡ y [MOD b^(n+1)] := by
  induction hm using Nat.decreasingInduction generalizing x y with
  | self => exact top hx h e
  | of_succ n hnm ih =>
    apply down bp hn hx h
    exact ih (by omega) (hx.pow_left _) (liftPow (by omega) h) (by rw [p,p,e])

lemma separate {b m : ℕ} (bp : 0 < b) (f : ℕ → ℂ) (p : ∀ x, f (x^b) = f x ^ b)
    (top : ∀ {x y}, Nat.Coprime x b → x ≡ y [MOD b^m] → f x = f y → x ≡ y [MOD b^(m+1)])
    {x y : ℕ} (hx : x.Coprime b) (h : x ≡ y [MOD b^2]) (e : f x ^ b = f y ^ b) :
    x ≡ y [MOD b^m] := by
  suffices ∀ n ≤ m, x ≡ y [MOD b^n] from this m le_rfl
  intro n hn
  induction n with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    by_cases hl : n+1 ≤ 2
    · exact h.of_dvd (pow_dvd_pow _ hl)
    have h' := ih (by omega)
    exact down bp (by omega) hx h' (detect bp f p @top (by omega) hn (hx.pow_left _)
      (liftPow (by omega) h') (by rw [p,p,e]))

lemma reduce {f : ℕ → ℂ} {B b a : ℕ} (d : b ∣ B)
    (e : ∀ x, x+B < B*b → x % b = a → f (x+B) = f x)
    (h : ∑ x ∈ range (B*b) with x % b = a, f x = 0) (bp : 0 < b) :
    ∑ x ∈ range B with x % b = a, f x = 0 := by
  let g := fun x : ℕ => if x % b = a then f x else 0
  have per (x : ℕ) (l : x+B < B*b) : g (x+B) = g x := by
    unfold g
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, add_zero, Nat.mod_mod]
    split_ifs with hx
    · exact e x l hx
    · rfl
  have he (n : ℕ) (x : ℕ) (l : B*n+x < B*b) : g (B*n+x) = g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, add_right_comm] at l ⊢
      rw [per _ l, ih (by omega)]
  have hs (n : ℕ) (l : n ≤ b) : ∑ x ∈ range (B*n), g x = (n : ℂ) * ∑ x ∈ range B, g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih (by omega), Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply sum_congr rfl
      intro x hx
      apply he
      exact lt_of_lt_of_le (Nat.add_lt_add_left (mem_range.mp hx) _) (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ l)
  rw [sum_filter] at h ⊢
  exact (mul_eq_zero.mp ((hs b le_rfl).symm.trans h)).resolve_left (by exact_mod_cast bp.ne')

lemma pair_zero {s : Finset ℕ} {w : ℕ → ℂ} {b h : ℕ} (bp : 0 < b)
    (hr : ∀ x ∈ s, ∀ y ∈ s, w x ^ (b^h) = w y ^ (b^h))
    (hn : ∀ i ∈ s, w i ≠ 0) (hz : ∑ i ∈ s, w i = 0)
    (one : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, w y ^ b = w x ^ b → w z ^ b = w x ^ b →
      y ≠ x → z ≠ x → y = z) (x : ℕ) (hx : x ∈ s) :
    (∃ y ∈ s, y ≠ x ∧ w y ^ b = w x ^ b) ∧
    ∀ y ∈ s, y ≠ x → w y ^ b = w x ^ b → w x + w y = 0 := by
  classical
  have hi := isolate (s := s) (h := h) (f := fun i => w i / w x) bp
    (fun i h => by rw [div_pow, hr i h x hx, div_self (pow_ne_zero _ (hn x hx))])
    (by rw [← sum_div, hz, zero_div])
  simp only [div_pow, div_eq_one_iff_eq (pow_ne_zero b (hn x hx)), ← sum_div] at hi
  have hz' := (div_eq_zero_iff.mp hi).resolve_right (hn x hx)
  constructor
  · by_contra! l
    have he : (s.filter fun y => w y ^ b = w x ^ b) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => by_contra fun ne => l y h.1 ne h.2, by rintro rfl; exact ⟨hx,rfl⟩⟩
    rw [he, sum_singleton] at hz'
    exact hn x hx hz'
  intro y hy ne h
  have he : (s.filter fun z => w z ^ b = w x ^ b) = {x,y} := by
    ext z
    simp only [mem_filter, mem_insert, mem_singleton]
    exact ⟨fun p => or_iff_not_imp_left.mpr (one x hx z p.1 y hy p.2 h · ne),
      by rintro (rfl|rfl); exact ⟨hx,rfl⟩; exact ⟨hy,h⟩⟩
  rwa [he, sum_pair ne.symm] at hz'

lemma two_only {n x y z : ℕ} (hn : 0 < n)
    (h : 2*y ≡ 2*x [MOD n]) (k : 2*z ≡ 2*x [MOD n])
    (hy : ¬ y ≡ x [MOD n]) (hz : ¬ z ≡ x [MOD n]) : y ≡ z [MOD n] := by
  have aux (u : ℕ) : (2*u) % n = 2*(u % n) ∨ (2*u) % n = 2*(u % n)-n ∧ n ≤ 2*(u % n) := by
    rw [← Nat.mul_mod_mod]
    have := Nat.mod_lt u hn
    by_cases l : 2*(u % n) < n
    · exact Or.inl (Nat.mod_eq_of_lt l)
    · right
      refine ⟨?_,by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Nat.ModEq at *
  have := aux x
  have := aux y
  have := aux z
  have := Nat.mod_lt x hn
  have := Nat.mod_lt y hn
  have := Nat.mod_lt z hn
  omega

lemma inc {b h n x : ℕ} (bp : 0 < b) (nh : n < h) (r : Fin h → ℕ)
    (hl : x + b^n < b^(n+1)) :
    exp (2 * (Real.pi : ℂ) * I * (∑ j : Fin h, (↑(r j * ((x+b^n) / b^j.val % b)) : ℂ) / b)) =
    exp (2 * (Real.pi : ℂ) * I * (∑ j : Fin h, (↑(r j * (x / b^j.val % b)) : ℂ) / b)) *
      exp (2 * (Real.pi : ℂ) * I * (↑(r ⟨n,nh⟩) / b)) := by
  let t : Fin h := ⟨n,nh⟩
  have e (j : Fin h) : (x + b^n) / b^j.val % b =
      x / b^j.val % b + (if j = t then 1 else 0) := by
    split_ifs with je
    · subst j
      change (x+b^n) / b^n % b = x / b^n % b + 1
      have l : (x+b^n) / b^n < b := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by rw [← pow_succ']; exact hl)
      rw [Nat.add_div_right _ (by positivity)] at l ⊢
      rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt (by omega)]
    have ne : j.val ≠ n := fun eq => je (Fin.ext eq)
    rcases lt_or_gt_of_ne ne with lt | gt
    · have hd : b^j.val*b ∣ b^n := by rw [← pow_succ]; exact pow_dvd_pow _ lt
      rw [← Nat.mod_mul_right_div_self, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero,
        Nat.mod_mod, Nat.mod_mul_right_div_self, add_zero]
    · have l := hl.trans_le (Nat.pow_le_pow_right bp gt)
      rw [Nat.div_eq_of_lt l, Nat.div_eq_of_lt (show x < b^j.val by omega), add_zero]
  simp only [e, Nat.mul_add, Nat.cast_add, add_div, sum_add_distrib, mul_ite, mul_one, mul_zero,
    apply_ite Nat.cast, Nat.cast_zero, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true]
  rw [mul_add, exp_add]

lemma shift {b B x a : ℕ} (bp : 0 < b) (f : ℕ → ℂ) (ω : ℂ)
    (per : ∀ {x y}, x ≡ y [MOD B*b] → f x = f y)
    (mul : ∀ x y, f (x*y) = f x * f y)
    (e : ∀ z : ℕ, f (1+B*z) = ω^(a*z))
    (hx : x.Coprime b) (d : ℕ) :
    ∃ z : ℕ, x*z ≡ d [MOD b] ∧ f (x+B*d) = f x * ω^(a*z) := by
  have : NeZero b := ⟨bp.ne'⟩
  let u := ZMod.unitOfCoprime x hx
  let z := ((↑u⁻¹ : ZMod b) * d).val
  have l : x*z ≡ d [MOD b] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
    change (↑u : ZMod b) * ↑u⁻¹ * d = _
    rw [Units.mul_inv, one_mul]
  refine ⟨z, l, ?_⟩
  rw [← e, ← mul, show x*(1+B*z) = x+B*(x*z) by ring]
  exact per ((Nat.ModEq.refl x).add (l.symm.mul_left' B))

lemma atTop {b B a : ℕ} (bp : 0 < b) (ha : a.Coprime b) (db : b ∣ B) (f : ℕ → ℂ) {ω : ℂ}
    (hw : IsPrimitiveRoot ω b)
    (per : ∀ {x y}, x ≡ y [MOD B*b] → f x = f y)
    (mul : ∀ x y, f (x*y) = f x * f y)
    (nz : ∀ x, Nat.Coprime x b → f x ≠ 0)
    (e : ∀ z : ℕ, f (1+B*z) = ω^(a*z))
    {x y : ℕ} (hx : x.Coprime b) (h : x ≡ y [MOD B]) (he : f x = f y) :
    x ≡ y [MOD B*b] := by
  have aux (x y : ℕ) (hx : x.Coprime b) (h : x ≡ y [MOD B]) (he : f x = f y)
      (l : x ≤ y) : x ≡ y [MOD B*b] := by
    obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' l).mp h
    obtain ⟨z,hz,hf⟩ := shift bp f ω @per mul e hx d
    rw [show x+B*d = y by omega, ← he] at hf
    have hh := (hw.pow_eq_one_iff_dvd _).mp (mul_left_cancel₀ (nz x hx) (hf.symm.trans (mul_one _).symm))
    have db : b ∣ d := by
      have zz := ha.symm.dvd_of_dvd_mul_left hh
      exact Nat.dvd_of_mod_eq_zero ((show d % b = x*z % b from hz.symm).trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right zz x)))
    exact (Nat.modEq_iff_dvd' l).mpr (hd.symm ▸ Nat.mul_dvd_mul_left B db)
  rcases le_total x y with l|l
  · exact aux x y hx h he l
  · by_cases hy : y.Coprime b
    · exact (aux y x hy h.symm he.symm l).symm
    · exact False.elim (hy (by unfold Nat.Coprime; rw [← (h.of_dvd db).gcd_eq]; exact hx))

set_option maxHeartbeats 1500000 in
lemma noCancel {b n a : ℕ} (hb : 3 ≤ b) (ha : a < b) (cp : a.Coprime b)
    (f g : ℕ → ℂ) (u : ℂ) (un : u ≠ 0)
    (per : ∀ {x y}, x ≡ y [MOD b^(n+2)] → f x = f y)
    (mul : ∀ x y, f (x*y) = f x * f y)
    (p : ∀ x k, f (x^k) = f x ^ k)
    (nz : ∀ x, Nat.Coprime x b → f x ≠ 0)
    (top : ∀ {x y}, Nat.Coprime x b → x ≡ y [MOD b^(n+1)] → f x = f y → x ≡ y [MOD b^(n+2)])
    (gp : ∀ x, g x ^ b = 1)
    (gi : ∀ x, x + b^n < b^(n+1) → g (x+b^n) = g x * u) :
    ∑ x ∈ range (b^(n+1)) with x % b = a, g x * f x ≠ 0 := by
  classical
  let D := b^n
  let B := b^(n+1)
  let s := (range B).filter fun x => x % b = a
  let w := fun x => g x * f x
  have bp : 0 < b := by omega
  have low {x : ℕ} (hx : x ∈ s) : x ≡ a [MOD b] :=
    Eq.trans (mem_filter.mp hx).2 (Nat.mod_eq_of_lt ha).symm
  have lt {x : ℕ} (hx : x ∈ s) : x < B := mem_range.mp (mem_filter.mp hx).1
  have unit {x : ℕ} (hx : x ∈ s) : x.Coprime b := (low hx).gcd_eq.trans cp
  have wp (x) : w x ^ b = f x ^ b := by simp [w,mul_pow,gp]
  have wn (x) (hx : x ∈ s) : w x ≠ 0 :=
    mul_ne_zero (fun he => by have h := gp x; rw [he,zero_pow bp.ne'] at h; exact zero_ne_one h)
      (nz x (unit hx))
  have hr (x) (hx : x ∈ s) (y) (hy : y ∈ s) : w x ^ (b^(n+2)) = w y ^ (b^(n+2)) := by
    rw [pow_succ' b (n+1), pow_mul, pow_mul, wp, wp, ← pow_mul, ← pow_mul, ← pow_succ',
      ← p, ← p]
    exact per ((raised ((low hx).trans (low hy).symm) (n+2)).of_dvd (pow_dvd_pow _ (by omega)))
  intro hz
  by_cases hn : n = 0
  · have se : s = {a} := by
      ext x
      simp only [s, B, hn, zero_add, pow_one, mem_filter, mem_range, mem_singleton]
      exact ⟨fun h => (Nat.mod_eq_of_lt h.1).symm.trans h.2, by rintro rfl; exact ⟨ha,Nat.mod_eq_of_lt ha⟩⟩
    change ∑ x ∈ s, w x = 0 at hz
    rw [se,sum_singleton] at hz
    exact wn a (by rw [se]; simp) hz
  have sep {x y} (hx : x ∈ s) (hy : y ∈ s) (e : w x ^ b = w y ^ b)
      (l : x ≡ y [MOD b^2]) : x = y := by
    rw [wp,wp] at e
    exact (separate bp f (fun z => p z b) @top (unit hx) l e).eq_of_lt_of_lt (lt hx) (lt hy)
  have dbl {x y} (hx : x ∈ s) (hy : y ∈ s) (e : w x ^ b = w y ^ b) :
      2*x ≡ 2*y [MOD b^2] := by
    have h := (low hx).trans (low hy).symm
    rw [wp,wp, ← p, ← p] at e
    exact double hb (unit hx) h (detect bp f (fun z => p z b) @top (n := 2)
      le_rfl (by omega) ((unit hx).pow_left b) (liftPow (n:=1) le_rfl (by simpa using h)) e)
  have pairs := pair_zero bp hr wn hz (by
    intro x hx y hy z hz ey ez ny nz'
    exact sep hy hz (ey.trans ez.symm) (two_only (by positivity) (dbl hy hx ey) (dbl hz hx ez)
      (fun h => ny (sep hy hx ey h)) (fun h => nz' (sep hz hx ez h))))
  have db : b ∣ D := dvd_pow_self _ hn
  have mem {x} (hx : x ∈ s) (l : x+D < B) : x+D ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr l, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd db, add_zero, Nat.mod_mod]
    exact (mem_filter.mp hx).2
  have step (x y : ℕ) (hx : x ∈ s) (hy : y ∈ s) (lx : x+D < B) (ly : y+D < B)
      (ne : y ≠ x) :
      ¬ (w y ^ b = w x ^ b ∨ w (y+D)^b = w (x+D)^b) := by
    have hxy := (low hx).trans (low hy).symm
    have l : (x+D)*y ≡ (y+D)*x [MOD b^(n+1)] := by
      rw [add_mul, add_mul, mul_comm x y, pow_succ]
      exact (Nat.ModEq.refl _).add (hxy.symm.mul_left' D)
    have m := per (liftPow (by omega) l)
    rw [p,p,mul,mul,mul_pow,mul_pow] at m
    intro e
    have both : w y ^ b = w x ^ b ∧ w (y+D)^b = w (x+D)^b := by
      simp only [wp] at e ⊢
      rcases e with he|he
      · rw [he] at m
        exact ⟨he, (mul_right_cancel₀ (pow_ne_zero _ (nz x (unit hx))) m).symm⟩
      · rw [he] at m
        exact ⟨mul_left_cancel₀ (pow_ne_zero _ (nz _ (unit (mem hx lx)))) m,he⟩
    have e1 := (pairs x hx).2 y hy ne both.1
    have e2 := (pairs _ (mem hx lx)).2 _ (mem hy ly) (fun h => ne (Nat.add_right_cancel h)) both.2
    have same : f ((x+D)*y) = f ((y+D)*x) := by
      change g x * f x + g y * f y = 0 at e1
      change g (x+D) * f (x+D) + g (y+D) * f (y+D) = 0 at e2
      rw [gi x lx, gi y ly] at e2
      rw [mul,mul]
      apply mul_left_cancel₀ (mul_ne_zero (show g x ≠ 0 from left_ne_zero_of_mul (wn x hx)) un)
      linear_combination f y * e2 - u*f (y+D)*e1
    have h := top ((unit (mem hx lx)).mul_left (unit hy)) l same
    rw [add_mul, add_mul, mul_comm x y, show b^(n+2) = D*b^2 by unfold D; rw [pow_add]] at h
    exact ne (sep hy hx both.1 (Nat.ModEq.mul_left_cancel' (show D ≠ 0 by unfold D; positivity)
      (Nat.ModEq.add_left_cancel' _ h)))
  have ad : a < D := ha.trans_le (Nat.le_of_dvd (by unfold D; positivity) db)
  have bl : 3*D ≤ B := by unfold B D; rw [pow_succ']; exact Nat.mul_le_mul_right _ hb
  have ma : a ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.mod_eq_of_lt ha⟩
  have mx := mem ma (by omega)
  obtain ⟨y,hy,ne,e⟩ := (pairs _ mx).1
  by_cases yl : y+D < B
  · exact step _ _ mx hy (by omega) yl ne (Or.inl e)
  have eq : y-D+D = y := by omega
  have my : y-D ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (by have := lt hy; omega), ?_⟩
    have he := (mem_filter.mp hy).2
    rw [← eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd db, add_zero, Nat.mod_mod] at he
    exact he
  exact step a (y-D) ma my (by omega) (by rw [eq]; exact lt hy) (by omega)
    (Or.inr (by rw [eq]; exact e))

lemma digit_pow {b h : ℕ} (bp : 0 < b) (r : Fin h → ℕ) (x : ℕ) :
    exp (2 * (Real.pi : ℂ) * I * (∑ j : Fin h, (↑(r j * (x / b^j.val % b)) : ℂ) / b)) ^ b = 1 := by
  rw [← exp_nat_mul, exp_eq_one_iff]
  refine ⟨↑(∑ j : Fin h, r j * (x / b^j.val % b) : ℕ), ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, Int.cast_natCast]
  have : (b : ℂ) ≠ 0 := by exact_mod_cast bp.ne'
  field_simp

end VdpFull

open VdpFull Finset Complex in
open scoped ComplexConjugate in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.VdpFullConductorNonvanishing : (∀ (b h : ℕ) (hb : 3 ≤ b) (hh : 2 ≤ h) (χ : DirichletCharacter ℂ (b ^ h)) (c : ℤ), DirichletCharacter.IsPrimitive χ → (∀ z : ℤ, χ ((1 + ((b ^ (h - 1) : ℕ) : ℤ) * z : ℤ) : ZMod (b ^ h)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * z : ℤ) : ℂ) / (b : ℂ)))) → ∀ (r : Fin h → ℕ) (a : ℕ), a < b → Nat.Coprime a b → Nat.Coprime (r ⟨h - 1, by omega⟩) b → ((b : ℤ) ∣ (a : ℤ) * (r ⟨h - 1, by omega⟩ : ℤ) - c) → (∑ x ∈ (Finset.range (b ^ h)).filter (fun x => x % b = a), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ j : Fin h, (((r j * ((x / b ^ j.1) % b) : ℕ) : ℂ) / (b : ℂ)))) * starRingEnd ℂ (χ (x : ZMod (b ^ h)))) ≠ 0) := by
  intro b h hb hh χ c _ hc r a ha cp cr div
  obtain ⟨n,rfl⟩ : ∃ n, h = n+2 := ⟨h-2, by omega⟩
  have bp : 0 < b := by omega
  let B := b^(n+1)
  let t : Fin (n+2) := ⟨n+1,by omega⟩
  let ω := exp (2 * (Real.pi : ℂ) * I * (↑(r t) / b))
  have hw : IsPrimitiveRoot ω b := isPrimitiveRoot_exp_of_coprime _ _ bp.ne' cr
  let f := fun x : ℕ => χ (x : ZMod (b^(n+2)))
  let E := fun x : ℕ => exp (2 * (Real.pi : ℂ) * I *
      (∑ j : Fin (n+2), (↑(r j * (x / b^j.val % b)) : ℂ) / b))
  have eq : b^(n+2) = B*b := pow_succ .. 
  have per : ∀ {x y}, x ≡ y [MOD b^(n+2)] → f x = f y := fun h =>
    congrArg χ ((ZMod.natCast_eq_natCast_iff ..).mpr h)
  have per' : ∀ {x y}, x ≡ y [MOD B*b] → f x = f y := by rw [← eq]; exact @per
  have mul (x y) : f (x*y) = f x * f y := by simp [f]
  have pw (x k : ℕ) : f (x^k) = f x ^ k := by simp [f]
  have nz (x : ℕ) (hx : x.Coprime b) : f x ≠ 0 :=
    (((ZMod.isUnit_iff_coprime ..).mpr (hx.pow_right (n+2))).map χ).ne_zero
  have e (z : ℕ) : f (1+B*z) = ω^(a*z) := by
    have hh := hc (z : ℤ)
    rw [show n+2-1 = n+1 by omega] at hh
    simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] at hh
    unfold f B ω
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hh, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
    obtain ⟨k,hk⟩ : (b : ℤ) ∣ (a : ℤ)*↑(r t)-c := div
    refine ⟨-k*z, ?_⟩
    have hk' : (a : ℂ) * ↑(r t) - c = b * (k : ℂ) := by exact_mod_cast hk
    have : (b : ℂ) ≠ 0 := by exact_mod_cast bp.ne'
    push_cast
    field_simp
    linear_combination - (z : ℂ) * hk'
  have db : b ∣ B := dvd_pow_self _ (by omega)
  have top {x y : ℕ} (hx : x.Coprime b) (h : x ≡ y [MOD b^(n+1)]) (he : f x = f y) :
      x ≡ y [MOD b^(n+2)] := by
    rw [eq]
    exact atTop bp cp db f hw @per' mul nz e hx h he
  intro hzero
  have z : ∑ x ∈ range (B*b) with x % b = a, conj (E x) * f x = 0 := by
    have h := congrArg (starRingEnd ℂ) hzero
    rw [map_sum, map_zero] at h
    simp only [map_mul, starRingEnd_self_apply] at h
    rw [← eq]
    exact h
  have period (x : ℕ) (l : x+B < B*b) (hx : x % b = a) :
      conj (E (x+B)) * f (x+B) = conj (E x) * f x := by
    have l' : x+B < b^(n+2) := eq.symm ▸ l
    have ed : E (x+B) = E x * ω := inc bp (by omega : n+1 < n+2) r l'
    have low : x ≡ a [MOD b] := Eq.trans hx (Nat.mod_eq_of_lt ha).symm
    obtain ⟨z,hz,hf⟩ := shift bp f ω @per' mul e
      (show Nat.Coprime x b from low.gcd_eq.trans cp) 1
    have az := (low.symm.mul_right z).trans hz
    rw [mul_one, pow_eq_pow_of_modEq az hw.pow_eq_one, pow_one] at hf
    have norm : ‖ω‖ = 1 := by
      unfold ω
      rw [norm_exp]
      simp [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
    rw [ed, hf, map_mul, mul_mul_mul_comm, mul_comm (conj ω), mul_conj, normSq_eq_norm_sq, norm]
    simp
  exact noCancel hb ha cp f (fun x => conj (E x))
    (conj (exp (2 * (Real.pi : ℂ) * I * (↑(r ⟨n,by omega⟩) / b))))
    (by simp [exp_ne_zero]) @per mul pw nz @top
    (fun x => by rw [← map_pow, show E x ^ b = 1 from digit_pow bp r x, map_one])
    (fun x l => by unfold E; rw [inc bp (by omega : n < n+2) r l, map_mul])
    (VdpFull.reduce db period z bp)

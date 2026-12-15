import Mathlib

namespace Conjectures.PrimeCertificates.NormKernelAux

abbrev GI (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

lemma GI.ext' {R : Type*} [CommRing R] {x y : GI R} (h1 : x.re = y.re) (h2 : x.im = y.im) :
    x = y :=
  QuadraticAlgebra.ext h1 h2

lemma GI.zero_re {R : Type*} [CommRing R] : (0 : GI R).re = 0 := rfl
lemma GI.zero_im {R : Type*} [CommRing R] : (0 : GI R).im = 0 := rfl
lemma GI.one_re {R : Type*} [CommRing R] : (1 : GI R).re = 1 := rfl
lemma GI.one_im {R : Type*} [CommRing R] : (1 : GI R).im = 0 := rfl
lemma GI.add_re {R : Type*} [CommRing R] (x y : GI R) : (x + y).re = x.re + y.re := rfl
lemma GI.add_im {R : Type*} [CommRing R] (x y : GI R) : (x + y).im = x.im + y.im := rfl
lemma GI.mul_re {R : Type*} [CommRing R] (x y : GI R) :
    (x * y).re = x.re * y.re - x.im * y.im := by
  simp [QuadraticAlgebra.re_mul]; ring
lemma GI.mul_im {R : Type*} [CommRing R] (x y : GI R) :
    (x * y).im = x.re * y.im + x.im * y.re := by
  simp [QuadraticAlgebra.im_mul]
lemma GI.natCast_re {R : Type*} [CommRing R] (n : ℕ) : (n : GI R).re = n := by
  induction n with
  | zero => simp [GI.zero_re]
  | succ k ih => rw [Nat.cast_succ, GI.add_re, ih, GI.one_re, Nat.cast_succ]
lemma GI.natCast_im {R : Type*} [CommRing R] (n : ℕ) : (n : GI R).im = 0 := by
  induction n with
  | zero => simp [GI.zero_im]
  | succ k ih => rw [Nat.cast_succ, GI.add_im, ih, GI.one_im, zero_add]

def GI.equivProd (R : Type*) [CommRing R] : GI R ≃ R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type*} [CommRing R] [DecidableEq R] : DecidableEq (GI R) :=
  fun x y => decidable_of_iff (x.re = y.re ∧ x.im = y.im)
    ⟨fun h => QuadraticAlgebra.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance {R : Type*} [CommRing R] [Fintype R] : Fintype (GI R) :=
  Fintype.ofEquiv (R × R) (GI.equivProd R).symm

lemma GI.card (R : Type*) [CommRing R] [Fintype R] :
    Fintype.card (GI R) = Fintype.card R * Fintype.card R := by
  rw [Fintype.card_congr (GI.equivProd R), Fintype.card_prod]

def GI.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : GI R →+* GI S where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by apply GI.ext' <;> simp [GI.one_re, GI.one_im]
  map_mul' x y := by
    apply GI.ext'
    · change f (x * y).re = _
      rw [GI.mul_re, GI.mul_re]; simp
    · change f (x * y).im = _
      rw [GI.mul_im, GI.mul_im]; simp
  map_zero' := by apply GI.ext' <;> simp
  map_add' x y := by apply GI.ext' <;> simp

lemma GI.powM_eq {R : Type*} [CommRing R] (z : GI R) (m : ℕ) :
    let mul := fun a b : R × R => (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    Nat.rec (motive := fun _ => R × R) (1, 0) (fun _ w => mul w (z.re, z.im)) m =
      ((z ^ m).re, (z ^ m).im) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih, pow_succ]
    exact Prod.ext (GI.mul_re _ _).symm (GI.mul_im _ _).symm

structure NormOne (R : Type*) [CommRing R] where
  val : GI R
  prop : val.re ^ 2 + val.im ^ 2 = 1
deriving DecidableEq

lemma NormOne.ext' {R : Type*} [CommRing R] {x y : NormOne R} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

def NormOne.equivSubtype (R : Type*) [CommRing R] :
    NormOne R ≃ { z : GI R // z.re ^ 2 + z.im ^ 2 = 1 } where
  toFun z := ⟨z.val, z.prop⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] : Fintype (NormOne R) :=
  Fintype.ofEquiv { z : GI R // z.re ^ 2 + z.im ^ 2 = 1 } (NormOne.equivSubtype R).symm

instance {R : Type*} [CommRing R] : One (NormOne R) :=
  ⟨⟨1, by rw [GI.one_re, GI.one_im]; ring⟩⟩

instance {R : Type*} [CommRing R] : Mul (NormOne R) :=
  ⟨fun x y => ⟨x.val * y.val, by
    have hx := x.prop; have hy := y.prop
    rw [GI.mul_re, GI.mul_im]
    linear_combination (y.val.re ^ 2 + y.val.im ^ 2) * hx + hy⟩⟩

instance {R : Type*} [CommRing R] : Inv (NormOne R) :=
  ⟨fun x => ⟨⟨x.val.re, -x.val.im⟩, by
    have hx := x.prop
    linear_combination hx⟩⟩

lemma NormOne.one_val {R : Type*} [CommRing R] : (1 : NormOne R).val = 1 := rfl
lemma NormOne.mul_val {R : Type*} [CommRing R] (x y : NormOne R) :
    (x * y).val = x.val * y.val := rfl
lemma NormOne.inv_val_re {R : Type*} [CommRing R] (x : NormOne R) :
    (x⁻¹).val.re = x.val.re := rfl
lemma NormOne.inv_val_im {R : Type*} [CommRing R] (x : NormOne R) :
    (x⁻¹).val.im = -x.val.im := rfl

instance {R : Type*} [CommRing R] : CommGroup (NormOne R) where
  mul_assoc a b c := by apply NormOne.ext'; exact mul_assoc a.val b.val c.val
  one_mul a := by apply NormOne.ext'; exact one_mul a.val
  mul_one a := by apply NormOne.ext'; exact mul_one a.val
  mul_comm a b := by apply NormOne.ext'; exact mul_comm a.val b.val
  inv_mul_cancel a := by
    apply NormOne.ext'
    apply GI.ext'
    · rw [NormOne.mul_val, GI.mul_re, NormOne.inv_val_re, NormOne.inv_val_im,
        NormOne.one_val, GI.one_re]
      linear_combination a.prop
    · rw [NormOne.mul_val, GI.mul_im, NormOne.inv_val_re, NormOne.inv_val_im,
        NormOne.one_val, GI.one_im]
      ring

lemma NormOne.val_pow {R : Type*} [CommRing R] (z : NormOne R) (n : ℕ) :
    (z ^ n).val = z.val ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, NormOne.mul_val, ih]

def NormOne.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    NormOne R →* NormOne S where
  toFun z := ⟨GI.map f z.val, by
    have h := congr_arg f z.prop
    simpa [GI.map] using h⟩
  map_one' := by
    apply NormOne.ext'; apply GI.ext'
    · change f (1 : GI R).re = (1 : GI S).re; rw [GI.one_re, GI.one_re, map_one]
    · change f (1 : GI R).im = (1 : GI S).im; rw [GI.one_im, GI.one_im, map_zero]
  map_mul' x y := by
    apply NormOne.ext'; apply GI.ext'
    · change f (x.val * y.val).re = (GI.map f x.val * GI.map f y.val).re
      rw [GI.mul_re, GI.mul_re]; simp [GI.map]
    · change f (x.val * y.val).im = (GI.map f x.val * GI.map f y.val).im
      rw [GI.mul_im, GI.mul_im]; simp [GI.map]

lemma pow_prime_lift {A : Type*} [CommRing A] {q k : ℕ} (hk : 1 ≤ k)
    {x y : A} (hx : x = 1 + (q ^ k : ℕ) * y) :
    ∃ y' : A, x ^ q = 1 + (q ^ (k + 1) : ℕ) * y' := by
  rw [hx, add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm]
  have hdvd : ∀ i ∈ Finset.range q,
      ∃ c : A, ((q ^ k : ℕ) * y) ^ (i + 1) * (q.choose (i + 1) : A) =
        (q ^ (k + 1) : ℕ) * c := by
    intro i _
    cases i with
    | zero =>
      refine ⟨y, ?_⟩
      simp only [zero_add, Nat.choose_one_right, pow_succ, Nat.cast_mul]
      ring
    | succ j =>
      have hexp : k + 1 ≤ k * (j + 2) := by nlinarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
      refine ⟨(q ^ d : ℕ) * y ^ (j + 2) * (q.choose (j + 2) : A), ?_⟩
      rw [mul_pow, ← Nat.cast_pow, ← pow_mul, hd, pow_add, Nat.cast_mul]
      ring
  choose c hc using hdvd
  refine ⟨∑ i ∈ (Finset.range q).attach, c i.1 i.2, ?_⟩
  rw [Finset.mul_sum]
  congr 1
  rw [← Finset.sum_attach (Finset.range q)]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact hc i.1 i.2

lemma kernel_pow_eq_one {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e)
    (z : NormOne (ZMod (q ^ e)))
    (hz : NormOne.map (ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q)) z = 1) :
    z ^ (q ^ (e - 1)) = 1 := by
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have hcast : ∀ a : ZMod (q ^ e),
      ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) a = 0 →
      ∃ b : ZMod (q ^ e), a = (q : ZMod (q ^ e)) * b := by
    intro a ha
    have hq_dvd : q ∣ a.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : (a.val : ZMod q) =
          ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) (a.val : ZMod (q ^ e)) := by
        simp
      rw [h1, ZMod.natCast_zmod_val, ha]
    obtain ⟨m, hm⟩ := hq_dvd
    refine ⟨(m : ZMod (q ^ e)), ?_⟩
    rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul]
  have hre : ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) (z.val.re - 1) = 0 := by
    have h0 : ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) z.val.re = 1 :=
      congr_arg (fun w : NormOne (ZMod q) => w.val.re) hz
    rw [map_sub, map_one, h0, sub_self]
  have him : ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) z.val.im = 0 := by
    have h0 : ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q) z.val.im = 0 :=
      congr_arg (fun w : NormOne (ZMod q) => w.val.im) hz
    exact h0
  obtain ⟨b1, hb1⟩ := hcast _ hre
  obtain ⟨b2, hb2⟩ := hcast _ him
  have hbase : ∃ y : GI (ZMod (q ^ e)), z.val = 1 + (q ^ 1 : ℕ) * y := by
    refine ⟨⟨b1, b2⟩, ?_⟩
    apply GI.ext'
    · rw [GI.add_re, GI.one_re, GI.mul_re, GI.natCast_re, GI.natCast_im, zero_mul, sub_zero,
        pow_one]
      have : z.val.re - 1 = (q : ZMod (q ^ e)) * b1 := hb1
      linear_combination this
    · rw [GI.add_im, GI.one_im, GI.mul_im, GI.natCast_re, GI.natCast_im, zero_mul, add_zero,
        zero_add, pow_one]
      exact hb2
  have hind : ∀ j : ℕ, ∃ y : GI (ZMod (q ^ e)), z.val ^ (q ^ j) = 1 + (q ^ (j + 1) : ℕ) * y := by
    intro j
    induction j with
    | zero => simpa using hbase
    | succ k ih =>
      obtain ⟨yk, hyk⟩ := ih
      rw [pow_succ, pow_mul]
      exact pow_prime_lift (Nat.succ_pos k) hyk
  obtain ⟨y, hy⟩ := hind (e - 1)
  apply NormOne.ext'
  rw [NormOne.val_pow, hy, Nat.sub_add_cancel he]
  have hzero : ((q ^ e : ℕ) : GI (ZMod (q ^ e))) = 0 := by
    apply GI.ext'
    · rw [GI.natCast_re, GI.zero_re, ZMod.natCast_self]
    · rw [GI.natCast_im, GI.zero_im]
  rw [hzero, zero_mul, add_zero]
  rfl

lemma hensel_lift_int {q : ℕ} (hq : Nat.Prime q) (hodd : Odd q) (a b : ZMod q)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ x y : ℤ, (x : ZMod q) = a ∧ (y : ZMod q) = b ∧
      (q ^ k : ℤ) ∣ (x ^ 2 + y ^ 2 - 1) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ q := hq.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨(a.val : ℤ), (b.val : ℤ), ?_, ?_, ?_⟩
      · simp
      · simp
      · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp [hab]
    | succ m =>
      obtain ⟨x, y, hx, hy, hdvd⟩ := ih (Nat.succ_pos m)
      obtain ⟨c, hc⟩ := hdvd
      have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hab
        norm_num at hab
      rcases hab_ne with ha | hb
      · have h2a : (2 * a : ZMod q) ≠ 0 := mul_ne_zero h2ne ha
        set u : ZMod q := -(c : ZMod q) * (2 * a)⁻¹
        set t : ℤ := (u.val : ℤ)
        have ht : (t : ZMod q) = u := by simp [t]
        refine ⟨x + t * (q ^ (m + 1) : ℤ), y, ?_, hy, ?_⟩
        · push_cast
          have hq0 : ((q : ZMod q) ^ (m + 1)) = 0 := by
            rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m)]
          rw [hq0, mul_zero, add_zero, hx]
        · have hdiv_c : (q : ℤ) ∣ (c + 2 * x * t) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [hx, ht]
            dsimp [u]
            field_simp [h2a]
            ring
          obtain ⟨d, hd⟩ := hdiv_c
          refine ⟨d + t ^ 2 * (q ^ m : ℤ), ?_⟩
          have hexp : (x + t * (q : ℤ) ^ (m + 1)) ^ 2 + y ^ 2 - 1 =
              (x ^ 2 + y ^ 2 - 1) + 2 * x * t * (q : ℤ) ^ (m + 1) +
                t ^ 2 * ((q : ℤ) ^ (m + 1)) ^ 2 := by ring
          rw [hexp, hc]
          have h1 : (q : ℤ) ^ (m + 1) * c + 2 * x * t * (q : ℤ) ^ (m + 1) =
              (q : ℤ) ^ (m + 1) * (c + 2 * x * t) := by ring
          rw [h1, hd]
          ring
      · have h2b : (2 * b : ZMod q) ≠ 0 := mul_ne_zero h2ne hb
        set u : ZMod q := -(c : ZMod q) * (2 * b)⁻¹
        set t : ℤ := (u.val : ℤ)
        have ht : (t : ZMod q) = u := by simp [t]
        refine ⟨x, y + t * (q ^ (m + 1) : ℤ), hx, ?_, ?_⟩
        · push_cast
          have hq0 : ((q : ZMod q) ^ (m + 1)) = 0 := by
            rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m)]
          rw [hq0, mul_zero, add_zero, hy]
        · have hdiv_c : (q : ℤ) ∣ (c + 2 * y * t) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [hy, ht]
            dsimp [u]
            field_simp [h2b]
            ring
          obtain ⟨d, hd⟩ := hdiv_c
          refine ⟨d + t ^ 2 * (q ^ m : ℤ), ?_⟩
          have hexp : x ^ 2 + (y + t * (q : ℤ) ^ (m + 1)) ^ 2 - 1 =
              (x ^ 2 + y ^ 2 - 1) + 2 * y * t * (q : ℤ) ^ (m + 1) +
                t ^ 2 * ((q : ℤ) ^ (m + 1)) ^ 2 := by ring
          rw [hexp, hc]
          have h1 : (q : ℤ) ^ (m + 1) * c + 2 * y * t * (q : ℤ) ^ (m + 1) =
              (q : ℤ) ^ (m + 1) * (c + 2 * y * t) := by ring
          rw [h1, hd]
          ring

lemma card_torsion_lift {q e m : ℕ} [NeZero q] [NeZero (q ^ e)]
    (hq : Nat.Prime q) (hodd : Odd q) (he : 1 ≤ e) (hm : 1 ≤ m) (hndvd : ¬ q ∣ m) :
    Fintype.card { z : NormOne (ZMod (q ^ e)) // z ^ m = 1 } =
      Fintype.card { w : NormOne (ZMod q) // w ^ m = 1 } := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let φ := NormOne.map (ZMod.castHom (dvd_pow_self q (Nat.ne_of_gt he)) (ZMod q))
  let f : { z : NormOne (ZMod (q ^ e)) // z ^ m = 1 } → { w : NormOne (ZMod q) // w ^ m = 1 } :=
    fun z => ⟨φ z.1, by rw [← map_pow, z.2, map_one]⟩
  apply Fintype.card_of_bijective
  show Function.Bijective f
  have hcop : Nat.Coprime (q ^ (e - 1)) m :=
    (hq.coprime_iff_not_dvd.mpr hndvd).pow_left (e - 1)
  constructor
  · intro z1 z2 hEq
    have hEq' : φ z1.1 = φ z2.1 := congr_arg Subtype.val hEq
    have hφ : φ (z1.1 * z2.1⁻¹) = 1 := by
      rw [map_mul, map_inv, hEq', mul_inv_cancel]
    have hpowq : (z1.1 * z2.1⁻¹) ^ (q ^ (e - 1)) = 1 := kernel_pow_eq_one hq he _ hφ
    have hpowm : (z1.1 * z2.1⁻¹) ^ m = 1 := by
      rw [mul_pow, inv_pow, z1.2, z2.2, inv_one, mul_one]
    have hord : orderOf (z1.1 * z2.1⁻¹) = 1 := by
      have hd1 : orderOf (z1.1 * z2.1⁻¹) ∣ q ^ (e - 1) := orderOf_dvd_of_pow_eq_one hpowq
      have hd2 : orderOf (z1.1 * z2.1⁻¹) ∣ m := orderOf_dvd_of_pow_eq_one hpowm
      have hg : orderOf (z1.1 * z2.1⁻¹) ∣ Nat.gcd (q ^ (e - 1)) m := Nat.dvd_gcd hd1 hd2
      rw [hcop.gcd_eq_one] at hg
      exact Nat.dvd_one.mp hg
    have h1 : z1.1 * z2.1⁻¹ = 1 := orderOf_eq_one_iff.mp hord
    exact Subtype.ext (eq_of_mul_inv_eq_one h1)
  · intro w
    obtain ⟨x, y, hx, hy, hdvd⟩ := hensel_lift_int hq hodd w.1.val.re w.1.val.im w.1.prop e he
    have hnorm : ((x : ZMod (q ^ e)) ^ 2 + (y : ZMod (q ^ e)) ^ 2) = 1 := by
      have h0 : ((x ^ 2 + y ^ 2 - 1 : ℤ) : ZMod (q ^ e)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast hdvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    let z0 : NormOne (ZMod (q ^ e)) := ⟨⟨(x : ZMod (q ^ e)), (y : ZMod (q ^ e))⟩, hnorm⟩
    have hz0 : φ z0 = w.1 := by
      apply NormOne.ext'
      apply GI.ext'
      · change ZMod.castHom _ (ZMod q) (x : ZMod (q ^ e)) = w.1.val.re
        rw [map_intCast, hx]
      · change ZMod.castHom _ (ZMod q) (y : ZMod (q ^ e)) = w.1.val.im
        rw [map_intCast, hy]
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime (q ^ (e - 1)) hcop
    let r : ℕ := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
    have hr : (r * q ^ (e - 1)) % m = 1 % m := by
      have h1 : ((r * q ^ (e - 1) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [Nat.cast_mul]
        have hval : (r : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := ZMod.natCast_zmod_val _
        have hu : ((q ^ (e - 1) : ℕ) : ZMod m) = (u : ZMod m) := rfl
        rw [hval, hu, Nat.cast_one]
        exact_mod_cast u.inv_mul
      have h2 := congr_arg ZMod.val h1
      simpa only [ZMod.val_natCast] using h2
    let z : NormOne (ZMod (q ^ e)) := z0 ^ (r * q ^ (e - 1))
    have hzm : z ^ m = 1 := by
      have hker : φ (z0 ^ m) = 1 := by rw [map_pow, hz0, w.2]
      have hq1 : (z0 ^ m) ^ (q ^ (e - 1)) = 1 := kernel_pow_eq_one hq he _ hker
      dsimp [z]
      rw [← pow_mul, show r * q ^ (e - 1) * m = m * q ^ (e - 1) * r by ring,
        pow_mul, pow_mul, hq1, one_pow]
    refine ⟨⟨z, hzm⟩, ?_⟩
    apply Subtype.ext
    change φ z = w.1
    dsimp [z]
    rw [map_pow, hz0]
    have hpow_mod : ∀ n : ℕ, w.1 ^ n = w.1 ^ (n % m) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n m]
      rw [pow_add, pow_mul, w.2, one_pow, one_mul]
    rw [hpow_mod (r * q ^ (e - 1)), hr, ← hpow_mod 1, pow_one]

lemma card_pow_eq_one_of_isCyclic (H : Type*) [CommGroup H] [Fintype H] [DecidableEq H]
    [IsCyclic H] (m : ℕ) :
    Fintype.card { x : H // x ^ m = 1 } = Nat.gcd m (Fintype.card H) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  set N := Fintype.card H
  have hNpos : 0 < N := Fintype.card_pos
  have hord : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  set d := Nat.gcd m N
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right m N
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m N
  set k := N / d
  have hdk : d * k = N := Nat.mul_div_cancel' hd_dvd_N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hNpos
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hNpos hd_dvd_N) hd_pos
  have hcop : Nat.Coprime (m / d) k := by
    have h := Nat.coprime_div_gcd_div_gcd hd_pos
    simpa [d, k] using h
  let f : Fin d → { x : H // x ^ m = 1 } := fun j =>
    ⟨g ^ (j.val * k), by
      rw [← pow_mul]
      have hdiv : N ∣ j.val * k * m := by
        obtain ⟨m', hm'⟩ := hd_dvd_m
        refine ⟨j.val * m', ?_⟩
        calc j.val * k * m = j.val * k * (d * m') := by rw [hm']
          _ = (d * k) * (j.val * m') := by ring
          _ = N * (j.val * m') := by rw [hdk]
      rw [← hord] at hdiv
      exact orderOf_dvd_iff_pow_eq_one.mp hdiv⟩
  symm
  rw [← Fintype.card_fin d]
  apply Fintype.card_of_bijective
  show Function.Bijective f
  constructor
  · intro j1 j2 hEq
    have hpow : g ^ (j1.val * k) = g ^ (j2.val * k) := congr_arg Subtype.val hEq
    have hlt1 : j1.val * k < orderOf g := by
      rw [hord, ← hdk]; exact Nat.mul_lt_mul_of_pos_right j1.isLt hk_pos
    have hlt2 : j2.val * k < orderOf g := by
      rw [hord, ← hdk]; exact Nat.mul_lt_mul_of_pos_right j2.isLt hk_pos
    have hmul : j1.val * k = j2.val * k :=
      (pow_injOn_Iio_orderOf hlt1 hlt2) hpow
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk_pos hmul)
  · intro x
    have hx_mem : x.1 ∈ Subgroup.zpowers g := hg x.1
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hx_mem
    have hx_pow : ∃ r : ℕ, r < N ∧ g ^ r = x.1 := by
      refine ⟨(t % (N : ℤ)).toNat, ?_, ?_⟩
      · have hmod_nn : 0 ≤ t % (N : ℤ) := Int.emod_nonneg t (by positivity)
        have hmod_lt : t % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos t (by positivity)
        omega
      · have hmod_nn : 0 ≤ t % (N : ℤ) := Int.emod_nonneg t (by positivity)
        rw [← ht, ← zpow_natCast, Int.toNat_of_nonneg hmod_nn, ← hord]
        exact zpow_mod_orderOf g t
    obtain ⟨r, hr_lt, hr_eq⟩ := hx_pow
    have hpow_m : g ^ (r * m) = 1 := by rw [pow_mul, hr_eq, x.2]
    have hdvd_N : N ∣ r * m := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow_m
    have hdvd_k : k ∣ r := by
      have h1 : d * k ∣ r * (d * (m / d)) := by
        rw [hdk, Nat.mul_div_cancel' hd_dvd_m]; exact hdvd_N
      have h2 : d * k ∣ d * (r * (m / d)) := by
        simpa [mul_left_comm, mul_assoc] using h1
      have h3 : k ∣ r * (m / d) := (mul_dvd_mul_iff_left (by omega)).mp h2
      exact hcop.symm.dvd_of_dvd_mul_right h3
    obtain ⟨j, hj⟩ := hdvd_k
    have hj_lt : j < d := by
      have hmul : k * j < k * d := by rw [← hj, mul_comm k d, hdk]; exact hr_lt
      exact Nat.lt_of_mul_lt_mul_left hmul
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    apply Subtype.ext
    change g ^ (j * k) = x.1
    rw [mul_comm, ← hj, hr_eq]

lemma card_normOne_mod_four_eq_one {q m : ℕ} [NeZero q] (hq : Nat.Prime q) (hodd : Odd q)
    (hq4 : q % 4 = 1) :
    Fintype.card { w : NormOne (ZMod q) // w ^ m = 1 } = Nat.gcd m (q - 1) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨i, hi_mul⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
  have hi : i ^ 2 = -1 := by rw [pow_two, ← hi_mul]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ q := hq.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  have hine : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  let e : NormOne (ZMod q) ≃* (ZMod q)ˣ :=
    { toFun := fun z =>
        Units.mkOfMulEqOne (z.val.re + i * z.val.im) (z.val.re - i * z.val.im) (by
          linear_combination z.prop - z.val.im ^ 2 * hi)
      invFun := fun u =>
        ⟨⟨((u : ZMod q) + ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) / 2,
          ((u : ZMod q) - ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) / (2 * i)⟩, by
          have hu : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
          field_simp [h2ne, hine]
          linear_combination ((u : ZMod q) ^ 2 + ((u⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 - 2) * hi +
            (2 * i ^ 2 - 2) * hu⟩
      left_inv := fun z => by
        apply NormOne.ext'
        apply GI.ext'
        · change ((z.val.re + i * z.val.im) + (z.val.re - i * z.val.im)) / 2 = z.val.re
          field_simp [h2ne]; ring
        · change ((z.val.re + i * z.val.im) - (z.val.re - i * z.val.im)) / (2 * i) = z.val.im
          field_simp [h2ne, hine]; ring
      right_inv := fun u => by
        apply Units.ext
        change (((u : ZMod q) + ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) / 2) +
          i * (((u : ZMod q) - ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) / (2 * i)) = (u : ZMod q)
        field_simp [h2ne, hine]; ring
      map_mul' := fun x y => by
        apply Units.ext
        change (x.val * y.val).re + i * (x.val * y.val).im =
          (x.val.re + i * x.val.im) * (y.val.re + i * y.val.im)
        rw [GI.mul_re, GI.mul_im]
        linear_combination -(x.val.im * y.val.im) * hi }
  have hcard_eq : Fintype.card { w : NormOne (ZMod q) // w ^ m = 1 } =
      Fintype.card { u : (ZMod q)ˣ // u ^ m = 1 } := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun w => ⟨e w.1, by rw [← map_pow, w.2, map_one]⟩
        invFun := fun u => ⟨e.symm u.1, by rw [← map_pow, u.2, map_one]⟩
        left_inv := fun w => Subtype.ext (e.symm_apply_apply w.1)
        right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
  rw [hcard_eq, card_pow_eq_one_of_isCyclic (ZMod q)ˣ m]
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]

lemma card_normOne_mod_four_eq_three {q m : ℕ} [NeZero q] (hq : Nat.Prime q) (hodd : Odd q)
    (hq4 : q % 4 ≠ 1) :
    Fintype.card { w : NormOne (ZMod q) // w ^ m = 1 } = Nat.gcd m (q + 1) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hq3 : q % 4 = 3 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hnosq : ∀ y : ZMod q, y ^ 2 ≠ -1 := by
    intro y hy
    have hsq : IsSquare (-1 : ZMod q) := ⟨y, by rw [← pow_two, hy]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq hq3
  have : Fact (∀ r : ZMod q, r ^ 2 ≠ (-1 : ZMod q) + 0 * r) :=
    ⟨fun r => by simpa using hnosq r⟩
  have : CharP (GI (ZMod q)) q := by
    constructor
    intro n
    constructor
    · intro h
      have hre := congr_arg QuadraticAlgebra.re h
      rw [GI.natCast_re, GI.zero_re] at hre
      exact (ZMod.natCast_eq_zero_iff n q).mp hre
    · intro hdvd
      apply GI.ext'
      · rw [GI.natCast_re, GI.zero_re]
        exact (ZMod.natCast_eq_zero_iff n q).mpr hdvd
      · rw [GI.natCast_im, GI.zero_im]
  have hI_pow : (⟨0, 1⟩ : GI (ZMod q)) ^ q = ⟨0, -1⟩ := by
    have hI2 : (⟨0, 1⟩ : GI (ZMod q)) ^ 2 = -1 := by
      apply GI.ext'
      · rw [pow_two, GI.mul_re]; change (0 : ZMod q) * 0 - 1 * 1 = -(1 : GI (ZMod q)).re
        rw [GI.one_re]; ring
      · rw [pow_two, GI.mul_im]; change (0 : ZMod q) * 1 + 1 * 0 = -(1 : GI (ZMod q)).im
        rw [GI.one_im]; ring
    have hI4 : (⟨0, 1⟩ : GI (ZMod q)) ^ 4 = 1 := by
      calc (⟨0, 1⟩ : GI (ZMod q)) ^ 4 = ((⟨0, 1⟩ : GI (ZMod q)) ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hI2]
        _ = 1 := by ring
    have hq_eq : q = 4 * (q / 4) + 3 := by omega
    calc (⟨0, 1⟩ : GI (ZMod q)) ^ q
        = (⟨0, 1⟩ : GI (ZMod q)) ^ (4 * (q / 4) + 3) := congr_arg (fun n => (⟨0, 1⟩ : GI (ZMod q)) ^ n) hq_eq
      _ = ((⟨0, 1⟩ : GI (ZMod q)) ^ 4) ^ (q / 4) * ((⟨0, 1⟩ : GI (ZMod q)) ^ 2 * ⟨0, 1⟩) := by
          rw [pow_add, pow_mul]; ring
      _ = ⟨0, -1⟩ := by
          rw [hI4, one_pow, one_mul, hI2]
          apply GI.ext'
          · rw [GI.mul_re]; change -(1 : GI (ZMod q)).re * 0 - -(1 : GI (ZMod q)).im * 1 = 0
            rw [GI.one_re, GI.one_im]; ring
          · rw [GI.mul_im]; change -(1 : GI (ZMod q)).re * 1 + -(1 : GI (ZMod q)).im * 0 = -1
            rw [GI.one_re, GI.one_im]; ring
  have hFrob : ∀ z : GI (ZMod q), z ^ q = ⟨z.re, -z.im⟩ := by
    intro z
    have hdec : z = ⟨z.re, 0⟩ + ⟨z.im, 0⟩ * ⟨0, 1⟩ := by
      apply GI.ext'
      · rw [GI.add_re, GI.mul_re]; ring
      · rw [GI.add_im, GI.mul_im]; ring
    have hreal_pow : ∀ a : ZMod q, (⟨a, 0⟩ : GI (ZMod q)) ^ q = ⟨a, 0⟩ := by
      intro a
      have h1 : ∀ k : ℕ, (⟨a, 0⟩ : GI (ZMod q)) ^ k = ⟨a ^ k, 0⟩ := by
        intro k
        induction k with
        | zero =>
          apply GI.ext'
          · rw [pow_zero, GI.one_re]; simp
          · rw [pow_zero, GI.one_im]
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          apply GI.ext'
          · rw [GI.mul_re]; ring
          · rw [GI.mul_im]; ring
      rw [h1 q, ZMod.pow_card]
    conv_lhs => rw [hdec]
    rw [add_pow_char, mul_pow, hreal_pow, hreal_pow, hI_pow]
    apply GI.ext'
    · rw [GI.add_re, GI.mul_re]; ring
    · rw [GI.add_im, GI.mul_im]; ring
  have hpow_q1 : ∀ z : GI (ZMod q), z ^ (q + 1) = ⟨z.re ^ 2 + z.im ^ 2, 0⟩ := by
    intro z
    rw [pow_succ', hFrob]
    apply GI.ext'
    · rw [GI.mul_re]; ring
    · rw [GI.mul_im]; ring
  have hmem : ∀ u : (GI (ZMod q))ˣ, u ^ (q + 1) = 1 ↔ u.1.re ^ 2 + u.1.im ^ 2 = 1 := by
    intro u
    constructor
    · intro hu
      have h1 : (u.1 : GI (ZMod q)) ^ (q + 1) = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu]; rfl
      rw [hpow_q1] at h1
      have hre := congr_arg QuadraticAlgebra.re h1
      rwa [GI.one_re] at hre
    · intro hnorm
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hpow_q1, hnorm]
      rfl
  set g := Nat.gcd m (q + 1)
  have hcard_eq : Fintype.card { w : NormOne (ZMod q) // w ^ m = 1 } =
      Fintype.card { u : (GI (ZMod q))ˣ // u ^ g = 1 } := by
    refine Fintype.card_congr ?_
    let mkU : NormOne (ZMod q) → (GI (ZMod q))ˣ := fun w =>
      Units.mkOfMulEqOne w.val ⟨w.val.re, -w.val.im⟩ (by
        apply GI.ext'
        · rw [GI.mul_re, GI.one_re]; linear_combination w.prop
        · rw [GI.mul_im, GI.one_im]; ring)
    refine
      { toFun := fun w => ⟨mkU w.1, by
          have huq1 : mkU w.1 ^ (q + 1) = 1 := (hmem (mkU w.1)).mpr w.1.prop
          have hum : mkU w.1 ^ m = 1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val]
            have h2 := congr_arg NormOne.val w.2
            rw [NormOne.val_pow] at h2
            exact h2
          have hord1 : orderOf (mkU w.1) ∣ m := orderOf_dvd_of_pow_eq_one hum
          have hord2 : orderOf (mkU w.1) ∣ q + 1 := orderOf_dvd_of_pow_eq_one huq1
          exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hord1 hord2)⟩
        invFun := fun u =>
          have huq1 : u.1 ^ (q + 1) = 1 := by
            obtain ⟨t, ht⟩ := Nat.gcd_dvd_right m (q + 1)
            rw [ht, pow_mul, u.2, one_pow]
          have hum : u.1 ^ m = 1 := by
            obtain ⟨t, ht⟩ := Nat.gcd_dvd_left m (q + 1)
            rw [ht, pow_mul, u.2, one_pow]
          ⟨⟨u.1.1, (hmem u.1).mp huq1⟩, by
            apply NormOne.ext'
            rw [NormOne.val_pow]
            have h2 := congr_arg Units.val hum
            rwa [Units.val_pow_eq_pow_val] at h2⟩
        left_inv := fun w => by apply Subtype.ext; apply NormOne.ext'; rfl
        right_inv := fun u => by apply Subtype.ext; apply Units.ext; rfl }
  rw [hcard_eq, card_pow_eq_one_of_isCyclic (GI (ZMod q))ˣ g]
  have hcardK : Fintype.card (GI (ZMod q))ˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, GI.card, ZMod.card, pow_two]
  rw [hcardK]
  have hdvd_sq : q + 1 ∣ q ^ 2 - 1 := by
    refine ⟨q - 1, ?_⟩
    have hq1 : 1 ≤ q := hq.one_le
    zify [hq1, show 1 ≤ q ^ 2 by nlinarith]
    ring
  exact Nat.gcd_eq_left (dvd_trans (Nat.gcd_dvd_right m (q + 1)) hdvd_sq)

end Conjectures.PrimeCertificates.NormKernelAux

open Conjectures.PrimeCertificates.NormKernelAux in
theorem Conjectures.PrimeCertificates.NormKernel : (by
  classical
  exact
    ∀ (q e m : ℕ), Nat.Prime q → Odd q → 1 ≤ e → 1 ≤ m → ¬ q ∣ m →
      let R := ZMod (q ^ e)
      let mul := fun z w : R × R =>
        (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
      let powM := fun z : R × R => Nat.rec (motive := fun _ => R × R)
        (1, 0) (fun _ w => mul w z) m
      let units := (Finset.univ : Finset (Fin (q ^ e) × Fin (q ^ e))).filter
        (fun a => let z : R × R := (a.1.val, a.2.val)
                  z.1 ^ 2 + z.2 ^ 2 = 1 ∧ powM z = (1, 0))
      units.card = Nat.gcd m (if q % 4 = 1 then q - 1 else q + 1)) := by
  classical
  intro q e m hq hodd he hm hndvd
  dsimp only
  have : NeZero (q ^ e) := ⟨pow_ne_zero e hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcard_filter :
      ((Finset.univ : Finset (Fin (q ^ e) × Fin (q ^ e))).filter
        (fun a => let z : ZMod (q ^ e) × ZMod (q ^ e) := (a.1.val, a.2.val)
                  z.1 ^ 2 + z.2 ^ 2 = 1 ∧
                  Nat.rec (motive := fun _ => ZMod (q ^ e) × ZMod (q ^ e))
                    (1, 0) (fun _ w => (w.1 * z.1 - w.2 * z.2, w.1 * z.2 + w.2 * z.1)) m = (1, 0))).card =
      Fintype.card { z : NormOne (ZMod (q ^ e)) // z ^ m = 1 } := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    let toF : Fin (q ^ e) ≃ ZMod (q ^ e) :=
      { toFun := fun i => (i.val : ZMod (q ^ e))
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun i => by
          apply Fin.ext
          change ((i.val : ZMod (q ^ e)).val) = i.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun x => by
          change ((x.val : ZMod (q ^ e))) = x
          exact ZMod.natCast_zmod_val x }
    refine
      { toFun := fun a =>
          have ha := (Finset.mem_filter.mp a.2).2
          let g : GI (ZMod (q ^ e)) := ⟨toF a.1.1, toF a.1.2⟩
          ⟨⟨g, ha.1⟩, by
            apply NormOne.ext'
            rw [NormOne.val_pow]
            have hpow := GI.powM_eq g m
            dsimp only at hpow
            have hpair : ((g ^ m).re, (g ^ m).im) = (1, 0) := hpow.symm.trans ha.2
            exact GI.ext' (congr_arg Prod.fst hpair) (congr_arg Prod.snd hpair)⟩
        invFun := fun z =>
          ⟨(toF.symm z.1.val.re, toF.symm z.1.val.im), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h1 : ((toF.symm z.1.val.re).val : ZMod (q ^ e)) = z.1.val.re :=
              ZMod.natCast_zmod_val z.1.val.re
            have h2 : ((toF.symm z.1.val.im).val : ZMod (q ^ e)) = z.1.val.im :=
              ZMod.natCast_zmod_val z.1.val.im
            dsimp only
            rw [h1, h2]
            refine ⟨z.1.prop, ?_⟩
            have hpow := GI.powM_eq z.1.val m
            dsimp only at hpow
            rw [hpow]
            have hzm : z.1.val ^ m = 1 := by
              have h := congr_arg NormOne.val z.2
              rwa [NormOne.val_pow] at h
            rw [hzm]
            rfl⟩
        left_inv := fun a => by
          apply Subtype.ext
          exact Prod.ext (toF.symm_apply_apply a.1.1) (toF.symm_apply_apply a.1.2)
        right_inv := fun z => by
          apply Subtype.ext
          apply NormOne.ext'
          exact GI.ext' (toF.apply_symm_apply z.1.val.re) (toF.apply_symm_apply z.1.val.im) }
  rw [hcard_filter, card_torsion_lift hq hodd he hm hndvd]
  split_ifs with hq4
  · exact card_normOne_mod_four_eq_one hq hodd hq4
  · exact card_normOne_mod_four_eq_three hq hodd hq4

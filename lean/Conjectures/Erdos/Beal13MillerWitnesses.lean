import Mathlib

noncomputable section

namespace BealMiller

open Polynomial

def B : ℕ := 2^56

def mask (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k + B * mask k n

def fit (n k x : ℕ) : Bool := (x &&& mask k n) == x

noncomputable def pol : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | n+1, x => C (x % B) + X * pol n (x >>> 56)

lemma pol_coeff {i n x : ℕ} (hi : i < n) : (pol n x).coeff i = (x / B^i) % B := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [pol, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, pow_zero, Nat.div_one]
    | succ i =>
      rw [pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, ih (by omega),
        Nat.shiftRight_eq_div_pow]
      change (x / B / B^i) % B = _
      rw [Nat.div_div_eq_div_mul, pow_succ' B i]

lemma fit_spec {n k x : ℕ} (hk : k < B) (hx : fit n k x = true) :
    (pol n x).eval B = x ∧ (∀ i, (pol n x).coeff i ≤ k) ∧
      (∀ i, n ≤ i → (pol n x).coeff i = 0) := by
  induction n generalizing x with
  | zero =>
    have he : x = 0 := by
      have he : x &&& mask k 0 = x := beq_iff_eq.mp hx
      simpa [mask] using he.symm
    simp [he, pol]
  | succ n ih =>
    have hB : 0 < B := by decide
    have he : x &&& mask k (n+1) = x := beq_iff_eq.mp hx
    have hlow : x % B ≤ k := by
      have hm : (x &&& mask k (n+1)) % 2^56 = x % 2^56 :=
        congrArg (fun z : ℕ => z % (2^56)) he
      rw [Nat.and_mod_two_pow] at hm
      change (x % B &&& (mask k (n+1) % B)) = x % B at hm
      rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk] at hm
      exact hm.symm.le.trans Nat.and_le_right
    have hhi : fit n k (x >>> 56) = true := by
      have hm : (x &&& mask k (n+1)) >>> 56 = x >>> 56 :=
        congrArg (fun z : ℕ => z >>> 56) he
      rw [Nat.shiftRight_and_distrib] at hm
      have em : mask k (n+1) >>> 56 = mask k n := by
        rw [Nat.shiftRight_eq_div_pow]
        change mask k (n+1) / B = _
        rw [mask, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hk, zero_add]
      rw [em] at hm
      exact beq_iff_eq.mpr hm
    obtain ⟨ht,ha,hb⟩ := ih hhi
    refine ⟨?_, ?_, ?_⟩
    · rw [pol, eval_add, eval_C, eval_mul, eval_X, ht, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_add_div x B
    · rintro (_|i)
      · rw [pol, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        exact hlow
      · rw [pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        exact ha i
    · rintro (_|i) hi
      · omega
      · rw [pol, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        exact hb i (by omega)

end BealMiller

namespace BealMiller
open Polynomial Finset

lemma small_ext {A : ℕ} (ha : 2 ≤ A) (p q : ℕ[X]) (hp : ∀ i, p.coeff i < A)
    (hq : ∀ i, q.coeff i < A) (h : p.eval A = q.eval A) : p = q := by
  have step (r : ℕ[X]) : A * r.divX.eval A + r.coeff 0 = r.eval A := by
    simpa only [eval_add, eval_mul, eval_X, eval_C] using
      congrArg (fun f : ℕ[X] => f.eval A) (X_mul_divX_add r)
  have h0 (r : ℕ[X]) (hr : ∀ i, r.coeff i < A) : r.eval A % A = r.coeff 0 := by
    rw [← step r, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr 0)]
  ext i
  induction i generalizing p q with
  | zero => exact (h0 p hp).symm.trans ((congrArg (fun a => a % A) h).trans (h0 q hq))
  | succ i ih =>
    have hconst := (h0 p hp).symm.trans ((congrArg (fun a => a % A) h).trans (h0 q hq))
    have e := (step p).trans (h.trans (step q).symm)
    rw [hconst] at e
    have hdiv := Nat.eq_of_mul_eq_mul_left (show 0 < A by omega) (Nat.add_right_cancel e)
    rw [← coeff_divX, ← coeff_divX]
    exact ih p.divX q.divX (fun j => by rw [coeff_divX]; exact hp _)
      (fun j => by rw [coeff_divX]; exact hq _) hdiv

lemma coeff_mul_bound (p q : ℕ[X]) (n u v : ℕ) (hp : ∀ i, p.coeff i ≤ u)
    (hq : ∀ i, q.coeff i ≤ v) (hl : ∀ i, n ≤ i → p.coeff i = 0) (i : ℕ) :
    (p*q).coeff i ≤ n*u*v := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ j ∈ range (i+1), p.coeff j * q.coeff (i-j)) ≤ n*u*v
  calc
    _ = ∑ j ∈ range (min n (i+1)), p.coeff j * q.coeff (i-j) := by
      symm
      apply sum_subset (range_mono (min_le_right _ _))
      intro j hj hn
      rw [hl j (by rw [mem_range] at hj hn; omega), zero_mul]
    _ ≤ ∑ _j ∈ range (min n (i+1)), u*v :=
      sum_le_sum fun j _ => Nat.mul_le_mul (hp j) (hq (i-j))
    _ ≤ n*u*v := by
      rw [sum_const, card_range, smul_eq_mul, mul_assoc n]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)

end BealMiller

namespace BealMiller

open Polynomial

def fits (a : ℕ) := fit 157 31 a

def bad : ℕ := mask 31 157 + 1

lemma bad_eq : fits bad = false := by
  decide +kernel

structure Engine where
  q : ℕ
  n : ℕ
  P : ℕ
  W : ℕ

namespace Engine

variable (e : Engine)

noncomputable def raw (a : ℕ) := pol 157 a

def coarse (a : ℕ) : ℕ :=
  ((a * ((2^27 + e.q - 1) / e.q)) >>> 27) &&& mask (2^27-1) 314

def remWord (a : ℕ) : ℕ := a - e.q * e.coarse a

def top (a : ℕ) : ℕ := a >>> (56 * e.n)

def cert (x y t d z c : ℕ) : Bool :=
  fits x && (fits y && (fits t && (fits d && (fits z &&
    (fit 314 (2^27-1) c &&
    (x*y + t + (e.q - 1)*(e.P*d+z) == e.q*c))))))

def tern (x y t : ℕ) : ℕ :=
  let a := x*y + t
  let d := e.remWord (e.top (e.remWord (e.top a) * e.W))
  let z := e.remWord (a+(e.q - 1)*e.P*d)
  let c := e.coarse (a+(e.q - 1)*(e.P*d+z))
  if e.cert x y t d z c then z else bad

def mul (x y : ℕ) := e.tern x y 0
def plus (x y : ℕ) := e.tern x 1 y
def minus (x y : ℕ) := e.tern y (e.q-1) x

def power (eng : Engine) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else bad
  | l+1, k =>
    let b := power eng x l (k / 2)
    let c := eng.mul b b
    if k % 2 = 0 then c else eng.mul c x

end Engine
end BealMiller

namespace BealMiller.Engine
open Polynomial
variable {F : Type} [Field F] {e : Engine} {z : F}

noncomputable def ev (z : F) (a : ℕ) : F := (raw a).eval₂ (Nat.castRingHom F) z

structure Valid (e : Engine) (z : F) : Prop where
  low : 0 < e.q
  high : e.q ≤ 31
  zero : (e.q : F) = 0
  fitsP : fits e.P = true
  root : ev z e.P = 0

lemma cert_poly {x y t d v c : ℕ} (hp : fits e.P = true) (hq : e.q ≤ 31)
    (h : e.cert x y t d v c = true) :
    fits x = true ∧ fits y = true ∧ fits t = true ∧
    raw x * raw y + raw t + C (e.q - 1) * (raw e.P * raw d + raw v) =
      C e.q * pol 314 c := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hx, hy, ht, hd, hv, hc, he⟩ := h
  have hk : 31 < B := by decide
  obtain ⟨ax, bx, cx⟩ := fit_spec hk hx
  obtain ⟨ay, by', _⟩ := fit_spec hk hy
  obtain ⟨at', bt, _⟩ := fit_spec hk ht
  obtain ⟨ad, bd, _⟩ := fit_spec hk hd
  obtain ⟨av, bv, _⟩ := fit_spec hk hv
  obtain ⟨ap, bp, cp⟩ := fit_spec hk hp
  obtain ⟨ac, bc, _⟩ := fit_spec (by decide : 2^27 - 1 < B) hc
  refine ⟨hx, hy, ht, small_ext (by decide : 2 ≤ B) _ _ ?_ ?_ ?_⟩
  · intro i
    simp only [coeff_add, coeff_C_mul]
    have h₁ := coeff_mul_bound _ _ 157 31 31 bx by' cx i
    have h₂ := coeff_mul_bound _ _ 157 31 31 bp bd cp i
    have h₃ := Nat.mul_le_mul (show e.q - 1 ≤ 31 by omega) (Nat.add_le_add h₂ (bv i))
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add h₁ (bt i)) h₃) (by decide)
  · intro i
    rw [coeff_C_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul hq (bc i)) (by decide)
  · simp only [raw, eval_add, eval_mul, eval_C, ax, ay, at', ad, av, ap, ac]
    exact he

lemma cert_extract {x y t : ℕ} (h : fits (e.tern x y t) = true) :
    ∃ d c, e.cert x y t d (e.tern x y t) c = true := by
  have aux (d v c : ℕ) :
      fits (if e.cert x y t d v c then v else bad) = true →
      ∃ d' c', e.cert x y t d' (if e.cert x y t d v c then v else bad) c' = true := by
    split
    · rename_i hc
      exact fun _ => ⟨d, c, hc⟩
    · simp only [bad_eq, Bool.false_eq_true, false_implies]
  unfold tern at h ⊢
  exact aux _ _ _ h

def Denotes (z : F) (a : ℕ) (u : F) : Prop := fits a = true → ev z a = u

lemma tern_sound (hz : e.Valid z) {x y t : ℕ} {a b c : F}
    (hx : Denotes z x a) (hy : Denotes z y b) (ht : Denotes z t c) :
    Denotes z (e.tern x y t) (a*b+c) := by
  intro h
  obtain ⟨d, k, hd⟩ := cert_extract h
  obtain ⟨h₁, h₂, h₃, he⟩ := cert_poly hz.fitsP hz.high hd
  have hu := congrArg (fun p : ℕ[X] => p.eval₂ (Nat.castRingHom F) z) he
  simp only [eval₂_add, eval₂_mul, eval₂_C] at hu
  change ev z x * ev z y + ev z t + (↑(e.q - 1) : F) * (ev z e.P * ev z d +
    ev z (e.tern x y t)) = (e.q : F) * _ at hu
  rw [hx h₁, hy h₂, ht h₃, hz.root, Nat.cast_sub hz.low, Nat.cast_one, hz.zero] at hu
  linear_combination -hu

lemma ev_small (z : F) {k : ℕ} (hk : k ≤ 31) (h : fits k = true) : ev z k = k := by
  obtain ⟨a, b, _⟩ := fit_spec (by decide : 31 < B) h
  have he : raw k = C k := by
    apply small_ext (by decide : 2 ≤ B)
    · exact fun i => lt_of_le_of_lt (b i) (by decide)
    · intro i
      rw [coeff_C]
      split
      · exact lt_of_le_of_lt hk (by decide)
      · decide
    · rw [raw, a, eval_C]
  rw [ev, he, eval₂_C, show (Nat.castRingHom F) k = (k : F) from rfl]

lemma ev_B (z : F) : ev z B = z := by
  have a := fit_spec (by decide : 31 < B) (by decide +kernel : fit 157 31 B = true)
  have he : raw B = X := by
    apply small_ext (by decide : 2 ≤ B)
    · exact fun i => lt_of_le_of_lt (a.2.1 i) (by decide)
    · intro i
      rw [coeff_X]
      split <;> decide
    · rw [raw, a.1, eval_X]
  rw [ev, he, eval₂_X]

lemma mul_sound (hz : e.Valid z) {x y : ℕ} {a b : F}
    (hx : Denotes z x a) (hy : Denotes z y b) : Denotes z (e.mul x y) (a*b) := by
  simpa only [mul, Nat.cast_zero, add_zero] using
    tern_sound hz hx hy (show Denotes z 0 ((0:ℕ):F) from ev_small z (by decide))

lemma one_sound (z : F) : Denotes z 1 1 := by
  simpa only [Nat.cast_one] using
    (show Denotes z 1 ((1:ℕ):F) from ev_small z (by decide))

lemma minus_sound (hz : e.Valid z) {x y : ℕ} {a b : F}
    (hx : Denotes z x a) (hy : Denotes z y b) : Denotes z (e.minus x y) (a-b) := by
  have hv : e.q - 1 ≤ 31 := (Nat.sub_le _ _).trans hz.high
  have he : b * ((e.q - 1 : ℕ) : F) + a = a - b := by
    rw [Nat.cast_sub hz.low, Nat.cast_one, hz.zero]
    ring
  rw [← he]
  exact tern_sound hz hy (show Denotes z (e.q - 1) ((e.q - 1 : ℕ) : F) from ev_small z hv) hx

lemma plus_sound (hz : e.Valid z) {x y : ℕ} {a b : F}
    (hx : Denotes z x a) (hy : Denotes z y b) : Denotes z (e.plus x y) (a+b) := by
  simpa only [plus, mul_one] using tern_sound hz hx (one_sound z) hy

lemma power_sound (hz : e.Valid z) {x : ℕ} {a : F}
    (hx : Denotes z x a) (l k : ℕ) : Denotes z (e.power x l k) (a^k) := by
  induction l generalizing k with
  | zero =>
    rw [power]
    split
    · subst k
      rw [pow_zero]
      exact one_sound z
    · simp only [Denotes, bad_eq, Bool.false_eq_true, false_implies]
  | succ l ih =>
    have hi := ih (k / 2)
    have hc := mul_sound hz hi hi
    rw [power]
    by_cases h : k % 2 = 0
    · have he : a^k = a^(k/2)*a^(k/2) := by
        rw [← pow_add, show k/2+k/2=k by omega]
      rw [he]
      simpa only [h, ↓reduceIte] using hc
    · have he : a^k = a^(k/2)*a^(k/2)*a := by
        rw [← pow_add, ← pow_succ, show k/2+k/2+1=k by omega]
      rw [he]
      simpa only [h, ↓reduceIte] using mul_sound hz hc hx

lemma eval_power (hz : e.Valid z) (l k : ℕ) (h : e.power B l k = B) : z^k = z := by
  have hw := power_sound hz (show Denotes z B z from fun _ => ev_B z) l k
  rw [h] at hw
  exact (hw (by decide +kernel)).symm.trans (ev_B z)

end BealMiller.Engine

namespace BealMiller

open Polynomial

lemma root (q n : ℕ) [Fact q.Prime] (hn : n ≠ 0) (P : ℕ[X])
    (hnc : (P.map (Nat.castRingHom (ZMod q))).degree ≠ 0)
    (h : ∀ (F : Type) [Field F] [CharP F q] (x : F),
      P.eval₂ (Nat.castRingHom F) x = 0 → x^(q^n) = x) :
    ∃ x : GaloisField q n, P.eval₂ (Nat.castRingHom (GaloisField q n)) x = 0 := by
  let K := GaloisField q n
  let L := AlgebraicClosure K
  let i := algebraMap K L
  let j := i.comp (algebraMap (ZMod q) K)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_eval₂_eq_zero j _ hnc
  rw [eval₂_map, show j.comp (Nat.castRingHom (ZMod q)) = Nat.castRingHom L from
    Subsingleton.elim _ _] at hx
  have hs : Splits (X ^ (q^n) - X : K[X]) := by
    have hsp := FiniteField.splits_X_pow_nat_card_sub_X (K := K) (p := q)
    rw [show Nat.card K = q ^ n from GaloisField.card q n hn] at hsp
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using hsp
  have hr : ((X ^ (q^n) - X : K[X]).map i).IsRoot x := by
    rw [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      eval_sub, eval_pow, eval_X, h L x hx, sub_self]
  have hq : 1 < q := (Fact.out : Nat.Prime q).one_lt
  obtain ⟨y,rfl⟩ := hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero (Nat.one_lt_pow hn hq)) hr
  refine ⟨y, i.injective ?_⟩
  rw [map_zero, ← eval_map, ← eval₂_at_apply, eval₂_map,
    show i.comp (Nat.castRingHom K) = Nat.castRingHom L from Subsingleton.elim _ _]
  exact hx

end BealMiller

namespace BealMiller.Engine

open Polynomial

lemma galois (e : Engine) [Fact e.q.Prime] (hn : 0 < e.n) (hsmall : e.n < 157)
    (hh : e.q ≤ 31) (hf : fits e.P = true) (hm : (e.P / B^e.n) % B = 1)
    (l : ℕ) (hp : e.power B l (e.q^e.n) = B) :
    ∃ z : GaloisField e.q e.n, e.Valid z := by
  have low : 0 < e.q := (Fact.out : Nat.Prime e.q).pos
  have hz (F : Type) [Field F] [CharP F e.q] : (e.q : F) = 0 :=
    (CharP.cast_eq_zero_iff F e.q e.q).mpr (dvd_refl _)
  have nc : ((raw e.P).map (Nat.castRingHom (ZMod e.q))).degree ≠ 0 := by
    have hc : ((raw e.P).map (Nat.castRingHom (ZMod e.q))).coeff e.n = 1 := by
      rw [coeff_map, raw, pol_coeff hsmall, hm, map_one]
    intro h
    rw [eq_C_of_degree_eq_zero h, coeff_C, ite_eq_right (Nat.ne_of_gt hn)] at hc
    exact zero_ne_one hc
  have hs (F : Type) [Field F] [CharP F e.q] (z : F)
      (h : (raw e.P).eval₂ (Nat.castRingHom F) z = 0) : z^(e.q^e.n) = z := by
    have hv : Valid e z := ⟨low, hh, hz F, hf, h⟩
    exact eval_power hv l _ hp
  obtain ⟨z,hz'⟩ := BealMiller.root e.q e.n (Nat.ne_of_gt hn) (raw e.P) nc hs
  exact ⟨z, low, hh, hz _, hf, hz'⟩

end BealMiller.Engine

namespace BealMiller.Engine

structure Val (e : Engine) where
  code : ℕ
  sem : ∀ {F : Type} [Field F], F → F
  sound : ∀ {F : Type} [Field F] {z : F}, e.Valid z → Denotes z code (sem z)

variable {e : Engine} {F : Type} [Field F] {z : F}

noncomputable def atom (e : Engine) (k : ℕ) : Val e where
  code := k
  sem := fun z => ev z k
  sound := fun _ _ => rfl

def kon (e : Engine) (k : ℕ) : Val e where
  code := if k ≤ 31 then k else bad
  sem := fun _ => k
  sound := by
    intro K _ t _
    split
    · rename_i h
      exact ev_small t h
    · simp only [Denotes, bad_eq, Bool.false_eq_true, false_implies]

def vadd (a b : Val e) : Val e where
  code := e.plus a.code b.code
  sem := fun z => a.sem z + b.sem z
  sound := fun h => plus_sound h (a.sound h) (b.sound h)

def vsub (a b : Val e) : Val e where
  code := e.minus a.code b.code
  sem := fun z => a.sem z - b.sem z
  sound := fun h => minus_sound h (a.sound h) (b.sound h)

def vmul (a b : Val e) : Val e where
  code := e.mul a.code b.code
  sem := fun z => a.sem z * b.sem z
  sound := fun h => mul_sound h (a.sound h) (b.sound h)

def vpow (a : Val e) (k : ℕ) : Val e where
  code := e.power a.code 5 k
  sem := fun z => a.sem z ^ k
  sound := fun h => power_sound h (a.sound h) 5 k

def same (a b : Val e) : Bool := fits a.code && (a.code == b.code)

lemma same_sound (hz : Valid e z) {a b : Val e} (h : same a b = true) : a.sem z = b.sem z := by
  rw [same, Bool.and_eq_true, beq_iff_eq] at h
  rw [← a.sound hz h.1, ← b.sound hz (h.2 ▸ h.1), h.2]

end BealMiller.Engine

namespace BealMiller.Engine

def Chain {F : Type} [Field F] (A B : F) (R : ℕ → F × F) (s : ℕ → F) : Prop :=
  let add := fun (X Y Z : F × F) (u : F) =>
    Z.1 = u^2 - X.1 - Y.1 ∧ Z.2 = u * (X.1 - Z.1) - X.2
  (∀ i : ℕ, 1 ≤ i → i ≤ 12 → (R i).2^2 = (R i).1^3 + A * (R i).1 + B) ∧
  (R 1).2 ≠ 0 ∧ 2 * (R 1).2 * s 1 = 3 * (R 1).1^2 + A ∧
  (∀ i : ℕ, 2 ≤ i → i ≤ 11 → (R i).1 ≠ (R 1).1 ∧
    s i * ((R i).1 - (R 1).1) = (R i).2 - (R 1).2) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ 11 → add (R i) (R 1) (R (i+1)) (s i)) ∧
  R 12 = ((R 1).1, -(R 1).2)

variable {e : Engine} {F : Type} [Field F] {z : F}

def chainTest (A B : Val e) (X Y S : ℕ → Val e) : Bool :=
  ((List.range 12).all fun j =>
    let i := j + 1
    same (vpow (Y i) 2) (vadd (vadd (vpow (X i) 3) (vmul A (X i))) B)) &&
  (same (vmul (vmul (kon e 2) (Y 1)) (S 1)) (vadd (vmul (kon e 3) (vpow (X 1) 2)) A) &&
  (((List.range 10).all fun j =>
    let i := j + 2
    same (vmul (S i) (vsub (X i) (X 1))) (vsub (Y i) (Y 1))) &&
  (((List.range 11).all fun j =>
    let i := j + 1
    same (X (i+1)) (vsub (vsub (vpow (S i) 2) (X i)) (X 1)) &&
    same (Y (i+1)) (vsub (vmul (S i) (vsub (X i) (X (i+1)))) (Y i))) &&
  (same (X 12) (X 1) && same (Y 12) (vsub (kon e 0) (Y 1))))))

lemma chain_sound (hz : Valid e z) (A B : Val e) (X Y S : ℕ → Val e)
    (h : chainTest A B X Y S = true) (hy : (Y 1).sem z ≠ 0)
    (hx : ∀ i : ℕ, 2 ≤ i → i ≤ 11 → (X i).sem z ≠ (X 1).sem z) :
    Chain (A.sem z) (B.sem z) (fun i => ((X i).sem z, (Y i).sem z))
      (fun i => (S i).sem z) := by
  simp only [chainTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hcurve, htan, hsec, hadd, h12x, h12y⟩ := h
  refine ⟨?_, hy, ?_, ?_, ?_, Prod.ext (same_sound hz h12x) ?_⟩
  · intro i hi hi'
    have h' := hcurve (i-1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h'
    exact same_sound hz h'
  · have h' := same_sound hz htan
    change ((2 : ℕ) : F) * (Y 1).sem z * (S 1).sem z =
      ((3 : ℕ) : F) * (X 1).sem z ^ 2 + A.sem z at h'
    norm_num at h'
    exact h'
  · intro i hi hi'
    have h' := hsec (i-2) (by omega)
    rw [show i - 2 + 2 = i by omega] at h'
    exact ⟨hx i hi hi', same_sound hz h'⟩
  · intro i hi hi'
    have h' := hadd (i-1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h'
    exact ⟨same_sound hz h'.1, same_sound hz h'.2⟩
  · have h' := same_sound hz h12y
    change (Y 12).sem z = ((0 : ℕ) : F) - (Y 1).sem z at h'
    rw [Nat.cast_zero, zero_sub] at h'
    exact h'

end BealMiller.Engine

namespace BealMiller
open Finset

lemma fraction {F : Type} [Field F] (R : ℕ → F × F) (s : ℕ → F) (T : F × F) :
    (T.1 - (R 1).1) * ∏ i ∈ Finset.Icc 1 11,
      (T.2 - (R i).2 - s i * (T.1 - (R i).1)) / (T.1 - (R (i+1)).1) =
    ((T.1 - (R 1).1) * ∏ i ∈ Finset.Icc 1 11,
      (T.2 - (R i).2 - s i * (T.1 - (R i).1))) /
      (∏ i ∈ Finset.Icc 1 11, (T.1 - (R (i+1)).1)) := by
  rw [Finset.prod_div_distrib, mul_div_assoc]

lemma conclude {F : Type} [Field F] (a b c d w : F)
    (h : a*b*c*d ≠ 0) (he : 0 = a*d + w*c*b) :
    a/b ≠ 0 ∧ c/d ≠ 0 ∧ -(a/b) = w*(c/d) := by
  simp only [ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  refine ⟨div_ne_zero ha hb, div_ne_zero hc hd, ?_⟩
  rw [← neg_div, ← mul_div_assoc, div_eq_div_iff hb hd, neg_mul]
  linear_combination he

lemma intersect {F : Type} [Field F] (P Q : ℕ → F × F)
    (h : (∏ i ∈ Finset.Icc 1 12, ∏ j ∈ Finset.Icc 1 12,
      ((P i).1 - (Q j).1)) ≠ 0) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 12 → (P i).1 ≠ (Q j).1 := by
  intro i j hi hi' hj hj' he
  apply h
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  apply Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj,hj'⟩)
  exact sub_eq_zero.mpr he

end BealMiller

namespace BealMiller.Engine

def vprodCode {e : Engine} (i : ℕ) (f : ℕ → Val e) : ℕ → ℕ
  | 0 => if i = 0 then (f 0).code else 1
  | j+1 => if i ≤ j+1 then e.mul (vprodCode i f j) (f (j+1)).code else 1

def vprod {e : Engine} (i j : ℕ) (f : ℕ → Val e) : Val e where
  code := vprodCode i f j
  sem := fun {_} [_] z => ∏ n ∈ Finset.Icc i j, (f n).sem z
  sound := by
    intro F inst z hz
    induction j with
    | zero =>
      by_cases hi : i = 0
      · subst i
        rw [vprodCode, ite_eq_left rfl, Finset.Icc_self, Finset.prod_singleton]
        exact (f 0).sound hz
      · rw [vprodCode, ite_eq_right hi, Finset.Icc_eq_empty_of_lt (show 0 < i by omega),
          Finset.prod_empty]
        exact one_sound z
    | succ j ih =>
      by_cases hi : i ≤ j+1
      · rw [vprodCode, ite_eq_left hi, Finset.prod_Icc_succ_top hi]
        exact mul_sound hz ih ((f (j+1)).sound hz)
      · rw [vprodCode, ite_eq_right hi, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hi),
          Finset.prod_empty]
        exact one_sound z

end BealMiller.Engine

namespace BealMiller.Engine

open Finset

lemma denominators {F : Type} [Field F] (w A B : F) (X Y U V : ℕ → F) (a b c d I : F)
    (h : (w-1)*(4*A^3+27*B^2)*Y 1*V 1*
      (∏ i ∈ Icc (2:ℕ) 11, (X i - X 1))*(∏ i ∈ Icc (2:ℕ) 11, (U i - U 1))*
      (∏ i ∈ Icc (1:ℕ) 12, ∏ j ∈ Icc (1:ℕ) 12, (X i-U j))*(a*b*c*d)*I=1) :
    w ≠ 1 ∧ 4*A^3+27*B^2 ≠ 0 ∧ Y 1 ≠ 0 ∧ V 1 ≠ 0 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ 11 → X i ≠ X 1) ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ 11 → U i ≠ U 1) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 12 → X i ≠ U j) ∧ a*b*c*d ≠ 0 := by
  obtain ⟨h₈,_⟩ := mul_ne_zero_iff.mp (ne_zero_of_eq_one h)
  obtain ⟨h₇,hm⟩ := mul_ne_zero_iff.mp h₈
  obtain ⟨h₆,hmix⟩ := mul_ne_zero_iff.mp h₇
  obtain ⟨h₅,hu⟩ := mul_ne_zero_iff.mp h₆
  obtain ⟨h₄,hx⟩ := mul_ne_zero_iff.mp h₅
  obtain ⟨h₃,hv⟩ := mul_ne_zero_iff.mp h₄
  obtain ⟨h₂,hy⟩ := mul_ne_zero_iff.mp h₃
  obtain ⟨hw,hdisc⟩ := mul_ne_zero_iff.mp h₂
  refine ⟨sub_ne_zero.mp hw,hdisc,hy,hv,?_,?_,?_,hm⟩
  · intro i hi hi'
    exact sub_ne_zero.mp (prod_ne_zero_iff.mp hx i (mem_Icc.mpr ⟨hi,hi'⟩))
  · intro i hi hi'
    exact sub_ne_zero.mp (prod_ne_zero_iff.mp hu i (mem_Icc.mpr ⟨hi,hi'⟩))
  · intro i j hi hi' hj hj'
    have hrow := prod_ne_zero_iff.mp hmix i (mem_Icc.mpr ⟨hi,hi'⟩)
    exact sub_ne_zero.mp (prod_ne_zero_iff.mp hrow j (mem_Icc.mpr ⟨hj,hj'⟩))

end BealMiller.Engine

namespace BealMiller.Engine

variable {e : Engine} {F : Type} [Field F] {z : F}

def input (e : Engine) (r : ℕ → ℕ) (j i : ℕ) : Val e := atom e (r (j+i))

def num (X Y S : ℕ → Val e) (u v : Val e) : Val e :=
  vmul (vsub u (X 1)) (vprod 1 11 fun i =>
    vsub (vsub v (Y i)) (vmul (S i) (vsub u (X i))))

def den (X : ℕ → Val e) (u : Val e) : Val e :=
  vprod 1 11 fun i => vsub u (X (i+1))

def total (w A B : Val e) (X Y U V : ℕ → Val e) (a b c d I : Val e) : Val e :=
  let discr := vadd (vmul (kon e 4) (vpow A 3)) (vmul (kon e 27) (vpow B 2))
  let h := vmul (vmul (vmul (vsub w (kon e 1)) discr) (Y 1)) (V 1)
  let hx := vprod 2 11 fun i => vsub (X i) (X 1)
  let hu := vprod 2 11 fun i => vsub (U i) (U 1)
  let hxu := vprod 1 12 fun i => vprod 1 12 fun j => vsub (X i) (U j)
  let h' := vmul (vmul (vmul h hx) hu) hxu
  vmul (vmul h' (vmul (vmul (vmul a b) c) d)) I

def check (k m : ℕ) (w A B : Val e) (X Y U V S T : ℕ → Val e) (t I : Val e) : Bool :=
  let a := num X Y S (U 1) (V 1)
  let b := den X (U 1)
  let c := num U V T (X 1) (Y 1)
  let d := den U (X 1)
  let fx := vpow (U 1) e.q
  let fy := vpow (V 1) e.q
  chainTest A B X Y S &&
  (chainTest A B U V T &&
  (same (total w A B X Y U V a b c d I) (kon e 1) &&
  (same (vpow (X 1) e.q) (X k) &&
  (same (vpow (Y 1) e.q) (Y k) &&
  (same (vmul t (vsub (X 1) (U k))) (vsub (Y 1) (V k)) &&
  (same fx (vsub (vsub (vpow t 2) (X 1)) (U k)) &&
  (same fy (vsub (vmul t (vsub (X 1) fx)) (Y 1)) &&
  (same (vpow w 13) (kon e 1) &&
   same (kon e 0) (vadd (vmul a d) (vmul (vmul (vpow w m) c) b))))))))))

def test (e : Engine) (k m : ℕ) (w A B : Val e) (r : ℕ → ℕ) : Bool :=
  check k m w A B (input e r 2) (input e r 14) (input e r 26) (input e r 38)
    (input e r 50) (input e r 61) (atom e (r 1)) (atom e (r 2))

def Row (q k : ℕ) (A B w : F) : Prop :=
  let φ := fun X : F × F => (X.1^q, X.2^q)
  let add := fun (X Y Z : F × F) (s : F) =>
    Z.1 = s^2 - X.1 - Y.1 ∧ Z.2 = s * (X.1 - Z.1) - X.2
  let miller := fun (R : ℕ → F × F) (s : ℕ → F) (T : F × F) =>
    (T.1 - (R 1).1) * ∏ i ∈ Finset.Icc 1 11,
      (T.2 - (R i).2 - s i * (T.1 - (R i).1)) / (T.1 - (R (i+1)).1)
  4*A^3 + 27*B^2 ≠ 0 ∧
    ∃ (P Q : ℕ → F × F) (s t : ℕ → F) (u : F),
      Chain A B P s ∧ Chain A B Q t ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 12 → (P i).1 ≠ (Q j).1) ∧
      φ (P 1) = P k ∧
      u * ((P 1).1 - (Q k).1) = (P 1).2 - (Q k).2 ∧
      add (P 1) (Q k) (φ (Q 1)) u ∧
      miller P s (Q 1) ≠ 0 ∧ miller Q t (P 1) ≠ 0 ∧
      -(miller P s (Q 1)) = w * miller Q t (P 1)

lemma check_sound (hz : Valid e z) {k m : ℕ} {w A B : Val e}
    {X Y U V S T : ℕ → Val e} {t I : Val e}
    (h : check k m w A B X Y U V S T t I = true) :
    w.sem z ≠ 1 ∧ w.sem z ^ 13 = 1 ∧ Row e.q k (A.sem z) (B.sem z) (w.sem z ^ m) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hP, hQ, hn, hx, hy, hr, hf, hg, ho, hw⟩ := h
  let a := num X Y S (U 1) (V 1)
  let b := den X (U 1)
  let c := num U V T (X 1) (Y 1)
  let d := den U (X 1)
  let X' := fun i => (X i).sem z
  let Y' := fun i => (Y i).sem z
  let U' := fun i => (U i).sem z
  let V' := fun i => (V i).sem z
  have hI := same_sound hz hn
  change (w.sem z - ((1 : ℕ) : F)) *
    (((4 : ℕ) : F) * (A.sem z)^3 + ((27 : ℕ) : F) * (B.sem z)^2) *
    Y' 1 * V' 1 * (∏ i ∈ Finset.Icc 2 11, (X' i - X' 1)) *
    (∏ i ∈ Finset.Icc 2 11, (U' i - U' 1)) *
    (∏ i ∈ Finset.Icc 1 12, ∏ j ∈ Finset.Icc 1 12, (X' i - U' j)) *
    (a.sem z * b.sem z * c.sem z * d.sem z) * I.sem z = ((1 : ℕ) : F) at hI
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hI
  obtain ⟨hne, hd, hY, hV, hX, hU, hsep, hprod⟩ :=
    denominators (w.sem z) (A.sem z) (B.sem z) X' Y' U' V'
      (a.sem z) (b.sem z) (c.sem z) (d.sem z) (I.sem z) hI
  refine ⟨hne, ?_, hd, (fun i => (X' i, Y' i)), (fun i => (U' i, V' i)),
    (fun i => (S i).sem z), (fun i => (T i).sem z), t.sem z,
    chain_sound hz A B X Y S hP hY hX, chain_sound hz A B U V T hQ hV hU, hsep,
    Prod.ext (same_sound hz hx) (same_sound hz hy), same_sound hz hr,
    ⟨same_sound hz hf, same_sound hz hg⟩, ?_⟩
  · have hh := same_sound hz ho
    change w.sem z ^ 13 = ((1 : ℕ) : F) at hh
    rw [Nat.cast_one] at hh
    exact hh
  · have hh := same_sound hz hw
    change ((0 : ℕ) : F) = a.sem z*d.sem z + w.sem z^m*c.sem z*b.sem z at hh
    rw [Nat.cast_zero] at hh
    have hm (r s : F) (hr : r = a.sem z / b.sem z) (hs : s = c.sem z / d.sem z) :
        r ≠ 0 ∧ s ≠ 0 ∧ -r = w.sem z ^ m * s := by
      rw [hr, hs]
      exact conclude (a.sem z) (b.sem z) (c.sem z) (d.sem z) (w.sem z ^ m) hprod hh
    exact hm _ _
      (fraction (fun i => (X' i, Y' i)) (fun i => (S i).sem z) (U' 1, V' 1))
      (fraction (fun i => (U' i, V' i)) (fun i => (T i).sem z) (X' 1, Y' 1))

lemma test_sound (hz : Valid e z) {k m : ℕ} {w A B : Val e} {r : ℕ → ℕ}
    (h : e.test k m w A B r = true) :
    w.sem z ≠ 1 ∧ w.sem z ^ 13 = 1 ∧ Row e.q k (A.sem z) (B.sem z) (w.sem z ^ m) :=
  check_sound hz (X := input e r 2) (Y := input e r 14) (U := input e r 26)
    (V := input e r 38) (S := input e r 50) (T := input e r 61) (t := atom e (r 1))
    (I := atom e (r 2)) h

end BealMiller.Engine

def beal17 : BealMiller.Engine := ⟨17,156,
  0x10000000000000100000000000001000000000000000000000000000a00000000000000000000000000000000000000000f0000000000000a000000000000030000000000000e0000000000000d00000000000001000000000000050000000000000f0000000000000b0000000000000b0000000000000300000000000010000000000000090000000000000300000000000000000000000000000000000000000d00000000000001000000000000040000000000000d000000000000050000000000000d0000000000000200000000000008000000000000070000000000000d000000000000020000000000000000000000000001000000000000020000000000000f00000000000001000000000000020000000000000f000000000000090000000000000a000000000000070000000000000f000000000000080000000000000e000000000000060000000000000800000000000007000000000000000000000000000d0000000000000a000000000000030000000000000900000000000004000000000000050000000000000d0000000000000e0000000000000e000000000000010000000000000000000000000005000000000000080000000000000e0000000000000700000000000006000000000000050000000000000f0000000000000a0000000000000e00000000000003000000000000020000000000000f0000000000000800000000000005000000000000060000000000000200000000000003000000000000080000000000000f00000000000002000000000000030000000000000d0000000000000100000000000000000000000000070000000000000f0000000000000a000000000000010000000000000d00000000000001000000000000080000000000000a0000000000000f0000000000000a00000000000005000000000000090000000000000c0000000000000500000000000008000000000000100000000000000500000000000002000000000000060000000000000100000000000003000000000000050000000000000c0000000000001000000000000002000000000000050000000000000b000000000000090000000000000d000000000000040000000000000a0000000000000a0000000000000b000000000000080000000000000d000000000000020000000000000b00000000000003000000000000010000000000000a0000000000000a000000000000010000000000000d00000000000002000000000000040000000000000100000000000007000000000000030000000000000a0000000000000c000000000000070000000000000c0000000000000500000000000003000000000000070000000000000600000000000006000000000000060000000000000b00000000000010000000000000020000000000000d00000000000008000000000000060000000000000c0000000000000c00000000000003000000000000000000000000000a0000000000000600000000000003,
  0x10000000000001000000000000000000000000000010000000000000600000000000003000000000000080000000000000f0000000000000700000000000006000000000000000000000000000000000000000004000000000000050000000000000c0000000000000c0000000000000b000000000000020000000000000e000000000000030000000000000b000000000000030000000000000a000000000000090000000000000a0000000000001000000000000002000000000000040000000000000c000000000000070000000000000e0000000000000f000000000000080000000000000000000000000009000000000000040000000000000300000000000008000000000000090000000000000a0000000000000100000000000007000000000000060000000000000d000000000000100000000000000b0000000000000d00000000000004000000000000090000000000000d00000000000005000000000000050000000000000f00000000000010000000000000020000000000000d0000000000000500000000000007000000000000020000000000000c00000000000008000000000000050000000000000f0000000000000b0000000000000a000000000000090000000000000e00000000000005000000000000090000000000000a0000000000000c0000000000001000000000000000000000000000000000000000000e0000000000000a00000000000006000000000000050000000000000c0000000000000000000000000010000000000000060000000000000d0000000000000a000000000000060000000000000e00000000000009000000000000020000000000000c0000000000000d0000000000000600000000000010000000000000020000000000000e0000000000000a00000000000003000000000000040000000000000a000000000000030000000000000f0000000000000e0000000000000500000000000005000000000000020000000000000a000000000000030000000000000000000000000001000000000000010000000000000f000000000000060000000000000e0000000000000c0000000000000e0000000000000a0000000000000400000000000005000000000000070000000000000600000000000003000000000000050000000000000f00000000000000000000000000060000000000000f000000000000020000000000000a000000000000070000000000000c00000000000001000000000000040000000000000e00000000000001000000000000090000000000000d0000000000000700000000000009000000000000010000000000000000000000000007000000000000000000000000000a00000000000008000000000000070000000000000800000000000000000000000000080000000000000700000000000010000000000000020000000000000f0000000000000a000000000000020000000000000200000000000006000000000000000000000000000e⟩

def beal29 : BealMiller.Engine := ⟨29,39,
  0x10000000000001000000000000018000000000000030000000000001300000000000011000000000000170000000000001200000000000010000000000000050000000000001200000000000016000000000000070000000000000300000000000005000000000000040000000000001700000000000010000000000000010000000000000d000000000000020000000000000700000000000003000000000000160000000000001800000000000011000000000000180000000000000f0000000000000d000000000000050000000000000f000000000000160000000000001c00000000000002000000000000050000000000000c000000000000020000000000000c000000000000050000000000000b,
  0x10000000000000d0000000000000000000000000004000000000000170000000000001a00000000000017000000000000190000000000000d000000000000150000000000000500000000000015000000000000020000000000000e00000000000001000000000000100000000000000700000000000014000000000000130000000000000a00000000000019000000000000020000000000001a00000000000006000000000000050000000000001c000000000000080000000000000e0000000000001800000000000011000000000000070000000000000d000000000000000000000000000100000000000015000000000000180000000000000c000000000000140000000000001c0000000000001c⟩

set_option maxHeartbeats 8000000 in
lemma BealMiller.frob17 :
    beal17.power BealMiller.B 640 (17^156) = BealMiller.B := by
  decide +kernel

set_option maxHeartbeats 8000000 in
lemma BealMiller.frob29 :
    beal29.power BealMiller.B 190 (29^39) = BealMiller.B := by
  decide +kernel

namespace BealMiller.Engine

private def spreadStep (h x : ℕ) : ℕ :=
  let v := ((1 <<< (56*256) : ℕ) - 1) / ((1 <<< (56*h) : ℕ) - 1)
  (x ||| (x <<< (51*h))) &&& (v * ((1 <<< (5*h) : ℕ) - 1))

def spread (x : ℕ) : ℕ :=
  let a := spreadStep 128 x
  let b := spreadStep 64 a
  let c := spreadStep 32 b
  let d := spreadStep 16 c
  let e := spreadStep 8 d
  let f := spreadStep 4 e
  let g := spreadStep 2 f
  spreadStep 1 g

def row1 (i : ℕ) : ℕ := spread (match i with
  | 0 => 0x282e5912d1042e7a8ca52d70124a5489eb120ed8288b401c21b56b100a73350f68c06519227b10d408a0121224a58f209cd03c463402701c02415a91c0e06004421590494ea1858d2042104125624e48199008c665944062da1699e9600f02158c
  | 1 => 0x715901c0ea11989491ef51d2b7c1cf04141015ab03c411400259c30284af131880c20e48cd0835ed3a88a1a06f3380d3044c14080304476950164168325a413140484ee728cc18d0a231e32c0e83208458caa2048f32c037986a1082a518e0240ec
  | 2 => 0x8314282d4219d65021e9105ac78dce7052323dee11def7146c3310d7188811c4b5c06f135c883c84684a04404b2b9e67052b321ee69900319c6541ca439c6310214214e2818d5804930c4979d25834a000d0950c0b31ca6414025192b4206c01584
  | 3 => 0x4a0e3338ea380af6b58429dce330e831da5508ee2c102194410a0e17a06f5302033c10608ef39930419cc3140b08167501a45058d5b8ae509e97b145090033b04b29d70104ac6992153db0619a65084e52c291bd4e38c6b21147425e250df04a88d
  | 4 => 0x7214f581263a18b2bded4060052062788ce204ce000ac800c6334b04388c828041358b018ce6b9876352d32d4220050685c672043010ea00ca8700a02284b3246b7140d289f0131a044040410d00954563183209cc80ceb0020b2384f835a042dcf
  | 5 => 0x615e00b0ce611c32a1097c1ca7860c200e75a0e633c0158ca57c1a5328d00a94c7ad2302204114800048c819ef2382132806424c37914608c2d829e82042a710902844523950299b0025202b98e4b08a1400b62441595864216c0992b49ca351c8f
  | 6 => 0x625620080a5056d840698400732d060ac07695ea1a02a71584095c07984a10047705403bd0a2088f504a972ca62094e40608341481a050609ec6be0f2818a705494812d7c16e2ae0943d0d8316d39c8c6994e2a9702216b3c02440d2c7a0ef1acc1
  | 7 => 0x59dc779d867b5a772c0b5206881cd028d4622885695aa4c1c3509230a0b00a6064bc6e099875950751c2c015842381081c2728d2e1240928109505e449866824863a5631b0e102146798ab71dc548dc9699c922de913565191ac1c1413858f51c02
  | 8 => 0x539670c005021a2795a570c8c7b1671adec4a18239cf07958f09c69315d0228a52b40773841709c65982a4b52d0114e7bce34398a1b14d31ce0034e25b60b5c16f5b021298694a0e251dcb6a18e79401081c531210588e76080550cca58a02594c0
  | 9 => 0x539670c005021a2795a570c8c7b1671adec4a18239cf07958f09c69315d0228a52b40773841709c65982a4b52d0114e7bce34398a1b14d31ce0034e25b60b5c16f5b021298694a0e251dcb6a18e79401081c531210588e76080550cca58a02594c0
  | 10 => 0x59dc779d867b5a772c0b5206881cd028d4622885695aa4c1c3509230a0b00a6064bc6e099875950751c2c015842381081c2728d2e1240928109505e449866824863a5631b0e102146798ab71dc548dc9699c922de913565191ac1c1413858f51c02
  | 11 => 0x625620080a5056d840698400732d060ac07695ea1a02a71584095c07984a10047705403bd0a2088f504a972ca62094e40608341481a050609ec6be0f2818a705494812d7c16e2ae0943d0d8316d39c8c6994e2a9702216b3c02440d2c7a0ef1acc1
  | 12 => 0x615e00b0ce611c32a1097c1ca7860c200e75a0e633c0158ca57c1a5328d00a94c7ad2302204114800048c819ef2382132806424c37914608c2d829e82042a710902844523950299b0025202b98e4b08a1400b62441595864216c0992b49ca351c8f
  | 13 => 0x7214f581263a18b2bded4060052062788ce204ce000ac800c6334b04388c828041358b018ce6b9876352d32d4220050685c672043010ea00ca8700a02284b3246b7140d289f0131a044040410d00954563183209cc80ceb0020b2384f835a042dcf
  | 14 => 0x4a0e3338ea380af6b58429dce330e831da5508ee2c102194410a0e17a06f5302033c10608ef39930419cc3140b08167501a45058d5b8ae509e97b145090033b04b29d70104ac6992153db0619a65084e52c291bd4e38c6b21147425e250df04a88d
  | 15 => 0x739e6395503016d73dea028c64a18e781836298031c26691c24b92c21cad721cc02448210c70090021de5620704006f7acaa5c0467152d6b9883ade9625495bc44401a068da52b10a314c73a80d72c70185015900f0b1e9140a28382622c90429ed
  | 16 => 0x72a0a0382c58d30324e309488088a4034e18048d7880d7086639d2a0280959967585a4695ad598a08086d805a03212c63d6b2aa047ac8c3c14a235ab6a8443b2013a8ec0ac8539d0d2c1640ac4c591cb641cd600e849ccc20c283943080c8a7096f
  | 17 => 0x18d6179d8e428c83902d391ae2148658cce0c1af2a9a7418e02092461008225c04042249dae81cc47080c7a1a3131e71a9a3499a61102a2a4c53b4e383d4f1c1a36b96540d08141d009d8f53a04739022b9e02a4221100f7980b3b990020ed50922
  | 18 => 0x4a9016806a231a579c68118857114b2b1027b14058d506054f3358d49d4c82dca8354e480c2738e35b82a5b4893088d608ee4a5ac7b92b290813bd6249da46020b70de90b544084b059ce982dad0394203c8e1a970680e41a8602bc6d494e27b9ca
  | 19 => 0x2188772d6b131e5135aa2b50209143499212acab7080b4b0016850d68dc74b848700a7038a91116122e1029e0261da70008e60c64194a86842a42ce378d6539d0b485274c08401c463996109d6d5950a131895b9243392c800c6088260382b6c1eb
  | 20 => 0x18d021cb039880106030082e7b00f4ada01b4486ada9524e83a9842c17041da30388c3188d79d451044f09d800b8a880982601c6628c2581ae7846b5ba087194e58c274a507225043158c531a40290f805c00ad0b1358c0b54d5bd025b0435b86f
  | 21 => 0x2d616a98152da07c02e03e031140241880711e9218883a14951cad604c14a88e00da55ada4128ec7c1e2828a080d890bcaf2806b29d6f30083141c630c291ace333a0a4212a6a12d5b0a53948d01d220c06081926790a5810e43092f315ee30dc2
  | 22 => 0x6adaa198c67944c790876112f834ee42d10619861bc0641410241242386a40de91818a00d887b4d0698216282f2a88a001a32b9cd73189242074994e138cc529264410a405ad029eb52cd0828c433127794a830d0d58d050816b83e0b00e0620446
  | 23 => 0x41d30201c76948c129c97adac1b4e66152f114e0338e12c0e2590a4428e509867090e34016f18d4e30e07311a85bda42bd434208510d06635b0508cf4288d280261b848810ed84181329480988400cef009a371cc12014d71dc0609c44314f10c67
  | 24 => 0x738d0128a349d6953604534836b1ab339638048261c8a4ad406bd0d2b4096a0604c20f428830a96d1bc051248e7944a71c8e42c8b7b6076216c5114e088e27048e20ccc4b92978461828a238c2d18d2f60c406220f7b40212c0650ca1025443bd0f
  | 25 => 0x19c2700e05339015a14e831a983d8d011500c1a413c041bdcb5290701c0832cca3408d2308432d800bdc40c0805a505288c661c2d119a5504e76908621ded5143051d45819ac52924604cd819e5334662846428149429656ba09532010b9a71bcc2
  | 26 => 0x18c4b530e1580c41884701d6b424a3100ae29ca05aa0b2346f40d056a9841a465021e96b56a03d206a84c2a5c1481c211987305eb1b10420ca9518482a0e8309ed480802388c615275b16a51c04199c17413033402814487858f08e0b699a149c44
  | 27 => 0x500eb024cb30d4d63ccd338271806518a0d410830096541cad4820e83cef1196e7904a385ef18d447998e1ac904044f58d4d488013a1820a56a2202b7420f18c0c53ca7820426a8701a9a282c6d18d8c7980910c2958470004217812e10cca485e3
  | 28 => 0x2a4cd6a08a0096322c0a3b54c8284078590835835b90f7bd8772c6810cae1a04e2910b6b201590c51ad8e83c6d604c86944d30dce2bd0f2392e7a2067bdaa31d4642d6f4406e019a66a40e088cd2390e2a54512822534a2312095354f7282643842
  | 29 => 0x52524680e3615a571c8640063235501910123121310d05b049008e8218443bc0443c687982d2bc6e118a013da71a50118089088c73bca87420f3a0c943d0e215502116a1319040d8e0b80782cd06a805684441b92222825425d0594e500cf032c8f
  | 30 => 0x6290f43cb000560199e07b18619cc27a006518a7799c5581500a48f705e3735a75850c3218a010c06bd0c1b58c114e40bc2318dac0aceb33c2d5942f5ac0103ce4035c01ad6a23dc3834a67c181285043146f0352780967129eb394e71954828c88
  | 31 => 0x40d2b1a46983c4f142033888f621a60c0412108621c242b5eb780251b4cf3a5085b8ad22465199a3728a759849625d073ca6531ea818247a90f12d50311272b14e4198980ce2310801282b7b0c37316919462038874b445600c4608c75188d6b007
  | 32 => 0x81da66104d524f01800a1bc6c2802f385e862c6562d4f838281bc6d7b1c362d044ad50439a3805a751cf03390462d8c52607315484358a5b8a0684e2500ac214e8185653160c238ed8086d631e971cc01a083425a0425472352230da18214e63d46
  | 33 => 0x81da66104d524f01800a1bc6c2802f385e862c6562d4f838281bc6d7b1c362d044ad50439a3805a751cf03390462d8c52607315484358a5b8a0684e2500ac214e8185653160c238ed8086d631e971cc01a083425a0425472352230da18214e63d46
  | 34 => 0x40d2b1a46983c4f142033888f621a60c0412108621c242b5eb780251b4cf3a5085b8ad22465199a3728a759849625d073ca6531ea818247a90f12d50311272b14e4198980ce2310801282b7b0c37316919462038874b445600c4608c75188d6b007
  | 35 => 0x6290f43cb000560199e07b18619cc27a006518a7799c5581500a48f705e3735a75850c3218a010c06bd0c1b58c114e40bc2318dac0aceb33c2d5942f5ac0103ce4035c01ad6a23dc3834a67c181285043146f0352780967129eb394e71954828c88
  | 36 => 0x52524680e3615a571c8640063235501910123121310d05b049008e8218443bc0443c687982d2bc6e118a013da71a50118089088c73bca87420f3a0c943d0e215502116a1319040d8e0b80782cd06a805684441b92222825425d0594e500cf032c8f
  | 37 => 0x2a4cd6a08a0096322c0a3b54c8284078590835835b90f7bd8772c6810cae1a04e2910b6b201590c51ad8e83c6d604c86944d30dce2bd0f2392e7a2067bdaa31d4642d6f4406e019a66a40e088cd2390e2a54512822534a2312095354f7282643842
  | 38 => 0x500eb024cb30d4d63ccd338271806518a0d410830096541cad4820e83cef1196e7904a385ef18d447998e1ac904044f58d4d488013a1820a56a2202b7420f18c0c53ca7820426a8701a9a282c6d18d8c7980910c2958470004217812e10cca485e3
  | 39 => 0x210a8339ad30e0e48d056a581728a75388721cc76018e5008804028230af19205741a8240b069c24709631356f7c1a26858d230ee5a0096a94e20d50410615306610de861e0e630ef604cf61d8311c4b53d8b2844830504288ec639e4111a52a986
  | 40 => 0x83d4108dc15b4e70916811880734430a5ae4300629cb070868825c74358662a03721237be06720ea73cc91a9a92246552cea0b8ac8388e591d070ce54b56019600211a232da90358011020504442910f32dd043c203806c2ad8029c8482c4529db0
  | 41 => 0x59201284e34a05048d0f21482485a36152d498e17ac4b521c9309c46386b6b5206888b2b14e711c94b988241a859c411846d3b909429a74288b531c25256a3c0f04ad69400af594af301cf6392c34040781c12380f4b9880aca849ce31bd69720c9
  | 42 => 0x2a5222010608d61581697b9aa73162082041b94403d8e405004a8623896e098a7318213b0c443c882a884118a04ad441142f204ce4a88b33082694818252f81ccc5186500d635ad220894511901791aa788c1111300c0e049c6b6b06a60a0f5a00f
  | 43 => 0x639e7530c76188b0304a4920e50a100200a014010ae061bd816a5031b9e8540eb4adef235c6291e53bdb0604228252b2ad643352f1c201591804958584008431064a1a0340a6701ac640a819d850804a238022b18b592025940d5240c70a033a581
  | 44 => 0x31d4330d2803e0d688c802cea60d2b69d84221837181042da20a6096050910d2e535ac7a98601d082148159d2f124ea4b407589e653ca91c1eb2982c13da829127111ce7b4c120430129e4830660b50b2302612a016248c2b9ee5244800e0b11069
  | 45 => 0x5a8ee5b9090082423d69019472b906228ad6a4ae1ac014988f820282c1287b9033908511cab029296b1b0329027a1474100a33c4b389887044662e05788896350a7b463111706c20179c4d095cb811266960b79c302a1a560c433a1e9038267b5c8
  | 46 => 0x28c4a3956a2ada6015e7434233bc2102407030108182b708b02212e70c4938546418426906b6344c508812c20f0a106618cd5910270430334a0430ac084094952b424805858b1808528589728ac801e768c0f614a63342f330043a0051bc2e520b0
  | 47 => 0x6210f6812b838d0300c810c87194cf8002d70ced008a34c12041dcf53cc382d8a5ae105156d489a961dad7ad80418ed7b2026c16341da6595af231b00a1020a9653adcc038ce3190f83cec7ad301348713d707b50180540429c6215c72bc2232402
  | 48 => 0x334306414e425e1439226b1af4408e2b10442d50119e63a4685bc6d28dc62110023da6614e31b46840ca968489329f0741c450d2849c8a49da63946f3a0c750541418c848182331825806228d05585e01007068c0240ca9819894294e708c81a568
  | 49 => 0x88f0838703114a834c97ada0191ee820834940b629811bdc90a06a490ab29c2e1a50e1082b1a5471896871c886a1cc3994780d8508da3334611b94c410c0730206b48f59888010a07b6003c1ed635225986148a00501c5618a0629ad099ec62881
  | 50 => 0x6b58958c845b8234392c220b019d8a38daa6a96a280a3381a900609695827342c184896858122a0d1bcce790c21048f240a4695433240821ce36b8e14b5d0395cb7b8492a823295422c1622a8ae7a9e6388a6641e95c12d63d4528c4d7b48c61cab
  | 51 => 0x7b9425304468181389c160087428864a44e724c2218863b5d0240ae7a507839a77ad908092b024c651d4f435c4039e78218b5b8ab0396f4b8a41284a7406e241461054d790a31280a285a1299f020c2f5002c7b870699ec5bd0e60ccd2a1c4615e2
  | 52 => 0x49d0608d506b60b53c896010083dae81ce034028728a70901018e050a0c9400844ad0310e0518d0782e0e524292092c600012a46f735c77a46b198a60a8ea3992952c2f4ad0f6b80f69c0339d221c1ea224e3388103bc43298e82c1284210d3ac86
  | 53 => 0x208b01bde64c12f6256782ca108c80431e90b9ec5b6086b0e65a44f292015b12a13608181aa5960310c0b51c8e1bc893bce271c6f12d2e13c45589413842e5b82a5910a2396d3ad8b834c439c647b448620451a12350544029e53350732d865b1eb
  | 54 => 0xa9ae5a16f2a58d290ad82941720244a4cf124856206133d6b82927480a6105662004a710e672d2661c257b14383d457a4646402c600ea01062611290a4ee7955068c306b8cc0acc700c4c58a0c52c8a6a42f11143681cb7ae071b5805144323c8e
  | 55 => 0x1042a1c20c5b8890a184741675a5212adce639077c145781a03a00d2802d4a1e139e1048ded128a7329000b1801a146408c7088844a5063898c435cd63dc73ade3319c58360929a0b1a5ab5844e311017b5216c20471404219cd415a01bda070964
  | 56 => 0xa4a601da2798004b9c5010804ad4b32125119647ac2420584294c6501073250f5a0e8430677214f02406704817a9c2540061358a0154d114a1100653a1856c0e8208ed615668380979c842184a704472a5a9495eb035642888539e00081cd4b110
  | 57 => 0x1042a1c20c5b8890a184741675a5212adce639077c145781a03a00d2802d4a1e139e1048ded128a7329000b1801a146408c7088844a5063898c435cd63dc73ade3319c58360929a0b1a5ab5844e311017b5216c20471404219cd415a01bda070964
  | 58 => 0xa9ae5a16f2a58d290ad82941720244a4cf124856206133d6b82927480a6105662004a710e672d2661c257b14383d457a4646402c600ea01062611290a4ee7955068c306b8cc0acc700c4c58a0c52c8a6a42f11143681cb7ae071b5805144323c8e
  | 59 => 0x208b01bde64c12f6256782ca108c80431e90b9ec5b6086b0e65a44f292015b12a13608181aa5960310c0b51c8e1bc893bce271c6f12d2e13c45589413842e5b82a5910a2396d3ad8b834c439c647b448620451a12350544029e53350732d865b1eb
  | 60 => 0x49d0608d506b60b53c896010083dae81ce034028728a70901018e050a0c9400844ad0310e0518d0782e0e524292092c600012a46f735c77a46b198a60a8ea3992952c2f4ad0f6b80f69c0339d221c1ea224e3388103bc43298e82c1284210d3ac86
  | 61 => 0x7b9425304468181389c160087428864a44e724c2218863b5d0240ae7a507839a77ad908092b024c651d4f435c4039e78218b5b8ab0396f4b8a41284a7406e241461054d790a31280a285a1299f020c2f5002c7b870699ec5bd0e60ccd2a1c4615e2
  | 62 => 0xaccc530c1080a731910020aa119242a5e481ccc82c265b54f6112233048321ee7c2042282c389a86a1aa2a02101caf7400c11544095e819c2a40dad231e43808051c0c629a6484695842b3a08d40ccf38d4b72d484a0634382153c027ace43940e
  | 63 => 0x6a023822031250c284e9841807a8464288f5a9ec2a5303944d489c6515013b90543d7021da73888f400a020c27611041c0e833d801340b7a0cf11c095086c6bc28335621ac8502106020ea508a950c07280e37244b7a1453304b41dce819eb7a409
  | 64 => 0x58cef5c1e8319468146c10e07715ae321602b849300ad70569089a30ad860340612002804ef7a5ab6a86f1346b724ef20dab318445c16c6016373144515eb00dcf12d28480a3724841b4b060946800902006b80c63735e7701c13380e490e430043
  | 65 => 0x13d03281c0788cd514d04308d8120f4146c30d465320d08d27734275904c394243b9ac5bde42958d63420521b069da128dcc73c432a0a479d02498691248121c4b19165104e52aa082c20c2a5c720481429c3510cf710c0009c6495ac43a063180f
  | 66 => 0x2b862198842280a61d4129d8e41c4b7ad40211e23b14b640275a4c242c886142761463580a6518c62304d12a0911c4d82de87a56a2bd450b40770dc640c6f229055b8ab3982f425012b8aa3842e341653352972d240c00509140434498110409ccd
  | 67 => 0x434c65318d3b807030cd104e46b1045814632983435078052628c8659c255b922288ec2a9cb50500480504a54a830a729c055960f2a12333dab70609124435ada95388612e0103de50a0226a002115ac801657a08f7296531d44509c3628ed1042c
  | 68 => 0x2b862198842280a61d4129d8e41c4b7ad40211e23b14b640275a4c242c886142761463580a6518c62304d12a0911c4d82de87a56a2bd450b40770dc640c6f229055b8ab3982f425012b8aa3842e341653352972d240c00509140434498110409ccd
  | 69 => 0x13d03281c0788cd514d04308d8120f4146c30d465320d08d27734275904c394243b9ac5bde42958d63420521b069da128dcc73c432a0a479d02498691248121c4b19165104e52aa082c20c2a5c720481429c3510cf710c0009c6495ac43a063180f
  | 70 => 0x58cef5c1e8319468146c10e07715ae321602b849300ad70569089a30ad860340612002804ef7a5ab6a86f1346b724ef20dab318445c16c6016373144515eb00dcf12d28480a3724841b4b060946800902006b80c63735e7701c13380e490e430043
  | 71 => 0x6a023822031250c284e9841807a8464288f5a9ec2a5303944d489c6515013b90543d7021da73888f400a020c27611041c0e833d801340b7a0cf11c095086c6bc28335621ac8502106020ea508a950c07280e37244b7a1453304b41dce819eb7a409
  | 72 => 0xaccc530c1080a731910020aa119242a5e481ccc82c265b54f6112233048321ee7c2042282c389a86a1aa2a02101caf7400c11544095e819c2a40dad231e43808051c0c629a6484695842b3a08d40ccf38d4b72d484a0634382153c027ace43940e
  | _ => 0)

def row2 (i : ℕ) : ℕ := spread (match i with
  | 0 => 0x282e5912d1042e7a8ca52d70124a5489eb120ed8288b401c21b56b100a73350f68c06519227b10d408a0121224a58f209cd03c463402701c02415a91c0e06004421590494ea1858d2042104125624e48199008c665944062da1699e9600f02158c
  | 1 => 0x4a18f81dcc4ac2f21428431ce79cb08002612e07690ca52caf010002b08d304c7311ce5b1c054089535ac2a884405c3318c66a92d0b02b20425501415352038ccb58605819501396b6288063da320d28088e7791c53bc24741aa741a3681c40b1ad
  | 2 => 0x99873096662a074800271d8b1188d380a2539c35a8c61b2067a94b7358b3288e799470b0c3115c6282056a49022126299442aced21ded7b10a8390a798d04b5cd2318d629cd3042d1894904000704d01aded424653110600d8e120e94214520c80
  | 3 => 0x7152550a0e7adac138046bdc05ac42515645b1ce70d8c489424bd850b560828277394828900541c06ba047b18470426180c4324ad0210b1b20d541e572da7839e060527828a5821ee380902954e0bc2a31400794825b9a67b9cd728450280841dc4
  | 4 => 0x1c1d0628c61bd8280d213058e518246a4507a44053163688a4209a530c0a02a1049c435c0f07ae004a1ea11904291274382a139013a60e0a1e7335a5729ed3ac2b73130410002352b1410e5092c2a16152c6b1b9d00944e081643b9cc6a1b0795a1
  | 5 => 0x49582218a93ad6c30d863a9ea10e107c1277b4e7615c97ace613cee38a0d80d4d119c159d85501897b4c861d0738d0b714ca2bc2e19a0f800a3585826858462d0f0102d5320a48404129505254e51c453918862c8c09820012042ad00094ca704a2
  | 6 => 0x9869280eb6ac8e4b5c6021ab1146401949419c7621a70bc67315e7611e668c005b1ab20c2d4310c8088c5394308cf010ccd43c497a14b39c015b5212906f8242541cce7402e08104099c34800d5858583da9184272110229c69799c7831305804d
  | 7 => 0x105ae021a85a5cc79829735e2709cb008401b9c02bc42704ab6360c2b8090286e710860380c82cce280ea284075c0cc0956a38c1058cea2a82c4a80f48c8852a040b00d33ce6139ea5140e0380e480ae2352c498cb1a8c880d09214cb5294861d83
  | 8 => 0x284051a08312dd01b1e85920e61dee6b40f838067a20180c84084a81bd2d33c810a1051a4c548590538673ada969c7031c843302f78167139cf23c46694843b55083d2572cb013c88639e5010a178c7040dcb4b8a37308471a0c314f0599aa438ae
  | 9 => 0x284051a08312dd01b1e85920e61dee6b40f838067a20180c84084a81bd2d33c810a1051a4c548590538673ada969c7031c843302f78167139cf23c46694843b55083d2572cb013c88639e5010a178c7040dcb4b8a37308471a0c314f0599aa438ae
  | 10 => 0x105ae021a85a5cc79829735e2709cb008401b9c02bc42704ab6360c2b8090286e710860380c82cce280ea284075c0cc0956a38c1058cea2a82c4a80f48c8852a040b00d33ce6139ea5140e0380e480ae2352c498cb1a8c880d09214cb5294861d83
  | 11 => 0x9869280eb6ac8e4b5c6021ab1146401949419c7621a70bc67315e7611e668c005b1ab20c2d4310c8088c5394308cf010ccd43c497a14b39c015b5212906f8242541cce7402e08104099c34800d5858583da9184272110229c69799c7831305804d
  | 12 => 0x49582218a93ad6c30d863a9ea10e107c1277b4e7615c97ace613cee38a0d80d4d119c159d85501897b4c861d0738d0b714ca2bc2e19a0f800a3585826858462d0f0102d5320a48404129505254e51c453918862c8c09820012042ad00094ca704a2
  | 13 => 0x1c1d0628c61bd8280d213058e518246a4507a44053163688a4209a530c0a02a1049c435c0f07ae004a1ea11904291274382a139013a60e0a1e7335a5729ed3ac2b73130410002352b1410e5092c2a16152c6b1b9d00944e081643b9cc6a1b0795a1
  | 14 => 0x7152550a0e7adac138046bdc05ac42515645b1ce70d8c489424bd850b560828277394828900541c06ba047b18470426180c4324ad0210b1b20d541e572da7839e060527828a5821ee380902954e0bc2a31400794825b9a67b9cd728450280841dc4
  | 15 => 0x308431187185680280183ce57090e619e8121ab200a253cea7a42f5a0284a5af698f02ad0c7294d514a10ada432d22795852888b1886c32c638112e3216619d2d50c4a021cb81d227886259467489481150f28c20325061c18c430a0838e52b52a
  | 16 => 0x3b12b609d0700c1239ea134414894e224053a00a7ad290110e20c20289453b4c5705a93186b795c74a1a541c2c13c628202838e0f2b4e46110b510e13104b0c14a52d4532584194228318d2946c131ef331b0288aa390a0839200a949280051c050
  | 17 => 0x2888c495071bdc952a0948d6c4c20c210493a1046b56a5a0e301c0e68d005a5ec1b069528c7524c770d00718074a5665adcd780472c1474aca3601232b4252bdc280ccb525c9708890b20f104707a98c3146529df00a08b00921180a10192553441
  | 18 => 0x339ed58d4058dd080a0d440085b9d01a807008cb2b84318d8d8209069ca011c875098249430329463b0a22144948c70298e87acce4916b7308e63ca61194d3a16d53dc24bc02484634a1e33bc62214c542521581a231510609611c1a54816959561
  | 19 => 0x2404b7b2097c1a4191a043025395815c1c9201814ac8d3a8a4009805aa0a2c0c7198e0086003240229c61208ef4092e0b5a4740e1628eb0acc77346d680a67802f231c1084c003de8708021a5d0408013014b1294d0008831823819e58416c42830
  | 20 => 0x830ef3a42429da802ca5231cf5a9450add052d9083d8302d8051083221a4331870b4ea721887098b48c08309225ac0c6296e70463210096400f3858b1b00410e09014ab388634b0c578dc8419e9394c43b88903c2e419865a08203d505982368504
  | 21 => 0x95425220d628890198c6946231cec81861398a1088ae018a03b5ae6a48d594aa811471a4a91bca6438095bd0f3180529cc31c1ce6b40828402540a67140d7b8280318653dce4156c138694ac485316d50da800a034acab325af008e132e0e2412d
  | 22 => 0x685e6114281048d734804960c530b030468680b0419a451d8d03ca031c276056a72d40840205a00f629d06bd424bd038108d1855029d468196a191c42018b102026947084160008491bc0f720614bc10580e679ce4001a95ae0e0ac4c084c549e01
  | 23 => 0x58c44338e0338610bc244840930c6171c0a03d6660dee738a40a5a1229807a9aa3bcaf4320159ceb5158f6b1e8439c162d4911963434c6195a32898b7ace4524c43886f4080f441ce4244e509cf6b16c4a1103008f5b1212bcd07048c400c8330d0
  | 24 => 0x63da54312a7086839c28438c5404256b5e85252d210c73254e028032392032045715c839d6a3a16a1b9201ac0a420cb31864101ea604ea4198e2810e6120c6086f0b9663a0681bda8814227c1c111ca55b1cc62841825a603d107019002d0c391f0
  | 25 => 0x515062bc611817068c47791f043ce36a00c5240711908035236ba0063cec5116c1c0885adc61306a4248c4aa05789cf0a609538226114d2b5263b5505b5e6804e7398ec5a0ad7320f094a4631c5794425948163d875358008d0081ce86000c705e1
  | 26 => 0x15ad5b4aa740c901c100894c1bd232ac497a4866818f3894712202326094208222d416192519ce43b1908188d5990f130ac63da673dc5599ce0b5035a4cb729043b9e7024660a90f13dcf331ca43ce97b12263a005a12b704a54958008d4c61107
  | 27 => 0x86d39186599f0801876c0044296c23600316007880812870119e45848e2310c2a023619cb61909388eb5a0ac414c9010b070c8982d4f1b4a70149061c8c430a2685e3539436c123011f03392b411a61b0051816d829c373d075c0e682941295e9
  | 28 => 0x78cc87154a38d6c238f06b9243090c601cb58a0f2a96559cee114c9235634a90b7a9a63158a6a9ad0a1af5360c5286d520e72840853470691500986f829233a9691350439481734076418529ca9209b0181cf32c4c531c46a8a13a12e695f06ad63
  | 29 => 0x11dc4200f06b9ab2b421730c2024e930007609a521c047914508c66390a4015835254f83e0d83d0a61900828ad6340452cc7399e260c040a40b73d2d321a36a46b305502bdeb615ad8094f321020a04862dc73c05022cc919826189704084b5060a
  | 30 => 0x8d03514a34bded63025831851ad4d485a8484011b8cb6bde3385700a88620d06831825044642e016940c13d0c298c10bce9385c2335276254f09ca028d2309c045bd8f411637a5a6380c0504010160428101119d042d28394ec338e059da383c8e
  | 31 => 0x390e56ad074b4090bd040a44681c42522072a5cc6b46e2bd01835ae63c4c729a672d81138463810f2b80e7144f5bdc472187200af7ad8f4a0c6111e7821902350882d252a20c615e924069809a17a46e19c90400a8214a02802f1046d82c802080a
  | 32 => 0x9d46125087904e188a2619e30186311d42409e041c4328840498e98408c68a07231a9829e512dae7bca0309866148c4bcea739437192263cec234ee5bc4b685c57b0885adec4a1a57a40972946798ab484cc791cc40449440001b8ef19c051b5ee
  | 33 => 0x9d46125087904e188a2619e30186311d42409e041c4328840498e98408c68a07231a9829e512dae7bca0309866148c4bcea739437192263cec234ee5bc4b685c57b0885adec4a1a57a40972946798ab484cc791cc40449440001b8ef19c051b5ee
  | 34 => 0x390e56ad074b4090bd040a44681c42522072a5cc6b46e2bd01835ae63c4c729a672d81138463810f2b80e7144f5bdc472187200af7ad8f4a0c6111e7821902350882d252a20c615e924069809a17a46e19c90400a8214a02802f1046d82c802080a
  | 35 => 0x8d03514a34bded63025831851ad4d485a8484011b8cb6bde3385700a88620d06831825044642e016940c13d0c298c10bce9385c2335276254f09ca028d2309c045bd8f411637a5a6380c0504010160428101119d042d28394ec338e059da383c8e
  | 36 => 0x11dc4200f06b9ab2b421730c2024e930007609a521c047914508c66390a4015835254f83e0d83d0a61900828ad6340452cc7399e260c040a40b73d2d321a36a46b305502bdeb615ad8094f321020a04862dc73c05022cc919826189704084b5060a
  | 37 => 0x78cc87154a38d6c238f06b9243090c601cb58a0f2a96559cee114c9235634a90b7a9a63158a6a9ad0a1af5360c5286d520e72840853470691500986f829233a9691350439481734076418529ca9209b0181cf32c4c531c46a8a13a12e695f06ad63
  | 38 => 0x86d39186599f0801876c0044296c23600316007880812870119e45848e2310c2a023619cb61909388eb5a0ac414c9010b070c8982d4f1b4a70149061c8c430a2685e3539436c123011f03392b411a61b0051816d829c373d075c0e682941295e9
  | 39 => 0x81400294cf72cc102c241a5b05906f5020102d4162d23804663a988821e32b80a5acc01084b11008714a33360c7b96d79dea804e2134c7524877c1654a84453df000d6571c2a600af019ef0bdab0ade070d4c3a1888415019c25425707bd884b865
  | 40 => 0x105b043de62b1ce7298b790ea440634300d831c82bdaf5184571dee191cb3350b794e409c84085ed700c43c14e33d2f7892f20805381e21b86f7986a49430095c0219604a529131b030da47a0e9698ef40841595a0238707ac07740b0724aa38dc5
  | 41 => 0xa0a31d691010c40d8c538c34916b7a4c349dea5aded615c320cc67bc051b5e9501445290200cab518e210cc7181ce6b92f5012a70141735200a40a441200b5852a1266a8af504900c12c240c0794ea1a5232b44c304426b04752825100c412d26
  | 42 => 0x800d62c27494e33a9c230dc2209813914a78e0d331c8211e648cab08d3073d250240400deb39823711a72b5e403430009cb18cef42c887214f3108b3405058203828206a04b28c2151c45204ce830a4791c5010ca638a46b5e4238615b4e513e05
  | 43 => 0x290896b5a4611c61198259d5068106385686b1076b40a331a369c6a3ac48694cf3b1a852a0d43d6652da6588263b4e32a865194e571ce14a60c08523291af1b94c6a0213854828d826a4eb79424508036258d3ace9820ea491cd3886d1b9430acc3
  | 44 => 0x38d686c0e05a42a680ec421c1839103adec834a5839a969864540ed321c3411e511c6a5c0896912e781a64a962108ac599ee4354e740a611d040104a6a1e0210c44ae0b1358c4b20f19cec4384e5a40e4c01000a0f099e92398d2ad4b3848f308a7
  | 45 => 0x538c92054032207201454a47008d21518450918c08c8822dcd385445a46e4b44c7a9c7305a8235031008b41ccf7bd8532c43490e31858b7a92d035e7224406b56d41826790a5414227294548de3320034040103c2282c4868ca4618e6541a25bd8a
  | 46 => 0x635a82108d2b46b7acaf328e12012b540c92152a210075948e229c7519e9231625148939c24488cb3988b33e0b5114e61dcc7314c1a950420258410e6348270ce522610540e9638af221461320d3bc0e2a0a4519480a5474346453dc470cee8196e
  | 47 => 0x8000429a0a4314e51c6f5b86f6bcb0534e713824594696b44b43986839011890c0200d0384652e0e1b48a6104d0120103c6673942499a91a4e25b5a6585e13002e09e00225e663a103a9ec6c1630958d1346c0356728d8d2104d68dd03114c7882c
  | 48 => 0x3c275a8c8781254b8a538d6e434c61216e42847318442b06e6b96b1080c71048380ed39d2f039863ad4f7b96a7006320d0238107180f0191008200748500810ac6250b21d823c1a18050568560131477210e611e55c1ef215ea39e0c7816d7990b
  | 49 => 0x7c0814884b6146319ca613547485ce4940409469608823adec1a84373466591261314d829ad840441816d504e35890213d026bc0c5004f70dc212dc743201830606acc042108794815b88d1254822d424bdf03308068dc11180a185811a1875386c
  | 50 => 0xb000631621997001a0d72081335c238030018f02990e0c1cb51ca90a44e60c07319607bde67b4091b18e5902510cc4128470c14f7916a3a1aa104cc41ded38841038cc1aa072818202c4280886818401b8e5524a9084e172a0c4a0c1108a940dcc
  | 51 => 0x42e0978d655b04831161298c5340e22a1ab1408f1002c70ca841066638cd0800b70cac0b08e22dee6b54e619633bce30192e51c0810d282a830428e42ad680396552600435077a0c710d4e0bdad5342b615e063de62b9e802d0b7a540204ce6986d
  | 52 => 0x709805bd425b4e9030217398b31d257ac4e19a0f6a84429cc733c838116f6b4c14a8a53bd82629c72246d231cd0bc2020d28310ec6ad8e010e8505c64a167210cf0200153d452406950d8211da940d0a334000b0ef328e6080cc2994e225f053860
  | 53 => 0x2b94b5958780d497052e510ea5ac697c0645310668128601481a5ad804047b863801e732e0379183739c30092830d6f2b1464b08a420ea1b0841c1850b0417b16e1a06e020ec299060a1ea030a12390a82d2d7b9a342d20735852c0888298e81861
  | 54 => 0x101006310a430ab6a4c781ca42216c32c0e6342a695a928142611e43a1845c149385ac79deb038033052c82ca2841253109079dcb08505124cb6ac8243dc4385c05c0896245069570039cf090844c1e77840b83dac7820a480e61a94362d6b23c05
  | 55 => 0x231cd30d831110e41504120a1789e24320f399aa51d876340c80c2a01dc06a9ab134606221013ca7284ae5894669dc86042510920798a96b96c639621ad0b0aa085c14120c6d6916d4ac8868560330ae635cb388c16c0277a485329863b60f12dae
  | 56 => 0x71dca5ac087b96951da780d4b840092a8c7138a931426495636812f6b58e209c72886c1be050890180044289ee40120319c94b46731821338aa01984824477a06f198404a9a11ac2173064095e2729e07348458d9021946808ad6a98f6400c5c201
  | 57 => 0x231cd30d831110e41504120a1789e24320f399aa51d876340c80c2a01dc06a9ab134606221013ca7284ae5894669dc86042510920798a96b96c639621ad0b0aa085c14120c6d6916d4ac8868560330ae635cb388c16c0277a485329863b60f12dae
  | 58 => 0x101006310a430ab6a4c781ca42216c32c0e6342a695a928142611e43a1845c149385ac79deb038033052c82ca2841253109079dcb08505124cb6ac8243dc4385c05c0896245069570039cf090844c1e77840b83dac7820a480e61a94362d6b23c05
  | 59 => 0x2b94b5958780d497052e510ea5ac697c0645310668128601481a5ad804047b863801e732e0379183739c30092830d6f2b1464b08a420ea1b0841c1850b0417b16e1a06e020ec299060a1ea030a12390a82d2d7b9a342d20735852c0888298e81861
  | 60 => 0x709805bd425b4e9030217398b31d257ac4e19a0f6a84429cc733c838116f6b4c14a8a53bd82629c72246d231cd0bc2020d28310ec6ad8e010e8505c64a167210cf0200153d452406950d8211da940d0a334000b0ef328e6080cc2994e225f053860
  | 61 => 0x42e0978d655b04831161298c5340e22a1ab1408f1002c70ca841066638cd0800b70cac0b08e22dee6b54e619633bce30192e51c0810d282a830428e42ad680396552600435077a0c710d4e0bdad5342b615e063de62b9e802d0b7a540204ce6986d
  | 62 => 0x8410b31c43789477a086839016a8200050408c0e341b032d292316a08c674a1ae501265240873da618a090812c69d46091274888e728e30a8276354563d22284468106d43041309ca314b029c8a7a9235a1655b163589e572de52908b809e3124cb
  | 63 => 0x4a1a32250651942321602ad612be08230b04386820e0050d414200d741610848e7852883423691402902a4c0807284e2b1af490ad0b98a129f02bcc6719708158a58e0e1958f03d89515c801d4c508c71898d030a3700a35a1a4791c3300a52152a
  | 64 => 0x188c86096f5a02a829c301d302882e2c0100aa084a8296c1c81b481535492a8a0221eb5140f531f06b5e1324200ad40139700bd6a685b043082088e9304c758c64500cf72082520ee320ac00c8542823698046996318c607190481885698896c10a
  | 65 => 0x1a1e842d4c49d26085ad831c4381ee12c0562e0d7c14560c6158c827256373605628e03a4ab5a98518c2a826033b940421af83c707b94581ccc584462154f7c1cc42cae489063c06b5080a7840b7260c7096753610794ac53cc24c20c7120823dca
  | 66 => 0x51c65434cc4ace06206439cae6b5ab040c1815226294c314eb2800f4950a495844b5c61816b0c1c3085cf40de9631e94a94951c0938430781817a4873056383da66098e79ce02a0ea3b5e26b9b05a4a82bc264c1cd235455306618dc56b50038088
  | 67 => 0x4240819c2d5041072c0e098041246363524609ce814672940c6120723d437c130035c719e081ad891a10f19ca148d895b602598265b46923084080d04c0676906182505385c029ce67990b71d0e72ce47bc8440dcb31c027a8a07bd701a1863118d
  | 68 => 0x51c65434cc4ace06206439cae6b5ab040c1815226294c314eb2800f4950a495844b5c61816b0c1c3085cf40de9631e94a94951c0938430781817a4873056383da66098e79ce02a0ea3b5e26b9b05a4a82bc264c1cd235455306618dc56b50038088
  | 69 => 0x1a1e842d4c49d26085ad831c4381ee12c0562e0d7c14560c6158c827256373605628e03a4ab5a98518c2a826033b940421af83c707b94581ccc584462154f7c1cc42cae489063c06b5080a7840b7260c7096753610794ac53cc24c20c7120823dca
  | 70 => 0x188c86096f5a02a829c301d302882e2c0100aa084a8296c1c81b481535492a8a0221eb5140f531f06b5e1324200ad40139700bd6a685b043082088e9304c758c64500cf72082520ee320ac00c8542823698046996318c607190481885698896c10a
  | 71 => 0x4a1a32250651942321602ad612be08230b04386820e0050d414200d741610848e7852883423691402902a4c0807284e2b1af490ad0b98a129f02bcc6719708158a58e0e1958f03d89515c801d4c508c71898d030a3700a35a1a4791c3300a52152a
  | 72 => 0x8410b31c43789477a086839016a8200050408c0e341b032d292316a08c674a1ae501265240873da618a090812c69d46091274888e728e30a8276354563d22284468106d43041309ca314b029c8a7a9235a1655b163589e572de52908b809e3124cb
  | _ => 0)

def row3 (i : ℕ) : ℕ := spread (match i with
  | 0 => 0x6b922645594a0da7275d24f86c322e26f24b15c786685ee24
  | 1 => 0x3ec642738a465245cd7851b10c706d3b9caef699ad15e6466
  | 2 => 0x474004968bdd9c6b06264cf839e795d1687e64ce679ca0d5a
  | 3 => 0x1b263b69cb333181257c9ad0252a38939a9c4319cc02531a2
  | 4 => 0x4a6484af64537b5561c0ab311129a8e16934b311574003892
  | 5 => 0x22b186a4454a9070ce8827584e114571218702a164812e8d2
  | 6 => 0x3d8634e9ad71b9e589b8b9528380616aa2bb76243b3a75150
  | 7 => 0x32c5d04f97c3566ee2b6a1221b0c08b8a3d8db1cd1a12b6fc
  | 8 => 0x723482b8b358a932b337af0ac3463c51b1ca2981467cc084b
  | 9 => 0x723482b8b358a932b337af0ac3463c51b1ca2981467cc084b
  | 10 => 0x32c5d04f97c3566ee2b6a1221b0c08b8a3d8db1cd1a12b6fc
  | 11 => 0x3d8634e9ad71b9e589b8b9528380616aa2bb76243b3a75150
  | 12 => 0x22b186a4454a9070ce8827584e114571218702a164812e8d2
  | 13 => 0x4a6484af64537b5561c0ab311129a8e16934b311574003892
  | 14 => 0x1b263b69cb333181257c9ad0252a38939a9c4319cc02531a2
  | 15 => 0x1ca76d097838af4e2b629e09c11527e2ebdbccfdec0c13a8b
  | 16 => 0x408a5c1daa5718ca56c8e67c2aaa7e09a87c27c2a4e001955
  | 17 => 0x4d4f4aeb815489d49b34e57ccf26415f264dcc2617060acf4
  | 18 => 0x69f6b0b3291938334ac70f68a0c168ca713a59150f121e775
  | 19 => 0x75b3c473bacfa9638d95105b05e0e1b76c5a5c9d651dc9d1
  | 20 => 0x33955e58d7eb687e664bb45914ad61565c9d2a22f08c114b2
  | 21 => 0x44289123070c557115934364dace7da1615251bc0731de30b
  | 22 => 0x7062b334a34ac3594305a6b83f1c00dc4729d615216c12dec
  | 23 => 0xdc73ec8b5de85bc3117e8554e80762d4cb522c9e8abd1048
  | 24 => 0x2a6ea4905da3341ae0aa124120559d9897a1afb8e0b7e4ac9
  | 25 => 0x3733935e34a0a52525161141c4d160ee1573541c52c005e68
  | 26 => 0x5b16827266bf0ea1507c59b42e66b714d213aee10811dbd32
  | 27 => 0x6c74020ab461a06572710984cb551939b0add00ce5b19e37
  | 28 => 0x1f60be330badd1e326709e99acce0270b272808d4834b0075
  | 29 => 0x3718a0a55c1a054c907d2d09d64c26c88d31a3a0802e29dfc
  | 30 => 0x34db1b955406a83716ae0c2d10628da2c3caf418c8d01e24e
  | 31 => 0x32265c9b741ae1808472d4ee366b79a2b04f06c302f5844a0
  | 32 => 0x736cb1fc102c3b71618516de5d44dda74b851158038c6925
  | 33 => 0x736cb1fc102c3b71618516de5d44dda74b851158038c6925
  | 34 => 0x32265c9b741ae1808472d4ee366b79a2b04f06c302f5844a0
  | 35 => 0x34db1b955406a83716ae0c2d10628da2c3caf418c8d01e24e
  | 36 => 0x3718a0a55c1a054c907d2d09d64c26c88d31a3a0802e29dfc
  | 37 => 0x1f60be330badd1e326709e99acce0270b272808d4834b0075
  | 38 => 0x6c74020ab461a06572710984cb551939b0add00ce5b19e37
  | 39 => 0x16587354115cd4ad48a6953c839d364e3a3ef3351e164c0ec
  | 40 => 0x305994454a0a59dd23bcda908bea29305a08c2e49189af396
  | 41 => 0x1e72280cd0e002a92e4839daa3851b27871ef44c2c6dd8a92
  | 42 => 0x3e9ba525313ca368b273aed8c34b544a054568f35ed906aa4
  | 43 => 0x44460c9fa6d801824765b52bb50a2c9720548f7831584e1fa
  | 44 => 0x44c8d3427066cce4d96770d9291abd1f1c7ea678a9ee5b50b
  | 45 => 0x32f51c396010f10aa27786e4c66121d8a170d5664dcf942b2
  | 46 => 0x3377e2dc381c1c6d347942923a71b260809aec66c665a15c3
  | 47 => 0x39224a56adbb1a86c96b48e52c308aadb8aa12eb98e400d19
  | 48 => 0x594bc02f0e141b464d96bde34bf6c3d036d08792cb5016d2b
  | 49 => 0x47645b3694ed641258221d2d6391b5c763e6b8fa663440427
  | 50 => 0x61657c27cd9ae942333862816bdea8a983b088a9d9a7a36d1
  | 51 => 0x725c34f5bcc4941653d61c6d82c68028d360f01a8b468230
  | 52 => 0x3a699483c1bb49ac213c9ce91c5ebb3ed06b316c203a741b5
  | 53 => 0x6
  | 54 => 0x30c1461bc7f08bdb454cba52ce449e15240197c0c9146bdad
  | 55 => 0x44f81f2c473467809928569bd46e063f1a16a0c2261cc40d6
  | 56 => 0x364aab9d149b82a8cc150ee80b38623b3026e84e06559356b
  | 57 => 0x44f81f2c473467809928569bd46e063f1a16a0c2261cc40d6
  | 58 => 0x30c1461bc7f08bdb454cba52ce449e15240197c0c9146bdad
  | 59 => 0x6
  | 60 => 0x3a699483c1bb49ac213c9ce91c5ebb3ed06b316c203a741b5
  | 61 => 0x725c34f5bcc4941653d61c6d82c68028d360f01a8b468230
  | 62 => 0x19ed92afc1aab90539240ef6db0c0b235b10eae4a85ae1020
  | 63 => 0x49c5634e79e0a713a96e4958942b19ede34ea148caee400e7
  | 64 => 0x1c4d1e33989987c1f215b26d485a03d589a1c309e5e848e24
  | 65 => 0x364548ab7e5b99e65a3ca0a4ac356c65ec3d8740953340e40
  | 66 => 0x1709b726d81ce4cb9c3ce2b6d04076083238aad29728e3684
  | 67 => 0x5667f22f55ef186ae24c8eba131ae0585455d373f226cef0
  | 68 => 0x1709b726d81ce4cb9c3ce2b6d04076083238aad29728e3684
  | 69 => 0x364548ab7e5b99e65a3ca0a4ac356c65ec3d8740953340e40
  | 70 => 0x1c4d1e33989987c1f215b26d485a03d589a1c309e5e848e24
  | 71 => 0x49c5634e79e0a713a96e4958942b19ede34ea148caee400e7
  | 72 => 0x19ed92afc1aab90539240ef6db0c0b235b10eae4a85ae1020
  | _ => 0)

def row4 (i : ℕ) : ℕ := spread (match i with
  | 0 => 0x6b922645594a0da7275d24f86c322e26f24b15c786685ee24
  | 1 => 0x44e990984a2f8459081588f0b6f180ce8f122656db6f9a2e3
  | 2 => 0x24777be944ddab79359a58e7c12651aa2718c48a82389b49c
  | 3 => 0x633bdb4610a9eb53254216177141b486c913e893956128e1c
  | 4 => 0x60a199cab91e12a1ef5894f75362c11f39371826c921b1f4
  | 5 => 0x6d7b8bc6a6656474ae25ed8e90edc24941692646b409865f7
  | 6 => 0x1ec4706f285c6e2f22776835d54e382b5372a704ae5340768
  | 7 => 0xd7c03e115c8acb46e652698c5eb92da4ed69a505b146a167
  | 8 => 0x6454d2382c1d301128844b93a3d4200f3974ea0ca4346a469
  | 9 => 0x6454d2382c1d301128844b93a3d4200f3974ea0ca4346a469
  | 10 => 0xd7c03e115c8acb46e652698c5eb92da4ed69a505b146a167
  | 11 => 0x1ec4706f285c6e2f22776835d54e382b5372a704ae5340768
  | 12 => 0x6d7b8bc6a6656474ae25ed8e90edc24941692646b409865f7
  | 13 => 0x60a199cab91e12a1ef5894f75362c11f39371826c921b1f4
  | 14 => 0x633bdb4610a9eb53254216177141b486c913e893956128e1c
  | 15 => 0x633bdb4610a9eb53254216177141b486c913e893956128e01
  | 16 => 0x192291f42b60660cc6343043d122ce607bad39cc471593867
  | 17 => 0x6d7b8bc6a6656474ae25ed8e90edc24941692646b409865f9
  | 18 => 0x58f97f0cb69b4fc059678f881a2da6cc6a7cd4da496aaf053
  | 19 => 0x491700d2f4542e83ec71649ce59450c2ba5ae8104384a4d10
  | 20 => 0x15845ceece3729660939d6fb20c4c048a5d6d402e4c4a665c
  | 21 => 0x6239928d10c0948972a520c2ceb7102f1818a60c12f949161
  | 22 => 0x2ea606a8eaa38f6b8f6d932109e78e35039493c034394aaad
  | 23 => 0x1ec4706f285c6e2f22776835d54e382b5372a704ae534076a
  | 24 => 0xa4263b53892597acdb90a2f5e8e1cae7c8655984014691c4
  | 25 => 0x5e9b5d87b39757e2b5aac77a1e59109742424212b0a85bf56
  | 26 => 0x14821435ce4dd29c569ce1a67e002a70f4db934b625cc69bc
  | 27 => 0x1979ca9f5da48d9988c91eb6305519c16fa980fb20e811e99
  | 28 => 0x41dccf1b8cd8579ec6b918385d4699d39b62e4c1994bddc77
  | 29 => 0x106164ee6b39ce9310d95b6413a0d438b6705fc4ddcf02267
  | 30 => 0x121561f130d4da19941271f87500dc0df8d5e002c2c98324e
  | 31 => 0x5558542633b32566418c6f4f36f9a7394734538c5d0093571
  | 32 => 0x3526846f32d4e171a4b32e88dbf0d2cd846812472872069ee
  | 33 => 0x3526846f32d4e171a4b32e88dbf0d2cd846812472872069ee
  | 34 => 0x5558542633b32566418c6f4f36f9a7394734538c5d0093571
  | 35 => 0x121561f130d4da19941271f87500dc0df8d5e002c2c98324e
  | 36 => 0x106164ee6b39ce9310d95b6413a0d438b6705fc4ddcf02267
  | 37 => 0x41dccf1b8cd8579ec6b918385d4699d39b62e4c1994bddc77
  | 38 => 0x1979ca9f5da48d9988c91eb6305519c16fa980fb20e811e99
  | 39 => 0x3890094c55b43cbb698d11c551eb612e7880604ce82ca5d16
  | 40 => 0x6658baf609dc1105e70dd4532b1ac9bea5736cf5396144a0c
  | 41 => 0x3e26d074d8e52d4144f952c5ad488129ee0e1737b507438d8
  | 42 => 0x4ec9e3ecea91d22e4dcbc45584a60463544813b3b842bda4b
  | 43 => 0x3e8ad3c40c974c1546ac5b5a94420e1ed76531b00e4418a4e
  | 44 => 0x5a5b7171880c977da197a0a97acbae6846c50d5945e815e8d
  | 45 => 0x1d627e0a56eb2671da47571474b0308f772a6e85b1d5d9930
  | 46 => 0x39331bb6026071da35329c635b3800d8e68a4a206979d6d6f
  | 47 => 0x28f40b8ef465ebc12e1333686ad40a9469a0282b3f7b31d72
  | 48 => 0x39971f07061290ae36e5a4f842335dcdcfe164a742b6abee5
  | 49 => 0x1165348405180c0194d1236ac4611539187c0ee9be5caadb1
  | 50 => 0x3f2de62f894381341251e5f89d907dc9456f1b920f9149aa7
  | 51 => 0x9a855e208bedbb8ddc05a543d5a2ba9ac699b7bcec608405
  | 52 => 0x5d31c1e543980a29065b0cc803859768f368b2e19cec1502c
  | 53 => 0x1
  | 54 => 0x66587badcc605b8c8dccb263d89d6932b8642f2a2cc129db8
  | 55 => 0x3142daf547e715489b9b6eee2806e9010b76f523904858033
  | 56 => 0x4c666328914f66704233e306155512a8a1e220583e9b98795
  | 57 => 0x3142daf547e715489b9b6eee2806e9010b76f523904858033
  | 58 => 0x66587badcc605b8c8dccb263d89d6932b8642f2a2cc129db8
  | 59 => 0x1
  | 60 => 0x5d31c1e543980a29065b0cc803859768f368b2e19cec1502c
  | 61 => 0x9a855e208bedbb8ddc05a543d5a2ba9ac699b7bcec608405
  | 62 => 0x3c62bcda9ad98374d1c29221099eb901194ba6e04cf51e1aa
  | 63 => 0x5a36c2edaa8d895adccaa282765740118bd8598062d29835a
  | 64 => 0x5207ddd98e2365b5f46126464c0c7c9b4fa2cc4b86f500b30
  | 65 => 0x4d59deb4d920eede6436a43a5059bdb4f3bc1166ce0b00919
  | 66 => 0x44024086e6d6dae540c791ed9816e44e77e6a2884cbc6ddd8
  | 67 => 0x396273148e3491a42d04e2a1e5b6da2b0ead6db2c4986da29
  | 68 => 0x44024086e6d6dae540c791ed9816e44e77e6a2884cbc6ddd8
  | 69 => 0x4d59deb4d920eede6436a43a5059bdb4f3bc1166ce0b00919
  | 70 => 0x5207ddd98e2365b5f46126464c0c7c9b4fa2cc4b86f500b30
  | 71 => 0x5a36c2edaa8d895adccaa282765740118bd8598062d29835a
  | 72 => 0x3c62bcda9ad98374d1c29221099eb901194ba6e04cf51e1aa
  | _ => 0)

def row5 (i : ℕ) : ℕ := spread (match i with
  | 0 => 0x6b922645594a0da7275d24f86c322e26f24b15c786685ee24
  | 1 => 0x6af4196ad78b8b44b825a377ae2f19bf0903b258150a0270d
  | 2 => 0x731a22b69752ca1b34471cea2bca34593882c1b6c968b0643
  | 3 => 0x354862e244b22be65b4819b061359c63622ba7880030b38c6
  | 4 => 0x3191b4e507a4ba02c8d34d6cc0a426b2c0ade6d56b8251f0b
  | 5 => 0x4377d5529a2ee9bad333d345310ae7600cbf16ec86121bb81
  | 6 => 0x2bba687001a493d8f330e685d773a284f0c3948f19820712
  | 7 => 0x4c1b2806f1398d6881511da98c846dd5a31b99bd2d4731509
  | 8 => 0x6e2e1291b6199384338a8ca88a535966fa2d772b56946c74f
  | 9 => 0x6e2e1291b6199384338a8ca88a535966fa2d772b56946c74f
  | 10 => 0x4c1b2806f1398d6881511da98c846dd5a31b99bd2d4731509
  | 11 => 0x2bba687001a493d8f330e685d773a284f0c3948f19820712
  | 12 => 0x4377d5529a2ee9bad333d345310ae7600cbf16ec86121bb81
  | 13 => 0x3191b4e507a4ba02c8d34d6cc0a426b2c0ade6d56b8251f0b
  | 14 => 0x354862e244b22be65b4819b061359c63622ba7880030b38c6
  | 15 => 0x5912d8c496ec432d2d03f2c7da5f4ce553246b93830734799
  | 16 => 0x5289dd831cbe580734c55b945b42d6536034ecc3e10d38976
  | 17 => 0x1d417adad80c2d08db5bc1e4e24918e41b09471a60fa744b5
  | 18 => 0x2536b9f60047035cc80bd0bd4a686d5512db0dde044a1486
  | 19 => 0x5810900b96928c634066898f485aa8198529290c70e254ae9
  | 20 => 0x412469ef0a2a968c46b316574bde608e7891a01d99ce62713
  | 21 => 0x3699858cd4cd2763352be166a39d7e69455ddbc15def8d0aa
  | 22 => 0x1c0d58304865318c01786e2ea72136de38c652d286db9acd4
  | 23 => 0x16a83dc70734db9af5e3ab21ad558226cc1cb0117794e337
  | 24 => 0x5a7c74a106eb90e6a08335d90d32c61002e634c496c37b308
  | 25 => 0x253411f8c239650047199c29943908a440ba8f1b16b0b6e47
  | 26 => 0x1eab16b7480b7ac24edb04f6151c92126acb104b00b6bb024
  | 27 => 0x11837b4580eb852c38d79af906e9236c76790fbd26f6a9125
  | 28 => 0x428fa6c36556f026e84111844f2046ec9ccd25014b5743b97
  | 29 => 0x39ea4d271ad48f8a574b4154bc811da597c1d49368da7e1ad
  | 30 => 0x48d10e804c999c66cf2daacd6de6760c002696a4d160690ba
  | 31 => 0x392472a6d16e213594ba38e630a199ce6ac36aba20e0752b1
  | 32 => 0x35365a5130c7d9df8a4657e5b687cc551119003ae06e376
  | 33 => 0x35365a5130c7d9df8a4657e5b687cc551119003ae06e376
  | 34 => 0x392472a6d16e213594ba38e630a199ce6ac36aba20e0752b1
  | 35 => 0x48d10e804c999c66cf2daacd6de6760c002696a4d160690ba
  | 36 => 0x39ea4d271ad48f8a574b4154bc811da597c1d49368da7e1ad
  | 37 => 0x428fa6c36556f026e84111844f2046ec9ccd25014b5743b97
  | 38 => 0x11837b4580eb852c38d79af906e9236c76790fbd26f6a9125
  | 39 => 0x24d9034e067302d51f522dca5d4527b20ca70c2282a356b00
  | 40 => 0x68a7a09248518e1d9b8c22c55107c11d103f10ade80109c01
  | 41 => 0x512c696328e60954733a18ea13957b8b794e94308b12189f7
  | 42 => 0x1348bd214528533620be679bb9932885c1b394c9d51a06b4f
  | 43 => 0x6dae7ee7aa5259507753838e318f43483bc95624b1157dd86
  | 44 => 0x5ab45e52d670186a2a50a468dac5493b2b505d39bc49528f9
  | 45 => 0x1d09912908840585518e535514b695bc929f1ea53b749cec4
  | 46 => 0xa0f709434a5649f048b002fbdec9baf822625ba46a871a37
  | 47 => 0x6475325a99cf6ab95b20902235e8b671fc3be71522a300c6e
  | 48 => 0x26918618b611b49b08a4ded3dbe6636c44a0e7ae6cabd6dc6
  | 49 => 0xf164ee996a62fd1e052d4f89e741ddaadb06b310c1ce581c
  | 50 => 0x52e4042c0884bb1a5c8cc9f39236b745b1486fbc011a98ca0
  | 51 => 0x5b973653b6b1f815e6ca9a5070290200b981924446e5c834b
  | 52 => 0x3c0338155d2178c680cd130190b541b30a521639edc4a1e2b
  | 53 => 0x18
  | 54 => 0x69751bd9a9264ec62e78cecc5f391dde8ab475b244212ad5b
  | 55 => 0x4fc22b903545a26916d63b989f1c31d23e6d81db57e1ee8
  | 56 => 0x5b485c6226f0b35bb9843832c6cbc4c6874aa092e34bd5878
  | 57 => 0x4fc22b903545a26916d63b989f1c31d23e6d81db57e1ee8
  | 58 => 0x69751bd9a9264ec62e78cecc5f391dde8ab475b244212ad5b
  | 59 => 0x18
  | 60 => 0x3c0338155d2178c680cd130190b541b30a521639edc4a1e2b
  | 61 => 0x5b973653b6b1f815e6ca9a5070290200b981924446e5c834b
  | 62 => 0x514da7811aa43c059661aa984b55788bbb5db02aa228a73c
  | 63 => 0x639ac598c80ac160e6dcdc99bd0d85dd4ece15070e5516806
  | 64 => 0x1855542f906578a25edaee3b835ac9526794194d28e9b19dc
  | 65 => 0x454bbce8511da96e6c315acd625655c8b89a2440a5e7ad003
  | 66 => 0x68aa68c5b8cedb65e62d093b45835b09442d22bc2d99889aa
  | 67 => 0x682f03c0be2e9bac4cbd71542127ae34875c0acbd28bd6daa
  | 68 => 0x68aa68c5b8cedb65e62d093b45835b09442d22bc2d99889aa
  | 69 => 0x454bbce8511da96e6c315acd625655c8b89a2440a5e7ad003
  | 70 => 0x1855542f906578a25edaee3b835ac9526794194d28e9b19dc
  | 71 => 0x639ac598c80ac160e6dcdc99bd0d85dd4ece15070e5516806
  | 72 => 0x514da7811aa43c059661aa984b55788bbb5db02aa228a73c
  | _ => 0)

end BealMiller.Engine

open BealMiller.Engine

namespace BealMiller

def first17 : Val beal17 := atom beal17 (row1 0)
def first29 : Val beal29 := atom beal29 (row3 0)

set_option maxHeartbeats 8000000 in
lemma checked1 :
    beal17.test 2 1 first17 (vsub (kon beal17 0) (kon beal17 3)) (kon beal17 6) row1 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
lemma checked2 :
    beal17.test 2 2 first17 (kon beal17 16) (kon beal17 1) row2 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
lemma checked3 :
    beal29.test 9 1 first29 (kon beal29 24) (vsub (kon beal29 0) (kon beal29 16)) row3 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
lemma checked4 :
    beal29.test 9 7 first29 (kon beal29 28) (kon beal29 26) row4 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
lemma checked5 :
    beal29.test 9 8 first29 (kon beal29 9) (kon beal29 26) row5 = true := by
  decide +kernel

lemma series17 {F : Type} [Field F] {z : F} (hz : beal17.Valid z) :
    ∃ w : F, w ≠ 1 ∧ w^13 = 1 ∧
      Row 17 2 (-3) 6 w ∧ Row 17 2 16 1 (w^2) := by
  have h1 := test_sound hz checked1
  change first17.sem z ≠ 1 ∧ (first17.sem z)^13 = 1 ∧
    Row 17 2 (((0 : ℕ) : F) - ((3 : ℕ) : F)) ((6 : ℕ) : F) ((first17.sem z)^1) at h1
  norm_num at h1
  have h2 := (test_sound hz checked2).2.2
  change Row 17 2 ((16 : ℕ) : F) ((1 : ℕ) : F) ((first17.sem z)^2) at h2
  norm_num at h2
  exact ⟨first17.sem z, h1.1, h1.2.1, h1.2.2, h2⟩

lemma series29 {F : Type} [Field F] {z : F} (hz : beal29.Valid z) :
    ∃ w : F, w ≠ 1 ∧ w^13 = 1 ∧
      Row 29 9 24 (-16) w ∧ Row 29 9 28 26 (w^7) ∧ Row 29 9 9 26 (w^8) := by
  have h3 := test_sound hz checked3
  change first29.sem z ≠ 1 ∧ (first29.sem z)^13 = 1 ∧
    Row 29 9 ((24 : ℕ) : F) (((0 : ℕ) : F) - ((16 : ℕ) : F)) ((first29.sem z)^1) at h3
  norm_num at h3
  have h4 := (test_sound hz checked4).2.2
  change Row 29 9 ((28 : ℕ) : F) ((26 : ℕ) : F) ((first29.sem z)^7) at h4
  norm_num at h4
  have h5 := (test_sound hz checked5).2.2
  change Row 29 9 ((9 : ℕ) : F) ((26 : ℕ) : F) ((first29.sem z)^8) at h5
  norm_num at h5
  exact ⟨first29.sem z, h3.1, h3.2.1, h3.2.2, h4, h5⟩

end BealMiller

end

set_option maxHeartbeats 10000000 in
theorem Conjectures.Erdos.Beal13MillerWitnesses : (by
  classical
  exact
    ∀ q : ℕ, (q = 17 ∨ q = 29) →
    let n : ℕ := if q = 17 then 156 else 39
    let k : ℕ := if q = 17 then 2 else 9
    ∃ (F : Type) (field : Field F),
    letI := field
    CharP F q ∧ Nat.card F = q^n ∧
    let φ := fun X : F × F => (X.1^q, X.2^q)
    let add := fun (X Y Z : F × F) (s : F) =>
      Z.1 = s^2 - X.1 - Y.1 ∧ Z.2 = s * (X.1 - Z.1) - X.2
    let chain := fun (A B : F) (R : ℕ → F × F) (s : ℕ → F) =>
      (∀ i : ℕ, 1 ≤ i → i ≤ 12 →
        (R i).2^2 = (R i).1^3 + A * (R i).1 + B) ∧
      (R 1).2 ≠ 0 ∧ 2 * (R 1).2 * s 1 = 3 * (R 1).1^2 + A ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 11 → (R i).1 ≠ (R 1).1 ∧
        s i * ((R i).1 - (R 1).1) = (R i).2 - (R 1).2) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 11 → add (R i) (R 1) (R (i+1)) (s i)) ∧
      R 12 = ((R 1).1, -(R 1).2)
    let miller := fun (R : ℕ → F × F) (s : ℕ → F) (T : F × F) =>
      (T.1 - (R 1).1) * ∏ i ∈ Finset.Icc 1 11,
        (T.2 - (R i).2 - s i * (T.1 - (R i).1)) / (T.1 - (R (i+1)).1)
    let cert := fun (A B w : F) =>
      4*A^3 + 27*B^2 ≠ 0 ∧
      ∃ (P Q : ℕ → F × F) (s t : ℕ → F) (u : F),
        chain A B P s ∧ chain A B Q t ∧
        (∀ i j : ℕ, 1 ≤ i → i ≤ 12 → 1 ≤ j → j ≤ 12 → (P i).1 ≠ (Q j).1) ∧
        φ (P 1) = P k ∧
        u * ((P 1).1 - (Q k).1) = (P 1).2 - (Q k).2 ∧
        add (P 1) (Q k) (φ (Q 1)) u ∧
        miller P s (Q 1) ≠ 0 ∧ miller Q t (P 1) ≠ 0 ∧
        -(miller P s (Q 1)) = w * miller Q t (P 1)
    ∃ w : F, w ≠ 1 ∧ w^13 = 1 ∧
      (if q = 17 then cert (-3) 6 w ∧ cert 16 1 (w^2)
       else cert 24 (-16) w ∧ cert 28 26 (w^7) ∧ cert 9 26 (w^8))) := by
  classical
  intro q hq
  rcases hq with rfl | rfl
  · have _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    have hp : Fact beal17.q.Prime := ⟨by decide +kernel⟩
    obtain ⟨z, hz⟩ := @BealMiller.Engine.galois beal17 hp
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) 640 BealMiller.frob17
    refine ⟨GaloisField 17 156, inferInstance, inferInstance,
      GaloisField.card 17 156 (by decide), ?_⟩
    exact BealMiller.series17 hz
  · have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    have hp : Fact beal29.q.Prime := ⟨by decide +kernel⟩
    obtain ⟨z, hz⟩ := @BealMiller.Engine.galois beal29 hp
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) 190 BealMiller.frob29
    refine ⟨GaloisField 29 39, inferInstance, inferInstance,
      GaloisField.card 29 39 (by decide), ?_⟩
    exact BealMiller.series29 hz

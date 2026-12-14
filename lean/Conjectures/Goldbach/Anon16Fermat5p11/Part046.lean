import Conjectures.Goldbach.Anon16Fermat5p11.Part036
import Conjectures.Goldbach.Anon16Fermat5p11.Part023
import Conjectures.Goldbach.Anon16Fermat5p11.Part014

noncomputable section
namespace F511Field
open NumberField F511Signature
open scoped NumberField
variable {K : Type*} [Field K]

def g {R : Type*} [CommRing R] (t : R) := t^5+t^4-4*t^3-3*t^2+3*t+1
def pick {R : Type*} [One R] (i : Bool) (z : R) : R := if i then z else 1
def product {R : Type*} [CommRing R] (t : R) (w : Bits) : R :=
  pick w.1 (t+1) * pick w.2.1 (t-1) * pick w.2.2.1 t * pick w.2.2.2.1 (t^2-2) *
  pick w.2.2.2.2 (-1)

private theorem pick_unit {R : Type*} [CommRing R] (i : Bool) {z : R} (h : IsUnit z) :
    IsUnit (pick i z) := by
  cases i
  · exact isUnit_one
  · exact h

theorem product_unit {R : Type*} [CommRing R] {t : R} (ht : g t = 0) (i : Bits) :
    IsUnit (product t i) := by
  obtain ⟨a,b,c,d⟩ := F511Delta.explicit_units t ht
  exact ((((pick_unit _ (IsUnit.of_mul_eq_one _ a)).mul
            (pick_unit _ (IsUnit.of_mul_eq_one _ b))).mul
            (pick_unit _ (IsUnit.of_mul_eq_one _ c))).mul
            (pick_unit _ (IsUnit.of_mul_eq_one _ d))).mul
            (pick_unit _ isUnit_one.neg)

theorem product_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : R) (i : Bits) :
    φ (product t i) = product (φ t) i := by
  simp only [product, pick, apply_ite φ, map_one, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]

def sgn (z : ℝ) : Bool := decide (z < 0)
def Signed (z : ℝ) (i : Bool) := z ≠ 0 ∧ sgn z = i

theorem pos {x : ℝ} (h : 0 < x) : Signed x false :=
  ⟨h.ne', by simp [sgn,not_lt.mpr h.le]⟩

theorem neg {x : ℝ} (h : x < 0) : Signed x true :=
  ⟨h.ne, by simp [sgn,h]⟩

theorem Signed.times {x y : ℝ} {i j : Bool} (hx : Signed x i) (hy : Signed y j) :
    Signed (x*y) (i ^^ j) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  refine ⟨mul_ne_zero hx hy, ?_⟩
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · simp [sgn,h,k,not_lt.mpr (mul_pos_of_neg_of_neg h k).le]
  · simp [sgn,h,not_lt.mpr k.le,mul_neg_of_neg_of_pos h k]
  · simp [sgn,k,not_lt.mpr h.le,mul_neg_of_pos_of_neg h k]
  · simp [sgn,not_lt.mpr h.le,not_lt.mpr k.le,not_lt.mpr (mul_pos h k).le]

theorem Signed.sel {x : ℝ} {i : Bool} (h : Signed x i) (j : Bool) :
    Signed (pick j x) (j && i) := by
  cases j
  · exact pos zero_lt_one
  · simpa [pick] using h

theorem product_sign {x : ℝ} {a b c d : Bool}
    (ha : Signed (x+1) a) (hb : Signed (x-1) b) (hc : Signed x c) (hd : Signed (x^2-2) d)
    (i j k l m : Bool) :
    sgn (product x (i,j,k,l,m)) = ((i && a) ^^ (j && b) ^^ (k && c) ^^ (l && d) ^^ m) := by
  have h := ((((ha.sel i).times (hb.sel j)).times (hc.sel k)).times (hd.sel l)).times
      ((neg (neg_lt_zero.mpr (one_pos : (0:ℝ) < 1))).sel m)
  simpa only [product, Bool.and_true] using h.2

structure Places (K : Type*) [Field K] where
  a : K →+* ℝ
  b : K →+* ℝ
  c : K →+* ℝ
  d : K →+* ℝ
  e : K →+* ℝ

def signs (P : Places K) (x : K) : Bits :=
  (sgn (P.a x),sgn (P.b x),sgn (P.c x),sgn (P.d x),sgn (P.e x))

def signBits (w : Bits) : Bits := bits w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

theorem signBits_inj : ∀ i j : Bits, signBits i = signBits j → i = j := by decide +kernel

def Ordered (P : Places K) (t : K) :=
  P.a t < P.b t ∧ P.b t < P.c t ∧ P.c t < P.d t ∧ P.d t < P.e t

theorem places {t : K} (hlift : ∀ r : ℝ, f r = 0 → ∃ ρ : K →+* ℝ, ρ t = r) :
    ∃ P : Places K, Ordered P t ∧ ∀ i, signs P (product t i) = signBits i := by
  obtain ⟨a,b,c,d,e,fa,fb,fc,fd,fe,ab,bc,cd,de,
    ⟨a1,b1,c1,d1,e1⟩,⟨a2,b2,c2,d2,e2⟩,⟨a3,b3,c3,d3,e3⟩,⟨a4,b4,c4,d4,e4⟩⟩ := real_signature
  obtain ⟨A,hA⟩ := hlift a fa
  obtain ⟨B,hB⟩ := hlift b fb
  obtain ⟨C,hC⟩ := hlift c fc
  obtain ⟨D,hD⟩ := hlift d fd
  obtain ⟨E,hE⟩ := hlift e fe
  refine ⟨⟨A,B,C,D,E⟩, by simp only [Ordered,hA,hB,hC,hD,hE,ab,bc,cd,de,and_self], ?_⟩
  rintro ⟨i,j,k,l,m⟩
  simp only [signs,product_map,hA,hB,hC,hD,hE]
  rw [product_sign (neg a1) (neg a2) (neg a3) (pos a4),
      product_sign (neg b1) (neg b2) (neg b3) (neg b4),
      product_sign (pos c1) (neg c2) (neg c3) (neg c4),
      product_sign (pos d1) (neg d2) (pos d3) (neg d4),
      product_sign (pos e1) (pos e2) (pos e3) (pos e4)]
  simp [signBits, bits]

private theorem sgn_square (φ : K →+* ℝ) {x y : K} (hy : y ≠ 0) :
    sgn (φ (x*y^2)) = sgn (φ x) := by
  have h := sq_pos_of_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hy)
  rw [map_mul,map_pow]
  have h0 : φ x * φ y ^ 2 < 0 * φ y ^ 2 ↔ φ x < 0 := mul_lt_mul_iff_of_pos_right h
  rw [zero_mul] at h0
  simp [sgn,h0]

theorem signs_square (P : Places K) {x y : K} (hy : y ≠ 0) :
    signs P (x*y^2) = signs P x := by simp only [signs, sgn_square _ hy]

end F511Field

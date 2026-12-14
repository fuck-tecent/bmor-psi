import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HeathBrownBilinearSplit

/-!
# Module 7G: Cubic Ring Factorization Bridge and Primitive Balanced Box Bounds

This module bridges integer factorizations of a^3 + 2*b^3 for coprime pairs (a, b)
to CubicInt factorizations beta * gamma = ofPair a b and the Type II dispersion master bound:

1. Binary cubic elements ofPair a b = <a, b, 0>, norm identity, and automatic primitivity
   t2Gcd3 (revVec gamma) = 1 for every CubicInt divisor gamma | ofPair a b when Coprime a b.
2. Balanced fundamental-domain normalization of a factorization beta * gamma = ofPair a b
   preserving the exact product (hence (beta' * gamma').c = 0) and placing gamma' in box3.
3. Explicit finite CubicInt box cubicIntBox B with exact cardinality (2 * B + 1)^3.
4. Direct Type II master-bound specialization abs_typeIISum_cubicIntBox_le for any
   subset Bset <= cubicIntBox B and primitive subset Gset <= cubicIntBox G.
-/

namespace HeathBrown2001

/-! ## Section 1: Coprime Binary Elements and Automatic Primitivity of Divisors -/

/-- Embeds a natural pair (a, b) as the binary element a + b * theta in Z[cbrt 2]. -/
def ofPair (a b : ℕ) : CubicInt :=
  ⟨(a : ℤ), (b : ℤ), 0⟩

lemma norm_ofPair (a b : ℕ) :
    CubicInt.norm (ofPair a b) = (a : ℤ) ^ 3 + 2 * (b : ℤ) ^ 3 :=
  CubicInt.norm_binary (a : ℤ) (b : ℤ)

lemma ofPair_c (a b : ℕ) : (ofPair a b).c = 0 := rfl

lemma ofPair_ne_zero_of_pos {a b : ℕ} (ha : 1 ≤ a) : ofPair a b ≠ 0 := by
  intro h
  have ha0 : (ofPair a b).a = (0 : CubicInt).a := congrArg CubicInt.a h
  simp only [ofPair] at ha0
  change (a : ℤ) = 0 at ha0
  omega

lemma realEmbed_ofPair (a b : ℕ) :
    realEmbed (ofPair a b) = (a : ℝ) + (b : ℝ) * thetaR := by
  unfold realEmbed ofPair
  simp

lemma realEmbed_ofPair_bounds {N a b : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (hbN : b ≤ N) :
    1 ≤ realEmbed (ofPair a b) ∧ realEmbed (ofPair a b) ≤ 3 * (N : ℝ) := by
  rw [realEmbed_ofPair]
  have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have haNR : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
  have hbNR : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
  have hth_pos : 0 < thetaR := thetaR_pos
  have hth_lt2 : thetaR < 2 := thetaR_lt_two
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  constructor
  · have : 0 ≤ (b : ℝ) * thetaR := mul_nonneg hb_nn hth_pos.le
    linarith
  · have : (b : ℝ) * thetaR ≤ (N : ℝ) * 2 := by nlinarith
    linarith

/-- Scalar integer multiplication on CubicInt coordinates. -/
lemma intCast_mul_coords (d : ℤ) (z : CubicInt) :
    ((d : CubicInt) * z).a = d * z.a ∧
    ((d : CubicInt) * z).b = d * z.b ∧
    ((d : CubicInt) * z).c = d * z.c := by
  have hcast : (d : CubicInt) = ⟨d, 0, 0⟩ := by
    induction d using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, ih]
      change CubicInt.add ⟨(n : ℤ), 0, 0⟩ ⟨1, 0, 0⟩ = ⟨(n : ℤ) + 1, 0, 0⟩
      simp [CubicInt.add]
    | pred n ih =>
      rw [Int.cast_sub, Int.cast_one, ih]
      change CubicInt.sub ⟨-(n : ℤ), 0, 0⟩ ⟨1, 0, 0⟩ = ⟨-(n : ℤ) - 1, 0, 0⟩
      simp [CubicInt.sub]
  rw [hcast]
  change (CubicInt.mul ⟨d, 0, 0⟩ z).a = d * z.a ∧
         (CubicInt.mul ⟨d, 0, 0⟩ z).b = d * z.b ∧
         (CubicInt.mul ⟨d, 0, 0⟩ z).c = d * z.c
  simp [CubicInt.mul]

/-- If an integer d divides all three coordinates of z, then (d : CubicInt) | z. -/
lemma intCast_dvd_of_dvd_coords {d : ℤ} {z : CubicInt}
    (ha : d ∣ z.a) (hb : d ∣ z.b) (hc : d ∣ z.c) :
    (d : CubicInt) ∣ z := by
  rcases ha with ⟨qa, hqa⟩
  rcases hb with ⟨qb, hqb⟩
  rcases hc with ⟨qc, hqc⟩
  refine ⟨⟨qa, qb, qc⟩, ?_⟩
  have hmul := intCast_mul_coords d ⟨qa, qb, qc⟩
  exact CubicInt.ext (by rw [hmul.1, hqa]) (by rw [hmul.2.1, hqb]) (by rw [hmul.2.2, hqc])

/-- Automatic primitivity of every CubicInt divisor of a coprime binary element:
    if Coprime a b and gamma | ofPair a b in Z[cbrt 2], then t2Gcd3 (revVec gamma) = 1. -/
theorem gcd3_revVec_eq_one_of_dvd_ofPair {a b : ℕ} (hcop : Nat.Coprime a b)
    {γ : CubicInt} (hdvd : γ ∣ ofPair a b) :
    t2Gcd3 (revVec γ) = 1 := by
  set d : ℕ := t2Gcd3 (revVec γ)
  have hcoords := t2Gcd3_dvd_coords (revVec γ)
  have hd_c : (d : ℤ) ∣ γ.c := hcoords.1
  have hd_b : (d : ℤ) ∣ γ.b := hcoords.2.1
  have hd_a : (d : ℤ) ∣ γ.a := hcoords.2.2
  have hd_dvd_γ : ((d : ℤ) : CubicInt) ∣ γ := intCast_dvd_of_dvd_coords hd_a hd_b hd_c
  have hd_dvd_pair : ((d : ℤ) : CubicInt) ∣ ofPair a b := dvd_trans hd_dvd_γ hdvd
  rcases hd_dvd_pair with ⟨q, hq⟩
  have hmul := intCast_mul_coords (d : ℤ) q
  have hdaZ : (d : ℤ) ∣ (a : ℤ) := by
    refine ⟨q.a, ?_⟩
    have ha_eq : (ofPair a b).a = (((d : ℤ) : CubicInt) * q).a := congrArg CubicInt.a hq
    rw [hmul.1] at ha_eq
    exact ha_eq
  have hdbZ : (d : ℤ) ∣ (b : ℤ) := by
    refine ⟨q.b, ?_⟩
    have hb_eq : (ofPair a b).b = (((d : ℤ) : CubicInt) * q).b := congrArg CubicInt.b hq
    rw [hmul.2.1] at hb_eq
    exact hb_eq
  have hda : d ∣ a := Int.natCast_dvd_natCast.mp hdaZ
  have hdb : d ∣ b := Int.natCast_dvd_natCast.mp hdbZ
  have hd1 : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
  rw [hcop.gcd_eq_one] at hd1
  exact Nat.eq_one_of_dvd_one hd1

/-! ## Section 2: Balanced Normalization of CubicInt Factorizations -/

/-- Radius of the balanced coordinate box for elements with |norm z| <= M. -/
noncomputable def balancedBoxRadius (M : ℕ) : ℕ :=
  Nat.ceil (4 * (M : ℝ) ^ ((1 : ℝ) / 3))

/-- If |z.a|, |z.b|, |z.c| <= 4 * |norm z|^(1/3) and |norm z| <= M, then
    toVec3 z lies in box3 (balancedBoxRadius M). -/
theorem mem_box3_balancedBoxRadius {z : CubicInt} {M : ℕ}
    (hnorm : |(CubicInt.norm z : ℝ)| ≤ (M : ℝ))
    (ha : |(z.a : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3))
    (hb : |(z.b : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3))
    (hc : |(z.c : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3)) :
    toVec3 z ∈ box3 (balancedBoxRadius M) := by
  rw [mem_box3_iff]
  have hrpow : |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (abs_nonneg _) hnorm (by positivity)
  have hceil : 4 * (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (balancedBoxRadius M : ℝ) :=
    Nat.le_ceil _
  have hbound : ∀ x : ℤ, |(x : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) →
      x.natAbs ≤ balancedBoxRadius M := by
    intro x hx
    have hxR : (x.natAbs : ℝ) ≤ (balancedBoxRadius M : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc |(x : ℝ)| ≤ 4 * |(CubicInt.norm z : ℝ)| ^ ((1 : ℝ) / 3) := hx
        _ ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 3) := by linarith
        _ ≤ (balancedBoxRadius M : ℝ) := hceil
    exact_mod_cast hxR
  exact ⟨hbound z.a ha, hbound z.b hb, hbound z.c hc⟩

/-- Exact product-preserving balanced normalization:
    given any factorization beta * gamma = z with beta, gamma != 0, there exist
    associates beta', gamma' such that beta' * gamma' = z (identically!),
    |norm beta'| = |norm beta|, |norm gamma'| = |norm gamma|, and gamma' is balanced
    with coordinates bounded by 4 * |norm gamma|^(1/3). -/
theorem exists_balanced_factorization {z β γ : CubicInt} (hprod : β * γ = z)
    (hγ : γ ≠ 0) :
    ∃ β' γ' : CubicInt,
      β' * γ' = z ∧
      |(CubicInt.norm β' : ℝ)| = |(CubicInt.norm β : ℝ)| ∧
      |(CubicInt.norm γ' : ℝ)| = |(CubicInt.norm γ : ℝ)| ∧
      |(CubicInt.norm γ : ℝ)| ^ ((1 : ℝ) / 3) ≤ realEmbed γ' ∧
      realEmbed γ' < realEmbed CubicInt.fundUnit * |(CubicInt.norm γ : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(γ'.a : ℝ)| ≤ 4 * |(CubicInt.norm γ : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(γ'.b : ℝ)| ≤ 4 * |(CubicInt.norm γ : ℝ)| ^ ((1 : ℝ) / 3) ∧
      |(γ'.c : ℝ)| ≤ 4 * |(CubicInt.norm γ : ℝ)| ^ ((1 : ℝ) / 3) := by
  obtain ⟨u, hu, hnorm_γ, hre_lo, hre_hi, ha, hb, hc⟩ := exists_balanced_associate hγ
  rcases hu with ⟨u_unit, rfl⟩
  let uinv : CubicInt := (u_unit⁻¹ : CubicIntˣ)
  let β' : CubicInt := uinv * β
  let γ' : CubicInt := (u_unit : CubicInt) * γ
  have hmul_eq : β' * γ' = z := by
    dsimp [β', γ', uinv]
    calc ((u_unit⁻¹ : CubicIntˣ) : CubicInt) * β * ((u_unit : CubicInt) * γ)
        = (((u_unit⁻¹ : CubicIntˣ) : CubicInt) * (u_unit : CubicInt)) * (β * γ) := by ring
      _ = 1 * z := by
          have hinv : ((u_unit⁻¹ : CubicIntˣ) : CubicInt) * (u_unit : CubicInt) = 1 := by
            exact_mod_cast u_unit.inv_val
          rw [hinv, hprod]
      _ = z := one_mul z
  have hnorm_uinv : |(CubicInt.norm uinv : ℝ)| = 1 := by
    have huinv_unit : IsUnit uinv := ⟨u_unit⁻¹, rfl⟩
    have habs := (CubicInt.isUnit_iff_norm_abs_eq_one uinv).mp huinv_unit
    exact_mod_cast habs
  have hnorm_β' : |(CubicInt.norm β' : ℝ)| = |(CubicInt.norm β : ℝ)| := by
    dsimp [β']
    rw [CubicInt.norm_mul, Int.cast_mul, abs_mul, hnorm_uinv, one_mul]
  exact ⟨β', γ', hmul_eq, hnorm_β', hnorm_γ, hre_lo, hre_hi, ha, hb, hc⟩

/-! ## Section 3: Explicit Finite CubicInt Box and Cardinality -/

/-- Inverse of toVec3: maps an integer triple (x, y, z) to CubicInt.mk x y z. -/
def ofVec3 (v : ℤ × ℤ × ℤ) : CubicInt :=
  ⟨v.1, v.2.1, v.2.2⟩

lemma ofVec3_injective : Function.Injective ofVec3 := by
  intro u v h
  cases u with
  | mk u1 u23 =>
    cases u23 with
    | mk u2 u3 =>
      cases v with
      | mk v1 v23 =>
        cases v23 with
        | mk v2 v3 =>
          have h' := CubicInt.ext_iff.mp h
          simp only [ofVec3] at h'
          rcases h' with ⟨rfl, rfl, rfl⟩
          rfl

lemma toVec3_ofVec3 (v : ℤ × ℤ × ℤ) : toVec3 (ofVec3 v) = v := by
  rcases v with ⟨x, y, z⟩
  rfl

lemma ofVec3_toVec3 (z : CubicInt) : ofVec3 (toVec3 z) = z := by
  cases z
  rfl

/-- The finite box of all CubicInt elements with coordinates in [-B, B]. -/
def cubicIntBox (B : ℕ) : Finset CubicInt :=
  (box3 B).image ofVec3

lemma mem_cubicIntBox_iff {B : ℕ} {z : CubicInt} :
    z ∈ cubicIntBox B ↔ toVec3 z ∈ box3 B := by
  unfold cubicIntBox
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [toVec3_ofVec3]
  · intro hz
    exact ⟨toVec3 z, hz, ofVec3_toVec3 z⟩

lemma cubicIntBox_card (B : ℕ) : (cubicIntBox B).card = (2 * B + 1) ^ 3 := by
  unfold cubicIntBox
  rw [Finset.card_image_of_injective _ ofVec3_injective]
  unfold box3
  rw [Finset.card_product, Finset.card_product]
  have hIcc : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hIcc]
  ring

/-! ## Section 4: Type II Master Bound on CubicInt Boxes -/

/-- Specialized Type II dispersion bound for any Bset <= cubicIntBox B and primitive
    Gset <= cubicIntBox G with pointwise coefficient bounds |a beta| <= Ma, |b gamma| <= Mb. -/
theorem abs_typeIISum_cubicIntBox_le {B G : ℕ} (hB : 1 ≤ B) (hG : 1 ≤ G)
    {Bset Gset : Finset CubicInt}
    (hBset : Bset ⊆ cubicIntBox B)
    (hGset : Gset ⊆ (cubicIntBox G).filter (fun γ => t2Gcd3 (revVec γ) = 1))
    {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (a b : CubicInt → ℝ)
    (ha : ∀ β ∈ Bset, |a β| ≤ Ma)
    (hb : ∀ γ ∈ Gset, |b γ| ≤ Mb) :
    |typeIISum Bset Gset a b| ≤
      Ma * Mb * Real.sqrt ((Bset.card : ℝ) *
        (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
         (Gset.card : ℝ) ^ 2 +
         3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
         5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2)) := by
  have hBbox : ∀ β ∈ Bset, toVec3 β ∈ box3 B :=
    fun β hβ => mem_cubicIntBox_iff.mp (hBset hβ)
  have hGbox : ∀ γ ∈ Gset, toVec3 γ ∈ box3 G :=
    fun γ hγ => mem_cubicIntBox_iff.mp (Finset.mem_filter.mp (hGset hγ)).1
  have hprim : ∀ γ ∈ Gset, t2Gcd3 (revVec γ) = 1 :=
    fun γ hγ => (Finset.mem_filter.mp (hGset hγ)).2
  have hmaster := abs_typeIISum_le_sqrt_master hB hG hBbox hGbox hprim hMb a b hb
  have ha_sq : ∑ β ∈ Bset, (a β) ^ 2 ≤ (Bset.card : ℝ) * Ma ^ 2 := by
    calc ∑ β ∈ Bset, (a β) ^ 2
        ≤ ∑ _β ∈ Bset, Ma ^ 2 := by
          refine Finset.sum_le_sum (fun β hβ => ?_)
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (a β)]) (ha β hβ)
      _ = (Bset.card : ℝ) * Ma ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  set R : ℝ :=
    2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
    (Gset.card : ℝ) ^ 2 +
    3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
    5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2
  have hR_nn : 0 ≤ R := by
    have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    positivity
  have hinner : (∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 * R ≤ (Ma * Mb) ^ 2 * ((Bset.card : ℝ) * R) := by
    have h1 := mul_le_mul_of_nonneg_right ha_sq (mul_nonneg (sq_nonneg Mb) hR_nn)
    linarith [show (Bset.card : ℝ) * Ma ^ 2 * (Mb ^ 2 * R) = (Ma * Mb) ^ 2 * ((Bset.card : ℝ) * R) by ring,
              show (∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 * R = (∑ β ∈ Bset, (a β) ^ 2) * (Mb ^ 2 * R) by ring]
  calc |typeIISum Bset Gset a b|
      ≤ Real.sqrt ((∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 * R) := hmaster
    _ ≤ Real.sqrt ((Ma * Mb) ^ 2 * ((Bset.card : ℝ) * R)) := Real.sqrt_le_sqrt hinner
    _ = Real.sqrt ((Ma * Mb) ^ 2) * Real.sqrt ((Bset.card : ℝ) * R) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = Ma * Mb * Real.sqrt ((Bset.card : ℝ) * R) := by
        rw [Real.sqrt_sq (mul_nonneg hMa hMb)]

end HeathBrown2001

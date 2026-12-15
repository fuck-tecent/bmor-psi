import Conjectures.Goldbach.Anon16Fermat5p37.Part10Hensel
import Conjectures.Goldbach.Anon16Fermat5p59.Part4Curve
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Norm

/- Adapted from Anon16Fermat5p37.Part10Local. The four test elements
   come from section 9.2 of the manuscript. Multiplying rows one and
   four cancels their common parity test at 5. -/
noncomputable section
namespace F559Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

def U : T := β^32 + β^5 + 1
def Uaux : T := β^3 + β^2 - β - 1
def V : T := β^4 - β^3 + β - 1
def W : T := (β^32 + β^5 + 1)*(β^58 - β^30 + β - 1)

/-- Trivial local Hilbert symbol, expressed by the norm equation. -/
def Represents (t a : T) : Prop :=
  ∃ x y : D, x^2 - loc t * y^2 = loc a

theorem of_local_square {t a : T} (h : IsSquare (loc a)) : Represents t a := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,0,by rw [hx]; ring⟩

theorem transfer {t a z : T} (ha : a ≠ 0) (hz : z ≠ 0)
    (h : IsSquare (loc a / loc z)) (hr : Represents t a) : Represents t z := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨x,y,he⟩ := hr
  have hx : loc a ≠ 0 := (map_ne_zero_iff loc loc.injective).mpr ha
  have hy : loc z ≠ 0 := (map_ne_zero_iff loc loc.injective).mpr hz
  have hcn : c ≠ 0 := fun h0 => (div_ne_zero hx hy) (by rw [hc,h0,zero_mul])
  refine ⟨x/c,y/c,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,he,div_eq_iff (pow_ne_zero 2 hcn),sq,mul_comm (loc z)]
  exact (div_eq_iff hy).mp hc


namespace LocalTests

open WithZero
open scoped Topology

abbrev v : Valuation D ℤᵐ⁰ := Valued.v
abbrev b : D := loc β

theorem val_loc (x : T) : v (loc x) = dyadic.valuation T x :=
  dyadic.valuedAdicCompletion_eq_valuation' x

theorem vb : v b = exp (-1 : ℤ) := by
  rw [b, val_loc]
  change dyadic.valuation T (algebraMap (𝓞 T) T twoWitness.t) = _
  rw [dyadic.valuation_of_algebraMap, dyadic.intValuation_eq_exp_neg_multiplicity
    twoWitness.isPrime.ne_zero]
  have hm : multiplicity dyadic.asIdeal (Ideal.span {twoWitness.t}) = 1 :=
    multiplicity_self (FiniteMultiplicity.of_prime_left dyadic.prime dyadic.prime.ne_zero)
  rw [hm, Nat.cast_one]

theorem small : v b < 1 := by
  rw [vb, ← exp_zero, exp_lt_exp]
  decide

theorem bn : b ≠ 0 := fun h => exp_ne_zero (by rw [← vb, h, map_zero])

theorem bp : b^59 = 2 := by rw [b, ← map_pow, beta_pow, map_ofNat]

/-- Global approximation and the norm of the dyadic prime give residue field of size two. -/
theorem residue {y : D} (hy : v y = 1) : v (y - 1) < 1 := by
  have hn : {x : D | v (x - y) < 1} ∈ 𝓝 y := by
    refine Valued.mem_nhds.mpr ⟨1, fun x hx => ?_⟩
    exact v.restrict_lt_one_iff.mp hx
  obtain ⟨x, hx⟩ := (dyadic.denseRange_algebraMap T).mem_nhds hn
  change v (loc x - y) < 1 at hx
  have hx1 : dyadic.valuation T x = 1 := by
    rw [← val_loc]
    exact (v.map_eq_of_sub_lt (hx.trans_eq hy.symm)).trans hy
  obtain ⟨a, ha⟩ := dyadic.exists_valuation_sub_lt_of_integer hx1.le 1
  change dyadic.valuation T (algebraMap (𝓞 T) T a - x) < 1 at ha
  have ha1 := ((dyadic.valuation T).map_eq_of_sub_lt (ha.trans_eq hx1.symm)).trans hx1
  have hcard : Nat.card (𝓞 T ⧸ dyadic.asIdeal) = 2 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    change Ideal.absNorm (Ideal.span {twoWitness.t}) = 2
    rw [Ideal.absNorm_span_singleton, twoWitness.norm]
  have hu := (Nat.card_eq_two_iff' (0 : 𝓞 T ⧸ dyadic.asIdeal)).mp hcard
  have hne : Ideal.Quotient.mk dyadic.asIdeal a ≠ 0 :=
    fun h => (dyadic.valuation_eq_one_iff_notMem.mp ha1) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hm : a - 1 ∈ dyadic.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact hu.unique hne one_ne_zero
  have hh := (dyadic.valuation_lt_one_iff_mem (K := T) _).mpr hm
  change dyadic.valuation T (algebraMap (𝓞 T) T (a-1)) < 1 at hh
  rw [← val_loc, map_sub, map_one, map_sub, map_one] at hh
  rw [← val_loc, map_sub] at ha
  have hh' := v.map_sub_lt hh (v.map_add_lt ha hx)
  convert hh' using 2
  ring

theorem step {a c : ℤᵐ⁰} (h : a < c) : a ≤ v b * c := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_le
  have hc := (zero_le.trans_lt h).ne'
  rw [vb, ← exp_log ha, ← exp_log hc, ← exp_add, exp_le_exp]
  rw [← exp_log ha, ← exp_log hc, exp_lt_exp] at h
  omega

theorem binary (y c r : D) (hc : v c = 1) (hr : v r = 1) :
    v (c*y^2 - y + r) = max 1 (v y) ^ 2 := by
  rw [show c*y^2 - y = (c*y-1)*y by ring]
  rcases lt_trichotomy (v y) 1 with h|h|h
  · have hl : v (c*y-1) = 1 := by
      rw [v.map_sub_eq_of_lt_right, map_one]
      rw [map_mul, hc, one_mul, map_one]; exact h
    rw [v.map_add_eq_of_lt_right, hr, max_eq_left h.le, one_pow]
    rw [map_mul, hl, one_mul, hr]; exact h
  · have hl := residue (y := c*y) (by rw [map_mul, hc, h, mul_one])
    rw [v.map_add_eq_of_lt_right, hr, h, max_self, one_pow]
    rw [map_mul, h, mul_one, hr]; exact hl
  · have hl : v (c*y-1) = v y := by
      rw [v.map_sub_eq_of_lt_left, map_mul, hc, one_mul]
      rw [map_mul, hc, one_mul, map_one]; exact h
    rw [v.map_add_eq_of_lt_left, map_mul, hl, max_eq_right h.le, sq]
    rw [map_mul, hl, hr, ← sq]; exact one_lt_pow₀ h (by decide)

/-- After centering at an approximate norm and rescaling, the binary form
on the right has even order. The left has smaller size, or has odd order. -/
theorem obstruct (s y c r a d : D) (hc : v c = 1) (hr : v r = 1)
    (ha : v a ≤ v b) (hd : v d ≤ 1)
    (he : b*s^2 + a*s*(1+d*y) = c*y^2-y+r) : False := by
  let m := max 1 (v y)
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hp : 0 < v b := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr bn)
  have hu : v (1+d*y) ≤ m := by
    apply v.map_add_le (v.map_one.trans_le hm)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hd).trans (le_max_right _ _)
  have hev : v (b*s^2 + a*s*(1+d*y)) = m^2 := by rw [he]; exact binary y c r hc hr
  rcases le_or_gt (v s) m with h|h
  · apply hev.not_lt
    apply v.map_add_lt
    · rw [map_mul, map_pow]
      exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)).trans_lt
        (mul_lt_of_lt_one_left (pow_pos hm0 _) small)
    rw [map_mul, map_mul, mul_assoc, sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul' h hu) zero_le).trans_lt
      (mul_lt_of_lt_one_left (mul_pos hm0 hm0) (ha.trans_lt small))
  have hs := hm0.trans h
  have hl : v (a*s*(1+d*y)) < v (b*s^2) := by
    rw [map_mul, map_mul, map_mul, map_pow, sq, ← mul_assoc]
    exact (mul_le_mul' (mul_le_mul' ha le_rfl) hu).trans_lt
      (mul_lt_mul_of_pos_left h (mul_pos hp hs))
  rw [v.map_add_eq_of_lt_left hl, map_mul, map_pow, sq, ← mul_assoc, sq] at hev
  exact hev.symm.not_lt ((mul_le_mul' (step h) le_rfl).trans_lt
    (mul_lt_mul_of_pos_left h (mul_pos hp hs)))

theorem norm_obstruction (t p q g c a r : D) (hp : p ≠ 0) (hq : q ≠ 0)
    (hg : g ≠ 0) (hc : v c = 1) (hr : v r = 1)
    (ha : v a ≤ v b) (hd : v q ≤ 1)
    (h1 : p^2 = g*b) (h2 : 2*p = g*a) (h3 : 2*q = g)
    (h4 : (t-1)*q^2 = g*c)
    (x y : D) (he : x^2-t*y^2 = 1+g*r) : False := by
  let S := (x-y-1)/p
  let Y := y/q
  have hS : S*p = x-y-1 := div_mul_cancel₀ _ hp
  have hY : Y*q = y := div_mul_cancel₀ _ hq
  have hx : x = 1+p*S+q*Y := by linear_combination -hS - hY
  rw [hx, ← hY] at he
  apply obstruct S Y c r a q hc hr ha hd
  apply mul_left_cancel₀ hg
  linear_combination he - S^2*h1 - S*(1+q*Y)*h2 - Y*h3 + Y^2*h4

theorem unit_add {x : D} (hx : v x < 1) : v (1+x) = 1 := by
  rw [v.map_add_eq_of_lt_left (hx.trans_eq v.map_one.symm), map_one]

theorem reduce (t z : T) (n : ℕ) (hn : 0 < n)
    (test : ∀ r : D, v r = 1 → ∀ x y : D, x^2-loc t*y^2 = 1+b^n*r → False)
    (hz : v (loc z) = 1)
    (x y r : D) (hr : v r = 1) (he : loc z - (x^2-loc t*y^2) = b^n*r) :
    z ≠ 0 ∧ ¬ Represents t z := by
  refine ⟨fun h => by simp [h] at hz, ?_⟩
  rintro ⟨u,w,hw⟩
  let N := x^2-loc t*y^2
  have hN : v N = 1 := by
    have hh : v (N - loc z) < v (loc z) := by
      rw [v.map_sub_swap, he, map_mul, map_pow, hr, mul_one, hz]
      exact pow_lt_one₀ zero_le small hn.ne'
    exact (v.map_eq_of_sub_lt hh).trans hz
  have h0 : N ≠ 0 := v.ne_zero_iff.mp (hN.trans_ne one_ne_zero)
  apply test (r/N) (by rw [v.map_div, hr, hN, div_one])
    ((u*x+loc t*w*y)/N) ((u*y+w*x)/N)
  field_simp
  change loc z - N = _ at he
  have h := congrArg (fun a => a*N) (hw.trans (sub_eq_iff_eq_add.mp he))
  dsimp [N] at *
  linear_combination h

theorem int_bound (x : 𝓞 T) : v (loc (x:T)) ≤ 1 := by
  rw [val_loc]
  exact dyadic.valuation_le_one x

theorem unit_poly (x : 𝓞 T) : v (1+b*loc (x:T)) = 1 := by
  apply unit_add
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (int_bound x)).trans_lt small

theorem valMask (m n : ℕ) (hm : m ≠ 0) (h : 2^n ∣ m) (h' : ¬ 2^(n+1) ∣ m) :
    padicValNat 2 m = n := by
  rw [Nat.padicValNat_def]
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hm] at h h'
  omega


set_option maxHeartbeats 1200000 in
theorem V_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc V*y^2 = 1+b^117*r) : False := by
  let E : 𝓞 T := -betaInt^57 + betaInt^2 - betaInt
  apply norm_obstruction (loc V) (b^59) (b^58) (b^117) _ b r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_poly E) hr le_rfl (by rw [map_pow]; exact pow_le_one₀ zero_le small.le)
    _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [E, V, map_add, map_sub, map_neg, map_one, map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    unfold b
    linear_combination (loc β)^116 * bp

set_option maxHeartbeats 1200000 in
theorem W_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc W*y^2 = 1+b^117*r) : False := by
  let E : 𝓞 T := betaInt^88 + betaInt^61 - betaInt^60 - betaInt^57 + betaInt^56 - betaInt^33 + betaInt^31 - betaInt^30 - betaInt^28 + betaInt^4 - betaInt^3
  apply norm_obstruction (loc W) (b^59) (b^58) (b^117) _ b r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_poly E) hr le_rfl (by rw [map_pow]; exact pow_le_one₀ zero_le small.le)
    _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [E, W, map_add, map_mul, map_sub, map_one, map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    unfold b
    linear_combination (loc β)^116 * bp
theorem twice_int (a : 𝓞 T) : v (loc (1+2*(a:T))) = 1 := by
  rw [map_add, map_one, map_mul, map_ofNat, ← bp]
  apply unit_add
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (int_bound a)).trans_lt
    (pow_lt_one₀ zero_le small (by decide))

theorem valZV : v (loc zOne) = 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_pow,
    show algebraMap (𝓞 T) T betaInt = β from rfl, zOne]
    using twice_int (∑ j ∈ Finset.range 29, betaInt^(2*(j+1)))

theorem valZW : v (loc zTwo) = 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, apply_ite, map_zero, map_pow,
    show algebraMap (𝓞 T) T betaInt = β from rfl, zTwo]
    using twice_int (∑ j ∈ Finset.range 29,
      if Even (padicValNat 2 (j+1)) then betaInt^(2*(j+1)) else 0)

theorem excludeInf : zInf ≠ 0 ∧ ¬ Represents V zInf := by
  have hz : loc zInf = 1+b^117 := by rw [zInf, map_add, map_one, map_pow]
  apply reduce V zInf 117 (by decide) V_obstruction
    (by rw [hz]; exact unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide)))
    1 0 1 v.map_one
  rw [hz]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem expansionV : zOne = 2*β^58 + 2*β^56 + 2*β^54 + 2*β^52 + 2*β^50 + 2*β^48 + 2*β^46 + 2*β^44 + 2*β^42 + 2*β^40 + 2*β^38 + 2*β^36 + 2*β^34 + 2*β^32 + 2*β^30 + 2*β^28 + 2*β^26 + 2*β^24 + 2*β^22 + 2*β^20 + 2*β^18 + 2*β^16 + 2*β^14 + 2*β^12 + 2*β^10 + 2*β^8 + 2*β^6 + 2*β^4 + 2*β^2 + 1 := by
  norm_num [zOne, Finset.sum_range_succ]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 22000000 in
theorem certV {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    (2*b^58 + 2*b^56 + 2*b^54 + 2*b^52 + 2*b^50 + 2*b^48 + 2*b^46 + 2*b^44 + 2*b^42 + 2*b^40 + 2*b^38 + 2*b^36 + 2*b^34 + 2*b^32 + 2*b^30 + 2*b^28 + 2*b^26 + 2*b^24 + 2*b^22 + 2*b^20 + 2*b^18 + 2*b^16 + 2*b^14 + 2*b^12 + 2*b^10 + 2*b^8 + 2*b^6 + 2*b^4 + 2*b^2 + 1) -
    ((b^57 + 2*b^56 + b^55 + 2*b^54 + 2*b^52 + b^51 + 2*b^49 + 2*b^47 + b^45 + b^44 + 2*b^42 + 2*b^40 + 2*b^38 + 2*b^36 + 2*b^34 + 2*b^32 + b^30 + 1)^2 - (b^4 - b^3 + b - 1)*(b^56 + b^54 + b^52 + b^49 + b^47 + b^45 + b^42 + b^40 + b^38 + b^36 + b^34 + b^32 + b^30)^2) =
    b^117*(1+b*(-b^56 - 3*b^54 - 2*b^53 - 5*b^52 - 5*b^51 - 2*b^50 - 10*b^49 - b^48 - 10*b^47 - 3*b^46 - 8*b^45 - 10*b^44 - b^43 - 15*b^42 - b^41 - 13*b^40 - 6*b^39 - 9*b^38 - 14*b^37 - 4*b^36 - 18*b^35 - 6*b^34 - 16*b^33 - 10*b^32 - 14*b^31 - 14*b^30 - 13*b^29 - 14*b^28 - 13*b^27 - 12*b^26 - 11*b^25 - 11*b^24 - 8*b^23 - 12*b^22 - 6*b^21 - 10*b^20 - 8*b^19 - 6*b^18 - 10*b^17 - 2*b^16 - 13*b^15 + b^14 - 13*b^13 + b^12 - 11*b^11 + b^10 - 9*b^9 + b^8 - 7*b^7 + b^6 - 5*b^5 + b^4 - 3*b^3 + b^2 - b)) := by
  linear_combination (b^115 + 3*b^113 + 2*b^112 + 5*b^111 + 5*b^110 + 2*b^109 + 10*b^108 + b^107 + 10*b^106 + 3*b^105 + 8*b^104 + 10*b^103 + b^102 + 15*b^101 + b^100 + 13*b^99 + 6*b^98 + 9*b^97 + 14*b^96 + 4*b^95 + 18*b^94 + 6*b^93 + 16*b^92 + 10*b^91 + 14*b^90 + 14*b^89 + 13*b^88 + 14*b^87 + 13*b^86 + 12*b^85 + 11*b^84 + 11*b^83 + 8*b^82 + 12*b^81 + 6*b^80 + 10*b^79 + 8*b^78 + 6*b^77 + 10*b^76 + 2*b^75 + 13*b^74 - b^73 + 13*b^72 - b^71 + 11*b^70 - b^69 + 9*b^68 - b^67 + 7*b^66 - b^65 + 5*b^64 - b^63 + 3*b^62 - b^61 + b^60 - b^58 + b^57 + b^56 + b^55 + b^54 + b^52 + b^51 - b^50 + 2*b^49 - b^48 + 2*b^47 - b^46 + b^45 + b^42 + b^40 + b^38 + b^36 + b^34 + b^32 - b^28 - b^26 - b^24 - b^22 - b^20 - b^18 - b^16 - b^14 - b^12 - b^10 - b^8 - b^6 - b^4 - b^2) * hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem excludeV : zOne ≠ 0 ∧ ¬ Represents V zOne := by
  let E : 𝓞 T := -betaInt^56 - 3*betaInt^54 - 2*betaInt^53 - 5*betaInt^52 - 5*betaInt^51 - 2*betaInt^50 - 10*betaInt^49 - betaInt^48 - 10*betaInt^47 - 3*betaInt^46 - 8*betaInt^45 - 10*betaInt^44 - betaInt^43 - 15*betaInt^42 - betaInt^41 - 13*betaInt^40 - 6*betaInt^39 - 9*betaInt^38 - 14*betaInt^37 - 4*betaInt^36 - 18*betaInt^35 - 6*betaInt^34 - 16*betaInt^33 - 10*betaInt^32 - 14*betaInt^31 - 14*betaInt^30 - 13*betaInt^29 - 14*betaInt^28 - 13*betaInt^27 - 12*betaInt^26 - 11*betaInt^25 - 11*betaInt^24 - 8*betaInt^23 - 12*betaInt^22 - 6*betaInt^21 - 10*betaInt^20 - 8*betaInt^19 - 6*betaInt^18 - 10*betaInt^17 - 2*betaInt^16 - 13*betaInt^15 + betaInt^14 - 13*betaInt^13 + betaInt^12 - 11*betaInt^11 + betaInt^10 - 9*betaInt^9 + betaInt^8 - 7*betaInt^7 + betaInt^6 - 5*betaInt^5 + betaInt^4 - 3*betaInt^3 + betaInt^2 - betaInt
  apply reduce V zOne 117 (by decide) V_obstruction (valZV)
    (b^57 + 2*b^56 + b^55 + 2*b^54 + 2*b^52 + b^51 + 2*b^49 + 2*b^47 + b^45 + b^44 + 2*b^42 + 2*b^40 + 2*b^38 + 2*b^36 + 2*b^34 + 2*b^32 + b^30 + 1) (b^56 + b^54 + b^52 + b^49 + b^47 + b^45 + b^42 + b^40 + b^38 + b^36 + b^34 + b^32 + b^30) _ (unit_poly E)
  rw [expansionV]
  simp only [E, V, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl]
  exact certV b bp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem expansionW : zTwo = 2*β^58 + 2*β^56 + 2*β^54 + 2*β^50 + 2*β^46 + 2*β^42 + 2*β^40 + 2*β^38 + 2*β^34 + 2*β^32 + 2*β^30 + 2*β^26 + 2*β^24 + 2*β^22 + 2*β^18 + 2*β^14 + 2*β^10 + 2*β^8 + 2*β^6 + 2*β^2 + 1 := by
  norm_num [zTwo, Finset.sum_range_succ]
  norm_num [Nat.even_iff,
    valMask 1 0 (by decide) (by decide) (by decide),
    valMask 2 1 (by decide) (by decide) (by decide),
    valMask 3 0 (by decide) (by decide) (by decide),
    valMask 4 2 (by decide) (by decide) (by decide),
    valMask 5 0 (by decide) (by decide) (by decide),
    valMask 6 1 (by decide) (by decide) (by decide),
    valMask 7 0 (by decide) (by decide) (by decide),
    valMask 8 3 (by decide) (by decide) (by decide),
    valMask 9 0 (by decide) (by decide) (by decide),
    valMask 10 1 (by decide) (by decide) (by decide),
    valMask 11 0 (by decide) (by decide) (by decide),
    valMask 12 2 (by decide) (by decide) (by decide),
    valMask 13 0 (by decide) (by decide) (by decide),
    valMask 14 1 (by decide) (by decide) (by decide),
    valMask 15 0 (by decide) (by decide) (by decide),
    valMask 16 4 (by decide) (by decide) (by decide),
    valMask 17 0 (by decide) (by decide) (by decide),
    valMask 18 1 (by decide) (by decide) (by decide),
    valMask 19 0 (by decide) (by decide) (by decide),
    valMask 20 2 (by decide) (by decide) (by decide),
    valMask 21 0 (by decide) (by decide) (by decide),
    valMask 22 1 (by decide) (by decide) (by decide),
    valMask 23 0 (by decide) (by decide) (by decide),
    valMask 24 3 (by decide) (by decide) (by decide),
    valMask 25 0 (by decide) (by decide) (by decide),
    valMask 26 1 (by decide) (by decide) (by decide),
    valMask 27 0 (by decide) (by decide) (by decide),
    valMask 28 2 (by decide) (by decide) (by decide),
    valMask 29 0 (by decide) (by decide) (by decide)]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 22000000 in
theorem certW {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    (2*b^58 + 2*b^56 + 2*b^54 + 2*b^50 + 2*b^46 + 2*b^42 + 2*b^40 + 2*b^38 + 2*b^34 + 2*b^32 + 2*b^30 + 2*b^26 + 2*b^24 + 2*b^22 + 2*b^18 + 2*b^14 + 2*b^10 + 2*b^8 + 2*b^6 + 2*b^2 + 1) -
    ((b^58 + b^56 + b^55 + 2*b^53 + b^52 + b^51 + b^49 + b^48 + b^47 + b^46 + b^45 + b^44 + 2*b^42 + b^41 + b^40 + b^39 + 2*b^38 + 2*b^37 + b^36 + b^35 + b^34 + 2*b^33 + b^30 + 1)^2 - ((b^32 + b^5 + 1)*(b^58 - b^30 + b - 1))*(b^53 + b^52 + b^51 + b^48 + b^47 + b^45 + b^44 + b^42 + b^39 + b^38 + b^37 + b^35 + b^34 + b^33 + b^30)^2) =
    b^117*(1+b*(2*b^58 - 3*b^57 + b^56 - 4*b^52 - 2*b^50 - 7*b^48 - 3*b^47 + b^46 - 5*b^45 + b^44 - 4*b^43 - 2*b^42 - 6*b^41 - 5*b^39 - 5*b^38 + b^37 - 9*b^36 - 2*b^35 - 9*b^34 - 9*b^33 - 4*b^32 - 5*b^31 - 10*b^30 - 4*b^29 - 3*b^28 - 10*b^27 - 7*b^25 - 3*b^24 - 6*b^23 - 3*b^22 - 6*b^21 - 6*b^20 - b^19 - 7*b^18 + 2*b^17 - 13*b^16 - 6*b^15 - 6*b^13 - 3*b^12 - 3*b^11 + 2*b^10 - 5*b^9 + 2*b^8 - 7*b^7 - 3*b^6 + 8*b^5 - 5*b^4 - b^3 + 3*b^2 - 2*b)) := by
  linear_combination (b^137 + 2*b^136 + 3*b^135 + 2*b^134 + b^133 + 2*b^132 + 4*b^131 + 4*b^130 + 4*b^129 + 4*b^128 + 5*b^127 + 6*b^126 + 3*b^125 + 4*b^124 + 6*b^123 + 6*b^122 + 9*b^121 + 8*b^120 + 5*b^119 + 8*b^118 + 10*b^117 + 11*b^116 + 6*b^115 + 8*b^114 + 10*b^113 + 10*b^112 + 10*b^111 + 7*b^110 + 10*b^109 + 9*b^108 + 11*b^107 + 8*b^106 + 6*b^105 + 13*b^104 + 10*b^103 + 10*b^102 + 6*b^101 + 13*b^100 + 10*b^99 + 10*b^98 + 11*b^97 + 7*b^96 + 16*b^95 + 13*b^94 + 11*b^93 + 10*b^92 + 14*b^91 + 15*b^90 + 15*b^89 + 11*b^88 + 9*b^87 + 20*b^86 + 12*b^85 + 11*b^84 + 10*b^83 + 14*b^82 + 12*b^81 + 11*b^80 + 12*b^79 + 8*b^78 + 13*b^77 + 9*b^76 + 12*b^75 + 9*b^74 + 5*b^73 + 12*b^72 + 8*b^71 + 6*b^70 + 3*b^69 + 6*b^68 + 5*b^67 + 2*b^66 + b^65 + b^64 + 3*b^63 - b^61 + b^60 + b^55 - b^54 + 2*b^53 + b^52 + b^51 - b^50 + b^49 + b^48 + b^47 + b^45 + b^44 + b^42 + b^41 + b^39 + b^38 + 2*b^37 + b^36 + b^35 + 2*b^33 - b^32 - b^26 - b^24 - b^22 - b^18 - b^14 - b^10 - b^8 - b^6 - b^2) * hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem excludeW : zTwo ≠ 0 ∧ ¬ Represents W zTwo := by
  let E : 𝓞 T := 2*betaInt^58 - 3*betaInt^57 + betaInt^56 - 4*betaInt^52 - 2*betaInt^50 - 7*betaInt^48 - 3*betaInt^47 + betaInt^46 - 5*betaInt^45 + betaInt^44 - 4*betaInt^43 - 2*betaInt^42 - 6*betaInt^41 - 5*betaInt^39 - 5*betaInt^38 + betaInt^37 - 9*betaInt^36 - 2*betaInt^35 - 9*betaInt^34 - 9*betaInt^33 - 4*betaInt^32 - 5*betaInt^31 - 10*betaInt^30 - 4*betaInt^29 - 3*betaInt^28 - 10*betaInt^27 - 7*betaInt^25 - 3*betaInt^24 - 6*betaInt^23 - 3*betaInt^22 - 6*betaInt^21 - 6*betaInt^20 - betaInt^19 - 7*betaInt^18 + 2*betaInt^17 - 13*betaInt^16 - 6*betaInt^15 - 6*betaInt^13 - 3*betaInt^12 - 3*betaInt^11 + 2*betaInt^10 - 5*betaInt^9 + 2*betaInt^8 - 7*betaInt^7 - 3*betaInt^6 + 8*betaInt^5 - 5*betaInt^4 - betaInt^3 + 3*betaInt^2 - 2*betaInt
  apply reduce W zTwo 117 (by decide) W_obstruction (valZW)
    (b^58 + b^56 + b^55 + 2*b^53 + b^52 + b^51 + b^49 + b^48 + b^47 + b^46 + b^45 + b^44 + 2*b^42 + b^41 + b^40 + b^39 + 2*b^38 + 2*b^37 + b^36 + b^35 + b^34 + 2*b^33 + b^30 + 1) (b^53 + b^52 + b^51 + b^48 + b^47 + b^45 + b^44 + b^42 + b^39 + b^38 + b^37 + b^35 + b^34 + b^33 + b^30) _ (unit_poly E)
  rw [expansionW]
  simp only [E, W, map_add, map_mul, map_sub, map_pow,
    map_one, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl]
  exact certW b bp

end LocalTests
end F559Curve
end

/- Adapted from Anon16Fermat5p37 Parts 10Units, 10Quad, 10Norm and 10Global.
   Reuse the quadratic trace and parity lemmas. Redo the rank counts in
   degrees 59 and 118, then separate the three nonzero twists at 5. -/
noncomputable section
namespace F559Curve.UnitDescent
open NumberField NumberField.Units IsDedekindDomain QuadraticAlgebra InfinitePlace
open scoped NumberField WithZero
open F537Curve.UnitDescent

theorem count_bound {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    (i : A →* B) (n : B →* A) (hi : ∃ u, i u = 1 ∧ u ≠ 1)
    (hn : n.ker ≤ i.range) (hA : Nat.card A = 2^30) (hB : 2^59 ≤ Nat.card B) :
    Function.Surjective n ∧ Nat.card B = 2^59 := by
  obtain ⟨u,hu,hne⟩ := hi
  let : Nontrivial i.ker := ⟨⟨⟨u,hu⟩,1, fun e => hne (congrArg Subtype.val e)⟩⟩
  have h2 : 2 ≤ Nat.card i.ker := by
    let := Fintype.ofFinite i.ker
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hi' := Nat.mul_le_mul_right (Nat.card i.range) h2
  rw [cardinality, hA] at hi'
  have hk : Nat.card n.ker ≤ Nat.card i.range :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hn) (Subgroup.inclusion_injective hn)
  have hk' : Nat.card n.ker ≤ 2^29 := by omega
  have hk'' := Nat.mul_le_mul_right (Nat.card n.range) hk'
  rw [cardinality] at hk''
  have hr := Nat.card_le_card_of_injective (fun x : n.range => (x:A)) Subtype.val_injective
  rw [hA] at hr
  refine ⟨?_,by omega⟩
  intro x
  obtain ⟨y,hy⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun a : n.range => (a:A)) Subtype.val_injective (by rw [hA]; omega)).2 x
  exact hy ▸ y.property

theorem bound_kernel {A B : Type*} [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    (i : A →* B) (n : B →* A) (hi : ∃ u, i u = 1 ∧ u ≠ 1)
    (hn : ∀ x ∈ n.ker, x ∉ i.range → ∀ y ∈ n.ker, y ∉ i.range → x*y ∈ i.range)
    (hA : Nat.card A = 2^30) (hB : 2^60 ≤ Nat.card B) :
    Function.Surjective n := by
  classical
  obtain ⟨u,hu,hne⟩ := hi
  let : Nontrivial i.ker := ⟨⟨⟨u,hu⟩,1, fun e => hne (congrArg Subtype.val e)⟩⟩
  have h2 : 2 ≤ Nat.card i.ker := by
    let := Fintype.ofFinite i.ker
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hi' := Nat.mul_le_mul_right (Nat.card i.range) h2
  rw [cardinality, hA] at hi'
  have hk : Nat.card n.ker ≤ 2 * Nat.card i.range := by
    by_cases h : n.ker ≤ i.range
    · have := Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
      omega
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h
    let f (x : n.ker) : Bool × i.range :=
      if hx : (x:B) ∈ i.range then (true, ⟨x,hx⟩) else
        (false,⟨z*(x:B),hn z hz hz' x x.property hx⟩)
    have hf : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      split_ifs at hxy <;> simp_all only [Prod.mk.injEq, Subtype.mk.injEq,
        mul_right_inj, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
        Subtype.val_inj]
    simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool] using
      Nat.card_le_card_of_injective f hf
  have hk' : Nat.card n.ker ≤ 2^30 := by omega
  have hk'' := Nat.mul_le_mul_right (Nat.card n.range) hk'
  rw [cardinality] at hk''
  intro x
  obtain ⟨y,hy⟩ := (Function.Injective.bijective_of_nat_card_le
    (f := fun a : n.range => (a:A)) Subtype.val_injective (by rw [hA]; omega)).2 x
  exact hy ▸ y.property

variable {K : Type*} [Field K] [NumberField K] {a : K} [Fact (¬ IsSquare a)]
local instance quadNumberFieldN : NumberField (Q a) := NumberField.of_module_finite K (Q a)

theorem card_base (h : Module.finrank ℚ K = 59) (hr : nrRealPlaces K = 1) :
    Nat.card (UC K) = 2^30 := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : nrRealPlaces K + nrComplexPlaces K = 30 := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces, h']

theorem count_real (h : Module.finrank ℚ K = 118) :
    2^59 ≤ Nat.card (UC K) ∧ (Nat.card (UC K) = 2^59 → ¬ 0 < nrRealPlaces K) := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : 59 ≤ nrRealPlaces K + nrComplexPlaces K := by omega
  have h'' : 0 < nrRealPlaces K → 59 < nrRealPlaces K + nrComplexPlaces K := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) h',
    fun he hp => (Nat.pow_lt_pow_right (by decide : 1 < 2) (h'' hp)).ne he.symm⟩

omit [Fact (¬ IsSquare a)] in
theorem degree_double (h : Module.finrank ℚ K = 59) :
    Module.finrank ℚ (Q a) = 118 := by
  rw [← Module.finrank_mul_finrank ℚ K (Q a), h, finrank_eq_two]

theorem real_impossible (hr : nrRealPlaces K = 1)
    (hs : Function.Surjective (onClasses (down a))) (hk : Module.finrank ℚ K = 59)
    (he : Nat.card (UC (Q a)) = 2^59) : False := by
  classical
  obtain ⟨z,hz⟩ := neg_norm hs
  have hr' : 0 < nrRealPlaces K := Nat.zero_lt_one.trans_eq hr.symm
  obtain ⟨v,hv'⟩ := Fintype.card_pos_iff.mp hr'
  exact (count_real (K := Q a) (degree_double (a := a) hk)).2 he
    (real_of_neg_norm (embedding_of_isReal hv') z hz)

theorem unit_bound (a : K) [Fact (¬ IsSquare a)]
    (hcap : ∃ u, onClasses (incl a) u = 1 ∧ u ≠ 1)
    (hker : (onClasses (down a)).ker ≤ (onClasses (incl a)).range)
    (hA : Nat.card (UC K) = 2^30)
    (hL : 2^59 ≤ Nat.card (UC (Q a))) :
    Function.Surjective (onClasses (down a)) ∧ Nat.card (UC (Q a)) = 2^59 :=
  @count_bound (UC K) (UC (Q a)) (inferInstance) (inferInstance)
    (finite_uc K) (finite_uc (Q a)) (onClasses (incl a)) (onClasses (down a)) hcap hker hA hL

theorem descent (hc : Odd (classNumber K)) (ha : a ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      IsSquare (algebraMap K (v.adicCompletion K) a))
    (hk : Module.finrank ℚ K = 59) (hr : nrRealPlaces K = 1) : False := by
  have hA := card_base hk hr
  have hL := (count_real (K := Q a) (degree_double (a := a) hk)).1
  have aux := unit_bound a (cap hc ha hv) (kernel (a := a) hc hv hd) hA hL
  exact real_impossible (a := a) hr aux.1 hk aux.2

theorem lower (h : Module.finrank ℚ K = 118) (hr : 0 < nrRealPlaces K) :
    2^60 ≤ Nat.card (UC K) := by
  have hh := card_add_two_mul_card_eq_rank K
  have h' : 60 ≤ nrRealPlaces K + nrComplexPlaces K := by omega
  rw [uc_card, card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h'

theorem full_norm (hc : Odd (classNumber K)) (ha : a ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K a))
    (hd : ∀ v w : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      (2:𝓞 K) ∈ w.asIdeal → v = w)
    (hk : Module.finrank ℚ K = 59) (hr : nrRealPlaces K = 1)
    (φ : K →+* ℝ) (hp : 0 < φ a) :
    Function.Surjective (onClasses (down a)) := by
  have hA := card_base hk hr
  have hL := lower (K := Q a) (degree_double (a := a) hk) (real_of_pos φ hp)
  exact @bound_kernel (UC K) (UC (Q a)) (inferInstance) (inferInstance)
    (finite_uc K) (finite_uc (Q a)) (onClasses (incl a)) (onClasses (down a))
    (cap hc ha hv) (two_cosets hc hv hd) hA hL

theorem represent_units (hc : Odd (classNumber K)) {t : K} (ht : t ≠ 0)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K t))
    (hd : ∀ v w : HeightOneSpectrum (𝓞 K), (2:𝓞 K) ∈ v.asIdeal →
      (2:𝓞 K) ∈ w.asIdeal → v = w)
    (hk : Module.finrank ℚ K = 59) (hr : nrRealPlaces K = 1)
    (φ : K →+* ℝ) (hp : 0 < φ t)
    (u : (𝓞 K)ˣ) : ∃ x y : K, x^2 - t*y^2 = (u:K) := by
  by_cases h : IsSquare t
  · obtain ⟨r,hr⟩ := h
    have hr0 : r ≠ 0 := fun he => ht (by rw [hr, he, zero_mul])
    refine ⟨((u:K)+1)/2, ((u:K)-1)/(2*r), ?_⟩
    rw [hr]
    field_simp
    ring
  let : Fact (¬ IsSquare t) := ⟨h⟩
  exact norm_rep (full_norm hc ht hv hd hk hr φ hp) u

end F559Curve.UnitDescent

namespace F559Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

open InfinitePlace in
theorem one_real : nrRealPlaces T = 1 := by
  classical
  have h : 0 < nrRealPlaces T :=
    nrRealPlaces_pos_of_odd_finrank (by rw [dim]; exact ⟨29,rfl⟩)
  apply le_antisymm _ h
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  rintro ⟨v,hv⟩ ⟨w,hw⟩
  have he : embedding_of_isReal hv = embedding_of_isReal hw := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    apply (show Odd (59:ℕ) from ⟨29,rfl⟩).strictMono_pow.injective
    change embedding_of_isReal hv θ ^ 59 = embedding_of_isReal hw θ ^ 59
    rw [← map_pow, ← map_pow, theta_pow]
    simp only [map_neg, map_div₀, map_pow, map_ofNat]
  apply Subtype.ext
  apply embedding_injective
  apply RingHom.ext
  intro x
  exact (embedding_of_isReal_apply hv x).symm.trans
    ((congrArg (fun g : T →+* ℝ => (g x : ℂ)) he).trans (embedding_of_isReal_apply hw x))

theorem only_dyadic (p : HeightOneSpectrum (𝓞 T)) (hp : (2:𝓞 T) ∈ p.asIdeal) :
    dyadic = p := by
  apply HeightOneSpectrum.ext
  apply dyadic.isMaximal.eq_of_le p.isPrime.ne_top
  change Ideal.span {betaInt} ≤ p.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  exact p.isPrime.mem_of_pow_mem 59 (by rw [betaInt_pow]; exact hp)

/-- A norm class can be divided by another nonzero norm class. -/
theorem Represents.div {t x y : T} (hx : Represents t x) (hy : Represents t y) (hy0 : y ≠ 0) :
    Represents t (x/y) := by
  obtain ⟨u,v,hu⟩ := hx
  obtain ⟨w,z,hw⟩ := hy
  have hn := (map_ne_zero_iff loc loc.injective).mpr hy0
  refine ⟨(u*w+loc t*v*z)/loc y, (u*z+v*w)/loc y, ?_⟩
  rw [map_div₀, div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_div_iff
    (pow_ne_zero 2 hn) hn, ← hw, ← hu]
  ring

theorem unramified_square (hc : Odd (NumberField.classNumber T))
    (a : T) (ha : a ≠ 0) (hn : IsSquare (Algebra.norm ℚ a))
    (hv : ∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a))
    (hd : IsSquare (loc a)) : IsSquare a := by
  have _ := hn
  by_contra h
  let : Fact (¬ IsSquare a) := ⟨h⟩
  apply UnitDescent.descent hc ha hv _ dim one_real
  intro p hp
  rw [← only_dyadic p hp]
  exact hd


def EvenAtAll (a : T) := ∀ p : HeightOneSpectrum (𝓞 T), IsSquare (p.valuation T a)

def PositiveTest (t : T) := (∀ φ : T →+* ℝ, 0 < φ t) ∧ EvenAtAll t

def Test (t : T) : Prop := ∀ a : T, a ≠ 0 → EvenAtAll a → Represents t a

theorem test_of_positive (hc : Odd (classNumber T)) {t : T} (htest : PositiveTest t) : Test t := by
  classical
  obtain ⟨v,hv⟩ := Fintype.card_pos_iff.mp (show 0 < InfinitePlace.nrRealPlaces T by rw [one_real]; decide)
  let φ := InfinitePlace.embedding_of_isReal hv
  have ht : t ≠ 0 := fun he => (htest.1 φ).ne' (by rw [he, map_zero])
  intro a ha he
  obtain ⟨u,x,hx⟩ := F537Curve.UnitDescent.split_unit hc ha he
  obtain ⟨y,z,hy⟩ := UnitDescent.represent_units hc ht htest.2
    (fun p q h₁ h₂ => (only_dyadic p h₁).symm.trans (only_dyadic q h₂)) dim one_real φ (htest.1 φ) u
  refine ⟨loc (y*x),loc (z*x), ?_⟩
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, hx, ← hy]
  congr 1
  ring

theorem Represents.mul {t x y : T} (hx : Represents t x) (hy : Represents t y) :
    Represents t (x*y) := by
  obtain ⟨u,v,hu⟩ := hx
  obtain ⟨w,z,hw⟩ := hy
  refine ⟨u*w + loc t*v*z, u*z+v*w, ?_⟩
  rw [map_mul, ← hu, ← hw]
  ring

/- The two classes with a degree-one factor differ by δ, whose odd
   valuations are at both primes of degree 29. -/
def δ : T := 5*(1+β^2)

def Covers (e : T) : Prop :=
  ∀ a : T, a ≠ 0 → EvenOutside a → IsSquare (Algebra.norm ℚ a) →
    EvenAtAll a ∨ EvenAtAll (a*δ) ∨ EvenAtAll (a*e) ∨ EvenAtAll (a*(δ*e))

structure Twist (d : T) : Prop where
  ne : d ≠ 0
  third : Represents V d
  product : Represents W d
  detect : ¬ Represents U d ∨ ¬ Represents Uaux d

theorem Twist.apply {d a : T} (h : Twist d) (ha : a ≠ 0) (had : EvenAtAll (a*d))
    (hu : Test U) (hb : Test Uaux) (hv : Test V) (hw : Test W) :
    Represents V a ∧ Represents W a ∧ (IsSquare (loc a) → EvenAtAll a) := by
  have hn := mul_ne_zero ha h.ne
  refine ⟨?_,?_,fun hs => ?_⟩
  · simpa only [mul_div_cancel_right₀ _ h.ne] using (hv _ hn had).div h.third h.ne
  · simpa only [mul_div_cancel_right₀ _ h.ne] using (hw _ hn had).div h.product h.ne
  have hd (t : T) (ht : Test t) : Represents t d := by
    simpa only [mul_div_cancel_left₀ _ ha] using (ht _ hn had).div (of_local_square hs) ha
  exact False.elim (h.detect.elim (fun h' => h' (hd _ hu)) (fun h' => h' (hd _ hb)))

end F559Curve
end
/- Integral square factors for the four tests. Certify both divisions
   separately to keep multiplication of dense polynomials out of the proof. -/
noncomputable section
namespace F559Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem PositiveTest.mul {a b : T} (ha : PositiveTest a) (hb : PositiveTest b) :
    PositiveTest (a*b) := by
  refine ⟨fun φ => by rw [map_mul]; exact mul_pos (ha.1 φ) (hb.1 φ), fun p => ?_⟩
  rw [map_mul]
  exact (ha.2 p).mul (hb.2 p)

theorem from_divisions (t : 𝓞 T) (hp : ∀ φ : T →+* ℝ, 0 < φ (t:T))
    (h : ∃ u v s : 𝓞 T, t = u*s^2 ∧ t*v = s^2) : PositiveTest (t:T) := by
  classical
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp (show 0 < InfinitePlace.nrRealPlaces T by rw [one_real]; decide)
  have ht : t ≠ 0 := fun h0 => (hp (InfinitePlace.embedding_of_isReal hw)).ne' (by simp [h0])
  obtain ⟨u,v,s,he,hv⟩ := h
  have hu : u*v=1 := by
    apply mul_left_cancel₀ ht
    rw [mul_one,mul_left_comm,hv,← he]
  let e : (𝓞 T)ˣ := ⟨u,v,hu,(mul_comm _ _).trans hu⟩
  refine ⟨hp,fun p => ?_⟩
  rw [he,RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow,map_mul,map_pow,
    show p.valuation T (algebraMap (𝓞 T) T u) = 1 from F537Curve.UnitDescent.val_unit p e,one_mul]
  exact IsSquare.sq _

theorem beta_large (φ : T →+* ℝ) : 1 < φ β := by
  apply (show Odd (59:ℕ) from ⟨29,rfl⟩).strictMono_pow.lt_iff_lt.mp
  rw [← map_pow,beta_pow,map_ofNat,one_pow]
  norm_num

def fourth : T := β^58 - β^30 + β - 1

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
theorem divideU {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    ∃ u v s : R, b^32 + b^5 + 1 = u*s^2 ∧ (b^32 + b^5 + 1)*v = s^2 := by
  refine ⟨14*b^58 - b^57 - 14*b^56 + 2*b^55 + 14*b^54 - 3*b^53 - 14*b^52 + 4*b^51 + 14*b^50 - 5*b^49 - 14*b^48 + 6*b^47 + 14*b^46 - 7*b^45 - 14*b^44 + 8*b^43 + 14*b^42 - 9*b^41 - 14*b^40 + 10*b^39 + 14*b^38 - 11*b^37 - 14*b^36 + 12*b^35 + 14*b^34 - 13*b^33 - 14*b^32 + 14*b^31 + 14*b^30 - 15*b^29 - 13*b^28 + 16*b^27 + 12*b^26 - 17*b^25 - 11*b^24 + 18*b^23 + 10*b^22 - 19*b^21 - 9*b^20 + 20*b^19 + 8*b^18 - 21*b^17 - 7*b^16 + 22*b^15 + 6*b^14 - 23*b^13 - 5*b^12 + 24*b^11 + 4*b^10 - 25*b^9 - 3*b^8 + 26*b^7 + 2*b^6 - 27*b^5 - b^4 + 28*b^3 - 28*b + 1, b^56 + b^55 + b^54 + 2*b^53 + b^52 + 2*b^51 + b^50 + b^49 - b^46 - b^45 - b^44 - 2*b^43 - b^42 - 2*b^41 - b^40 - b^39 + b^36 + b^35 + b^34 + 2*b^33 + b^32 + 2*b^31 + b^30 + b^29 - 2*b^26 - b^25 - 3*b^24 - 2*b^23 - 2*b^22 - 2*b^21 - b^20 - b^19 + 2*b^16 + b^15 + 3*b^14 + 2*b^13 + 2*b^12 + 2*b^11 + b^10 + b^9 - 2*b^6 - b^5 - 3*b^4 - 2*b^3 - 2*b^2 - 2*b - 1, b^2 + 1, ?_, ?_⟩
  · linear_combination (-14*b^3 + b^2 - 14*b) * hb
  · linear_combination (b^29 + b^28 + b^27 + 2*b^26 + b^25 + 2*b^24 + b^23 + b^22 - b^19 - b^18 - b^17 - 2*b^16 - b^15 - 2*b^14 - b^13 - b^12 + b^9 + b^8 + b^7 + 2*b^6 + b^5 + 2*b^4 + b^3 + 2*b^2 + b + 1) * hb

theorem testU : PositiveTest U := by
  have eq : U = algebraMap (𝓞 T) T (betaInt^32 + betaInt^5 + 1) := by
    simp only [U,map_add,map_one,map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
  rw [eq]
  apply from_divisions _ _ (divideU betaInt betaInt_pow)
  intro φ
  rw [RingOfIntegers.coe_eq_algebraMap,←eq]
  have h := beta_large φ
  have h0 : 0 < φ β := zero_lt_one.trans h
  simp only [U, map_add, map_pow, map_one]
  positivity

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
theorem divideUaux {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    ∃ u v s : R, b^3 + b^2 - b - 1 = u*s^2 ∧ (b^3 + b^2 - b - 1)*v = s^2 := by
  refine ⟨b - 1, b^58 + b^57 + b^56 + b^55 + b^54 + b^53 + b^52 + b^51 + b^50 + b^49 + b^48 + b^47 + b^46 + b^45 + b^44 + b^43 + b^42 + b^41 + b^40 + b^39 + b^38 + b^37 + b^36 + b^35 + b^34 + b^33 + b^32 + b^31 + b^30 + b^29 + b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19 + b^18 + b^17 + b^16 + b^15 + b^14 + b^13 + b^12 + b^11 + b^10 + b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1, b + 1, ?_, ?_⟩
  · ring
  · linear_combination (b^2 + 2*b + 1) * hb

theorem testUaux : PositiveTest Uaux := by
  have eq : Uaux = algebraMap (𝓞 T) T (betaInt^3 + betaInt^2 - betaInt - 1) := by
    simp only [Uaux,map_add,map_sub,map_one,map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
  rw [eq]
  apply from_divisions _ _ (divideUaux betaInt betaInt_pow)
  intro φ
  rw [RingOfIntegers.coe_eq_algebraMap,←eq]
  have h := beta_large φ
  have h0 : 0 < φ β := zero_lt_one.trans h
  simp only [Uaux, map_add, map_sub, map_pow, map_one]
  convert mul_pos (sub_pos.mpr h) (show 0 < (φ β + 1)^2 by positivity) using 1
  ring

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
theorem divideV {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    ∃ u v s : R, b^4 - b^3 + b - 1 = u*s^2 ∧ (b^4 - b^3 + b - 1)*v = s^2 := by
  refine ⟨-2*b^58 + 2*b^57 - 2*b^56 + 2*b^55 - 2*b^54 + 2*b^53 - 2*b^52 + 2*b^51 - 2*b^50 + 2*b^49 - 2*b^48 + 2*b^47 - 2*b^46 + 2*b^45 - 2*b^44 + 2*b^43 - 2*b^42 + 2*b^41 - 2*b^40 + 2*b^39 - 2*b^38 + 2*b^37 - 2*b^36 + 2*b^35 - 2*b^34 + 2*b^33 - 2*b^32 + 2*b^31 - 2*b^30 + 2*b^29 - 2*b^28 + 2*b^27 - 2*b^26 + 2*b^25 - 2*b^24 + 2*b^23 - 2*b^22 + 2*b^21 - 2*b^20 + 2*b^19 - 2*b^18 + 2*b^17 - 2*b^16 + 2*b^15 - 2*b^14 + 2*b^13 - 2*b^12 + 2*b^11 - 2*b^10 + 2*b^9 - 2*b^8 + 2*b^7 - 2*b^6 + 2*b^5 - 2*b^4 + 2*b^3 - b^2 - b + 3, b^58 + b^57 + 2*b^56 + 3*b^55 + 3*b^54 + 2*b^53 + b^52 + b^51 + 2*b^50 + 3*b^49 + 3*b^48 + 2*b^47 + b^46 + b^45 + 2*b^44 + 3*b^43 + 3*b^42 + 2*b^41 + b^40 + b^39 + 2*b^38 + 3*b^37 + 3*b^36 + 2*b^35 + b^34 + b^33 + 2*b^32 + 3*b^31 + 3*b^30 + 2*b^29 + b^28 + b^27 + 2*b^26 + 3*b^25 + 3*b^24 + 2*b^23 + b^22 + b^21 + 2*b^20 + 3*b^19 + 3*b^18 + 2*b^17 + b^16 + b^15 + 2*b^14 + 3*b^13 + 3*b^12 + 2*b^11 + b^10 + b^9 + 2*b^8 + 3*b^7 + 3*b^6 + 2*b^5 + b^4 + b^3 + 2*b^2 + 3*b + 3, b + 1, ?_, ?_⟩
  · linear_combination (2*b + 2) * hb
  · linear_combination (b^3 + b + 2) * hb

theorem testV : PositiveTest V := by
  have eq : V = algebraMap (𝓞 T) T (betaInt^4 - betaInt^3 + betaInt - 1) := by
    simp only [V,map_add,map_sub,map_one,map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
  rw [eq]
  apply from_divisions _ _ (divideV betaInt betaInt_pow)
  intro φ
  rw [RingOfIntegers.coe_eq_algebraMap,←eq]
  have h := beta_large φ
  have h0 : 0 < φ β := zero_lt_one.trans h
  simp only [V, map_add, map_sub, map_pow, map_one]
  convert mul_pos (sub_pos.mpr h) (show 0 < ((φ β)^3+1) by positivity) using 1
  ring

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
theorem dividefourth {R : Type*} [CommRing R] (b : R) (hb : b^59 = 2) :
    ∃ u v s : R, b^58 - b^30 + b - 1 = u*s^2 ∧ (b^58 - b^30 + b - 1)*v = s^2 := by
  refine ⟨b^30 + b + 1, b^57 - b^55 + b^53 - b^51 + b^49 - b^47 + b^45 - b^43 + b^41 - b^39 + b^37 - b^35 + b^33 - b^31 + b^29 - b^28 - b^27 + b^26 + b^25 - b^24 - b^23 + b^22 + b^21 - b^20 - b^19 + b^18 + b^17 - b^16 - b^15 + b^14 + b^13 - b^12 - b^11 + b^10 + b^9 - b^8 - b^7 + b^6 + b^5 - b^4 - b^3 + b^2 + b - 1, b^29 - 1, ?_, ?_⟩
  · linear_combination (1 - b^29) * hb
  · linear_combination (b^56 - b^54 + b^52 - b^50 + b^48 - b^46 + b^44 - b^42 + b^40 - b^38 + b^36 - b^34 + b^32 - b^30 - b^27 + b^25 - b^23 + b^21 - b^19 + b^17 - b^15 + b^13 - b^11 + b^9 - b^7 + b^5 - b^3 + b) * hb

theorem testfourth : PositiveTest fourth := by
  have eq : fourth = algebraMap (𝓞 T) T (betaInt^58 - betaInt^30 + betaInt - 1) := by
    simp only [fourth,map_add,map_sub,map_one,map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
  rw [eq]
  apply from_divisions _ _ (dividefourth betaInt betaInt_pow)
  intro φ
  rw [RingOfIntegers.coe_eq_algebraMap,←eq]
  have h := beta_large φ
  have h0 : 0 < φ β := zero_lt_one.trans h
  simp only [fourth, map_add, map_sub, map_pow, map_one]
  exact sub_pos.mpr (by linarith [pow_lt_pow_right₀ h (show 30 < 58 by decide)])


theorem testW : PositiveTest W := testU.mul testfourth

namespace LocalTests
open WithZero

theorem delta_val : v (loc δ) = 1 := by
  rw [δ, map_mul, map_ofNat, map_add, map_one, map_pow, map_mul]
  have h5 : v (5:D) = 1 := by
    rw [show (5:D) = 1+2^2 by ring, ← bp]
    exact unit_add (by rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le small (by decide)) (by decide))
  rw [h5, one_mul]
  exact unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide))

theorem near_norm (d : T) (hd : v (loc d) = 1) (t : T) (x y : D) (e : 𝓞 T)
    (he : loc d - (x^2-loc t*y^2) = b^119*loc (e:T)) : Represents t d := by
  let z := loc d
  have hz : v z = 1 := hd
  have hz0 := v.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  let a := -(b*loc (e:T))/z
  have ha : v a < 1 := by
    dsimp only [a]
    rw [v.map_div, v.map_neg, hz, div_one, map_mul]
    exact (mul_le_of_le_one_right zero_le (int_bound e)).trans_lt small
  have h : IsSquare ((x^2-loc t*y^2)/z) := by
    have h75 : b^119 = 4*b := by
      rw [show b^119 = (b^59)^2*b by ring, bp]; ring
    rw [h75] at he
    convert F537Curve.DyadicLift.square ha using 1
    dsimp only [a]
    change z - _ = _ at he
    field_simp
    linear_combination -he
  obtain ⟨c,hc⟩ := h
  have hn : v (x^2-loc t*y^2) = 1 := by
    have h' : v (x^2-loc t*y^2-z) < v z := by
      rw [v.map_sub_swap, he, map_mul, map_pow, hz]
      exact (mul_le_of_le_one_right zero_le (int_bound e)).trans_lt
        (pow_lt_one₀ zero_le small (by decide))
    exact (v.map_eq_of_sub_lt h').trans hz
  have hc0 : c ≠ 0 := fun h0 => div_ne_zero (v.ne_zero_iff.mp (hn.trans_ne one_ne_zero)) hz0
    (by rw [hc,h0,zero_mul])
  refine ⟨x/c,y/c,?_⟩
  change _ = z
  rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 hc0),
    sq c, mul_comm z]
  exact (div_eq_iff hz0).mp hc

theorem near_delta (t : T) (x y : D) (e : 𝓞 T)
    (he : loc δ - (x^2-loc t*y^2) = b^119*loc (e:T)) : Represents t δ := by
  exact near_norm δ delta_val t x y e he

theorem U_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc U*y^2 = 1+b^113*r) : False := by
  apply norm_obstruction (loc U) (b^57) (b^54) (b^113) (1+b^27) (b^3) r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide))) hr
    (by rw [map_pow,pow_succ']; exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le small.le))
    (by rw [map_pow]; exact pow_le_one₀ zero_le small.le) _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [U, map_add, map_pow, map_one, b]; ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
theorem deltaV : Represents V δ := by
  let E : 𝓞 T := -betaInt^57 - betaInt^56 - 2*betaInt^55 - 3*betaInt^54 - 3*betaInt^53 - 2*betaInt^52 - 3*betaInt^51 - 3*betaInt^50 - 2*betaInt^49 - 5*betaInt^48 - 6*betaInt^47 - 9*betaInt^46 - 12*betaInt^45 - 11*betaInt^44 - 11*betaInt^43 - 10*betaInt^42 - 8*betaInt^41 - 9*betaInt^40 - 8*betaInt^39 - 7*betaInt^38 - 10*betaInt^37 - 12*betaInt^36 - 13*betaInt^35 - 13*betaInt^34 - 11*betaInt^33 - 9*betaInt^32 - 7*betaInt^31 - 5*betaInt^30 - 3*betaInt^29 - 2*betaInt^28 - betaInt^27 - betaInt^26 - 2*betaInt^25 - betaInt^21 - 2*betaInt^20 - 2*betaInt^19 - 2*betaInt^18 - 2*betaInt^17 - 2*betaInt^16 - 2*betaInt^15 - betaInt^14 + betaInt - 1
  apply near_delta V (b^58 + b^57 + b^56 + 2*b^55 + b^51 + 2*b^50 + 2*b^49 + 2*b^48 + 2*b^47 + 2*b^46 + 2*b^45 + b^44 + b^30 + b + 1) (b^56 + b^55 + b^50 + b^49 + b^48 + b^47 + b^46 + b^45 + b^44) E
  simp only [E, δ, V, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 59 = 2 := bp
  linear_combination ((loc β)^117 + (loc β)^116 + 2*(loc β)^115 + 3*(loc β)^114 + 3*(loc β)^113 + 2*(loc β)^112 + 3*(loc β)^111 + 3*(loc β)^110 + 2*(loc β)^109 + 5*(loc β)^108 + 6*(loc β)^107 + 9*(loc β)^106 + 12*(loc β)^105 + 11*(loc β)^104 + 11*(loc β)^103 + 10*(loc β)^102 + 8*(loc β)^101 + 9*(loc β)^100 + 8*(loc β)^99 + 7*(loc β)^98 + 10*(loc β)^97 + 12*(loc β)^96 + 13*(loc β)^95 + 13*(loc β)^94 + 11*(loc β)^93 + 9*(loc β)^92 + 7*(loc β)^91 + 5*(loc β)^90 + 3*(loc β)^89 + 2*(loc β)^88 + (loc β)^87 + (loc β)^86 + 2*(loc β)^85 + (loc β)^81 + 2*(loc β)^80 + 2*(loc β)^79 + 2*(loc β)^78 + 2*(loc β)^77 + 2*(loc β)^76 + 2*(loc β)^75 + (loc β)^74 - (loc β)^61 + (loc β)^60 + 2*(loc β)^58 + 2*(loc β)^57 + 3*(loc β)^56 + 2*(loc β)^55 + (loc β)^52 + 3*(loc β)^51 + 4*(loc β)^50 + 4*(loc β)^49 + 4*(loc β)^48 + 4*(loc β)^47 + 4*(loc β)^46 + 3*(loc β)^45 + (loc β)^44 + (loc β)^31 + (loc β)^30 - 2*(loc β)^2 + (loc β) - 2) * hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
theorem deltaW : Represents W δ := by
  let E : 𝓞 T := -2*betaInt^56 - betaInt^55 - betaInt^54 - 3*betaInt^53 - betaInt^52 - 4*betaInt^51 - 7*betaInt^50 - 2*betaInt^49 - 3*betaInt^48 - 7*betaInt^47 - betaInt^46 - 8*betaInt^45 - 4*betaInt^44 - 7*betaInt^43 - 3*betaInt^42 - 6*betaInt^41 - 2*betaInt^40 - 5*betaInt^39 - 2*betaInt^38 - 6*betaInt^37 + betaInt^36 - 3*betaInt^35 - betaInt^34 - 3*betaInt^32 + betaInt^31 - 4*betaInt^30 - betaInt^29 - 2*betaInt^28 - 2*betaInt^27 - 4*betaInt^26 - 5*betaInt^24 - 5*betaInt^23 + betaInt^22 - 3*betaInt^21 - 3*betaInt^20 + betaInt^19 - 3*betaInt^18 - betaInt^17 + betaInt^16 - betaInt^15 + 2*betaInt^14 - 2*betaInt^13 + 5*betaInt^12 - 3*betaInt^11 + 5*betaInt^10 - betaInt^9 + 5*betaInt^8 - 5*betaInt^7 + 7*betaInt^6 - 7*betaInt^5 + 7*betaInt^4 - 5*betaInt^3 + 5*betaInt^2 - betaInt + 2
  apply near_delta W (b^58 + 2*b^57 + b^56 + 2*b^54 + 2*b^53 + b^52 + 2*b^51 + b^50 + b^49 + b^48 + b^47 + b^46 + b^45 + b^44 + b^30 + b + 1) (b^57 + b^56 + b^54 + b^53 + b^52 + b^51 + b^50 + b^48 + b^46 + b^44) E
  simp only [E, δ, W, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 59 = 2 := bp
  linear_combination ((loc β)^145 + 2*(loc β)^144 + (loc β)^143 + 2*(loc β)^142 + 4*(loc β)^141 + 4*(loc β)^140 + 5*(loc β)^139 + 6*(loc β)^138 + 5*(loc β)^137 + 6*(loc β)^136 + 7*(loc β)^135 + 6*(loc β)^134 + 7*(loc β)^133 + 6*(loc β)^132 + 7*(loc β)^131 + 4*(loc β)^130 + 6*(loc β)^129 + 4*(loc β)^128 + 5*(loc β)^127 + 2*(loc β)^126 + 4*(loc β)^125 + 3*(loc β)^123 + 2*(loc β)^121 + (loc β)^119 + (loc β)^118 + (loc β)^117 + (loc β)^116 + 2*(loc β)^115 + 3*(loc β)^114 + 4*(loc β)^113 + 4*(loc β)^112 + 6*(loc β)^111 + 8*(loc β)^110 + 7*(loc β)^109 + 8*(loc β)^108 + 11*(loc β)^107 + 8*(loc β)^106 + 12*(loc β)^105 + 11*(loc β)^104 + 11*(loc β)^103 + 11*(loc β)^102 + 11*(loc β)^101 + 9*(loc β)^100 + 9*(loc β)^99 + 8*(loc β)^98 + 8*(loc β)^97 + 6*(loc β)^96 + 5*(loc β)^95 + 5*(loc β)^94 + 2*(loc β)^93 + 4*(loc β)^92 + (loc β)^91 + 3*(loc β)^90 + (loc β)^89 + 2*(loc β)^88 + 2*(loc β)^87 + (loc β)^86 + 2*(loc β)^84 + 2*(loc β)^83 + (loc β)^82 + 2*(loc β)^81 + (loc β)^80 + (loc β)^79 + (loc β)^78 + (loc β)^77 + (loc β)^76 + (loc β)^75 + (loc β)^74 - (loc β)^61 + (loc β)^60 + 3*(loc β)^58 + 3*(loc β)^57 + (loc β)^56 + 2*(loc β)^55 + 4*(loc β)^54 + 3*(loc β)^53 + 3*(loc β)^52 + 3*(loc β)^51 + 2*(loc β)^50 + 2*(loc β)^49 + 2*(loc β)^48 + 2*(loc β)^47 + 2*(loc β)^46 + 2*(loc β)^45 + (loc β)^44 + (loc β)^31 + (loc β)^30 - 2*(loc β)^2 + (loc β) - 2) * hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
theorem deltaU : ¬ Represents U δ := by
  let E : 𝓞 T := -betaInt^58 - betaInt^57 - 2*betaInt^56 - 2*betaInt^55 - betaInt^54 - betaInt^52 - 3*betaInt^51 - 2*betaInt^50 - 2*betaInt^49 - 3*betaInt^48 - 4*betaInt^47 - betaInt^46 - 2*betaInt^45 - betaInt^44 + betaInt^43 - 2*betaInt^42 - 3*betaInt^41 - betaInt^39 - 2*betaInt^38 - betaInt^35 - betaInt^32 - betaInt^30 - betaInt^29 - 2*betaInt^27 - 2*betaInt^26 - betaInt^25 - betaInt^23 + betaInt^22 + 2*betaInt^21 + 2*betaInt^20 + 2*betaInt^19 + 3*betaInt^18 + betaInt^17 + 2*betaInt^16 + betaInt^14 + 2*betaInt^12 + 2*betaInt^11 + 2*betaInt^10 + 2*betaInt^8 + betaInt^6 - betaInt^5 + betaInt^4 + betaInt^2 - betaInt - 2
  apply (reduce U δ 113 (by decide) U_obstruction delta_val
    (b^55 + b^54 + 2*b^52 + 2*b^51 + b^50 + b^48 + b^45 + b^42 + b^30 + b + 1) (b^52 + b^51 + b^50 + b^48 + b^42) _ (unit_poly E) ?_).2
  simp only [E, δ, U, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 59 = 2 := bp
  linear_combination ((loc β)^113 + (loc β)^112 + 2*(loc β)^111 + 2*(loc β)^110 + (loc β)^109 + (loc β)^107 + 3*(loc β)^106 + 2*(loc β)^105 + 2*(loc β)^104 + 3*(loc β)^103 + 4*(loc β)^102 + (loc β)^101 + 2*(loc β)^100 + (loc β)^99 - (loc β)^98 + 2*(loc β)^97 + 3*(loc β)^96 + (loc β)^94 + 2*(loc β)^93 + (loc β)^90 + (loc β)^87 + (loc β)^85 + (loc β)^84 + 2*(loc β)^82 + 2*(loc β)^81 + (loc β)^80 + (loc β)^78 + (loc β)^75 + (loc β)^72 - (loc β)^61 + (loc β)^60 - (loc β)^59 + (loc β)^56 + 2*(loc β)^55 + (loc β)^54 + 2*(loc β)^53 + 4*(loc β)^52 + 3*(loc β)^51 + (loc β)^50 + (loc β)^49 + (loc β)^48 + (loc β)^46 + (loc β)^45 + (loc β)^43 + (loc β)^42 + (loc β)^31 + (loc β)^30 - 2*(loc β)^2 + (loc β) - 2) * hb

end LocalTests

theorem twist_delta : Twist δ := by
  refine ⟨?_,LocalTests.deltaV, LocalTests.deltaW, Or.inl LocalTests.deltaU⟩
  intro h
  have he := LocalTests.delta_val
  rw [h,map_zero,map_zero] at he
  exact zero_ne_one he

end F559Curve
end

/- Polynomial equality certificates using the bounded substitution from
   Anon16Fermat5p43.CProof, adapted as in the degree-59 class computation. -/
namespace F559Curve.CheckFive
def base : Nat := 2^232
def modulus : Nat := base^59 - 2

def spread (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u % a + base * spread a n (u/a)

def offset (a : Nat) : Nat := a * ((base^59-1)/(base-1))


open Finset
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 59) :
     Enc b ((c:R)*b^i) ((c:Z)*(base:Z)^i) c.natAbs
 | add {x y : R} {u v : Z} {n m : ℕ} :
     Enc b x u n → Enc b y v m → Enc b (x+y) (u+v) (n+m)
 | weaken {x : R} {u : Z} {n m : ℕ} : Enc b x u n → n ≤ m → Enc b x u m

theorem Enc.num (b : R) (p : ℕ) : Enc b (p:R) (p:Z) p := by
  simpa using Enc.atom (b:=b) (p:ℤ) 0 (by decide)

theorem Enc.neg (h : Enc b x u n) : Enc b (-x) (-u) n := by
  induction h with
  | atom c i hi => simpa using Enc.atom (b:=b) (-c) i hi
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb
  | weaken _ h ih => exact ih.weaken h

theorem Enc.sub (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x-y) (u-v) (n+m) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem base_pow : (base:Z)^59 = 2 := by
  rw [← Nat.cast_pow,show base^59 = modulus+2 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^59 = 2) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (2*n*m) := by
  induction h with
  | add _ _ ha hc =>
    rw [add_mul,add_mul,mul_add,add_mul]
    exact ha.add hc
  | weaken _ hl ih => exact ih.weaken (by gcongr)
  | atom c i hi =>
    induction k with
    | add _ _ ha hc =>
      rw [mul_add,mul_add,mul_add]
      exact ha.add hc
    | weaken _ hl ih => exact ih.weaken (by gcongr)
    | atom d j hj =>
      rw [mul_mul_mul_comm,←pow_add,mul_mul_mul_comm (c:Z),←pow_add,
        ← Int.cast_mul,← Int.cast_mul]
      by_cases ht : i+j < 59
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=59+(i+j-59) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*2) (i+j-59) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_ofNat,Int.cast_ofNat,show (2:ℤ).natAbs = 2 by decide,
          show c.natAbs*d.natAbs*2 = 2*c.natAbs*d.natAbs by ring] at he
        exact he

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 59, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 59, (f i:Z)*(base:Z)^i) = u := by
  induction h with
  | atom c j hj =>
    refine ⟨fun i => if j=i then c else 0, fun i => ?_,?_,?_⟩
    · dsimp only; split <;> simp
    · simp [ite_mul, hj]
    · simp [ite_mul, hj]
  | add _ _ ha hk =>
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,rfl⟩ := hk
    refine ⟨fun i => f i + g i,fun i =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)),?_,?_⟩ <;>
      simp [add_mul,Finset.sum_add_distrib]
  | weaken _ hl ih =>
    obtain ⟨f,hf,hx,hu⟩ := ih
    exact ⟨f,fun i => (hf i).trans hl,hx,hu⟩

def atBase (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * (base:ℤ)^i

theorem expand (f : ℕ → ℤ) (n : ℕ) :
    atBase f (n+1) = atBase (fun i => f (i+1)) n * base + f 0 := by
  simp [atBase,sum_range_succ',sum_mul,pow_succ,mul_assoc]

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^229) (n : ℕ) :
    2*(atBase f n).natAbs + 1 ≤ base^n := by
  induction n generalizing f with
  | zero => simp [atBase]
  | succ n ih =>
    rw [expand,pow_succ]
    have hl := Nat.mul_le_mul_right base (ih (fun i => f (i+1)) (fun i => hf _))
    apply le_trans _ hl
    have h := Int.natAbs_add_le (atBase (fun i => f (i+1)) n * base) (f 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have := hf 0
    unfold base at *
    omega

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^229) (n : ℕ)
    (he : atBase f n = 0) : (∑ i ∈ range n, (f i:R)*b^i) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [expand,add_eq_zero_iff_eq_neg'] at he
    have hd : (base:ℤ) ∣ f 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (lt_of_le_of_lt (hf 0) (by decide))
    rw [hz,eq_neg_iff_add_eq_zero,zero_add] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf _)
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rw [sum_range_succ',hz,Int.cast_zero,zero_mul,add_zero]
    simpa only [sum_mul,pow_succ,mul_assoc,zero_mul] using congrArg (· * b) hh

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^229) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 59 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 59
  rw [show base^59 = modulus+2 by decide] at ht
  have hm : 2 < modulus := by decide
  omega





variable {R : Type*} [CommRing R] {b : R} {n p a : ℕ}

def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * ones n

def digits (b : R) (a : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, u => ((u % (2*a):ℕ):R) - a + b * digits b a n (u/(2*a))

def packed (a n u : ℕ) : ℤ := (spread (2*a) n u:ℤ) - (a:ℤ)*ones n

theorem encDigits (b : R) (ha : 0 < a) (n i u : ℕ) (hi : i+n ≤ 59) :
    Enc b (digits b a n u * b^i) ((packed a n u:Z)*(base:Z)^i) (n*a) := by
  induction n generalizing u i with
  | zero =>
    simp only [digits,zero_mul,packed,spread,ones,Nat.cast_zero,mul_zero,sub_self,Int.cast_zero]
    simpa using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) ((u % (2*a):ℕ) - (a:ℤ)) i (by omega)
    have ht := Nat.mod_lt u (by omega : 0 < 2*a)
    have hh := (he.weaken (m:=a) (by omega)).add (ih (i+1) (u/(2*a)) (by omega))
    rw [digits,Nat.succ_mul,Nat.add_comm]
    simp only [packed,spread,ones,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Int.cast_sub,
      Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hh ⊢
    convert hh using 1 <;> ring_nf

theorem encVec (b : R) (ha : 0 < a) (u : ℕ) :
    Enc b (digits b a 59 u) ((spread (2*a) 59 u:Z) - (offset a:Z)) (59*a) := by
  have he := encDigits b ha 59 0 u (by decide)
  rw [packed,pow_zero,pow_zero,mul_one,mul_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,show ones 59 = ((base^59-1)/(base-1)) by decide] at he
  rwa [offset,Nat.cast_mul]


def rad : ℕ := 2^21
def elt (b : R) := digits b rad 59
def code (u : ℕ) := spread (2*rad) 59 u + modulus - offset rad

theorem enc (b : R) (u : ℕ) : Enc b (elt b u) (code u : Z) (59*rad) := by
  rw [code,Nat.cast_sub ((show offset rad ≤ modulus by decide).trans (Nat.le_add_left _ _)),
    Nat.cast_add,ZMod.natCast_self,add_zero]
  exact encVec b (by decide : 0 < rad) _

theorem map_elt {S : Type*} [CommRing S] (i : R →+* S) (b : R) (u : ℕ) :
    i (elt b u) = elt (i b) u := by
  suffices ∀ n u : ℕ, i (digits b rad n u) = digits (i b) rad n u from this 59 u
  intro n
  induction n with
  | zero => simp [digits]
  | succ n ih => intro u; simp only [digits,map_add,map_mul,map_sub,map_natCast,ih]

theorem equal {x y : R} {i j k : ℕ} (hx : Enc b x (i:Z) n) (hy : Enc b y (j:Z) k)
    (h : i % modulus = j % modulus) (hl : n+k ≤ 2^229) : x = y := by
  have hz := hx.sub hy
  rw [(ZMod.natCast_eq_natCast_iff _ _ modulus).mpr h, sub_self] at hz
  exact sub_eq_zero.mp (hz.sound hl)

theorem cubic (hb : b^59 = 2) (u v : ℕ)
    (h : ((1+base^2)*(code u*code v)) % modulus = 5 % modulus) :
    (1+b^2)*(elt b u*elt b v) = 5 := by
  have ha := (Enc.num b 1).add (Enc.atom (b:=b) 1 2 (by decide))
  simp only [Int.cast_one,Nat.cast_one,one_mul] at ha
  have he := ha.mul hb ((enc b u).mul hb (enc b v))
  rw [show (5:R) = ((5:ℕ):R) by norm_num]
  apply equal (b:=b) (i := (1+base^2)*(code u*code v)) _ (Enc.num b 5) h (n:=2*(1+1)*(2*(59*rad)*(59*rad))) (by decide)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Int.natAbs_one] using he

theorem ident (hb : b^59 = 2) (z t x y a : ℕ) (j : ℕ) (hj : j ≤ 59) (d : ℕ) (hd : d ≤ 1)
    (h : (code z + code t * (code y * code y)) % modulus =
      (code x * code x + 2 * base^j * (d + base * code a)) % modulus) :
    elt b z - ((elt b x)^2 - elt b t * (elt b y)^2) =
      2 * b^j * (d + b * elt b a) := by
  have hl := (enc b z).add ((enc b t).mul hb ((enc b y).mul hb (enc b y)))
  have he : Enc b (2*b^j) (2*(base:Z)^j) 4 := by
    rcases hj.eq_or_lt with rfl | hj
    · rw [hb,base_pow]
      simpa only [show (2:R)*2 = 4 by ring,show (2:Z)*2 = 4 by ring,Nat.cast_ofNat] using Enc.num b 4
    · simpa using (Enc.atom (b:=b) 2 j hj).weaken (m:=4) (by decide)
  have hf := Enc.atom (b:=b) 1 1 (by decide)
  simp only [Int.cast_one,pow_one,one_mul] at hf
  have hr := ((enc b x).mul hb (enc b x)).add (he.mul hb (((Enc.num b d).weaken hd).add
    (hf.mul hb (enc b a))))
  rw [sub_sub_eq_add_sub,sub_eq_iff_eq_add',sq,sq]
  apply equal (b:=b) (i := code z + code t * (code y * code y))
    (j := code x * code x + 2 * base^j * (d + base * code a))
    (n := 59*rad + 2*(59*rad)*(2*(59*rad)*(59*rad)))
    (k := 2*(59*rad)*(59*rad) + 2*4*(1 + 2*1*(59*rad))) _ _ h (by decide)
  · simpa only [Nat.cast_mul,Nat.cast_add] using hl
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Int.cast_ofNat,Int.natAbs_one] using hr

end F559Curve.CheckFive

namespace F559Curve.CheckFive
variable {R : Type*} [CommRing R] {b x y : R} {u v n m : ℕ}

theorem atom (b : R) (i : ℕ) (hi : i < 59) : Enc b (b^i) ((base^i:ℕ):Z) 1 := by
  simpa using Enc.atom (b:=b) 1 i hi

theorem plus (h : Enc b x (u:Z) n) (k : Enc b y (v:Z) m) :
    Enc b (x+y) ((u+v:ℕ):Z) (n+m) := by rw [Nat.cast_add]; exact h.add k

theorem minus (h : Enc b x (u:Z) n) (k : Enc b y (v:Z) m) :
    Enc b (x-y) ((u+modulus-v % modulus:ℕ):Z) (n+m) := by
  rw [Nat.cast_sub ((Nat.mod_lt v (by decide : 0 < modulus)).le.trans (Nat.le_add_left _ _)),
    Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod]
  exact h.sub k

theorem times (hb : b^59 = 2) (h : Enc b x (u:Z) n) (k : Enc b y (v:Z) m) :
    Enc b (x*y) ((u*v:ℕ):Z) (2*n*m) := by rw [Nat.cast_mul]; exact h.mul hb k

theorem single (b : R) : Enc b 1 ((1:ℕ):Z) 1 := by simpa using Enc.num b 1

end F559Curve.CheckFive

/- Adapted from Anon16Fermat5p37.Part10Five. The order of 5 modulo
   59 is 29. Every nonunit divisor of q therefore has norm at least
   5^29. The two local obstructions certify nonunits independently. -/
noncomputable section
namespace F559Curve.Five
open NumberField IsDedekindDomain Polynomial
open scoped NumberField WithZero
local instance : Fact (Irreducible f) := ⟨irr⟩

def p : 𝓞 T := 1 + betaInt^2
def q : 𝓞 T := ∑ i ∈ Finset.range 59, (-(betaInt^2))^i

theorem bp2 : (β^2)^59 = 4 := by rw [← pow_mul, mul_comm, pow_mul, beta_pow]; norm_num

theorem p_cast : (p:T) = 1+β^2 := by
  rw [p, RingOfIntegers.coe_eq_algebraMap, map_add, map_one, map_pow]
  rfl

theorem pgen : Algebra.adjoin ℚ ({(p:T)} : Set T) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have h : θ = algebraMap ℚ T (-5/4) * ((p:T)-1)^58 := by
    rw [map_div₀, map_neg, map_ofNat, map_ofNat, p_cast, add_sub_cancel_left,
      div_mul_eq_mul_div, eq_div_iff (by norm_num)]
    linear_combination (β^2)^58 * beta_theta - θ * bp2
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
      (Subalgebra.one_mem _)) _)

theorem norm_p : Algebra.norm ℚ (p:T) = 5 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ (p:T)) pgen
  have hg : pb.gen = (p:T) := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd : pb.dim = 59 := pb.finrank.symm.trans dim
  have hp : (C (4:ℚ)).natDegree < ((X - C (1:ℚ))^59).natDegree := by
    rw [natDegree_C, natDegree_pow, natDegree_X_sub_C]; decide
  have hm : minpoly ℚ pb.gen = (X-C 1)^59-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 59).sub_of_left (by
        rw [degree_C (by norm_num : (4:ℚ) ≠ 0), degree_pow, degree_X_sub_C]
        norm_num))
    · apply minpoly.dvd
      rw [map_sub, map_pow, map_sub, aeval_X, aeval_C, aeval_C, hg, p_cast, map_one, add_sub_cancel_left,
        bp2, map_ofNat, sub_self]
    rw [natDegree_sub_eq_left_of_natDegree_lt hp, natDegree_pow, natDegree_X_sub_C,
      pb.natDegree_minpoly, hd, mul_one]
  rw [← hg, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hd, coeff_zero_eq_eval_zero]
  norm_num

theorem p_abs : (Ideal.span {p}).absNorm = 5 := by
  have hn : Algebra.norm ℤ p = 5 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, norm_p]
    norm_num
  rw [Ideal.absNorm_span_singleton, hn]
  rfl

theorem p_prime : Prime p := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [p_abs]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).irreducible

theorem bp2int : (-(betaInt^2))^59 = -4 := by
  rw [Odd.neg_pow (by decide : Odd 59), ← pow_mul, mul_comm, pow_mul, betaInt_pow]
  norm_num

theorem pq : p*q = 5 := by
  rw [p,q,show 1 + betaInt^2 = - (-(betaInt^2) - 1) by ring, neg_mul,
    mul_geom_sum, bp2int]
  norm_num

theorem q_abs : (Ideal.span {q}).absNorm = 5^58 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
  rw [← p_abs, ← map_mul, Ideal.span_singleton_mul_span_singleton, pq, p_abs]
  simpa only [Nat.cast_ofNat, RingOfIntegers.rank, dim, pow_succ', Nat.reduceAdd] using
    Ideal.absNorm_span_natCast (S := 𝓞 T) 5

theorem order59 {R : Type*} [Field R] (b : R) (h : b^59 = 1)
    (h5 : (5:R) = 0) (hs : ∑ i ∈ Finset.range 59, b^i = 0) :
    59 ∣ Nat.card R - 1 := by
  have hne : b ≠ 1 := by
    intro e
    simp [e] at hs
    apply one_ne_zero (α := R)
    linear_combination 12*h5 - hs
  have h0 : b ≠ 0 := fun e => by simp [e] at h
  let t := Units.mk0 b h0
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  have ho : orderOf t = 59 := orderOf_eq_prime (Units.ext h) (fun e => hne (congrArg Units.val e))
  simpa only [ho, Nat.card_units] using orderOf_dvd_natCard t


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem large_factor {g : 𝓞 T} (hd : g ∣ q) (hu : ¬ IsUnit g) :
    5^29 ≤ (Ideal.span {g}).absNorm ∧
    ((Ideal.span {g}).absNorm = 5^29 → Prime g) := by
  let I := Ideal.span {g}
  have hn : I ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr hu
  obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I hn
  have hqM : q ∈ M := hIM (Ideal.mem_span_singleton.mpr hd)
  have h5M : (5:𝓞 T) ∈ M := by rw [← pq]; exact M.mul_mem_left _ hqM
  let : M.IsMaximal := hM
  let R := 𝓞 T ⧸ M
  let : Field R := Ideal.Quotient.field M
  let i := Ideal.Quotient.mk M
  have h5 : (5:R) = 0 := by rw [← map_ofNat i 5]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h5M
  have h59 : i (-(betaInt^2)) ^ 59 = 1 := by
    rw [← map_pow, bp2int, map_neg, map_ofNat]
    linear_combination -h5
  have hs := Ideal.Quotient.eq_zero_iff_mem.mpr hqM
  rw [q, map_sum] at hs
  simp only [map_pow] at hs
  have horder := order59 _ h59 h5 hs
  change 59 ∣ Nat.card (𝓞 T ⧸ M) - 1 at horder
  rw [← Ideal.absNorm_eq_natCard] at horder

  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hIM
  have hq : I.absNorm ∣ 5^58 := by
    rw [← q_abs]
    apply Ideal.absNorm.map_dvd
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr hd
  rw [hJ, map_mul] at hq
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (dvd_trans (dvd_mul_right _ _) hq)
  have h0 : k ≠ 0 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.mp (by rw [he,h,pow_zero]))
  rw [he] at horder
  have hk' : 29 ≤ k := by
    by_contra! hk'
    have hx : ∀ i : Fin 29, i.val ≠ 0 → ¬ 59 ∣ 5^i.val - 1 := by decide +kernel
    exact hx ⟨k,hk'⟩ h0 horder
  have hl : 5^29 ≤ M.absNorm := he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 5) hk'
  have hi : 5^29 ≤ I.absNorm := hl.trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
    (by rw [hJ,map_mul]; exact hq) (by decide : 0 < 5^58)) (by rw [hJ,map_mul]; exact dvd_mul_right _ _))
  refine ⟨hi,fun heq => ?_⟩
  have hj : J.absNorm = 1 := by
    change I.absNorm = _ at heq
    rw [hJ,map_mul] at heq
    have hp : 0 < J.absNorm := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left _ _) hq) (by decide)
    have hl' := Nat.mul_le_mul_right J.absNorm hl
    rw [heq] at hl'
    have : J.absNorm ≤ 1 := (mul_le_mul_iff_right₀ (by decide : 0 < (5:ℕ)^29)).mp (by simpa using hl')
    omega
  rw [Ideal.absNorm_eq_one_iff.mp hj, Ideal.mul_top] at hJ
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at heq
  exact (Ideal.span_singleton_prime hg0).mp (show I.IsPrime by rw [hJ]; exact hM.isPrime)

def atPrime {r : 𝓞 T} (h : Prime r) : HeightOneSpectrum (𝓞 T) :=
  ⟨Ideal.span {r}, (Ideal.span_singleton_prime h.ne_zero).mpr h,
    Ideal.span_singleton_eq_bot.not.mpr h.ne_zero⟩

theorem val_self {r : 𝓞 T} (h : Prime r) :
    (atPrime h).valuation T (r:T) = WithZero.exp (-1 : ℤ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h.ne_zero]
  have hm : multiplicity (atPrime h).asIdeal (Ideal.span {r}) = 1 :=
    multiplicity_self (FiniteMultiplicity.of_prime_left (atPrime h).prime (atPrime h).prime.ne_zero)
  rw [hm, Nat.cast_one]

theorem mem_prime {r : 𝓞 T} (h : Prime r) (v : HeightOneSpectrum (𝓞 T))
    (hv : r ∈ v.asIdeal) : atPrime h = v := by
  apply HeightOneSpectrum.ext
  apply (atPrime h).isMaximal.eq_of_le v.isPrime.ne_top
  change Ideal.span {r} ≤ v.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  exact hv

theorem val_other {r : 𝓞 T} (h : Prime r) (v : HeightOneSpectrum (𝓞 T))
    (hv : atPrime h ≠ v) : v.valuation T (r:T) = 1 :=
  v.valuation_eq_one_iff_notMem.mpr (fun he => hv (mem_prime h v he))

open WithZero in
theorem select {r : 𝓞 T} (h : Prime r) {x : T} (hx : x ≠ 0) :
    ∃ i : ℕ, i ≤ 1 ∧ IsSquare ((atPrime h).valuation T (x*(r:T)^i)) := by
  let v := (atPrime h).valuation T
  have hn := v.ne_zero_iff.mpr hx
  refine ⟨(log (v x) % 2).toNat, by omega, ?_⟩
  rw [map_mul, map_pow, val_self, ← exp_nsmul, nsmul_eq_mul]
  change IsSquare (v x * exp _)
  let i := (log (v x) % 2).toNat
  have he : v x * exp (i * (-1 : ℤ)) = exp (log (v x) / 2) * exp (log (v x) / 2) := by
    conv_lhs => lhs; rw [← exp_log hn]
    rw [← exp_add, ← exp_add, exp_inj]
    dsimp [i]
    omega
  exact ⟨_,he⟩

theorem pn : (p:T) ≠ 0 := fun h => p_prime.ne_zero (RingOfIntegers.ext h)

theorem adjust {r : 𝓞 T} (h : Prime r) {x : T} (hx : x ≠ 0) :
    ∃ i : ℕ, i ≤ 1 ∧ ∀ v : HeightOneSpectrum (𝓞 T),
      r ∈ v.asIdeal ∨ IsSquare (v.valuation T x) →
        IsSquare (v.valuation T (x*(r:T)^i)) := by
  by_cases he : IsSquare ((atPrime h).valuation T x)
  · refine ⟨0, by decide, fun v hv => ?_⟩
    rw [pow_zero,mul_one]
    exact hv.elim (fun hv => mem_prime h v hv ▸ he) id
  obtain ⟨i,hi,hv⟩ := select h hx
  refine ⟨i,hi,fun v hh => ?_⟩
  by_cases h' : atPrime h = v
  · exact h' ▸ hv
  rw [map_mul,map_pow,val_other h v h',one_pow,mul_one]
  exact hh.resolve_left (fun hm => h' (mem_prime h v hm))

theorem nonunit (hc : Odd (classNumber T)) {g : 𝓞 T} (ht : Twist (g:T)) : ¬ IsUnit g := by
  rintro ⟨u,rfl⟩
  have he : EvenAtAll ((u : 𝓞 T):T) := by
    intro v
    rw [show v.valuation T ((u : 𝓞 T):T) = 1 from F537Curve.UnitDescent.val_unit v u]
    exact ⟨1, by simp⟩
  exact ht.detect.elim (fun h => h (test_of_positive hc testU _ ht.ne he))
    (fun h => h (test_of_positive hc testUaux _ ht.ne he))

theorem factors (hc : Odd (classNumber T)) {g h : 𝓞 T} (he : g*h = q)
    (hg : Twist (g:T)) (hh : Twist (h:T)) :
    Prime g ∧ Prime h ∧ (Ideal.span {g}).absNorm = 5^29 ∧ (Ideal.span {h}).absNorm = 5^29 := by
  obtain ⟨hg₁,hg₂⟩ := large_factor (dvd_of_mul_right_eq _ he) (nonunit hc hg)
  obtain ⟨hh₁,hh₂⟩ := large_factor (dvd_of_mul_left_eq _ he) (nonunit hc hh)
  have he' : (Ideal.span {g}).absNorm * (Ideal.span {h}).absNorm = 5^29 * 5^29 := by
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton,he,q_abs,← pow_add]
  have eg := (mul_le_mul_iff_left₀ (show 0 < (5:ℕ)^29 by decide)).mp
    ((Nat.mul_le_mul_left _ hh₁).trans_eq he')
  have eh := (mul_le_mul_iff_right₀ (show 0 < (5:ℕ)^29 by decide)).mp
    ((Nat.mul_le_mul_right _ hg₁).trans_eq he')
  exact ⟨hg₂ (eg.antisymm hg₁),hh₂ (eh.antisymm hh₁),eg.antisymm hg₁,eh.antisymm hh₁⟩

theorem norm_abs {g : 𝓞 T} (h : (Ideal.span {g}).absNorm = 5^29) :
    |Algebra.norm ℚ (g:T)| = 5^29 := by
  rw [← Algebra.coe_norm_int, ← Int.cast_abs]
  rw [Ideal.absNorm_span_singleton] at h
  rw [← Int.natCast_natAbs,h]
  norm_num

theorem parity {x t : T} (hx : x ≠ 0) (hn : IsSquare (Algebra.norm ℚ x))
    {g h : 𝓞 T} (hg : (Ideal.span {g}).absNorm = 5^29)
    (hh : (Ideal.span {h}).absNorm = 5^29) (u : (𝓞 T)ˣ) (i j k : ℕ)
    (he : x*(p:T)^i*(g:T)^j*(h:T)^k = (u:T)*t^2) :
    IsSquare ((5:ℚ)^i * (5^29)^j * (5^29)^k) := by
  have ha := congrArg (fun z : T => |Algebra.norm ℚ z|) he
  simp only [map_mul,map_pow,abs_mul,abs_pow,norm_p,norm_abs hg,norm_abs hh,
    NumberField.Units.norm,one_mul,abs_of_pos (by norm_num : (0:ℚ)<5),mul_assoc] at ha
  have hs : IsSquare |Algebra.norm ℚ x| := by
    obtain ⟨r,hr⟩ := hn
    rw [hr,abs_mul]
    exact ⟨_,rfl⟩
  have h0 := abs_ne_zero.mpr (Algebra.norm_ne_zero_iff (R := ℚ) |>.mpr hx)
  have ht := (IsSquare.sq |Algebra.norm ℚ t|).div hs
  rw [← ha,mul_div_cancel_left₀ _ h0] at ht
  rwa [mul_assoc]

theorem square_mul {a : T} (ha : EvenAtAll a) (x : T) : EvenAtAll (a*x^2) := by
  intro v
  rw [map_mul,map_pow]
  exact (ha v).mul (IsSquare.sq _)

theorem classify (hc : Odd (classNumber T)) {g h : 𝓞 T} (he : g*h = q)
    (hg : Twist (g:T)) (hh : Twist (h:T)) : Covers (5*(g:T)) := by
  obtain ⟨pg,ph,ng,nh⟩ := factors hc he hg hh
  have h5 : (p:T)*((g:T)*(h:T)) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, he, pq, map_ofNat]
  have hd : δ = 5*(p:T) := by rw [δ,p_cast]
  intro a ha ho hn
  obtain ⟨i,hi,hp⟩ := adjust p_prime ha
  have hi' := mul_ne_zero ha (pow_ne_zero i pn)
  obtain ⟨j,hj,hj'⟩ := adjust pg hi'
  have hj0 := mul_ne_zero hi' (pow_ne_zero j hg.ne)
  obtain ⟨k,hk,hk'⟩ := adjust ph hj0
  have hs : EvenAtAll (a*(p:T)^i*(g:T)^j*(h:T)^k) := by
    intro v
    apply hk'
    by_cases hv : h ∈ v.asIdeal
    · exact Or.inl hv
    right
    apply hj'
    by_cases hw : g ∈ v.asIdeal
    · exact Or.inl hw
    right
    apply hp
    by_cases hu : p ∈ v.asIdeal
    · exact Or.inl hu
    right
    apply ho
    rw [← pq,← he]
    exact fun hz => (v.isPrime.mem_or_mem hz).elim hu (fun hz' =>
      (v.isPrime.mem_or_mem hz').elim hw hv)
  obtain ⟨u,t,ht⟩ := F537Curve.UnitDescent.split_unit hc
    (mul_ne_zero hj0 (pow_ne_zero k hh.ne)) hs
  have hpar := parity ha hn ng nh u i j k ht
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    simp only [pow_zero,pow_one,mul_one] at hs <;> try solve | norm_num at hpar
  · exact Or.inl hs
  · right; left
    rw [hd,← h5,show a * ((p:T) * ((g:T)*(h:T)) * (p:T)) =
      a*(g:T)*(h:T)*(p:T)^2 by ring]
    exact square_mul hs _
  · right; right; left
    rw [← h5,show a * ((p:T) * ((g:T)*(h:T)) * (g:T)) =
      a*(p:T)*(h:T)*(g:T)^2 by ring]
    exact square_mul hs _
  · right; right; right
    rw [hd,show a * (5*(p:T) * (5*(g:T))) = a*(p:T)*(g:T)*5^2 by ring]
    exact square_mul hs _

end F559Curve.Five
end

noncomputable section
namespace F559Curve.Five
open NumberField CheckFive LocalTests
local instance : Fact (Irreducible f) := ⟨irr⟩

/- Two integral generators in the power basis, packed from the constant term
   upwards with offset 2^21 and radix 2^22. We found them by reducing
   smooth ideal relations from the class computation with a unit lattice.
   Only their product and the six
   local identities below are needed. -/
def leftCode : ℕ :=
  0x2263d1883b5a25832892b8e23b7589b246250f38996e626dec89e3be265db8a7b2e273698a3d2e2bb19899f3e2e2c88a40ce2afc18bc0de289148c1c562c5938b587230ca28b5b96309568c2c823098d8c3c12342a88c0cba34e718d37d630eb78e912a317f48df8e2394158cc3b23d78c8d797a3a1188f1622388fb8f57f63c6fe8f2a723ddaf9021963c4c790c2de404b28fbeaa47f588f4dc24816391349a41db7
def rightCode : ℕ :=
  0x20705a843425fee2c7b9275fad438425de0b6517cb0f9ef29281e4c2147577ffa35eac1e7dfbea12acf83d349f2ce57aead605df285a2920215a7a82bdf641d84b9ae109377ca079ea19a817ae218cf180d011e7b9d7cd2ba13c7f852561f414079ad6e0228a86846207b327a3565efbc98458d216d4a7da7a1e52007febd61bc7682c03de74b87aadb2113f087442df9cf477e0b9f968387a73a129c07a00b1e40ff
def cu : ℕ :=
  0x2000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000180000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800006000008000020000080000200001
def ca : ℕ :=
  0x200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800006000017ffffdfffff
def cv : ℕ :=
  0x2000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000017ffffe00000800005fffff
def cw : ℕ :=
  0x20000180000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000007ffffe00000800005fffff800009fffff8000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000017ffffe000027ffffa00000800005fffff

def leftGen : 𝓞 T := elt betaInt leftCode
def rightGen : 𝓞 T := elt betaInt rightCode

set_option maxRecDepth 5000 in
theorem product : leftGen * rightGen = q := by
  apply mul_left_cancel₀ p_prime.ne_zero
  rw [pq]
  exact cubic betaInt_pow leftCode rightCode (by decide +kernel)

theorem locGen (n : ℕ) : loc ((elt betaInt n : 𝓞 T):T) = elt b n := by
  rw [RingOfIntegers.coe_eq_algebraMap,map_elt (algebraMap (𝓞 T) T),map_elt loc]
  rfl

set_option maxRecDepth 5000 in
theorem locU : loc U = elt b cu := by
  have he := plus (plus (atom b 32 (by decide)) (atom b 5 (by decide))) (single b)
  have h := equal he (enc b cu) (by decide +kernel) (by decide)
  simpa only [U,b,map_add,map_mul,map_sub,map_pow,map_one,pow_one] using h

set_option maxRecDepth 5000 in
theorem locUaux : loc Uaux = elt b ca := by
  have he := minus (minus (plus (atom b 3 (by decide)) (atom b 2 (by decide))) (atom b 1 (by decide))) (single b)
  have h := equal he (enc b ca) (by decide +kernel) (by decide)
  simpa only [Uaux,b,map_add,map_mul,map_sub,map_pow,map_one,pow_one] using h

set_option maxRecDepth 5000 in
theorem locV : loc V = elt b cv := by
  have he := minus (plus (minus (atom b 4 (by decide)) (atom b 3 (by decide))) (atom b 1 (by decide))) (single b)
  have h := equal he (enc b cv) (by decide +kernel) (by decide)
  simpa only [V,b,map_add,map_mul,map_sub,map_pow,map_one,pow_one] using h

set_option maxRecDepth 5000 in
theorem locW : loc W = elt b cw := by
  have he := times bp (plus (plus (atom b 32 (by decide)) (atom b 5 (by decide))) (single b)) (minus (plus (minus (atom b 58 (by decide)) (atom b 30 (by decide))) (atom b 1 (by decide))) (single b))
  have h := equal he (enc b cw) (by decide +kernel) (by decide)
  simpa only [W,b,map_add,map_mul,map_sub,map_pow,map_one,pow_one] using h

theorem five_val : v (loc (5:T)) = 1 := by
  rw [map_ofNat,show (5:D) = 1+2^2 by ring,← bp]
  exact unit_add (by rw [map_pow,map_pow]; exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le small (by decide)) (by decide))

theorem val_of_factor {x : 𝓞 T} (hx : x ∣ 5) : v (loc (x:T)) = 1 := by
  obtain ⟨y,hy⟩ := hx
  have h : (5:T) = (x:T)*(y:T) := by
    simpa only [map_ofNat,map_mul] using congrArg (algebraMap (𝓞 T) T) hy
  have he := five_val
  rw [h,map_mul,map_mul] at he
  exact le_antisymm (int_bound x) (he.symm.le.trans (mul_le_of_le_one_right zero_le (int_bound y)))

theorem left_val : v (loc (leftGen:T)) = 1 := by
  apply val_of_factor
  rw [← pq,← product]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem right_val : v (loc (rightGen:T)) = 1 := by
  apply val_of_factor
  rw [← pq,← product]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

set_option maxHeartbeats 1200000 in
theorem Uaux_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc Uaux*y^2 = 1+b^117*r) : False := by
  let E : 𝓞 T := betaInt + 1 - betaInt^58 - betaInt^57
  apply norm_obstruction (loc Uaux) (b^59) (b^58) (b^117) _ b r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_poly E) hr le_rfl (by rw [map_pow]; exact pow_le_one₀ zero_le small.le)
    _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [E, Uaux, map_add, map_sub, map_one, map_pow,
      show algebraMap (𝓞 T) T betaInt = β from rfl]
    unfold b
    linear_combination ((loc β)^116 + (loc β)^117) * bp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem leftV : Represents V (leftGen:T) := by
  let X : ℕ :=
    0x2000018000060000180000200000800006000018000020000180000a000018000060000280000600002800002000008000060000080000600001800006000008000020000180000a0000180000a00002800002000018000060000180000a000018000060000180000a0000180000a0000080000600001800006000008000020000080000a0000180000a0000280000a00001800002000018000060000080000600003
  let Y : ℕ :=
    0x2000008000020000180000200000800002000008000020000180000600001800002000018000020000180000200000800006000008000020000180000200000800002000018000060000080000600001800002000018000060000080000600000800006000008000060000080000600000800006000018000020000080000200000800006000018000060000180000600001800002000008000060000080000200002
  let A : ℕ :=
    0x2083a9826396083a68257ee092a7823b4209b138250ae09963826dae09e298265aa0a79f82731e0a3c882bac6099e482e2960a3f882af7a0bbfe8288c20c1b282c5460b578830c4e0b5a383091e0c2ae83092a0c3b483424e0c0b7834e2a0d369830e660e8fb8317aa0df798393b60cc1f83d71e0d78183a0b20f1448388c20f56683c6920f29383dd3e101fd83c45a10c158404360fbcf847efa0f4c684810611331
  have he := ident bp leftCode cv X Y A 59 (by decide) 0 (by decide) (by decide +kernel)
  apply near_norm _ left_val V (elt b X) (elt b Y) (elt betaInt A)
  rw [leftGen, locGen,locGen,locV,he,Nat.cast_zero,zero_add,← bp]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem leftW : Represents W (leftGen:T) := by
  let X : ℕ :=
    0x2000018000020000080000600000800006000018000020000280000a0000080000a0000180000600002800006000018000060000080000a000018000060000280000a00001800006000018000020000180000a00000800006000008000060000080000200001800002000008000060000280000a000018000060000280000a0000180000600000800006000018000060000180000a000028000060000080000600003
  let Y : ℕ :=
    0x2000008000020000080000600000800002000008000020000180000600000800006000008000060000180000200001800006000008000060000080000200001800006000018000020000180000200001800006000008000020000080000200000800002000008000020000080000600001800006000008000060000180000600001800006000008000060000080000600000800006000018000060000080000200002
  let A : ℕ :=
    0x2083ac8263c2083b1825802092b5823b4209b208250c60996b826db609e338265c60a7a98273460a3d382bada099ea82e2ae0a40182af9a0bc038288f60c1b082c5ba0b565830c9e0b5b08309020c2cb8309520c3aa8342a60c0b8834e4e0d371830e8a0e9048317ba0df868393ca0cc3883d7520d78683a1020f1578388ae0f58183c6860f2a483dd661021583c45a10c2784047e0fbca847f7e0f4bd84813211342
  have he := ident bp leftCode cw X Y A 59 (by decide) 0 (by decide) (by decide +kernel)
  apply near_norm _ left_val W (elt b X) (elt b Y) (elt betaInt A)
  rw [leftGen, locGen,locGen,locW,he,Nat.cast_zero,zero_add,← bp]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem leftUaux : ¬ Represents Uaux (leftGen:T) := by
  let X : ℕ :=
    0x20000180000a0000080000a000008000060000280000a00000800006000018000020000280000600002800002000008000020000180000200001800006000008000020000280000600000800002000018000020000280000a000008000060000080000a00000800006000008000060000080000a00001800006000008000060000080000a0000180000a0000280000600001800006000008000060000080000600001
  let Y : ℕ :=
    0x2000008000060000080000600000800002000018000060000080000200001800002000018000060000180000200000800002000008000020000180000200000800002000018000020000080000200001800002000018000060000080000600000800006000008000060000080000600000800006000018000020000080000200000800006000018000060000180000600001800002000008000060000080000200000
  let A : ℕ :=
    0x2098ec820eb209602824aa208ed0826c5a0943482657a09b6e8278ba0996b829e9a09cd2828f060aeb28267a20b89f8290020abe482f0120a2308306da0b15282d5f60c31a82d6ae0c244830ad60c252830ee60d09f8302ea0d387834dc20c39a83a4060c5f3837dea0e4f183309e0f5d7835e160e83983c5260e22a83d5960f1af83ca720f75a8408020f11e84306e1011783ef6a11fbe83d30a1203b844cd21075a
  have he := ident bp leftCode ca X Y A 58 (by decide) 1 (by decide) (by decide +kernel)
  apply (reduce Uaux (leftGen:T) 117 (by decide) Uaux_obstruction left_val
    (elt b X) (elt b Y) _ (unit_poly (elt betaInt A)) ?_).2
  rw [leftGen,locGen,locGen,locUaux,he,Nat.cast_one,← bp]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem rightV : Represents V (rightGen:T) := by
  let X : ℕ :=
    0x2000008000060000180000a0000080000600002800006000028000020000180000600002800006000008000060000280000600000800006000018000060000180000a00002800006000018000060000080000a000008000060000080000a00002800006000018000020000180000600001800002000028000060000180000600001800006000018000020000280000600002800006000018000060000180000200001
  let Y : ℕ :=
    0x2000008000060000180000600000800002000018000060000180000200000800006000018000020000080000600001800006000008000020000180000600001800006000018000060000080000200000800006000008000060000080000600001800006000008000020000080000600001800002000018000060000180000600001800006000008000020000180000600001800002000018000060000080000200000
  let A : ℕ :=
    0x1fc811807016043337fededfb91b7fad0a0424d80b611fcb007ef25201e3a814705fff917eabd9fdfae812a8a03d207f2c95fae99805daa05a12802109fa8167f63de04b888108e5fc9f07ea14201799818c9200ce77e7b39fcd15813c2e0523a7f40edf9ac08022220682d807ac1fa3407efb5604576816cddfda627e5195ffea781bc0202be57e744dfaabd81138e074257f9c85f7df27f961207a57812939f9fed
  have he := ident bp rightCode cv X Y A 59 (by decide) 0 (by decide) (by decide +kernel)
  apply near_norm _ right_val V (elt b X) (elt b Y) (elt betaInt A)
  rw [rightGen, locGen,locGen,locV,he,Nat.cast_zero,zero_add,← bp]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem rightW : Represents W (rightGen:T) := by
  let X : ℕ :=
    0x20000080000600000800002000008000060000280000a0000180000a000008000060000280000a00001800006000018000060000180000a0000280000600000800006000018000060000280000200002800002000028000020000180000600001800006000018000020000180000200000800006000018000020000280000200002800006000018000060000180000200002800002000008000060000180000200001
  let Y : ℕ :=
    0x2000008000020000080000200000800006000018000060000180000600000800002000018000060000180000600000800006000008000060000180000200000800002000008000060000180000200001800002000018000020000180000200000800002000018000020000080000200000800006000018000020000180000200001800002000018000060000180000200001800002000008000060000080000200000
  let A : ℕ :=
    0x1fc8208070260433f7fee2dfb91b7fad360425d80b615fcb127ef27201e4481475dfff947eac21fdfb6812a9e03d357f2cb5faea9805dda05a2080211dfa8287f63ce04b9c810909fca017ea17e01799818cea00cfa7e7b5dfcd2b813c42052407f4141f9ac580225606843807abdfa3537efb860457d816d51fda5e7e51e9ffeac81bc3a02bf87e74a5faac78113ea074357f9cc1f7e097f961e07a73812975f9ff9
  have he := ident bp rightCode cw X Y A 59 (by decide) 0 (by decide) (by decide +kernel)
  apply near_norm _ right_val W (elt b X) (elt b Y) (elt betaInt A)
  rw [rightGen, locGen,locGen,locW,he,Nat.cast_zero,zero_add,← bp]
  ring

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem rightU : ¬ Represents U (rightGen:T) := by
  let X : ℕ :=
    0x20000080000200000800006000008000060000180000a0000180000a00001800006000018000060000280000a000018000020000180000200001800006000018000060000180000a00001800002000028000020000180000a0000280000a000028000060000180000a00001800006000028000020000180000a00001800006000008000020000080000a0000080000600000800002000018000060000180000600001
  let Y : ℕ :=
    0x2000008000020000080000200000800002000018000060000080000600000800002000008000020000180000600001800002000008000020000080000200001800006000008000060000080000200001800002000018000060000180000600001800002000008000060000080000200001800002000018000060000080000200000800002000008000060000080000600000800002000018000060000080000600000
  let A : ℕ :=
    0x1feb4a81095a02d8f7f2c29fbca380791e051d07ffe6dfab007f7eda04aae80f4b5fcb357eba9e017758168820084d7ea089fd8fd812e42042457f280dfa861805eaa063338033d9f9edd7f348a04f1881494dfd04a7e6b3e0089681a0f201ebf7e8d31fbee78115fa05b477f69bdf94707ffac606f0f80afb1f9d207eab3a044ed81d0e5fe7317df7e9fe59581e98604a667e8009f903780e0820867d7fdc29f7242
  have he := ident bp rightCode cu X Y A 54 (by decide) 1 (by decide) (by decide +kernel)
  apply (reduce U (rightGen:T) 113 (by decide) U_obstruction right_val
    (elt b X) (elt b Y) _ (unit_poly (elt betaInt A)) ?_).2
  rw [rightGen,locGen,locGen,locU,he,Nat.cast_one,← bp]
  ring


/- A unit congruent to one modulo β represents 5 via the approximation
   3² - t·2². This allows us to interchange complementary factors. -/
theorem rep_five (t : T) (a : 𝓞 T) (ha : t - 1 = β * (a:T)) : Represents t 5 := by
  apply near_norm _ five_val t 3 2 a
  have h := congrArg loc ha
  rw [map_sub,map_one,map_mul] at h
  rw [map_ofNat,show b^119 = (b^59)^2*b by ring,bp,b]
  linear_combination 4*h

theorem fiveU : Represents U 5 := by
  apply rep_five _ (betaInt^31+betaInt^4)
  simp only [U,map_add,map_pow,
    show algebraMap (𝓞 T) T betaInt = β from rfl]
  ring

theorem fiveAux : Represents Uaux 5 := by
  apply rep_five _ (betaInt^2+betaInt-1-betaInt^58)
  simp only [Uaux,map_add,map_pow,map_one,map_sub,
    show algebraMap (𝓞 T) T betaInt = β from rfl]
  linear_combination beta_pow

theorem fiveV : Represents V 5 := by
  apply rep_five _ (betaInt^3-betaInt^2+1-betaInt^58)
  simp only [V,map_add,map_pow,map_one,map_sub,
    show algebraMap (𝓞 T) T betaInt = β from rfl]
  linear_combination beta_pow

theorem fiveW : Represents W 5 := by
  apply rep_five _ ((betaInt^31+betaInt^4)*(betaInt^58-betaInt^30+betaInt-1) +
    (betaInt^57-betaInt^29+1-betaInt^58))
  simp only [W,map_add,map_pow,map_one,map_sub,map_mul,
    show algebraMap (𝓞 T) T betaInt = β from rfl]
  linear_combination beta_pow

theorem multiply {x y : T} (hy : Twist y) (hx : x ≠ 0)
    (hu : Represents U x) (ha : Represents Uaux x) (hv : Represents V x)
    (hw : Represents W x) : Twist (x*y) := by
  refine ⟨mul_ne_zero hx hy.ne,hv.mul hy.third,hw.mul hy.product,?_⟩
  rcases hy.detect with h|h
  · exact Or.inl fun ht => h (by simpa only [mul_div_cancel_left₀ _ hx] using ht.div hu hx)
  · exact Or.inr fun ht => h (by simpa only [mul_div_cancel_left₀ _ hx] using ht.div ha hx)

theorem timesFive {x : T} (hx : Twist x) : Twist (5*x) :=
  multiply hx (by norm_num) fiveU fiveAux fiveV fiveW

theorem twist_left : Twist (leftGen:T) :=
  ⟨fun he => by have h := left_val; simp [he] at h,leftV,leftW,Or.inr leftUaux⟩

theorem twist_right : Twist (rightGen:T) :=
  ⟨fun he => by have h := right_val; simp [he] at h,rightV,rightW,Or.inl rightU⟩

/-- The two degree-29 factors are distinct. Otherwise the product would
    have even valuations everywhere, in conflict with the first test. -/
theorem split_five (hc : Odd (classNumber T)) :
    p*(leftGen*rightGen) = 5 ∧ Prime p ∧ Prime leftGen ∧ Prime rightGen ∧
    (Ideal.span {p}).absNorm = 5 ∧ (Ideal.span {leftGen}).absNorm = 5^29 ∧
    (Ideal.span {rightGen}).absNorm = 5^29 ∧ Ideal.span {leftGen} ≠ Ideal.span {rightGen} := by
  obtain ⟨hl,hr,nl,nr⟩ := factors hc product twist_left twist_right
  refine ⟨by rw [product,pq],p_prime,hl,hr,p_abs,nl,nr,fun he => ?_⟩
  have eq : atPrime hl = atPrime hr := IsDedekindDomain.HeightOneSpectrum.ext he
  apply deltaU
  apply test_of_positive hc testU _ twist_delta.ne
  have h5 : (p:T)*((leftGen:T)*(rightGen:T)) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul,product,pq,map_ofNat]
  rw [δ,← p_cast,← h5,show (p:T)*((leftGen:T)*(rightGen:T))*(p:T) =
      (leftGen:T)*(rightGen:T)*(p:T)^2 by ring]
  apply square_mul
  intro v
  rw [map_mul]
  refine ⟨v.valuation T (leftGen:T), ?_⟩
  by_cases hv : atPrime hl = v
  · subst v
    rw [val_self hl,eq,val_self hr]
  rw [val_other hl _ hv,val_other hr _ (eq ▸ hv)]

/-- The square factor at leftGen leaves odd multiplicity precisely at
    the linear prime and the other degree-29 prime in split_five. -/
theorem twist_factorization : 5*(leftGen:T) = (p:T)*(rightGen:T)*(leftGen:T)^2 := by
  have h5 : (p:T)*((leftGen:T)*(rightGen:T)) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul,product,pq,map_ofNat]
  rw [← h5]
  ring

theorem complement : Twist (δ*(5*(leftGen:T))) := by
  have h5 : (p:T)*((leftGen:T)*(rightGen:T)) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul,product,pq,map_ofNat]
  have he : δ*(5*(leftGen:T)) = ((p:T)*(leftGen:T))^2 * (5*(rightGen:T)) := by
    rw [δ,← p_cast,← h5]
    ring
  have hs : IsSquare (loc (((p:T)*(leftGen:T))^2)) := by
    rw [map_pow]
    exact IsSquare.sq _
  rw [he]
  exact multiply (timesFive twist_right) (pow_ne_zero _ (mul_ne_zero pn twist_left.ne))
    (of_local_square hs) (of_local_square hs) (of_local_square hs) (of_local_square hs)

end F559Curve.Five
end

noncomputable section
namespace F559Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem second_twist (hc : Odd (classNumber T)) : ∃ e : T, Covers e ∧ Twist e ∧ Twist (δ*e) := by
  exact ⟨5*(Five.leftGen:T), Five.classify hc Five.product Five.twist_left Five.twist_right,
    Five.timesFive Five.twist_left, Five.complement⟩

theorem reciprocity (hc : Odd (classNumber T)) (a : T) (ha : a ≠ 0)
    (he : EvenOutside a) (hn : IsSquare (Algebra.norm ℚ a)) :
    Represents V a ∧ Represents W a ∧ (IsSquare (loc a) → EvenAtAll a) := by
  have hu := test_of_positive hc testU
  have hb := test_of_positive hc testUaux
  have hv := test_of_positive hc testV
  have hw := test_of_positive hc testW
  obtain ⟨e,hcvr,ht,ht'⟩ := second_twist hc
  rcases hcvr a ha he hn with h|h|h|h
  · exact ⟨hv a ha h, hw a ha h, fun _ => h⟩
  · exact twist_delta.apply ha h hu hb hv hw
  · exact ht.apply ha h hu hb hv hw
  · exact ht'.apply ha h hu hb hv hw

end F559Curve
end

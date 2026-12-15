import Conjectures.Goldbach.Anon16Fermat5p37.Part10Five
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Hensel
/- Stoll, Propositions 8.5 and Corollary 8.7. For this exponent the
degrees over 5 are 1 and 36. The three test elements below have norms
25, 1 and 9. All class-number assertions here are unconditional goals. -/
noncomputable section
namespace F537Curve
open NumberField IsDedekindDomain
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

def U : T := β^21 + β^5 + 1
def V : T := β^19 + β + 1
def W : T := β^3 + 1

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

theorem bp : b^37 = 2 := by rw [b, ← map_pow, beta_pow, map_ofNat]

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

theorem V_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc V*y^2 = 1+b^73*r) : False := by
  apply norm_obstruction (loc V) (b^37) (b^36) (b^73) (1+b^18) b r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide))) hr
    le_rfl (by rw [map_pow]; exact pow_le_one₀ zero_le small.le) _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [V, map_add, map_pow, map_one, b]; ring

theorem W_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc W*y^2 = 1+b^71*r) : False := by
  apply norm_obstruction (loc W) (b^36) (b^34) (b^71) 1 (b^2) r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn) v.map_one hr
    (by rw [map_pow, sq]; exact mul_le_of_le_one_right zero_le small.le)
    (by rw [map_pow]; exact pow_le_one₀ zero_le small.le) _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [W, map_add, map_pow, map_one, b]; ring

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

set_option maxHeartbeats 1000000 in
theorem expansionW : zTwo = 2*β^34 + 2*β^32 + 2*β^30 + 2*β^26 + 2*β^24 + 2*β^22 + 2*β^18 + 2*β^14 + 2*β^10 + 2*β^8 + 2*β^6 + 2*β^2 + 1 := by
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
    valMask 18 1 (by decide) (by decide) (by decide)]
  ring

theorem expansionV : zOne = 2*β^36 + 2*β^34 + 2*β^32 + 2*β^30 + 2*β^28 + 2*β^26 + 2*β^24 + 2*β^22 + 2*β^20 + 2*β^18 + 2*β^16 + 2*β^14 + 2*β^12 + 2*β^10 + 2*β^8 + 2*β^6 + 2*β^4 + 2*β^2 + 1 := by
  norm_num [zOne, Finset.sum_range_succ]
  ring

theorem twice_int (a : 𝓞 T) : v (loc (1+2*(a:T))) = 1 := by
  rw [map_add, map_one, map_mul, map_ofNat, ← bp]
  apply unit_add
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (int_bound a)).trans_lt
    (pow_lt_one₀ zero_le small (by decide))

theorem valZV : v (loc zOne) = 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_pow,
    show algebraMap (𝓞 T) T betaInt = β from rfl, zOne]
    using twice_int (∑ j ∈ Finset.range 18, betaInt^(2*(j+1)))

theorem valZW : v (loc zTwo) = 1 := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_sum, apply_ite, map_zero, map_pow,
    show algebraMap (𝓞 T) T betaInt = β from rfl, zTwo]
    using twice_int (∑ j ∈ Finset.range 18,
      if Even (padicValNat 2 (j+1)) then betaInt^(2*(j+1)) else 0)

theorem excludeInf : zInf ≠ 0 ∧ ¬ Represents V zInf := by
  have hz : loc zInf = 1+b^73 := by rw [zInf, map_add, map_one, map_pow]
  apply reduce V zInf 73 (by decide) V_obstruction
    (by rw [hz]; exact unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide)))
    1 0 1 v.map_one
  rw [hz]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem certV {R : Type*} [CommRing R] (b : R) (hb : b^37 = 2) :
    (2*b^36 + 2*b^34 + 2*b^32 + 2*b^30 + 2*b^28 + 2*b^26 + 2*b^24 + 2*b^22 + 2*b^20 + 2*b^18 + 2*b^16 + 2*b^14 + 2*b^12 + 2*b^10 + 2*b^8 + 2*b^6 + 2*b^4 + 2*b^2 + 1) -
    ((b^36 + b^35 + b^34 + b^32 + 2*b^31 + 2*b^30 + 2*b^29 + 2*b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19 + 1)^2 -
    (b^19 + b + 1)*(b^35 + b^34 + b^31 + b^30 + b^29 + b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19)^2) =
    b^73*(1+b*(6*b^36 + 5*b^35 + 5*b^34 + 6*b^33 + 7*b^32 + 4*b^31 + 3*b^30 + 2*b^29 + 2*b^28 + b^27 + b^26 - 2*b^23 - 2*b^22 - 2*b^21 - b^20 - b^19 + b^18 + b^17 + b^16 + 2*b^15 + 4*b^14 + 3*b^13 + 3*b^12 + 5*b^11 + 8*b^10 + 8*b^9 + 8*b^8 + 8*b^7 + 9*b^6 + 9*b^5 + 10*b^4 + 10*b^3 + 11*b^2 + 11*b + 12)) := by
  linear_combination (-6*b^73 - 5*b^72 - 5*b^71 - 6*b^70 - 7*b^69 - 4*b^68 - 3*b^67 - 2*b^66 - 2*b^65 - b^64 - b^63 + 2*b^60 + 2*b^59 + 2*b^58 + b^57 + b^56 - b^55 - b^54 - b^53 - b^52 - 2*b^51 - 2*b^50 - 3*b^49 - 3*b^48 - 4*b^47 - 4*b^46 - 4*b^45 - 3*b^44 - 3*b^43 - 2*b^42 - 2*b^41 - b^40 - b^39 + b^35 + 2*b^31 + b^30 + 2*b^29 + b^28 + b^27 + b^25 + b^23 + b^21 + b^19 - b^18 - b^16 - b^14 - b^12 - b^10 - b^8 - b^6 - b^4 - b^2) * hb

set_option maxHeartbeats 2000000 in
theorem excludeV : zOne ≠ 0 ∧ ¬ Represents V zOne := by
  let E : 𝓞 T := 6*betaInt^36 + 5*betaInt^35 + 5*betaInt^34 + 6*betaInt^33 + 7*betaInt^32 + 4*betaInt^31 + 3*betaInt^30 + 2*betaInt^29 + 2*betaInt^28 + betaInt^27 + betaInt^26 - 2*betaInt^23 - 2*betaInt^22 - 2*betaInt^21 - betaInt^20 - betaInt^19 + betaInt^18 + betaInt^17 + betaInt^16 + 2*betaInt^15 + 4*betaInt^14 + 3*betaInt^13 + 3*betaInt^12 + 5*betaInt^11 + 8*betaInt^10 + 8*betaInt^9 + 8*betaInt^8 + 8*betaInt^7 + 9*betaInt^6 + 9*betaInt^5 + 10*betaInt^4 + 10*betaInt^3 + 11*betaInt^2 + 11*betaInt + 12
  apply reduce V zOne 73 (by decide) V_obstruction (valZV)
    (b^36 + b^35 + b^34 + b^32 + 2*b^31 + 2*b^30 + 2*b^29 + 2*b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19 + 1) (b^35 + b^34 + b^31 + b^30 + b^29 + b^28 + b^27 + b^26 + b^25 + b^24 + b^23 + b^22 + b^21 + b^20 + b^19) _ (unit_poly E)
  rw [expansionV]
  simp only [E, V, map_add, map_mul, map_sub, map_pow,
    map_one, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl]
  exact certV b bp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem certW {R : Type*} [CommRing R] (b : R) (hb : b^37 = 2) :
    (2*b^34 + 2*b^32 + 2*b^30 + 2*b^26 + 2*b^24 + 2*b^22 + 2*b^18 + 2*b^14 + 2*b^10 + 2*b^8 + 2*b^6 + 2*b^2 + 1) -
    ((b^35 + b^33 + b^32 + b^30 + b^29 + b^27 + b^24 + b^22 + b^21 + b^20 + b^18 + 1)^2 -
    (b^3 + 1)*(b^30 + b^27 + b^24 + b^22 + b^21 + b^20 + b^18)^2) =
    b^71*(1+b*(-b^35 - b^33 - b^32 - b^31 - 2*b^30 - 2*b^29 - 3*b^27 - b^26 - 3*b^24 - b^23 - b^22 - 3*b^21 - b^20 - 3*b^18 + b^16 - b^15 + 2*b^13 + b^12 + b^11 + 3*b^10 + b^9 + 2*b^8 + b^7 + b^6 + b^4 - 1)) := by
  linear_combination (b^70 + b^68 + b^67 + b^66 + 2*b^65 + 2*b^64 + 3*b^62 + b^61 + 3*b^59 + b^58 + b^57 + 3*b^56 + b^55 + 3*b^53 - b^51 + b^50 - 2*b^48 - b^47 - b^46 - 3*b^45 - b^44 - 2*b^43 - b^42 - b^41 - b^39 + b^35 - b^34 + b^33 + b^29 + b^27 - b^26 + b^21 + b^20 - b^14 - b^10 - b^8 - b^6 - b^2) * hb

set_option maxHeartbeats 2000000 in
theorem excludeW : zTwo ≠ 0 ∧ ¬ Represents W zTwo := by
  let E : 𝓞 T := -betaInt^35 - betaInt^33 - betaInt^32 - betaInt^31 - 2*betaInt^30 - 2*betaInt^29 - 3*betaInt^27 - betaInt^26 - 3*betaInt^24 - betaInt^23 - betaInt^22 - 3*betaInt^21 - betaInt^20 - 3*betaInt^18 + betaInt^16 - betaInt^15 + 2*betaInt^13 + betaInt^12 + betaInt^11 + 3*betaInt^10 + betaInt^9 + 2*betaInt^8 + betaInt^7 + betaInt^6 + betaInt^4 - 1
  apply reduce W zTwo 71 (by decide) W_obstruction (valZW)
    (b^35 + b^33 + b^32 + b^30 + b^29 + b^27 + b^24 + b^22 + b^21 + b^20 + b^18 + 1) (b^30 + b^27 + b^24 + b^22 + b^21 + b^20 + b^18) _ (unit_poly E)
  rw [expansionW]
  simp only [E, W, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl]
  exact certW b bp


theorem delta_val : v (loc Five.delta) = 1 := by
  rw [Five.delta, map_mul, map_ofNat, map_add, map_one, map_pow, map_mul]
  have h5 : v (5:D) = 1 := by
    rw [show (5:D) = 1+2^2 by ring, ← bp]
    exact unit_add (by rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le small (by decide)) (by decide))
  rw [h5, one_mul]
  exact unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide))

theorem near_delta (t : T) (x y : D) (e : 𝓞 T)
    (he : loc Five.delta - (x^2-loc t*y^2) = b^75*loc (e:T)) : Represents t Five.delta := by
  let z := loc Five.delta
  have hz : v z = 1 := delta_val
  have hz0 := v.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  let a := -(b*loc (e:T))/z
  have ha : v a < 1 := by
    dsimp only [a]
    rw [v.map_div, v.map_neg, hz, div_one, map_mul]
    exact (mul_le_of_le_one_right zero_le (int_bound e)).trans_lt small
  have h : IsSquare ((x^2-loc t*y^2)/z) := by
    have h75 : b^75 = 4*b := by
      rw [show b^75 = (b^37)^2*b by ring, bp]; ring
    rw [h75] at he
    convert DyadicLift.square ha using 1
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

theorem U_obstruction (r : D) (hr : v r = 1) (x y : D)
    (he : x^2-loc U*y^2 = 1+b^69*r) : False := by
  apply norm_obstruction (loc U) (b^35) (b^32) (b^69) (1+b^16) (b^3) r
    (pow_ne_zero _ bn) (pow_ne_zero _ bn) (pow_ne_zero _ bn)
    (unit_add (by rw [map_pow]; exact pow_lt_one₀ zero_le small (by decide))) hr
    (by rw [map_pow,pow_succ']; exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le small.le))
    (by rw [map_pow]; exact pow_le_one₀ zero_le small.le) _ _ _ _ x y he
  · ring
  · rw [← bp]; ring
  · rw [← bp]; ring
  · simp only [U, map_add, map_pow, map_one, b]; ring

set_option maxHeartbeats 5000000 in
theorem deltaV : Represents V Five.delta := by
  let E : 𝓞 T := -2*betaInt^27 - 2*betaInt^18 + betaInt
  apply near_delta V (b^37 + 2*b^28 + b^19 + b + 1) (b^37 + b^28) E
  simp only [E, Five.delta, V, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 37 = 2 := bp
  linear_combination (2*(loc β)^65 + 3*(loc β)^56 + 2*(loc β)^47 - (loc β)^39 + 2*(loc β)^38 + 2*(loc β)^29 + 2*(loc β)^28 + (loc β)^20 + (loc β)^19 - 2*(loc β)^2 + (loc β) - 2) * hb

set_option maxHeartbeats 5000000 in
theorem deltaW : Represents W Five.delta := by
  let E : 𝓞 T := -betaInt^35 - betaInt^34 - 2*betaInt^33 - 2*betaInt^32 - 2*betaInt^31 - 3*betaInt^30 - betaInt^29 - 2*betaInt^28 - 3*betaInt^27 - 2*betaInt^26 - betaInt^25 - betaInt^24 - 2*betaInt^23 - 2*betaInt^22 - betaInt^21 - betaInt^18 - 2*betaInt^17 - betaInt^16 - 2*betaInt^14 - betaInt^13 - betaInt^9 - betaInt^8 + betaInt - 1
  apply near_delta W (b^36 + b^35 + 2*b^33 + b^32 + b^28 + b^27 + b^19 + b + 1) (b^33 + b^27) E
  simp only [E, Five.delta, W, map_add, map_mul, map_sub, map_pow,
    map_one, map_neg, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 37 = 2 := bp
  linear_combination ((loc β)^73 + (loc β)^72 + 2*(loc β)^71 + 2*(loc β)^70 + 2*(loc β)^69 + 3*(loc β)^68 + (loc β)^67 + 2*(loc β)^66 + 3*(loc β)^65 + 2*(loc β)^64 + (loc β)^63 + (loc β)^62 + 2*(loc β)^61 + 2*(loc β)^60 + (loc β)^59 + (loc β)^56 + 2*(loc β)^55 + (loc β)^54 + 2*(loc β)^52 + (loc β)^51 + (loc β)^47 + (loc β)^46 - (loc β)^39 + (loc β)^38 + 2*(loc β)^36 + (loc β)^35 + 2*(loc β)^34 + 3*(loc β)^33 + (loc β)^32 + (loc β)^29 + 2*(loc β)^28 + (loc β)^27 + (loc β)^20 + (loc β)^19 - 2*(loc β)^2 + (loc β) - 2) * hb

set_option maxHeartbeats 5000000 in
theorem deltaU : ¬ Represents U Five.delta := by
  let E : 𝓞 T := betaInt^35 + betaInt^34 + 2*betaInt^33 + betaInt^31 + betaInt^30 + 2*betaInt^29 + betaInt^27 + 2*betaInt^25 + betaInt^24 + betaInt^23 + betaInt^21 + betaInt^20 + betaInt^18 + betaInt^16 + betaInt^15 + betaInt^14 + betaInt^12 - betaInt^11 - 2*betaInt^10 - betaInt^9 - 2*betaInt^7 - 3*betaInt^6 + betaInt^5 - betaInt^4 - betaInt^3 + betaInt^2 + betaInt + 1
  apply (reduce U Five.delta 69 (by decide) U_obstruction delta_val
    (b^34 + b^32 + b^30 + b^29 + b^28 + b^26 + b^19 + b + 1) (b^30 + b^29 + b^26) (-(1+b*loc (E:T))) (by rw [v.map_neg]; exact unit_poly E) ?_).2
  simp only [E, Five.delta, U, map_add, map_mul, map_sub, map_pow,
    map_one, map_ofNat, show algebraMap (𝓞 T) T betaInt = β from rfl, b]
  have hb : loc β ^ 37 = 2 := bp
  linear_combination ((loc β)^68 + (loc β)^67 + 2*(loc β)^66 + (loc β)^64 + (loc β)^63 + 2*(loc β)^62 + (loc β)^60 + 2*(loc β)^58 + (loc β)^57 + (loc β)^56 + (loc β)^54 + (loc β)^53 + (loc β)^51 + (loc β)^49 + (loc β)^48 + (loc β)^47 + (loc β)^45 - (loc β)^39 + (loc β)^38 - (loc β)^37 + (loc β)^35 + (loc β)^34 + (loc β)^33 + (loc β)^32 + (loc β)^31 + 2*(loc β)^30 + 2*(loc β)^29 + (loc β)^28 + (loc β)^27 + (loc β)^26 + (loc β)^20 + (loc β)^19 - 2*(loc β)^2 + (loc β) - 2) * hb


end LocalTests

end F537Curve


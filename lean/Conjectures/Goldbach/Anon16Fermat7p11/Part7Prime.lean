import Conjectures.Goldbach.Anon16Fermat7p11.Part7Parity

noncomputable section
namespace F711.D0
open NumberField IsDedekindDomain
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

abbrev O := 𝓞 L
def T : O := ⟨algebraMap K L t,t_int.map (IsScalarTower.toAlgHom ℤ K L)⟩

theorem cubic_T : T^3+T^2-2*T-1 = 0 := by
  apply NumberField.RingOfIntegers.ext
  have h := congrArg (algebraMap K L) cubic
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat] at h
  simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap,map_sub,map_mul,map_add,map_pow,
    map_zero,map_one,map_ofNat] using! h

def W (x : O) := 784*x^2-784*x-196

theorem integral_root : ∃ s : O, s^11 = W T := by
  let i := algebraMap K L
  let r := AdjoinRoot.root d0
  have hw : (W T : L) = i (784*t^2-784*t-196) := by
    simp only [W, map_sub,map_mul,map_pow,map_ofNat]
    rfl
  have he : r^11 * (W T : L) = 1 := by
    apply mul_left_cancel₀ (by norm_num : (196:L) ≠ 0)
    rw [← mul_assoc, show 196*r^11 = i (((2*t+3)^2)/7) from root_ident,
      hw, ← map_mul, mul_one]
    have hx : (2*t+3)^2/7 * (784*t^2-784*t-196) = 196 := by
      linear_combination (448*t+448)*cubic
    rw [hx,map_ofNat]
  have h : (r⁻¹)^11 = (W T : L) := by rw [inv_pow]; exact inv_eq_of_mul_eq_one_right he
  have hi : IsIntegral ℤ r⁻¹ := IsIntegral.of_pow (by decide : 0 < 11) (by
    rw [h]
    exact (W T).prop)
  refine ⟨⟨r⁻¹,hi⟩, NumberField.RingOfIntegers.ext ?_⟩
  exact (map_pow (algebraMap O L) (⟨r⁻¹,hi⟩ : O) 11).trans h

theorem ramified_power (v : HeightOneSpectrum O) (a b : O) (m n : ℕ)
    (ha : a ≠ 0) (hb : b ∉ v.asIdeal) (h : ∃ s : O, s^33 = a^m*b)
    (hm : m = 6 ∧ n = 11 ∨ m = 7 ∧ n = 33)
    (hv : a ∈ v.asIdeal) : v.asIdeal^n ∣ Ideal.span {a} := by
  obtain ⟨s,hs⟩ := h
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ v.asIdeal.zero_mem)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 33 ≠ 0)] at hs
    exact mul_ne_zero (pow_ne_zero _ ha) hb0 hs.symm
  have he := congrArg v.intValuation hs
  rw [map_pow,map_mul,map_pow,(v.intValuation_eq_one_iff_mem_primeCompl b).mpr hb,
    mul_one,v.intValuation_eq_exp_neg_multiplicity hs0,v.intValuation_eq_exp_neg_multiplicity ha,
    ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul, nsmul_eq_mul] at he
  have hl := (v.intValuation_lt_one_iff_mem _).mpr hv
  rw [v.intValuation_eq_exp_neg_multiplicity ha, ← WithZero.exp_zero,WithZero.exp_lt_exp] at hl
  rw [← v.intValuation_le_pow_iff_dvd, v.intValuation_eq_exp_neg_multiplicity ha,
    WithZero.exp_le_exp]
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at he ⊢ <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ramified_two_seven (v : HeightOneSpectrum O) :
    ((2:O) ∈ v.asIdeal → v.asIdeal^11 ∣ Ideal.span {(2:O)}) ∧
    ((7:O) ∈ v.asIdeal → v.asIdeal^33 ∣ Ideal.span {(7:O)}) := by
  let u := 244*T^2-196*T-135
  have hu : u ∉ v.asIdeal := by
    intro h
    have he : u * (108*T^2+244*T+89) = 1 := by
      unfold u
      linear_combination (26352*T+12016)*cubic_T
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (he ▸ v.asIdeal.mul_mem_right (108*T^2+244*T+89) h))
  obtain ⟨s,hs⟩ := integral_root
  have hp : s^33 = 2^6*7^7*u := by
    rw [show 33 = 11*3 by decide,pow_mul,hs]
    unfold W u
    linear_combination (481890304*T^3-1927561216*T^2+3975595008*T-7107881984)*cubic_T
  have h27 : ¬ ((2:O) ∈ v.asIdeal ∧ (7:O) ∈ v.asIdeal) := by
    rintro ⟨h₂,h₇⟩
    have he := v.asIdeal.sub_mem h₇ (v.asIdeal.mul_mem_left 3 h₂)
    rw [show (7:O) - 3*2 = 1 by norm_num] at he
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he)
  constructor
  · intro h
    refine ramified_power v 2 (7^7*u) 6 11 (by norm_num) ?_
      ⟨s, by rw [hp,mul_assoc]⟩ (by decide) h
    exact fun e => (v.isPrime.mem_or_mem e).elim
      (fun f => h27 ⟨h,v.isPrime.mem_of_pow_mem 7 f⟩) hu
  · intro h
    refine ramified_power v 7 (2^6*u) 7 33 (by norm_num) ?_
      ⟨s, by rw [hp, mul_comm ((2:O)^6), mul_assoc]⟩ (by decide) h
    exact fun e => (v.isPrime.mem_or_mem e).elim
      (fun f => h27 ⟨v.isPrime.mem_of_pow_mem 6 f,h⟩) hu

set_option maxHeartbeats 1200000 in
theorem ramified_eleven (v : HeightOneSpectrum O) (h : (11:O) ∈ v.asIdeal) :
    v.asIdeal^11 ∣ Ideal.span {(11:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let x := T
  have hx : x^3 + x^2 - 2*x - 1 = 0 := cubic_T
  let b := 5*x^2-3*x-5
  let c := -595395943981*x^2 + 477470472518*x + 330419824302
  have he : W x - b^11 = 11*c := by
    unfold W b c
    linear_combination (-48828125*x^19 + 371093750*x^18 - 898437500*x^17 + 109375000*x^16 + 2392187500*x^15 - 737640625*x^14 - 7551181250*x^13 + 8448906250*x^12 + 2081988750*x^11 + 2022431625*x^10 - 25699739945*x^9 + 40001397092*x^8 - 53088253287*x^7 + 102149096651*x^6 - 194695104258*x^5 + 345885863023*x^4 - 619944403013*x^3 + 1119355259176*x^2 - 2017285545929*x + 3634569239393)*hx
  have hc : c ∉ v.asIdeal := by
    intro hm
    have h1 : c*(-x^2+4*x) - 11*(565882195105*x^2 - 453802285787*x - 314040926584) = 1 := by
      unfold c
      linear_combination (595395943981*x - 3454450192423)*hx
    have h2 := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right (-x^2+4*x) hm)
      (v.asIdeal.mul_mem_right (565882195105*x^2 - 453802285787*x - 314040926584) h)
    rw [h1] at h2
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  let y := s-b
  let q := b^10 + 5*b^9*y + 15*b^8*y^2 + 30*b^7*y^3 + 42*b^6*y^4 + 42*b^5*y^5 + 30*b^4*y^6 + 15*b^3*y^7 + 5*b^2*y^8 + b*y^9
  have hy : y^11 = 11*(c-y*q) := by
    have hy' : (y+b)^11 - b^11 = 11*c := by
      rw [show y+b=s from sub_add_cancel _ _, hs]; exact he
    unfold q
    linear_combination hy'
  have hym : y ∈ v.asIdeal :=
    v.isPrime.mem_of_pow_mem 11 (by rw [hy]; exact v.asIdeal.mul_mem_right _ h)
  have hn : c-y*q ∉ v.asIdeal := by
    intro hm
    exact hc (by simpa using v.asIdeal.add_mem hm (v.asIdeal.mul_mem_right q hym))
  have hv := congrArg v.intValuation hy
  rw [map_mul, (v.intValuation_eq_one_iff_mem_primeCompl (c-y*q)).mpr hn, mul_one] at hv
  rw [← v.intValuation_le_pow_iff_dvd, ← hv, v.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow hym _

end F711.D0
end

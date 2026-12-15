import Conjectures.Goldbach.Anon16Fermat7p11.Part1Arithmetic

noncomputable section
namespace F711
namespace Coverage
open Polynomial NumberField
open scoped NumberField

private theorem phi_eq : PhiZ = cyclotomic 7 ℤ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime]
  norm_num [PhiZ, Phi, Finset.sum_range_succ]
  ring

section
variable (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {7} ℚ L]

private def integersEquiv : E ≃+* 𝓞 L := by
  let h := IsCyclotomicExtension.zeta_spec 7 ℚ L
  have hp : minpoly ℤ h.integralPowerBasis.gen = PhiZ := by
    rw [h.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe, phi_eq]
    exact (cyclotomic_eq_minpoly h (by decide)).symm
  refine (AdjoinRoot.equiv' PhiZ h.integralPowerBasis ?_ ?_).toRingEquiv
  · rw [hp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [← hp, minpoly.aeval]

private theorem rank_two : NumberField.Units.rank L = 2 := by
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 7) L (by decide),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7 L,
    Nat.totient_prime (by decide : Nat.Prime 7)]

private theorem torsion_power (x : NumberField.Units.torsion L) :
    ((x.val ^ 9) ^ 11) = x.val := by
  have ht := NumberField.Units.pow_torsionOrder_eq_one L x.property
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 7), ite_eq_right (by decide)] at ht
  rw [← pow_mul, show 9*11 = 2*7*7+1 by decide, pow_succ, pow_mul _ (2*7), ht, one_pow, one_mul]

-- Dirichlet coordinates modulo eleven, following the counting argument
-- in bangbangcow’s Anon16Fermat5p7.Part096, F57Residue (115f4e26e).
private abbrev Idx := Fin (NumberField.Units.rank L)
private def reprU (u : (𝓞 L)ˣ) :=
  (NumberField.Units.exist_unique_eq_mul_prod L u).exists.choose

omit [IsCyclotomicExtension {7} ℚ L] in
private theorem repr_eq (u : (𝓞 L)ˣ) :
    u = (reprU L u).1.val * ∏ i, NumberField.Units.fundSystem L i ^ (reprU L u).2 i :=
  (NumberField.Units.exist_unique_eq_mul_prod L u).exists.choose_spec

private def code (u : (𝓞 L)ˣ) (i : Idx L) : ZMod 11 := (reprU L u).2 i

private theorem same_code {u v : (𝓞 L)ˣ} (h : code L u = code L v) :
    ∃ w : (𝓞 L)ˣ, u = v * w^11 := by
  have hdiv : ∀ i : Idx L, ∃ z : ℤ, (reprU L u).2 i - (reprU L v).2 i = 11*z := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  choose a ha using hdiv
  let w := ∏ i : Idx L, NumberField.Units.fundSystem L i ^ a i
  have hp : (∏ i, NumberField.Units.fundSystem L i ^ (reprU L u).2 i) /
      (∏ i, NumberField.Units.fundSystem L i ^ (reprU L v).2 i) = w^11 := by
    unfold w
    rw [← Finset.prod_div_distrib, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [div_eq_mul_inv, ← zpow_sub, ha, mul_comm (11:ℤ), zpow_mul]
    norm_num
  refine ⟨((reprU L u).1.val ^ 9 / (reprU L v).1.val ^ 9) * w, ?_⟩
  rw [mul_pow, div_pow, torsion_power, torsion_power, ← hp]
  conv_lhs => rw [repr_eq L u]
  conv_rhs => lhs; rw [repr_eq L v]
  rw [← mul_div_mul_comm, mul_comm _ (_ / _), div_mul_cancel]

end

private theorem hzeta : Phi zeta = 0 := by
  have h : aeval zeta PhiZ = 0 := by rw [zeta, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa only [PhiZ, Phi, map_add, map_pow, map_one, aeval_X] using h

private def unitA : Eˣ :=
  Units.mkOfMulEqOne (1+zeta) (-(zeta+zeta^3+zeta^5)) (by
    have h := hzeta
    unfold Phi at h
    linear_combination -h)

private def unitB : Eˣ :=
  Units.mkOfMulEqOne (1+zeta^2) (1+zeta+zeta^4+zeta^5) (by
    have h := hzeta
    unfold Phi at h
    linear_combination zeta*h)

private abbrev Pair := Fin 11 × Fin 11
private def encode (a : Pair) : Eˣ := unitA^a.1.val * unitB^a.2.val

private theorem val_encode (a : Pair) :
    (encode a : E) = (1+zeta)^a.1.val * (1+zeta^2)^a.2.val := by
  rw [encode, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rfl

private abbrev R := ZMod 463

private def character (a : Pair) (r : R) : R :=
  ((1+r)^a.1.val * (1+r^2)^a.2.val)^42

private theorem same_char {a b : Pair} {w : Eˣ} (h : encode a = encode b * w^11)
    (r : R) (hr : Phi r = 0) : character a r = character b r := by
  have : Fact (Nat.Prime 463) := ⟨by norm_num⟩
  have he : PhiZ.eval₂ (Int.castRingHom R) r = 0 := by
    simpa [PhiZ, Phi, eval₂_add, eval₂_pow] using hr
  let ρ : E →+* R := AdjoinRoot.lift (Int.castRingHom R) r he
  have hz : ρ zeta = r := AdjoinRoot.lift_root _
  have hw : ρ (w : E) ≠ 0 := (w.isUnit.map ρ).ne_zero
  have huv := congrArg (fun x : Eˣ => ρ (x : E)) h
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, val_encode, map_mul, map_pow,
    map_add, map_one, hz] at huv
  unfold character
  rw [huv, mul_pow _ (ρ (w : E)^11), ← pow_mul (ρ (w : E))]
  rw [show 11*42 = 463-1 by decide, ZMod.pow_card_sub_one_eq_one hw, mul_one]

-- Multiply the characters in inverse pairs. The weights (4,2,1) and
-- (2,1,4) isolate the first and second exponents respectively.
private def chars (a : Pair) : R × R × R :=
  (character a 34 * character a 286, character a 118 * character a 412,
    character a 230 * character a 308)

private def isolate (x : R × R × R) : R × R :=
  (x.1^4 * x.2.1^2 * x.2.2, x.1^2 * x.2.1 * x.2.2^4)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem isolated (i j : Fin 11) :
    isolate (chars (i,j)) = ((15:R)^i.val, (247:R)^j.val) := by
  revert i j
  decide +kernel

private theorem separate {a b : Pair} {w : Eˣ} (h : encode a = encode b * w^11) :
    a = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  have hc : chars (i,j) = chars (k,l) := by
    unfold chars
    rw [same_char h 34 (by decide +kernel), same_char h 286 (by decide +kernel),
      same_char h 118 (by decide +kernel), same_char h 412 (by decide +kernel),
      same_char h 230 (by decide +kernel), same_char h 308 (by decide +kernel)]
  have hm := congrArg isolate hc
  rw [isolated, isolated, Prod.mk.injEq] at hm
  have hi : ∀ x y : Fin 11, (15:R)^x.val = 15^y.val → x = y := by decide +kernel
  have hj : ∀ x y : Fin 11, (247:R)^x.val = 247^y.val → x = y := by decide +kernel
  exact Prod.ext (hi i k hm.1) (hj j l hm.2)

private theorem coverageAux (L : Type) [Field L] [NumberField L]
    [IsCyclotomicExtension {7} ℚ L] : UnitCoverage := by
  let e : Eˣ ≃* (𝓞 L)ˣ := Units.mapEquiv (integersEquiv L).toMulEquiv
  let c : Eˣ → Idx L → ZMod 11 := fun u => code L (e u)
  have hpow {u v : Eˣ} (h : c u = c v) : ∃ w : Eˣ, u = v * w^11 := by
    obtain ⟨w,hw⟩ := same_code L (u := e u) (v := e v) h
    obtain ⟨z,rfl⟩ := e.surjective w
    exact ⟨z, e.injective (by rw [map_mul, map_pow, hw])⟩
  have hb : Function.Bijective (fun a : Pair => c (encode a)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b h
      obtain ⟨w,hw⟩ := hpow (u := encode a) (v := encode b) h
      exact separate hw
    · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, rank_two L,
        Fintype.card_prod, Fintype.card_fin]
      decide
  intro u
  obtain ⟨a,ha⟩ := hb.2 (c u)
  obtain ⟨w,hw⟩ := hpow (u := u) (v := encode a) ha.symm
  refine ⟨a.1,a.2,(w : E),?_⟩
  rw [hw, Units.val_mul, val_encode, Units.val_pow_eq_pow_val]

end Coverage

theorem coverage : UnitCoverage := by
  let L := CyclotomicField 7 ℚ
  have : IsCyclotomicExtension {7} ℚ L := by
    have h := CyclotomicField.isCyclotomicExtension 7 ℚ
    rw [Subsingleton.elim (CyclotomicField.algebra 7 ℚ) (DivisionRing.toRatAlgebra (R := L))] at h
    exact h
  exact Coverage.coverageAux L

end F711
end

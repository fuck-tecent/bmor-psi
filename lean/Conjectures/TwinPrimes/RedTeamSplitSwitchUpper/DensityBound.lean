import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.EulerAndLogDeriv

section PartDensitySix

open Polynomial NumberField

namespace TwinSwitch

def split (p : ℕ) : Prop :=
  ((Finset.range p).filter (fun a => (a^3+1) % p = (4*a) % p)).card = 3

namespace Density

noncomputable section

/-- Ordered differences of roots of the cubic satisfy this sextic. -/
def sextic : ℤ[X] := X ^ 6 - C 24 * X ^ 4 + C 144 * X ^ 2 - C 229

private def cubic : ℤ[X] := X ^ 3 - C 24 * X ^ 2 + C 144 * X - C 229

private def quadratic : ℤ[X] := X ^ 2 - C 229

theorem sextic_monic : sextic.Monic := by unfold sextic; monicity!

theorem sextic_degree : sextic.natDegree = 6 := by unfold sextic; compute_degree!

private theorem cubic_monic : cubic.Monic := by unfold cubic; monicity!

private theorem cubic_degree : cubic.natDegree = 3 := by unfold cubic; compute_degree!

private theorem quadratic_monic : quadratic.Monic := by unfold quadratic; monicity!

private theorem quadratic_degree : quadratic.natDegree = 2 := by unfold quadratic; compute_degree!

private theorem cubic_irreducible : Irreducible (cubic.map (algebraMap ℤ ℚ)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (cubic_monic.irreducible_iff_irreducible_map_fraction_map).mp
  apply cubic_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5))
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_monic.natDegree_map, cubic_degree]
    decide
  · simp only [Polynomial.IsRoot, cubic, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, eval_sub, eval_add, eval_mul, eval_pow,
      eval_X, eval_C]
    simp only [map_ofNat]
    decide

private theorem quadratic_irreducible : Irreducible (quadratic.map (algebraMap ℤ ℚ)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply (quadratic_monic.irreducible_iff_irreducible_map_fraction_map).mp
  apply quadratic_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7))
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic_monic.natDegree_map, quadratic_degree]
    decide
  · simp only [Polynomial.IsRoot, quadratic, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval_sub, eval_pow, eval_X, eval_C]
    simp only [map_ofNat]
    decide

private theorem degree_dvd {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (z : K) (hz : aeval z (sextic.map (algebraMap ℤ ℚ)) = 0) :
    6 ∣ Module.finrank ℚ K := by
  have he : z ^ 6 - 24 * z ^ 4 + 144 * z ^ 2 - 229 = 0 := by
    simp only [sextic, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] at hz
    simpa only [map_ofNat] using hz
  have hc : aeval (z^2) (cubic.map (algebraMap ℤ ℚ)) = 0 := by
    simp only [cubic, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [map_ofNat]
    linear_combination he
  have hq : aeval (z * (z^2 - 12)) (quadratic.map (algebraMap ℤ ℚ)) = 0 := by
    simp only [quadratic, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_pow, aeval_X, aeval_C]
    simp only [map_ofNat]
    linear_combination he
  have hd₃ := minpoly.degree_dvd (IsIntegral.of_finite (R := ℚ) (z^2))
  have hd₂ := minpoly.degree_dvd (IsIntegral.of_finite (R := ℚ) (z * (z^2 - 12)))
  rw [← minpoly.eq_of_irreducible_of_monic cubic_irreducible hc (cubic_monic.map _),
    cubic_monic.natDegree_map, cubic_degree] at hd₃
  rw [← minpoly.eq_of_irreducible_of_monic quadratic_irreducible hq (quadratic_monic.map _),
    quadratic_monic.natDegree_map, quadratic_degree] at hd₂
  omega

def g : ℚ[X] := sextic.map (algebraMap ℤ ℚ)

theorem g_ne : g ≠ 0 := (sextic_monic.map _).ne_zero

theorem g_irreducible : Irreducible g := by
  have hdeg : g.natDegree = 6 := (sextic_monic.natDegree_map _).trans sextic_degree
  obtain ⟨d, hd, hdg⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos g (by omega)) g_ne
  let : Fact (Irreducible d) := ⟨hd⟩
  let : FiniteDimensional ℚ (AdjoinRoot d) := (AdjoinRoot.powerBasis hd.ne_zero).finite
  have hdvd := degree_dvd (AdjoinRoot.root d) (by
    exact (AdjoinRoot.aeval_eq g).trans (AdjoinRoot.mk_eq_zero.mpr hdg))
  rw [(AdjoinRoot.powerBasis hd.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at hdvd
  exact (associated_of_dvd_of_natDegree_le hdg g_ne (hdeg.le.trans <|
    Nat.le_of_dvd hd.natDegree_pos hdvd)).irreducible hd

end

end Density
end TwinSwitch

end PartDensitySix

section PartDensityField

open Polynomial NumberField
open scoped NumberField

namespace TwinSwitch.Density

noncomputable section

instance : Fact (Irreducible g) := ⟨g_irreducible⟩

abbrev K := AdjoinRoot g

def basis : PowerBasis ℚ K := AdjoinRoot.powerBasis g_ne

instance : NumberField K := by
  let : Module.Finite ℚ K := basis.finite
  exact NumberField.of_module_finite ℚ K

theorem root_eq : aeval basis.gen g = 0 := by
  change aeval (AdjoinRoot.root g) g = 0
  exact (AdjoinRoot.aeval_eq g).trans AdjoinRoot.mk_self

theorem root_integral : IsIntegral ℤ basis.gen := by
  refine ⟨sextic, sextic_monic, ?_⟩
  change aeval basis.gen sextic = 0
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact root_eq

def θ : 𝓞 K := ⟨basis.gen, root_integral⟩

theorem minpoly_θ : minpoly ℤ θ = sextic := by
  rw [← RingOfIntegers.minpoly_coe]
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
  exact (minpoly.eq_of_irreducible_of_monic g_irreducible root_eq
    (sextic_monic.map _)).symm

/-- A discriminant denominator suffices. Its numerical value will play no role. -/
private theorem exponent_ne_of_integral_basis {F : Type*} [Field F] [NumberField F]
    (B : PowerBasis ℚ F) (h : IsIntegral ℤ B.gen) :
    NumberField.RingOfIntegers.exponent (K := F) ⟨B.gen, h⟩ ≠ 0 := by
  let α : 𝓞 F := ⟨B.gen, h⟩
  have hd : IsIntegral ℤ (Algebra.discr ℚ B.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [B.basis_eq_pow]
    exact h.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hd
  have hn0 : n ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hn
    exact (Algebra.discr_isUnit_of_basis ℚ B.basis).ne_zero hn.symm
  have hmem : n ∈ Ideal.under ℤ (conductor ℤ α) := by
    rw [Ideal.under_def, Ideal.mem_comap]
    apply mem_conductor_iff.mpr
    intro b
    have hb := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := B) h b.isIntegral_coe
    rw [← hn, Algebra.adjoin_singleton_eq_range_aeval] at hb
    obtain ⟨f, hf⟩ := hb
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨f, RingOfIntegers.coe_injective ?_⟩
    change algebraMap (𝓞 F) F (aeval α f) = _
    rw [← aeval_algebraMap_apply, map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℤ ℚ F, ← Algebra.smul_def]
    exact hf
  intro hz
  have hbot : Ideal.under ℤ (conductor ℤ α) = ⊥ := Ideal.absNorm_eq_zero_iff.mp hz
  rw [hbot, Ideal.mem_bot] at hmem
  exact hn0 hmem

theorem exponent_θ_ne : θ.exponent ≠ 0 :=
  exponent_ne_of_integral_basis basis root_integral

end
end TwinSwitch.Density

end PartDensityField

section PartDensitySplit

open Polynomial

namespace TwinSwitch.Density

private theorem diff_relations {F : Type*} [Field F] {x y : F}
    (hx : x ^ 3 + 1 = 4 * x) (hy : y ^ 3 + 1 = 4 * y) (hxy : x ≠ y) :
    ((x-y)^2 - 4) * (x+y) = -3 ∧ 3 * (x+y)^2 = 16 - (x-y)^2 := by
  have hsum : x^2 + x*y + y^2 = 4 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y) * (x^2 + x*y + y^2 - 4) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  constructor
  · linear_combination (y - 2*x) * hsum + 3 * hx
  · linear_combination 4 * hsum

private theorem diff_root {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (hx : x ^ 3 + 1 = 4 * x) (hy : y ^ 3 + 1 = 4 * y) (hxy : x ≠ y) :
    (sextic.map (Int.castRingHom (ZMod p))).IsRoot (x-y) := by
  obtain ⟨hs, ht⟩ := diff_relations hx hy hxy
  simp only [Polynomial.IsRoot, sextic, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, eval_sub,
    eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp only [map_ofNat]
  linear_combination ((x-y)^2-4)^2 * ht - 3 * (((x-y)^2-4)*(x+y) - 3) * hs

private theorem diff_inj {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (R : Finset (ZMod p)) (hR : ∀ x ∈ R, x ^ 3 + 1 = 4 * x) :
    Set.InjOn (fun z : ZMod p × ZMod p => z.1 - z.2) R.offDiag := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hxy
  obtain ⟨hu, hv, hm⟩ := Finset.mem_offDiag.mp huv
  have h₁ := (diff_relations (hR x hx) (hR y hy) hn).1
  have h₂ := (diff_relations (hR u hu) (hR v hv) hm).1
  change x - y = u - v at he
  rw [← he] at h₂
  have hcast (n : ℕ) (hn : 0 < n) (hn' : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hn', ZMod.val_zero] at hv
    omega
  have h₂p : (2 : ZMod p) ≠ 0 := by exact_mod_cast hcast 2 (by decide) (by omega)
  have h₃p : (3 : ZMod p) ≠ 0 := by exact_mod_cast hcast 3 (by decide) hp
  have hne : (x-y)^2 - 4 ≠ 0 := by
    intro h
    rw [h, zero_mul] at h₁
    exact (neg_ne_zero.mpr h₃p) h₁.symm
  have hs := mul_left_cancel₀ hne (h₁.trans h₂.symm)
  have hxu : x = u := by
    apply mul_left_cancel₀ h₂p
    linear_combination hs + he
  exact Prod.ext hxu (by rw [hxu] at hs; exact add_left_cancel hs)

theorem six_roots {p : ℕ} (hp : p.Prime) (hp' : 3 < p) (hs : TwinSwitch.split p) :
    ∃ R : Finset (ZMod p), R.card = 6 ∧
      ∀ x ∈ R, (sextic.map (Int.castRingHom (ZMod p))).IsRoot x := by
  let : Fact p.Prime := ⟨hp⟩
  let S := (Finset.range p).filter (fun a => (a^3+1) % p = (4*a) % p)
  let R : Finset (ZMod p) := S.image Nat.cast
  have hR : R.card = 3 := by
    refine (Finset.card_image_of_injOn ?_).trans hs
    intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] using
      congrArg ZMod.val hxy
  have hroot : ∀ x ∈ R, x ^ 3 + 1 = 4 * x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have he := congrArg (fun a : ℕ => (a : ZMod p)) (Finset.mem_filter.mp hi).2
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using he
  refine ⟨R.offDiag.image (fun z => z.1 - z.2), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn (diff_inj hp' R hroot), Finset.offDiag_card, hR]
  · intro t ht
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx, hy, hn⟩ := Finset.mem_offDiag.mp hxy
    exact diff_root (hroot x hx) (hroot y hy) hn

end TwinSwitch.Density

end PartDensitySplit

section PartDensityIdeals

open Polynomial NumberField
open scoped NumberField

namespace TwinSwitch.Density

noncomputable section

abbrev Place (F : Type*) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

theorem six_ideals {p : ℕ} (hp : p.Prime) (hp' : 3 < p)
    (hpθ : θ.exponent < p) (hs : TwinSwitch.split p) :
    ∃ S : Finset (Place K), S.card = 6 ∧ ∀ P ∈ S, Ideal.absNorm P.asIdeal = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hbad : ¬ p ∣ θ.exponent := fun hd => (Nat.not_lt.mpr
    (Nat.le_of_dvd (Nat.pos_of_ne_zero exponent_θ_ne) hd)) hpθ
  obtain ⟨R, hcard, hroot⟩ := six_roots hp hp' hs
  have hmod (r : R) : X - C r.val ∈ θ.monicFactorsMod p := by
    apply NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mpr
    refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩
    rw [minpoly_θ, dvd_iff_isRoot]
    exact hroot r r.property
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hbad
  let V := fun r : R => e.symm ⟨X - C r.val, hmod r⟩
  have hnorm (r : R) : Ideal.absNorm (V r).val = p := by
    rw [← Ideal.pow_inertiaDeg p (V r).val]
    have he := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
      hbad (hmod r)
    change (V r).val.inertiaDeg ℤ = _ at he
    rw [he, natDegree_X_sub_C, pow_one]
  let U : R → Place K := fun r => ⟨(V r).val, inferInstance, by
    intro h
    have he := hnorm r
    rw [h, Ideal.absNorm_bot] at he
    exact hp.ne_zero he.symm⟩
  have hinj : Function.Injective U := by
    intro r t h
    have he : V r = V t := Subtype.ext (congrArg (fun w : Place K => w.asIdeal) h)
    have hh := e.symm.injective he
    have hx : X - C r.val = X - C t.val := congrArg Subtype.val hh
    exact Subtype.ext (Polynomial.C_injective (sub_right_injective hx))
  refine ⟨R.attach.image U, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard]
  · intro P hP
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hP
    exact hnorm r

end
end TwinSwitch.Density

end PartDensityIdeals

section PartDensityMoment

open Polynomial MeasureTheory Set Filter Real
open scoped Topology

namespace TwinSwitch.Density

noncomputable section

def test (Q : ℝ[X]) (y : ℝ) : ℝ := y * (1-y) * Q.eval y

def moment (Q : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (Q.natDegree+1),
    Q.coeff i * Real.log (((i : ℝ)+2)/((i : ℝ)+1))

theorem test_eq_sum (Q : ℝ[X]) (y : ℝ) :
    test Q y = ∑ i ∈ Finset.range (Q.natDegree+1),
      Q.coeff i * (y^(i+1) - y^(i+2)) := by
  rw [test, eval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def kernel (i : ℕ) (x : ℝ) :=
  x⁻¹ * (exp (-(((i : ℝ)+1)*x)) - exp (-(((i : ℝ)+2)*x)))

private theorem kernel_limit (i : ℕ) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, kernel i x)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (log (((i : ℝ)+2)/((i : ℝ)+1)))) := by
  have hc : Continuous (fun t : ℝ => exp (-t)) := by fun_prop
  have h := Frullani.tendsto_intervalIntegral (a := (i : ℝ)+1) (b := (i : ℝ)+2)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) (by positivity) (by positivity)
    (L := 1) (by simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0))
    tendsto_exp_neg_atTop_nhds_zero
  simpa only [kernel, smul_eq_mul, sub_zero, mul_one] using h

theorem test_continuous (Q : ℝ[X]) : Continuous (test Q) := by
  unfold test
  fun_prop

theorem continuous_div_interval {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => x⁻¹ * f x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hx : ∀ x ∈ uIcc a b, x ≠ 0 :=
    fun _ h => ne_of_gt ((lt_min ha hb).trans_le h.1)
  exact (continuousOn_id.inv₀ hx).mul hf.continuousOn

theorem moment_limit (Q : ℝ[X]) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, x⁻¹ * test Q (exp (-x)))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (moment Q)) := by
  have h := tendsto_finsetSum (Finset.range (Q.natDegree+1)) fun i _ =>
    (kernel_limit i).const_mul (Q.coeff i)
  apply h.congr'
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
      (eventually_gt_atTop (0 : ℝ))] with ⟨a,b⟩ hab
  have ha : 0 < a := hab.1
  have hb : 0 < b := hab.2
  have hint (i : ℕ) : IntervalIntegrable (kernel i) volume a b := by
    apply continuous_div_interval ha hb
    fun_prop
  change (∑ i ∈ Finset.range (Q.natDegree+1), Q.coeff i * ∫ x in a..b, kernel i x) =
    (∫ x in a..b, x⁻¹ * test Q (exp (-x)))
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := fun i x => Q.coeff i * kernel i x)
    (fun i _ => (hint i).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [test_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernel, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    mul_neg]
  ring

end
end TwinSwitch.Density

end PartDensityMoment

section PartDensityLocal

open Real Polynomial Set

namespace TwinSwitch.Density

noncomputable section

def edge (L u : ℝ) : ℝ := 1 + u / L

def weight (L u n : ℝ) : ℝ := -log (1 - n ^ (-edge L u))

def cost (Q : ℝ[X]) (L n : ℝ) :=
  ∑ i ∈ Finset.range (Q.natDegree+1),
    Q.coeff i * (weight L ((i : ℝ)+1) n - weight L ((i : ℝ)+2) n)

theorem edge_gt {L u : ℝ} (hL : 0 < L) (hu : 0 < u) : 1 < edge L u :=
  lt_add_of_pos_right _ (div_pos hu hL)

theorem scaled_mem {L n : ℝ} (hL : 0 < L) (hn : 1 < n) :
    exp (-(log n / L)) ∈ Icc (0 : ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos (log_pos hn) hL).le)⟩

private theorem power {L n : ℝ} (hn : 1 < n) (i : ℕ) :
    n ^ (-edge L i) = n⁻¹ * exp (-(log n / L)) ^ i := by
  have hp : 0 < n := by linarith
  have hinv : n⁻¹ = exp (-log n) := by rw [exp_neg, exp_log hp]
  rw [rpow_def_of_pos hp, ← Real.exp_nat_mul, hinv, ← exp_add]
  congr 1
  unfold edge
  ring

private theorem row {L n : ℝ} (hL : 0 < L) (hn : 1 < n) {i : ℕ} (hi : 0 < i) :
    HasSum (fun k : ℕ =>
      (n⁻¹ * exp (-(log n / L)) ^ i) ^ (k+1) / ((k : ℝ) + 1)) (weight L i n) := by
  simp_rw [← power hn]
  unfold weight
  apply hasSum_pow_div_log_of_abs_lt_one
  have hpos : 0 < n := by linarith
  rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have h := edge_gt hL (show (0 : ℝ) < i by exact_mod_cast hi)
  exact Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)

theorem cost_ge {L n : ℝ} (hL : 0 < L) (hn : 1 < n) (Q : ℝ[X])
    (hQ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y) :
    n⁻¹ * test Q (exp (-(log n / L))) ≤ cost Q L n := by
  let y := exp (-(log n / L))
  have hy : y ∈ Icc (0 : ℝ) 1 := scaled_mem hL hn
  have hr (i : ℕ) :=
    ((row hL hn (Nat.succ_pos i)).sub (row hL hn (Nat.succ_pos (i+1)))).mul_left (Q.coeff i)
  have hs : HasSum (fun k : ℕ => (n⁻¹)^(k+1) / ((k : ℝ)+1) *
      test Q (y^(k+1))) (cost Q L n) := by
    have h := hasSum_sum (s := Finset.range (Q.natDegree+1)) fun i _ => hr i
    simp only [Nat.cast_succ, show ∀ i : ℕ,
      (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by intro i; ring] at h
    apply h.congr_fun
    intro k
    rw [test_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    symm
    change Q.coeff i * ((n⁻¹ * y ^ (i+1)) ^ (k+1) / ((k : ℝ)+1) -
      (n⁻¹ * y ^ (i+2)) ^ (k+1) / ((k : ℝ)+1)) = _
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i+1), mul_comm (i+2), pow_mul, pow_mul]
    ring
  have hnonneg (k : ℕ) : 0 ≤ (n⁻¹)^(k+1) / ((k : ℝ)+1) * test Q (y^(k+1)) := by
    have hpos : 0 < n := by linarith
    exact mul_nonneg (by positivity) (hQ _ ⟨pow_nonneg hy.1 _, pow_le_one₀ hy.1 hy.2⟩)
  have hle := hs.summable.le_tsum 0 (fun j _ => hnonneg j)
  rw [hs.tsum_eq] at hle
  simpa [y] using hle

theorem cost_nonneg {L n : ℝ} (hL : 0 < L) (hn : 1 < n) (Q : ℝ[X])
    (hQ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y) : 0 ≤ cost Q L n :=
  le_trans (mul_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ n)) (hQ _ (scaled_mem hL hn)))
    (cost_ge hL hn Q hQ)

end
end TwinSwitch.Density

end PartDensityLocal

section PartDensityEuler

open Polynomial NumberField Filter Real
open scoped Topology

namespace TwinSwitch.Density

noncomputable section

def zlog (L u : ℝ) := Real.log ‖dedekindZeta K (edge L u)‖

def total (Q : ℝ[X]) (L : ℝ) :=
  ∑ i ∈ Finset.range (Q.natDegree+1),
    Q.coeff i * (zlog L ((i : ℝ)+1) - zlog L ((i : ℝ)+2))

theorem norm_gt (v : Place K) : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
  have h := AlpogeCubic229.two_le_absNorm_heightOne K v
  exact_mod_cast (show 1 < Ideal.absNorm v.asIdeal by omega)

private def factor (s : ℝ) (v : Place K) :=
  (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(s : ℂ)))⁻¹

private theorem factor_norm {s : ℝ} (hs : 1 < s) (v : Place K) :
    ‖factor s v‖ = (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))⁻¹ := by
  have hx := norm_gt v
  have hp : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
  have hn := Real.rpow_lt_one_of_one_lt_of_neg hx (show -s < 0 by linarith)
  have he := Complex.ofReal_cpow hp.le (-s)
  rw [Complex.ofReal_natCast, Complex.ofReal_neg] at he
  rw [factor, norm_inv, ← he, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr hn.le)]

private theorem factor_ge {s : ℝ} (hs : 1 < s) (v : Place K) :
    1 ≤ ‖factor s v‖ := by
  rw [factor_norm hs v]
  have hx := norm_gt v
  have hn := Real.rpow_lt_one_of_one_lt_of_neg hx (show -s < 0 by linarith)
  exact one_le_inv₀ (sub_pos.mpr hn) |>.mpr (sub_le_self _ (by positivity))

private theorem weight_hasSum {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    HasSum (fun v : Place K => weight L u (Ideal.absNorm v.asIdeal)) (zlog L u) := by
  classical
  have hs := edge_gt hL hu
  have hp := AlpogeCubic229.hasProd_dedekindZeta K (s := edge L u) hs
  change Tendsto (fun S : Finset (Place K) => ∏ v ∈ S, factor (edge L u) v)
    atTop (𝓝 (dedekindZeta K (edge L u))) at hp
  have hn : (1 : ℝ) ≤ ‖dedekindZeta K (edge L u)‖ := by
    apply ge_of_tendsto hp.norm
    filter_upwards with S
    rw [Complex.norm_prod]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.prod_insert hv]
      exact one_le_mul_of_one_le_of_one_le (factor_ge hs v) ih
  change Tendsto (fun S : Finset (Place K) =>
    ∑ v ∈ S, weight L u (Ideal.absNorm v.asIdeal)) atTop _
  apply (hp.norm.log (by linarith)).congr'
  filter_upwards with S
  rw [Complex.norm_prod, Real.log_prod (fun v _ => ne_of_gt (zero_lt_one.trans_le (factor_ge hs v)))]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [factor_norm hs v, Real.log_inv]
  rfl

theorem cost_hasSum {L : ℝ} (hL : 0 < L) (Q : ℝ[X]) :
    HasSum (fun v : Place K => cost Q L (Ideal.absNorm v.asIdeal)) (total Q L) := by
  exact hasSum_sum (s := Finset.range (Q.natDegree + 1)) fun i _ =>
    ((weight_hasSum hL (show 0 < (i : ℝ)+1 by positivity)).sub
      (weight_hasSum hL (show 0 < (i : ℝ)+2 by positivity))).mul_left (Q.coeff i)

end
end TwinSwitch.Density

end PartDensityEuler

section PartDensityLimit

open Polynomial NumberField Filter Real
open scoped Topology

namespace TwinSwitch.Density

private theorem residue_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L : ℝ => (u / L) * ‖dedekindZeta K (edge L u)‖)
      atTop (𝓝 (dedekindZeta_residue K)) := by
  have he : Tendsto (fun L : ℝ => edge L u) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [edge] using (tendsto_id.const_div_atTop u).const_add 1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact edge_gt hL hu
  have h := ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp he).norm
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos K).le] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, norm_mul, edge, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left,
    Complex.norm_of_nonneg (div_pos hu hL).le]

private theorem log_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L => zlog L u - log L) atTop
      (𝓝 (log (dedekindZeta_residue K) - log u)) := by
  have h := residue_limit hu
  refine ((h.log (dedekindZeta_residue_ne_zero K)).sub_const (log u)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h.eventually_ne (dedekindZeta_residue_ne_zero K)] with L hL hn
  rw [log_mul (div_pos hu hL).ne' (right_ne_zero_of_mul hn), log_div hu.ne' hL.ne']
  unfold zlog
  ring

private theorem diff_limit (i : ℕ) :
    Tendsto (fun L => zlog L ((i : ℝ)+1) - zlog L ((i : ℝ)+2)) atTop
      (𝓝 (log (((i : ℝ)+2)/((i : ℝ)+1)))) := by
  have hu : 0 < (i : ℝ)+1 := by positivity
  have hv : 0 < (i : ℝ)+2 := by positivity
  simpa only [log_div hv.ne' hu.ne', sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    using (log_limit hu).sub (log_limit hv)

theorem total_limit (Q : ℝ[X]) :
    Tendsto (total Q) atTop (𝓝 (moment Q)) :=
  tendsto_finsetSum (Finset.range (Q.natDegree + 1))
    fun i _ => (diff_limit i).const_mul (Q.coeff i)

end TwinSwitch.Density

end PartDensityLimit

section PartDensityCutoff

open Polynomial MeasureTheory Set Filter Real
open scoped Topology

namespace TwinSwitch.Density

noncomputable section

def integrand (Q : ℝ[X]) (x : ℝ) := x⁻¹ * test Q (exp (-x))

theorem integrable {a b : ℝ} (Q : ℝ[X]) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (integrand Q) volume a b :=
  continuous_div_interval ha hb ((test_continuous Q).comp (show Continuous (fun x : ℝ => exp (-x)) by fun_prop))

theorem moment_add_C (Q : ℝ[X]) (c : ℝ) :
    moment (Q + C c) = moment Q + c * log 2 := by
  have h := (moment_limit Q).add (moment_limit (C c))
  have hm : moment (C c) = c * log 2 := by simp [moment]
  rw [hm] at h
  apply tendsto_nhds_unique (moment_limit (Q + C c))
  apply h.congr'
  filter_upwards [prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
    (eventually_gt_atTop (0 : ℝ))] with ⟨a,b⟩ hab
  change (∫ x in a..b, integrand Q x) + (∫ x in a..b, integrand (C c) x) =
    ∫ x in a..b, integrand (Q + C c) x
  rw [← intervalIntegral.integral_add (integrable Q hab.1 hab.2) (integrable (C c) hab.1 hab.2)]
  apply intervalIntegral.integral_congr
  intro x _
  simp [integrand, test, mul_add]

private theorem nonpos_integral {a b : ℝ} (Q : ℝ[X]) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, test Q (exp (-x)) ≤ 0) :
    (∫ x in a..b, integrand Q x) ≤ 0 := by
  have hm := intervalIntegral.integral_mono_on hab (integrable Q ha (ha.trans_le hab))
    (intervalIntegrable_const (c := (0 : ℝ))) fun x hx =>
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ha.le.trans hx.1)) (h x hx)
  simpa using hm

theorem moment_bound_general {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (Q : ℝ[X])
    {U : ℝ} (hm : (∫ x in A..B, integrand Q x) ≤ U)
    (h₀ : ∀ x : ℝ, 0 < x → (x ≤ A ∨ B ≤ x) → test Q (exp (-x)) ≤ 0) :
    moment Q ≤ U := by
  have hB := hA.trans_le hAB
  refine le_of_tendsto (moment_limit Q) ?_
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ A :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds hA)))
  filter_upwards [prod_mem_prod ha (eventually_ge_atTop B)] with ⟨a,b⟩ hab
  have ha₀ : 0 < a := hab.1.1
  have haA : a ≤ A := hab.1.2
  have hBb : B ≤ b := hab.2
  have hb := hB.trans_le hBb
  change (∫ x in a..b, integrand Q x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable Q ha₀ hB) (integrable Q hB hb),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable Q ha₀ hA) (integrable Q hA hB)]
  have hl := nonpos_integral Q ha₀ haA fun x hx => h₀ x (ha₀.trans_le hx.1) (Or.inl hx.2)
  have hr := nonpos_integral Q hB hBb fun x hx => h₀ x (hB.trans_le hx.1) (Or.inr hx.1)
  linarith

theorem moment_bound {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (Q : ℝ[X])
    (h₁ : ∀ x : ℝ, 0 < x → test Q (exp (-x)) ≤ 1)
    (h₀ : ∀ x : ℝ, 0 < x → (x ≤ A ∨ B ≤ x) → test Q (exp (-x)) ≤ 0) :
    moment Q ≤ log (B/A) := by
  have hB := hA.trans_le hAB
  refine moment_bound_general hA hAB Q ?_ h₀
  have hz : (0 : ℝ) ∉ uIcc A B := by
    rw [uIcc_of_le hAB]
    exact fun h => hA.not_ge h.1
  rw [← integral_inv hz]
  refine intervalIntegral.integral_mono_on hAB (integrable Q hA hB)
    (ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (fun x hx h => hz (h ▸ hx)))) ?_
  intro x hx
  have hpos := hA.trans_le hx.1
  exact mul_le_of_le_one_right (inv_nonneg.mpr hpos.le) (h₁ x hpos)

end
end TwinSwitch.Density

end PartDensityCutoff

section PartDensityMajorant

open Polynomial Set Filter Real
open scoped Topology

namespace TwinSwitch.Density

private theorem margin {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ A B η : ℝ, 0 < A ∧ A < a ∧ b < B ∧ 0 < η ∧
      log (B/A) + 2*η*log 2 < log (b/a) + ε := by
  have hc : ContinuousAt (fun x : ℝ => log ((b+x)/(a-x)) + 2*x*log 2) 0 := by
    fun_prop (disch := simp [ha.ne', hb.ne'])
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 0,
      log ((b+x)/(a-x)) + 2*x*log 2 < log (b/a) + ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨x, hx, hx', ht⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)).and ht)).exists
  change 0 < x at hx
  exact ⟨a-x, b+x, x, by linarith, by linarith, by linarith, hx, ht⟩

theorem bump {A a b B : ℝ} (hA : A < a) (hB : b < B) :
    ∃ f : C(ℝ, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (exp (-b)) (exp (-a)), f x = 1) ∧
      (∀ x : ℝ, (x ≤ A ∨ B ≤ x) → f (exp (-x)) = 0) := by
  have hd : Disjoint (Ioo (exp (-B)) (exp (-A)))ᶜ (Icc (exp (-b)) (exp (-a))) := by
    refine Set.disjoint_left.mpr ?_
    intro x h₁ h₂
    exact h₁ ⟨(exp_lt_exp.mpr (neg_lt_neg hB)).trans_le h₂.1,
      h₂.2.trans_lt (exp_lt_exp.mpr (neg_lt_neg hA))⟩
  obtain ⟨f,hf₀,hf₁,hf⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_Ioo.isClosed_compl isClosed_Icc hd
  refine ⟨f,hf,fun _ hx => hf₁ hx,?_⟩
  intro x hx
  apply hf₀
  rintro ⟨hb,ha⟩
  rcases hx with h | h
  · exact ha.not_ge (exp_le_exp.mpr (neg_le_neg h))
  · exact hb.not_ge (exp_le_exp.mpr (neg_le_neg h))

private theorem approx {A a b B η : ℝ} (hA : 0 < A) (hAa : A < a)
    (hab : a ≤ b) (hbB : b < B) (hη : 0 < η) :
    ∃ Q : ℝ[X], (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y) ∧
      (∀ x ∈ Icc a b, 1 ≤ test Q (exp (-x))) ∧
      moment Q ≤ log (B/A) + 2*η*log 2 := by
  obtain ⟨f,hf,hf₁,hf₀⟩ := bump hAa hbB
  let d := exp (-B) * (1 - exp (-A))
  have hd : 0 < d := mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)))
  let D := fun y : ℝ => max d (y*(1-y))
  have hD (y : ℝ) : 0 < D y := hd.trans_le (le_max_left _ _)
  let H := fun y : ℝ => f y / D y
  have hc : Continuous H := by
    apply f.continuous.div
    · unfold D
      fun_prop
    · exact fun y => (hD y).ne'
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 H hc.continuousOn η hη
  let Q := P - C η
  have hupper (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : test Q y ≤ f y := by
    have hp : Q.eval y ≤ H y := by
      simp only [Q, eval_sub, eval_C]
      linarith [(abs_lt.mp (hP y hy)).2]
    have hn : 0 ≤ H y := div_nonneg (hf y).1 (hD y).le
    calc
      test Q y ≤ y*(1-y)*H y := mul_le_mul_of_nonneg_left hp
        (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      _ ≤ D y * H y := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
      _ = f y := mul_div_cancel₀ _ (hD y).ne'
  have hlower (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      y*(1-y)*H y ≤ test (Q + C (2*η)) y := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
    simp only [Q, eval_sub, eval_C, eval_add]
    linarith [(abs_lt.mp (hP y hy)).1]
  have hy (x : ℝ) (hx : 0 < x) : exp (-x) ∈ Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le⟩
  refine ⟨Q + C (2*η), ?_, ?_, ?_⟩
  · intro y hy
    exact (mul_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))
      (div_nonneg (hf y).1 (hD y).le)).trans (hlower y hy)
  · intro x hx
    have hxA := hAa.trans_le hx.1
    have hxB := hx.2.trans_lt hbB
    refine le_trans ?_ (hlower _ (hy x (hA.trans hxA)))
    have hde : D (exp (-x)) = exp (-x) * (1 - exp (-x)) := by
      apply max_eq_right
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hxB.le))
        (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hxA.le)) 1)
        (sub_nonneg.mpr (hy A hA).2) (exp_pos _).le
    have hone := hf₁ _ ⟨exp_le_exp.mpr (neg_le_neg hx.2), exp_le_exp.mpr (neg_le_neg hx.1)⟩
    unfold H
    rw [← hde, mul_div_cancel₀ _ (hD _).ne', hone]
  · rw [moment_add_C]
    refine add_le_add_left (moment_bound hA ((hAa.le.trans hab).trans hbB.le) Q ?_ ?_) _
    · exact fun x hx => (hupper _ (hy x hx)).trans (hf _).2
    · exact fun x hx hx' => (hupper _ (hy x hx)).trans_eq (hf₀ _ hx')

theorem majorant {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ Q : ℝ[X], (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y) ∧
      (∀ x ∈ Icc a b, 1 ≤ test Q (exp (-x))) ∧ moment Q < log (b/a) + ε := by
  obtain ⟨A,B,η,hA,hAa,hbB,hη,hcost⟩ := margin ha (ha.trans_le hab) hε
  obtain ⟨Q,hQ₀,hQ₁,hQ⟩ := approx hA hAa hab hbB hη
  exact ⟨Q,hQ₀,hQ₁,hQ.trans_lt hcost⟩

end TwinSwitch.Density

end PartDensityMajorant

section PartDensityBound

open Polynomial NumberField Filter Set Real

namespace TwinSwitch

namespace Density

theorem sum_le_total {a b L : ℝ} (hL : 0 < L)
    (hp₀ : log ((θ.exponent : ℝ) + 4) < a*L)
    (Q : ℝ[X]) (hQ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ test Q y)
    (w : ℝ → ℝ) (hQ₁ : ∀ x ∈ Icc a b, w x ≤ test Q (exp (-x)))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ TwinSwitch.split p ∧
      a*L ≤ log p ∧ log p ≤ b*L) :
    6 * (∑ p ∈ S, (p : ℝ)⁻¹ * w (log p / L)) ≤ total Q L := by
  classical
  have supply (p : ℕ) (hp : p ∈ S) :
      ∃ T : Finset (Place K), T.card = 6 ∧ ∀ v ∈ T, Ideal.absNorm v.asIdeal = p := by
    obtain ⟨hpr,hs,hp',_⟩ := hS p hp
    have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have he := (log_lt_log_iff (by positivity : 0 < (θ.exponent : ℝ) + 4) hpos).mp
      (hp₀.trans_le hp')
    have he' : θ.exponent + 4 < p := by exact_mod_cast he
    exact six_ideals hpr (by omega) (by omega) hs
  choose! T hTcard hTnorm using supply
  have hd : (S : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    exact hpq ((hTnorm p hp v hv).symm.trans (hTnorm q hq v hv'))
  let f := fun v : Place K => cost Q L (Ideal.absNorm v.asIdeal)
  have hsum : HasSum f (total Q L) := cost_hasSum hL Q
  calc
    6 * (∑ p ∈ S, (p : ℝ)⁻¹ * w (log p / L)) ≤ ∑ v ∈ S.biUnion T, f v := by
      rw [Finset.sum_biUnion hd, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpr,_,hp₁,hp₂⟩ := hS p hp
      have hband : log p / L ∈ Icc a b :=
        ⟨(le_div_iff₀ hL).mpr hp₁, (div_le_iff₀ hL).mpr hp₂⟩
      calc
        6 * ((p : ℝ)⁻¹ * w (log p / L)) = ∑ _ ∈ T p, (p : ℝ)⁻¹ * w (log p / L) := by
          rw [Finset.sum_const, hTcard p hp, nsmul_eq_mul]
          norm_num
        _ ≤ ∑ v ∈ T p, f v := by
          apply Finset.sum_le_sum
          intro v hv
          unfold f
          rw [hTnorm p hp v hv]
          exact (mul_le_mul_of_nonneg_left (hQ₁ _ hband) (by positivity : 0 ≤ (p : ℝ)⁻¹)).trans
            (cost_ge hL (by exact_mod_cast hpr.one_lt) Q hQ)
    _ ≤ total Q L := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun v _ => cost_nonneg hL (norm_gt v) Q hQ)

theorem harmonic_upper {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ TwinSwitch.split p ∧
        a*log X ≤ log p ∧ log p ≤ b*log X) →
      (∑ p ∈ S, (p : ℝ)⁻¹) ≤ log (b/a)/6 + ε := by
  obtain ⟨Q,hQ,hQ₁,hm⟩ := majorant ha hab hε
  have hx : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (total_limit Q).comp hx
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    (hx.const_mul_atTop ha).eventually (eventually_gt_atTop (log ((θ.exponent : ℝ) + 4))),
    hu.eventually (gt_mem_nhds hm)] with X hX hlarge htotal
  intro S hS
  have h := sum_le_total hX hlarge Q hQ (fun _ => 1) hQ₁ S hS
  simp only [mul_one] at h
  change total Q (log X) < log (b/a) + ε at htotal
  linarith

end Density

/-- The estimate holds for any subset of the closed power band. -/
theorem split_harmonic_upper (a b ε : ℝ) (ha : 0 < a) (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ TwinSwitch.split p ∧
        a*log X ≤ log p ∧ log p ≤ b*log X) →
      (∑ p ∈ S, (p : ℝ)⁻¹) ≤ log (b/a)/6 + ε :=
  Density.harmonic_upper ha hab.le hε

end TwinSwitch

end PartDensityBound

import Conjectures.Goldbach.Anon16Fermat5p11.Part065

/-! Inert reduction of the quintic order at 2 and the square-class test modulo 4. -/
noncomputable section
namespace F511Quintic
open F511Half Polynomial NumberField Module
local instance hirForDyadic : Fact (Irreducible F511Half.f) := F511Quintic.hir

abbrev O2 := O ⧸ Ideal.span {(2:O)}
abbrev O4 := O ⧸ Ideal.span {(4:O)}
abbrev res2 : O →+* O2 := Ideal.Quotient.mk _
abbrev res4 : O →+* O4 := Ideal.Quotient.mk _
abbrev F32 := AdjoinRoot (fZ.map two)
local instance h2ir : Fact (Irreducible (fZ.map two)) := ⟨irreducible_two⟩
local instance f32module : Module.Finite (ZMod 2) F32 :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).basis
local instance f32fin : Finite F32 := Module.finite_of_finite (ZMod 2)
local instance f32type : Fintype F32 := Fintype.ofFinite _

theorem card32 : Fintype.card F32 = 32 := by
  have he : finrank (ZMod 2) F32 = 5 :=
    (AdjoinRoot.powerBasis (fZ_monic.map two).ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim (fZ_monic.map two).ne_zero).trans
       ((fZ_monic.natDegree_map two).trans fZ_deg))
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,he]; decide

theorem cardO2 : Nat.card O2 = 32 := by
  have h := Ideal.absNorm_span_singleton (2:O)
  have he : Algebra.norm ℤ (2:O) = 2^5 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,F511Quintic.degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 2
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,he] at h
  exact h

local instance ofinite : Finite O2 := Nat.finite_of_card_ne_zero (by rw [cardO2]; decide)
local instance otype : Fintype O2 := Fintype.ofFinite _
local instance ontriv : Nontrivial O2 :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,cardO2]; decide)

theorem res2_eq_zero {x : O} : res2 x = 0 ↔ 2 ∣ x := by
  rw [res2,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

local instance charTwo : CharP O2 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  rw [Nat.cast_ofNat,← map_ofNat res2 2,res2_eq_zero]

def castTwo := ZMod.castHom (dvd_refl 2) O2

theorem res2_aeval (p : ℤ[X]) :
    (p.map two).eval₂ castTwo (res2 beta) = res2 (aeval beta p) := by
  rw [aeval_def,hom_eval₂,eval₂_map,RingHom.ext_int (castTwo.comp two)
    (res2.comp (algebraMap ℤ O))]

theorem beta_root : aeval beta fZ = 0 := by
  simp only [fZ,map_add,map_mul,map_pow,map_ofNat,aeval_X]
  apply Subtype.ext
  exact B_eq

theorem reduced_root : (fZ.map two).eval₂ castTwo (res2 beta) = 0 := by
  rw [res2_aeval,beta_root,map_zero]

def toO2 : F32 →+* O2 := AdjoinRoot.lift castTwo (res2 beta) reduced_root

theorem toO2_bij : Function.Bijective toO2 :=
  (Fintype.bijective_iff_injective_and_card toO2).mpr
  ⟨toO2.injective,by rw [card32,← Nat.card_eq_fintype_card,cardO2]⟩

theorem two_prime : Prime (2:O) := by
  have e := RingEquiv.ofBijective toO2 toO2_bij
  rw [← Ideal.span_singleton_prime (by norm_num : (2:O) ≠ 0),
    ← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain e.symm e.symm.injective

theorem res2_pow31 {x : O} (hx : ¬2 ∣ x) : res2 x ^ 31 = 1 := by
  obtain ⟨a,ha⟩ := toO2_bij.2 (res2 x)
  have hne : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact hx (res2_eq_zero.mp ha.symm)
  have h := FiniteField.pow_card_sub_one_eq_one a hne
  rw [card32] at h
  rw [← ha,←map_pow,show a^31=1 from h,map_one]

theorem four_eq : (4:O4) = 0 := by
  rw [← map_ofNat res4 4,res4,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

theorem two_ne : (2:O4) ≠ 0 := by
  intro h
  rw [← map_ofNat res4 2,res4,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h
  obtain ⟨y,hy⟩ := h
  have he : 2*y = (1:O) := by
    apply mul_left_cancel₀ (by norm_num : (2:O) ≠ 0)
    linear_combination -hy
  exact two_prime.not_isUnit (isUnit_of_dvd_one ⟨y,he.symm⟩)

theorem res4_pow62 {x : O} (hx : ¬2 ∣ x) : (res4 x)^62=1 := by
  have hh := res2_pow31 hx
  rw [←map_pow,←map_one res2,res2,Ideal.Quotient.eq,Ideal.mem_span_singleton] at hh
  obtain ⟨y,hy⟩ := hh
  rw [←map_pow,←map_one res4,res4,Ideal.Quotient.eq,Ideal.mem_span_singleton]
  exact ⟨y+y^2,by linear_combination (x^31+1+2*y)*hy⟩

theorem eval_odd {U : ℤ[X]} (hu : U.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hd : U.natDegree < 5) : ¬ 2 ∣ aeval beta U := by
  intro h
  have hz : toO2 (AdjoinRoot.mk _ (U.map two)) = 0 := by
    rw [toO2,AdjoinRoot.lift_mk,res2_aeval,res2_eq_zero]; exact h
  have hdv := AdjoinRoot.mk_eq_zero.mp (toO2.injective (hz.trans (map_zero toO2).symm))
  have hle := natDegree_le_of_dvd hdv hu
  rw [fZ_monic.natDegree_map,fZ_deg] at hle
  exact (not_lt.mpr hle) (lt_of_le_of_lt natDegree_map_le hd)

theorem res4_eval_pow62 {U : ℤ[X]} (hu : U.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hd : U.natDegree < 5) : (res4 (aeval beta U))^62=1 :=
  res4_pow62 (eval_odd hu hd)

end F511Quintic

import Mathlib

section
noncomputable section
namespace F517Real
open Polynomial NumberField Module
open scoped NumberField

def fZ : ℤ[X] := X^8-17*X^7+119*X^6-442*X^5+935*X^4-1122*X^3+714*X^2-204*X+17
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 8 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 8 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^8-17*X^7+119*X^6-442*X^5+935*X^4-1122*X^3+714*X^2-204*X+17 := by
  unfold f fZ
  simp

theorem p17 : Prime (17:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 17)

theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p17)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
abbrev R := 𝓞 K
def L : K := AdjoinRoot.root f
theorem degree : finrank ℚ K = 8 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem L_eq : L^8-17*L^7+119*L^6-442*L^5+935*L^4-1122*L^3+714*L^2-204*L+17=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

def lam : R := ⟨L,L_int⟩
theorem lam_eq : lam^8-17*lam^7+119*lam^6-442*lam^5+935*lam^4-1122*lam^3+714*lam^2-204*lam+17=0 := by
  apply Subtype.ext
  exact L_eq

end F517Real
end
end

section
noncomputable section
namespace F517Real
open NumberField Module
open scoped NumberField

theorem lam_ramified : Associated (lam^8) (17:R) := by
  let u := lam^7-7*lam^6+26*lam^5-55*lam^4+66*lam^3-42*lam^2+12*lam-1
  have e : lam^8=17*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨lam^6-7*lam^5+26*lam^4-55*lam^3+66*lam^2-42*lam+12,-1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^8 := ⟨17,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (17:R) (lam^8) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 17 := by
  apply Nat.pow_left_injective (by decide : (8:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 17

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 17)).irreducible

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (17:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 17 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 17)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

end F517Real
end
end

section
noncomputable section
namespace F517Real
open NumberField
open scoped ComplexConjugate

private theorem real_root (t : ℂ)
    (ht : t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^17=1 := by
    have he : u^17-1=(u-1)*u^8*
        (t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17) := by
      rw [htu]
      field_simp
      ring
    rw [ht,mul_zero] at he
    exact sub_eq_zero.mp he
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

end F517Real
end
end

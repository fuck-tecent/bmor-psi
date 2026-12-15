import Conjectures.Goldbach.Anon16Fermat5p43.BField
/- Adapted from Anon16Fermat5p13.BRam. -/

noncomputable section
namespace F543Real
open NumberField Module
open scoped NumberField

theorem lam_ramified : Associated (lam^21) (43:R) := by
  let u := lam^20-20*lam^19+247*lam^18-2109*lam^17+13209*lam^16-62832*lam^15+231880*lam^14-672452*lam^13+1542684*lam^12-2804880*lam^11+4032015*lam^10-4552275*lam^9+3991995*lam^8-2674440*lam^7+1337220*lam^6-482885*lam^5+120175*lam^4-19228*lam^3+1771*lam^2-77*lam+1
  have e : lam^21=43*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨-lam^19+20*lam^18-247*lam^17+2109*lam^16-13209*lam^15+62832*lam^14-231880*lam^13+672452*lam^12-1542684*lam^11+2804880*lam^10-4032015*lam^9+4552275*lam^8-3991995*lam^7+2674440*lam^6-1337220*lam^5+482885*lam^4-120175*lam^3+19228*lam^2-1771*lam+77,1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^21 := ⟨43,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (43:R) (lam^21) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 43 := by
  apply Nat.pow_left_injective (by decide : (21:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 43

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 43)).irreducible

theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (43:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 43 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 43)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

end F543Real

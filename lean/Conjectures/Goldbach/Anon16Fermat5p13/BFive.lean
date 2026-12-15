import Conjectures.Goldbach.Anon16Fermat5p13.BClass
import Conjectures.Goldbach.Anon16Fermat5p13.BLucas

noncomputable section
namespace F513Real
open Polynomial NumberField
open scoped nonZeroDivisors

private theorem sigma_exists : ∃ σ : R ≃ₐ[ℤ] R, σ lam = 4*lam-lam^2 := by
  have h : eval₂ (algebraMap ℚ K) (4*L-L^2) f=0 := by
    conv => lhs; arg 3; rw [f_rat]
    simp only [eval₂_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_ofNat]
    linear_combination (L^6-11*L^5+45*L^4-84*L^3+70*L^2-21*L+1)*L_eq
  let g := (AdjoinRoot.lift _ _ h).toRatAlgHom
  let σ := AlgEquiv.ofBijective g g.bijective
  refine ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv,?_⟩
  apply Subtype.ext
  exact AdjoinRoot.lift_root h

set_option maxHeartbeats 700000 in
private theorem five_factors : ∃ a b c : R, a*b*c = -5 ∧ Ideal.absNorm (Ideal.span {a}) = 25 ∧
    Ideal.absNorm (Ideal.span {b}) = 25 ∧ Ideal.absNorm (Ideal.span {c}) = 25 := by
  let a := -lam^5+10*lam^4-35*lam^3+50*lam^2-26*lam+5
  let b := -lam^3+7*lam^2-13*lam+5
  let c := lam^5-10*lam^4+36*lam^3-57*lam^2+39*lam-8
  have he : a*b*c = -5 := by
    unfold a b c
    linear_combination (lam^7-14*lam^6+77*lam^5-212*lam^4+310*lam^3-238*lam^2+90*lam-15)*lam_eq
  obtain ⟨σ,hs⟩ := sigma_exists
  have ha : σ a=b := by
    unfold a b
    simp only [map_pow,map_add,map_sub,map_neg,map_mul,map_ofNat,hs]
    linear_combination (lam^4-7*lam^3+14*lam^2-7*lam)*lam_eq
  have hb : σ b=c := by
    unfold b c
    simp only [map_pow,map_add,map_sub,map_neg,map_mul,map_ofNat,hs]
    linear_combination lam_eq
  have hm (x : R) : Ideal.absNorm (Ideal.span {σ x}) = Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton,Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv]
  have h1 : Ideal.absNorm (Ideal.span {a}) = 25 := by
    apply Nat.pow_left_injective (by decide : (3:ℕ) ≠ 0)
    dsimp only
    rw [pow_succ,sq]
    have hb' := hm b
    rw [hb] at hb'
    have ha' := hm a
    rw [ha] at ha'
    have h5 : Ideal.absNorm (Ideal.span {a}) * Ideal.absNorm (Ideal.span {b}) *
        Ideal.absNorm (Ideal.span {c}) = 5^6 := by
      rw [←map_mul,←map_mul,Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton,he,Ideal.span_singleton_neg]
      simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
        Ideal.absNorm_span_natCast (S:=R) 5
    rw [hb',ha'] at h5
    exact h5
  exact ⟨a,b,c,he,h1,by rw [←ha,hm,h1],by rw [←hb,hm,←ha,hm,h1]⟩

private theorem five_size {P : Ideal R} [hp : P.IsMaximal] (hf : (5:R) ∈ P) :
    Ideal.absNorm P = 25 := by
  obtain ⟨a,b,c,he,ha,hb,hc⟩ := five_factors
  have hd : a*b*c ∈ P := by rw [he];exact P.neg_mem hf
  have h25 : Ideal.absNorm P ∣ 25 := by
    rcases hp.isPrime.mem_or_mem hd with h|h
    · rcases hp.isPrime.mem_or_mem h with h|h
      · rw [←ha]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
      · rw [←hb]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
    · rw [←hc]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have hn : P ≠ ⊥ := by
    intro h0
    rw [h0,Ideal.mem_bot] at hf
    norm_num at hf
  have hl : 10 ≤ Ideal.absNorm P :=
    no_small_ideal (I:=⟨P,mem_nonZeroDivisors_of_ne_zero hn⟩) hp.isPrime
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5) (m:=2)).mp h25
  rw [h] at hl ⊢
  interval_cases k <;> norm_num at hl
  rfl

private theorem five_field {F : Type*} [Field F] [Fintype F] (hc : Fintype.card F=25)
    (h5 : (5:F)=0) {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^13=y^13 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have h25 (a : F) : a^25=a := hc ▸ FiniteField.pow_card a
  have hpow (a : F) : (a^13)^13=a := by
    rw [←pow_mul]
    have hstep (b : ℕ) : a^(25+b)=a^(1+b) := by rw [pow_add,h25,pow_add,pow_one]
    rw [show (13:ℕ)*13=25+144 by decide,hstep 144,show 1+144=25+120 by decide,
      hstep 120,show 1+120=25+96 by decide,hstep 96,show 1+96=25+72 by decide,
      hstep 72,show 1+72=25+48 by decide,hstep 48,show 1+48=25+24 by decide,
      hstep 24,h25]
  have hxy : x=y := by rw [←hpow x,hh,hpow]
  subst y
  have hx : x ≠ 0 := by
    intro hz
    rw [hz,isCoprime_zero_left] at h
    exact h.ne_zero rfl
  have h13 : (13:F) ≠ 0 := by
    intro h13
    apply one_ne_zero (α:=F)
    linear_combination 2*h13-5*h5
  simp only [H,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 5 ≠ 0),
    zero_pow (by decide : 6 ≠ 0),add_zero] at he
  exact mul_ne_zero h13 (pow_ne_zero _ (mul_ne_zero hx hx)) he

theorem five_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (5:R) (H (x*y) ((x-y)^2)) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P,hp,hs⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨h5,hH⟩ := sup_le_iff.mp hs
  have hf := (Ideal.span_singleton_le_iff_mem _).mp h5
  have hcard := (Ideal.absNorm_eq_natCard P).symm.trans (five_size hf)
  let _ := Ideal.Quotient.field P
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard];decide)
  let _ := Fintype.ofFinite (R ⧸ P)
  apply five_field (by rw [←Nat.card_eq_fintype_card,hcard]) _ (hc.map (Ideal.Quotient.mk P))
  · have he := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hH)
    simpa only [H,map_mul,map_add,map_pow,map_sub,map_ofNat] using he
  · exact (map_ofNat (Ideal.Quotient.mk P) 5).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)

end F513Real

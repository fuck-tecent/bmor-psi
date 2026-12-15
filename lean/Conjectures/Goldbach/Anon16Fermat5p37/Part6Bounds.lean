import Conjectures.Goldbach.Anon16Fermat5p37.Part4Real

/- Based on kkkkkkyle's Anon16Fermat5p13 BFive, BStep, BReal and
BHeight (01d27d29b). -/
noncomputable section
namespace F537Real
open NumberField
open scoped NumberField
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

/-- The norm bound suffices even without proving that 5 is inert. -/
private theorem five_order {k : ℕ} (hk : k ≤ 18) (hk0 : k ≠ 0) :
    Nat.Coprime 37 (5^k - 1) := by
  apply (by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr
  intro h
  have h1 : (5 : ZMod 37)^k = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (5^k - 1) 37).mpr h
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at he
    exact sub_eq_zero.mp he
  rcases hk.eq_or_lt with rfl|hlt
  · rw [show (5 : ZMod 37)^18 = -1 by decide +kernel] at h1
    exact (by decide : (-1 : ZMod 37) ≠ 1) h1
  · exact (show ∀ i : Fin 18, i.val ≠ 0 → (5 : ZMod 37)^i.val ≠ 1 by
      decide +kernel) ⟨k,hlt⟩ hk0 h1

private theorem five_field {F : Type*} [Field F] [Fintype F]
    (hc : Nat.Coprime 37 (Fintype.card F - 1)) (h5 : (5:F)=0)
    {x y : F} (h : IsCoprime x y) (he : H (x*y) ((x-y)^2)=0) : False := by
  have hh : x^37=y^37 := sub_eq_zero.mp (by rw [←H_diff,he,mul_zero])
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,zero_pow (by decide : 37 ≠ 0)] at hh
    rw [hy,isCoprime_zero_right] at h
    exact (h.pow 37).ne_zero hh
  have hr : (x/y)^37=1 := by rw [div_pow,hh,div_self (pow_ne_zero _ hy)]
  have hn : x/y ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 37 ≠ 0)] at hr
    exact zero_ne_one hr
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr)
    (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hn))
  rw [hc.gcd_eq_one] at hd
  have hxy := (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))
  subst x
  have h37 : (37:F) ≠ 0 := by
    intro hz
    apply one_ne_zero (α:=F)
    linear_combination 3*hz - 22*h5
  simp [H,h37,hy] at he

/-- In every residue field above 5 the 37th power map is injective. -/
theorem five_coprime {x y : R} (hc : IsCoprime x y) :
    IsCoprime (5:R) (H (x*y) ((x-y)^2)) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P,hp,hs⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨h5,hH⟩ := sup_le_iff.mp hs
  have hd := Ideal.absNorm_dvd_absNorm_of_le h5
  have hnorm := Ideal.absNorm_span_natCast (S:=R) 5
  rw [RingOfIntegers.rank,degree,Nat.cast_ofNat] at hnorm
  rw [hnorm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5) (m:=18)).mp hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hp.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using he))
  have hcard := (Ideal.absNorm_eq_natCard P).symm.trans he
  let _ := Ideal.Quotient.field P
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ := Fintype.ofFinite (R ⧸ P)
  apply five_field (by rw [←Nat.card_eq_fintype_card,hcard]; exact five_order hk hk0)
    _ (hc.map (Ideal.Quotient.mk P))
  · have h := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hH)
    simpa only [H,map_mul,map_add,map_pow,map_sub,map_ofNat] using h
  · exact (map_ofNat (Ideal.Quotient.mk P) 5).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp h5))

private theorem H_expand (b t : R) :
    ∃ r : R, H b t = t^18 + 37 * (b^18 + t*r) := by
  refine ⟨57*b^17 + 969*b^16*t + 7752*b^15*t^2 + 35530*b^14*t^3 +
    104006*b^13*t^4 + 208012*b^12*t^5 + 297160*b^11*t^6 + 312455*b^10*t^7 +
    246675*b^9*t^8 + 148005*b^8*t^9 + 67860*b^7*t^10 + 23751*b^6*t^11 +
    6293*b^5*t^12 + 1240*b^4*t^13 + 176*b^3*t^14 + 17*b^2*t^15 + b*t^16, ?_⟩
  unfold H
  ring

/-- When λ divides x-y, the other factor has λ-order exactly 18. -/
theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^37 ∣ x^37-y^37) :
    lam^19 ∣ x-y := by
  obtain ⟨r,he⟩ := H_expand (x*y) ((x-y)^2)
  rw [←H_diff, he] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 37 ≠ 0)).trans hl) with h|h
    · exact h
    have h37 := (dvd_pow_self lam (by decide : 18 ≠ 0)).trans lam_ramified.dvd
    have h2 := (dvd_add_left (dvd_mul_of_dvd_left h37 _)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  have ht : (37:R)*lam ∣ ((x-y)^2)^18 := by
    rw [←pow_mul]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl lam)).trans
      ((pow_dvd_pow lam (by decide : 19 ≤ 2*18)).trans (pow_dvd_pow_of_dvd h1 _))
  obtain ⟨z,hz⟩ := ht
  obtain ⟨e,hd⟩ := h1
  let c := (x*y)^18 + (z + e*(x-y)*r)*lam
  have hp : IsCoprime lam c :=
    ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,hd⟩).pow_right.add_mul_right_right _
  have hh : (37:R)*lam^19 ∣ 37*((x-y)*c) := by
    rw [show 37*((x-y)*c) = (x-y)*((37*lam)*z + 37*((x*y)^18 + (x-y)^2*r)) by
      unfold c
      rw [hd]
      ring]
    rw [hz] at hl
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^19))).trans
      (by rw [←pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by norm_num : (37:R) ≠ 0)).mp hh)

def ht (x : R) := (Algebra.norm ℤ x).natAbs

theorem ht_mul (x y : R) : ht (x*y)=ht x*ht y := by
  unfold ht
  rw [map_mul,Int.natAbs_mul]

theorem ht_pow (x : R) (n : ℕ) : ht (x^n)=ht x^n := by
  unfold ht
  rw [map_pow,Int.natAbs_pow]

theorem ht_assoc {x y : R} (h : Associated x y) : ht x=ht y := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton, ← Ideal.absNorm_span_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr h]

theorem ht_dvd {x y : R} (h : x ∣ y) : ht x ∣ ht y :=
  Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ (S:=R)) h)

theorem ht_lam : ht lam=37 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

open scoped ComplexConjugate

/- Keep u as a variable here to avoid expanding the quadratic formula. -/
private theorem H_lift (u t : ℂ)
    (ht : t^18-37*t^17+629*t^16-6512*t^15+45880*t^14-232841*t^13+
      878787*t^12-2510820*t^11+5476185*t^10-9126975*t^9+11560835*t^8-
      10994920*t^7+7696444*t^6-3848222*t^5+1314610*t^4-286824*t^3+
      35853*t^2-2109*t+37=0) : H u (-u*t) = 0 := by
  unfold H
  linear_combination u^18 * ht

/- The quadratic lift of a root of f is a 37th root of unity. -/
set_option maxHeartbeats 800000 in
private theorem real_root (t : ℂ)
    (ht : t^18-37*t^17+629*t^16-6512*t^15+45880*t^14-232841*t^13+
      878787*t^12-2510820*t^11+5476185*t^10-9126975*t^9+11560835*t^8-
      10994920*t^7+7696444*t^6-3848222*t^5+1314610*t^4-286824*t^3+
      35853*t^2-2109*t+37=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^37=1 := by
    have hd : (u-1)^2 = -u*t := by linear_combination hu
    have hh := H_lift u t ht
    apply sub_eq_zero.mp
    simpa only [mul_one,hd,hh,mul_zero,one_pow] using (H_diff u 1).symm
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

private theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

local instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

open InfinitePlace

private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^37 ≤ 2^36 * |x^37-y^37| := by
  have hd := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hd]
  have ho : Odd 37 := by decide
  have same (h : (x-y)^37 ≤ x^37-y^37) :
      (x-y)^37 ≤ 2^36 * |x^37-y^37| :=
    (h.trans (le_abs_self _)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
  rcases le_total 0 y with hy | hy
  · apply same
    have h := pow_add_pow_le hd hy (by decide : 37 ≠ 0)
    rw [sub_add_cancel] at h
    exact le_sub_iff_add_le.mpr h
  rcases le_total x 0 with hx | hx
  · apply same
    have h := pow_add_pow_le hd (neg_nonneg.mpr hx) (by decide : 37 ≠ 0)
    rw [show x-y + -x = -y by ring, ho.neg_pow, ho.neg_pow] at h
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using (le_sub_iff_add_le.mpr h)
  · have h := add_pow_le hx (neg_nonneg.mpr hy) 37
    rw [ho.neg_pow, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

private theorem all_bound (x y : ℝ) :
    |x-y|^37 ≤ 2^36 * |x^37-y^37| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^37)]
    exact root_bound _ _ h

private theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

/-- Apply |x-y|^37 ≤ 2^36 |x^37-y^37| at each of the 18 real embeddings. -/
theorem ht_bound (x y : R) : ht (x-y)^37 ≤ (2^36)^18 * ht (x^37-y^37) := by
  have hc : Fintype.card (InfinitePlace K) = 18 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 37 ≤ (2:ℝ)^36 * w ((↑(x^37-y^37):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^37 ≤
      2^36 * |embedding_of_isReal hr ((x:K)^37-(y:K)^37)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 37) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^36*w ((↑(x^37-y^37):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ht_prod, ht_prod] at h
  exact_mod_cast h

theorem ht_descend {q d a x y : R} (hn : q ≠ 0)
    (hl : lam^19 ∣ q) (ha : a=1 ∨ a=5) (he : lam*d=a*q^2)
    (hd : Associated d (x^37-y^37)) : ht (x-y) < ht q := by
  have hp : 0 < ht q := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 37^19 ≤ ht q := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h1 : ht a ≤ 5^18 := by
    rcases ha with rfl|rfl
    · simp [ht]
    · have h5 := Ideal.absNorm_span_natCast (S:=R) 5
      rw [Ideal.absNorm_span_singleton,RingOfIntegers.rank,degree,Nat.cast_ofNat] at h5
      exact h5.le
  have h2 : ht (x^37-y^37) ≤ 5^18 * ht q^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_mul,ht_pow] at h
    rw [←ht_assoc hd]
    exact le_trans (show ht d ≤ ht a * ht q ^ 2 by omega) (Nat.mul_le_mul_right _ h1)
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 37).trans ((ht_bound x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : (2^36)^18*5^18 < ht q^35 :=
    lt_of_lt_of_le (by decide +kernel : (2^36)^18*5^18 < ((37:ℕ)^19)^35) (Nat.pow_le_pow_left hq _)
  rw [show ht q^37=ht q^35*ht q^2 by ring,←mul_assoc] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))


end F537Real

import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart4A

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/

section
/-! At a prime with a unique prolongation to the quadratic subfield,
an automorphism outside the kernel can be chosen to preserve the order. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L] [IsGalois F L]

theorem inert_lift (card : Nat.card Gal(F/E) = 2) {p : Ideal (𝓞 E)} (pp : Prime p)
    (unique : Subsingleton (p.primesOver (𝓞 F))) {Q : Ideal (𝓞 L)}
    (pr : Prime Q) [Q.LiesOver p] :
    ∃ g : Gal(L/E), res E F L g ≠ 1 ∧ ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x := by
  classical
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp card
  obtain ⟨g,hg⟩ := (show Function.Surjective (res E F L) from AlgEquiv.restrictNormalHom_surjective L) s
  let : MulSemiringAction Gal(L/E) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 E) E L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/E) (𝓞 E) (𝓞 L) E L
  let R := g • Q
  have qr : Prime R := (MulEquiv.prime_iff (MulSemiringAction.toRingAut Gal(L/E) (Ideal (𝓞 L)) g)).mpr pr
  let : R.IsPrime := Ideal.isPrime_of_prime qr
  let : R.LiesOver p := by
    apply (Ideal.liesOver_iff _ _).mpr
    ext x
    have e : g • algebraMap (𝓞 E) (𝓞 L) x = algebraMap (𝓞 E) (𝓞 L) x :=
      Subtype.ext ((algebraMap_galRestrict_apply (𝓞 E) g
        (algebraMap (𝓞 E) (𝓞 L) x)).trans (g.commutes (x:E)))
    rw [Ideal.mem_of_liesOver Q p]
    change algebraMap (𝓞 E) (𝓞 L) x ∈ Q ↔ algebraMap (𝓞 E) (𝓞 L) x ∈ g • Q
    exact (Ideal.smul_mem_pointwise_smul_iff (a:=g) (S:=Q) (x:=algebraMap (𝓞 E) (𝓞 L) x)).symm.trans
      (by rw [e])
  let P := Q.under (𝓞 F)
  let T := R.under (𝓞 F)
  let : P.LiesOver p := Ideal.LiesOver.tower_bot Q P p
  let : T.LiesOver p := Ideal.LiesOver.tower_bot R T p
  have e : P = T := congrArg Subtype.val (unique.elim
    (⟨P,inferInstance,inferInstance⟩ : p.primesOver (𝓞 F)) ⟨T,inferInstance,inferInstance⟩)
  let : R.LiesOver P := ⟨e⟩
  let : MulSemiringAction Gal(L/F) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/F) (𝓞 F) (𝓞 L) F L
  obtain ⟨h,hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P R Q Gal(L/F)
  refine ⟨h.restrictScalars E * g,?_,fun x nx => ?_⟩
  · rw [map_mul,show res E F L (h.restrictScalars E) = 1 from (intoKer E h).property,one_mul,hg]
    exact ns
  exact (order_conj qr pr h hh ((map_ne_zero_iff _ g.injective).mpr nx)).trans
    (order_conj pr qr g rfl nx)

end SawinTower.Factor
end

section
/-! Orders of the descended scalar are even at every inert prime.
The key point is that the order of the cochain is additive on powers
of a stabilizer element in the kernel, hence zero by finiteness. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L] [IsGalois F L]

theorem order_relation (Q : Ideal (𝓞 L)) (C : Gal(L/E) → Gal(L/E) → Lˣ)
    (sign : ∀ x y, C x y ^ 2 = 1) (b : Gal(L/E) → Lˣ)
    {g : Gal(L/E)} (stable : ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x)
    (k : Gal(L/E)) {d : Lˣ} (eq : changeBy C b g k = d) :
    orderAt Q (b (g*k):L) = orderAt Q (d:L) + orderAt Q (b g:L) + orderAt Q (b k:L) := by
  have z : orderAt Q (C g k:L) = 0 := order_unit Q (by
    rw [← Units.val_pow_eq_pow_val,sign]; rfl)
  have e := div_eq_iff_eq_mul.mp eq
  change C g k = d * (b g * (g • b k) / b (g*k)) at e
  rw [← mul_div_assoc,eq_div_iff_mul_eq'] at e
  have f : (C g k:L)*(b (g*k):L) = (d:L)*((b g:L)*g (b k:L)) := congrArg Units.val e
  have h := congrArg (orderAt Q) f
  have n := (map_ne_zero_iff _ g.injective).mpr (b k).ne_zero
  rw [order_mul Q (C g k).ne_zero (b _).ne_zero,
    order_mul Q d.ne_zero (mul_ne_zero (b g).ne_zero n),order_mul Q (b g).ne_zero n,
    stable _ (b k).ne_zero,z,zero_add,← add_assoc] at h
  exact h

theorem kernel_order (Q : Ideal (𝓞 L)) (C : Gal(L/E) → Gal(L/E) → Lˣ)
    (sign : ∀ x y, C x y ^ 2 = 1) (b : Gal(L/E) → Lˣ)
    (r : RightTrivial (res E F L) (changeBy C b))
    {g : Gal(L/E)} (stable : ∀ x : L, x ≠ 0 → orderAt Q (g x) = orderAt Q x)
    (hg : res E F L g = 1) : orderAt Q (b g:L) = 0 := by
  have z : orderAt Q ((1:Lˣ):L) = 0 := order_unit Q (by simp)
  have e (n : ℕ) : orderAt Q (b (g^n):L) = n * orderAt Q (b g:L) + orderAt Q (b 1:L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',order_relation Q C sign b stable _ (r g (g^n) (by rw [map_pow,hg,one_pow])),z,ih]
      push_cast
      ring
  have h := e (Nat.card Gal(L/E))
  rw [pow_card_eq_one'] at h
  have pos : 0 < Nat.card Gal(L/E) := Nat.card_pos
  exact (mul_eq_zero.mp (show (Nat.card Gal(L/E):ℤ)*orderAt Q (b g:L) = 0 by omega)).resolve_left (by omega)

theorem inert_even (card : Nat.card Gal(F/E) = 2) (ur : differentIdeal (𝓞 E) (𝓞 L) = ⊤)
    (C : Gal(L/E) → Gal(L/E) → Lˣ) (sign : ∀ x y, C x y ^ 2 = 1)
    (b : Gal(L/E) → Lˣ) (d : Lˣ)
    (r : RightTrivial (res E F L) (changeBy C b))
    (hd : ∀ x y, res E F L x ≠ 1 → res E F L y ≠ 1 → changeBy C b x y = d)
    {a : E} (na : a ≠ 0) (ea : algebraMap E L a = (d:L))
    {p : Ideal (𝓞 E)} (pp : Prime p) (unique : Subsingleton (p.primesOver (𝓞 F))) :
    Even (orderAt p a) := by
  let : p.IsPrime := Ideal.isPrime_of_prime pp
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (S:=𝓞 L) p
  have pr := Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver pp.ne_zero Q.property)
    (inferInstance : Q.val.IsPrime)
  obtain ⟨g,ng,sg⟩ := inert_lift (L:=L) card pp unique pr
  have st (x : L) (nx : x ≠ 0) : orderAt Q.val ((g*g) x) = orderAt Q.val x :=
    (sg _ ((map_ne_zero_iff _ g.injective).mpr nx)).trans (sg x nx)
  have z := kernel_order Q.val C sign b r st (by rw [map_mul,two_prod card ng ng])
  have h := order_relation Q.val C sign b sg g (hd g g ng ng)
  have e := order_base ur pr (p:=p) na
  rw [ea] at e
  exact ⟨-orderAt Q.val (b g:L),by omega⟩

end SawinTower.Factor
end

section
/-! The only remaining input is the quadratic Hasse norm principle
for totally real extensions unramified at every finite prime. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField

def QuadraticNorm : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ a : E, a ≠ 0 →
    (∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) → Even (orderAt p a)) →
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F a

theorem norm_step (hn : QuadraticNorm) : NormStep := by
  intro E F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deg ur C sign b d fix r hd
  have size : Nat.card Gal(F/E) = 2 := (IsGalois.card_aut_eq_finrank E F).trans deg
  have fixed : ∀ g : Gal(L/E), g (d:L) = (d:L) := fun g => congrArg Units.val (fix g)
  obtain ⟨a,ea⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=E) _).mpr fixed
  have na : a ≠ 0 := by intro h; rw [h,map_zero] at ea; exact d.ne_zero ea.symm
  obtain ⟨v,hv⟩ := hn E F deg (unramified_below ur) a na
    (fun _ p u => inert_even size ur C sign b d r hd na ea p u)
  have eq (g : Gal(L/E)) (ng : res E F L g ≠ 1) :
      algebraMap F L v * g (algebraMap F L v) = (d:L) := by
    rw [← AlgEquiv.restrictNormal_commutes g F,← map_mul]
    change algebraMap F L (v * res E F L g v) = _
    rw [hv _ ng,← IsScalarTower.algebraMap_apply,ea]
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp size
  obtain ⟨g,rfl⟩ := (show Function.Surjective (res E F L) from AlgEquiv.restrictNormalHom_surjective L) s
  have nv : algebraMap F L v ≠ 0 := by
    intro h
    have e := eq g ns
    rw [h,zero_mul] at e
    exact d.ne_zero e.symm
  exact ⟨Units.mk0 _ nv,fun x hx => Units.ext ((restrict_iff (F:=F) x).mp hx v),
    fun x hx => Units.ext (eq x hx)⟩

theorem from_quadratic_norm (hn : QuadraticNorm) :
    Erdos90.SawinExplicitStatement :=
  from_norm_step (norm_step hn)

end SawinTower.Factor
end

section
/-! The inert prime parity test is sufficient for membership in the
image of the relative norm on integral ideals. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem split_degree (deg : finrank E F = 2)
    {p : Ideal (𝓞 E)} [p.IsPrime] (P : p.primesOver (𝓞 F))
    (many : ¬Subsingleton (p.primesOver (𝓞 F))) : P.val.inertiaDeg (𝓞 E) = 1 := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let : Fintype (p.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  let : Nontrivial (p.primesOver (𝓞 F)) := not_subsingleton_iff_nontrivial.mp many
  have big : 1 < (p.primesOver (𝓞 F)).ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 F) Gal(F/E)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p P.val Gal(F/E),
    Ideal.ramificationIdxIn_eq_ramificationIdx p P.val Gal(F/E),IsGalois.card_aut_eq_finrank,deg] at h
  have a := Ideal.inertiaDeg_pos P.val (𝓞 E)
  have b := Ideal.ramificationIdx_pos (𝓞 E) P.val
  have le := Nat.le_mul_of_pos_left (P.val.inertiaDeg (𝓞 E)) b
  nlinarith

theorem norm_prime_power (deg : finrank E F = 2) {p : Ideal (𝓞 E)} (pp : Prime p)
    (k : ℕ) (h : Subsingleton (p.primesOver (𝓞 F)) → Even k) :
    ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = p^k := by
  let : p.IsPrime := Ideal.isPrime_of_prime pp
  let : p.IsMaximal := (Ideal.isPrime_of_prime pp).isMaximal pp.ne_zero
  by_cases unique : Subsingleton (p.primesOver (𝓞 F))
  · obtain ⟨m,hm⟩ := h unique
    refine ⟨(p.map (algebraMap (𝓞 E) (𝓞 F)))^m,?_⟩
    rw [map_pow,Ideal.relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg,
      ← pow_mul,two_mul,hm]
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p
  let : P.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P.val p
  exact ⟨P.val^k,by rw [map_pow,Ideal.relNorm_eq_pow_of_isMaximal P.val p,split_degree deg P unique,pow_one]⟩

theorem ideal_preimage (deg : finrank E F = 2) {I : Ideal (𝓞 E)} (ni : I ≠ 0)
    (h : ∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) →
      Even (multiplicity p I)) :
    ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = I := by
  classical
  let S := (normalizedFactors I).toFinset
  have choose (p : Ideal (𝓞 E)) (hp : p ∈ S) :
      ∃ J : Ideal (𝓞 F), Ideal.relNorm (𝓞 E) J = p^ordI p I := by
    have pr := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    exact norm_prime_power deg pr _ (by rw [ordI_mult pr ni]; exact h p pr)
  choose! J hJ using choose
  refine ⟨∏ p ∈ S, J p,?_⟩
  rw [map_prod]
  exact (Finset.prod_congr rfl hJ).trans ((Finset.prod_multiset_count (normalizedFactors I)).symm.trans
    (Ideal.prod_normalizedFactors_eq_self ni))

end SawinTower.Factor

end
end

section
/-! An exactness condition on the norm kernel, together with the norm
property for units, suffices to lift an ideal norm to an element norm. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem pair_norm (deg : finrank E F = 2) (v : F) {τ : Gal(F/E)} (ne : τ ≠ 1) :
    v * τ v = algebraMap E F (Algebra.norm E v) := by
  classical
  have size := (IsGalois.card_aut_eq_finrank E F).trans deg
  have e : (Finset.univ : Finset Gal(F/E)) = {1,τ} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact or_iff_not_imp_left.mpr (fun h => two_same size h ne)
  rw [Algebra.norm_eq_prod_automorphisms,e,Finset.prod_pair (Ne.symm ne)]
  rfl

theorem norm_as_field (E : Type) [Field E] [NumberField E] [Algebra E F] (x : 𝓞 F) :
    (Algebra.intNorm (𝓞 E) (𝓞 F) x:E) = Algebra.norm E (x:F) :=
  Algebra.algebraMap_intNorm (L:=F) (K:=E) x

theorem norm_ratio {a : 𝓞 E} {I J K : (Ideal (𝓞 F))⁰}
    (ha : Ideal.relNorm (𝓞 E) I.val = Ideal.span {a})
    (eq : ClassGroup.mk0 (I*J) = ClassGroup.mk0 K)
    (e : Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val) :
    ∃ (z : F) (u : (𝓞 E)ˣ), Algebra.norm E z * (u:E) = (a:E) := by
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp eq
  change Ideal.span {x} * (I.val * J.val) = Ideal.span {y} * K.val at h
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,ha,e,← mul_assoc] at t
  have nk : Ideal.relNorm (𝓞 E) K.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero K.property)
  have r := mul_right_cancel₀ nk t
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_span_singleton] at r
  obtain ⟨u,hu⟩ := r.symm
  have f : Algebra.norm E (y:F) * (u:E) = Algebra.norm E (x:F) * (a:E) := by
    rw [← norm_as_field,← norm_as_field]
    exact congrArg Subtype.val hu
  have ne : Algebra.norm E (x:F) ≠ 0 := mt (Algebra.norm_eq_zero_iff.mp) (fun h => nx (Subtype.ext h))
  refine ⟨(y:F)/(x:F),u,?_⟩
  have ef : Algebra.norm E ((y:F)/(x:F)) = Algebra.norm E (y:F) / Algebra.norm E (x:F) := by
    apply (eq_div_iff ne).mpr
    rw [← map_mul,div_mul_cancel₀ _ (show (x:F) ≠ 0 from fun h => nx (Subtype.ext h))]
  rw [ef,div_mul_eq_mul_div,f,mul_div_cancel_left₀ _ ne]

theorem norm_of_ideal_kernel (deg : finrank E F = 2)
    (units : ∀ u : (𝓞 E)ˣ, ∃ v : F, Algebra.norm E v = (u:E))
    (kernel : ∀ I : (Ideal (𝓞 F))⁰, (Ideal.relNorm (𝓞 E) I.val).IsPrincipal →
      ∃ J K : (Ideal (𝓞 F))⁰, ClassGroup.mk0 (I*J) = ClassGroup.mk0 K ∧
        Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val)
    {a : 𝓞 E} (na : a ≠ 0) (par : ∀ p : Ideal (𝓞 E), Prime p →
       Subsingleton (p.primesOver (𝓞 F)) → Even (multiplicity p (Ideal.span {a}))) :
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F (a:E) := by
  obtain ⟨I,h⟩ := ideal_preimage deg (span_nz na) par
  have ni : I ≠ 0 := by intro e; apply span_nz na; rw [← h,e,map_zero]
  let A : (Ideal (𝓞 F))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero ni⟩
  obtain ⟨J,K,eq,e⟩ := kernel A ⟨⟨a,h⟩⟩
  obtain ⟨z,u,t⟩ := norm_ratio (I:=A) h eq e
  obtain ⟨v,hv⟩ := units u
  exact ⟨z*v,fun τ n => by rw [pair_norm deg _ n,map_mul,hv,t]⟩

end SawinTower.Factor

end
end

section
/-! Relative norm and Galois action on the ideal class group, via
integral representatives. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
abbrev Cl (E : Type) [Field E] [NumberField E] := ClassGroup (𝓞 E)
abbrev NI (E : Type) [Field E] [NumberField E] := ↥(Ideal (𝓞 E))⁰

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem class_lift {A : Type} [CommGroup A] (f : NI F → A)
    (mult : ∀ I J, f (I*J) = f I * f J)
    (resp : ∀ I J, ClassGroup.mk0 I = ClassGroup.mk0 J → f I = f J) :
    ∃ g : Cl F →* A, ∀ I, g (ClassGroup.mk0 I) = f I := by
  choose t ht using fun c : Cl F => ClassGroup.mk0_surjective c
  have h (I : NI F) : f (t (ClassGroup.mk0 I)) = f I := resp _ _ (ht _)
  have m (x y : Cl F) : f (t (x*y)) = f (t x) * f (t y) := by
    rw [← mult]
    exact resp _ _ (by rw [ht,map_mul,ht,ht])
  exact ⟨⟨⟨fun x => f (t x),by
    have e := m 1 1
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)⟩,m⟩,h⟩

def normI (E : Type) [Field E] [NumberField E] [Algebra E F] (I : NI F) : NI E :=
  ⟨Ideal.relNorm (𝓞 E) I.val,mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero I.property))⟩

theorem normC_exists (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] :
    ∃ g : Cl F →* Cl E, ∀ I, g (ClassGroup.mk0 I) = ClassGroup.mk0 (normI E I) := by
  apply class_lift
  · intro I J
    rw [← map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext (map_mul (Ideal.relNorm (𝓞 E)) I.val J.val))
  intro I J e
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp e
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  have ne {z : 𝓞 F} (nz : z ≠ 0) : Algebra.intNorm (𝓞 E) (𝓞 F) z ≠ 0 := by
    intro hz
    have t := norm_as_field E z
    rw [hz] at t
    exact nz (Subtype.ext (Algebra.norm_eq_zero_iff.mp t.symm))
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton] at t
  exact ⟨_,_,ne nx,ne ny,t⟩

def normC (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] :=
  (normC_exists E F).choose

theorem normC_mk (I : NI F) : normC E F (ClassGroup.mk0 I) = ClassGroup.mk0 (normI E I) :=
  (normC_exists E F).choose_spec I

section Action
variable {G : Type} [Group G] [MulSemiringAction G (𝓞 F)]

def conjugateI (g : G) (I : NI F) : NI F :=
  ⟨g • I.val,mem_nonZeroDivisors_of_ne_zero ((smul_ne_zero_iff_ne g).mpr (nonZeroDivisors.ne_zero I.property))⟩

theorem conjugateC_exists (g : G) :
    ∃ f : Cl F →* Cl F, ∀ I, f (ClassGroup.mk0 I) = ClassGroup.mk0 (conjugateI g I) := by
  apply class_lift
  · intro I J
    rw [← map_mul]
    exact congrArg ClassGroup.mk0 (Subtype.ext (smul_mul' g I.val J.val))
  intro I J e
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp e
  have eq (z : 𝓞 F) : g • Ideal.span {z} = Ideal.span {g • z} := by
    rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
  have t := congrArg (fun A : Ideal (𝓞 F) => g • A) h
  rw [smul_mul',smul_mul',eq,eq] at t
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨_,_,(smul_ne_zero_iff_ne g).mpr nx,(smul_ne_zero_iff_ne g).mpr ny,t⟩

def conjugateC (F : Type) [Field F] [NumberField F] [MulSemiringAction G (𝓞 F)] (g : G) :=
  (conjugateC_exists (F:=F) g).choose

theorem conjugateC_mk (g : G) (I : NI F) :
    conjugateC F g (ClassGroup.mk0 I) = ClassGroup.mk0 (conjugateI g I) :=
  (conjugateC_exists g).choose_spec I

end Action

end SawinTower.Factor

end
end

section
/-! An abstract comparison between ambiguous classes and norm classes.
Equality forces exactness and exhausts all the unit obstructions. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors

section FiniteComparison
variable {B C : Type} [CommGroup B] [CommGroup C] [Finite B] [Finite C]

def difference (s : B →* B) := s / MonoidHom.id B

theorem card_map (f : B →* C) : Nat.card B = Nat.card f.range * Nat.card f.ker := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at h

theorem ambiguous_compare (N : B →* C) (s : B →* B) (stable : ∀ x, N (s x) = N x)
    (lower : Nat.card C ≤ 2 * Nat.card N.range)
    {v u : ℕ} (vu : v ≤ u) (pos : 0 < u)
    (upper : 2 * Nat.card (difference s).ker * u ≤ Nat.card C * v) :
    (difference s).range = N.ker ∧ v = u := by
  have le : (difference s).range ≤ N.ker := by
    rintro _ ⟨x,rfl⟩
    change N (s x / x) = 1
    rw [map_div,stable,div_self']
  have n := card_map N
  have d := card_map (difference s)
  have bnd : Nat.card N.range ≤ Nat.card (difference s).ker := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card N.ker from Nat.card_pos)
    rw [← n,d,mul_comm]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le le)
  have a : 2 * Nat.card (difference s).ker ≤ Nat.card C :=
    Nat.le_of_mul_le_mul_right (upper.trans (Nat.mul_le_mul_left _ vu)) pos
  have e := le_antisymm (Nat.le_of_mul_le_mul_left (a.trans lower) (by decide : 0 < 2)) bnd
  have eq := n.symm.trans d
  rw [e,mul_comm] at eq
  refine ⟨Subgroup.eq_of_le_of_card_ge le (Nat.eq_of_mul_eq_mul_right Nat.card_pos eq).le,le_antisymm vu ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card C from Nat.card_pos)
  exact (Nat.mul_le_mul_right u (lower.trans (Nat.mul_le_mul_left _ bnd))).trans upper

end FiniteComparison

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    {G : Type} [Group G] [MulSemiringAction G (𝓞 F)] [SMulCommClass G (𝓞 E) (𝓞 F)]

theorem stable_normC (s : G) (x : Cl F) : normC E F (conjugateC F s x) = normC E F x := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  rw [conjugateC_mk,normC_mk,normC_mk]
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.relNorm_smul (𝓞 E) s I.val))

theorem kernel_from_range (s : G) (eq : (difference (conjugateC F s)).range = (normC E F).ker)
    (I : NI F) (p : (Ideal.relNorm (𝓞 E) I.val).IsPrincipal) :
    ∃ J K : NI F, ClassGroup.mk0 (I*J) = ClassGroup.mk0 K ∧
      Ideal.relNorm (𝓞 E) J.val = Ideal.relNorm (𝓞 E) K.val := by
  have mem : ClassGroup.mk0 I ∈ (difference (conjugateC F s)).range := by
    rw [eq,MonoidHom.mem_ker,normC_mk]
    exact (ClassGroup.mk0_eq_one_iff (normI E I).property).mpr p
  obtain ⟨x,hx⟩ := mem
  obtain ⟨J,rfl⟩ := ClassGroup.mk0_surjective x
  refine ⟨J,conjugateI s J,?_,(Ideal.relNorm_smul (𝓞 E) s J.val).symm⟩
  change conjugateC F s (ClassGroup.mk0 J) / ClassGroup.mk0 J = ClassGroup.mk0 I at hx
  rw [map_mul,← conjugateC_mk]
  exact (div_eq_iff_eq_mul.mp hx).symm

end SawinTower.Factor

end
end

section
/-! Explicit representatives for all unit square classes over a real field. -/
noncomputable section
namespace SawinTower.Factor
open NumberField NumberField.Units NumberField.InfinitePlace Module
open scoped NumberField
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E]

theorem torsion_sign (x : torsion E) : (x : (𝓞 E)ˣ) = 1 ∨ (x : (𝓞 E)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 E)ˣ)
  · erw [← orderOf_units, ← orderOf_submonoid] at hc
    have eq := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : E))
    have h := card_add_two_mul_card_eq_rank E
    rw [eq,IsTotallyReal.nrComplexPlaces_eq_zero] at h
    have pos : 0 < finrank ℚ E := finrank_pos
    omega
  · interval_cases hi : orderOf (x : (𝓞 E)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem unit_cover (u : (𝓞 E)ˣ) :
    ∃ (i : UnitIndex E) (w : (𝓞 E)ˣ), u = unitRep E i * w^2 := by
  classical
  obtain ⟨⟨ζ,f⟩,hu,_⟩ := exist_unique_eq_mul_prod E u
  obtain ⟨s,hs⟩ : ∃ s : Bool, ζ.val = signUnit E s := by
    rcases torsion_sign E ζ with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  let b (j : Fin (NumberField.Units.rank E)) : Bool := decide (f j % 2 = 1)
  refine ⟨(s,b),∏ j, fundSystem E j ^ (f j / 2),?_⟩
  rw [hu,hs,unitRep,← Finset.prod_pow, mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  change (fundSystem E j) ^ (f j) = (fundSystem E j) ^ (b j).toInt * ((fundSystem E j) ^ (f j / 2))^2
  rw [sq,← zpow_add,← zpow_add]
  congr 1
  unfold b
  by_cases h : f j % 2 = 1 <;> simp [h] <;> omega

end SawinTower.Factor

end
end

section
/-! Two class number inequalities suffice for the quadratic norm step. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors

variable (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [Algebra E F]

abbrev GoodUnits := {i : UnitIndex E // ∃ v : F, Algebra.norm E v = (unitRep E i:E)}

theorem exhaust_units (deg : finrank E F = 2)
    (eq : Nat.card (GoodUnits E F) = Nat.card (UnitIndex E)) :
    ∀ u : (𝓞 E)ˣ, ∃ v : F, Algebra.norm E v = (u:E) := by
  have onto := ((Nat.bijective_iff_injective_and_card (Subtype.val : GoodUnits E F → UnitIndex E)).mpr
    ⟨Subtype.val_injective,eq⟩).2
  intro u
  obtain ⟨i,w,rfl⟩ := unit_cover E u
  obtain ⟨⟨i,hi⟩,rfl⟩ := onto i
  obtain ⟨v,hv⟩ := hi
  refine ⟨v * algebraMap E F (w:E),?_⟩
  rw [map_mul,hv,Algebra.norm_algebraMap,deg]
  simp

variable [IsGalois E F]

def UpperBound : Prop :=
  letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  ∀ σ : Gal(F/E), σ ≠ 1 →
    2 * Nat.card (difference (conjugateC F σ)).ker * 2^finrank ℚ E ≤
      Nat.card (Cl E) * Nat.card (GoodUnits E F)

def LowerBound : Prop := Nat.card (Cl E) ≤ 2 * Nat.card (normC E F).range

theorem integral_from_bounds (deg : finrank E F = 2) (lo : LowerBound E F) (hi : UpperBound E F)
    {a : 𝓞 E} (na : a ≠ 0) (par : ∀ p : Ideal (𝓞 E), Prime p →
       Subsingleton (p.primesOver (𝓞 F)) → Even (multiplicity p (Ideal.span {a}))) :
    ∃ v : F, ∀ τ : Gal(F/E), τ ≠ 1 → v * τ v = algebraMap E F (a:E) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp ((IsGalois.card_aut_eq_finrank E F).trans deg)
  have le := Nat.card_le_card_of_injective (Subtype.val : GoodUnits E F → UnitIndex E) Subtype.val_injective
  have h := hi σ ns
  rw [← unit_index_size E] at h
  obtain ⟨ker,units⟩ := ambiguous_compare (normC E F) (conjugateC F σ) (stable_normC σ)
    lo le Nat.card_pos h
  exact norm_of_ideal_kernel deg (exhaust_units E F deg units) (kernel_from_range σ ker) na par

end SawinTower.Factor

end
end

section
/-! Remove denominators before applying the two class number bounds. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField

def ClassBounds : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ → LowerBound E F ∧ UpperBound E F

theorem norm_from_bounds (bounds : ClassBounds) : QuadraticNorm := by
  intro E F _ _ _ _ _ _ _ _ deg ur a na par
  obtain ⟨lo,hi⟩ := bounds E F deg ur
  have nn := num_ne na
  have nd := den_ne a
  have paux : ∀ p : Ideal (𝓞 E), Prime p → Subsingleton (p.primesOver (𝓞 F)) →
        Even (multiplicity p (Ideal.span {num a * den a})) := by
    intro p pp unique
    have h := par p pp unique
    unfold orderAt at h
    rw [← ordI_mult pp (span_nz (mul_ne_zero nn nd)),ord_mul_elem p nn nd]
    rw [Int.even_iff] at h
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨v,hv⟩ := integral_from_bounds E F deg lo hi (mul_ne_zero nn nd) paux
  have dne : algebraMap E F (den a:E) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun e => nd (Subtype.ext e))
  refine ⟨v / algebraMap E F (den a:E),fun τ ne => ?_⟩
  rw [map_div₀,τ.commutes,div_mul_div_comm,hv τ ne]
  change algebraMap E F ((num a:E)*(den a:E)) / _ = _
  rw [num_eq,map_mul,map_mul,mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero dne dne)]

theorem from_class_bounds (bounds : ClassBounds) :
    Erdos90.SawinExplicitStatement :=
  from_quadratic_norm (norm_from_bounds bounds)

end SawinTower.Factor
end

section
/-! The extended relative norm of a quadratic ideal is its product with
its conjugate. The inclusion follows by taking norms of elements. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem norm_product (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {I : Ideal (𝓞 F)} (ni : I ≠ 0) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    (Ideal.relNorm (𝓞 E) I).map (algebraMap (𝓞 E) (𝓞 F)) = I * (σ • I) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let f := algebraMap (𝓞 E) (𝓞 F)
  have le : (Ideal.relNorm (𝓞 E) I).map f ≤ I * (σ • I) := by
    rw [Ideal.map_relNorm,Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have e : f (Algebra.intNorm (𝓞 E) (𝓞 F) x) = x * (σ • x) := by
      apply Subtype.ext
      change algebraMap E F (Algebra.intNorm (𝓞 E) (𝓞 F) x:E) = (x:F) * ((σ • x : 𝓞 F):F)
      rw [norm_as_field,show ((σ • x : 𝓞 F):F) = σ (x:F) from algebraMap_galRestrict_apply (𝓞 E) σ x,pair_norm deg _ ns]
    rw [Function.comp_apply,e]
    exact Ideal.mul_mem_mul hx (Ideal.smul_mem_pointwise_smul σ x I hx)
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr le
  have t := congrArg (Ideal.relNorm (𝓞 E)) hK
  unfold f at t
  rw [Ideal.relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg,sq,
    map_mul,map_mul,Ideal.relNorm_smul] at t
  have nn : Ideal.relNorm (𝓞 E) I ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp ni
  have h : Ideal.relNorm (𝓞 E) K = 1 :=
    mul_left_cancel₀ (mul_ne_zero nn nn) (t.symm.trans (mul_one _).symm)
  have eq : K = ⊤ := Ideal.absNorm_eq_one_iff.mp (by rw [← Ideal.absNorm_relNorm (𝓞 E),h,map_one])
  change (Ideal.relNorm (𝓞 E) I).map f = _
  rw [hK,eq,← Ideal.one_eq_top,mul_one]

end SawinTower.Factor
end

section
/-! An invariant ideal descends in an unramified quadratic extension. -/
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem square_descend (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {J : Ideal (𝓞 E)} (nj : J ≠ 0) {I : Ideal (𝓞 F)}
    (h : J.map (algebraMap (𝓞 E) (𝓞 F)) = I^2) :
    ∃ A : Ideal (𝓞 E), J = A^2 ∧ A.map (algebraMap (𝓞 E) (𝓞 F)) = I := by
  classical
  have even (p : Ideal (𝓞 E)) (hp : p ∈ normalizedFactors J) : 2 ∣ ordI p J := by
    have pp := prime_of_normalized_factor p hp
    let : p.IsPrime := Ideal.isPrime_of_prime pp
    obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p
    have pr := Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver pp.ne_zero P.property)
      (inferInstance : P.val.IsPrime)
    rw [← ord_mapped ur pr nj,h,ordI_sq]
    exact dvd_mul_right _ _
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors J) (k:=2) even
  have e : J = s.prod^2 := by rw [← Ideal.prod_normalizedFactors_eq_self nj,hs,Multiset.prod_nsmul]
  refine ⟨s.prod,e,ideal_square_inj ?_⟩
  rw [← Ideal.map_pow,← e,h]

theorem invariant_descend (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1) (I : NI F)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           σ • I.val = I.val) :
    ∃ A : NI E, A.val.map (algebraMap (𝓞 E) (𝓞 F)) = I.val := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have ni := nonZeroDivisors.ne_zero I.property
  have h := norm_product deg σ ns ni
  change σ • I.val = I.val at fix
  change (Ideal.relNorm (𝓞 E) I.val).map (algebraMap (𝓞 E) (𝓞 F)) = I.val * (σ • I.val) at h
  rw [fix,← sq] at h
  have nn : Ideal.relNorm (𝓞 E) I.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp ni
  obtain ⟨A,e,t⟩ := square_descend ur nn h
  exact ⟨⟨A,mem_nonZeroDivisors_of_ne_zero (by intro z; apply nn; rw [e,z,zero_pow (by decide)])⟩,t⟩

end SawinTower.Factor
end

section
/-! The obstruction attached to a fixed ideal class is represented by a
unit downstairs. Twisting by chosen units upstairs yields normable classes. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

theorem fixed_witness (σ : Gal(F/E)) (I : NI F)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           conjugateC F σ (ClassGroup.mk0 I) = ClassGroup.mk0 I) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    ∃ (x y : 𝓞 F) (u : (𝓞 E)ˣ), x ≠ 0 ∧ y ≠ 0 ∧
      Ideal.span {x} * I.val = Ideal.span {y} * (σ • I.val) ∧
      Algebra.norm E ((x:F)/(y:F)) = (u:E) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  change conjugateC F σ (ClassGroup.mk0 I) = ClassGroup.mk0 I at fix
  rw [conjugateC_mk] at fix
  obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp fix.symm
  change Ideal.span {x} * I.val = Ideal.span {y} * (σ • I.val) at h
  have t := congrArg (Ideal.relNorm (𝓞 E)) h
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,Ideal.relNorm_smul] at t
  have n : Ideal.relNorm (𝓞 E) I.val ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.ne_zero I.property)
  obtain ⟨u,hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp (mul_right_cancel₀ n t)).symm
  refine ⟨x,y,u,nx,ny,h,?_⟩
  have ne : (y:F) ≠ 0 := fun e => ny (Subtype.ext e)
  apply mul_left_cancel₀ (show Algebra.norm E (y:F) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp ne)
  rw [← map_mul,mul_div_cancel₀ _ ne,← norm_as_field,← norm_as_field]
  exact congrArg Subtype.val hu.symm

theorem unit_norm_rep [IsTotallyReal E] (deg : finrank E F = 2)
    {v : F} {u : (𝓞 E)ˣ} (hv : Algebra.norm E v = (u:E)) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ),
      Algebra.norm E (v / algebraMap E F (r:E)) = (unitRep E i.val:E) := by
  obtain ⟨i,r,e⟩ := unit_cover E u
  have h : Algebra.norm E (v / algebraMap E F (r:E)) = (unitRep E i:E) := by
    have nr : algebraMap E F (r:E) ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr
      (fun h => r.ne_zero (Subtype.ext h))
    apply mul_right_cancel₀ (show Algebra.norm E (algebraMap E F (r:E)) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp nr)
    rw [← map_mul,div_mul_cancel₀ _ nr,hv,Algebra.norm_algebraMap,deg,e]
    simp
  exact ⟨⟨i,_,h⟩,r,h⟩

end SawinTower.Factor
end

section
/-! Equal nonzero quadratic norms have an integral Hilbert 90 witness. -/
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra E F] [IsGalois E F]

theorem equal_norm_ratio (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {x y : F} (ny : y ≠ 0) (same : Algebra.norm E x = Algebra.norm E y) :
    ∃ l : 𝓞 F, l ≠ 0 ∧ x * σ (l:F) = y * (l:F) := by
  have ss (z : F) : σ (σ z) = z := by
    change (σ*σ) z = z
    rw [two_prod ((IsGalois.card_aut_eq_finrank E F).trans deg) ns ns]
    rfl
  have ne : σ y ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ny
  have eq : x * σ x = y * σ y := by rw [pair_norm deg _ ns,same,pair_norm deg _ ns]
  obtain ⟨t,ht⟩ : ∃ t : F, x * σ t + σ y * t ≠ 0 := by
    by_contra! bad
    have e := bad 1
    rw [map_one,mul_one,mul_one] at e
    have ex : x = -σ y := eq_neg_of_add_eq_zero_left e
    apply ns
    ext t
    have h := bad t
    rw [ex,neg_mul,neg_add_eq_zero] at h
    exact mul_left_cancel₀ ne h
  let z := x * σ t + σ y * t
  have hz : x * σ z = y*z := by
    unfold z
    rw [map_add,map_mul,map_mul,ss,ss]
    linear_combination t * eq
  obtain ⟨a,b,nb,e⟩ := as_frac z
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have co : ((σ • b : 𝓞 F):F) = σ (b:F) := algebraMap_galRestrict_apply (𝓞 E) σ b
  have na : a ≠ 0 := by
    intro zero
    apply mul_ne_zero ht (show (b:F) ≠ 0 from fun h => nb (Subtype.ext h))
    rw [← show (a:F) = (x * σ t + σ y * t) * (b:F) from e,zero]; rfl
  refine ⟨a * (σ • b),mul_ne_zero na ((smul_ne_zero_iff_ne σ).mpr nb),?_⟩
  change x * σ ((a:F)*((σ • b : 𝓞 F):F)) = y*((a:F)*((σ • b : 𝓞 F):F))
  rw [co,e,map_mul,map_mul,ss]
  linear_combination (b:F) * σ (b:F) * hz

end SawinTower.Factor
end

section
/-! Lift and norm maps on units, together with their field identities. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

def liftU (F : Type) [Field F] [NumberField F] [Algebra E F] : (𝓞 E)ˣ →* (𝓞 F)ˣ :=
  Units.map (algebraMap (𝓞 E) (𝓞 F)).toMonoidHom

def normU (E : Type) [Field E] [NumberField E] [Algebra E F] : (𝓞 F)ˣ →* (𝓞 E)ˣ :=
  Units.map (Algebra.intNorm (𝓞 E) (𝓞 F))

theorem liftU_val (x : (𝓞 E)ˣ) : (liftU F x:F) = algebraMap E F (x:E) := rfl

theorem normU_val (x : (𝓞 F)ˣ) : (normU E x:E) = Algebra.norm E (x:F) :=
  norm_as_field E x.val

theorem val_div (x y : (𝓞 F)ˣ) : ((x/y : (𝓞 F)ˣ):F) = (x:F)/(y:F) := by
  apply (eq_div_iff (NumberField.Units.coe_ne_zero y)).mpr
  rw [← NumberField.Units.coe_mul,div_mul_cancel]

theorem inv_lift (σ : Gal(F/E)) (x : (𝓞 E)ˣ) : σ (liftU F x:F) = (liftU F x:F) := σ.commutes _

theorem twist_norm [IsTotallyReal E] (deg : finrank E F = 2)
    {α : F} {u : (𝓞 E)ˣ} (e : Algebra.norm E α = (u:E)) (v : (𝓞 F)ˣ) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ),
      Algebra.norm E (α * (v:F) / (liftU F r:F)) = (unitRep E i.val:E) := by
  apply unit_norm_rep deg (u:=u * normU E v)
  rw [map_mul,e,NumberField.Units.coe_mul,normU_val]

theorem twist_norm_signed [IsTotallyReal E] (deg : finrank E F = 2)
    {α : F} {u : (𝓞 E)ˣ} (e : Algebra.norm E α = (u:E)) (v : (𝓞 F)ˣ) :
    ∃ (i : GoodUnits E F) (r : (𝓞 E)ˣ), ∀ b : Bool,
      Algebra.norm E (α * ((v / liftU F (r * signUnit E b) : (𝓞 F)ˣ):F)) = (unitRep E i.val:E) := by
  obtain ⟨i,r,h⟩ := twist_norm deg e v
  refine ⟨i,r,fun b => ?_⟩
  rw [val_div,← mul_div_assoc,map_mul (liftU F),NumberField.Units.coe_mul,div_mul_eq_div_div]
  have nz := NumberField.Units.coe_ne_zero (liftU F (signUnit E b))
  apply mul_right_cancel₀ (show Algebra.norm E (liftU F (signUnit E b):F) ≠ 0 from mt Algebra.norm_eq_zero_iff.mp nz)
  rw [← map_mul,div_mul_cancel₀ _ nz,h,liftU_val,Algebra.norm_algebraMap,deg]
  cases b <;> simp [signUnit]

end SawinTower.Factor

end
end

section
/-! An ideal relation is unchanged by unit twists. Two relations with the
same norm give a Galois-invariant comparison ideal. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

def Relates (I J : Ideal (𝓞 F)) (w : F) : Prop :=
  ∃ x y : 𝓞 F, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * I = Ideal.span {y} * J ∧
    w * (y:F) = (x:F)

theorem Relates.nz {I J : Ideal (𝓞 F)} {w : F} (h : Relates I J w) : w ≠ 0 := by
  obtain ⟨x,y,nx,_,_,e⟩ := h
  intro z
  rw [z,zero_mul] at e
  exact nx (Subtype.ext e.symm)

theorem Relates.twist {I J : Ideal (𝓞 F)} {w : F} (h : Relates I J w) (u : (𝓞 F)ˣ) :
    Relates I J (w * (u:F)) := by
  obtain ⟨x,y,nx,ny,h,e⟩ := h
  refine ⟨x*u.val,y,mul_ne_zero nx u.ne_zero,ny,?_,?_⟩
  · rw [Ideal.span_singleton_mul_right_unit u.isUnit,h]
  change w * (u:F) * (y:F) = (x:F) * (u:F)
  rw [mul_right_comm,e]

theorem relate_cross {I J I' J' : Ideal (𝓞 F)} {w w' : F}
    (h : Relates I J w) (h' : Relates I' J' w') {l m : 𝓞 F}
    (e : w * (m:F) = w' * (l:F)) :
    Ideal.span {l} * I * J' = Ideal.span {m} * J * I' := by
  obtain ⟨x,y,nx,ny,h,f⟩ := h
  obtain ⟨a,b,na,nb,h',g⟩ := h'
  have t : x*b*m = a*y*l := by
    apply Subtype.ext
    change (x:F)*(b:F)*(m:F) = (a:F)*(y:F)*(l:F)
    rw [← f,← g]
    linear_combination (y:F)*(b:F)*e
  apply mul_left_cancel₀ (mul_ne_zero (span_nz na) (span_nz ny))
  calc
    _ = Ideal.span {a*y*l} * I * J' := by
      rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton]
      ac_rfl
    _ = Ideal.span {m} * (Ideal.span {x} * I) * (Ideal.span {b} * J') := by
      rw [← t,← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton]
      ac_rfl
    _ = _ := by rw [h,← h']; ac_rfl

theorem compare_descend (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1) (I J : NI F) (w z : F) (same : Algebra.norm E w = Algebra.norm E z) :
    letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
    Relates I.val (σ • I.val) w → Relates J.val (σ • J.val) z →
    ∃ (l : 𝓞 F) (A : NI E), l ≠ 0 ∧ w * σ (l:F) = z * (l:F) ∧
      A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * (σ • J.val) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  intro h k
  obtain ⟨l,nl,e⟩ := equal_norm_ratio deg σ ns k.nz same
  have eq : σ • (Ideal.span {l} * I.val * (σ • J.val)) = Ideal.span {l} * I.val * (σ • J.val) := by
    have sp : σ • Ideal.span {l} = Ideal.span {σ • l} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [smul_mul',smul_mul',sp,smul_smul,two_prod ((IsGalois.card_aut_eq_finrank E F).trans deg) ns ns,one_smul]
    exact (relate_cross h k (m:=σ • l) (l:=l) (by
      rw [show ((σ • l : 𝓞 F):F) = σ (l:F) from algebraMap_galRestrict_apply (𝓞 E) σ l,e])).symm
  have nz := mul_ne_zero (mul_ne_zero (span_nz nl) (nonZeroDivisors.ne_zero I.property))
    ((smul_ne_zero_iff_ne σ).mpr (nonZeroDivisors.ne_zero J.property))
  obtain ⟨A,hA⟩ := invariant_descend deg ur σ ns ⟨_,mem_nonZeroDivisors_of_ne_zero nz⟩ eq
  exact ⟨l,A,nl,e,hA⟩

end SawinTower.Factor

end
end

section
/-! An equality of descended classes identifies the original fixed classes.
If their ideal representatives agree, the comparison scalar is a unit. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

theorem compare_class {I J : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * J.val * B) :
    ∃ a b : 𝓞 E, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.span {algebraMap (𝓞 E) (𝓞 F) a * l} * I.val =
      Ideal.span {algebraMap (𝓞 E) (𝓞 F) b * m} * J.val := by
  obtain ⟨a,b,na,nb',e⟩ := ClassGroup.mk0_eq_mk0_iff.mp eq
  have f := congrArg (Ideal.map (algebraMap (𝓞 E) (𝓞 F))) e
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,h,k,
    ← mul_assoc,← mul_assoc,Ideal.span_singleton_mul_span_singleton,
    ← mul_assoc (Ideal.span {algebraMap (𝓞 E) (𝓞 F) b}),← mul_assoc,
    Ideal.span_singleton_mul_span_singleton] at f
  exact ⟨a,b,na,nb',mul_right_cancel₀ nb f⟩

theorem compare_class_eq {I J : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * J.val * B) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨a,b,na,nb',e⟩ := compare_class nb eq nl nm h k
  have n := FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 F)
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨_,_,mul_ne_zero ((map_ne_zero_iff _ n).mpr na) nl,
    mul_ne_zero ((map_ne_zero_iff _ n).mpr nb') nm,e⟩

theorem compare_class_unit (σ : Gal(F/E)) {I : NI F} {B : Ideal (𝓞 F)} (nb : B ≠ 0)
    {A A' : NI E} (eq : ClassGroup.mk0 A = ClassGroup.mk0 A')
    {l m : 𝓞 F} (nl : l ≠ 0) (nm : m ≠ 0)
    (h : A.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {l} * I.val * B)
    (k : A'.val.map (algebraMap (𝓞 E) (𝓞 F)) = Ideal.span {m} * I.val * B)
    {w z v : F} (p : w * σ (l:F) = v * (l:F)) (q : z * σ (m:F) = v * (m:F)) :
    ∃ u : (𝓞 F)ˣ, w * σ (u:F) = z * (u:F) := by
  obtain ⟨a,b,na,nb',e⟩ := compare_class nb eq nl nm h k
  obtain ⟨u,hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp
    (mul_right_cancel₀ (nonZeroDivisors.ne_zero I.property) e)).symm
  let x := algebraMap E F (a:E)
  let y := algebraMap E F (b:E)
  have nx : x ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun h => na (Subtype.ext h))
  have ny : y ≠ 0 := (map_ne_zero_iff _ (algebraMap E F).injective).mpr (fun h => nb' (Subtype.ext h))
  have t : y * (m:F) * (u:F) = x * (l:F) := congrArg Subtype.val hu
  have r := congrArg σ t
  rw [map_mul,map_mul,map_mul,show σ x = x from σ.commutes _,show σ y = y from σ.commutes _] at r
  refine ⟨u,mul_left_cancel₀ (mul_ne_zero ny ((map_ne_zero_iff _ σ.injective).mpr
    (show (m:F) ≠ 0 from fun h => nm (Subtype.ext h)))) ?_⟩
  linear_combination w * r + x * p - v * t - y * (u:F) * q

end SawinTower.Factor

end
end

section
/-! The last label is a downstairs unit square class. After extracting
its square, the remaining upstairs unit is determined up to sign. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

theorem remove_square (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {α z : F} {v u : (𝓞 F)ˣ} {r : (𝓞 E)ˣ}
    (h : α * ((v / liftU F r : (𝓞 F)ˣ):F) * σ (u:F) = z * (u:F))
    {t d : (𝓞 E)ˣ} (e : r / normU E u = t * d^2) :
    α * (v:F) = z * (liftU F t:F) * ((u * liftU F d : (𝓞 F)ˣ):F)^2 := by
  have q : (liftU F r:F) = (liftU F t:F) * (liftU F d:F)^2 * ((u:F) * σ (u:F)) := by
    rw [div_eq_iff_eq_mul.mp e,map_mul,map_mul,map_pow,NumberField.Units.coe_mul,
      NumberField.Units.coe_mul,NumberField.Units.coe_pow,liftU_val (F:=F) (normU E u),
      normU_val,pair_norm deg _ ns]
  rw [val_div,← mul_div_assoc,div_mul_eq_mul_div] at h
  have a := (div_eq_iff (NumberField.Units.coe_ne_zero (liftU F r))).mp h
  rw [q] at a
  rw [NumberField.Units.coe_mul]
  apply mul_right_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr (NumberField.Units.coe_ne_zero u))
  linear_combination a

theorem square_label [IsTotallyReal E] (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    {α z : F} {v u : (𝓞 F)ˣ} {r : (𝓞 E)ˣ}
    (h : α * ((v / liftU F r : (𝓞 F)ˣ):F) * σ (u:F) = z * (u:F)) :
    ∃ (i : UnitIndex E) (U : (𝓞 F)ˣ),
      α * (v:F) = z * (liftU F (unitRep E i):F) * (U:F)^2 ∧
      r = unitRep E i * normU E U := by
  obtain ⟨i,d,e⟩ := unit_cover E (r / normU E u)
  refine ⟨i,u * liftU F d,remove_square deg σ ns h e,?_⟩
  have nd : normU E (liftU F d) = d^2 := by
    apply NumberField.Units.coe_injective E
    dsimp only
    rw [normU_val,liftU_val,Algebra.norm_algebraMap,deg,NumberField.Units.coe_pow]
  rw [map_mul,nd,div_eq_iff_eq_mul.mp e]
  ac_rfl

theorem square_label_unique [IsTotallyReal F] (deg : finrank E F = 2)
    {α z : F} (na : α ≠ 0) {x y : UnitIndex F} {u v : (𝓞 F)ˣ}
    (p : α * (unitRep F x:F) = z * (u:F)^2)
    (q : α * (unitRep F y:F) = z * (v:F)^2) :
    x = y ∧ normU E u = normU E v := by
  have t : (unitRep F x:F) * (v:F)^2 = (unitRep F y:F) * (u:F)^2 := by
    apply mul_left_cancel₀ na
    linear_combination (v:F)^2*p - (u:F)^2*q
  have eq : x = y := by
    apply unitRep_distinct F x y (unitRep F y * u / v)
    apply NumberField.Units.coe_injective F
    dsimp only
    rw [NumberField.Units.coe_pow,val_div,NumberField.Units.coe_mul,NumberField.Units.coe_mul,div_pow]
    apply (div_eq_iff (pow_ne_zero _ (NumberField.Units.coe_ne_zero v))).mpr
    linear_combination -(unitRep F y:F)*t
  subst y
  have e := mul_left_cancel₀ (NumberField.Units.coe_ne_zero (unitRep F x)) t
  refine ⟨rfl,?_⟩
  apply NumberField.Units.coe_injective E
  dsimp only
  rw [normU_val,normU_val]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with hh | hh
  · rw [hh]
  rw [hh,← neg_one_mul,← map_one (algebraMap E F),← map_neg,map_mul,Algebra.norm_algebraMap,deg]; simp

end SawinTower.Factor

end
end

section
/-! Use one reference representative for each normable unit. Comparing with
that representative produces a class downstairs. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

section
variable {X Y : Type} [Nonempty X]
def anchor (f : X → Y) (x : X) := Function.invFun f (f x)

theorem anchor_spec (f : X → Y) (x : X) : f (anchor f x) = f x :=
  Function.invFun_eq ⟨x,rfl⟩

theorem anchor_same {f : X → Y} {x y : X} (h : f x = f y) : anchor f x = anchor f y :=
  congrArg (Function.invFun f) h
end

variable {X Y : Type} [Nonempty X]

theorem coarse_label (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1)
    (I : X → NI F) (f : X → Y) (w : X → F)
    (same : ∀ x y, f x = f y → Algebra.norm E (w x) = Algebra.norm E (w y))
    (rel : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           ∀ x, Relates (I x).val (σ • (I x).val) (w x)) :
    ∃ g : X → Y × Cl E, ∀ x y, g x = g y →
      ClassGroup.mk0 (I x) = ClassGroup.mk0 (I y) ∧
      (I x = I y → ∃ u : (𝓞 F)ˣ, w x * σ (u:F) = w y * (u:F)) := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  choose l A nl e h using fun x => compare_descend deg ur σ ns (I x) (I (anchor f x))
    (w x) (w (anchor f x)) (same _ _ (anchor_spec f x).symm) (rel x) (rel _)
  refine ⟨fun x => (f x,ClassGroup.mk0 (A x)),fun x y he => ?_⟩
  obtain ⟨hf,hc⟩ := Prod.mk.inj he
  have hy := h y
  have ey := e y
  rw [← anchor_same hf] at hy ey
  have nb := (smul_ne_zero_iff_ne σ).mpr (nonZeroDivisors.ne_zero (I (anchor f x)).property)
  refine ⟨compare_class_eq nb hc (nl x) (nl y) (h x) hy,fun eq => ?_⟩
  rw [← eq] at hy
  exact compare_class_unit σ nb hc (nl x) (nl y) (h x) hy (e x) ey

end SawinTower.Factor

end
end

section
/-! Once the coarse data are fixed, a single unit square class of the base
field separates all remaining representatives. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]
variable {X Y : Type} [Nonempty X]

theorem fine_label (deg : finrank E F = 2) (σ : Gal(F/E)) (ns : σ ≠ 1)
    (g : X → Y) (α : X → F) (na : ∀ x, α x ≠ 0)
    (j : X → UnitIndex F) (r : X → (𝓞 E)ˣ)
    (same : ∀ x y, g x = g y → α x = α y)
    (unit : ∀ x y, g x = g y → ∃ u : (𝓞 F)ˣ,
      α x * ((unitRep F (j x) / liftU F (r x) : (𝓞 F)ˣ):F) * σ (u:F) =
      α y * ((unitRep F (j y) / liftU F (r y) : (𝓞 F)ˣ):F) * (u:F)) :
    ∃ k : X → UnitIndex E, ∀ x y, g x = g y → k x = k y → j x = j y ∧ r x = r y := by
  let w (x : X) := α x * ((unitRep F (j x) / liftU F (r x) : (𝓞 F)ˣ):F)
  have aux (x : X) : ∃ (i : UnitIndex E) (U : (𝓞 F)ˣ),
      α x * (unitRep F (j x):F) = w (anchor g x) * (liftU F (unitRep E i):F) * (U:F)^2 ∧
      r x = unitRep E i * normU E U := by
    obtain ⟨u,hu⟩ := unit x (anchor g x) (anchor_spec g x).symm
    exact square_label deg σ ns hu
  choose k U h e using aux
  refine ⟨k,fun x y hg hk => ?_⟩
  have hy := h y
  rw [← same x y hg,← anchor_same hg,← hk] at hy
  obtain ⟨eq,n⟩ := square_label_unique deg (na x) (h x) hy
  exact ⟨eq,by rw [e x,e y,n,hk]⟩

theorem sign_inj (E : Type) [Field E] [NumberField E] : Function.Injective (signUnit E) := by
  intro x y h
  cases x <;> cases y <;> try rfl
  all_goals
    have t := congrArg (fun u : (𝓞 E)ˣ => (u:E)) h
    norm_num [signUnit] at t

end SawinTower.Factor

end
end

section
/-! Counting the two signs, all upstairs square classes and fixed ideal
classes against the three labels gives the ambiguous class bound. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]

theorem upper_injection {C : Type} [Nonempty C] (I : C → NI F)
    (inj : Function.Injective (fun c => ClassGroup.mk0 (I c)))
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (σ : Gal(F/E)) (ns : σ ≠ 1)
    (fix : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
           ∀ c, conjugateC F σ (ClassGroup.mk0 (I c)) = ClassGroup.mk0 (I c)) :
    ∃ f : C × UnitIndex F × Bool → (GoodUnits E F × Cl E) × UnitIndex E, Function.Injective f := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  have base (c : C) : ∃ (α : F) (u : (𝓞 E)ˣ),
      Relates (I c).val (σ • (I c).val) α ∧ Algebra.norm E α = (u:E) := by
    obtain ⟨x,y,u,nx,ny,h,e⟩ := fixed_witness σ (I c) (fix c)
    exact ⟨_,u,⟨x,y,nx,ny,h,div_mul_cancel₀ _ (show (y:F) ≠ 0 from fun z => ny (Subtype.ext z))⟩,e⟩
  choose α u h e using base
  choose i r t using fun c j => twist_norm_signed deg (e c) (unitRep F j)
  let X := C × UnitIndex F × Bool
  let j (x : X) := x.2.1
  let R (x : X) := r x.1 (j x) * signUnit E x.2.2
  let W (x : X) := α x.1 * ((unitRep F (j x) / liftU F (R x) : (𝓞 F)ˣ):F)
  let f (x : X) := i x.1 (j x)
  have norm (x : X) : Algebra.norm E (W x) = (unitRep E (f x).val:E) := t x.1 (j x) x.2.2
  have same (x y : X) (eq : f x = f y) : Algebra.norm E (W x) = Algebra.norm E (W y) := by
    rw [norm,norm,eq]
  obtain ⟨g,hg⟩ := coarse_label deg ur σ ns (fun x : X => I x.1) f W same
    (fun x => (h x.1).twist _)
  have fst (x y : X) (eq : g x = g y) : x.1 = y.1 := inj (hg x y eq).1
  obtain ⟨k,hk⟩ := fine_label deg σ ns g (fun x => α x.1) (fun x => (h x.1).nz) j R
    (fun x y eq => congrArg α (fst x y eq)) (fun x y eq => (hg x y eq).2 (congrArg I (fst x y eq)))
  refine ⟨fun x => (g x,k x),?_⟩
  intro x y eq
  obtain ⟨eg,ek⟩ := Prod.mk.inj eq
  have ec := fst x y eg
  obtain ⟨ej,er⟩ := hk x y eg ek
  unfold R at er
  rw [ec,ej] at er
  exact Prod.ext ec (Prod.ext ej (sign_inj E (mul_left_cancel er)))

end SawinTower.Factor

end
end

section
/-! The upper bound is unconditional. Only the norm index bound remains. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]

variable [IsTotallyReal E] [IsTotallyReal F]
theorem upper_proved (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) :
    UpperBound E F := by
  classical
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  intro σ ns
  let C := (difference (conjugateC F σ)).ker
  choose I hI using fun c : C => ClassGroup.mk0_surjective c.val
  have inj : Function.Injective (fun c => ClassGroup.mk0 (I c)) := by
    intro c d he
    dsimp only at he
    rw [hI,hI] at he
    exact Subtype.ext he
  have fix (c : C) : conjugateC F σ (ClassGroup.mk0 (I c)) = ClassGroup.mk0 (I c) := by
    rw [hI]
    exact div_eq_one.mp (show conjugateC F σ c.val / c.val = 1 from c.property)
  obtain ⟨f,hf⟩ := upper_injection I inj deg ur σ ns fix
  have le := Nat.card_le_card_of_injective f hf
  have rank : finrank ℚ F = finrank ℚ E + finrank ℚ E := by
    rw [← Module.finrank_mul_finrank ℚ E F,deg,mul_two]
  rw [Nat.card_prod,Nat.card_prod,unit_index_size F,Nat.card_prod,Nat.card_prod,
    unit_index_size E,rank,pow_add,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ finrank ℚ E from by positivity)
  unfold C at le
  convert le using 1 <;> ac_rfl

def NormIndex : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 F) = ⊤ → LowerBound E F

theorem from_norm_index (lo : NormIndex) :
    Erdos90.SawinExplicitStatement := by
  apply from_class_bounds
  intro K L _ _ _ _ _ _ _ _ deg ur
  exact ⟨lo K L deg ur,upper_proved deg ur⟩

end SawinTower.Factor

end
end

section
/-! Write the Dedekind zeta function as a real sum over nonzero ideals. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

theorem sum_fibers {A B : Type} (g : A → B) {f : A → ℝ} (hf : Summable f) :
    ∑' a, f a = ∑' b, ∑' a : {a // g a = b}, f a.val := by
  let e := Equiv.sigmaFiberEquiv g
  exact (e.tsum_eq f).symm.trans ((e.summable_iff.mpr hf).tsum_sigma)

theorem summable_fibers {A B : Type} (g : A → B) {f : A → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Summable f ↔ (∀ b, Summable fun a : {a // g a = b} => f a.val) ∧
      Summable fun b => ∑' a : {a // g a = b}, f a.val :=
  summable_partition (s:=fun b => {a | g a = b}) hf (fun i => ⟨g i,rfl,fun _ h => Eq.symm h⟩)

def wt (s : ℝ) (I : NI E) : ℝ := (absNorm I.val : ℝ) ^ (-s)

theorem wt_pos (s : ℝ) (I : NI E) : 0 < wt s I :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors I)) _

theorem wt_mul (s : ℝ) (I J : NI E) : wt s (I*J) = wt s I * wt s J := by
  unfold wt
  rw [Submonoid.coe_mul,map_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

@[simp] theorem wt_one (s : ℝ) : wt s (1 : NI E) = 1 := by simp [wt]

def Z (E : Type) [Field E] [NumberField E] (s : ℝ) := ∑' I : NI E, wt s I

theorem norm_fiber (s : ℝ) (n : ℕ) :
    ((∑' I : {I : NI E // absNorm I.val = n}, wt s I.val : ℝ):ℂ) =
      LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 E) // absNorm I = m}:ℂ)) s n := by
  by_cases hn : n = 0
  · subst n
    have : IsEmpty {I : NI E // absNorm I.val = 0} := ⟨fun I => absNorm_ne_zero_of_nonZeroDivisors I.val I.property⟩
    simp [LSeries.term_def]
  have eq : ∀ I : {I : NI E // absNorm I.val = n}, wt s I.val = (n:ℝ)^(-s) :=
    fun I => by unfold wt; rw [I.property]
  let e : {I : NI E // absNorm I.val = n} ≃ {I : Ideal (𝓞 E) // absNorm I = n} :=
    Equiv.subtypeSubtypeEquivSubtype (p:=fun I : Ideal (𝓞 E) => I ∈ (Ideal (𝓞 E))⁰) (q:=fun I => absNorm I = n) (fun h => mem_nonZeroDivisors_of_ne_zero
      (fun z => hn (h.symm.trans (absNorm_eq_zero_iff.mpr z))))
  simp_rw [eq]
  rw [tsum_const,Nat.card_congr e,nsmul_eq_mul,Real.rpow_neg (by positivity),
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast,LSeries.term_of_ne_zero hn,div_eq_mul_inv]

theorem zeta_sum (E : Type) [Field E] [NumberField E] (s : ℝ) :
    (Z E s : ℂ) = dedekindZeta E s := by
  let g (I : NI E) := absNorm I.val
  have fin (n : ℕ) : Finite {I : NI E // g I = n} := by
    let : Finite {I : Ideal (𝓞 E) // absNorm I = n} := (finite_setOfPred_absNorm_eq n).to_subtype
    exact Finite.of_injective (fun I => (⟨I.val.val,I.property⟩ : {I : Ideal (𝓞 E) // absNorm I = n}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : {I : Ideal (𝓞 E) // absNorm I = n} => a.val) h)))
  unfold Z dedekindZeta LSeries
  simp_rw [← norm_fiber,← Complex.ofReal_tsum]
  by_cases h : Summable (wt s : NI E → ℝ)
  · exact congrArg Complex.ofReal (sum_fibers g h)
  have h' : ¬Summable (fun n => ∑' I : {I : NI E // g I = n}, wt s I.val) :=
    fun hn => h ((summable_fibers g (fun i => (wt_pos s i).le)).mpr ⟨fun n => (letI := Fintype.ofFinite {I : NI E // g I = n}; (hasSum_fintype _).summable),hn⟩)
  rw [tsum_eq_zero_of_not_summable h,tsum_eq_zero_of_not_summable h']

theorem Z_limit (E : Type) [Field E] [NumberField E] :
    Tendsto (fun s : ℝ => (s-1)*Z E s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue E)) := by
  apply tendsto_ofReal_iff.mp
  simp_rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,zeta_sum]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT E

theorem wt_eventual (E : Type) [Field E] [NumberField E] :
    ∀ᶠ s in 𝓝[>] (1:ℝ), Summable (wt s : NI E → ℝ) := by
  filter_upwards [(Z_limit E).eventually_ne (dedekindZeta_residue_ne_zero E)] with s h
  by_contra hn
  exact h (by unfold Z; rw [tsum_eq_zero_of_not_summable hn,mul_zero])

end SawinTower.Factor

end
end

import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart3D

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
/-! Clear denominators by squares and incorporate auxiliary twists. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem InvSq.mul {x y : F} (hx : InvSq E x) (hy : InvSq E y) : InvSq E (x*y) := by
  intro σ
  obtain ⟨u,hu⟩ := hx σ
  obtain ⟨v,hv⟩ := hy σ
  exact ⟨u*v,by rw [map_mul,hu,hv]; ring⟩

theorem inv_map (u : 𝓞 E) : InvSq E ((algebraMap (𝓞 E) (𝓞 F) u : 𝓞 F) : F) :=
  fun σ => ⟨1,by rw [one_pow,one_mul]; exact σ.commutes (u:E)⟩

theorem inv_scale {x : F} (hx : InvSq E x) {d : F} (hd : d ≠ 0) : InvSq E (d^2*x) := by
  apply InvSq.mul _ hx
  intro σ
  exact ⟨σ d / d, by rw [map_pow,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hd)]⟩

theorem clear_sq {x : F} (nx : x ≠ 0) (hx : InvSq E x) :
    ∃ (z : 𝓞 F) (d : F), z ≠ 0 ∧ d ≠ 0 ∧ (z:F) = d^2*x ∧ InvSq E (z:F) := by
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have nb : (b:F) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  have e : ((a*b : 𝓞 F) : F) = (b:F)^2*x := by
    change (a:F) * (b:F) = _
    change (a:F) / (b:F) = x at eq
    rw [← eq]; field_simp
  refine ⟨a*b,b,?_,nb,e,by rw [e]; exact inv_scale hx nb⟩
  intro h
  rw [h] at e
  exact (mul_ne_zero (pow_ne_zero 2 nb) nx) e.symm

theorem even_twist {x : 𝓞 F} (nx : x ≠ 0) (hx : EvenIdeal x)
    {a : 𝓞 E} (na : a ≠ 0) (sq : ∃ I : Ideal (𝓞 E), Ideal.span {a} = I^2) :
    EvenIdeal (x*algebraMap (𝓞 E) (𝓞 F) a) := by
  obtain ⟨I,hI⟩ := sq
  let f := algebraMap (𝓞 E) (𝓞 F)
  have ne : f a ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr na
  have m : Ideal.span {f a} = (I.map f)^2 := by
    rw [← Set.image_singleton,← Ideal.map_span,hI,Ideal.map_pow]
  intro P pr
  have h := hx P pr
  rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz nx) (span_nz ne),m,ordI_sq]
  omega

end SawinTower

end
end

section
/-! Reduce the square-class estimate to local tests on integral elements
whose principal ideals have even exponents everywhere. -/
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField nonZeroDivisors

def EvenCode : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ (X : Type) [Finite X] (y : X → 𝓞 F), (∀ i, y i ≠ 0) →
    (∀ i, InvSq E (y i:F)) → (∀ i, EvenIdeal (y i)) →
    ∃ code : X → Fin (2^(finrank ℚ E + finrank ℚ E)),
      ∀ i j, code i = code j → GoodRoot ((y i:F) * (y j:F))

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem ref_choice {X D : Type} (c : X → D) :
    ∃ r : X → X, (∀ x, c x = c (r x)) ∧ ∀ x y, c x = c y → r x = r y := by
  have rep (d : Set.range c) : ∃ x, c x = d.val := d.property
  choose s hs using rep
  exact ⟨fun x => s ⟨c x,x,rfl⟩,fun x => (hs ⟨c x,x,rfl⟩).symm,
    fun x y h => congrArg s (Subtype.ext h)⟩

theorem cancel_card (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    (n h : ℕ) (base : finrank ℚ E ≤ 2)
    (bound : n * Nat.card (TwistIndex E) ≤
      Nat.card (ClassCode E × Fin (2^(finrank ℚ E + finrank ℚ E))) * 2^h) :
    n ≤ 2^(h+2) := by
  rw [twist_index_size,Nat.card_prod,Nat.card_fin,class_cancel,pow_add] at bound
  have pos : 0 < Nat.card (ClTwo E) * 2^finrank ℚ E := Nat.mul_pos Nat.card_pos (by positivity)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_left base h))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [pow_add]
  exact bound.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem defect_of_even (localTest : EvenCode) : DefectCount := by
  classical
  intro E F _ _ _ _ _ _ _ _ base pg ur full I _ y ny inv big
  by_contra! bad
  choose z d nz nd ez iz using fun i => clear_sq (ny i) (show InvSq E (y i) from inv i)
  choose J hJ using fun i => parity_support ur (nz i) (iz i)
  let c := fun i => classCode (J i)
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose u nu even using fun i => corrected_even (nz i) (nz (r i)) (hJ i) (hJ (r i)) (hr i)
  obtain ⟨a,na,sa,sep⟩ := twist_family E
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nn {t : 𝓞 E} (nt : t ≠ 0) : f t ≠ 0 :=
    (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr nt
  let w (i : I) := z i * z (r i) * f (u i)
  have nw (i : I) : w i ≠ 0 := mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nn (nu _))
  let X := I × TwistIndex E
  let b (x : X) := w x.1 * f (a x.2)
  have nb (x : X) : b x ≠ 0 := mul_ne_zero (nw _) (nn (na _))
  have ib (x : X) : InvSq E (b x:F) :=
    (((iz x.1).mul (iz (r x.1))).mul (inv_map (u x.1))).mul (inv_map (a x.2))
  have eb (x : X) : EvenIdeal (b x) := even_twist (nw _) (even x.1) (na _) (sa _)
  obtain ⟨k,hk⟩ := localTest E F base pg ur X b nb ib eb
  let t (x : X) := (u x.1:E) * (a x.2:E)
  have nt (x : X) : t x ≠ 0 := mul_ne_zero (fun h => nu _ (Subtype.ext h)) (fun h => na _ (Subtype.ext h))
  have eq (x : X) : (b x:F) = d x.1 ^ 2 * y x.1 * (z (r x.1):F) * algebraMap E F (t x) := by
    unfold t
    rw [map_mul,← ez]
    change (z x.1:F) * (z (r x.1):F) * algebraMap E F (u x.1:E) * algebraMap E F (a x.2:E) = _
    ring
  apply Nat.not_le_of_lt big
  apply cancel_card E _ _ base
  refine twist_bound y ny full bad t nt ?_ (fun x => (c x.1,k x)) ?_
  · rintro i s v ⟨l,hl⟩
    apply sep s v
    have ne : (u i:E) ≠ 0 := fun e => nu _ (Subtype.ext e)
    change l^2 = (u i:E) * (a s:E) * ((u i:E) * (a v:E)) at hl
    exact ⟨l/(u i:E), by rw [div_pow,hl]; field_simp⟩
  intro x v h
  have e := same x.1 v.1 (congrArg Prod.fst h)
  have hv := hk x v (congrArg Prod.snd h)
  have n : (z (r v.1):F) ≠ 0 := fun p => nz _ (Subtype.ext p)
  apply good_remove_square (mul_ne_zero (mul_ne_zero (nd x.1) (nd v.1)) n)
  rw [eq,eq,e] at hv
  convert hv using 1
  rw [map_mul]
  ring

end SawinTower

end
end

section
/-! Control all real signs with one bit per embedding downstairs. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] [IsTotallyReal F]

theorem real_mul (φ : F →+* ℂ) (x y : F) : (φ (x*y)).re = (φ x).re * (φ y).re := by
  have h : (φ x).im = 0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) x)
  rw [map_mul,Complex.mul_re,h,zero_mul,sub_zero]

theorem sign_code {X : Type} (y : X → 𝓞 F) (inv : ∀ i, InvSq E (y i:F)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ φ : F →+* ℂ, 0 ≤ (φ ((y i:F)*(y j:F))).re := by
  classical
  let D := (E →+* ℂ) → Bool
  have card : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_fun,Fintype.card_bool,NumberField.Embeddings.card]
  let c (i : X) : D := fun ψ => decide (0 ≤ (ComplexEmbedding.lift F ψ (y i:F)).re)
  refine ⟨fun i => Fintype.equivFinOfCardEq card (c i),fun i j h φ => ?_⟩
  let ψ := φ.comp (algebraMap E F)
  let f := ComplexEmbedding.lift F ψ
  have eq : c i = c j := (Fintype.equivFinOfCardEq card).injective h
  have sign : (0 ≤ (f (y i:F)).re) ↔ (0 ≤ (f (y j:F)).re) :=
    decide_eq_decide.mp (congrFun eq ψ)
  have good : 0 ≤ (f ((y i:F)*(y j:F))).re := by
    rw [real_mul]
    by_cases hi : 0 ≤ (f (y i:F)).re
    · exact mul_nonneg hi (sign.mp hi)
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge (mt sign.mpr hi))
  obtain ⟨σ,hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq f φ
    (show f.comp (algebraMap E F) = ψ from ComplexEmbedding.lift_comp_algebraMap F ψ)
  obtain ⟨b,hb⟩ := ((inv i).mul (inv j)) σ.symm
  rw [← hσ,RingHom.comp_apply]
  change 0 ≤ (f (σ.symm ((y i:F)*(y j:F)))).re
  rw [hb,real_mul,sq,real_mul]
  exact mul_nonneg (mul_self_nonneg _) good

end SawinTower

end
end

section
/-! Local units in a given square class. The element t is a generator of the
square root ideal after localization, so t²/x is integral and prime to P. -/
noncomputable section
namespace SawinTower
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

theorem even_square {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x) :
    ∃ J : Ideal (𝓞 F), Ideal.span {x} = J^2 := by
  classical
  obtain ⟨s,hs⟩ := Multiset.exists_smul_of_dvd_count (normalizedFactors (Ideal.span {x}))
    (k:=2) (fun P hP => Nat.dvd_of_mod_eq_zero (h P (prime_of_normalized_factor _ hP)))
  exact ⟨s.prod,by rw [← Ideal.prod_normalizedFactors_eq_self (span_nz nx),hs,Multiset.prod_nsmul]⟩

theorem local_generator {J P : Ideal (𝓞 F)} (nj : J ≠ 0) (hp : P ≠ ⊤) :
    ∃ (t : 𝓞 F) (A : Ideal (𝓞 F)), Ideal.span {t} = J*A ∧ ¬A ≤ P := by
  have h : ¬J ≤ J*P := by
    intro h
    have eq := le_antisymm Ideal.mul_le_left h
    exact hp ((mul_left_cancel₀ nj (eq.trans (mul_one _).symm)).trans Ideal.one_eq_top)
  obtain ⟨t,ht,hp'⟩ := Set.not_subset.mp (show ¬(J : Set (𝓞 F)) ⊆ ↑(J*P) from h)
  obtain ⟨A,e⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr ht)
  refine ⟨t,A,e,fun le => hp' ((Ideal.span_singleton_le_iff_mem _).mp ?_)⟩
  rw [e]
  exact Ideal.mul_mono le_rfl le

theorem local_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) :
    ∃ (u : 𝓞 F) (v : F), u ∉ P ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨J,hJ⟩ := even_square nx h
  have nj : J ≠ 0 := by intro e; apply span_nz nx; rw [hJ,e,zero_pow (by decide)]
  obtain ⟨t,A,et,na⟩ := local_generator nj hp.ne_top
  have e : Ideal.span {t^2} = Ideal.span {x} * A^2 := by
    rw [← Ideal.span_singleton_pow,et,mul_pow,hJ]
  have d : x ∣ t^2 := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (e.le.trans Ideal.mul_le_left))
  obtain ⟨u,hu⟩ := d
  rw [hu,← Ideal.span_singleton_mul_span_singleton] at e
  have ne : (x:F) ≠ 0 := fun he => nx (Subtype.ext he)
  refine ⟨u,(t:F)/(x:F),?_,?_⟩
  · intro mem
    have le := (Ideal.span_singleton_le_iff_mem P).mpr mem
    rw [mul_left_cancel₀ (span_nz nx) e,sq,hp.mul_le] at le
    exact le.elim na na
  have eq : (t:F)^2 = (x:F)*(u:F) := congrArg Subtype.val hu
  rw [div_pow,eq]
  field_simp

def DiscAt (P : Ideal (𝓞 F)) (y : F) :=
  ∃ (a b : 𝓞 F) (v : F), v^2*y = ((a^2-4*b : 𝓞 F) : F) ∧ a^2-4*b ∉ P

theorem odd_disc {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (P : Ideal (𝓞 F)) (hp : P.IsPrime) (odd : (2 : 𝓞 F) ∉ P) : DiscAt P (x:F) := by
  obtain ⟨u,v,nu,hv⟩ := local_unit nx h P hp
  refine ⟨0,-u,2*v,?_,?_⟩
  · change (2*v)^2*(x:F) = (0:F)^2-4*(-(u:F))
    rw [mul_pow,mul_assoc,hv]; ring
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_neg,sub_neg_eq_add,zero_add]
  intro mem
  have four := (hp.mem_or_mem mem).resolve_right nu
  exact odd ((hp.pow_mem_iff_mem 2 (by decide)).mp (by norm_num; exact four))

end SawinTower

end
end

section
/-! Pass from a congruence at one prime above two to a global integral
discriminant. Other primes are cleared by a square which is a unit here. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors Pointwise
variable {F : Type} [Field F] [NumberField F]

theorem away_factor {Q I : Ideal (𝓞 F)} (pr : Prime Q) (ne : I ≠ 0) :
    ∃ A : Ideal (𝓞 F), I = Q^ordI Q I * A ∧ ¬A ≤ Q := by
  rw [ordI_mult pr ne]
  obtain ⟨A,h,n⟩ := (FiniteMultiplicity.of_prime_left pr ne).exists_eq_pow_mul_and_not_dvd
  exact ⟨A,h,mt Ideal.dvd_iff_le.mpr n⟩

theorem clear_congr {Q : Ideal (𝓞 F)} (pr : Prime Q) {e : ℕ}
    (he : ordI Q (Ideal.span {(2:𝓞 F)}) = e) {y : F} (a u : 𝓞 F) (v : F)
    (nu : u ∉ Q) (hv : v^2*y = (u:F)) (cong : a^2-u ∈ Q^(2*e)) :
    DiscAt Q y := by
  obtain ⟨A,ha,na⟩ := away_factor pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))
  rw [he] at ha
  obtain ⟨d,hd,nd⟩ := Set.not_subset.mp (show ¬(A:Set (𝓞 F)) ⊆ ↑Q from na)
  have div : (4:𝓞 F) ∣ d^2 * (a^2-u) := by
    apply Ideal.mem_span_singleton.mp
    rw [show (4:𝓞 F) = 2^2 by norm_num,← Ideal.span_singleton_pow,ha,mul_pow,← pow_mul,
      Nat.mul_comm e 2,mul_comm]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hd 2) cong
  obtain ⟨b,hb⟩ := div
  have eq : (d*a)^2-4*b = d^2*u := by rw [← hb]; ring
  refine ⟨d*a,b,(d:F)*v,?_,?_⟩
  · rw [eq,mul_pow,mul_assoc,hv]; rfl
  rw [eq]
  have p := Ideal.isPrime_of_prime pr
  exact fun h => nd ((p.pow_mem_iff_mem 2 (by decide)).mp ((p.mem_or_mem h).resolve_right nu))

theorem disc_transfer {E : Type} [Field E] [NumberField E] [Algebra E F] [IsGalois E F]
    {y : F} (inv : InvSq E y) {P Q : Ideal (𝓞 F)} (p : P.IsPrime) (q : Q.IsPrime)
    (eq : P.under (𝓞 E) = Q.under (𝓞 E)) (h : DiscAt P y) : DiscAt Q y := by
  classical
  let : Q.LiesOver (P.under (𝓞 E)) := ⟨eq⟩
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (P.under (𝓞 E)) P Q Gal(F/E)
  obtain ⟨a,b,v,hv,ne⟩ := h
  obtain ⟨c,hc⟩ := inv σ
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) σ
  have he : f (a^2-4*b) = (f a)^2-4*(f b) := by rw [map_sub,map_pow,map_mul,map_ofNat]
  refine ⟨f a,f b,σ v*c,?_,?_⟩
  · rw [← he,mul_pow,mul_assoc,← hc,← map_pow,← map_mul,hv]
    exact (algebraMap_galRestrict_apply (𝓞 E) σ _).symm
  rw [← he,← hσ]
  exact fun h => ne (Ideal.smul_mem_pointwise_smul_iff.mp (show σ • (a^2-4*b) ∈ σ • P from h))

end SawinTower

end
end

section
/-! Coordinates on the successive quotients of powers of a prime ideal. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def Parameter (Q : Ideal (𝓞 F)) (π : 𝓞 F) :=
  ∃ A : Ideal (𝓞 F), Ideal.span {π} = Q*A ∧ ¬ A ≤ Q

theorem Parameter.mem {π : 𝓞 F} (p : Parameter Q π) : π ∈ Q := by
  obtain ⟨A,h,-⟩ := p
  exact (Ideal.span_singleton_le_iff_mem _).mp (h.le.trans Ideal.mul_le_left)

theorem Parameter.power {π : 𝓞 F} (p : Parameter Q π) (pr : Q.IsPrime) (k : ℕ) :
    ∃ A : Ideal (𝓞 F), Ideal.span {π^k} = Q^k*A ∧ ¬ A ≤ Q := by
  obtain ⟨A,h,n⟩ := p
  refine ⟨A^k,by rw [← Ideal.span_singleton_pow,h,mul_pow],?_⟩
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (show ¬ (A:Set (𝓞 F)) ⊆ ↑Q from n)
  exact fun le => nx (pr.mem_of_pow_mem k (le (Ideal.pow_mem_pow hx k)))

theorem digit_exists {π : 𝓞 F} (p : Parameter Q π) (m : Q.IsMaximal) {k : ℕ}
    {x : 𝓞 F} (hx : x ∈ Q^k) :
    ∃ b : 𝓞 F, x-π^k*b ∈ Q^(k+1) := by
  obtain ⟨A,h,n⟩ := p.power m.isPrime k
  have sup : Q ⊔ A = ⊤ := by
    by_contra ne
    exact n (le_sup_right.trans (m.eq_of_le ne le_sup_left).ge)
  obtain ⟨q,hq,a,ha,e⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_iff_sup_eq.mpr sup)
  have d : π^k ∣ x*a := Ideal.mem_span_singleton.mp (by rw [h]; exact Ideal.mul_mem_mul hx ha)
  obtain ⟨b,hb⟩ := d
  refine ⟨b,?_⟩
  rw [← hb,show x-x*a = x*q by linear_combination -x*e,pow_succ]
  exact Ideal.mul_mem_mul hx hq

theorem digit_cancel {π : 𝓞 F} (p : Parameter Q π) (pr : Prime Q) {k : ℕ}
    {x : 𝓞 F} (hx : π^k*x ∈ Q^(k+1)) : x ∈ Q := by
  have q := Ideal.isPrime_of_prime pr
  obtain ⟨A,h,n⟩ := p.power q k
  have le := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_mul_span_singleton,h,mul_assoc,pow_succ] at le
  have d := Ideal.dvd_iff_le.mpr le
  obtain ⟨z,hz⟩ := d
  rw [mul_assoc] at hz
  have c : Q ∣ A * Ideal.span {x} := ⟨z,mul_left_cancel₀ (pow_ne_zero k pr.ne_zero) hz⟩
  exact (Ideal.span_singleton_le_iff_mem _).mp ((q.mul_le.mp (Ideal.dvd_iff_le.mp c)).resolve_left n)

theorem base_parameter {E : Type} [Field E] [NumberField E] [Algebra E F]
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) (pr : Prime Q) :
    ∃ t : 𝓞 E, Parameter Q (algebraMap (𝓞 E) (𝓞 F) t) := by
  let q := Q.under (𝓞 E)
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  have nq : q ≠ 0 := Ideal.under_ne_bot (𝓞 E) pr.ne_zero
  have pq := Ideal.prime_of_isPrime nq (inferInstance : q.IsPrime)
  obtain ⟨t,A,ht,na⟩ := local_generator nq (Ideal.isPrime_of_prime pq).ne_top
  let f := algebraMap (𝓞 E) (𝓞 F)
  obtain ⟨B,hb,nb⟩ := away_factor pr (show q.map f ≠ 0 from Ideal.map_ne_bot_of_ne_bot nq)
  have e : ordI Q (q.map f) = 1 := by rw [ordI_map_prime ur pr pq,if_pos rfl]
  rw [e,pow_one] at hb
  refine ⟨t,B*A.map f,?_,?_⟩
  · rw [← Set.image_singleton,← Ideal.map_span,ht,Ideal.map_mul,hb,mul_assoc]
  intro h
  exact na (Ideal.map_le_iff_le_comap.mp (((Ideal.isPrime_of_prime pr).mul_le.mp h).resolve_left nb))

end SawinTower

end
end

section
/-! At the odd steps 1 and 3, a square congruent to one automatically
vanishes one step further in the dyadic filtration. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {F : Type} [Field F] [NumberField F] {Q : Ideal (𝓞 F)}

def OddStep (Q : Ideal (𝓞 F)) (k : ℕ) :=
  (k = 1 ∧ (2:𝓞 F) ∈ Q) ∨ (k = 3 ∧ (2:𝓞 F) ∈ Q^2)

theorem sq_in_three (pr : Prime Q) {x : 𝓞 F} (hx : x^2 ∈ Q^3) : x ∈ Q^2 := by
  by_cases n : x = 0
  · simp [n]
  have s := (Ideal.span_singleton_le_iff_mem _).mpr hx
  rw [← Ideal.span_singleton_pow] at s
  have f := FiniteMultiplicity.of_prime_left pr (span_nz n)
  have g := FiniteMultiplicity.of_prime_left pr (pow_ne_zero 2 (span_nz n))
  have d := g.pow_dvd_iff_le_multiplicity.mp (Ideal.dvd_iff_le.mpr s)
  rw [← ordI_mult pr (pow_ne_zero 2 (span_nz n)),ordI_sq,ordI_mult pr (span_nz n)] at d
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    (f.pow_dvd_iff_le_multiplicity.mpr (by omega)))

set_option maxHeartbeats 600000 in
theorem sq_lift (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 F} (h : t^2-1 ∈ Q^k) : t^2-1 ∈ Q^(k+1) := by
  have h2 : (2:𝓞 F) ∈ Q := by
    rcases step with ⟨_,hs⟩|⟨_,hs⟩
    · exact hs
    exact Ideal.pow_le_self (by decide : 2 ≠ 0) hs
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have e : (t-1)^2 = (t^2-1)-2*(t-1) := by ring
  have mem : t-1 ∈ Q := (Ideal.isPrime_of_prime pr).mem_of_pow_mem 2 (by
    rw [e]
    exact Q.sub_mem (Ideal.pow_le_self nk h) (Ideal.mul_mem_right _ _ h2))
  have back : t^2-1 = (t-1)^2+2*(t-1) := by ring
  rcases step with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · rw [back]
    exact Ideal.add_mem _ (Ideal.pow_mem_pow mem 2) (by rw [show 1+1=2 by decide,sq]; exact Ideal.mul_mem_mul hs mem)
  have b : t-1 ∈ Q^2 := sq_in_three pr (by
    rw [e]
    exact Ideal.sub_mem _ h (by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul hs mem))
  rw [back,show 3+1=2+2 by decide,pow_add]
  exact Ideal.add_mem _ (by rw [sq (t-1)]; exact Ideal.mul_mem_mul b b) (Ideal.mul_mem_mul hs b)

theorem near_mul {I : Ideal (𝓞 F)} {u v : 𝓞 F} (hu : u-1 ∈ I) (hv : v-1 ∈ I) :
    u*v-1 ∈ I := by
  rw [show u*v-1 = u*(v-1)+(u-1) by ring]
  exact I.add_mem (I.mul_mem_left _ hv) hu

theorem near_unit (pr : Prime Q) {k : ℕ} (nk : k ≠ 0) {u : 𝓞 F} (hu : u-1 ∈ Q^k) : u ∉ Q := by
  intro h
  have one := Q.sub_mem h (Ideal.pow_le_self nk hu)
  rw [sub_sub_cancel] at one
  exact (Ideal.isPrime_of_prime pr).ne_top ((Ideal.eq_top_iff_one Q).mpr one)

theorem near_cancel (pr : Prime Q) {u x : 𝓞 F} (nu : u ∉ Q) {k : ℕ}
    (h : u*x ∈ Q^k) : x ∈ Q^k := by
  by_cases nx : x = 0
  · simp [nx]
  have n := span_nz (show u ≠ 0 from fun e => nu (by rw [e]; exact Q.zero_mem))
  have m := span_nz nx
  have a := (Ideal.span_singleton_le_iff_mem _).mpr h
  rw [← Ideal.span_singleton_mul_span_singleton] at a
  have b := (FiniteMultiplicity.of_prime_left pr (mul_ne_zero n m)).pow_dvd_iff_le_multiplicity.mp
    (Ideal.dvd_iff_le.mpr a)
  have z : ordI Q (Ideal.span {u}) = 0 := by
    apply Multiset.count_eq_zero.mpr
    exact fun h => nu ((Ideal.span_singleton_le_iff_mem _).mp
      (Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h)))
  rw [← ordI_mult pr (mul_ne_zero n m),ordI_mul _ n m,z,zero_add,ordI_mult pr m] at b
  exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp
    ((FiniteMultiplicity.of_prime_left pr m).pow_dvd_iff_le_multiplicity.mpr b))

end SawinTower

end
end

section
/-! Frobenius acts trivially on the first relevant digit of an invariant
square class. The parameter is chosen downstairs, so Frobenius fixes it. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem fixed_digit (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (σ : Gal(F/E)) (f : 𝓞 F ≃+* 𝓞 F) (hf : ∀ x, (f x:F) = σ (x:F))
    (stab : Q.map f = Q) {π : 𝓞 F} (p : Parameter Q π) (fix : f π = π)
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-π^k*b ∈ Q^(k+1)) : f b - b ∈ Q := by
  have act {x : 𝓞 F} {n : ℕ} (h : x ∈ Q^n) : f x ∈ Q^n := by
    have e := Ideal.mem_map_of_mem f h
    rwa [Ideal.map_pow,stab] at e
  have fm := act mem
  rw [map_sub,map_one] at fm
  obtain ⟨a,ha⟩ := inv σ
  obtain ⟨t,ht⟩ := int_of_square (f u * u) (x:=a*(u:F)) (by
    change _ = (f u:F) * (u:F)
    rw [hf,ha]; ring)
  have h := sq_lift pr step (t:=t) (by rw [ht]; exact near_mul fm mem)
  rw [ht] at h
  have g := sq_lift pr step (t:=u) (by rw [sq]; exact near_mul mem mem)
  have nk : k ≠ 0 := by rcases step with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have sub : f u - u ∈ Q^(k+1) := by
    apply near_cancel pr (near_unit pr nk mem)
    rw [show u*(f u-u) = (f u*u-1)-(u^2-1) by ring]
    exact Ideal.sub_mem _ h g
  have fb := act hb
  rw [map_sub,map_sub,map_one,map_mul,map_pow,fix] at fb
  apply digit_cancel p pr (k:=k)
  rw [show π^k*(f b-b) = (f u-u)-((f u-1-π^k*f b)-(u-1-π^k*b)) by ring]
  exact Ideal.sub_mem _ sub (Ideal.sub_mem _ fb hb)

theorem fixed_residue [IsGalois E F] (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    {t : 𝓞 E} (p : Parameter Q (algebraMap (𝓞 E) (𝓞 F) t))
    {u b : 𝓞 F} (inv : InvSq E (u:F)) (mem : u-1 ∈ Q^k)
    (hb : u-1-(algebraMap (𝓞 E) (𝓞 F) t)^k*b ∈ Q^(k+1)) :
    let z := Ideal.Quotient.mk Q b
    z ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = z := by
  classical
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let : Q.LiesOver P := ⟨rfl⟩
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Fintype.ofFinite (𝓞 F ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 E ⧸ P) (𝓞 F ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(F/E) P Q frob
  let f := MulSemiringAction.toRingAut Gal(F/E) (𝓞 F) τ.val
  have h := fixed_digit pr step τ.val f (fun x => algebraMap_galRestrict_apply (𝓞 E) τ.val x)
    (show Q.map f = Q from τ.property) p
    (Subtype.ext ((algebraMap_galRestrict_apply (𝓞 E) τ.val (algebraMap (𝓞 E) (𝓞 F) t)).trans (τ.val.commutes (t:E)))) inv mem hb
  have e : Ideal.Quotient.mk Q (τ • b) = Ideal.Quotient.mk Q b := Ideal.Quotient.eq.mpr h
  rw [← Ideal.Quotient.stabilizerHom_apply Q P Gal(F/E) τ b,hτ,
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply] at e
  change (Ideal.Quotient.mk Q b)^Nat.card (𝓞 E ⧸ P) = _
  rwa [Nat.card_eq_fintype_card]

end SawinTower

end
end

section
/-! Each odd digit takes at most as many values as the residue field
downstairs, independently of the residue degree upstairs. -/
noncomputable section
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem fixed_labels {K X : Type} [Field K] {n : ℕ} (hn : 1 < n)
    (z : X → K) (hz : ∀ i, (z i)^n = z i) :
    ∃ c : X → Fin n, ∀ i j, c i = c j → z i = z j := by
  classical
  let f : Polynomial K := Polynomial.X^n - Polynomial.X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  let S := f.roots.toFinset
  have size : Fintype.card S ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have mem (i : X) : z i ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr
    (by simp [Polynomial.IsRoot,f,hz]))
  exact ⟨fun i => e ⟨z i,mem i⟩,fun i j h => congrArg Subtype.val (e.injective h)⟩

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem digit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {k : ℕ} (step : OddStep Q k)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q^k) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E))),
      ∀ i j, c i = c j → u i * u j - 1 ∈ Q^(k+1) := by
  classical
  let : Q.IsMaximal := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let P := Q.under (𝓞 E)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  let := Fintype.ofFinite (𝓞 E ⧸ P)
  let := Ideal.Quotient.field Q
  obtain ⟨t,p⟩ := base_parameter ur pr
  let π := algebraMap (𝓞 E) (𝓞 F) t
  choose b hb using fun i => digit_exists p (inferInstance : Q.IsMaximal) (mem i)
  have large : 1 < Nat.card (𝓞 E ⧸ P) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨c,hc⟩ := fixed_labels large (fun i => Ideal.Quotient.mk Q (b i))
    (fun i => fixed_residue pr step p (inv i) (mem i) (hb i))
  refine ⟨c,fun i j e => ?_⟩
  have a := Ideal.Quotient.eq.mp (hc i j e)
  have m : π^k*(b i-b j) ∈ Q^(k+1) := by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem _) a
  have diff : u i-u j ∈ Q^(k+1) := by
    rw [show u i-u j = ((u i-1-π^k*b i)-(u j-1-π^k*b j))+π^k*(b i-b j) by ring]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (hb i) (hb j)) m
  have sqj := sq_lift pr step (t:=u j) (by rw [sq]; exact near_mul (mem j) (mem j))
  rw [show u i*u j-1 = (u i-u j)*u j+((u j)^2-1) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ diff) sqj

end SawinTower

end
end

section
/-! Normalize units by squares, first in the residue field and then at
the second digit in the ramified quadratic case. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  {Q : Ideal (𝓞 F)}

theorem square_surj {K : Type} [Field K] [Finite K] (two : (2:K) = 0) (x : K) :
    ∃ t : K, t^2 = x := by
  apply Finite.surjective_of_injective (f:=fun t : K => t^2) _ x
  intro a b h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  rw [e]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,two,zero_mul])

theorem residue_normalize (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) {u : 𝓞 F} (nu : u ∉ Q) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q := by
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by rw [← map_ofNat f 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr two
  have ne : f u ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp nu
  obtain ⟨t,ht⟩ := square_surj z (f u)⁻¹
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨a,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow,ht,map_one]
  exact inv_mul_cancel₀ ne

theorem adjust_second (pr : Prime Q) (two : (2:𝓞 F) ∈ Q^2)
    {u : 𝓞 F} (hu : u-1 ∈ Q^2) :
    ∃ a : 𝓞 F, a^2*u-1 ∈ Q^3 := by
  let m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  let := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  have z : (2:𝓞 F ⧸ Q) = 0 := by
    rw [← map_ofNat f 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) two)
  obtain ⟨π,A,hπ,nA⟩ := local_generator pr.ne_zero m.ne_top
  have p : Parameter Q π := ⟨A,hπ,nA⟩
  obtain ⟨b,hb⟩ := digit_exists p m hu
  obtain ⟨t,ht⟩ := square_surj z (-f b)
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective t
  have cc : c^2+b ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_add,map_pow,ht]; exact neg_add_cancel _)
  let w := π*c
  have mw : w ∈ Q := Ideal.mul_mem_right _ _ p.mem
  have cross : 2*w ∈ Q^3 := by rw [show 3=2+1 by decide,pow_succ]; exact Ideal.mul_mem_mul two mw
  have sum : w^2+(u-1) ∈ Q^3 := by
    rw [show w^2+(u-1) = π^2*(c^2+b)+(u-1-π^2*b) by unfold w; ring]
    apply Ideal.add_mem _ _ hb
    rw [pow_succ Q 2]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p.mem 2) cc
  have prod : w^2*(u-1) ∈ Q^3 := by
    rw [show 3=2+1 by decide,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow mw 2) (Ideal.pow_le_self (by decide : 2 ≠ 0) hu)
  refine ⟨1+w,?_⟩
  rw [show (1+w)^2*u-1 = (2*w)*u+(w^2+(u-1))+w^2*(u-1) by ring]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ cross) sum) prod

end SawinTower

end
end

section
/-! One or two residue digits at the chosen prime, depending on the
absolute ramification index. Multiply by a common reference in each fiber. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F] {Q : Ideal (𝓞 F)}

theorem unit_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (two : (2:𝓞 F) ∈ Q^e)
    (u : X → 𝓞 F) (inv : ∀ i, InvSq E (u i:F)) (mem : ∀ i, u i-1 ∈ Q) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → ∃ a : 𝓞 F, a^2*(u i*u j)-1 ∈ Q^(2*e) := by
  classical
  have step : OddStep Q 1 := Or.inl ⟨rfl,Ideal.pow_le_self (by omega : e ≠ 0) two⟩
  obtain ⟨c,hc⟩ := digit_code ur pr step u inv (fun i => by rw [pow_one]; exact mem i)
  rcases he with rfl|rfl
  · rw [pow_one]
    refine ⟨c,fun i j h => ⟨1,?_⟩⟩
    rw [one_pow,one_mul]; exact hc i j h
  obtain ⟨r,hr,same⟩ := ref_choice c
  choose a ha using fun i => adjust_second pr two (hc _ _ (hr i))
  let w := fun i => a i ^ 2 * (u i*u (r i))
  have nw (i : X) : w i ∉ Q := near_unit pr (by decide : 3 ≠ 0) (ha i)
  have na (i : X) : (a i:F) ≠ 0 := by
    intro h
    have eq : a i = 0 := Subtype.ext h
    apply nw i
    simp [w,eq]
  have iw (i : X) : InvSq E (w i:F) := inv_scale ((inv i).mul (inv (r i))) (na i)
  obtain ⟨d,hd⟩ := digit_code ur pr (k:=3) (Or.inr ⟨rfl,two⟩) w iw ha
  let n := Nat.card (𝓞 E ⧸ Q.under (𝓞 E))
  have card : Fintype.card (Fin n × Fin n) = n^2 := by simp [sq]
  let l := Fintype.equivFinOfCardEq card
  refine ⟨fun i => l (c i,d i),fun i j h => ?_⟩
  have eq : (c i,d i) = (c j,d j) := l.injective h
  have er := same i j (congrArg Prod.fst eq)
  have m := hd i j (congrArg Prod.snd eq)
  unfold w at m
  rw [er] at m
  refine ⟨a i*a j*u (r j),?_⟩
  rw [show (a i*a j*u (r j))^2*(u i*u j) =
    a i^2*(u i*u (r j))*(a j^2*(u j*u (r j))) by ring]
  exact m

theorem normalize_unit {x : 𝓞 F} (nx : x ≠ 0) (h : EvenIdeal x)
    (m : Q.IsMaximal) (two : (2:𝓞 F) ∈ Q) :
    ∃ (u : 𝓞 F) (v : F), u-1 ∈ Q ∧ v^2 * (x:F) = (u:F) := by
  obtain ⟨z,w,nz,hw⟩ := local_unit nx h Q m.isPrime
  obtain ⟨a,ha⟩ := residue_normalize m two nz
  exact ⟨a^2*z,(a:F)*w,ha,by rw [mul_pow,mul_assoc,hw]; rfl⟩

theorem place_code {X : Type} (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (pr : Prime Q) {e : ℕ} (he : e = 1 ∨ e = 2) (val : ordI Q (Ideal.span {(2:𝓞 F)}) = e)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) ^ e),
      ∀ i j, c i = c j → DiscAt Q ((y i:F)*(y j:F)) := by
  have two : (2:𝓞 F) ∈ Q^e := by
    rw [← val,ordI_mult pr (span_nz (by norm_num : (2:𝓞 F) ≠ 0))]
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _))
  have m := (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
  choose u v mem hv using fun i => normalize_unit (ny i) (ev i) m (Ideal.pow_le_self (by omega : e ≠ 0) two)
  have iv (i : X) : InvSq E (u i:F) := by
    rw [← hv]
    apply inv_scale (inv i)
    intro h
    have eq : u i = 0 := Subtype.ext (show (u i:F) = 0 by rw [← hv,h]; simp)
    exact near_unit pr (by decide : 1 ≠ 0) (by rw [pow_one]; exact mem i : u i-1 ∈ Q^1)
      (eq.symm ▸ Q.zero_mem)
  obtain ⟨c,hc⟩ := unit_code ur pr he two u iv mem
  refine ⟨c,fun i j h => ?_⟩
  obtain ⟨a,ha⟩ := hc _ _ h
  refine clear_congr pr val 1 (a^2*(u i*u j)) ((a:F)*(v i*v j))
    (near_unit pr (by omega : 2*e ≠ 0) ha) ?_ ?_
  · rw [mul_pow,mul_pow,mul_assoc,mul_mul_mul_comm (v i^2) (v j^2),hv,hv]; rfl
  rw [one_pow,← neg_sub]
  exact (Q^(2*e)).neg_mem ha

end SawinTower

end
end

section
/-! Combine the places above two. The sum of the residue degrees
weighted by the ramification indices equals the absolute degree. -/
noncomputable section
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

abbrev twoZ : Ideal ℤ := Ideal.span {(2:ℤ)}

theorem two_max : twoZ.IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2:ℤ))).isMaximal (by simp [twoZ])

theorem two_over {Q : Ideal (𝓞 F)} (pr : Q.IsPrime) (two : (2:𝓞 F) ∈ Q) : Q.LiesOver twoZ := by
  apply (Ideal.liesOver_iff _ _).mpr
  apply two_max.eq_of_le (Ideal.IsPrime.under ℤ Q).ne_top
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  change algebraMap ℤ (𝓞 F) 2 ∈ Q
  simpa using two

theorem two_ord (Q : Ideal (𝓞 F)) [Q.LiesOver twoZ] :
    ordI Q (Ideal.span {(2:𝓞 F)}) = Q.ramificationIdx ℤ := by
  have h : twoZ.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(2:𝓞 F)} := by
    rw [twoZ,Ideal.map_span,Set.image_singleton,map_ofNat]
  have n : twoZ.map (algebraMap ℤ (𝓞 F)) ≠ ⊥ := by rw [h]; simp
  rw [← h,Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count twoZ Q n]
  rfl

abbrev Dyad (E : Type) [Field E] [NumberField E] := ↥(twoZ.primesOver (𝓞 E))

def weight (P : Dyad E) := P.val.ramificationIdx ℤ * P.val.inertiaDeg ℤ

theorem dyad_sum (E : Type) [Field E] [NumberField E] [Fintype (Dyad E)] :
    ∑ P : Dyad E, weight P = finrank ℚ E := by
  let : twoZ.IsPrime := two_max.isPrime
  exact (Ideal.sum_ramification_inertia_eq_finrank twoZ (𝓞 E)).trans (RingOfIntegers.rank E)

theorem dyad_small (base : finrank ℚ E ≤ 2) (P : Dyad E) :
    P.val.ramificationIdx ℤ = 1 ∨ P.val.ramificationIdx ℤ = 2 := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  have h : weight P ≤ ∑ p : Dyad E, weight p :=
    Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ P)
  rw [dyad_sum] at h
  have a := Ideal.ramificationIdx_pos ℤ P.val
  have b := Ideal.inertiaDeg_pos P.val ℤ
  have le := (Nat.le_mul_of_pos_right (P.val.ramificationIdx ℤ) b).trans h
  omega

theorem dyad_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i))
    (P : Dyad E) :
    ∃ c : X → Fin (2^weight P), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q.under (𝓞 E) = P.val → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  obtain ⟨R⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) P.val
  let : R.val.LiesOver twoZ := Ideal.LiesOver.trans R.val P.val _
  have nr : R.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p:=twoZ) (by simp [twoZ]) R.val
  have pr := Ideal.prime_of_isPrime nr (inferInstance : R.val.IsPrime)
  have val := two_ord R.val
  rw [Ideal.ramificationIdx_tower (R:=ℤ) P.val R.val,local_index_one ur R.val,mul_one] at val
  have e : R.val.under (𝓞 E) = P.val := (Ideal.over_def R.val P.val).symm
  have np := Ideal.ne_bot_of_mem_primesOver (show twoZ ≠ ⊥ by simp [twoZ]) P.property
  let : P.val.IsMaximal := (inferInstance : P.val.IsPrime).isMaximal np
  have card : Nat.card (𝓞 E ⧸ R.val.under (𝓞 E)) ^ P.val.ramificationIdx ℤ = 2^weight P := by
    rw [e,residue_card Nat.prime_two,← pow_mul,Nat.mul_comm]
    rfl
  obtain ⟨c,hc⟩ := place_code ur pr (dyad_small base P) val y ny inv ev
  refine ⟨fun i => Fin.cast card (c i),fun i j h Q q eq => ?_⟩
  exact disc_transfer ((inv i).mul (inv j)) (Ideal.isPrime_of_prime pr) q (e.trans eq.symm)
    (hc i j (Fin.ext (congrArg (Fin.val (n:=2^weight P)) h)))

theorem finite_code {X : Type} (base : finrank ℚ E ≤ 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (y : X → 𝓞 F) (ny : ∀ i, y i ≠ 0) (inv : ∀ i, InvSq E (y i:F)) (ev : ∀ i, EvenIdeal (y i)) :
    ∃ c : X → Fin (2^finrank ℚ E), ∀ i j, c i = c j →
      ∀ Q : Ideal (𝓞 F), Q.IsMaximal → DiscAt Q ((y i:F)*(y j:F)) := by
  classical
  let : Fintype (Dyad E) := (Algebra.QuasiFinite.finite_primesOver twoZ).fintype
  choose c hc using dyad_code base ur y ny inv ev
  let D := (P : Dyad E) → Fin (2^weight P)
  have size : Fintype.card D = 2^finrank ℚ E := by
    unfold D
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum,dyad_sum]
  let l := Fintype.equivFinOfCardEq size
  refine ⟨fun i => l (fun P => c P i),fun i j h Q m => ?_⟩
  by_cases two : (2:𝓞 F) ∈ Q
  · let : Q.LiesOver twoZ := two_over m.isPrime two
    let P := Q.under (𝓞 E)
    let : P.LiesOver twoZ := Ideal.LiesOver.tower_bot Q P _
    let p : Dyad E := ⟨P,inferInstance,inferInstance⟩
    exact hc p i j (congrFun (l.injective h) p) Q m.isPrime rfl
  have ev' : EvenIdeal (y i * y j) := by
    intro P pr
    rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz (ny i)) (span_nz (ny j))]
    have a := ev i P pr
    have b := ev j P pr
    omega
  exact odd_disc (mul_ne_zero (ny i) (ny j)) ev' Q m.isPrime two

theorem even_code_proved : EvenCode := by
  classical
  intro E F _ _ _ _ _ _ _ _ base _ ur X _ y ny inv ev
  obtain ⟨a,ha⟩ := sign_code y inv
  obtain ⟨b,hb⟩ := finite_code base ur y ny inv ev
  let n := 2^finrank ℚ E
  have size : Fintype.card (Fin n × Fin n) = 2^(finrank ℚ E + finrank ℚ E) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
  let l := Fintype.equivFinOfCardEq size
  exact ⟨fun i => l (a i,b i),fun i j h =>
    ⟨ha i j (congrArg Prod.fst (l.injective h)),hb i j (congrArg Prod.snd (l.injective h))⟩⟩

theorem defect_proved : DefectCount := defect_of_even even_code_proved

end SawinTower

end
end

section
/-! The remaining input is splitting of sign-valued 2-cocycles. -/
namespace SawinTower

theorem from_sign_splitting (split : SignSplitting) :
    Erdos90.SawinExplicitStatement :=
  from_arithmetic split defect_proved

end SawinTower
end

section
/-! Descent of multiplicative factor sets across an index two subgroup.
No normalization of the original cochains is assumed. -/
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]

theorem tag_mul (x y : M) : Additive.ofMul (x*y) = Additive.ofMul x + Additive.ofMul y := rfl
theorem tag_div (x y : M) : Additive.ofMul (x/y) = Additive.ofMul x - Additive.ofMul y := rfl

def Cycle (C : G → G → M) :=
  ∀ g h k, C g h * C (g*h) k = g • C h k * C g (h*k)

def delta (b : G → M) (g h : G) := b g * (g • b h) / b (g*h)

def changeBy (C : G → G → M) (b : G → M) (g h : G) :=
  C g h / delta b g h

theorem act_div (g : G) (x y : M) : g • (x/y) = g • x / g • y := by
  rw [div_eq_mul_inv,smul_mul',smul_inv',div_eq_mul_inv]

theorem delta_cycle (b : G → M) : Cycle (delta b) := by
  intro g h k
  simp only [delta,act_div,smul_mul',mul_smul,mul_assoc]
  apply Additive.ofMul.injective
  simp only [tag_mul,tag_div]
  abel

theorem change_cycle {C : G → G → M} (h : Cycle C) (b : G → M) : Cycle (changeBy C b) := by
  intro x y z
  unfold changeBy
  rw [act_div,div_mul_div_comm,div_mul_div_comm,h,delta_cycle]

theorem change_mul (C : G → G → M) (a b : G → M) :
    changeBy C (a*b) = changeBy (changeBy C a) b := by
  funext x y
  simp only [changeBy,delta,Pi.mul_apply,smul_mul']
  apply Additive.ofMul.injective
  simp only [tag_mul,tag_div]
  abel

theorem cycle_one {C : G → G → M} (h : Cycle C) (g : G) :
    C 1 g = C 1 1 ∧ C g 1 = g • C 1 1 := by
  have a := h 1 1 g
  rw [one_mul,one_mul,one_smul] at a
  have b := h g 1 1
  rw [mul_one,one_mul] at b
  exact ⟨(mul_right_cancel a).symm,mul_right_cancel b⟩

theorem right_extend (π : G →* B) (sur : Function.Surjective π)
    {C : G → G → M} (h : Cycle C) (a : G → M)
    (ha : ∀ x y, π x = 1 → π y = 1 → C x y = delta a x y) :
    ∃ b : G → M, ∀ g k, π k = 1 → changeBy C b g k = 1 := by
  classical
  let s := Function.surjInv sur
  have hs (x : B) : π (s x) = x := Function.surjInv_eq sur x
  let r (g : G) := s (π g)
  let t (g : G) := (r g)⁻¹*g
  have ht (g : G) : π (t g) = 1 := by unfold t r; rw [map_mul,map_inv,hs,inv_mul_cancel]
  let b (g : G) := a (r g) * (r g • a (t g)) / C (r g) (t g)
  have bk (k : G) (hk : π k = 1) : b k = a k := by
    have hr : π (r k) = 1 := (hs _).trans hk
    unfold b
    rw [ha _ _ hr (ht k),delta,show r k * t k = k from mul_inv_cancel_left _ _]
    apply Additive.ofMul.injective
    simp only [tag_mul,tag_div]
    abel
  refine ⟨b,fun g k hk => div_eq_one.mpr ?_⟩
  have hr : r (g*k) = r g := by unfold r; rw [map_mul,hk,mul_one]
  have st : t (g*k) = t g*k := by unfold t; rw [hr,mul_assoc]
  have e : r g * t g = g := mul_inv_cancel_left _ _
  have z := h (r g) (t g) k
  rw [e,ha _ _ (ht g) hk,delta,act_div,smul_mul',← mul_smul,e] at z
  rw [delta,bk k hk]
  unfold b
  rw [hr,st]
  apply Additive.ofMul.injective
  have hz := congrArg Additive.ofMul z
  simp only [tag_mul,tag_div] at hz ⊢
  rw [show Additive.ofMul (C g k) = _ from eq_sub_of_add_eq' hz]
  abel

end SawinTower.Factor
end

section
/-! Kill both mixed terms by Hilbert 90, then descend the remaining
factor set to the quotient. -/
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]
  {π : G →* B} {C : G → G → M}

def RightTrivial (π : G →* B) (C : G → G → M) := ∀ g k, π k = 1 → C g k = 1
def LeftTrivial (π : G →* B) (C : G → G → M) := ∀ k g, π k = 1 → C k g = 1

theorem right_const (h : Cycle C) (r : RightTrivial π C) (g : G) {x y : G}
    (eq : π x = π y) : C g x = C g y := by
  have n : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have e := h g x (x⁻¹*y)
  rwa [r _ _ n,r _ _ n,smul_one,mul_one,one_mul,mul_inv_cancel_left] at e

theorem mixed (h : Cycle C) (r : RightTrivial π C) (g : G) :
    groupCohomology.IsMulCocycle₁ (fun x : π.ker => C x.val g) := by
  intro x y
  have e := h x.val y.val g
  rw [r _ _ y.property,one_mul,right_const h r x.val
    (show π (y.val*g) = π g by rw [map_mul,show π y.val = 1 from y.property,one_mul])] at e
  exact e

def HilbertKernel (π : G →* B) (M : Type) [CommGroup M] [MulDistribMulAction G M] :=
  ∀ f : π.ker → M, groupCohomology.IsMulCocycle₁ f → groupCohomology.IsMulCoboundary₁ f

theorem both_sides (sur : Function.Surjective π) (hil : HilbertKernel π M)
    (h : Cycle C) (r : RightTrivial π C) :
    ∃ b : G → M, RightTrivial π (changeBy C b) ∧ LeftTrivial π (changeBy C b) := by
  classical
  let s := Function.surjInv sur
  have hs (x : B) : π (s x) = x := Function.surjInv_eq sur x
  choose a ha using fun x : B => hil _ (mixed h r (s x))
  let b (g : G) := a (π g) / a 1
  have bk (k : G) (hk : π k = 1) : b k = 1 := by unfold b; rw [hk,div_self']
  refine ⟨b,fun g k hk => ?_,fun k g hk => ?_⟩
  · rw [changeBy,r _ _ hk,delta,bk k hk,smul_one,mul_one,
      show b (g*k) = b g by unfold b; rw [map_mul,hk,mul_one],div_self',div_self']
  have e (x : B) : k • a x / a x = C k (s x) := ha x ⟨k,hk⟩
  have f := e 1
  rw [r _ _ (hs 1),div_eq_one] at f
  rw [changeBy,div_eq_one,delta,bk k hk,one_mul,
    show b (k*g) = b g by unfold b; rw [map_mul,hk,one_mul]]
  unfold b
  rw [act_div,f,div_div_div_cancel_right,e,right_const h r k (hs (π g))]

theorem descended (sur : Function.Surjective π) (hil : HilbertKernel π M)
    (h : Cycle C) (a : G → M) (ha : ∀ x y, π x = 1 → π y = 1 → C x y = delta a x y) :
    ∃ b : G → M, RightTrivial π (changeBy C b) ∧ LeftTrivial π (changeBy C b) := by
  obtain ⟨u,hu⟩ := right_extend π sur h a ha
  obtain ⟨v,hv⟩ := both_sides sur hil (change_cycle h u) hu
  exact ⟨u*v,by rw [change_mul]; exact hv⟩

theorem left_const (h : Cycle C) (r : RightTrivial π C) (l : LeftTrivial π C)
    {x y : G} (eq : π x = π y) (g : G) : C x g = C y g := by
  have n : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
  have e := h x (x⁻¹*y) g
  rw [r _ _ n,l _ _ n,smul_one,one_mul,one_mul,mul_inv_cancel_left,right_const h r x
    (show π (x⁻¹*y*g) = π g by rw [map_mul,n,one_mul])] at e
  exact e.symm

end SawinTower.Factor
end

section
/-! A normalized factor set on a quotient of order two has one parameter.
It is invariant, and a norm expression for it provides the primitive. -/
namespace SawinTower.Factor
variable {G M B : Type} [Group G] [CommGroup M] [MulDistribMulAction G M] [Group B]
  {π : G →* B} {C : G → G → M}

theorem two_same (card : Nat.card B = 2) {x y : B} (hx : x ≠ 1) (hy : y ≠ 1) : x = y :=
  ((Nat.card_eq_two_iff' 1).mp card).unique hx hy

theorem two_prod (card : Nat.card B = 2) {x y : B} (hx : x ≠ 1) (hy : y ≠ 1) : x*y = 1 := by
  rw [two_same card hx hy,← sq,← card]
  exact pow_card_eq_one'

theorem parameter (card : Nat.card B = 2) (sur : Function.Surjective π)
    (h : Cycle C) (r : RightTrivial π C) (l : LeftTrivial π C) :
    ∃ d : M, (∀ g : G, g • d = d) ∧ ∀ x y, π x ≠ 1 → π y ≠ 1 → C x y = d := by
  obtain ⟨s,ns,-⟩ := (Nat.card_eq_two_iff' 1).mp card
  obtain ⟨t,rfl⟩ := sur s
  have eq (x y : G) (nx : π x ≠ 1) (ny : π y ≠ 1) : C x y = C t t :=
    (left_const h r l (two_same card nx ns) y).trans (right_const h r _ (two_same card ny ns))
  refine ⟨C t t,fun g => ?_,eq⟩
  have e := h g t t
  rw [r g (t*t) (by rw [map_mul,two_prod card ns ns]),mul_one] at e
  rw [← e]
  by_cases a : π g = 1
  · rw [l _ _ a,one_mul,eq _ _ (by rw [map_mul,a,one_mul]; exact ns) ns]
  rw [eq _ _ a ns,l (g*t) t (by rw [map_mul,two_prod card a ns]),mul_one]

theorem norm_split (card : Nat.card B = 2) (r : RightTrivial π C) (l : LeftTrivial π C)
    {d : M} (hd : ∀ x y, π x ≠ 1 → π y ≠ 1 → C x y = d) (u : M)
    (fixed : ∀ g, π g = 1 → g • u = u) (norm : ∀ g, π g ≠ 1 → u * g • u = d) :
    ∃ b : G → M, ∀ x y, C x y = delta b x y := by
  classical
  refine ⟨fun g => if π g = 1 then 1 else u,fun x y => ?_⟩
  unfold delta
  by_cases hy : π y = 1
  · simp [r _ _ hy,hy,map_mul]
  by_cases hx : π x = 1
  · simp [l _ _ hx,hx,hy,map_mul,fixed _ hx]
  simp [hd x y hx hy,hx,hy,map_mul,two_prod card hx hy,norm _ hx]

theorem stitch (b a : G → M) (e : ∀ x y, changeBy C b x y = delta a x y) :
    ∀ x y, C x y = delta (b*a) x y := by
  intro x y
  apply div_eq_one.mp
  change changeBy C (b*a) x y = 1
  rw [change_mul,changeBy,e,div_self']

end SawinTower.Factor
end

section
/-! Hilbert 90 on the actual kernel of a restriction homomorphism. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

abbrev res (E F L : Type) [Field E] [Field F] [Field L]
    [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L] [IsGalois E F] :=
  AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)

def intoKer (E : Type) [Field E] [NumberField E] [Algebra E F] [Algebra E L] [IsScalarTower E F L]
    [IsGalois E F] [IsGalois E L] (x : Gal(L/F)) : (res E F L).ker :=
  ⟨x.restrictScalars E,(restrict_iff (F:=F) _).mpr (fun t => x.commutes t)⟩

theorem intoKer_surj : Function.Surjective (intoKer E (F:=F) (L:=L)) := by
  intro x
  let y : Gal(L/F) := { x.val.toRingEquiv with commutes' := (restrict_iff (F:=F) x.val).mp x.property }
  exact ⟨y,rfl⟩

theorem kernel90 : HilbertKernel (res E F L) Lˣ := by
  intro f hf
  let g : Gal(L/F) → Lˣ := fun x => f (intoKer E x)
  have hg : groupCohomology.IsMulCocycle₁ g := fun x y => hf (intoKer E x) (intoKer E y)
  obtain ⟨a,ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units g hg
  refine ⟨a,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := intoKer_surj x
  exact ha y

theorem kill_kernel {C : Gal(L/E) → Gal(L/E) → Lˣ} (h : Cycle C)
    (a : Gal(L/F) → Lˣ) (ha : ∀ x y : Gal(L/F), C (x.restrictScalars E) (y.restrictScalars E) = delta a x y) :
    ∃ b : Gal(L/E) → Lˣ, RightTrivial (res E F L) (changeBy C b) ∧
      LeftTrivial (res E F L) (changeBy C b) := by
  classical
  let f (x : Gal(L/E)) : Lˣ := if hx : res E F L x = 1 then
    a { x.toRingEquiv with commutes' := (restrict_iff (F:=F) x).mp hx } else 1
  have fe (x : Gal(L/F)) : f (x.restrictScalars E) = a x := by
    unfold f
    rw [dif_pos (show res E F L (x.restrictScalars E) = 1 from (intoKer E x).property)]
    rfl
  apply descended (AlgEquiv.restrictNormalHom_surjective L) kernel90 h f
  intro x y hx hy
  obtain ⟨u,hu⟩ := intoKer_surj (⟨x,hx⟩ : (res E F L).ker)
  obtain ⟨v,hv⟩ := intoKer_surj (⟨y,hy⟩ : (res E F L).ker)
  have xu : x = u.restrictScalars E := (congrArg Subtype.val hu).symm
  have yv : y = v.restrictScalars E := (congrArg Subtype.val hv).symm
  rw [xu,yv,ha,delta,delta,fe,fe,show u.restrictScalars E * v.restrictScalars E =
    (u*v).restrictScalars E from rfl,fe]
  rfl

end SawinTower.Factor

end
end

section
/-! An index-two induction on unramified totally real extensions.
All that remains in an induction step is a quadratic norm equation. -/
namespace SawinTower.Factor
open NumberField Module SawinGS
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_above (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  exact top_unique (h.ge.trans Ideal.mul_le_left)

def NormStep : Prop :=
  ∀ (E F L : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsTotallyReal L]
    [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
    [IsGalois E F] [IsGalois E L] [IsGalois F L],
    finrank E F = 2 → differentIdeal (𝓞 E) (𝓞 L) = ⊤ →
    ∀ (C : Gal(L/E) → Gal(L/E) → Lˣ), (∀ x y, C x y ^ 2 = 1) →
    ∀ (b : Gal(L/E) → Lˣ) (d : Lˣ), (∀ g : Gal(L/E), g • d = d) →
    (∀ x y, res E F L y = 1 → changeBy C b x y = 1) →
    (∀ x y, res E F L x ≠ 1 → res E F L y ≠ 1 → changeBy C b x y = d) →
    ∃ u : Lˣ, (∀ g, res E F L g = 1 → g • u = u) ∧
      ∀ g, res E F L g ≠ 1 → u * g • u = d

def Splits (E L : Type) [Field E] [Field L] [Algebra E L] :=
  ∀ C : Gal(L/E) → Gal(L/E) → Lˣ, Cycle C → (∀ x y, C x y ^ 2 = 1) →
    ∃ b : Gal(L/E) → Lˣ, ∀ x y, C x y = delta b x y

theorem induction_step [IsTotallyReal E] [IsTotallyReal F] [IsTotallyReal L]
    [IsGalois E F] [IsGalois E L] [IsGalois F L] (norm : NormStep)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 L) = ⊤) (ih : Splits F L) :
    Splits E L := by
  intro C h s
  let f := AlgEquiv.restrictScalarsHom E (S:=F) (A:=L)
  let D (x y : Gal(L/F)) := C (f x) (f y)
  have hd : Cycle D := by
    intro x y z
    unfold D
    rw [map_mul,map_mul]
    exact h _ _ _
  obtain ⟨a,ha⟩ := ih D hd (fun x y => s _ _)
  obtain ⟨b,r,l⟩ := kill_kernel (F:=F) h a ha
  have size : Nat.card Gal(F/E) = 2 := (IsGalois.card_aut_eq_finrank E F).trans deg
  obtain ⟨d,fix,eq⟩ := parameter size (AlgEquiv.restrictNormalHom_surjective L) (change_cycle h b) r l
  obtain ⟨u,hu,nu⟩ := norm E F L deg ur C s b d fix r eq
  obtain ⟨v,hv⟩ := norm_split size r l eq u hu nu
  exact ⟨b*v,stitch b v hv⟩

theorem by_degree (norm : NormStep) (n : ℕ) :
    ∀ (E L : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field L] [NumberField L] [IsTotallyReal L] [Algebra E L] [IsGalois E L],
    Nat.card Gal(L/E) = 2^n → differentIdeal (𝓞 E) (𝓞 L) = ⊤ → Splits E L := by
  induction n with
  | zero =>
    intro E L _ _ _ _ _ _ _ _ size _ C h _
    rw [pow_zero] at size
    have sub := (Nat.card_eq_one_iff_unique.mp size).1
    refine ⟨fun _ => C 1 1,fun x y => ?_⟩
    rw [Subsingleton.elim x 1, Subsingleton.elim y 1,delta,one_smul,mul_div_cancel_right]
  | succ n ih =>
    intro E L _ _ _ _ _ _ _ _ size ur
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G:=Gal(L/E)) 2 (n:=n)
      (by rw [size,pow_succ]; exact dvd_mul_right _ _)
    have idx : H.index = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
      rw [H.index_mul_card,hH,size,pow_succ']
    let : H.Normal := Subgroup.normal_of_index_eq_two idx
    let J := IntermediateField.fixedField H
    let : NumberField J := NumberField.of_module_finite E J
    let : IsTotallyReal J := IsTotallyReal.of_algebra J L
    let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
    let : IsGalois J L := IsGalois.tower_top_of_isGalois E J L
    have rank : finrank J L = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have deg : finrank E J = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank J L from finrank_pos)
      rw [Module.finrank_mul_finrank,← IsGalois.card_aut_eq_finrank,rank,← idx,H.index_mul_card]
    exact induction_step norm deg ur (ih J L (by rw [IsGalois.card_aut_eq_finrank,rank,hH])
      (unramified_above ur))

end SawinTower.Factor
end

section
/-! Convert a sign cocycle into a multiplicative factor set and apply
the unramified index-two induction. -/
namespace SawinTower.Factor
open NumberField Module SawinGS
open scoped NumberField

theorem sign_of_norm (norm : NormStep) : SignSplitting := by
  intro E F _ _ _ _ _ _ _ _ _ pg ur c hc
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp pg
  let s (x : K) : Fˣ := ⟨paritySign F x,paritySign F x,by rw [← sq,sign_square],by rw [← sq,sign_square]⟩
  let C (x y : Gal(F/E)) := s (c (x,y))
  have h : Cycle C := by
    intro x y z
    apply Units.ext
    change paritySign F (c (x,y)) * paritySign F (c (x*y,z)) =
      x (paritySign F (c (y,z))) * paritySign F (c (x,y*z))
    have e := (show ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0 from hc) x y z
    have char : ∀ a : K, a+a = 0 := by decide
    rw [show x (paritySign F (c (y,z))) = _ from sign_map x.toRingEquiv.toRingHom _,
      ← sign_sub,← sign_sub]
    congr 1
    linear_combination -e + char (c (x,y*z)) - char (c (x*y,z))
  have sqc (x y : Gal(F/E)) : C x y ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact sign_square _
  obtain ⟨b,hb⟩ := by_degree norm n E F hn ur C h sqc
  refine ⟨b,fun x y => ?_⟩
  exact congrArg Units.val (div_eq_iff_eq_mul.mp (hb x y).symm)

theorem from_norm_step (norm : NormStep) :
    Erdos90.SawinExplicitStatement :=
  from_sign_splitting (sign_of_norm norm)

end SawinTower.Factor
end

section
/-! Additive orders of field elements from numerator and denominator.
Use the same ideal multiplicities as in the square-class argument. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module
open scoped NumberField Pointwise
variable {F : Type} [Field F] [NumberField F]

theorem as_frac (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ (a:F) = x*(b:F) := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have n := nonZeroDivisors.ne_zero hb
  exact ⟨a,b,n,(div_eq_iff (show (b:F) ≠ 0 from fun h => n (Subtype.ext h))).mp e⟩

def num (x : F) := (as_frac x).choose
def den (x : F) := (as_frac x).choose_spec.choose

def orderAt (Q : Ideal (𝓞 F)) (x : F) : ℤ :=
  (ordI Q (Ideal.span {num x}) : ℤ) - ordI Q (Ideal.span {den x})

theorem den_ne (x : F) : den x ≠ 0 := (as_frac x).choose_spec.choose_spec.1
theorem num_eq (x : F) : (num x:F) = x*(den x:F) := (as_frac x).choose_spec.choose_spec.2
theorem num_ne {x : F} (n : x ≠ 0) : num x ≠ 0 := by
  intro h
  have e := num_eq x
  rw [h] at e
  exact mul_ne_zero n (fun h => den_ne x (Subtype.ext h)) e.symm

theorem ord_mul_elem (Q : Ideal (𝓞 F)) {a b : 𝓞 F} (na : a ≠ 0) (nb : b ≠ 0) :
    ordI Q (Ideal.span {a*b}) = ordI Q (Ideal.span {a}) + ordI Q (Ideal.span {b}) := by
  rw [← Ideal.span_singleton_mul_span_singleton,ordI_mul _ (span_nz na) (span_nz nb)]

theorem order_frac (Q : Ideal (𝓞 F)) {x : F} (nx : x ≠ 0) {a b : 𝓞 F} (nb : b ≠ 0)
    (e : (a:F) = x*(b:F)) :
    orderAt Q x = (ordI Q (Ideal.span {a}) : ℤ) - ordI Q (Ideal.span {b}) := by
  have na : a ≠ 0 := by
    intro h
    rw [h] at e
    exact mul_ne_zero nx (fun q => nb (Subtype.ext q)) e.symm
  have eq : num x * b = a * den x := by
    apply Subtype.ext
    change (num x:F)*(b:F) = (a:F)*(den x:F)
    rw [e,num_eq]; ring
  have c := congrArg (fun z => ordI Q (Ideal.span {z})) eq
  rw [ord_mul_elem Q (num_ne nx) nb,ord_mul_elem Q na (den_ne x)] at c
  unfold orderAt
  omega

theorem order_mul (Q : Ideal (𝓞 F)) {x y : F} (nx : x ≠ 0) (ny : y ≠ 0) :
    orderAt Q (x*y) = orderAt Q x + orderAt Q y := by
  have h : ((num x*num y:𝓞 F):F) = x*y*((den x*den y:𝓞 F):F) := by
    change (num x:F)*(num y:F) = x*y*((den x:F)*(den y:F))
    rw [num_eq,num_eq]; ring
  rw [order_frac Q (mul_ne_zero nx ny) (mul_ne_zero (den_ne x) (den_ne y)) h,
    ord_mul_elem _ (num_ne nx) (num_ne ny),ord_mul_elem _ (den_ne x) (den_ne y)]
  unfold orderAt
  omega

theorem order_unit (Q : Ideal (𝓞 F)) {x : F} (h : x^2 = 1) : orderAt Q x = 0 := by
  have nx : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have a := order_mul Q nx nx
  rw [← sq,h] at a
  have b := order_mul Q (one_ne_zero (α:=F)) one_ne_zero
  rw [one_mul] at b
  omega

end SawinTower.Factor

end
end

section
/-! Unramified base change preserves the normalized additive order. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Pointwise
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

theorem ord_pow (Q I : Ideal (𝓞 F)) (n : ℕ) : ordI Q (I^n) = n*ordI Q I := by
  unfold ordI
  rw [normalizedFactors_pow,Multiset.count_nsmul]

theorem ord_mapped (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {Q : Ideal (𝓞 F)} (pr : Prime Q) {p : Ideal (𝓞 E)} [Q.LiesOver p]
    {I : Ideal (𝓞 E)} (ni : I ≠ 0) :
    ordI Q (I.map (algebraMap (𝓞 E) (𝓞 F))) = ordI p I := by
  classical
  let : Q.IsPrime := Ideal.isPrime_of_prime pr
  have np : p ≠ 0 := by rw [Ideal.over_def Q p]; exact Ideal.under_ne_bot _ pr.ne_zero
  have pp : p.IsPrime := by rw [Ideal.over_def Q p]; infer_instance
  have hp := Ideal.prime_of_isPrime np pp
  let f := algebraMap (𝓞 E) (𝓞 F)
  obtain ⟨A,h,n⟩ := away_factor hp ni
  have na : A ≠ 0 := by intro ha; apply ni; rw [h,ha,mul_zero]
  have z : ordI Q (A.map f) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro mem
    apply n
    rw [Ideal.over_def Q p]
    exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors mem))
  have one : ordI Q (p.map f) = 1 := by
    rw [ordI_map_prime ur pr hp,if_pos (Ideal.over_def Q p).symm]
  calc
    _ = ordI Q ((p^ordI p I*A).map f) := congrArg (fun J : Ideal (𝓞 E) => ordI Q (J.map f)) h
    _ = _ := by
      rw [Ideal.map_mul,Ideal.map_pow,ordI_mul _ (pow_ne_zero _ (Ideal.map_ne_bot_of_ne_bot np))
        (Ideal.map_ne_bot_of_ne_bot na),ord_pow,z,one,mul_one,add_zero]

theorem order_base (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    {Q : Ideal (𝓞 F)} (pr : Prime Q) {p : Ideal (𝓞 E)} [Q.LiesOver p]
    {x : E} (nx : x ≠ 0) :
    orderAt Q (algebraMap E F x) = orderAt p x := by
  let f := algebraMap (𝓞 E) (𝓞 F)
  have nb : f (den x) ≠ 0 := (map_ne_zero_iff f (FaithfulSMul.algebraMap_injective _ _)).mpr (den_ne _)
  have e : (f (num x):F) = algebraMap E F x * (f (den x):F) := by
    change algebraMap E F (num x:E) = algebraMap E F x * algebraMap E F (den x:E)
    rw [num_eq,map_mul]
  have eq {a : 𝓞 E} (na : a ≠ 0) : ordI Q (Ideal.span {f a}) = ordI p (Ideal.span {a}) := by
    rw [← Set.image_singleton,← Ideal.map_span]
    exact ord_mapped ur pr (span_nz na)
  rw [order_frac Q ((map_ne_zero_iff _ (algebraMap E F).injective).mpr nx) nb e,eq (num_ne nx),eq (den_ne x)]
  rfl

theorem order_conj {P Q : Ideal (𝓞 F)} (pr : Prime P) (qr : Prime Q) (σ : Gal(F/E))
    (hσ : letI : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
          σ • P = Q) {x : F} (nx : x ≠ 0) : orderAt Q (σ x) = orderAt P x := by
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  change σ • P = Q at hσ
  have e {a : 𝓞 F} (na : a ≠ 0) : ordI Q (Ideal.span {σ • a}) = ordI P (Ideal.span {a}) := by
    have ns := (smul_ne_zero_iff_ne σ).mpr na
    rw [ordI_mult pr (span_nz na),ordI_mult qr (span_nz ns),← hσ]
    have hs : Ideal.span {σ • a} = σ • Ideal.span {a} := by
      rw [Ideal.pointwise_smul_def,Ideal.map_span,Set.image_singleton]; rfl
    rw [hs]
    exact multiplicity_map_eq (MulSemiringAction.toRingAut Gal(F/E) (Ideal (𝓞 F)) σ)
  have co (a : 𝓞 F) : ((σ • a : 𝓞 F):F) = σ (a:F) := algebraMap_galRestrict_apply (𝓞 E) σ a
  have d : ((σ • num x : 𝓞 F):F) = σ x * ((σ • den x : 𝓞 F):F) := by rw [co,co,num_eq,map_mul]
  rw [order_frac Q ((map_ne_zero_iff _ σ.injective).mpr nx) ((smul_ne_zero_iff_ne σ).mpr (den_ne x)) d,
    e (num_ne nx),e (den_ne x)]
  rfl

end SawinTower.Factor

end
end


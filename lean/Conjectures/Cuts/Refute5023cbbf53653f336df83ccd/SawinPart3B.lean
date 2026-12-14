import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart3A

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
/-! The relation module and explicit inhomogeneous cocycles with trivial
coefficients. All auxiliary cochain spaces use ordinary finite functions. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

abbrev basisElt (g : G) := MonoidAlgebra.of K G g

def extend (b : G → K) : RingOf G →ₗ[K] K :=
  (Finsupp.linearCombination K b).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extend_basis (b : G → K) (g : G) : extend b (basisElt g) = b g := by
  change Finsupp.linearCombination K b (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def twoCycles (G : Type) [Group G] : Submodule K (G × G → K) :=
  { carrier := {c | ∀ g h j, c (h,j) - c (g*h,j) + c (g,h*j) - c (g,h) = 0}, add_mem' := by
      intro c e hc he g h j
      simp only [Pi.add_apply]
      linear_combination hc g h j + he g h j
    zero_mem' := by intros g h j; simp
    smul_mem' := by
      intro a c hc g h j
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination a * hc g h j }

def boundary (G : Type) [Group G] : (G → K) →ₗ[K] (G × G → K) where
  toFun b p := b p.2 - b (p.1*p.2) + b p.1
  map_add' := by intros; ext p; simp; ring
  map_smul' := by intros; ext p; simp; ring

def hTwo (G : Type) [Group G] : ℕ :=
  finrank K ((twoCycles G).map (LinearMap.range (boundary G)).mkQ)

variable {d : ℕ} (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
  (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)

include lift in
theorem rel_mem (g h : G) : basisElt g • t h - t (g*h) + t g ∈ f.ker := by
  rw [mem_ker,map_add,map_sub,map_smul,lift,lift,lift,smul_eq_mul]
  unfold basisElt
  rw [map_mul]
  noncomm_ring

def rel (lift : ∀ g, f (t g) = basisElt g - 1) (g h : G) : f.ker :=
  ⟨_,rel_mem f t lift g h⟩

def relCochain (lift : ∀ g, f (t g) = basisElt g - 1) :
    invariantDual G f.ker →ₗ[K] (G × G → K) where
  toFun φ p := φ.val (rel f t lift p.1 p.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

include lift in
theorem rel_cocycle (φ : invariantDual G f.ker) : relCochain f t lift φ ∈ twoCycles G := by
  intro g h j
  have iden : basisElt g • rel f t lift h j - rel f t lift (g*h) j +
      rel f t lift g (h*j) - rel f t lift g h = 0 := by
    apply Subtype.ext
    change basisElt g • (basisElt h • t j - t (h*j) + t h) -
      (basisElt (g*h) • t j - t (g*h*j) + t (g*h)) +
      (basisElt g • t (h*j) - t (g*(h*j)) + t g) -
      (basisElt g • t h - t (g*h) + t g) = 0
    unfold basisElt
    rw [smul_add,smul_sub,map_mul,mul_smul,mul_assoc]
    abel
  have e := congrArg φ.val iden
  rw [map_sub,map_add,map_sub,φ.property,aug_of,one_mul,map_zero] at e
  exact e

theorem extension_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (z : Dual K (Fin d → RingOf G)) (inv : z ∈ invariantDual G (Fin d → RingOf G))
    (x : f.ker) : z x = 0 := by
  have decomp : (∑ i, x.val i • (Pi.single i (1:RingOf G) : Fin d → RingOf G)) = x.val := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← decomp,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inv, minimal _ x.property i, zero_mul]

end SawinGS

end
end

section
/-! Inject invariant functionals on the first relation module into
second cohomology. Vanishing means the functional extends invariantly to
the free module, where minimality forces its restriction to be zero. -/
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G] {d : ℕ}
    (f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G)
    (t : G → (Fin d → RingOf G)) (lift : ∀ g, f (t g) = basisElt g - 1)
    (zero : ∀ x, aug G (f x) = 0)

include lift zero in
theorem invariant_lift (z : Dual K (Fin d → RingOf G))
    (kerInv : ∀ (g : G) (x : f.ker), z (basisElt g • x.val) = z x.val)
    (basisInv : ∀ g h : G, z (basisElt g • t h) = z (t h)) :
    z ∈ invariantDual G (Fin d → RingOf G) := by
  apply (invariant_iff z).mpr
  intro g x
  have step (a : RingOf G) : ∃ y, z (basisElt g • y) = z y ∧
      f y = a - aug G a • (1:RingOf G) := by
    induction a using MonoidAlgebra.induction_on with
    | of h => exact ⟨t h, basisInv g h, by rw [aug_of,one_smul]; exact lift h⟩
    | add a b ha hb =>
      obtain ⟨u,hu,eu⟩ := ha
      obtain ⟨v,hv,ev⟩ := hb
      refine ⟨u+v,by rw [smul_add,map_add,hu,hv,map_add],?_⟩
      rw [map_add,eu,ev,map_add,add_smul]
      abel
    | smul c a ha =>
      obtain ⟨u,hu,eu⟩ := ha
      refine ⟨c • u,by rw [← smul_comm c,map_smul,hu,map_smul],?_⟩
      change (f.restrictScalars K) (c • u) = _
      rw [map_smul,show (f.restrictScalars K) u = _ from eu,map_smul,smul_sub,smul_smul,smul_eq_mul]
  obtain ⟨y,hy,fy⟩ := step (f x)
  rw [zero,zero_smul,sub_zero] at fy
  have h := kerInv g ⟨x-y,by rw [mem_ker,map_sub,fy,sub_self]⟩
  change z (basisElt g • (x-y)) = z (x-y) at h
  rw [smul_sub,map_sub,map_sub,hy] at h
  exact sub_left_inj.mp h

include lift zero in
theorem rel_boundary_zero (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0)
    (φ : invariantDual G f.ker) (b : G → K)
    (cob : boundary G b = relCochain f t lift φ) : φ = 0 := by
  obtain ⟨ell,he⟩ := (Subspace.dualRestrict_surjective (W := f.ker.restrictScalars K)) φ.val
  have e (x : f.ker) : ell x.val = φ.val x := LinearMap.congr_fun he x
  let c : G → K := fun g => b g - ell (t g)
  let z := ell + (extend c).comp (f.restrictScalars K)
  have ez (x : f.ker) : z x.val = φ.val x := by
    change ell x.val + extend c (f x.val) = _
    rw [e,mem_ker.mp x.property,map_zero,add_zero]
  have delta (g h : G) :
      z (basisElt g • t h) - z (t (g*h)) + z (t g) = b h - b (g*h) + b g := by
    rw [← map_sub,← map_add]
    exact (ez (rel f t lift g h)).trans (congrFun cob (g,h)).symm
  have e1 : c 1 = 0 := by
    have heq : ell (t 1) = b 1 := by
      have w := (e (rel f t lift 1 1)).trans (congrFun cob (1,1)).symm
      change ell (basisElt (1:G) • t 1 - t (1*1) + t 1) = b 1 - b (1*1) + b 1 at w
      rw [show basisElt (1:G) = 1 from map_one _, one_smul, one_mul, sub_self, zero_add,
        sub_self,zero_add] at w
      exact w
    exact sub_eq_zero.mpr heq.symm
  have eval (g : G) : z (t g) = b g := by
    change ell (t g) + extend c (f (t g)) = _
    have one : extend c 1 = 0 := by
      rw [← show basisElt (1:G) = 1 from map_one _,extend_basis,e1]
    rw [lift,map_sub,extend_basis,one,sub_zero]
    exact add_sub_cancel _ _
  have inv : z ∈ invariantDual G (Fin d → RingOf G) := by
    apply invariant_lift f t lift zero
    · intro g x
      have h := ez (basisElt g • x)
      rw [φ.property,aug_of,one_mul] at h
      exact h.trans (ez x).symm
    · intro g h
      have eq := delta g h
      rw [eval,eval] at eq
      rw [eval]
      exact sub_left_inj.mp (add_right_cancel eq)
  apply Subtype.ext
  ext x
  exact (ez x).symm.trans (extension_zero f minimal z inv x)

include lift zero in
theorem relation_dim_le [Finite G] (minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0) :
    finrank K (invariantDual G f.ker) ≤ hTwo G := by
  let q := (boundary G).range.mkQ
  let p := q.comp (relCochain f t lift)
  have hi : Function.Injective p := by
    have hker : p.ker = ⊥ := by
      apply bot_unique
      intro φ h
      have hz : q (relCochain f t lift φ) = 0 := h
      obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (boundary G).range).mp hz
      exact rel_boundary_zero f t lift zero minimal φ b hb
    intro a b hab
    have hz : p (a + (-1 : K) • b) = 0 := by
      rw [p.map_add, p.map_smul, hab, neg_one_smul, add_neg_cancel]
    have hm : a + (-1 : K) • b ∈ p.ker := hz
    have hzero : a + (-1 : K) • b = 0 := by
      simpa only [hker, Submodule.mem_bot] using hm
    rw [show (-1 : K) = 1 by decide, one_smul] at hzero
    have hb : b + b = 0 := by
      rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
    calc
      a = a + (b + b) := by rw [hb, add_zero]
      _ = b := by rw [← add_assoc, hzero, zero_add]
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨φ,rfl⟩
  exact ⟨_,rel_cocycle f t lift φ,rfl⟩

end SawinGS
end

section
/-! Golod–Shafarevich for finite 2-groups, with dimensions defined using
ordinary cocycles and coboundaries for the trivial module over F₂. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G : Type} [Group G]

def characters (G : Type) [Group G] : Submodule K (G → K) :=
  { carrier := {b | ∀ g h, b (g*h) = b g + b h}, add_mem' := by
      intro b c hb hc x y
      simp only [Pi.add_apply,hb x y,hc x y]; ring
    zero_mem' := by intro x y; simp
    smul_mem' := by intro a b hb x y; simp only [Pi.smul_apply,hb x y,smul_add] }

def hOne (G : Type) [Group G] := finrank K (characters G)

theorem derivation (b : characters G) (a x : RingOf G) :
    extend b.val (a*x) = aug G a * extend b.val x + extend b.val a * aug G x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      change extend b.val (basisElt g * basisElt h) = _
      rw [← map_mul, aug_of, aug_of, one_mul, mul_one]
      change extend b.val (basisElt (g*h)) = extend b.val (basisElt h) + extend b.val (basisElt g)
      rw [extend_basis,extend_basis,extend_basis,b.property,add_comm]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,map_add]; ring
    | smul c x hx => rw [mul_smul_comm,map_smul,hx,map_smul,map_smul]; simp only [smul_eq_mul]; ring
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,map_add]; ring
  | smul c a ha => rw [smul_mul_assoc,map_smul,ha,map_smul,map_smul]; simp only [smul_eq_mul]; ring

abbrev augIdeal (G : Type) [Group G] := RingHom.ker (aug G)

theorem chars_le [Finite G] :
    hOne G ≤ finrank K (invariantDual G (augIdeal G)) := by
  let I := augIdeal G
  let L (b : characters G) := (extend b.val).comp (I.restrictScalars K).subtype
  have inv (b : characters G) : L b ∈ invariantDual G I := by
    intro a x
    change extend b.val (a*x.val) = aug G a * extend b.val x.val
    rw [derivation,RingHom.mem_ker.mp x.property,mul_zero,add_zero]
  have eval (b : characters G) (g : G) :
      L b ⟨basisElt g - 1,by change basisElt g - 1 ∈ I; rw [RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]⟩ = b.val g := by
    have h : b.val 1 = 0 := by
      have e := b.property 1 1
      rw [one_mul] at e
      exact (add_left_cancel (show b.val 1 + b.val 1 = b.val 1 + 0 by rw [← e,add_zero]))
    change extend b.val (basisElt g - 1) = _
    rw [map_sub,extend_basis,← show basisElt (1:G) = 1 from map_one _,extend_basis,h,sub_zero]
  have eq (b c : characters G) (h : L b = L c) : b = c := by
    apply Subtype.ext
    funext g
    rw [← eval b g,h,eval]
  have add (b c : characters G) : extend (b+c).val = extend b.val + extend c.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  have smul (a : K) (b : characters G) : extend (a • b).val = a • extend b.val := by
    ext g
    simp [extend, MonoidAlgebra.coeff_single]
  let e : characters G →ₗ[K] invariantDual G I :=
    { toFun := fun b => ⟨L b,inv b⟩
      map_add' := by
        intro b c
        apply Subtype.ext
        change (extend (b+c).val).comp _ = _
        rw [add]; rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        change (extend (a • b).val).comp _ = _
        rw [smul]; rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := e)
    (fun b c h => eq b c (congrArg Subtype.val h))

theorem finite_two_group [Finite G] (pg : IsPGroup 2 G) (hd : 2 ≤ hOne G) :
    (hOne G)^2 < 4*hTwo G := by
  let I := augIdeal G
  let d := finrank K (invariantDual G I)
  obtain ⟨F,sur,minF⟩ := free_cover I pg
  let f : (Fin d → RingOf G) →ₗ[RingOf G] RingOf G := I.subtype.comp F
  have range : f.range = I := by
    rw [show f = I.subtype.comp F from rfl, range_comp_of_range_eq_top _ (range_eq_top.mpr sur),
      Submodule.range_subtype]
  have minimal : ∀ x ∈ f.ker, ∀ i, aug G (x i) = 0 := by
    intro x hx
    exact minF x (show F x = 0 from Subtype.ext (mem_ker.mp hx))
  have zero (x) : aug G (f x) = 0 := (F x).property
  have exists_t (g : G) : ∃ y, f y = basisElt g - 1 := by
    change basisElt g - 1 ∈ f.range
    rw [range,RingHom.mem_ker,map_sub,aug_of,map_one,sub_self]
  choose t lift using exists_t
  letI : FiniteDimensional K f.ker := inferInstanceAs (FiniteDimensional K (f.ker.restrictScalars K))
  obtain ⟨B,surB,_⟩ := free_cover f.ker pg
  have ex : f.ker = (f.ker.subtype.comp B).range := by
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr surB),Submodule.range_subtype]
  have proper : (1:RingOf G) ∉ f.range := by rw [range,RingHom.mem_ker,map_one]; exact one_ne_zero
  have right (x y) : f x * y ∈ f.range := by rw [range,RingHom.mem_ker,map_mul,zero,zero_mul]
  have le : hOne G ≤ d := chars_le
  exact lt_of_le_of_lt (Nat.pow_le_pow_left le 2)
    ((algebra_relation_bound K (hd.trans le) f _ ex proper right
      (by rw [range]; exact minimal)).trans_le
      (Nat.mul_le_mul_left 4 (relation_dim_le f t lift zero minimal)))

end SawinGS

end
end

section
/-! Triviality of inertia over the real quadratic subfield.
A sign change of a single generator forces a sign change of the product
of all the others. Their coprime radicands exclude odd residue characteristic.
At 2, one of the two radicands is 1 mod 4 and admits a half-integral generator. -/
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [Algebra E M]
  (P : Ideal (𝓞 M)) [P.IsPrime] (σ : Gal(M/E))
  (inertia : ∀ u : 𝓞 M, ∃ z ∈ P, (z : M) = σ (u : M) - u)

include inertia in
theorem flip_mem {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x) :
    (2:𝓞 M) ∈ P ∨ (a:𝓞 M) ∈ P := by
  have hi : IsIntegral ℤ x := by
    refine ⟨(X^2 - C (a:ℤ) : ℤ[X]),monic_X_pow_sub_C _ (by decide),?_⟩
    simp [sq]
  obtain ⟨z,hz,eq⟩ := inertia ⟨x,hi⟩
  change (z:M) = σ x - x at eq
  have he : z^2 = (2:𝓞 M)^2 * a := by
    apply Subtype.ext
    change (z:M)^2 = (2:M)^2 * (a:M)
    rw [eq,neg,← sq]
    ring
  have hm := P.mul_mem_left z hz
  rw [← pow_two,he] at hm
  exact ((inferInstance : P.IsPrime).mem_or_mem hm).imp
    (fun h => (inferInstance : P.IsPrime).mem_of_pow_mem 2 h) id

include inertia in
theorem no_dyadic_flip {x : M} {a : ℕ} (sq : x^2 = a) (neg : σ x = -x)
    (one : a % 4 = 1) (dyadic : (2:𝓞 M) ∈ P) : False := by
  let j := a / 4
  have ha : a = 4*j+1 := by unfold j; omega
  let y := (1+x)/2
  have hy : y^2 = y + j := by
    rw [ha] at sq
    push_cast at sq
    unfold y
    linear_combination sq / 4
  have hi : IsIntegral ℤ y := by
    refine ⟨(X^2 - (X+C (j:ℤ)) : ℤ[X]),monic_X_pow_sub (by rw [degree_X_add_C]; norm_num),?_⟩
    simp [hy]
  obtain ⟨z,hz,eq⟩ := inertia ⟨y,hi⟩
  change (z:M) = σ y - y at eq
  have ez : (z:M) = -x := by rw [eq]; unfold y; rw [map_div₀,map_add,map_one,neg,map_ofNat]; ring
  have rel : z*z - (2*j)*2 = (1:𝓞 M) := by
    apply Subtype.ext
    change (z:M)*(z:M) - (2*(j:M))*2 = 1
    rw [ez, neg_mul_neg, ← pow_two,sq,ha]
    push_cast
    ring
  apply (inferInstance : P.IsPrime).ne_top
  rw [Ideal.eq_top_iff_one, ← rel]
  exact P.sub_mem (P.mul_mem_left z hz) (P.mul_mem_left _ dyadic)

include inertia in
theorem fixed_of_product {x y : M} {a b : ℕ} (hx : x^2 = a) (hy : y^2 = b)
    (cop : a.Coprime b) (mod4 : (a*b) % 4 = 3) (fixed : σ (x*y) = x*y) : σ x = x := by
  have hs : (σ x)^2 = x^2 := by rw [← map_pow,hx,map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  by_cases nz : x = 0
  · simp [nz]
  have neg : σ y = -y := by
    rw [map_mul,h,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at fixed
    exact mul_left_cancel₀ nz fixed
  have two : (2:𝓞 M) ∈ P := by
    by_contra hn
    have ha := (flip_mem P σ inertia hx h).resolve_left hn
    have hb := (flip_mem P σ inertia hy neg).resolve_left hn
    have hc : IsCoprime (a:𝓞 M) (b:𝓞 M) := by
      simpa using cop.isCoprime.map (algebraMap ℤ (𝓞 M))
    obtain ⟨u,v,e⟩ := hc
    exact (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one P).mpr
      (e ▸ P.add_mem (P.mul_mem_left u ha) (P.mul_mem_left v hb)))
  have parity : a % 4 = 1 ∨ b % 4 = 1 := by
    rw [Nat.mul_mod] at mod4
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    have hb := Nat.mod_lt b (by decide : 0 < 4)
    generalize a % 4 = c at *
    generalize b % 4 = d at *
    interval_cases c <;> interval_cases d <;> omega
  rcases parity with pa | pb
  · exact (no_dyadic_flip P σ inertia hx h pa two).elim
  · exact (no_dyadic_flip P σ inertia hy neg pb two).elim

end SawinTower
end

section
/-! The genus field is unramified over the product quadratic field. -/
namespace SawinTower
open NumberField Polynomial
open scoped NumberField
variable {M E : Type} [Field M] [NumberField M] [Field E] [NumberField E] [Algebra E M]

theorem trivial_inertia_unramified [IsGalois E M]
    (h : ∀ (P : Ideal (𝓞 M)) [P.IsMaximal] (σ : Gal(M/E)),
      (∀ u : 𝓞 M, ∃ z ∈ P, (z:M) = σ (u:M) - u) → σ = 1) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  by_contra bad
  obtain ⟨P,hP,hDP⟩ := Ideal.exists_le_maximal _ bad
  let : P.IsPrime := hP.isPrime
  let Q := P.under (𝓞 E)
  let : Q.IsMaximal := Ideal.IsMaximal.under (𝓞 E) P
  let : Q.IsPrime := (inferInstance : Q.IsMaximal).isPrime
  let : P.LiesOver Q := ⟨rfl⟩
  let : Finite Q.ResidueField := Finite.of_surjective
    (algebraMap (𝓞 E ⧸ Q) Q.ResidueField) (by
      intro z
      obtain ⟨x,rfl⟩ := Ideal.algebraMap_residueField_surjective Q z
      exact ⟨algebraMap (𝓞 E) (𝓞 E ⧸ Q) x,
        (IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 E ⧸ Q) _ x).symm⟩)
  apply (not_dvd_differentIdeal_iff (A := 𝓞 E) (P := P)).mpr _ (Ideal.dvd_iff_le.mpr hDP)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  let : MulSemiringAction Gal(M/E) (𝓞 M) :=
    IsIntegralClosure.MulSemiringAction (𝓞 E) E M (𝓞 M)
  let := IsGaloisGroup.of_isFractionRing Gal(M/E) (𝓞 E) (𝓞 M) E M
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx Q P Gal(M/E),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/E)) Q P]
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext (h P σ.val ?_)⟩
  intro u
  refine ⟨σ.val • u - u,σ.property u,?_⟩
  exact congrArg (fun v : M => v - u) (algebraMap_galRestrict_apply (𝓞 E) σ.val u)

theorem square_product {T : Finset ℕ} (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) :
    (∏ q ∈ T, r q)^2 = ((∏ q ∈ T, q : ℕ) : M) := by
  rw [← Finset.prod_pow, Nat.cast_prod]
  exact Finset.prod_congr rfl sq

theorem genus_unramified [IsGalois E M]
    (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q) (parity : (∏ q ∈ T, q) % 4 = 3)
    (r : ℕ → M) (sq : ∀ q ∈ T, (r q)^2 = q) (gen : Algebra.adjoin ℚ (r '' (T:Set ℕ)) = ⊤)
    (fixed : ∀ σ : Gal(M/E), σ (∏ q ∈ T, r q) = ∏ q ∈ T, r q) :
    differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ hσ
  apply AlgEquiv.restrictScalars_injective ℚ
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨q,hq,rfl⟩
  let U := T.erase q
  have cop : q.Coprime (∏ i ∈ U, i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact (pr q hq).coprime_iff_not_dvd.mpr fun dvd =>
      ne ((Nat.prime_dvd_prime_iff_eq (pr q hq) (pr i mem)).mp dvd).symm
  have hy : (∏ i ∈ U, r i)^2 = ((∏ i ∈ U, i : ℕ) : M) :=
    square_product r (fun i hi => sq i (Finset.mem_erase.mp hi).2)
  refine fixed_of_product P σ hσ (sq q hq) hy cop ?_ ?_
  · exact (congrArg (· % 4) (T.mul_prod_erase (fun i => i) hq)).trans parity
  · unfold U
    rw [T.mul_prod_erase r hq, fixed]

end SawinTower
end

section
/-! A large elementary quotient forces many quadratic characters.
The Galois form applies this to each finite stage above the genus field. -/
namespace SawinGS
open Module NumberField
open scoped NumberField

theorem elementary_quotient {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (π : G →* H) (sur : Function.Surjective π) (exp : ∀ h : H, h^2 = 1) :
    Nat.card H ≤ 2^hOne G := by
  classical
  have inv (h : H) : h⁻¹ = h := inv_eq_of_mul_eq_one_right (by rw [← sq, exp])
  letI : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun a b => by rw [← inv (a*b),mul_inv_rev,inv b,inv a] }
  letI : Module K (Additive H) :=
    AddCommGroup.zmodModule (n := 2) (fun h => by
      change Additive.ofMul (h.toMul^2) = Additive.ofMul 1
      rw [exp])
  let ψ : Dual K (Additive H) →ₗ[K] characters G :=
    { toFun := fun f => ⟨fun x => f (Additive.ofMul (π x)), by
        intro x y
        dsimp only
        rw [map_mul]
        exact map_add f (Additive.ofMul (π x)) (Additive.ofMul (π y))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective ψ := by
    intro f g eq
    apply LinearMap.ext
    intro h
    obtain ⟨x,hx⟩ := sur h.toMul
    have hfg := congrFun (congrArg Subtype.val eq) x
    change f (Additive.ofMul (π x)) = g (Additive.ofMul (π x)) at hfg
    rwa [hx] at hfg
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at rank
  have card : Nat.card H = 2^finrank K (Additive H) := by
    change Nat.card (Additive H) = _
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, ZMod.card]
  rw [card]
  exact Nat.pow_le_pow_right (by decide) rank

theorem galois_rank {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) : t-1 ≤ hOne Gal(F/E) := by
  have card := elementary_quotient (AlgEquiv.restrictNormalHom M (F := E) (K₁ := F))
    (AlgEquiv.restrictNormalHom_surjective F) exp
  rw [IsGalois.card_aut_eq_finrank] at card
  have cmp : 2^t ≤ 2^(hOne Gal(F/E) + 1) := by
    rw [← size,← Module.finrank_mul_finrank ℚ E M,pow_succ']
    exact Nat.mul_le_mul base card
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

theorem excess_relations {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F] [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    [IsGalois E M] [IsGalois E F] {t s : ℕ}
    (base : finrank ℚ E ≤ 2) (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (pg : IsPGroup 2 Gal(F/E))
    (budget : 4*(t+s+1) ≤ (t-1)^2) :
    hOne Gal(F/E) + s + 2 < hTwo Gal(F/E) := by
  by_contra! h
  obtain ⟨hd,hr⟩ := rank_budget budget (galois_rank (F := F) base size exp) h
  exact (not_lt_of_ge hr) (finite_two_group pg hd)

end SawinGS
end

section
/-! Real quadratic base and genus field for a list of odd primes. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField IntermediateField

theorem genus_field {T : List ℕ} (nodup : T.Nodup) (pr : ∀ q ∈ T, Nat.Prime q)
    (parity : T.prod % 4 = 3)
    (M : Type) [Field M] [NumberField M] [IsTotallyReal M]
    (r : {q : ℕ // q ∈ T} → M) (sq : ∀ q, (r q)^2 = (q.val : M))
    (gen : Algebra.adjoin ℚ (Set.range r) = ⊤) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsTotallyReal E)
      (_ : Algebra E M) (_ : IsGalois E M),
      finrank ℚ E ≤ 2 ∧ (∃ y : E, y^2 = T.prod) ∧
      (∀ σ : Gal(M/E), σ^2 = 1) ∧ differentIdeal (𝓞 E) (𝓞 M) = ⊤ := by
  classical
  let s : ℕ → M := fun q => if h : q ∈ T then r ⟨q,h⟩ else 0
  have hs : ∀ q ∈ T.toFinset, (s q)^2 = q := by
    intro q h
    have hm := List.mem_toFinset.mp h
    simpa only [s,dif_pos hm] using sq ⟨q,hm⟩
  have image : s '' (T.toFinset : Set ℕ) = Set.range r := by
    ext x
    constructor
    · rintro ⟨q,h,rfl⟩
      have hq := List.mem_toFinset.mp h
      exact ⟨⟨q,hq⟩,by simp [s,hq]⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,List.mem_toFinset.mpr q.property,by simp [s,q.property]⟩
  have prod : ∏ q ∈ T.toFinset, q = T.prod := by
    rw [List.prod_toFinset _ nodup]
    simp
  let z := ∏ q ∈ T.toFinset, s q
  have hz : z^2 = T.prod := by rw [← prod]; exact square_product s hs
  let E := ℚ⟮z⟯
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsTotallyReal E := IsTotallyReal.of_algebra E M
  have quad : ∀ x ∈ Set.range r, ∃ b : ℚ, x^2 = algebraMap ℚ M b := by
    rintro _ ⟨q,rfl⟩
    exact ⟨q.val,by simpa using sq q⟩
  letI : IsGalois ℚ M := OMA.SawinLocal.galois_of_quadratic_generators _ gen quad
  letI : IsGalois E M := IsGalois.tower_top_of_isGalois ℚ E M
  have deg : finrank ℚ E ≤ 2 := by
    let f : ℚ[X] := X^2-C (T.prod:ℚ)
    have van : aeval z f = 0 := by
      simp only [f,map_sub,map_pow,aeval_X,aeval_C,hz,map_natCast,sub_self]
    have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
    rw [show finrank ℚ E = _ from IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z van) mon.ne_zero).trans
      (le_of_eq (natDegree_X_pow_sub_C (n := 2) _))
  let y : E := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    deg,⟨y,?_⟩,?_,?_⟩
  · apply (algebraMap E M).injective
    rw [map_pow,map_natCast]
    exact hz
  · intro σ
    apply AlgEquiv.restrictScalars_injective ℚ
    exact OMA.SawinLocal.exponent_two_of_quadratic_generators _ gen quad (σ.restrictScalars ℚ)
  · exact genus_unramified T.toFinset (fun q h => pr q (List.mem_toFinset.mp h))
      (prod.symm ▸ parity) s hs (by rw [image,gen]) (fun σ => σ.commutes y)

end SawinTower
end

section
/-! Transferring unramifiedness and complete splitting along a tower.
The first two lemmas are from @rautej1's R1.H2.R1.H1.R1. -/
namespace OMA.SawinLocal
open NumberField Polynomial
open scoped NumberField

theorem inertia_ge_two_of_no_hom {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (h : ¬ Nonempty (𝓞 F →+* ZMod p))
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  classical
  let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
  have pprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let : pI.IsPrime := (Ideal.span_singleton_prime pprime.ne_zero).mpr pprime
  let : pI.IsMaximal := (inferInstance : pI.IsPrime).isMaximal (by simp [pI,hp.ne_zero])
  let : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=ℤ) P (by
    change (P.under ℤ).IsMaximal
    rw [← Ideal.over_def P pI]
    infer_instance)
  have pos := Ideal.inertiaDeg_pos P ℤ
  by_contra! hl
  have one : P.inertiaDeg ℤ = 1 := by omega
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P hp
  rw [Ideal.absNorm_eq_natCard] at card
  change Nat.card (𝓞 F ⧸ P) = p ^ pI.inertiaDeg' P at card
  rw [Ideal.inertiaDeg'_eq_inertiaDeg pI P,one,pow_one] at card
  let := Nat.finite_of_card_ne_zero (card ▸ hp.ne_zero)
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ P) hp (by rwa [← Nat.card_eq_fintype_card])
  exact h ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem odd_radical_inertia {F : Type*} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (h : ∀ a : ZMod p, a^2 ≠ (q : ZMod p))
    (t : F) (ht : t^2 = q) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] : 2 ≤ P.inertiaDeg ℤ := by
  apply inertia_ge_two_of_no_hom hp _ P
  rintro ⟨g⟩
  have hi : IsIntegral ℤ t := by
    refine ⟨(X^2-C (q : ℤ) : ℤ[X]), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [ht]
  let y : 𝓞 F := ⟨t,hi⟩
  have hy : y^2 = (q : 𝓞 F) := by ext; exact ht
  exact h (g y) (by simpa using congrArg g hy)

end OMA.SawinLocal

namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E M F : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [Field F] [NumberField F]

theorem unramified_over_middle [Algebra E M] [Algebra M F] [Algebra E F] [IsScalarTower E M F]
    (h : differentIdeal (𝓞 E) (𝓞 F) = ⊤) : differentIdeal (𝓞 M) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 M) (𝓞 F) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E M F (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 M) (𝓞 F)] at h
  exact top_unique (h.ge.trans Ideal.mul_le_left)

theorem lower_inertia {D p : ℕ} (hp : p.Prime)
    (ns : ∀ x : ℕ, x*x % p ≠ D % p)
    (y : M) (sq : y^2 = D)
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    2 ≤ P.inertiaDeg ℤ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  refine OMA.SawinLocal.odd_radical_inertia hp ?_ y sq P
  intro x h
  apply ns x.val
  simpa [pow_two,ZMod.val_mul,ZMod.val_natCast] using congrArg ZMod.val h

theorem local_index_one [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] : Q.ramificationIdx (𝓞 M) = 1 := by
  have un : Algebra.IsUnramifiedAt (𝓞 M) Q := by
    apply not_dvd_differentIdeal_iff.mp
    rw [Ideal.dvd_iff_le,h]
    exact fun le => (inferInstance : Q.IsPrime).ne_top (top_unique le)
  exact Ideal.ramificationIdx_eq_one _ _

theorem complete_splitting [Algebra M F] (h : differentIdeal (𝓞 M) (𝓞 F) = ⊤)
    {p : ℕ} (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (lo : 2 ≤ P.inertiaDeg ℤ)
    (hi : ∀ Q ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), Q.inertiaDeg ℤ ≤ 2) :
    Nat.card (P.primesOver (𝓞 F)) = finrank M F := by
  classical
  let : Fintype (P.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have each (Q : P.primesOver (𝓞 F)) : Q.1.ramificationIdx (𝓞 M) * Q.1.inertiaDeg (𝓞 M) = 1 := by
    let : Q.val.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.trans Q.val P _
    have bound := hi Q.val ⟨inferInstance,inferInstance⟩
    rw [Ideal.inertiaDeg_tower (R := ℤ) P Q.val] at bound
    rw [local_index_one h Q.val,one_mul]
    have pos := Ideal.inertiaDeg_pos Q.val (𝓞 M)
    nlinarith
  have mass := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 F)
  rw [IsFractionRing.finrank_eq (𝓞 M) M (𝓞 F) F]
  simpa only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    using mass

end SawinTower
end

section
/-! From a finite Shafarevich extension criterion to the required tower.
No inverse limits or maximal infinite field are used. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def FiniteStep : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ S : List ℕ, S.Nodup → (∀ p ∈ S, p.Prime ∧ p % 4 = 1) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) →
    (∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) →
    hOne Gal(F/E) + S.length + 2 < hTwo Gal(F/E) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : IsGalois E L) (_ : F →ₐ[E] L),
      finrank ℚ F < finrank ℚ L ∧ IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 L), P.inertiaDeg ℤ ≤ 2

theorem unbounded (step : FiniteStep) {E M : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field M] [NumberField M] [IsTotallyReal M] [Algebra E M] [IsGalois E M]
    (base : finrank ℚ E ≤ 2) {t : ℕ} (size : finrank ℚ M = 2^t)
    (exp : ∀ σ : Gal(M/E), σ^2 = 1) (unram : differentIdeal (𝓞 E) (𝓞 M) = ⊤)
    (S : List ℕ) (nodup : S.Nodup) (pr : ∀ p ∈ S, p.Prime ∧ p % 4 = 1)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2)
    (count : 4*(t+S.length+1) ≤ (t-1)^2) (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : Algebra E F)
      (_ : IsGalois E F) (_ : M →ₐ[E] F), N ≤ finrank ℚ F ∧ IsPGroup 2 Gal(F/E) ∧
      differentIdeal (𝓞 E) (𝓞 F) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2 := by
  induction N with
  | zero =>
    exact ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      AlgHom.id E M,Nat.zero_le _,fun σ => ⟨1,by rw [pow_one,exp]⟩,unram,small⟩
  | succ N ih =>
    obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,localF⟩ := ih
    let : Algebra M F := ι.toRingHom.toAlgebra
    let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
    have excess := excess_relations base size exp pg count
    obtain ⟨L,fL,nL,rL,aL,gL,φ,big,pL,urL,localL⟩ :=
      step E F base pg ur S nodup pr inert localF excess
    exact ⟨L,fL,nL,rL,aL,gL,φ.comp ι,by omega,pL,urL,localL⟩

theorem of_finite_step (step : FiniteStep) :
    OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R3.H1 := by
  intro T S tn sn tp parity pr count M _ _ _ r sq gen size N
  obtain ⟨E,fE,nE,rE,aE,gE,deg,⟨y,hy⟩,exp,unram⟩ :=
    genus_field tn (fun q h => (tp q h).1) parity M r sq gen
  have inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact lower_inertia (pr p hp).1 (pr p hp).2.2 y hy P
  have small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 M), P.inertiaDeg ℤ ≤ 2 := by
    intro p hp P hP
    let : P.IsPrime := hP.1
    let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
    exact OMA.SawinLocal.radical_generated_inertia r sq gen (pr p hp).1 P
  obtain ⟨F,fF,nF,rF,aF,gF,ι,ge,pg,ur,loc⟩ :=
    unbounded step deg size exp unram S sn (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) inert small count N
  let : Algebra M F := ι.toRingHom.toAlgebra
  let : IsScalarTower E M F := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have diff := unramified_over_middle (M := M) ur
  refine ⟨F,fF,nF,rF,inferInstance,ge,diff,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  have hy' : (algebraMap E M y)^2 = (T.prod : M) := by rw [← map_pow,hy,map_natCast]
  exact complete_splitting diff P
    (lower_inertia (pr p hp).1 (pr p hp).2.2 _ hy' P) (loc p hp)

end SawinTower
end

section
/-! One lifted Frobenius per inert rational prime suffices. Its fixed
field has residue degree at most two at the chosen place. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField

theorem roots_bound (k : Type) [Field k] [Finite k] {n : ℕ} (hn : 1 < n)
    (fixed : ∀ x : k, x^n = x) : Nat.card k ≤ n := by
  classical
  let f : k[X] := X^n - X
  have deg : f.natDegree = n := by
    unfold f
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have ne : f ≠ 0 := by intro h; rw [h,natDegree_zero] at deg; omega
  have all : ∀ x : k, x ∈ f.roots := fun x =>
    (Polynomial.mem_roots ne).mpr (by simp [Polynomial.IsRoot,f,fixed])
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact (Finset.card_le_card (t := f.roots.toFinset) (fun x _ => Multiset.mem_toFinset.mpr (all x))).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq deg))

variable {E F L J : Type} [Field E] [NumberField E] [Field F] [NumberField F]
    [Field L] [NumberField L] [Field J] [NumberField J]

theorem residue_card {p : ℕ} (pr : p.Prime) (P : Ideal (𝓞 F)) [P.IsPrime] [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Nat.card (𝓞 F ⧸ P) = p ^ P.inertiaDeg ℤ := by
  have hp := Nat.prime_iff_prime_int.mp pr
  let : (Ideal.span {(p:ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal (by simp [pr.ne_zero])
  have card := Ideal.absNorm_eq_pow_inertiaDeg' P pr
  rw [Ideal.absNorm_eq_natCard] at card
  change Nat.card (𝓞 F ⧸ P) = p ^ (Ideal.span {(p:ℤ)}).inertiaDeg' P at card
  rwa [Ideal.inertiaDeg'_eq_inertiaDeg] at card

theorem frobenius_lift [Algebra F L] [IsGalois F L]
    {p : ℕ} (pr : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2) :
    ∃ (σ : Gal(L/F)) (n : ℕ), 1 < n ∧ n ≤ p^2 ∧
      ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q := by
  classical
  let P := Q.under (𝓞 F)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 F) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  let := Fintype.ofFinite (𝓞 L ⧸ Q)
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let : MulSemiringAction Gal(L/F) (𝓞 L) := IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)
  let := IsGaloisGroup.of_isFractionRing Gal(L/F) (𝓞 F) (𝓞 L) F L
  let frob := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ P) (𝓞 L ⧸ Q)
  obtain ⟨τ,hτ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(L/F) P Q frob
  refine ⟨τ.val,Fintype.card (𝓞 F ⧸ P), Fintype.one_lt_card, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card,residue_card pr]
    exact Nat.pow_le_pow_right pr.pos (hi P ⟨inferInstance,inferInstance⟩)
  intro x
  refine ⟨τ.val • x,algebraMap_galRestrict_apply (𝓞 F) τ.val x,Ideal.Quotient.eq.mp ?_⟩
  change Ideal.Quotient.mk Q (τ • x) = _
  rw [map_pow,← Ideal.Quotient.stabilizerHom_apply Q P Gal(L/F) τ x,hτ]
  exact FiniteField.frobeniusAlgEquivOfAlgebraic_apply _ _ _

theorem small_fixed_residue [Algebra J L] [Algebra F L] {p : ℕ} (pr : p.Prime)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p:ℤ)})]
    (σ : Gal(L/F)) {n : ℕ} (pos : 1 < n) (bound : n ≤ p^2)
    (frob : ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q)
    (fixed : ∀ x : J, σ (algebraMap J L x) = algebraMap J L x) :
    (Q.under (𝓞 J)).inertiaDeg ℤ ≤ 2 := by
  classical
  let P := Q.under (𝓞 J)
  let : P.IsMaximal := Ideal.IsMaximal.under (𝓞 J) Q
  let : P.IsPrime := (inferInstance : P.IsMaximal).isPrime
  let : Q.LiesOver P := ⟨rfl⟩
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  let := Ideal.Quotient.field P
  apply (Nat.pow_le_pow_iff_right pr.one_lt).mp
  change p^P.inertiaDeg ℤ ≤ _
  rw [← residue_card pr]
  refine (roots_bound _ pos ?_).trans bound
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  symm
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_of_liesOver Q P,map_sub,map_pow]
  obtain ⟨u,hu,mem⟩ := frob (algebraMap (𝓞 J) (𝓞 L) y)
  have eq : u = algebraMap (𝓞 J) (𝓞 L) y := Subtype.ext (hu.trans (fixed y))
  rwa [eq] at mem

end SawinTower
end

section
/-! The cost of imposing local conditions on a central elementary extension. -/
namespace SawinTower
open NumberField Module
open scoped NumberField

section
variable {G : Type} [Group G] [Finite G]

theorem central_normal {H : Subgroup G} (hc : H ≤ Subgroup.center G) : H.Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (hc hn) g,mul_assoc,mul_inv_cancel,mul_one]
  exact hn

theorem card_join (H D : Subgroup G) [H.Normal] :
    Nat.card ↥(H ⊔ D) ≤ Nat.card H * Nat.card D := by
  let f : H × D → ↥(H ⊔ D) := fun x => ⟨x.1.val * x.2.val,
    Subgroup.mem_sup_of_normal_left.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩

theorem collect (K : Subgroup G) (R : ℕ → G → Prop) (S : List ℕ)
    (choice : ∀ p ∈ S, ∃ g ∈ K, g ∈ Subgroup.center G ∧ g^2 = 1 ∧ R p g) :
    ∃ H : Subgroup G, H ≤ K ∧ H ≤ Subgroup.center G ∧ Nat.card H ≤ 2^S.length ∧
      ∀ p ∈ S, ∃ g ∈ H, R p g := by
  induction S with
  | nil => exact ⟨⊥,bot_le,bot_le,by simp [Subgroup.card_bot],by simp⟩
  | cons p S ih =>
    obtain ⟨H,hk,hc,size,good⟩ := ih fun q h => choice q (List.mem_cons_of_mem _ h)
    obtain ⟨g,gk,gc,ge,r⟩ := choice p (by simp)
    let : H.Normal := central_normal hc
    refine ⟨H ⊔ Subgroup.zpowers g, sup_le hk (Subgroup.zpowers_le.mpr gk),
      sup_le hc (Subgroup.zpowers_le.mpr gc), ?_, ?_⟩
    · rw [List.length_cons,pow_succ]
      refine (card_join _ _).trans (Nat.mul_le_mul size ?_)
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ge)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨g,(show Subgroup.zpowers g ≤ H ⊔ Subgroup.zpowers g from le_sup_right)
        (Subgroup.mem_zpowers g),r⟩
    obtain ⟨a,ha,ra⟩ := good q hq
    exact ⟨a,(show H ≤ H ⊔ Subgroup.zpowers g from le_sup_left) ha,ra⟩
end

variable {E J : Type} [Field E] [NumberField E] [Field J] [NumberField J]

theorem unique_prime (base : finrank ℚ E ≤ 2) {p : ℕ} (pr : p.Prime)
    (hi : ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ) :
    Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)) := by
  classical
  let I := Ideal.span {(p:ℤ)}
  have hp := Nat.prime_iff_prime_int.mp pr
  let : I.IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (by simp [pr.ne_zero])
  let : I.IsPrime := (inferInstance : I.IsMaximal).isPrime
  let : Fintype (I.primesOver (𝓞 E)) := (Algebra.QuasiFinite.finite_primesOver I).fintype
  have mass := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 E)
  rw [IsFractionRing.finrank_eq ℤ ℚ (𝓞 E) E] at base
  have le : (∑ _ : I.primesOver (𝓞 E), (2:ℕ)) ≤ finrank ℤ (𝓞 E) := by
    rw [← mass]
    apply Finset.sum_le_sum
    intro P _
    exact (hi _ P.property).trans (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ℤ P.val))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at le
  apply Fintype.card_le_one_iff_subsingleton.mp
  exact (show Fintype.card (I.primesOver (𝓞 E)) ≤ 1 by omega)

theorem transfer_residue [Algebra E J] [IsGalois E J] {p : ℕ}
    (uniq : Subsingleton ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)))
    (Q P : Ideal (𝓞 J)) [Q.IsPrime] [P.IsPrime]
    [Q.LiesOver (Ideal.span {(p:ℤ)})] [P.LiesOver (Ideal.span {(p:ℤ)})] :
    Q.inertiaDeg ℤ = P.inertiaDeg ℤ := by
  let B := Q.under (𝓞 E)
  let C := P.under (𝓞 E)
  let : Q.LiesOver B := ⟨rfl⟩
  let : P.LiesOver C := ⟨rfl⟩
  have eq : B = C := congrArg Subtype.val (uniq.elim
    ⟨B,inferInstance,Ideal.LiesOver.tower_bot Q B _⟩
    ⟨C,inferInstance,Ideal.LiesOver.tower_bot P C _⟩)
  let : P.LiesOver B := eq.symm ▸ (inferInstance : P.LiesOver C)
  let : MulSemiringAction Gal(J/E) (𝓞 J) := IsIntegralClosure.MulSemiringAction (𝓞 E) E J (𝓞 J)
  let := IsGaloisGroup.of_isFractionRing Gal(J/E) (𝓞 E) (𝓞 J) E J
  rw [Ideal.inertiaDeg_tower (R := ℤ) B Q, Ideal.inertiaDeg_tower (R := ℤ) B P,
    ← Ideal.inertiaDegIn_eq_inertiaDeg B Q Gal(J/E), ← Ideal.inertiaDegIn_eq_inertiaDeg B P Gal(J/E)]

end SawinTower
end

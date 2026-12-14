import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart3B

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
/-! Pass to a fixed field of bounded index, retaining the requested local conditions. -/
namespace SawinTower
open NumberField Module
open scoped NumberField
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]

theorem unramified_below (h : differentIdeal (𝓞 E) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 E) (𝓞 F) = ⊤ := by
  let : IsScalarTower (𝓞 E) (𝓞 F) (𝓞 L) := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply E F L (x:E))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 E) (𝓞 F) (𝓞 L)] at h
  apply (Ideal.map_eq_top_iff (algebraMap (𝓞 F) (𝓞 L)) (FaithfulSMul.algebraMap_injective _ _)
    (Algebra.IsIntegral.isIntegral (R := 𝓞 F))).mp
  exact top_unique (h.ge.trans Ideal.mul_le_right)

omit [Algebra E F] [IsScalarTower E F L] in
theorem rank_compare (sm : finrank E L < finrank F L) : finrank ℚ F < finrank ℚ E := by
  by_contra! le
  have h := (Nat.mul_le_mul_right (finrank E L) le).trans_lt
    (Nat.mul_lt_mul_of_pos_left sm (finrank_pos (R := ℚ) (M := F)))
  rw [Module.finrank_mul_finrank,Module.finrank_mul_finrank] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 1600000 in
theorem sieve [IsGalois E L] [IsTotallyReal L] (base : finrank ℚ E ≤ 2)
    (S : List ℕ) (pr : ∀ p ∈ S, p.Prime)
    (inert : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 E), 2 ≤ P.inertiaDeg ℤ)
    (small : ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 F), P.inertiaDeg ℤ ≤ 2)
    (pg : IsPGroup 2 Gal(L/E)) (unram : differentIdeal (𝓞 E) (𝓞 L) = ⊤)
    (central : ∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E))
    (large : 2^S.length < finrank F L) :
    ∃ (J : Type) (_ : Field J) (_ : NumberField J) (_ : IsTotallyReal J)
      (_ : Algebra E J) (_ : IsGalois E J) (_ : F →ₐ[E] J),
      finrank ℚ F < finrank ℚ J ∧ IsPGroup 2 Gal(J/E) ∧ differentIdeal (𝓞 E) (𝓞 J) = ⊤ ∧
      ∀ p ∈ S, ∀ P ∈ (Ideal.span {(p:ℤ)}).primesOver (𝓞 J), P.inertiaDeg ℤ ≤ 2 := by
  classical
  let : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
  let ρ := AlgEquiv.restrictScalarsHom E (S:=F) (A:=L)
  let R : ℕ → Gal(L/E) → Prop := fun p g =>
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(p:ℤ)}) ∧
      ∃ (σ : Gal(L/F)) (n : ℕ), ρ σ = g ∧ 1 < n ∧ n ≤ p^2 ∧
        ∀ x : 𝓞 L, ∃ u : 𝓞 L, (u:L) = σ (x:L) ∧ u - x^n ∈ Q
  have choose : ∀ p ∈ S, ∃ g ∈ ρ.range, g ∈ Subgroup.center Gal(L/E) ∧ g^2 = 1 ∧ R p g := by
    intro p hp
    have pp := Nat.prime_iff_prime_int.mp (pr p hp)
    let : (Ideal.span {(p:ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime pp.ne_zero).mpr pp).isMaximal (by simp [(pr p hp).ne_zero])
    obtain ⟨Q,mQ,lQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) (Ideal.span {(p:ℤ)})
    obtain ⟨σ,n,pos,bnd,frob⟩ := frobenius_lift (pr p hp) Q (small p hp)
    exact ⟨ρ σ,⟨σ,rfl⟩,(central σ).2,by rw [← map_pow,(central σ).1,map_one],
      Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩
  obtain ⟨H,le,hc,size,places⟩ := collect ρ.range R S choose
  let J := IntermediateField.fixedField H
  let : H.Normal := central_normal hc
  let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
  let : NumberField J := NumberField.of_module_finite E J
  let : IsTotallyReal J := IsTotallyReal.of_algebra J L
  have fix (x : F) : algebraMap F L x ∈ J := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro g hg
    obtain ⟨σ,rfl⟩ := le hg
    exact σ.commutes x
  let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
  have cmp : finrank J L < finrank F L := by
    rw [show finrank J L = Nat.card H from IntermediateField.finrank_fixedField_eq_card H]
    exact size.trans_lt large
  refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,φ,
    rank_compare cmp,pg.of_surjective (AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L))
      (AlgEquiv.restrictNormalHom_surjective L),unramified_below (F:=J) unram,?_⟩
  intro p hp P hP
  let : P.IsPrime := hP.1
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  obtain ⟨g,hg,Q,mQ,lQ,σ,n,rfl,pos,bnd,frob⟩ := places p hp
  let B := Q.under (𝓞 J)
  let : Q.LiesOver B := ⟨rfl⟩
  let : B.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q B _
  rw [transfer_residue (unique_prime base (pr p hp) (inert p hp)) P B]
  exact small_fixed_residue (J:=J) (pr p hp) Q σ pos bnd frob fun x =>
    (IntermediateField.mem_fixedField_iff H _).mp x.property _ hg

end SawinTower
end

section
/-! The only input still needed is a finite central extension bound.
It has no splitting constraints and does not assume an infinite tower. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def CentralLift : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      (∀ σ : Gal(L/F), σ^2 = 1 ∧ σ.restrictScalars E ∈ Subgroup.center Gal(L/E)) ∧
      2^(hTwo Gal(F/E)) ≤ 2^(hOne Gal(F/E)+2) * finrank F L

theorem step_of_central (supply : CentralLift) : FiniteStep := by
  intro E F _ _ _ _ _ _ _ _ base pg ur S _ pr inert small excess
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,central,size⟩ := supply E F base pg ur
  apply sieve base S (fun p hp => (pr p hp).1) inert small pL uL central
  by_contra! le
  have cmp := size.trans (Nat.mul_le_mul_left _ le)
  rw [← pow_add] at cmp
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp
  omega

theorem from_central (supply : CentralLift) :
    Erdos90.SawinExplicitStatement :=
  SawinFinite.from_tower (of_finite_step (step_of_central supply))

end SawinTower
end

section
/-! The finite inflation–restriction dimension formula, using ordinary
inhomogeneous cochains. Primitives need not be normalized at the identity. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J]

theorem boundary_ker (G : Type) [Group G] : (boundary G).ker = characters G := by
  ext b
  rw [mem_ker]
  change boundary G b = 0 ↔ ∀ g h, b (g*h) = b g + b h
  constructor
  · intro eq x y
    have h : b y - b (x*y) + b x = 0 := congrFun eq (x,y)
    linear_combination -h
  intro h
  ext ⟨x,y⟩
  change b y - b (x*y) + b x = 0
  rw [h]
  abel

theorem boundary_sub (G : Type) [Group G] : (boundary G).range ≤ twoCycles G := by
  rintro _ ⟨b,rfl⟩ x y z
  simp only [boundary,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc]
  abel

theorem cochain_dim (G : Type) [Group G] [Finite G] :
    hTwo G + finrank K (G → K) = finrank K (twoCycles G) + hOne G := by
  have h := map_dim (boundary G).range.mkQ (twoCycles G)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (boundary_sub G)] at h
  have p := (boundary G).finrank_range_add_finrank_ker
  rw [boundary_ker] at p
  unfold hTwo hOne
  omega

variable (π : J →* G)

def pull : (G × G → K) →ₗ[K] (J × J → K) where
  toFun c q := c (π q.1,π q.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def inflated := (twoCycles G).map (pull π)
def inflationRank := finrank K ((inflated π).map (boundary J).range.mkQ)
def primitives := (inflated π).comap (boundary J)

theorem pull_injective (sur : Function.Surjective π) : Function.Injective (pull π) := by
  intro a b eq
  ext ⟨x,y⟩
  obtain ⟨u,rfl⟩ := sur x
  obtain ⟨v,rfl⟩ := sur y
  exact congrFun eq (u,v)

theorem inflation_dimension [Finite G] [Finite J] (sur : Function.Surjective π) :
    inflationRank π + finrank K (primitives π) = finrank K (twoCycles G) + hOne J := by
  have h := map_dim (pull π) (twoCycles G)
  rw [LinearMap.ker_eq_bot.mpr (pull_injective π sur),inf_eq_right.mpr bot_le,finrank_bot,add_zero] at h
  have i := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at i
  have l : (boundary J).ker ≤ primitives π := by
    intro x hx
    change boundary J x ∈ inflated π
    rw [mem_ker.mp hx]
    exact zero_mem _
  have j := map_dim (boundary J) (primitives π)
  rw [inf_eq_right.mpr l,boundary_ker] at j
  have e : (primitives π).map (boundary J) = inflated π ⊓ (boundary J).range := by
    rw [primitives,Submodule.map_comap_eq,inf_comm]
  rw [e] at j
  change finrank K (inflated π) = _ at h
  unfold hOne inflationRank
  omega

theorem prim_rule (b : primitives π) (x y : J) (hy : π y = 1) :
    b.val (x*y) = b.val x + (b.val y - b.val 1) ∧
    b.val (y*x) = b.val x + (b.val y - b.val 1) := by
  obtain ⟨c,_,eq⟩ := (show boundary J b.val ∈ inflated π from b.property)
  have h (u v : J) : c (π u,π v) = b.val v - b.val (u*v) + b.val u := congrFun eq (u,v)
  have a := h x y
  have d := h y x
  have i := h x 1
  have j := h 1 x
  rw [hy] at a d
  rw [map_one,mul_one] at i
  rw [map_one,one_mul] at j
  constructor
  · linear_combination a - i
  · linear_combination d - j

end SawinGS

end
end

section
/-! The restriction of primitives to the kernel cuts out a central
elementary quotient. Its dimension accounts for the full inflation loss. -/
noncomputable section
namespace SawinGS
open Module LinearMap
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def evaluateN (n : π.ker) : Dual K (primitives π) where
  toFun b := b.val n.val - b.val 1
  map_add' := by
    intro b c
    change b.val _ + c.val _ - (b.val _ + c.val _) = _
    abel
  map_smul' := by
    intro a b
    exact (mul_sub a (b.val n.val) (b.val 1)).symm

theorem eval_mul (m n : π.ker) : evaluateN π (m*n) = evaluateN π m + evaluateN π n := by
  ext b
  change b.val (m.val*n.val) - b.val 1 = (b.val m.val - b.val 1) + (b.val n.val - b.val 1)
  rw [(prim_rule π b m.val n.val n.property).1]
  abel

theorem eval_identity : evaluateN π 1 = 0 := by
  ext b
  exact sub_self (b.val 1)

def evalSpace : Submodule K (Dual K (primitives π)) :=
  { carrier := Set.range (evaluateN π), add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,eval_mul π x y⟩
    zero_mem' := ⟨1,eval_identity π⟩
    smul_mem' := by
      rintro a _ ⟨n,rfl⟩
      rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a with rfl|rfl
      · rw [zero_smul]; exact ⟨1,eval_identity π⟩
      rw [one_smul]
      exact ⟨n,rfl⟩ }

def evaluateHom : π.ker →* Multiplicative (evalSpace π) where
  toFun n := Multiplicative.ofAdd ⟨evaluateN π n,⟨n,rfl⟩⟩
  map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (eval_identity π))
  map_mul' m n := congrArg Multiplicative.ofAdd (Subtype.ext (eval_mul π m n))

theorem eval_surj : Function.Surjective (evaluateHom π) := by
  intro x
  obtain ⟨n,hn⟩ := x.toAdd.property
  exact ⟨n,congrArg Multiplicative.ofAdd (Subtype.ext hn : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = x.toAdd)⟩

theorem annihilator_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    finrank K (evalSpace π).dualCoannihilator ≤ finrank K (G → K) := by
  classical
  let s := Function.surjInv sur
  have sec (x : G) : π (s x) = x := Function.surjInv_eq sur x
  let f : (evalSpace π).dualCoannihilator →ₗ[K] (G → K) :=
    { toFun := fun b x => b.val.val (s x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  have hker : f.ker = ⊥ := by
    apply bot_unique
    intro b hb
    apply Subtype.ext
    apply Subtype.ext
    ext x
    let y := s (π x)
    let n : π.ker := ⟨y⁻¹*x, by rw [MonoidHom.mem_ker,map_mul,map_inv,show π y = π x from sec _,inv_mul_cancel]⟩
    have z : b.val.val n.val - b.val.val 1 = 0 :=
      (Submodule.mem_dualCoannihilator _).mp b.property _ (show evaluateN π n ∈ evalSpace π from ⟨n,rfl⟩)
    have hy : b.val.val y = 0 := congrFun (mem_ker.mp hb) (π x)
    have h := (prim_rule π b.val y n.val n.property).1
    rw [show y * n.val = x from mul_inv_cancel_left y x,hy,z,add_zero] at h
    exact h
  intro a b hab
  have hz : f (a + (-1 : K) • b) = 0 := by
    rw [f.map_add, f.map_smul, hab, neg_one_smul, add_neg_cancel]
  have hm : a + (-1 : K) • b ∈ f.ker := hz
  have hzero : a + (-1 : K) • b = 0 := by
    simpa only [hker, Submodule.mem_bot] using hm
  rw [show (-1 : K) = 1 by decide, one_smul] at hzero
  have hb : b + b = 0 := by
    rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
  calc
    a = a + (b + b) := by rw [hb, add_zero]
    _ = b := by rw [← add_assoc, hzero, zero_add]

theorem five_term_bound [Finite G] [Finite J] (sur : Function.Surjective π) :
    hTwo G + hOne J ≤ hOne G + inflationRank π + finrank K (evalSpace π) := by
  have h := cochain_dim G
  have e := inflation_dimension π sur
  have a := annihilator_bound π sur
  have f := Subspace.finrank_add_finrank_dualCoannihilator_eq (evalSpace π)
  omega

end SawinGS

end
end

section
/-! The common kernel of the restricted primitives is normal. Factoring
it out turns the kernel of the original map into a central elementary group. -/
noncomputable section
namespace SawinGS
open Module
variable {G J : Type} [Group G] [Group J] (π : J →* G)

def cut : Subgroup J := (evaluateHom π).ker.map π.ker.subtype

theorem cut_le : cut π ≤ π.ker := by
  rintro x ⟨n,_,rfl⟩
  exact n.property

theorem cut_iff (n : π.ker) : n.val ∈ cut π ↔ evaluateN π n = 0 := by
  constructor
  · rintro ⟨m,hm,e⟩
    have eq : m = n := Subtype.ext e
    subst m
    exact congrArg (fun u : Multiplicative (evalSpace π) => u.toAdd.val)
      (MonoidHom.mem_ker.mp hm)
  intro h
  refine ⟨n,MonoidHom.mem_ker.mpr ?_,rfl⟩
  exact congrArg Multiplicative.ofAdd (Subtype.ext h : (⟨evaluateN π n,⟨n,rfl⟩⟩ : evalSpace π) = 0)

theorem cut_sq (x : J) (h : π x = 1) : x^2 ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  rw [sq]
  apply (cut_iff π (n*n)).mpr
  rw [eval_mul]
  ext b
  change evaluateN π n b + evaluateN π n b = 0
  rw [← two_mul,show (2:K) = 0 by decide,zero_mul]

theorem conj_eval (g : J) (n : π.ker) :
    ∃ m : π.ker, m.val = g*n.val*g⁻¹ ∧ evaluateN π m = evaluateN π n := by
  let m : π.ker := ⟨g*n.val*g⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,mul_one,mul_inv_cancel]⟩
  refine ⟨m,rfl,?_⟩
  ext b
  have l := (prim_rule π b g n.val n.property).1
  have r := (prim_rule π b g m.val m.property).2
  rw [show m.val*g = g*n.val from inv_mul_cancel_right _ _] at r
  exact add_left_cancel (r.symm.trans l)

theorem cut_normal : (cut π).Normal := by
  constructor
  intro x hx g
  let n : π.ker := ⟨x,cut_le π hx⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹ ∈ cut π
  rw [← he,cut_iff,ev,← cut_iff]
  exact hx

theorem cut_comm (g x : J) (h : π x = 1) : g*x*g⁻¹*x⁻¹ ∈ cut π := by
  let n : π.ker := ⟨x,h⟩
  obtain ⟨m,he,ev⟩ := conj_eval π g n
  change g*n.val*g⁻¹*n.val⁻¹ ∈ cut π
  rw [← he]
  apply (cut_iff π (m*n⁻¹)).mpr
  rw [eval_mul,ev,← eval_mul,mul_inv_cancel,eval_identity]

theorem cut_card [Finite J] :
    Nat.card π.ker = 2^finrank K (evalSpace π) * Nat.card (cut π) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective (G:=↥π.ker)
    (H:=Multiplicative (evalSpace π)) (evaluateHom π) (eval_surj π)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (evaluateHom π).ker,
    Nat.card_congr e.toEquiv,cut,Subgroup.card_map_of_injective π.ker.subtype_injective]
  change Nat.card (evalSpace π) * _ = _
  rw [Module.natCard_eq_pow_finrank (K := K),Nat.card_eq_fintype_card,ZMod.card]

theorem quotient_bound [Finite J] [Finite G] (sur : Function.Surjective π)
    (small : inflationRank π ≤ hOne J + 2) :
    2^hTwo G * Nat.card (cut π) ≤ 2^(hOne G + 2) * Nat.card π.ker := by
  have f := five_term_bound π sur
  rw [cut_card,← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end SawinGS

end
end

section
/-! Descend an arbitrary finite inflation witness to a central elementary extension. -/
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def InflationBound : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) ≤ hOne Gal(L/E) + 2

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F] [IsGalois E L]

theorem restriction_card :
    Nat.card (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)).ker = finrank F L := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let e := QuotientGroup.quotientKerEquivOfSurjective π (AlgEquiv.restrictNormalHom_surjective L)
  have eq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
  rw [Nat.card_congr e.toEquiv,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank E F L] at eq
  exact Nat.eq_of_mul_eq_mul_left finrank_pos eq.symm

theorem restrict_iff (σ : Gal(L/E)) :
    AlgEquiv.restrictNormalHom F σ = 1 ↔ ∀ x : F, σ (algebraMap F L x) = algebraMap F L x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ F x]
    change algebraMap F L ((AlgEquiv.restrictNormalHom F σ) x) = _
    rw [h]; rfl
  intro h
  ext x
  apply (algebraMap F L).injective
  exact (AlgEquiv.restrictNormal_commutes σ F x).trans (h x)

theorem central_of_cut {G A B : Type} [Group G] [Group A] [Group B]
    (π : A →* G) (ρ : A →* B) (sur : Function.Surjective ρ) (sub : cut π ≤ ρ.ker)
    (x : A) (hx : π x = 1) : (ρ x)^2 = 1 ∧ ρ x ∈ Subgroup.center B := by
  constructor
  · rw [← map_pow]
    exact sub (cut_sq π x hx)
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g,rfl⟩ := sur y
  have eq : ρ (g*x*g⁻¹*x⁻¹) = 1 := sub (cut_comm π g x hx)
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [commutatorElement_def]
  simpa only [map_mul,map_inv] using eq

set_option maxHeartbeats 1800000 in
theorem central_of_inflation (supply : InflationBound) : CentralLift := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,small⟩ := supply E F base pg ur
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let H := cut π
  let : H.Normal := cut_normal π
  let J := IntermediateField.fixedField H
  let : NumberField J := NumberField.of_module_finite E J
  let : IsTotallyReal J := IsTotallyReal.of_algebra J L
  let : IsGalois E J := IsGalois.of_fixedField_normal_subgroup H
  have fix (x : F) : algebraMap F L x ∈ J := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    intro σ hσ
    exact (restrict_iff (F:=F) σ).mp (cut_le π hσ) x
  let φ : F →ₐ[E] J := (IsScalarTower.toAlgHom E F L).codRestrict J.toSubalgebra fix
  let : Algebra F J := φ.toRingHom.toAlgebra
  let : IsScalarTower E F J := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let : IsScalarTower F J L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρ := AlgEquiv.restrictNormalHom J (F:=E) (K₁:=L)
  have sur : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective L
  refine ⟨J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,pL.of_surjective ρ sur,unramified_below (F:=J) uL,?_,?_⟩
  · intro σ
    obtain ⟨x,hx⟩ := sur (σ.restrictScalars E)
    have hπ : π x = 1 := by
      apply (restrict_iff (F:=F) x).mpr
      intro y
      rw [IsScalarTower.algebraMap_apply F J L,← AlgEquiv.restrictNormal_commutes x J]
      change algebraMap J L (ρ x (algebraMap F J y)) = _
      rw [hx]
      exact congrArg (algebraMap J L) (σ.commutes y)
    have sub : H ≤ ρ.ker := by
      intro τ ht
      apply (restrict_iff (F:=J) τ).mpr
      exact fun y => (IntermediateField.mem_fixedField_iff H _).mp y.property τ ht
    have h := central_of_cut π ρ sur sub x hπ
    rw [hx] at h
    refine ⟨?_,h.2⟩
    apply AlgEquiv.restrictScalars_injective E
    exact (map_pow (AlgEquiv.restrictScalarsHom E (S:=F) (A:=J)) σ 2).trans h.1
  have h := quotient_bound π (AlgEquiv.restrictNormalHom_surjective L) small
  have rank : Nat.card (cut π) = finrank J L := (IntermediateField.finrank_fixedField_eq_card H).symm
  rw [rank,show Nat.card π.ker = finrank F L from restriction_card (E:=E),
    ← Module.finrank_mul_finrank F J L,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h finrank_pos

theorem from_inflation (h : InflationBound) :
    Erdos90.SawinExplicitStatement :=
  from_central (central_of_inflation h)

end SawinTower
end

section
/-! Killing one nonzero class strictly drops the inflation rank. -/
namespace SawinGS
open Module LinearMap
variable {G J U : Type} [Group G] [Group J] [Group U]
  (π : J →* G) (ρ : U →* J)

theorem inflated_cycles : inflated π ≤ twoCycles J := by
  rintro _ ⟨c,hc,rfl⟩ x y z
  simpa only [pull,coe_mk,AddHom.coe_mk,map_mul] using hc (π x) (π y) (π z)

theorem pull_boundary (c : J × J → K) (hc : c ∈ (boundary J).range) :
    pull ρ c ∈ (boundary U).range := by
  obtain ⟨b,rfl⟩ := hc
  refine ⟨b ∘ ρ,?_⟩
  ext ⟨x,y⟩
  change b (ρ y) - b (ρ (x*y)) + b (ρ x) = b (ρ y) - b (ρ x*ρ y) + b (ρ x)
  rw [map_mul]

theorem strict_drop [Finite J] [Finite U] (c : J × J → K)
    (hc : c ∈ inflated π) (ne : c ∉ (boundary J).range) (kill : pull ρ c ∈ (boundary U).range) :
    inflationRank (π.comp ρ) < inflationRank π := by
  let f := (boundary U).range.mkQ.comp (pull ρ)
  have h : inflated (π.comp ρ) = (inflated π).map (pull ρ) := by
    rw [inflated,inflated,← Submodule.map_comp]
    rfl
  have hlt : inflated π ⊓ (boundary J).range < inflated π ⊓ f.ker := by
    constructor
    · rintro x ⟨hx,bx⟩
      exact ⟨hx,(Submodule.Quotient.mk_eq_zero _).mpr (pull_boundary ρ x bx)⟩
    intro le
    exact ne (le (show c ∈ inflated π ⊓ f.ker from ⟨hc,(Submodule.Quotient.mk_eq_zero _).mpr kill⟩)).2
  have d := Submodule.finrank_lt_finrank_of_lt hlt
  have a := map_dim f (inflated π)
  have b := map_dim (boundary J).range.mkQ (inflated π)
  rw [Submodule.ker_mkQ] at b
  unfold inflationRank
  rw [h,← Submodule.map_comp]
  change finrank K ((inflated π).map f) < _
  omega

end SawinGS

namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def SingleLift : Prop :=
  ∀ (E F : Type) [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra E F] [IsGalois E F],
    finrank ℚ E ≤ 2 → IsPGroup 2 Gal(F/E) → differentIdeal (𝓞 E) (𝓞 F) = ⊤ →
    ∀ V : Submodule K (Gal(F/E) × Gal(F/E) → K), V ≤ twoCycles Gal(F/E) →
    hOne Gal(F/E) + 2 < finrank K (V.map (boundary Gal(F/E)).range.mkQ) →
    ∃ c ∈ V, c ∉ (boundary Gal(F/E)).range ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range

theorem inflation_of_single (step : SingleLift) : InflationBound := by
  intro E F _ _ _ _ _ _ _ _ base pg ur
  let attainable : ℕ → Prop := fun n =>
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra E L) (_ : Algebra F L) (_ : IsScalarTower E F L) (_ : IsGalois E L),
      IsPGroup 2 Gal(L/E) ∧ differentIdeal (𝓞 E) (𝓞 L) = ⊤ ∧
      inflationRank (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) = n
  classical
  have ex : ∃ n, attainable n := ⟨_,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,pg,ur,rfl⟩
  obtain ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,rank⟩ := Nat.find_spec ex
  refine ⟨L,fL,nL,rL,aL,bL,tL,gL,pL,uL,?_⟩
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  by_contra! h
  obtain ⟨c,hc,ne,U,fU,nU,rU,aU,bU,tU,gU,pU,uU,kill⟩ :=
    step E L base pL uL (inflated π) (inflated_cycles π) h
  let ρ := AlgEquiv.restrictNormalHom L (F:=E) (K₁:=U)
  let : Algebra F U := ((algebraMap L U).comp (algebraMap F L)).toAlgebra
  let : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E F U := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply E L U, IsScalarTower.algebraMap_apply E F L]
    rfl
  have eq : AlgEquiv.restrictNormalHom F (F:=E) (K₁:=U) = π.comp ρ := by
    ext σ x
    apply (algebraMap F U).injective
    refine (AlgEquiv.restrictNormal_commutes σ F x).trans ?_
    rw [IsScalarTower.algebraMap_apply F L U,IsScalarTower.algebraMap_apply F L U]
    exact ((congrArg (algebraMap L U) (AlgEquiv.restrictNormal_commutes (ρ σ) F x)).trans
      (AlgEquiv.restrictNormal_commutes σ L (algebraMap F L x))).symm
  have m : attainable (inflationRank (π.comp ρ)) :=
    ⟨U,fU,nU,rU,aU,inferInstance,inferInstance,gU,pU,uU,by rw [eq]⟩
  exact (Nat.find_min ex ((strict_drop π ρ c hc ne kill).trans_eq rank)) m

end SawinTower
end

section
/-! A square root trivializes a cocycle when its conjugates differ by
the squares of the prescribed factors. -/
noncomputable section
namespace SawinTower
open NumberField Module SawinGS
open scoped NumberField

def paritySign (F : Type) [Field F] (a : K) : F := if a = 0 then 1 else -1

variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra E F] [Algebra E L] [Algebra F L] [IsScalarTower E F L]
  [IsGalois E F]

theorem sign_map {A B : Type} [Field A] [Field B] (f : A →+* B) (a : K) :
    f (paritySign A a) = paritySign B a := by
  unfold paritySign
  split <;> simp

theorem sign_equation (x y z t : K)
    (h : paritySign L z = paritySign L x * paritySign L y * paritySign L t) :
    y - z + x = t := by
  have cases2 : ∀ a : K, a = 0 ∨ a = 1 := by decide
  have ne : (1:L) ≠ -1 := by
    intro he
    have : (2:L) = 0 := by linear_combination he
    exact two_ne_zero this
  rcases cases2 x with rfl|rfl <;> rcases cases2 y with rfl|rfl <;>
    rcases cases2 z with rfl|rfl <;> rcases cases2 t with rfl|rfl <;>
    first | decide | simp [paritySign,ne,Ne.symm ne] at h

theorem sign_exists {a b : L} (h : a^2 = b^2) : ∃ t : K, a = paritySign L t * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨0,by simp [paritySign,h]⟩
  · exact ⟨1,by simp [paritySign,h]⟩

theorem kill_by_square_root (c : Gal(F/E) × Gal(F/E) → K) (b : Gal(F/E) → F)
    (y : F) (nz : y ≠ 0) (sq : ∀ σ : Gal(F/E), σ y = (b σ)^2 * y)
    (cob : ∀ σ τ : Gal(F/E), b σ * σ (b τ) = paritySign F (c (σ,τ)) * b (σ*τ))
    (z : L) (hz : z^2 = algebraMap F L y) :
    pull (AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)) c ∈ (boundary Gal(L/E)).range := by
  let π := AlgEquiv.restrictNormalHom F (F:=E) (K₁:=L)
  let B := fun σ : Gal(L/E) => algebraMap F L (b (π σ))
  have zne : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hz
    exact nz ((map_eq_zero_iff _ (algebraMap F L).injective).mp hz.symm)
  have eq (σ : Gal(L/E)) (x : F) : σ (algebraMap F L x) = algebraMap F L ((π σ) x) :=
    (AlgEquiv.restrictNormal_commutes σ F x).symm
  have ev (σ : Gal(L/E)) : ∃ a : K, σ z = paritySign L a * (B σ*z) := by
    apply sign_exists
    rw [← map_pow,hz,eq,sq,map_mul,map_pow,mul_pow,hz]
  choose a ha using ev
  refine ⟨a,?_⟩
  ext ⟨σ,τ⟩
  apply sign_equation (L:=L) (a σ) (a τ) (a (σ*τ)) (c (π σ,π τ))
  have nzB : B (σ*τ) * z ≠ 0 := by
    intro h
    have h' := ha (σ*τ)
    rw [h,mul_zero] at h'
    exact zne ((map_eq_zero_iff _ (σ*τ).injective).mp h')
  have hb : B σ * σ (B τ) = paritySign L (c (π σ,π τ)) * B (σ*τ) := by
    unfold B
    rw [eq,← map_mul,cob,map_mul,sign_map,map_mul π]
  apply mul_right_cancel₀ nzB
  rw [← ha,AlgEquiv.mul_apply,ha τ,map_mul,show σ (paritySign L (a τ)) = _ from
      sign_map σ.toRingEquiv.toRingHom (a τ),map_mul,ha σ]
  linear_combination paritySign L (a σ) * paritySign L (a τ) * z * hb

end SawinTower

end
end

section
/-! An integral quadratic equation of unit discriminant at each finite
prime suffices. Its trace need not vanish, including in characteristic two. -/
namespace SawinTower
open NumberField Module Polynomial
open scoped NumberField
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

def GoodRoot (y : F) : Prop :=
  (∀ φ : F →+* ℂ, 0 ≤ (φ y).re) ∧
  ∀ P : Ideal (𝓞 F), P.IsMaximal → ∃ (a b : 𝓞 F) (v : F),
    v^2*y = ((a^2 - 4*b : 𝓞 F) : F) ∧ a^2 - 4*b ∉ P

theorem root_real [IsTotallyReal F] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    IsTotallyReal L := by
  refine IsTotallyReal.mk fun w => InfinitePlace.isReal_iff.mpr ?_
  rw [NumberField.ComplexEmbedding.isReal_iff]
  let φ := InfinitePlace.embedding w
  let f := φ.comp (algebraMap F L)
  have hf := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal f)
  have fixed (t : F) : starRingEnd ℂ (φ (algebraMap F L t)) = φ (algebraMap F L t) :=
    RingHom.congr_fun hf t
  have he : (φ z)^2 = f y := by rw [← map_pow,hz]; rfl
  have h0 : (f y).im = 0 := Complex.conj_eq_iff_im.mp (fixed y)
  have re := congrArg Complex.re he
  have im := (congrArg Complex.im he).trans h0
  simp only [sq,Complex.mul_re,Complex.mul_im] at re im
  have hz' : starRingEnd ℂ (φ z) = φ z := by
    apply Complex.conj_eq_iff_im.mpr
    rcases mul_eq_zero.mp (show (φ z).re * (φ z).im = 0 by linarith) with h|h
    · nlinarith [good.1 f]
    exact h
  refine RingHom.ext fun x => ?_
  change starRingEnd ℂ (φ x) = φ x
  have mem : x ∈ Algebra.adjoin F {z} := by rw [gen]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem t ht => rw [Set.mem_singleton_iff.mp ht]; exact hz'
  | algebraMap t => exact fixed t
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

theorem integral_half (a b : 𝓞 F) (u : L)
    (hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)) :
    IsIntegral ℤ ((algebraMap F L (a:F) + u)/2) := by
  let t := (algebraMap F L (a:F) + u)/2
  have hi : IsIntegral (𝓞 F) t := by
    refine ⟨(X^2 - (C a*X - C b) : (𝓞 F)[X]),?_,?_⟩
    · apply monic_X_pow_sub
      apply lt_of_le_of_lt (degree_sub_le _ _)
      exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num))
        (lt_of_le_of_lt degree_C_le (by norm_num))
    change aeval t (X^2 - (C a*X - C b) : (𝓞 F)[X]) = 0
    simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C]
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F L,IsScalarTower.algebraMap_apply (𝓞 F) F L]
    change u^2 = algebraMap F L ((a:F)^2 - 4*(b:F)) at hu
    rw [map_sub,map_mul,map_pow,map_ofNat] at hu
    change t^2 - (algebraMap F L (a:F)*t - algebraMap F L (b:F)) = 0
    unfold t
    linear_combination hu / 4
  exact isIntegral_trans t hi

theorem root_unramified [IsGalois F L] {y : F} (good : GoodRoot y) (z : L)
    (hz : z^2 = algebraMap F L y) (gen : Algebra.adjoin F {z} = ⊤) :
    differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
  apply trivial_inertia_unramified
  intro P _ σ inertia
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top gen
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  change σ z = z
  have s : (σ z)^2 = z^2 := by rw [← map_pow,hz,σ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with h|h
  · exact h
  let Q := P.under (𝓞 F)
  let : P.LiesOver Q := ⟨rfl⟩
  obtain ⟨a,b,v,eq,unit⟩ := good.2 Q (Ideal.IsMaximal.under (𝓞 F) P)
  let u := algebraMap F L v * z
  have hu : u^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F) := by
    unfold u
    rw [mul_pow,hz,← map_pow,← map_mul,eq]
  obtain ⟨w,hw,ew⟩ := inertia ⟨_,integral_half a b u hu⟩
  have flip : σ u = -u := by unfold u; rw [map_mul,σ.commutes,h,mul_neg]
  have val : (w:L) = -u := by
    change (w:L) = σ ((algebraMap F L (a:F) + u)/2) - (algebraMap F L (a:F) + u)/2 at ew
    rw [ew,map_div₀,map_add,map_ofNat,σ.commutes,flip]
    ring
  have eqw : w^2 = algebraMap (𝓞 F) (𝓞 L) (a^2 - 4*b) := by
    apply Subtype.ext
    change (w:L)^2 = algebraMap F L ((a^2 - 4*b : 𝓞 F) : F)
    rw [val,neg_sq,hu]
  apply False.elim
  apply unit
  rw [Ideal.mem_of_liesOver P Q,← eqw,sq]
  exact P.mul_mem_left _ hw

end SawinTower
end

import Mathlib
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.RingT
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.Section7

/-!
Counterexample to Jacobson's conjecture for left- and right-Noetherian rings,
following Jason Fang and Jason Bell, A counterexample to Jacobson's conjecture,
arXiv:2612.17947 (Dec 11, 2026).

This top-level module implements Section 5 (the cyclic right T-module B = T / I_T
and Proposition 5.1), assembles the CounterexampleInput structure from Sections 3-6,
and invokes Section 7 to refute Jacobson's conjecture.
-/

namespace JacobsonRefute.Final

open scoped BigOperators
open JacobsonRefute.Helpers
open JacobsonRefute.Alg
open JacobsonRefute.Borel
open JacobsonRefute.Main
open JacobsonRefute.Sec7

noncomputable section

/-! ### Section 5: Right module action of Smash, RingA, and RingT on B -/

/-- Right action of Smash on B: f * (u^ν b) = b * (1 - c_ν t) * τ_ν(f). -/
private def actSmash (f : B) (a : Smash) : B :=
  a.toFinsupp.sum fun ν b => b * (1 - algebraMap ℂ B (cOf ν) * tB) * tau ν f

private lemma actSmash_single (f : B) (ν : HGrp) (b : B) :
    actSmash f (Smash.single ν b) = b * (1 - algebraMap ℂ B (cOf ν) * tB) * tau ν f := by
  unfold actSmash
  rw [Smash.single_toFinsupp, Finsupp.sum_single_index]
  ring

private lemma actSmash_zero_right (f : B) : actSmash f 0 = 0 := by
  unfold actSmash
  simp

private lemma actSmash_add_right (f : B) (a₁ a₂ : Smash) :
    actSmash f (a₁ + a₂) = actSmash f a₁ + actSmash f a₂ := by
  unfold actSmash
  rw [Smash.add_toFinsupp, Finsupp.sum_add_index']
  · intro ν; ring
  · intro ν b₁ b₂; ring

private lemma actSmash_sub_right (f : B) (a₁ a₂ : Smash) :
    actSmash f (a₁ - a₂) = actSmash f a₁ - actSmash f a₂ := by
  have h := actSmash_add_right f (a₁ - a₂) a₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma actSmash_sum_right {ι : Type*} (f : B) (s : Finset ι) (g : ι → Smash) :
    actSmash f (∑ i ∈ s, g i) = ∑ i ∈ s, actSmash f (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [actSmash_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, actSmash_add_right, ih]

private lemma actSmash_zero_left (a : Smash) : actSmash 0 a = 0 := by
  unfold actSmash
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun ν _ => by simp

private lemma actSmash_add_left (f₁ f₂ : B) (a : Smash) :
    actSmash (f₁ + f₂) a = actSmash f₁ a + actSmash f₂ a := by
  unfold actSmash
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_add, mul_add]

private lemma actSmash_smul_left (c : ℂ) (f : B) (a : Smash) :
    actSmash (c • f) a = c • actSmash f a := by
  unfold actSmash
  rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, mul_smul_comm]

private lemma actSmash_smul_right (c : ℂ) (f : B) (a : Smash) :
    actSmash f (c • a) = c • actSmash f a := by
  have h : c • a = ∑ ν ∈ a.toFinsupp.support, Smash.single ν (c • a.toFinsupp ν) := by
    apply Smash.ext; intro ρ
    rw [Smash.toFinsupp_sum]
    change (c • a.toFinsupp) ρ = (∑ ν ∈ a.toFinsupp.support, Finsupp.single ν (c • a.toFinsupp ν)) ρ
    have hsum : ∑ ν ∈ a.toFinsupp.support, Finsupp.single ν (c • a.toFinsupp ν) =
        c • ∑ ν ∈ a.toFinsupp.support, Finsupp.single ν (a.toFinsupp ν) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finsupp.smul_single]
    have hss : (∑ ν ∈ a.toFinsupp.support, Finsupp.single ν (a.toFinsupp ν)) = a.toFinsupp :=
      Finsupp.sum_single a.toFinsupp
    rw [hsum, hss]
  conv_lhs => rw [h]
  conv_rhs => rw [Smash.sum_single a]
  rw [actSmash_sum_right, actSmash_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [actSmash_single, actSmash_single, smul_mul_assoc, smul_mul_assoc]

private lemma actSmash_one (f : B) : actSmash f 1 = f := by
  change actSmash f (Smash.single 0 1) = f
  rw [actSmash_single, cOf_zero, map_zero, zero_mul, sub_zero, mul_one, one_mul, tau_zero_apply]

private lemma actSmash_mul (f : B) (a₁ a₂ : Smash) :
    actSmash f (a₁ * a₂) = actSmash (actSmash f a₁) a₂ := by
  conv_lhs => rw [Smash.sum_single a₁, Smash.sum_single a₂]
  conv_rhs => rw [Smash.sum_single a₁, Smash.sum_single a₂]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, actSmash_sum_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hlin : ∀ (s : Finset HGrp) (g : HGrp → B),
      actSmash (∑ μ ∈ s, g μ) (Smash.single ν (a₂.toFinsupp ν)) =
        ∑ μ ∈ s, actSmash (g μ) (Smash.single ν (a₂.toFinsupp ν)) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [actSmash_zero_left]
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, actSmash_add_left, ih]
  rw [hlin]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Smash.single_mul_single, actSmash_single, actSmash_single, actSmash_single]
  rw [map_mul, map_mul, ← tau_add_apply, add_comm ν μ]
  have hcoc := one_sub_cocycle μ ν
  calc tau ν (a₁.toFinsupp μ) * a₂.toFinsupp ν *
        (1 - algebraMap ℂ B (cOf (μ + ν)) * tB) * tau (μ + ν) f
      = tau ν (a₁.toFinsupp μ) * a₂.toFinsupp ν *
        (tau ν (1 - algebraMap ℂ B (cOf μ) * tB) * (1 - algebraMap ℂ B (cOf ν) * tB)) *
        tau (μ + ν) f := by rw [← hcoc]
    _ = a₂.toFinsupp ν * (1 - algebraMap ℂ B (cOf ν) * tB) *
        (tau ν (a₁.toFinsupp μ) * tau ν (1 - algebraMap ℂ B (cOf μ) * tB) *
        tau (μ + ν) f) := by ring

private lemma actSmash_bEmb (f b : B) : actSmash f (Smash.bEmb b) = f * b := by
  change actSmash f (Smash.single 0 b) = f * b
  rw [actSmash_single, cOf_zero, map_zero, zero_mul, sub_zero, mul_one, tau_zero_apply, mul_comm]

private lemma actSmash_tS (f : B) : actSmash f Smash.tS = f * tB :=
  actSmash_bEmb f tB

private lemma actSmash_xS (f : B) (j : Fin 3) :
    actSmash f (Smash.xS j) = tB * tau (eBasis j) f := by
  rw [Smash.xS_eq_single, actSmash_single, tau_tB_mul]

/-- The ℂ-linear endomorphism of B induced by right action of a ∈ RingA. -/
private def actLinA (a : RingA) : B →ₗ[ℂ] B where
  toFun f := actSmash f a.1
  map_add' f₁ f₂ := actSmash_add_left f₁ f₂ a.1
  map_smul' c f := actSmash_smul_left c f a.1

private def actHomA : RingA →+* (Module.End ℂ B)ᵐᵒᵖ where
  toFun a := MulOpposite.op (actLinA a)
  map_one' := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_one]
    ext f : 1
    exact actSmash_one f
  map_mul' a₁ a₂ := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]
    ext f : 1
    exact actSmash_mul f a₁.1 a₂.1
  map_zero' := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_zero]
    ext f : 1
    exact actSmash_zero_right f
  map_add' a₁ a₂ := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, MulOpposite.unop_add, MulOpposite.unop_op, MulOpposite.unop_op]
    ext f : 1
    exact actSmash_add_right f a₁.1 a₂.1

private lemma actLinA_eq_diffOpLin (a : RingA) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (b : Fin n → B),
      Function.Injective c ∧
      (∀ k, b k ≠ 0) ∧
      (a ≠ 0 → 0 < n) ∧
      (a ∈ S_ore → ∃ k₀ : Fin n, c k₀ = 0 ∧ IsUnit (b k₀) ∧ ∀ k, k ≠ k₀ → ¬ IsUnit (b k)) ∧
      actLinA a = diffOpLin c b := by
  let S := a.1.toFinsupp.support
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let c : Fin S.card → ℂ := fun k => cOf (e k).1
  let b : Fin S.card → B := fun k =>
    a.1.toFinsupp (e k).1 * (1 - algebraMap ℂ B (cOf (e k).1) * tB)
  have hc : Function.Injective c := fun k₁ k₂ h => e.injective (Subtype.ext (cOf_inj h))
  have hb_ne : ∀ k, b k ≠ 0 := fun k => by
    have ha_ne : a.1.toFinsupp (e k).1 ≠ 0 := Finsupp.mem_support_iff.mp (e k).2
    have hu_ne : (1 - algebraMap ℂ B (cOf (e k).1) * tB : B) ≠ 0 :=
      (isUnit_one_sub_c_tB (cOf (e k).1)).ne_zero
    exact mul_ne_zero ha_ne hu_ne
  have hpos : a ≠ 0 → 0 < S.card := by
    intro ha0
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro he
    apply ha0
    apply Subtype.ext
    exact Smash.ext fun ν => Finsupp.notMem_support_iff.mp (by
      have hsupp : a.1.toFinsupp.support = ∅ := he
      rw [hsupp]
      exact Finset.notMem_empty ν)
  have hS : a ∈ S_ore → ∃ k₀ : Fin S.card, c k₀ = 0 ∧ IsUnit (b k₀) ∧
      ∀ k, k ≠ k₀ → ¬ IsUnit (b k) := by
    intro haS
    have h0_mem : (0 : HGrp) ∈ S := by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply haS
      change PowerSeries.coeff 0 ((a.1.toFinsupp 0 : B) : PowerSeries ℂ) = 0
      rw [h0]; simp
    let k₀ : Fin S.card := e.symm ⟨0, h0_mem⟩
    have hek₀ : (e k₀).1 = 0 := by simp [k₀]
    refine ⟨k₀, ?_, ?_, ?_⟩
    · simp [c, hek₀, cOf_zero]
    · have hbk₀ : b k₀ = a.1.toFinsupp 0 := by
        simp [b, hek₀, cOf_zero]
      rw [hbk₀, B_isUnit_iff]
      exact haS
    · intro k hne
      have hek_ne : (e k).1 ≠ 0 := by
        intro h0
        apply hne
        have heq : e k = ⟨0, h0_mem⟩ := Subtype.ext h0
        simpa [k₀] using congr_arg e.symm heq
      have ha_ne : a.1.toFinsupp (e k).1 ≠ 0 := Finsupp.mem_support_iff.mp (e k).2
      have hnn := (a.2 (e k).1 ha_ne).1
      have hdvd := (a.2 (e k).1 ha_ne).2
      have hdeg_pos : 1 ≤ degNat (e k).1 := by
        by_contra hlt
        have hz : degNat (e k).1 = 0 := by omega
        apply hek_ne
        funext j
        have hle : ((e k).1 j).toNat ≤ degNat (e k).1 :=
          Finset.single_le_sum (f := fun i => ((e k).1 i).toNat) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
        have hj := hnn j
        change (e k).1 j = 0
        omega
      have ht1 : tB ^ 1 ∣ b k :=
        dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow tB hdeg_pos) hdvd) _
      have hc0 : PowerSeries.coeff 0 (b k).1 = 0 :=
        (B_dvd_tB_pow_iff (b k) 1).mp ht1 0 (by omega)
      rw [B_isUnit_iff]
      exact not_not.mpr hc0
  have heq : actLinA a = diffOpLin c b := by
    ext f : 1
    change actSmash f a.1 = ∑ k : Fin S.card, b k * sigmaB (c k) f
    unfold actSmash
    rw [Finsupp.sum]
    have h1 : (∑ ν ∈ S, a.1.toFinsupp ν * (1 - algebraMap ℂ B (cOf ν) * tB) * tau ν f) =
        ∑ x : S, a.1.toFinsupp x.1 * (1 - algebraMap ℂ B (cOf x.1) * tB) * tau x.1 f :=
      (Finset.sum_coe_sort S _).symm
    rw [h1]
    exact (Equiv.sum_comp e
      (fun x : S => a.1.toFinsupp x.1 * (1 - algebraMap ℂ B (cOf x.1) * tB) * tau x.1 f)).symm
  exact ⟨S.card, c, b, hc, hb_ne, hpos, hS, heq⟩

private lemma actLinA_bijective_of_S_ore (s : S_ore) :
    Function.Bijective (actLinA (s : RingA)) := by
  rcases actLinA_eq_diffOpLin (s : RingA) with ⟨n, c, b, hc, _, _, hS, heq⟩
  rcases hS s.2 with ⟨k₀, hc0, hu0, hnu⟩
  rw [heq]
  exact diffOp_bijective c hc b k₀ hc0 hu0 hnu

private lemma actLinA_finite_ker_coker {a : RingA} (ha : a ≠ 0) :
    Module.Finite ℂ (LinearMap.ker (actLinA a)) ∧
    Module.Finite ℂ (B ⧸ LinearMap.range (actLinA a)) := by
  rcases actLinA_eq_diffOpLin a with ⟨n, c, b, hc, hb_ne, hpos, _, heq⟩
  rw [heq]
  exact diffOp_finite_ker_coker (hpos ha) c hc b hb_ne

/-- Extension of the right RingA-action on B to RingT via OreLocalization.universalHom. -/
private def actHomT : RingT →+* (Module.End ℂ B)ᵐᵒᵖ := by
  let fS : S_ore →* (Module.End ℂ B)ᵐᵒᵖˣ :=
    { toFun := fun s =>
        let e : B ≃ₗ[ℂ] B := LinearEquiv.ofBijective (actLinA (s : RingA))
          (actLinA_bijective_of_S_ore s)
        { val := MulOpposite.op (actLinA (s : RingA))
          inv := MulOpposite.op e.symm.toLinearMap
          val_inv := by
            apply MulOpposite.unop_injective
            rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
              MulOpposite.unop_one]
            ext f : 1
            change e.symm (actLinA (s : RingA) f) = f
            exact e.symm_apply_apply f
          inv_val := by
            apply MulOpposite.unop_injective
            rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
              MulOpposite.unop_one]
            ext f : 1
            change actLinA (s : RingA) (e.symm f) = f
            exact e.apply_symm_apply f }
      map_one' := Units.ext (map_one actHomA)
      map_mul' := fun s₁ s₂ => Units.ext (map_mul actHomA s₁.1 s₂.1) }
  exact OreLocalization.universalHom actHomA fS (fun _ => rfl)

private def actLinT (x : RingT) : B →ₗ[ℂ] B := MulOpposite.unop (actHomT x)

private lemma actLinT_numT (a : RingA) : actLinT (numT a) = actLinA a := by
  unfold actLinT actHomT numT
  exact congr_arg MulOpposite.unop (OreLocalization.universalHom_commutes actHomA _ (fun _ => rfl))

private lemma actLinT_mul (x y : RingT) (f : B) :
    actLinT (x * y) f = actLinT y (actLinT x f) := by
  have h : actLinT (x * y) = (actLinT y).comp (actLinT x) := by
    unfold actLinT
    rw [map_mul, MulOpposite.unop_mul]
    rfl
  rw [h]; rfl

private lemma actLinT_one (f : B) : actLinT 1 f = f := by
  have h : actLinT 1 = LinearMap.id := by
    unfold actLinT
    rw [map_one, MulOpposite.unop_one]
    rfl
  rw [h]; rfl

private lemma actLinT_add (x y : RingT) (f : B) :
    actLinT (x + y) f = actLinT x f + actLinT y f := by
  have h : actLinT (x + y) = actLinT x + actLinT y := by
    unfold actLinT
    rw [map_add, MulOpposite.unop_add]
  rw [h]; rfl

private lemma algebraMap_RingA_eq_bA (c : ℂ) :
    algebraMap ℂ RingA c = bA (algebraMap ℂ B c) :=
  Subtype.ext rfl

private lemma algebraMap_RingT_eq (c : ℂ) :
    algebraMap ℂ RingT c = numT (bA (algebraMap ℂ B c)) := by
  change OreLocalization.numeratorRingHom (algebraMap ℂ RingA c) = numT (bA (algebraMap ℂ B c))
  rw [algebraMap_RingA_eq_bA]; rfl

private lemma smul_RingT_eq (c : ℂ) (x : RingT) : c • x = algebraMap ℂ RingT c * x :=
  Algebra.smul_def c x

/-- The ℂ-linear surjection ρ : RingT →ₗ[ℂ] B given by ρ(x) = 1 ⋆ x. -/
private def ρMap : RingT →ₗ[ℂ] B where
  toFun x := actLinT x 1
  map_add' x y := actLinT_add x y 1
  map_smul' c x := by
    rw [smul_RingT_eq, RingHom.id_apply, actLinT_mul, algebraMap_RingT_eq, actLinT_numT]
    change actLinT x (actSmash 1 (Smash.bEmb (algebraMap ℂ B c))) = c • actLinT x 1
    rw [actSmash_bEmb, one_mul, show algebraMap ℂ B c = c • (1 : B) by
      rw [Algebra.smul_def, mul_one], map_smul]

private lemma ρMap_mul (x y : RingT) : ρMap (x * y) = actLinT y (ρMap x) :=
  actLinT_mul x y 1

private lemma ρMap_numT (a : RingA) : ρMap (numT a) = actSmash 1 a.1 := by
  change actLinT (numT a) 1 = actSmash 1 a.1
  rw [actLinT_numT]; rfl

private lemma ρMap_bT (b : B) : ρMap (numT (bA b)) = b := by
  rw [ρMap_numT]
  change actSmash 1 (Smash.bEmb b) = b
  rw [actSmash_bEmb, one_mul]

private lemma ρMap_surjective : Function.Surjective ρMap :=
  fun b => ⟨numT (bA b), ρMap_bT b⟩

private lemma ρMap_mul_tT (x : RingT) : ρMap (x * numT tA) = ρMap x * tB := by
  rw [ρMap_mul, actLinT_numT]
  exact actSmash_tS (ρMap x)

private lemma ρMap_mul_sT (x : RingT) (j : Fin 3) :
    ρMap (x * sT j) = tB * (tau (eBasis j) (ρMap x) - Smash.lamVal j • ρMap x) := by
  rw [ρMap_mul, sT, actLinT_numT]
  change actSmash (ρMap x) (Smash.xS j - Smash.lamVal j • Smash.tS) = _
  rw [actSmash_sub_right, actSmash_smul_right, actSmash_xS, actSmash_tS, mul_sub,
    mul_smul_comm, mul_comm tB (ρMap x)]

/-! ### The right ideal I_T, kernel of ρ, and Proposition 5.1 -/

private def I_0 : Submodule RingAᵐᵒᵖ RingA :=
  Submodule.span RingAᵐᵒᵖ (Set.range fun j : Fin 3 => xA j - tA)

private def I_T : Submodule RingTᵐᵒᵖ RingT :=
  Submodule.span RingTᵐᵒᵖ (Set.range fun j : Fin 3 => numT (xA j) - numT tA)

private def K_T : Ideal RingT := Ideal.span (Set.range sT)

private lemma actSmash_one_eq_zero_of_mem_I0 {a : RingA} (ha : a ∈ I_0) :
    actSmash 1 a.1 = 0 := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨j, rfl⟩
    change actSmash 1 (Smash.xS j - Smash.tS) = 0
    rw [actSmash_sub_right, actSmash_xS, actSmash_tS, map_one, mul_one, one_mul, sub_self]
  | zero => exact actSmash_zero_right 1
  | add z₁ z₂ _ _ h1 h2 =>
    change actSmash 1 (z₁.1 + z₂.1) = 0
    rw [actSmash_add_right, h1, h2, add_zero]
  | smul r z _ hz =>
    change actSmash 1 (z.1 * (MulOpposite.unop r).1) = 0
    rw [actSmash_mul, hz, actSmash_zero_left]

private lemma single_sub_bA_mem_I0 :
    ∀ (n : ℕ) (ν : HGrp), (∀ i, 0 ≤ ν i) → degNat ν = n → ∀ (q : B)
      (hmem : Smash.single ν (tB ^ n * q) ∈ ASub),
      ∃ c : B, (⟨Smash.single ν (tB ^ n * q), hmem⟩ : RingA) - bA c ∈ I_0 := by
  intro n
  induction n with
  | zero =>
    intro ν hnn hdeg q hmem
    have hν0 : ν = 0 := by
      funext j
      have hle : (ν j).toNat ≤ degNat ν :=
        Finset.single_le_sum (f := fun i => (ν i).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have hj := hnn j
      change ν j = 0
      omega
    refine ⟨q, ?_⟩
    have heq : (⟨Smash.single ν (tB ^ 0 * q), hmem⟩ : RingA) = bA q := by
      apply Subtype.ext
      change Smash.single ν (tB ^ 0 * q) = Smash.single 0 q
      rw [hν0, pow_zero, one_mul]
    rw [heq, sub_self]
    exact I_0.zero_mem
  | succ n ih =>
    intro ν hnn hdeg q hmem
    have hex_j : ∃ j : Fin 3, 1 ≤ ν j := by
      by_contra hall
      have h0 : ∀ j : Fin 3, ν j = 0 := fun j => by
        have hj1 := hnn j
        have hj2 : ¬ 1 ≤ ν j := fun h => hall ⟨j, h⟩
        omega
      have hd0 : degNat ν = 0 := by
        unfold degNat; simp [h0]
      omega
    rcases hex_j with ⟨j, hj⟩
    let ν' : HGrp := ν - eBasis j
    have hnn' : ∀ i, 0 ≤ ν' i := fun i => by
      by_cases hi : i = j
      · subst hi; simp [ν', eBasis]; omega
      · simp [ν', eBasis, Pi.single_eq_of_ne hi]; exact hnn i
    have hadd : eBasis j + ν' = ν := by
      funext i; simp [ν']
    have hdeg' : degNat ν' = n := by
      have h1 : degNat ν = degNat (eBasis j) + degNat ν' := by
        rw [← hadd]
        exact degNat_add (fun i => by
          by_cases hi : i = j
          · subst hi; simp [eBasis]
          · simp [eBasis, Pi.single_eq_of_ne hi]) hnn'
      rw [degNat_eBasis] at h1
      omega
    let q₁ : B := ((wUnit ν)⁻¹ : Bˣ) * q
    have hy_mem : Smash.single ν' (tB ^ n * q₁) ∈ ASub := by
      intro ρ hρ
      have hρeq : ρ = ν' := by
        by_contra hne; exact hρ (Finsupp.single_eq_of_ne hne)
      subst hρeq
      refine ⟨hnn', ?_⟩
      rw [hdeg', Smash.single_toFinsupp, Finsupp.single_eq_same]
      exact dvd_mul_right (tB ^ n) q₁
    let y : RingA := ⟨Smash.single ν' (tB ^ n * q₁), hy_mem⟩
    have hxy : xA j * y = ⟨Smash.single ν (tB ^ (n + 1) * q), hmem⟩ := by
      apply Subtype.ext
      change Smash.xS j * Smash.single ν' (tB ^ n * q₁) = Smash.single ν (tB ^ (n + 1) * q)
      rw [Smash.xS_eq_single, Smash.single_mul_single, hadd, ← tau_add_apply, add_comm ν' (eBasis j),
        hadd, tau_tB_eq]
      congr 1
      dsimp only [q₁]
      calc tB * (wUnit ν : B) * (tB ^ n * (((wUnit ν)⁻¹ : Bˣ) * q))
          = (tB * tB ^ n) * ((wUnit ν : B) * ((wUnit ν)⁻¹ : Bˣ)) * q := by ring
        _ = tB ^ (n + 1) * q := by rw [← pow_succ', Units.mul_inv, mul_one]
    let q₂ : B := tau ν' tB * q₁
    have hty_mem : Smash.single ν' (tB ^ n * q₂) ∈ ASub := by
      intro ρ hρ
      have hρeq : ρ = ν' := by
        by_contra hne; exact hρ (Finsupp.single_eq_of_ne hne)
      subst hρeq
      refine ⟨hnn', ?_⟩
      rw [hdeg', Smash.single_toFinsupp, Finsupp.single_eq_same]
      exact dvd_mul_right (tB ^ n) q₂
    have hty : tA * y = ⟨Smash.single ν' (tB ^ n * q₂), hty_mem⟩ := by
      apply Subtype.ext
      change Smash.single 0 tB * Smash.single ν' (tB ^ n * q₁) = Smash.single ν' (tB ^ n * q₂)
      rw [Smash.single_mul_single, zero_add]
      congr 1
      dsimp only [q₂]
      ring
    rcases ih ν' hnn' hdeg' q₂ hty_mem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hxy]
    have hsplit : xA j * y - bA c = (xA j - tA) * y + (tA * y - bA c) := by
      rw [sub_mul]; abel
    rw [hsplit]
    have h1 : (xA j - tA) * y ∈ I_0 :=
      I_0.smul_mem (MulOpposite.op y) (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hty] at hc
    exact I_0.add_mem h1 hc

private lemma mem_I0_iff (a : RingA) : actSmash 1 a.1 = 0 ↔ a ∈ I_0 := by
  constructor
  · intro h0
    have hterm : ∀ ν ∈ a.1.toFinsupp.support,
        ∃ (z : RingA) (c : B), z.1 = Smash.single ν (a.1.toFinsupp ν) ∧ z - bA c ∈ I_0 := by
      intro ν hν
      have hne : a.1.toFinsupp ν ≠ 0 := Finsupp.mem_support_iff.mp hν
      have hnn := (a.2 ν hne).1
      rcases (a.2 ν hne).2 with ⟨q, hq⟩
      have hmem : Smash.single ν (tB ^ degNat ν * q) ∈ ASub := by
        intro ρ hρ
        have hρeq : ρ = ν := by
          by_contra hne'; exact hρ (Finsupp.single_eq_of_ne hne')
        subst hρeq
        refine ⟨hnn, ?_⟩
        rw [Smash.single_toFinsupp, Finsupp.single_eq_same]
        exact dvd_mul_right _ _
      rcases single_sub_bA_mem_I0 (degNat ν) ν hnn rfl q hmem with ⟨c, hc⟩
      exact ⟨⟨Smash.single ν (tB ^ degNat ν * q), hmem⟩, c, by rw [hq], hc⟩
    choose zfun cfun hz_eq hzc_mem using hterm
    let cTot : B := ∑ ν ∈ a.1.toFinsupp.support.attach, cfun ν.1 ν.2
    have ha_eq : a = ∑ ν ∈ a.1.toFinsupp.support.attach, zfun ν.1 ν.2 := by
      apply Subtype.ext
      change a.1 = ASub.val.toRingHom (∑ ν ∈ a.1.toFinsupp.support.attach, zfun ν.1 ν.2)
      rw [map_sum]
      conv_lhs => rw [Smash.sum_single a.1]
      rw [← Finset.sum_attach a.1.toFinsupp.support]
      exact Finset.sum_congr rfl fun ν _ => (hz_eq ν.1 ν.2).symm
    have hsub : a - bA cTot ∈ I_0 := by
      rw [ha_eq]
      have hb_sum : bA cTot = ∑ ν ∈ a.1.toFinsupp.support.attach, bA (cfun ν.1 ν.2) :=
        map_sum bA _ _
      rw [hb_sum, ← Finset.sum_sub_distrib]
      exact I_0.sum_mem fun ν _ => hzc_mem ν.1 ν.2
    have hcTot0 : cTot = 0 := by
      have hact := actSmash_one_eq_zero_of_mem_I0 hsub
      change actSmash 1 (a.1 - Smash.bEmb cTot) = 0 at hact
      rw [actSmash_sub_right, h0, zero_sub, actSmash_bEmb, one_mul, neg_eq_zero] at hact
      exact hact
    simpa [hcTot0] using hsub
  · exact actSmash_one_eq_zero_of_mem_I0

private lemma numT_mem_I_T_of_mem_I0 {a : RingA} (ha : a ∈ I_0) : numT a ∈ I_T := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨j, rfl⟩
    rw [RingHom.map_sub]
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => rw [RingHom.map_zero]; exact I_T.zero_mem
  | add z₁ z₂ _ _ h1 h2 => rw [RingHom.map_add]; exact I_T.add_mem h1 h2
  | smul r z _ hz =>
    change numT (z * MulOpposite.unop r) ∈ I_T
    rw [RingHom.map_mul]
    exact I_T.smul_mem (MulOpposite.op (numT (MulOpposite.unop r))) hz

private lemma ρMap_eq_zero_iff (x : RingT) : ρMap x = 0 ↔ x ∈ I_T := by
  constructor
  · intro hx
    obtain ⟨a, s, hxs⟩ := ore_right_frac ore_conditions_A.2 x
    change x * numT (s : RingA) = numT a at hxs
    have ha0 : actSmash 1 a.1 = 0 := by
      rw [← ρMap_numT, ← hxs, ρMap_mul, hx, map_zero]
    have haI : numT a ∈ I_T := numT_mem_I_T_of_mem_I0 ((mem_I0_iff a).mp ha0)
    have hinv : numT (s : RingA) * ((1 : RingA) /ₒ s) = 1 := by
      rw [OreLocalization.one_def]
      change ((s : RingA) /ₒ 1) * ((1 : RingA) /ₒ s) = 1 /ₒ 1
      exact OreLocalization.mul_cancel
    have hx_eq : x = MulOpposite.op ((1 : RingA) /ₒ s) • numT a := by
      change x = numT a * ((1 : RingA) /ₒ s)
      rw [← hxs, mul_assoc, hinv, mul_one]
    rw [hx_eq]
    exact I_T.smul_mem _ haI
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      dsimp only
      rw [← RingHom.map_sub numT, ρMap_numT]
      change actSmash 1 (Smash.xS j - Smash.tS) = 0
      rw [actSmash_sub_right, actSmash_xS, actSmash_tS, map_one, mul_one, one_mul, sub_self]
    | zero => exact map_zero ρMap
    | add z₁ z₂ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul r z _ hz =>
      change ρMap (z * MulOpposite.unop r) = 0
      rw [ρMap_mul, hz, map_zero]

private lemma I_T_subset_𝔪T : (I_T : Set RingT) ⊆ (𝔪T : Set RingT) := by
  intro x hx
  refine Submodule.span_induction (p := fun z _ => z ∈ 𝔪T) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    have hxj : numT (xA j) ∈ 𝔪T := by
      fin_cases j
      · exact Ideal.subset_span ⟨(1 : Fin 4), rfl⟩
      · exact Ideal.subset_span ⟨(2 : Fin 4), rfl⟩
      · exact Ideal.subset_span ⟨(3 : Fin 4), rfl⟩
    have ht : numT tA ∈ 𝔪T := Ideal.subset_span ⟨(0 : Fin 4), rfl⟩
    exact 𝔪T.sub_mem hxj ht
  · exact 𝔪T.zero_mem
  · intro z₁ z₂ _ _ h1 h2; exact 𝔪T.add_mem h1 h2
  · intro r z _ hz
    change z * MulOpposite.unop r ∈ 𝔪T
    exact 𝔪T_isTwoSided.mul_mem_of_left _ hz

private lemma I_T_fg : I_T.FG :=
  Submodule.fg_def.mpr ⟨Set.range (fun j : Fin 3 => numT (xA j) - numT tA),
    Set.finite_range _, rfl⟩

private lemma I_T_ne_bot : I_T ≠ ⊥ := by
  intro hbot
  have hmem : numT (xA 0) - numT tA ∈ I_T := Submodule.subset_span ⟨0, rfl⟩
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  have hA : xA 0 = tA := numT_injective hmem
  have h0 := congr_arg (fun a : RingA => a.1.toFinsupp 0) hA
  change (Smash.xS 0).toFinsupp 0 = (Smash.tS).toFinsupp 0 at h0
  rw [Smash.xS_eq_single, Smash.tS_toFinsupp, Smash.single_toFinsupp, Finsupp.single_eq_same] at h0
  have hne : (0 : HGrp) ≠ eBasis 0 := by
    intro heq
    have := congr_fun heq 0
    simp [eBasis] at this
  rw [Finsupp.single_eq_of_ne hne] at h0
  exact tB_ne_zero h0.symm

private lemma I_T_full :
    ∀ a : RingT, (∀ i ∈ I_T, a * i ∈ I_T) → a ∈ idealizerSubalg I_T := by
  intro a ha
  have hmem : a * (numT (xA 0) - numT tA) ∈ I_T :=
    ha _ (Submodule.subset_span ⟨0, rfl⟩)
  have h0 : ρMap (a * (numT (xA 0) - numT tA)) = 0 := (ρMap_eq_zero_iff _).mpr hmem
  rw [← RingHom.map_sub numT, ρMap_mul, actLinT_numT] at h0
  change actSmash (ρMap a) (Smash.xS 0 - Smash.tS) = 0 at h0
  rw [actSmash_sub_right, actSmash_xS, actSmash_tS] at h0
  have hfac : tB * (tau (eBasis 0) (ρMap a) - ρMap a) = 0 := by
    rw [mul_sub, mul_comm tB (ρMap a)]
    exact h0
  have hfix : tau (eBasis 0) (ρMap a) = ρMap a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left tB_ne_zero)
  have hfixPS : sigmaPS (aVal 0) (ρMap a : PowerSeries ℂ) = (ρMap a : PowerSeries ℂ) := by
    have := congr_arg Subtype.val hfix
    simpa [tau, cOf_eBasis] using this
  have ha0_ne : aVal 0 ≠ 0 := by
    unfold aVal aReal; norm_num
  rcases sigmaPS_fix_eq_const (aVal 0) ha0_ne (ρMap a : PowerSeries ℂ) hfixPS with ⟨c, hc⟩
  refine ⟨c, (ρMap_eq_zero_iff _).mp ?_⟩
  rw [map_sub, algebraMap_RingT_eq, ρMap_bT]
  have hρc : ρMap a = algebraMap ℂ B c := Subtype.ext hc
  rw [hρc, sub_self]

private lemma I_T_codim :
    ∀ G : Submodule RingTᵐᵒᵖ RingT, I_T < G → Module.Finite ℂ (RingT ⧸ G.restrictScalars ℂ) := by
  intro G hlt
  let J : Ideal B :=
    { carrier := ρMap '' (G : Set RingT)
      zero_mem' := ⟨0, G.zero_mem, map_zero ρMap⟩
      , add_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        exact ⟨g₁ + g₂, G.add_mem hg₁ hg₂, map_add ρMap g₁ g₂⟩
      smul_mem' := by
        rintro b _ ⟨g, hg, rfl⟩
        refine ⟨g * numT (bA b), G.smul_mem (MulOpposite.op (numT (bA b))) hg, ?_⟩
        rw [ρMap_mul, actLinT_numT]
        change actSmash (ρMap g) (Smash.bEmb b) = b * ρMap g
        rw [actSmash_bEmb, mul_comm] }
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    obtain ⟨g, hgG, hgI⟩ := IsConcreteLE.exists_of_lt hlt
    have hmem : ρMap g ∈ J := ⟨g, hgG, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hgI ((ρMap_eq_zero_iff g).mp hmem)
  have : Module.Finite ℂ (B ⧸ J.restrictScalars ℂ) := B_ideal_finite_codim J hJ_ne
  let φ : RingT →ₗ[ℂ] (B ⧸ J.restrictScalars ℂ) := (J.restrictScalars ℂ).mkQ.comp ρMap
  have hsurj : Function.Surjective φ :=
    (Submodule.mkQ_surjective _).comp ρMap_surjective
  have hker : LinearMap.ker φ = G.restrictScalars ℂ := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, φ]
    constructor
    · rintro ⟨g, hg, hgx⟩
      have hsub : x - g ∈ I_T := (ρMap_eq_zero_iff _).mp (by rw [map_sub, hgx, sub_self])
      have hx_eq : x = (x - g) + g := by abel
      rw [hx_eq]
      exact G.add_mem (hlt.le hsub) hg
    · intro hx
      exact ⟨x, hx, rfl⟩
  let e : (RingT ⧸ G.restrictScalars ℂ) ≃ₗ[ℂ] (B ⧸ J.restrictScalars ℂ) :=
    (Submodule.quotEquivOfEq (G.restrictScalars ℂ) (LinearMap.ker φ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)
  exact Module.Finite.equiv e.symm

private lemma I_T_fred :
    ∀ a : RingT, a ≠ 0 →
      Module.Finite ℂ (LinearMap.ker (rightMulOnQuot I_T a)) ∧
      Module.Finite ℂ ((RingT ⧸ I_T.restrictScalars ℂ) ⧸ LinearMap.range (rightMulOnQuot I_T a)) := by
  intro x hx
  have hkerρ : LinearMap.ker ρMap = I_T.restrictScalars ℂ := by
    ext y; exact ρMap_eq_zero_iff y
  let e : (RingT ⧸ I_T.restrictScalars ℂ) ≃ₗ[ℂ] B :=
    (Submodule.quotEquivOfEq (I_T.restrictScalars ℂ) (LinearMap.ker ρMap) hkerρ.symm).trans
      (LinearMap.quotKerEquivOfSurjective ρMap ρMap_surjective)
  have he_mk : ∀ y : RingT, e ((I_T.restrictScalars ℂ).mkQ y) = ρMap y := fun _ => rfl
  have hconj : ∀ q : RingT ⧸ I_T.restrictScalars ℂ,
      e (rightMulOnQuot I_T x q) = actLinT x (e q) := by
    intro q
    induction q using Quotient.inductionOn' with
    | h y =>
      change e (rightMulOnQuot I_T x ((I_T.restrictScalars ℂ).mkQ y)) = actLinT x (ρMap y)
      rw [rightMulOnQuot_mk, he_mk, ρMap_mul]
  obtain ⟨r, s, hxs⟩ := ore_right_frac ore_conditions_A.2 x
  change x * numT (s : RingA) = numT r at hxs
  have hs0 : numT (s : RingA) ≠ 0 := fun h =>
    zero_notMem_S_ore (numT_injective (h.trans (RingHom.map_zero numT).symm) ▸ s.2)
  have hr0 : r ≠ 0 := fun h => by
    rw [h, RingHom.map_zero] at hxs
    exact (mul_ne_zero hx hs0) hxs
  have hfin_r := actLinA_finite_ker_coker hr0
  let Ls : B ≃ₗ[ℂ] B := LinearEquiv.ofBijective (actLinA (s : RingA)) (actLinA_bijective_of_S_ore s)
  have hcomp : actLinA r = Ls.toLinearMap.comp (actLinT x) := by
    ext f : 1
    change actLinA r f = actLinA (s : RingA) (actLinT x f)
    rw [← actLinT_numT r, ← actLinT_numT (s : RingA), ← actLinT_mul, hxs]
  have hact_eq : actLinT x = Ls.symm.toLinearMap.comp (actLinA r) := by
    ext f : 1
    have := congr_arg Ls.symm (LinearMap.congr_fun hcomp f)
    simpa using this.symm
  have hker_act : Module.Finite ℂ (LinearMap.ker (actLinT x)) := by
    have hkeq : LinearMap.ker (actLinT x) = LinearMap.ker (actLinA r) := by
      ext f
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hact_eq, LinearMap.comp_apply]
      exact ⟨fun h => Ls.symm.injective (h.trans (LinearEquiv.map_zero _).symm),
        fun h => by rw [h]; exact LinearEquiv.map_zero _⟩
    rw [hkeq]; exact hfin_r.1
  have hcoker_act : Module.Finite ℂ (B ⧸ LinearMap.range (actLinT x)) := by
    have : Module.Finite ℂ (B ⧸ LinearMap.range (actLinA r)) := hfin_r.2
    let surj : (B ⧸ LinearMap.range (actLinA r)) →ₗ[ℂ] (B ⧸ LinearMap.range (actLinT x)) :=
      Submodule.mapQ (LinearMap.range (actLinA r)) (LinearMap.range (actLinT x))
        Ls.symm.toLinearMap (by
          rintro _ ⟨f, rfl⟩
          exact ⟨f, LinearMap.congr_fun hact_eq f⟩)
    have hsurj : Function.Surjective surj := by
      intro q
      induction q using Quotient.inductionOn' with
      | h w =>
        refine ⟨(LinearMap.range (actLinA r)).mkQ (Ls w), ?_⟩
        change (LinearMap.range (actLinT x)).mkQ (Ls.symm (Ls w)) = _
        rw [Ls.symm_apply_apply]; rfl
    exact Module.Finite.of_surjective surj hsurj
  constructor
  · let eKer : LinearMap.ker (rightMulOnQuot I_T x) ≃ₗ[ℂ] LinearMap.ker (actLinT x) :=
      { toFun := fun ⟨q, hq⟩ => ⟨e q, by rw [LinearMap.mem_ker, ← hconj, hq, LinearEquiv.map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (LinearEquiv.map_add e _ _)
        map_smul' := fun c _ => Subtype.ext (LinearEquiv.map_smul e c _)
        invFun := fun ⟨f, hf⟩ => ⟨e.symm f, by
          rw [LinearMap.mem_ker]
          apply e.injective
          rw [hconj, e.apply_symm_apply, LinearEquiv.map_zero]
          exact hf⟩
        left_inv := fun ⟨q, _⟩ => Subtype.ext (e.symm_apply_apply q)
        right_inv := fun ⟨f, _⟩ => Subtype.ext (e.apply_symm_apply f) }
    exact Module.Finite.equiv eKer.symm
  · let surjQ : (B ⧸ LinearMap.range (actLinT x)) →ₗ[ℂ]
        ((RingT ⧸ I_T.restrictScalars ℂ) ⧸ LinearMap.range (rightMulOnQuot I_T x)) :=
      Submodule.mapQ (LinearMap.range (actLinT x)) (LinearMap.range (rightMulOnQuot I_T x))
        e.symm.toLinearMap (by
          rintro _ ⟨f, rfl⟩
          refine ⟨e.symm f, ?_⟩
          apply e.injective
          change e (rightMulOnQuot I_T x (e.symm f)) = e (e.symm (actLinT x f))
          rw [hconj, e.apply_symm_apply, e.apply_symm_apply])
    have hsurjQ : Function.Surjective surjQ := by
      intro q
      induction q using Quotient.inductionOn' with
      | h w =>
        refine ⟨(LinearMap.range (actLinT x)).mkQ (e w), ?_⟩
        change (LinearMap.range (rightMulOnQuot I_T x)).mkQ (e.symm (e w)) = _
        rw [e.symm_apply_apply]; rfl
    exact Module.Finite.of_surjective surjQ hsurjQ

/-! ### Anti-automorphism properties and ρ-identities for α, β -/

private lemma iotaT_alg (c : ℂ) :
    iotaT (algebraMap ℂ RingT c) = MulOpposite.op (algebraMap ℂ RingT c) := by
  rw [algebraMap_RingT_eq]
  unfold iotaT numT
  rw [ore_mapAntiEquiv_num]
  congr 2
  apply Subtype.ext
  change MulOpposite.unop (Smash.iotaS (Smash.bEmb (algebraMap ℂ B c))) =
    Smash.bEmb (algebraMap ℂ B c)
  rw [Smash.iotaS_bEmb, MulOpposite.unop_op, AlgEquiv.commutes]

private lemma numT_smul (c : ℂ) (a : RingA) : numT (c • a) = c • numT a := by
  rw [Algebra.smul_def c a, smul_RingT_eq c (numT a), RingHom.map_mul, algebraMap_RingA_eq_bA,
    algebraMap_RingT_eq]

private lemma iotaT_gen (j : Fin 3) :
    MulOpposite.unop (iotaT (numT (xA j) - numT tA)) = -(Smash.lamVal j)⁻¹ • sT j := by
  rw [← RingHom.map_sub numT]
  unfold iotaT numT
  rw [ore_mapAntiEquiv_num, MulOpposite.unop_op]
  have hA : MulOpposite.unop (iotaA (xA j - tA)) = -(Smash.lamVal j)⁻¹ • sA j := by
    apply Subtype.ext
    change MulOpposite.unop (Smash.iotaS (Smash.xS j - Smash.tS)) =
      -(Smash.lamVal j)⁻¹ • (Smash.xS j - Smash.lamVal j • Smash.tS)
    rw [map_sub, MulOpposite.unop_sub, Smash.iotaS_xS, Smash.iotaS_tS, MulOpposite.unop_op,
      MulOpposite.unop_op, sub_neg_eq_add, smul_sub, smul_smul, neg_mul,
      inv_mul_cancel₀ (Smash.lamVal_ne_zero j), neg_smul, neg_smul, one_smul, sub_neg_eq_add]
  rw [hA]
  exact numT_smul _ _

private lemma iotaT_I_T_iff_K_T (x : RingT) :
    x ∈ I_T ↔ MulOpposite.unop (iotaT x) ∈ K_T := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩
      rw [iotaT_gen, smul_RingT_eq]
      exact K_T.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
    | zero => rw [RingEquiv.map_zero, MulOpposite.unop_zero]; exact K_T.zero_mem
    | add z₁ z₂ _ _ h1 h2 =>
      rw [RingEquiv.map_add, MulOpposite.unop_add]; exact K_T.add_mem h1 h2
    | smul r z _ hz =>
      change MulOpposite.unop (iotaT (z * MulOpposite.unop r)) ∈ K_T
      rw [RingEquiv.map_mul, MulOpposite.unop_mul]
      exact K_T.mul_mem_left _ hz
  · intro hx
    have hrev : ∀ z ∈ K_T, iotaT.symm (MulOpposite.op z) ∈ I_T := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨j, rfl⟩
        have heq : iotaT ((numT (xA j) - numT tA) * algebraMap ℂ RingT (-Smash.lamVal j)) =
            MulOpposite.op (sT j) := by
          rw [RingEquiv.map_mul, iotaT_alg]
          apply MulOpposite.unop_injective
          rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op, iotaT_gen,
            ← smul_RingT_eq, smul_smul, neg_mul_neg, mul_inv_cancel₀ (Smash.lamVal_ne_zero j),
            one_smul]
        have hsym := congr_arg iotaT.symm heq
        rw [RingEquiv.symm_apply_apply] at hsym
        rw [← hsym]
        exact I_T.smul_mem (MulOpposite.op (algebraMap ℂ RingT (-Smash.lamVal j)))
          (Submodule.subset_span ⟨j, rfl⟩)
      | zero => rw [MulOpposite.op_zero, RingEquiv.map_zero]; exact I_T.zero_mem
      | add w₁ w₂ _ _ h1 h2 =>
        rw [MulOpposite.op_add, RingEquiv.map_add]; exact I_T.add_mem h1 h2
      | smul r w _ hw =>
        change iotaT.symm (MulOpposite.op (r * w)) ∈ I_T
        rw [MulOpposite.op_mul, RingEquiv.map_mul]
        exact I_T.smul_mem (MulOpposite.op (iotaT.symm (MulOpposite.op r))) hw
    have hmem := hrev (MulOpposite.unop (iotaT x)) hx
    simpa using hmem

private lemma ρMap_mul_αT (x : RingT) (j : Fin 3) :
    ((ρMap (x * αT j) : B) : PowerSeries ℂ) =
      sigmaPS (aVal j) (PowerSeries.X * (ρMap x : PowerSeries ℂ)) -
        Smash.lamVal j • (PowerSeries.X * (ρMap x : PowerSeries ℂ)) := by
  have h1 : ρMap (x * αT j) * tB =
      tB * (tau (eBasis j) (ρMap x * tB) - Smash.lamVal j • (ρMap x * tB)) := by
    rw [← ρMap_mul_tT, mul_assoc, αT_mul_tT, ← mul_assoc, ρMap_mul_sT, ρMap_mul_tT]
  have h2 : ρMap (x * αT j) = tau (eBasis j) (ρMap x * tB) - Smash.lamVal j • (ρMap x * tB) :=
    mul_left_cancel₀ tB_ne_zero (by rw [mul_comm tB (ρMap (x * αT j))]; exact h1)
  have h3 : ((ρMap (x * αT j) : B) : PowerSeries ℂ) =
      ((tau (eBasis j) (ρMap x * tB) - Smash.lamVal j • (ρMap x * tB) : B) : PowerSeries ℂ) :=
    congr_arg Subtype.val h2
  rw [h3, Subalgebra.coe_sub, Subalgebra.coe_smul, tau, cOf_eBasis, coe_sigmaB,
    Subalgebra.coe_mul, coe_tB, mul_comm (ρMap x : PowerSeries ℂ) PowerSeries.X]

private lemma ρMap_mul_βT (x : RingT) (j : Fin 3) :
    PowerSeries.X * ((ρMap (x * βT j) : B) : PowerSeries ℂ) =
      sigmaPS (aVal j) (PowerSeries.X ^ 2 * (ρMap x : PowerSeries ℂ)) -
        Smash.lamVal j • (PowerSeries.X ^ 2 * (ρMap x : PowerSeries ℂ)) := by
  have h1 : ((ρMap (x * βT j * numT tA) : B) : PowerSeries ℂ) =
      ((ρMap ((x * numT tA) * αT j) : B) : PowerSeries ℂ) := by
    rw [mul_assoc, βT_mul_tT, ← mul_assoc]
  rw [ρMap_mul_tT] at h1
  rw [ρMap_mul_αT (x * numT tA) j] at h1
  rw [ρMap_mul_tT] at h1
  have hL : ((ρMap (x * βT j) * tB : B) : PowerSeries ℂ) =
      PowerSeries.X * ((ρMap (x * βT j) : B) : PowerSeries ℂ) := by
    rw [Subalgebra.coe_mul, coe_tB, mul_comm]
  have hR : PowerSeries.X * ((ρMap x * tB : B) : PowerSeries ℂ) =
      PowerSeries.X ^ 2 * (ρMap x : PowerSeries ℂ) := by
    rw [Subalgebra.coe_mul, coe_tB]; ring
  rw [hL, hR] at h1
  exact h1

/-! ### Assembly of CounterexampleInput and Final Refutation -/

private def counterexampleInput : CounterexampleInput where
  T := RingT
  𝔪 := 𝔪T
  hlocal := T_isUnit_of_not_mem_𝔪T
  hnt := 𝔪T_ne_top
  bT := numT.comp bA
  tT := numT tA
  htT_eq := rfl
  htT_mem := Ideal.subset_span ⟨(0 : Fin 4), rfl⟩
  I_T := I_T
  hI_le := I_T_subset_𝔪T
  hI_fg := I_T_fg
  hI_ne := I_T_ne_bot
  hfull := I_T_full
  hcodim := I_T_codim
  hfred := I_T_fred
  sT := sT
  αT := αT
  βT := βT
  hαs := αT_mul_sT_symm
  hβα := βT_mul_αT_symm
  K_T := K_T
  hK_eq := rfl
  hK_le := Ideal.span_le.mpr (Set.range_subset_iff.mpr sT_mem_𝔪T)
  iotaT := iotaT
  hiota_alg := iotaT_alg
  hiota_IK := iotaT_I_T_iff_K_T
  ρ := ρMap
  hρ_ker := ρMap_eq_zero_iff
  hρ_surj := ρMap_surjective
  hρ_bT := ρMap_bT
  hρ_mul_tT := ρMap_mul_tT
  lam := Smash.lamVal
  hlam_def := fun _ => rfl
  hρ_α := ρMap_mul_αT
  hρ_β := ρMap_mul_βT
  htT_norm := fun y => ⟨(sigmaT 0).symm y, by simpa [qT, qA] using (hnormT 0 ((sigmaT 0).symm y)).symm⟩
  hrel_s := relations_of_sT
  hker_Q := ker_of_mulQ_T

end

end JacobsonRefute.Final

theorem Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d : ¬ (by
  classical
  exact
    ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R], (⨅ n : ℕ, Ring.jacobson R ^ n) = 0) :=
  JacobsonRefute.Sec7.refute_jacobson_of_input JacobsonRefute.Final.counterexampleInput

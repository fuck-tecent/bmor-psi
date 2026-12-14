import Conjectures.Goldbach.F2tChar2StrongGoldbach.MovedBranches
import Conjectures.Goldbach.F2tChar2StrongGoldbach.BridgeBranchHelpers
import Conjectures.Goldbach.F2tChar2StrongGoldbach.ClearedBasisAndSpaces
import Conjectures.Goldbach.F2tChar2StrongGoldbach.F3MomentsEngine
import Conjectures.Goldbach.F2tChar2StrongGoldbach.HenselAndNormDiag
import Conjectures.Goldbach.F2tChar2StrongGoldbach.IntegralNormPoly
import Conjectures.Goldbach.F2tChar2StrongGoldbach.LaurentTowerDomain
import Conjectures.Goldbach.F2tChar2StrongGoldbach.ProductTowerPointEquiv
import Conjectures.Goldbach.F2tChar2StrongGoldbach.TowerHenselAndClearing

universe u

-- Adapted for this bundle from HayesCharacters.MovedTowerPointBoundBridge. See entry for licenses and changes.
-- Copyright (c) 2026 Ruiyi Zhang. Apache 2.0. Port by Changlong Du.
open Module Polynomial HayesCharacters HayesCharacters.LaurentTower HayesCharacters.PointBound
  HayesCharacters.TowerPointBound HayesCharacters.TowerPoints HayesCharacters.LangFiberCorrespondence
  HayesCharacters.MomentBounds
open scoped BigOperators

namespace HayesCharacters.MovedPointBound

noncomputable section
open Classical

set_option maxHeartbeats 4000000 in
theorem hasPoleLe_zero_ofPowerSeries {E : Type*} [Field E] (f : PowerSeries E) :
    HasPoleLe 0 (HahnSeries.ofPowerSeries ℤ E f) := by
  intro j hj
  have hj0 : j < 0 := by omega
  exact HahnSeries.embDomain_of_notMem_range (by
    rintro ⟨n, hn⟩
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    change (n : ℤ) = j at hn
    omega)

set_option maxHeartbeats 4000000 in
theorem ofPowerSeries_X_mul_invX {E : Type*} [Field E] :
    (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) *
      HahnSeries.ofPowerSeries ℤ E PowerSeries.X = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
  ext j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [HahnSeries.coeff_one, HahnSeries.coeff_single, hj, Ne.symm hj]

set_option maxHeartbeats 4000000 in
def movedInfBaseMap {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    MovedBase E c γ →+* LaurentSeries E :=
  let invX : LaurentSeries E := HahnSeries.single (-1 : ℤ) (1 : E)
  let fL : E[X] →+* LaurentSeries E := (Polynomial.aeval invX).toRingHom
  have hfW_ne : fL (movedDenom c γ) ≠ 0 := fun h0 =>
    movedDenom_ne_zero c γ (poly_eq_zero_of_isStrictlyRegular_aeval_invX (movedDenom c γ) (by
      change IsStrictlyRegular (fL (movedDenom c γ))
      rw [h0]; intro j _; exact HahnSeries.coeff_zero))
  IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := fL) fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hfW_ne).pow k

set_option maxHeartbeats 4000000 in
theorem movedInfBaseMap_xc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedInfBaseMap c γ (movedXc c γ) = HahnSeries.single (-1 : ℤ) (1 : E) := by
  unfold movedInfBaseMap movedXc
  dsimp only
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

set_option maxHeartbeats 4000000 in
private theorem laurent_algebraMap_eq_ofPowerSeries_C {E : Type*} [Field E] (e : E) :
    algebraMap E (LaurentSeries E) e = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) := by
  have h1 : algebraMap E (LaurentSeries E) e = HahnSeries.C e := by
    rw [HahnSeries.algebraMap_apply']
    exact HahnSeries.ofPowerSeries_C _
  have h2 : HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) = HahnSeries.C e := by
    rw [HahnSeries.ofPowerSeries_C]
  exact h1.trans h2.symm

set_option maxHeartbeats 4000000 in
theorem movedInfBaseMap_const {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) (e : E) :
    movedInfBaseMap c γ (movedConst c γ e) = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e) := by
  unfold movedInfBaseMap movedConst
  dsimp only
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  change Polynomial.aeval _ (C e) = HahnSeries.ofPowerSeries ℤ E (PowerSeries.C e)
  rw [Polynomial.aeval_C]
  exact laurent_algebraMap_eq_ofPowerSeries_C e

set_option maxHeartbeats 4000000 in
theorem movedInfBaseMap_X {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E) :
    movedInfBaseMap c γ (movedX c γ) =
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.C c + PowerSeries.X) := by
  have hinv : movedInfBaseMap c γ (movedXcInv c γ) = HahnSeries.ofPowerSeries ℤ E PowerSeries.X := by
    have hmul := congrArg (movedInfBaseMap c γ) (movedXc_mul_inv c γ)
    rw [map_mul, map_one, movedInfBaseMap_xc] at hmul
    have hne : (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) ≠ 0 := fun h0 => by
      have hc := congrArg (fun f : LaurentSeries E => f.coeff (-1)) h0
      simp [HahnSeries.coeff_single, HahnSeries.coeff_zero] at hc
    exact mul_left_cancel₀ hne (hmul.trans ofPowerSeries_X_mul_invX.symm)
  unfold movedX
  rw [map_add, movedInfBaseMap_const, hinv, map_add]

set_option maxHeartbeats 4000000 in
theorem isUnit_movedInf_denom {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    IsUnit (PowerSeries.C (c - γ i) + PowerSeries.X) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hc i)))

set_option maxHeartbeats 4000000 in
def movedInfUPS {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) : PowerSeries E :=
  ((isUnit_movedInf_denom c γ hc i).unit⁻¹ : (PowerSeries E)ˣ).val

set_option maxHeartbeats 4000000 in
private theorem movedInfUPS_mul {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
  (congrArg (· * movedInfUPS c γ hc i) (isUnit_movedInf_denom c γ hc i).unit_spec.symm).trans
    (isUnit_movedInf_denom c γ hc i).unit.val_inv

set_option maxHeartbeats 4000000 in
theorem movedInfBaseMap_U {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (hc : ∀ i : Fin n, c ≠ γ i) (i : Fin n) :
    movedInfBaseMap c γ (movedU c γ i) = HahnSeries.ofPowerSeries ℤ E (movedInfUPS c γ hc i) := by
  have hmul := congrArg (movedInfBaseMap c γ) (movedX_sub_mul_movedU c γ i)
  rw [map_mul, map_sub, map_one, movedInfBaseMap_X, movedInfBaseMap_const, ← map_sub] at hmul
  have hps_sub : (PowerSeries.C c + PowerSeries.X - PowerSeries.C (γ i) : PowerSeries E) =
      PowerSeries.C (c - γ i) + PowerSeries.X := by
    rw [map_sub]; ring
  rw [hps_sub] at hmul
  have hps_inv : (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
    movedInfUPS_mul c γ hc i
  have hlaur_inv := congrArg (HahnSeries.ofPowerSeries ℤ E) hps_inv
  rw [map_mul, map_one] at hlaur_inv
  have hne : HahnSeries.ofPowerSeries ℤ E (PowerSeries.C (c - γ i) + PowerSeries.X) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hlaur_inv; exact zero_ne_one hlaur_inv
  exact mul_left_cancel₀ hne (hmul.trans hlaur_inv.symm)

set_option maxHeartbeats 4000000 in
private theorem iterWildStage_pullback_hom {B₁ B₂ L : Type*}
    [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂] [CommRing L]
    (q : ℕ) (hq : 2 ≤ q) (u₁ : B₁) (α₁ β₁ : ℕ → B₁) (st1_0 : WildChainStage B₁) (h1_0 : st1_0.w 0 = 1)
    (u₂ : B₂) (α₂ β₂ : ℕ → B₂) (st2_0 : WildChainStage B₂) (h2_0 : st2_0.w 0 = 1)
    (ψ₁ : B₁ →+* L) (ψ₂ : B₂ →+* L)
    (hu : ψ₁ u₁ = ψ₂ u₂) (hα : ∀ k, ψ₁ (α₁ k) = ψ₂ (α₂ k)) (hβ : ∀ k, ψ₁ (β₁ k) = ψ₂ (β₂ k))
    (f₀ : st1_0.Ring →+* L) (g₀ : st2_0.Ring →+* L)
    (hf₀ : f₀.comp st1_0.baseMap = ψ₁) (hg₀ : g₀.comp st2_0.baseMap = ψ₂) :
    ∀ (s : ℕ) (g : (iterWildStage q hq u₂ α₂ β₂ st2_0 s).Ring →+* L),
      g.comp (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap = g₀ →
      ∃ f : (iterWildStage q hq u₁ α₁ β₁ st1_0 s).Ring →+* L,
        f.comp (iterWildAlgebra q hq u₁ α₁ β₁ st1_0 s).algebraMap = f₀ ∧
        f.comp (iterWildStage q hq u₁ α₁ β₁ st1_0 s).baseMap = ψ₁ ∧
        (∀ t ≤ s, f ((iterWildStage q hq u₁ α₁ β₁ st1_0 s).w t) =
          g ((iterWildStage q hq u₂ α₂ β₂ st2_0 s).w t)) ∧
        (∀ b : Fin s → Fin q, f (iterWildBasis q hq u₁ α₁ β₁ st1_0 s b) =
          g (iterWildBasis q hq u₂ α₂ β₂ st2_0 s b))
  | 0, g, hg =>
      ⟨f₀, RingHom.comp_id f₀, hf₀,
        fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0
          change f₀ (st1_0.w 0) = g (st2_0.w 0)
          rw [h1_0, h2_0]
          change f₀ 1 = g 1
          rw [map_one, map_one],
        fun b => by
          rw [iterWildBasis_zero_apply', iterWildBasis_zero_apply']
          change f₀ 1 = g 1
          rw [map_one, map_one]⟩
  | s + 1, g, hg => by
      let prev1 := iterWildStage q hq u₁ α₁ β₁ st1_0 s
      let prev2 := iterWildStage q hq u₂ α₂ β₂ st2_0 s
      let rhs1 : prev1.Ring := -prev1.baseMap u₁ * prev1.w s + wildPerturb u₁ α₁ β₁ s prev1
      let rhs2 : prev2.Ring := -prev2.baseMap u₂ * prev2.w s + wildPerturb u₂ α₂ β₂ s prev2
      let P1 : prev1.Ring[X] := stepPoly q 1 rhs1
      let P2 : prev2.Ring[X] := stepPoly q 1 rhs2
      let gPrev : prev2.Ring →+* L := g.comp (AdjoinRoot.of P2)
      have hgPrev : gPrev.comp (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap = g₀ := hg
      obtain ⟨fPrev, hfPrev_alg, hfPrev_base, hfPrev_w, hfPrev_basis⟩ :=
        iterWildStage_pullback_hom q hq u₁ α₁ β₁ st1_0 h1_0 u₂ α₂ β₂ st2_0 h2_0 ψ₁ ψ₂ hu hα hβ
          f₀ g₀ hf₀ hg₀ s gPrev hgPrev
      have hgPrev_base : gPrev.comp prev2.baseMap = ψ₂ := by
        apply RingHom.ext; intro c
        have h1 : (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 s).algebraMap (st2_0.baseMap c) = prev2.baseMap c := by
          have haux : ∀ (k : ℕ) (x : B₂),
              (iterWildAlgebra q hq u₂ α₂ β₂ st2_0 k).algebraMap (st2_0.baseMap x) =
                (iterWildStage q hq u₂ α₂ β₂ st2_0 k).baseMap x := by
            intro k; induction k with
            | zero => intro x; rfl
            | succ k ihk => intro x; change AdjoinRoot.of _ _ = AdjoinRoot.of _ _; congr 1; exact ihk x
          exact haux s c
        change gPrev (prev2.baseMap c) = ψ₂ c
        rw [← h1]
        exact (DFunLike.congr_fun hgPrev (st2_0.baseMap c)).trans (DFunLike.congr_fun hg₀ c)
      have hrhs_eq : fPrev rhs1 = gPrev rhs2 := by
        have hb1 : ∀ x, fPrev (prev1.baseMap x) = ψ₁ x := fun x => DFunLike.congr_fun hfPrev_base x
        have hb2 : ∀ x, gPrev (prev2.baseMap x) = ψ₂ x := fun x => DFunLike.congr_fun hgPrev_base x
        have hsum :
            (∑ k ∈ Finset.Icc 1 s, ψ₁ (α₁ k) * (fPrev (prev1.w (s + 1 - k)) - ψ₁ u₁ * fPrev (prev1.w (s - k)))) =
            ∑ k ∈ Finset.Icc 1 s, ψ₂ (α₂ k) * (gPrev (prev2.w (s + 1 - k)) - ψ₂ u₂ * gPrev (prev2.w (s - k))) :=
          Finset.sum_congr rfl fun k hk => by
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [hα k, hu, hfPrev_w (s + 1 - k) (by omega), hfPrev_w (s - k) (by omega)]
        dsimp only [rhs1, rhs2, wildPerturb]
        simp only [map_add, map_mul, map_neg, map_sub, map_sum, hb1, hb2]
        rw [hsum, hu, hβ s, hfPrev_w s le_rfl]
      let g' : AdjoinRoot P2 →+* L := g
      let y : L := g' (AdjoinRoot.root P2)
      have hy_root : eval₂ fPrev y P1 = 0 := by
        have hg0' : g' (eval₂ (AdjoinRoot.of P2) (AdjoinRoot.root P2) P2) = 0 := by
          rw [AdjoinRoot.eval₂_root P2, map_zero]
        rw [Polynomial.hom_eval₂] at hg0'
        dsimp only [P1, P2, stepPoly] at hg0' ⊢
        simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, map_one, one_mul] at hg0' ⊢
        rwa [hrhs_eq]
      let f : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).Ring →+* L := AdjoinRoot.lift fPrev y hy_root
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · apply RingHom.ext; intro z
        change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 _) = f₀ z
        rw [AdjoinRoot.lift_of]
        exact DFunLike.congr_fun hfPrev_alg z
      · apply RingHom.ext; intro c
        change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 (prev1.baseMap c)) = ψ₁ c
        rw [AdjoinRoot.lift_of]
        exact DFunLike.congr_fun hfPrev_base c
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w 0 = 1 := by
            change (if (0 : ℕ) = 0 then (1 : AdjoinRoot P1)
              else if (0 : ℕ) = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w 0)) = 1
            simp
          have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w 0 = 1 := by
            change (if (0 : ℕ) = 0 then (1 : AdjoinRoot P2)
              else if (0 : ℕ) = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w 0)) = 1
            simp
          rw [hL, hR, map_one, map_one]
        · by_cases htop : t = s + 1
          · subst htop
            have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w (s + 1) = AdjoinRoot.root P1 := by
              change (if s + 1 = 0 then (1 : AdjoinRoot P1)
                else if s + 1 = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w (s + 1))) =
                AdjoinRoot.root P1
              simp
            have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w (s + 1) = AdjoinRoot.root P2 := by
              change (if s + 1 = 0 then (1 : AdjoinRoot P2)
                else if s + 1 = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w (s + 1))) =
                AdjoinRoot.root P2
              simp
            rw [hL, hR]
            exact AdjoinRoot.lift_root hy_root
          · have hL : (iterWildStage q hq u₁ α₁ β₁ st1_0 (s + 1)).w t = AdjoinRoot.of P1 (prev1.w t) := by
              change (if t = 0 then (1 : AdjoinRoot P1)
                else if t = s + 1 then AdjoinRoot.root P1 else AdjoinRoot.of P1 (prev1.w t)) =
                AdjoinRoot.of P1 (prev1.w t)
              simp [ht0, htop]
            have hR : (iterWildStage q hq u₂ α₂ β₂ st2_0 (s + 1)).w t = AdjoinRoot.of P2 (prev2.w t) := by
              change (if t = 0 then (1 : AdjoinRoot P2)
                else if t = s + 1 then AdjoinRoot.root P2 else AdjoinRoot.of P2 (prev2.w t)) =
                AdjoinRoot.of P2 (prev2.w t)
              simp [ht0, htop]
            rw [hL, hR]
            change AdjoinRoot.lift fPrev y hy_root (AdjoinRoot.of P1 (prev1.w t)) = gPrev (prev2.w t)
            rw [AdjoinRoot.lift_of]
            exact hfPrev_w t (by omega)
      · intro b
        let bTail : Fin s → Fin q := fun j => b j.succ
        have hb1 : iterWildBasis q hq u₁ α₁ β₁ st1_0 (s + 1) b =
            AdjoinRoot.of P1 (iterWildBasis q hq u₁ α₁ β₁ st1_0 s bTail) * (AdjoinRoot.root P1) ^ (b 0).val :=
          iterWildBasis_succ_apply' q hq u₁ α₁ β₁ st1_0 s b
        have hb2 : iterWildBasis q hq u₂ α₂ β₂ st2_0 (s + 1) b =
            AdjoinRoot.of P2 (iterWildBasis q hq u₂ α₂ β₂ st2_0 s bTail) * (AdjoinRoot.root P2) ^ (b 0).val :=
          iterWildBasis_succ_apply' q hq u₂ α₂ β₂ st2_0 s b
        rw [hb1, hb2]
        change AdjoinRoot.lift fPrev y hy_root
            (AdjoinRoot.of P1 (iterWildBasis q hq u₁ α₁ β₁ st1_0 s bTail) * (AdjoinRoot.root P1) ^ (b 0).val) =
          g' (AdjoinRoot.of P2 (iterWildBasis q hq u₂ α₂ β₂ st2_0 s bTail) * (AdjoinRoot.root P2) ^ (b 0).val)
        rw [map_mul, map_mul, map_pow, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
        exact congrArg (· * y ^ (b 0).val) (hfPrev_basis bTail)

set_option maxHeartbeats 4000000 in
theorem affineTower_pullback_hom {E B₁ B₂ L : Type*}
    [Field E] [CommRing B₁] [Nontrivial B₁] [CommRing B₂] [Nontrivial B₂] [CommRing L]
    (q : ℕ) (hq : 2 ≤ q)
    (x₁ : B₁) (c₁ : E →+* B₁) (u₁ : ℕ → B₁)
    (x₂ : B₂) (c₂ : E →+* B₂) (u₂ : ℕ → B₂)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (ψ₁ : B₁ →+* L) (ψ₂ : B₂ →+* L)
    (hx : ψ₁ x₁ = ψ₂ x₂) (hc : ∀ e : E, ψ₁ (c₁ e) = ψ₂ (c₂ e)) :
    ∀ (n : ℕ),
      (∀ i < n, ψ₁ (u₁ i) = ψ₂ (u₂ i)) →
      ∀ (g : (affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n).Ring →+* L),
        g.comp (affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n).baseMap = ψ₂ →
        ∃ f : (affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).Ring →+* L,
          f.comp (affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n).baseMap = ψ₁ ∧
          ∀ I : AffineTowerIdx q ell places n,
            f (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n I) =
              g (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n I)
  | 0, _, g, hg => by
      have hg0 : g.comp (iterWildAlgebra q hq x₂ (fun k => c₂ (α_inf k))
          (fun k => c₂ (β_inf k)) (initPureWildStage B₂) ell).algebraMap = ψ₂ := by
        apply RingHom.ext; intro b
        exact (congrArg g (iterWildAlgebra_map_baseMap_bridge q hq x₂ (fun k => c₂ (α_inf k))
          (fun k => c₂ (β_inf k)) (initPureWildStage B₂) ell b)).trans (DFunLike.congr_fun hg b)
      obtain ⟨f, _, hf_base, _, hf_basis⟩ :=
        iterWildStage_pullback_hom q hq x₁ (fun k => c₁ (α_inf k)) (fun k => c₁ (β_inf k))
          (initPureWildStage B₁) rfl x₂ (fun k => c₂ (α_inf k)) (fun k => c₂ (β_inf k))
          (initPureWildStage B₂) rfl ψ₁ ψ₂ hx (fun k => hc (α_inf k)) (fun k => hc (β_inf k))
          ψ₁ ψ₂ rfl rfl ell g hg0
      exact ⟨f, hf_base, hf_basis⟩
  | n + 1, hu, g, hg => by
      let prev1 := affineTowerStage q hq x₁ c₁ u₁ ell α_inf β_inf places n
      let prev2 := affineTowerStage q hq x₂ c₂ u₂ ell α_inf β_inf places n
      let pl := places n
      let stKum1 := initKummerStage prev1.Ring q hq (prev1.baseMap (u₁ n)) (prev1.baseMap (c₁ pl.c₀))
      let stKum2 := initKummerStage prev2.Ring q hq (prev2.baseMap (u₂ n)) (prev2.baseMap (c₂ pl.c₀))
      let P0_1 : prev1.Ring[X] := stepPoly (q - 1) 0 (-prev1.baseMap (c₁ pl.c₀) * prev1.baseMap (u₁ n))
      let P0_2 : prev2.Ring[X] := stepPoly (q - 1) 0 (-prev2.baseMap (c₂ pl.c₀) * prev2.baseMap (u₂ n))
      let stW1 := iterWildStage q hq (prev1.baseMap (u₁ n))
        (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) stKum1 pl.depth
      let stW2 := iterWildStage q hq (prev2.baseMap (u₂ n))
        (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 pl.depth
      let gKum : stKum2.Ring →+* L :=
        g.comp (iterWildAlgebra q hq (prev2.baseMap (u₂ n))
          (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 pl.depth).algebraMap
      let gPrev : prev2.Ring →+* L := gKum.comp stKum2.baseMap
      have hgPrev_eq : gPrev = g.comp stW2.baseMap := by
        apply RingHom.ext; intro z
        change g ((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap (stKum2.baseMap z)) =
          g (stW2.baseMap z)
        have haux : ∀ (k : ℕ) (x : prev2.Ring),
            (iterWildAlgebra q hq (prev2.baseMap (u₂ n))
              (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 k).algebraMap
                (stKum2.baseMap x) =
              (iterWildStage q hq (prev2.baseMap (u₂ n))
                (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 k).baseMap x := by
          intro k; induction k with
          | zero => intro x; rfl
          | succ k ihk => intro x; change AdjoinRoot.of _ _ = AdjoinRoot.of _ _; congr 1; exact ihk x
        rw [haux pl.depth z]
      have hgPrev_base : gPrev.comp prev2.baseMap = ψ₂ := by
        apply RingHom.ext; intro c
        change gPrev (prev2.baseMap c) = ψ₂ c
        rw [hgPrev_eq]
        exact DFunLike.congr_fun hg c
      obtain ⟨fPrev, hfPrev_base, hfPrev_basis⟩ :=
        affineTower_pullback_hom q hq x₁ c₁ u₁ x₂ c₂ u₂ ell α_inf β_inf places ψ₁ ψ₂ hx hc n
          (fun i hi => hu i (Nat.lt_succ_of_lt hi)) gPrev hgPrev_base
      let gKum' : AdjoinRoot P0_2 →+* L := gKum
      let ζ : L := gKum' (AdjoinRoot.root P0_2)
      have hζ_root : eval₂ fPrev ζ P0_1 = 0 := by
        have h0 : eval₂ gPrev ζ P0_2 = 0 := by
          have h0' : gKum' (eval₂ (AdjoinRoot.of P0_2) (AdjoinRoot.root P0_2) P0_2) = 0 := by
            rw [AdjoinRoot.eval₂_root P0_2, map_zero]
          rw [Polynomial.hom_eval₂] at h0'
          exact h0'
        dsimp only [P0_1, P0_2, stepPoly] at h0 ⊢
        simp only [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_zero,
          map_zero, zero_mul, sub_zero] at h0 ⊢
        rw [map_mul, map_neg] at h0 ⊢
        have hc1 : fPrev (prev1.baseMap (c₁ pl.c₀)) = gPrev (prev2.baseMap (c₂ pl.c₀)) :=
          (DFunLike.congr_fun hfPrev_base (c₁ pl.c₀)).trans
            ((hc pl.c₀).trans (DFunLike.congr_fun hgPrev_base (c₂ pl.c₀)).symm)
        have hu1 : fPrev (prev1.baseMap (u₁ n)) = gPrev (prev2.baseMap (u₂ n)) :=
          (DFunLike.congr_fun hfPrev_base (u₁ n)).trans
            ((hu n (Nat.lt_succ_self n)).trans (DFunLike.congr_fun hgPrev_base (u₂ n)).symm)
        rw [hc1, hu1]
        exact h0
      let fKum : stKum1.Ring →+* L := AdjoinRoot.lift fPrev ζ hζ_root
      have hfKum_base : fKum.comp stKum1.baseMap = fPrev := by
        apply RingHom.ext; intro z
        change AdjoinRoot.lift fPrev ζ hζ_root (AdjoinRoot.of P0_1 z) = fPrev z
        rw [AdjoinRoot.lift_of]
      obtain ⟨f, hf_alg, hf_base, _, hf_wbasis⟩ :=
        iterWildStage_pullback_hom q hq (prev1.baseMap (u₁ n))
          (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) stKum1 rfl
          (prev2.baseMap (u₂ n)) (fun k => prev2.baseMap (c₂ (pl.α k)))
          (fun k => prev2.baseMap (c₂ (pl.β k))) stKum2 rfl fPrev gPrev
          ((DFunLike.congr_fun hfPrev_base (u₁ n)).trans
            ((hu n (Nat.lt_succ_self n)).trans (DFunLike.congr_fun hgPrev_base (u₂ n)).symm))
          (fun k => (DFunLike.congr_fun hfPrev_base (c₁ (pl.α k))).trans
            ((hc (pl.α k)).trans (DFunLike.congr_fun hgPrev_base (c₂ (pl.α k))).symm))
          (fun k => (DFunLike.congr_fun hfPrev_base (c₁ (pl.β k))).trans
            ((hc (pl.β k)).trans (DFunLike.congr_fun hgPrev_base (c₂ (pl.β k))).symm))
          fKum gKum hfKum_base rfl pl.depth g rfl
      refine ⟨f, ?_, ?_⟩
      · change f.comp (stW1.baseMap.comp prev1.baseMap) = ψ₁
        rw [← RingHom.comp_assoc, hf_base, hfPrev_base]
      · rintro ⟨iPrev, ⟨jKum, wDig⟩⟩
        letI : Algebra B₁ prev1.Ring := affineTowerAlgebra q hq x₁ c₁ u₁ ell α_inf β_inf places n
        letI : Algebra B₂ prev2.Ring := affineTowerAlgebra q hq x₂ c₂ u₂ ell α_inf β_inf places n
        letI : Algebra prev1.Ring stW1.Ring :=
          twistedLangAlgebra prev1.Ring q hq (prev1.baseMap (u₁ n)) (prev1.baseMap (c₁ pl.c₀))
            (fun k => prev1.baseMap (c₁ (pl.α k))) (fun k => prev1.baseMap (c₁ (pl.β k))) pl.depth
        letI : Algebra prev2.Ring stW2.Ring :=
          twistedLangAlgebra prev2.Ring q hq (prev2.baseMap (u₂ n)) (prev2.baseMap (c₂ pl.c₀))
            (fun k => prev2.baseMap (c₂ (pl.α k))) (fun k => prev2.baseMap (c₂ (pl.β k))) pl.depth
        have hb1 : @id stW1.Ring (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))) =
            stW1.baseMap (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n iPrev) *
              (((iterWildAlgebra q hq _ _ _ stKum1 pl.depth).algebraMap
                  (@id stKum1.Ring (AdjoinRoot.root P0_1))) ^ jKum.val *
                iterWildBasis q hq _ _ _ stKum1 pl.depth wDig) := by
          change affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)) = _
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply']
          rfl
        have hb2 : @id stW2.Ring (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))) =
            stW2.baseMap (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n iPrev) *
              (((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap
                  (@id stKum2.Ring (AdjoinRoot.root P0_2))) ^ jKum.val *
                iterWildBasis q hq _ _ _ stKum2 pl.depth wDig) := by
          change affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)) = _
          rw [affineTowerBasis_succ_apply', twistedLangBasis_apply']
          rfl
        let gW2 : stW2.Ring →+* L := g
        change f (@id stW1.Ring (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig)))) =
          gW2 (@id stW2.Ring (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places (n + 1) (iPrev, (jKum, wDig))))
        rw [hb1, hb2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
        have hterm1 : f (stW1.baseMap (affineTowerBasis q hq x₁ c₁ u₁ ell α_inf β_inf places n iPrev)) =
            gW2 (stW2.baseMap (affineTowerBasis q hq x₂ c₂ u₂ ell α_inf β_inf places n iPrev)) :=
          (DFunLike.congr_fun hf_base _).trans
            ((hfPrev_basis iPrev).trans (DFunLike.congr_fun hgPrev_eq _))
        have hterm2 : f ((iterWildAlgebra q hq _ _ _ stKum1 pl.depth).algebraMap
              (@id stKum1.Ring (AdjoinRoot.root P0_1))) =
            gW2 ((iterWildAlgebra q hq _ _ _ stKum2 pl.depth).algebraMap
              (@id stKum2.Ring (AdjoinRoot.root P0_2))) :=
          (DFunLike.congr_fun hf_alg (@id stKum1.Ring (AdjoinRoot.root P0_1))).trans
            (AdjoinRoot.lift_root hζ_root)
        rw [hterm1, hterm2, hf_wbasis wDig]

set_option maxHeartbeats 4000000 in
theorem exists_movedInf_branches {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hc : ∀ i : Fin n, c ≠ (places i.val).center)
    (hInf_full : @Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell) = (p ^ f) ^ ell)
    (hFin_full : ∀ i : Fin n, @Fintype.card
      (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
        (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
      (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        (p ^ f - 1) * (p ^ f) ^ (places i.val).depth) :
    let γ : Fin n → E := fun i => (places i.val).center
    let st := movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places
    let b := affineTowerBasis (p ^ f) hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
    ∃ brInf : AffineTowerIdx (p ^ f) ell places n →
        @AlgHom E st.Ring (LaurentSeries E) _ _ _
          (movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places) _,
      (∀ β a, brInf β (st.baseMap a) = movedInfBaseMap c γ a) ∧
      (∀ β I, HasPoleLe 0 (brInf β (b I))) ∧
      (Matrix.of fun β I => brInf β (b I)).det ≠ 0 := by
  intro γ st b
  letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
  letI := affineTowerAlgebra (p ^ f) hq (movedX c γ) (movedConst c γ)
    (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
  let uPS : ℕ → PowerSeries E := fun k => if hk : k < n then movedInfUPS c γ hc ⟨k, hk⟩ else 0
  have huPS_const : ∀ i : Fin n, PowerSeries.constantCoeff (uPS i.val) = (c - γ i)⁻¹ := fun i => by
    dsimp only [uPS]; rw [dite_eq_left i.isLt]
    have hmul : (PowerSeries.C (c - γ i) + PowerSeries.X) * movedInfUPS c γ hc i = 1 :=
      movedInfUPS_mul c γ hc i
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero, map_one] at h0
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hc i)) (h0.trans (mul_inv_cancel₀ (sub_ne_zero.mpr (hc i))).symm)
  have hxPS_const : PowerSeries.constantCoeff (PowerSeries.C c + PowerSeries.X) = c := by
    rw [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  obtain ⟨σPS, τPS, hτPS_base, hτPS_const, _, hdetPS⟩ :=
    affineTower_split_branches p f hq ιF hcardF hfix (RingHom.id (PowerSeries E))
      (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS (fun _ => rfl)
      ell α_inf β_inf places
      ((@Fintype.card_congr _ _
        (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell)
        (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell)
        (Equiv.cast (by rw [RingHom.id_apply, hxPS_const]))).trans hInf_full) n
      (fun i => by rw [RingHom.id_apply, huPS_const i]; exact inv_ne_zero (sub_ne_zero.mpr (hc i)))
      (fun i =>
        (@Fintype.card_congr _ _
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - (places i.val).center)⁻¹)
            (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth)
          (Equiv.cast (by rw [RingHom.id_apply, huPS_const i]))).trans (hFin_full i))
  letI := affineTowerAlgebra (p ^ f) hq (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
    ell α_inf β_inf places n
  let bPS := affineTowerBasis (p ^ f) hq (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
    ell α_inf β_inf places n
  let ofPS : PowerSeries E →+* LaurentSeries E := HahnSeries.ofPowerSeries ℤ E
  have hpull : ∀ β : AffineTowerIdx (p ^ f) ell places n,
      ∃ fHom : st.Ring →+* LaurentSeries E,
        fHom.comp st.baseMap = movedInfBaseMap c γ ∧
        ∀ I : AffineTowerIdx (p ^ f) ell places n, fHom (b I) = ofPS (τPS β (bPS I)) := fun β =>
    affineTower_pullback_hom (p ^ f) hq
      (movedX c γ) (movedConst c γ) (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0)
      (PowerSeries.C c + PowerSeries.X) PowerSeries.C uPS
      ell α_inf β_inf places (movedInfBaseMap c γ) ofPS
      (movedInfBaseMap_X c γ) (movedInfBaseMap_const c γ) n
      (fun i hi => by
        dsimp only [uPS]; rw [dite_eq_left hi, dite_eq_left hi]
        exact movedInfBaseMap_U c γ hc ⟨i, hi⟩)
      (ofPS.comp (τPS β))
      (by
        apply RingHom.ext; intro g
        change ofPS (τPS β ((affineTowerStage _ _ _ _ _ _ _ _ _ n).baseMap g)) = ofPS g
        rw [hτPS_base β g]; rfl)
  let brInf : AffineTowerIdx (p ^ f) ell places n → (st.Ring →ₐ[E] LaurentSeries E) := fun β =>
    { Classical.choose (hpull β) with
      commutes' := fun e => by
        change Classical.choose (hpull β) (st.baseMap (movedConst c γ e)) = algebraMap E (LaurentSeries E) e
        have h1 : Classical.choose (hpull β) (st.baseMap (movedConst c γ e)) =
            movedInfBaseMap c γ (movedConst c γ e) :=
          DFunLike.congr_fun (Classical.choose_spec (hpull β)).1 (movedConst c γ e)
        rw [h1, movedInfBaseMap_const]
        exact (laurent_algebraMap_eq_ofPowerSeries_C e).symm }
  refine ⟨brInf,
    fun β a => DFunLike.congr_fun (Classical.choose_spec (hpull β)).1 a,
    fun β I => by
      change HasPoleLe 0 (Classical.choose (hpull β) (b I))
      rw [(Classical.choose_spec (hpull β)).2 I]
      exact hasPoleLe_zero_ofPowerSeries _, ?_⟩
  have hmat : (Matrix.of fun β I => brInf β (b I)) =
      (Matrix.of fun β I => τPS β (bPS I)).map ofPS := by
    apply Matrix.ext; intro β I
    simp only [Matrix.of_apply, Matrix.map_apply]
    exact (Classical.choose_spec (hpull β)).2 I
  rw [hmat]
  have hd := RingHom.map_det ofPS (Matrix.of fun β I => τPS β (bPS I))
  change ofPS (Matrix.of fun β I => τPS β (bPS I)).det =
    ((Matrix.of fun β I => τPS β (bPS I)).map ofPS).det at hd
  rw [← hd]
  have hunitPS : IsUnit (Matrix.of fun β I => τPS β (bPS I)).det :=
    branchMatrix_det_isUnit bPS τPS (by
      have hconst : (Matrix.of fun β I => PowerSeries.constantCoeff (τPS β (bPS I))) =
          Matrix.of fun β I => σPS β (bPS I) := by
        apply Matrix.ext; intro β I; exact hτPS_const β (bPS I)
      rwa [hconst])
  exact (hunitPS.map ofPS).ne_zero

set_option maxHeartbeats 4000000 in
def affineTowerClearExp {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) :
    ∀ n : ℕ, AffineTowerIdx q ell places n → ℕ
  | 0, b => wildClearExp q ell b
  | n + 1, (iPrev, dNew) =>
      affineTowerClearExp q ell places n iPrev + twistedClearExp q (places n).depth dNew

set_option maxHeartbeats 4000000 in
theorem affineTowerClearExp_le {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) :
    ∀ (n : ℕ) (I : AffineTowerIdx q ell places n),
      affineTowerClearExp q ell places n I ≤
        q * ell * ell + ∑ i : Fin n, (q + q * (places i.val).depth * (places i.val).depth)
  | 0, b => by
      simp only [affineTowerClearExp, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact wildClearExp_le q ell b
  | n + 1, (iPrev, dNew) => by
      have ih := affineTowerClearExp_le q ell places n iPrev
      have hnew := twistedClearExp_le q (places n).depth dNew
      change affineTowerClearExp q ell places n iPrev + twistedClearExp q (places n).depth dNew ≤ _
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← add_assoc]
      exact Nat.add_le_add ih hnew

set_option maxHeartbeats 4000000 in
def uniformClearMax {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) (n : ℕ) : ℕ :=
  (n + 1) * (q * ell * ell + ∑ i : Fin n, (q + q * (places i.val).depth * (places i.val).depth))

set_option maxHeartbeats 4000000 in
def uniformPointBound_D {E : Type*} [Zero E] (q ell : ℕ) (places : ℕ → PlaceSpec E) (n : ℕ) : ℕ :=
  affineTowerDeg q ell places n * uniformClearMax q ell places n + 1

set_option maxHeartbeats 4000000 in
theorem affineTowerBasis_cleared_integral {E : Type*} {A₀ A : Type u}
    [Field E] [CommRing A₀] [CommRing A] [Nontrivial A] [Algebra A₀ A]
    (q : ℕ) (hq : 2 ≤ q) (xA w : A) (cA : E →+* A) (uA : ℕ → A)
    (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E)
    (hw : IsIntegral A₀ w) (hwx : IsIntegral A₀ (w * xA))
    (hcA : ∀ e : E, IsIntegral A₀ (cA e)) :
    ∀ (n : ℕ),
      (∀ i < n, IsIntegral A₀ (w * uA i)) →
      ∀ (I : AffineTowerIdx q ell places n),
        let st := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
        @IsIntegral A₀ st.Ring _ _
          (RingHom.toAlgebra (st.baseMap.comp (algebraMap A₀ A)))
          (st.baseMap (w ^ affineTowerClearExp q ell places n I) *
            affineTowerBasis q hq xA cA uA ell α_inf β_inf places n I)
  | 0, _, b =>
      pureWildBasis_cleared_integral q hq xA w (fun k => cA (α_inf k)) (fun k => cA (β_inf k)) ell
        hw hwx (fun k => hcA (α_inf k)) (fun k => hcA (β_inf k)) b
  | n + 1, hwu, (iPrev, dNew) => by
      let prev := affineTowerStage q hq xA cA uA ell α_inf β_inf places n
      let pl := places n
      let stW := iterWildStage q hq (prev.baseMap (uA n))
        (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k)))
        (initKummerStage prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))) pl.depth
      letI : Algebra A₀ prev.Ring := RingHom.toAlgebra (prev.baseMap.comp (algebraMap A₀ A))
      letI : Algebra A₀ stW.Ring := RingHom.toAlgebra ((stW.baseMap.comp prev.baseMap).comp (algebraMap A₀ A))
      let liftPrev : prev.Ring →ₐ[A₀] stW.Ring :=
        { stW.baseMap with commutes' := fun _ => rfl }
      have hPrev_int : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev)) *
          stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) := by
        have ih := affineTowerBasis_cleared_integral q hq xA w cA uA ell α_inf β_inf places hw hwx hcA n
          (fun i hi => hwu i (Nat.lt_succ_of_lt hi)) iPrev
        have h1 : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev) *
            affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) := ih.map liftPrev
        rwa [map_mul stW.baseMap] at h1
      have hmapA_int : ∀ a : A, IsIntegral A₀ a → IsIntegral A₀ (prev.baseMap a) := fun a ha =>
        ha.map ({ prev.baseMap with commutes' := fun _ => rfl } : A →ₐ[A₀] prev.Ring)
      have hNew_int : IsIntegral A₀ (stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) *
          twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
            (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew) := by
        have h1 := twistedLangBasis_cleared_integral (A₀ := A₀) (B := prev.Ring) q hq
          (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀)) (prev.baseMap w)
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
          (hmapA_int w hw)
          (by rw [← map_mul]; exact hmapA_int (w * uA n) (hwu n (Nat.lt_succ_self n)))
          (hmapA_int (cA pl.c₀) (hcA pl.c₀))
          (fun k => hmapA_int (cA (pl.α k)) (hcA (pl.α k)))
          (fun k => hmapA_int (cA (pl.β k)) (hcA (pl.β k))) dNew
        have hpw : stW.baseMap ((prev.baseMap w) ^ twistedClearExp q pl.depth dNew) =
            stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) := by
          rw [map_pow prev.baseMap]
        rwa [hpw] at h1
      letI : Algebra A prev.Ring := affineTowerAlgebra q hq xA cA uA ell α_inf β_inf places n
      letI : Algebra prev.Ring stW.Ring :=
        twistedLangAlgebra prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
          (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth
      have hbasis_eq :
          @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) =
            stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev) *
              twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew :=
        affineTowerBasis_succ_apply' q hq xA cA uA ell α_inf β_inf places n iPrev dNew
      have hfac :
          (stW.baseMap.comp prev.baseMap) (w ^ affineTowerClearExp q ell places (n + 1) (iPrev, dNew)) *
              @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) =
            (stW.baseMap (prev.baseMap (w ^ affineTowerClearExp q ell places n iPrev)) *
              stW.baseMap (affineTowerBasis q hq xA cA uA ell α_inf β_inf places n iPrev)) *
            (stW.baseMap (prev.baseMap (w ^ twistedClearExp q pl.depth dNew)) *
              twistedLangBasis prev.Ring q hq (prev.baseMap (uA n)) (prev.baseMap (cA pl.c₀))
                (fun k => prev.baseMap (cA (pl.α k))) (fun k => prev.baseMap (cA (pl.β k))) pl.depth dNew) := by
        change stW.baseMap (prev.baseMap (w ^ (affineTowerClearExp q ell places n iPrev +
            twistedClearExp q pl.depth dNew))) *
            @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)) = _
        rw [pow_add, map_mul, map_mul, hbasis_eq]
        ring
      change IsIntegral A₀
        ((stW.baseMap.comp prev.baseMap) (w ^ affineTowerClearExp q ell places (n + 1) (iPrev, dNew)) *
          @id stW.Ring (affineTowerBasis q hq xA cA uA ell α_inf β_inf places (n + 1) (iPrev, dNew)))
      rw [hfac]
      exact hPrev_int.mul hNew_int

set_option maxHeartbeats 4000000 in
theorem hasPoleLe_poly_aeval_invX {E : Type*} [Field E] (P : E[X]) :
    HasPoleLe P.natDegree (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) P) := by
  intro j hj
  have hneg : ∃ d : ℕ, j = -(d : ℤ) ∧ P.natDegree < d := ⟨(-j).toNat, by omega, by omega⟩
  obtain ⟨d, rfl, hd⟩ := hneg
  rw [poly_aeval_invX_coeff_neg P d]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hd

set_option maxHeartbeats 4000000 in
private theorem isIntegral_of_algebraMap_eq {A₀ R : Type*} [CommRing A₀] [CommRing R]
    (alg₁ alg₂ : Algebra A₀ R) (h : ∀ a : A₀, alg₁.algebraMap a = alg₂.algebraMap a)
    {x : R} (hx : @IsIntegral A₀ R _ _ alg₁ x) : @IsIntegral A₀ R _ _ alg₂ x := by
  obtain ⟨f, hf_mon, hf_eval⟩ := hx
  refine ⟨f, hf_mon, ?_⟩
  have hhom : alg₁.algebraMap = alg₂.algebraMap := RingHom.ext h
  rwa [← hhom]

set_option maxHeartbeats 4000000 in
theorem movedTowerBasis_cleared_integral {E : Type*} [Field E] {n : ℕ}
    (q : ℕ) (hq : 2 ≤ q) (c : E) (ell : ℕ) (α_inf β_inf : ℕ → E) (places : ℕ → PlaceSpec E) :
    let γ : Fin n → E := fun i => (places i.val).center
    let W : E[X] := movedDenom c γ
    let st := movedTowerStage (n := n) q hq c ell α_inf β_inf places
    let algM := affineTowerAlgebra q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
    let algP : Algebra E[X] st.Ring :=
      RingHom.toAlgebra (algM.algebraMap.comp (algebraMap E[X] (MovedBase E c γ)))
    ∀ I : AffineTowerIdx q ell places n,
      @IsIntegral E[X] st.Ring _ _ algP
        (algP.algebraMap (W ^ affineTowerClearExp q ell places n I) *
          @id st.Ring (affineTowerBasis q hq (movedX c γ) (movedConst c γ)
            (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n I)) := by
  intro γ W st algM algP I
  letI : Algebra (MovedBase E c γ) st.Ring := algM
  letI : Algebra E[X] st.Ring := algP
  let wA : MovedBase E c γ := algebraMap E[X] (MovedBase E c γ) W
  have hw : IsIntegral E[X] wA := isIntegral_algebraMap
  have hwx : IsIntegral E[X] (wA * movedX c γ) := by
    have hW : W = X * ∏ i : Fin n, (1 + C (c - γ i) * X) := rfl
    have heq : wA * movedX c γ = algebraMap E[X] (MovedBase E c γ)
        ((∏ i : Fin n, (1 + C (c - γ i) * X)) * (C c * X + 1)) := by
      dsimp only [wA]
      rw [hW, map_mul, map_mul, map_add, map_mul, map_one]
      have h1 := movedXc_mul_movedX c γ
      unfold movedXc movedConst at h1
      rw [RingHom.comp_apply] at h1
      calc
        algebraMap E[X] (MovedBase E c γ) X *
            algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) * movedX c γ
          = algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) *
              (algebraMap E[X] (MovedBase E c γ) X * movedX c γ) := by ring
        _ = algebraMap E[X] (MovedBase E c γ) (∏ i : Fin n, (1 + C (c - γ i) * X)) *
              (algebraMap E[X] (MovedBase E c γ) (C c) * algebraMap E[X] (MovedBase E c γ) X + 1) := by
              rw [h1]
    rw [heq]; exact isIntegral_algebraMap
  have hwu : ∀ i < n, IsIntegral E[X]
      (wA * (if hk : i < n then movedU c γ ⟨i, hk⟩ else 0)) := fun i hi => by
    rw [dite_eq_left hi]
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨qPoly, hqPoly⟩ : (1 + C (c - γ j) * X) ∣ W :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) X
    have heq : wA * movedU c γ j = algebraMap E[X] (MovedBase E c γ) (qPoly * X) := by
      dsimp only [wA]
      rw [hqPoly, map_mul, map_mul]
      calc
        algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ j) * X) *
            algebraMap E[X] (MovedBase E c γ) qPoly * movedU c γ j
          = algebraMap E[X] (MovedBase E c γ) qPoly *
              (algebraMap E[X] (MovedBase E c γ) (1 + C (c - γ j) * X) * movedU c γ j) := by ring
        _ = algebraMap E[X] (MovedBase E c γ) qPoly * movedXc c γ := by rw [movedWi_mul_movedU c γ j]
        _ = algebraMap E[X] (MovedBase E c γ) qPoly * algebraMap E[X] (MovedBase E c γ) X := rfl
    rw [heq]; exact isIntegral_algebraMap
  have hcA : ∀ e : E, IsIntegral E[X] (movedConst c γ e) := fun e => isIntegral_algebraMap
  have hraw := affineTowerBasis_cleared_integral (A₀ := E[X]) q hq (movedX c γ) wA (movedConst c γ)
    (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places hw hwx hcA n hwu I
  have halg_eq : ∀ p : E[X],
      st.baseMap (algebraMap E[X] (MovedBase E c γ) p) =
        (algebraMap (MovedBase E c γ) st.Ring) (algebraMap E[X] (MovedBase E c γ) p) := fun p =>
    (affineTowerAlgebra_map_eq_baseMap q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n
      (algebraMap E[X] (MovedBase E c γ) p)).symm
  have hraw' := isIntegral_of_algebraMap_eq
    (RingHom.toAlgebra (st.baseMap.comp (algebraMap E[X] (MovedBase E c γ))))
    (RingHom.toAlgebra ((algebraMap (MovedBase E c γ) st.Ring).comp (algebraMap E[X] (MovedBase E c γ))))
    halg_eq hraw
  have hpow_eq : st.baseMap (wA ^ affineTowerClearExp q ell places n I) =
      algebraMap E[X] st.Ring (W ^ affineTowerClearExp q ell places n I) := by
    dsimp only [wA]
    rw [← map_pow]
    exact halg_eq (W ^ affineTowerClearExp q ell places n I)
  change IsIntegral E[X] (st.baseMap (wA ^ affineTowerClearExp q ell places n I) *
    @id st.Ring (affineTowerBasis q hq (movedX c γ) (movedConst c γ)
      (fun k => if hk : k < n then movedU c γ ⟨k, hk⟩ else 0) ell α_inf β_inf places n I)) at hraw'
  rwa [hpow_eq] at hraw'

set_option maxHeartbeats 4000000 in
def movedGoodBaseLift {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    MovedBase E c γ →+* PowerSeries E :=
  let fPS : E[X] →+* PowerSeries E := (Polynomial.aeval (PowerSeries.C a + PowerSeries.X)).toRingHom
  have hunitW : IsUnit (fPS (movedDenom c γ)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have hcomp : PowerSeries.constantCoeff.comp fPS = (Polynomial.aeval a).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro e
        change PowerSeries.constantCoeff (Polynomial.aeval _ (C e)) = Polynomial.aeval a (C e)
        rw [Polynomial.aeval_C, Polynomial.aeval_C]
        change PowerSeries.constantCoeff (PowerSeries.C e) = e
        exact PowerSeries.constantCoeff_C e
      · change PowerSeries.constantCoeff (Polynomial.aeval _ X) = Polynomial.aeval a X
        rw [Polynomial.aeval_X, Polynomial.aeval_X, map_add, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, add_zero]
    rw [show PowerSeries.constantCoeff (fPS (movedDenom c γ)) = (movedDenom c γ).eval a from
      DFunLike.congr_fun hcomp (movedDenom c γ)]
    exact isUnit_iff_ne_zero.mpr ha
  IsLocalization.lift (M := Submonoid.powers (movedDenom c γ)) (g := fPS) fun ⟨y, hy⟩ => by
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (movedDenom c γ)).mp hy
    rw [map_pow]; exact hunitW.pow k

set_option maxHeartbeats 4000000 in
theorem movedGoodBaseLift_xc {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    movedGoodBaseLift c γ a ha (movedXc c γ) = PowerSeries.C a + PowerSeries.X := by
  unfold movedGoodBaseLift movedXc; dsimp only
  rw [IsLocalization.lift_eq]
  exact Polynomial.aeval_X _

set_option maxHeartbeats 4000000 in
theorem movedGoodBaseLift_const {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) (e : E) :
    movedGoodBaseLift c γ a ha (movedConst c γ e) = PowerSeries.C e := by
  unfold movedGoodBaseLift movedConst; dsimp only
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  exact Polynomial.aeval_C _ e

set_option maxHeartbeats 4000000 in
theorem movedGoodBaseLift_constComp {E : Type*} [Field E] {n : ℕ} (c : E) (γ : Fin n → E)
    (a : E) (ha : (movedDenom c γ).eval a ≠ 0) :
    PowerSeries.constantCoeff.comp (movedGoodBaseLift c γ a ha) =
      (movedBaseEval c γ (movedGoodCoordEquiv c γ ⟨a, ha⟩)).toRingHom := by
  let xA := movedGoodCoordEquiv c γ ⟨a, ha⟩
  apply localizationAway_ringHom_ext (movedDenom c γ)
  have hcomp :
      (PowerSeries.constantCoeff.comp (movedGoodBaseLift c γ a ha)).comp (algebraMap E[X] _) =
        (movedBaseEval c γ xA).toRingHom.comp (algebraMap E[X] _) := by
    apply Polynomial.ringHom_ext
    · intro e
      change PowerSeries.constantCoeff (movedGoodBaseLift c γ a ha (movedConst c γ e)) =
        movedBaseEval c γ xA (algebraMap E[X] _ (C e))
      rw [movedGoodBaseLift_const, PowerSeries.constantCoeff_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply E E[X] (MovedBase E c γ),
        (movedBaseEval c γ xA).commutes e]
      rfl
    · change PowerSeries.constantCoeff (movedGoodBaseLift c γ a ha (movedXc c γ)) =
        movedBaseEval c γ xA (movedXc c γ)
      rw [movedGoodBaseLift_xc, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        (add_zero), movedBaseEval_xc]
      exact (congrArg Subtype.val ((movedGoodCoordEquiv c γ).symm_apply_apply ⟨a, ha⟩)).symm
  exact fun p => DFunLike.congr_fun hcomp p

set_option maxHeartbeats 4000000 in
theorem exists_movedTowerPointBoundData {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    (c : E) (hc : ∀ i : Fin n, c ≠ γ i)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (hsplit_c : 0 < splitLangCount p f γ m ell cTwist c hc)
    (hDom : let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
            let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
            let places := placeSpecOfTwists γ m cTwist.1
            IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring) :
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    let places := placeSpecOfTwists γ m cTwist.1
    let algE := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
    ∃ d : @PointBoundData E (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring _ _ _ algE,
      @PointBoundData.m E _ _ _ _ algE d = affineTowerDeg (p ^ f) ell places n ∧
      @PointBoundData.D E _ _ _ _ algE d = uniformPointBound_D (p ^ f) ell places n ∧
      @PointBoundData.Pts E _ _ _ _ algE d =
        @Finset.univ (MovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places)
          (instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places) := by
  intro α_inf β_inf places algE
  letI := algE
  letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
  haveI : IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring := hDom
  have hplaces_eq : ∀ i : Fin n, places i.val =
      { center := γ i
        c₀ := constant E (m i) (cTwist.1 i).val
        hc₀ := ((cTwist.1 i).isUnit.map (constant E (m i))).ne_zero
        α := fun j => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val j
        β := fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)
        depth := m i } := fun i => by dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  have hγ_eq : (fun i : Fin n => (places i.val).center) = γ := funext fun i => by rw [hplaces_eq i]
  have hc' : ∀ i : Fin n, c ≠ (places i.val).center := fun i => by rw [hplaces_eq i]; exact hc i
  let γP : Fin n → E := fun i => (places i.val).center
  let A := MovedBase E c γP
  let st := movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places
  let R := st.Ring
  haveI : IsDomain R := hDom
  letI : Algebra A R := affineTowerAlgebra (p ^ f) hq (movedX c γP) (movedConst c γP)
    (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n
  letI : Algebra E[X] R := RingHom.toAlgebra ((algebraMap A R).comp (algebraMap E[X] A))
  have halgAR : ∀ a : A, algebraMap A R a = st.baseMap a := fun a =>
    affineTowerAlgebra_map_eq_baseMap (p ^ f) hq (movedX c γP) (movedConst c γP)
      (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n a
  haveI : IsScalarTower E[X] A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower E E[X] R := IsScalarTower.of_algebraMap_eq fun e => by
    change st.baseMap (movedConst c γP e) = algebraMap A R (movedConst c γP e)
    exact (halgAR (movedConst c γP e)).symm
  let b : Module.Basis (AffineTowerIdx (p ^ f) ell places n) A R :=
    affineTowerBasis (p ^ f) hq (movedX c γP) (movedConst c γP)
      (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0) ell α_inf β_inf places n

  letI : Fintype (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E) :=
    instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell
  letI : ∀ i : Fin n, Fintype (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
      (constant E (m i) (cTwist.1 i).val)
      (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
      (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
    fun i => instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i)
  have hprod_pos : 0 < Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E) *
      ∏ i : Fin n, Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) := by
    rw [← splitLangCount_eq_prod_algHom p f hq γ m ell cTwist c hc]
    exact hsplit_c
  have hInf_c_full : @Fintype.card (PureWildTower E (p ^ f) hq c α_inf β_inf ell →ₐ[E] E)
      (instFintypePureWildAlgHom (p ^ f) hq c α_inf β_inf ell) = (p ^ f) ^ ell :=
    card_pureWildLang_of_nonempty p f hq ιF hcardF hfix ell c cTwist.2
      (Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right hprod_pos))
  have hFin_c_full : ∀ i : Fin n, @Fintype.card
      (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
        (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
      (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        (p ^ f - 1) * (p ^ f) ^ (places i.val).depth := fun i => by
    have hi_pos : 0 < Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
        (constant E (m i) (cTwist.1 i).val)
        (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
        (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) := by
      have hpr := Nat.pos_of_mul_pos_left hprod_pos
      exact Nat.pos_of_ne_zero fun h0 => by
        have hmul0 : (∏ j : Fin n, Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ j)⁻¹)
            (constant E (m j) (cTwist.1 j).val)
            (fun k => truncCoeff (m j) (truncUnitEquiv E (m j) (cTwist.1 j)⁻¹).2.val.val k)
            (fun s => truncCoeff (m j) (truncUnitEquiv E (m j) (cTwist.1 j)⁻¹).2.val.val (s + 1)) (m j) →ₐ[E] E)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        omega
    have hcard_i := card_twistedLang_of_nonempty p f hq ιF hcardF hfix (m i) (hc i) (cTwist.1 i)
      (Fintype.card_pos_iff.mp hi_pos)
    have hcard_eq :
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((c - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
        @Fintype.card (TwistedLangTower E (p ^ f) hq ((c - γ i)⁻¹)
          (constant E (m i) (cTwist.1 i).val)
          (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
          (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i)) :=
      @Fintype.card_congr _ _
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
        (instFintypeTwistedLangAlgHom (p ^ f) hq ((c - γ i)⁻¹) _ _ _ (m i))
        (Equiv.cast (by rw [hplaces_eq i]))
    have hdepth : (places i.val).depth = m i := by rw [hplaces_eq i]
    exact (hcard_eq.trans hcard_i).trans (congrArg (fun d => (p ^ f - 1) * (p ^ f) ^ d) hdepth.symm)

  have hbrInf_ex := exists_movedInf_branches (n := n) p f hq ιF hcardF hfix c ell α_inf β_inf
    places hc' hInf_c_full hFin_c_full
  let brInf : AffineTowerIdx (p ^ f) ell places n → (R →ₐ[E] LaurentSeries E) :=
    Classical.choose hbrInf_ex
  have hbrInf_base : ∀ β a, brInf β (st.baseMap a) = movedInfBaseMap c γP a :=
    (Classical.choose_spec hbrInf_ex).1
  have hbrInf_reg : ∀ β I, HasPoleLe 0 (brInf β (b I)) :=
    (Classical.choose_spec hbrInf_ex).2.1
  have hbrInf_det : (Matrix.of fun β I => brInf β (b I)).det ≠ 0 :=
    (Classical.choose_spec hbrInf_ex).2.2
  have hbrInf_X : ∀ β, brInf β (algebraMap E[X] R X) = HahnSeries.single (-1 : ℤ) (1 : E) := fun β => by
    change brInf β (algebraMap A R (movedXc c γP)) = _
    rw [halgAR, hbrInf_base, movedInfBaseMap_xc]
  let np : R → E[X] := normPoly b (movedToFrac c γP) (movedToFrac_injective c γP)
  have hnp_ne : ∀ g : R, IsIntegral E[X] g → g ≠ 0 → np g ≠ 0 := fun g hg hne =>
    normPoly_ne_zero b (movedToFrac c γP) (movedToFrac_injective c γP) g hg hne
  let infAlg : A →ₐ[E] LaurentSeries E :=
    { movedInfBaseMap c γP with
      commutes' := fun e => by
        rw [IsScalarTower.algebraMap_apply E E[X] A, Polynomial.algebraMap_eq]
        change movedInfBaseMap c γP (movedConst c γP e) = algebraMap E (LaurentSeries E) e
        rw [movedInfBaseMap_const]
        exact (laurent_algebraMap_eq_ofPowerSeries_C e).symm }
  have hnp_inf : ∀ g : R, IsIntegral E[X] g →
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) (np g) =
        ∏ β : AffineTowerIdx (p ^ f) ell places n, brInf β g := fun g hg => by
    have haev := aeval_normPoly_eq_map_norm b (movedToFrac c γP) (movedToFrac_injective c γP) infAlg g hg
    have hX : infAlg (algebraMap E[X] A X) = HahnSeries.single (-1 : ℤ) (1 : E) := movedInfBaseMap_xc c γP
    rw [hX] at haev
    rw [haev]
    exact norm_map_eq_prod_branches_laurent b (movedInfBaseMap c γP)
      (fun β => (brInf β).toRingHom)
      (fun β a => by rw [halgAR]; exact hbrInf_base β a) hbrInf_det g

  let Pts : Finset (R →ₐ[E] E) := Finset.univ
  have hgood_branches : ∀ a : E,
      (∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a) →
      ∃ (haW : (movedDenom c γP).eval a ≠ 0)
        (σ : AffineTowerIdx (p ^ f) ell places n → (R →+* E))
        (τ : AffineTowerIdx (p ^ f) ell places n → (R →+* PowerSeries E)),
        (∀ idx x, τ idx (st.baseMap x) = movedGoodBaseLift c γP a haW x) ∧
        (∀ idx z, PowerSeries.constantCoeff (τ idx z) = σ idx z) ∧
        (∀ ψ : R →+* E, ψ.comp st.baseMap =
          (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom →
          ∃! idx, σ idx = ψ) ∧
        IsUnit (Matrix.of fun idx₁ idx₂ => σ idx₁ (b idx₂)).det := fun a ⟨φ₀, hφ₀⟩ => by
    let x := (movedTowerPointsEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places φ₀).1
    have ha_eq : a = (x.val - c)⁻¹ := hφ₀.symm.trans (movedTowerPointsEquiv_xc _ _ _ _ _ _ _ φ₀)
    have haW : (movedDenom c γP).eval a ≠ 0 := by
      rw [ha_eq]; exact ((movedGoodCoordEquiv c γP).symm x).property
    have hx_eq : movedGoodCoordEquiv c γP ⟨a, haW⟩ = x := by
      apply Subtype.ext
      have h1 := congrArg Subtype.val ((movedGoodCoordEquiv c γP).apply_symm_apply x)
      change c + a⁻¹ = x.val
      rw [ha_eq]; exact h1
    let eF := movedTowerFibreEquiv (n := n) (p ^ f) hq c ell α_inf β_inf places x
    let pair := eF ⟨φ₀, movedTowerPointsEquiv_xc _ _ _ _ _ _ _ φ₀⟩
    have hInf_x : @Fintype.card (PureWildTower E (p ^ f) hq x.val α_inf β_inf ell →ₐ[E] E)
        (instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell) = (p ^ f) ^ ell :=
      card_pureWildLang_of_nonempty p f hq ιF hcardF hfix ell x.val cTwist.2 ⟨pair.1⟩
    have hFin_x : ∀ i : Fin n, @Fintype.card
        (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
          (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
        (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
          (p ^ f - 1) * (p ^ f) ^ (places i.val).depth := fun i => by
      have hxγ : x.val ≠ γ i := by have := x.property.2 i; rwa [hplaces_eq i] at this
      have hne_i : Nonempty (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹)
          (constant E (m i) (cTwist.1 i).val)
          (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
          (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E) :=
        ⟨cast (by rw [hplaces_eq i]) (pair.2 i)⟩
      have hcard_i := card_twistedLang_of_nonempty p f hq ιF hcardF hfix (m i) hxγ (cTwist.1 i) hne_i
      have hcard_eq :
          @Fintype.card (TwistedLangTower E (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
            (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth →ₐ[E] E)
            (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _) =
          @Fintype.card (TwistedLangTower E (p ^ f) hq ((x.val - γ i)⁻¹)
            (constant E (m i) (cTwist.1 i).val)
            (fun k => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val k)
            (fun s => truncCoeff (m i) (truncUnitEquiv E (m i) (cTwist.1 i)⁻¹).2.val.val (s + 1)) (m i) →ₐ[E] E)
            (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - γ i)⁻¹) _ _ _ (m i)) :=
        @Fintype.card_congr _ _
          (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
          (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - γ i)⁻¹) _ _ _ (m i))
          (Equiv.cast (by rw [hplaces_eq i]))
      have hdepth : (places i.val).depth = m i := by rw [hplaces_eq i]
      exact (hcard_eq.trans hcard_i).trans (congrArg (fun d => (p ^ f - 1) * (p ^ f) ^ d) hdepth.symm)
    have hconstX : PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedX c γP)) = x.val := by
      have h1 := DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) (movedX c γP)
      change PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedX c γP)) =
        movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩) (movedX c γP) at h1
      rw [h1, hx_eq, movedBaseEval_X]
    have hconstU : ∀ i : Fin n, PowerSeries.constantCoeff
        (movedGoodBaseLift c γP a haW (if hk : i.val < n then movedU c γP ⟨i.val, hk⟩ else 0)) =
        (x.val - (places i.val).center)⁻¹ := fun i => by
      rw [dite_eq_left i.isLt]
      have h1 := DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) (movedU c γP i)
      change PowerSeries.constantCoeff (movedGoodBaseLift c γP a haW (movedU c γP i)) =
        movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩) (movedU c γP i) at h1
      rw [h1, hx_eq, movedBaseEval_U]
    obtain ⟨σ, τ, hτ_base, hτ_const, hσ_all, hdet⟩ :=
      affineTower_split_branches p f hq ιF hcardF hfix (movedGoodBaseLift c γP a haW)
        (movedX c γP) (movedConst c γP) (fun k => if hk : k < n then movedU c γP ⟨k, hk⟩ else 0)
        (movedGoodBaseLift_const c γP a haW) ell α_inf β_inf places
        ((@Fintype.card_congr _ _
          (instFintypePureWildAlgHom (p ^ f) hq _ α_inf β_inf ell)
          (instFintypePureWildAlgHom (p ^ f) hq x.val α_inf β_inf ell)
          (Equiv.cast (by rw [hconstX]))).trans hInf_x) n
        (fun i => by rw [hconstU i]; exact inv_ne_zero (sub_ne_zero.mpr (x.property.2 i)))
        (fun i =>
          (@Fintype.card_congr _ _
            (instFintypeTwistedLangAlgHom (p ^ f) hq _ _ _ _ _)
            (instFintypeTwistedLangAlgHom (p ^ f) hq ((x.val - (places i.val).center)⁻¹)
              (places i.val).c₀ (places i.val).α (places i.val).β (places i.val).depth)
            (Equiv.cast (by rw [hconstU i]))).trans (hFin_x i))
    refine ⟨haW, σ, τ, hτ_base, hτ_const, ?_, hdet⟩
    intro ψ hψ
    exact hσ_all ψ (hψ.trans (movedGoodBaseLift_constComp c γP a haW).symm)

  have hbr_of_φ : ∀ φ : R →ₐ[E] E,
      let a := φ (st.baseMap (movedXc c γP))
      let hex := hgood_branches a ⟨φ, rfl⟩
      let haW := Classical.choose hex
      let σ := Classical.choose (Classical.choose_spec hex)
      ∃! idx : AffineTowerIdx (p ^ f) ell places n, σ idx = φ.toRingHom := fun φ => by
    intro a hex haW σ
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    apply hspec.2.2.1 φ.toRingHom
    let xA := movedGoodCoordEquiv c γP ⟨a, haW⟩
    apply localizationAway_ringHom_ext (movedDenom c γP)
    have hcomp : (φ.toRingHom.comp st.baseMap).comp (algebraMap E[X] A) =
        (movedBaseEval c γP xA).toRingHom.comp (algebraMap E[X] A) := by
      apply Polynomial.ringHom_ext
      · intro e
        change φ (algebraMap E R e) = movedBaseEval c γP xA (algebraMap E[X] A (C e))
        rw [φ.commutes e, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] A,
          (movedBaseEval c γP xA).commutes e]
      · change φ (st.baseMap (movedXc c γP)) = movedBaseEval c γP xA (movedXc c γP)
        rw [movedBaseEval_xc]
        exact (congrArg Subtype.val ((movedGoodCoordEquiv c γP).symm_apply_apply ⟨a, haW⟩)).symm
    exact fun p => DFunLike.congr_fun hcomp p
  let movedBr : (R →ₐ[E] E) → (R →ₐ[E] PowerSeries E) := fun φ =>
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let idx := Classical.choose (hbr_of_φ φ)
    { τ idx with
      commutes' := fun e => by
        have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
        change τ idx (st.baseMap (movedConst c γP e)) = PowerSeries.C e
        rw [hspec.1 idx (movedConst c γP e), movedGoodBaseLift_const] }
  have hbr_const : ∀ φ : R →ₐ[E] E, ∀ g : R, PowerSeries.constantCoeff (movedBr φ g) = φ g := by
    intro φ g
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let idx := Classical.choose (hbr_of_φ φ)
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hidx := (Classical.choose_spec (hbr_of_φ φ)).1
    change PowerSeries.constantCoeff (τ idx g) = φ g
    exact (hspec.2.1 idx g).trans (DFunLike.congr_fun hidx g)
  have hbr_x : ∀ φ : R →ₐ[E] E,
      movedBr φ (st.baseMap (movedXc c γP)) = PowerSeries.C (φ (st.baseMap (movedXc c γP))) + PowerSeries.X := by
    intro φ
    let a := φ (st.baseMap (movedXc c γP))
    let hex := hgood_branches a ⟨φ, rfl⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    change (Classical.choose (Classical.choose_spec (Classical.choose_spec hex))) _
      (st.baseMap (movedXc c γP)) = _
    rw [hspec.1, movedGoodBaseLift_xc]

  have hnorm_good : ∀ g : R, IsIntegral E[X] g →
      ∀ a ∈ Pts.image (fun φ => φ (algebraMap E[X] R X)),
        (Polynomial.aeval (PowerSeries.C a + PowerSeries.X) (np g)).order =
          ∑ φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a), (movedBr φ g).order := by
    intro g hg a ha
    have ha_ex : ∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a := by
      obtain ⟨φ, _, hφ⟩ := Finset.mem_image.mp ha
      refine ⟨φ, ?_⟩
      change φ (algebraMap A R (movedXc c γP)) = a at hφ
      rwa [halgAR] at hφ
    let hex := hgood_branches a ha_ex
    let haW := Classical.choose hex
    let σ := Classical.choose (Classical.choose_spec hex)
    let τ := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    let liftAlg : A →ₐ[E] PowerSeries E :=
      { movedGoodBaseLift c γP a haW with
        commutes' := fun e => by
          rw [IsScalarTower.algebraMap_apply E E[X] A, Polynomial.algebraMap_eq]
          exact movedGoodBaseLift_const c γP a haW e }
    have haev := aeval_normPoly_eq_map_norm b (movedToFrac c γP) (movedToFrac_injective c γP) liftAlg g hg
    have hX : liftAlg (algebraMap E[X] A X) = PowerSeries.C a + PowerSeries.X :=
      movedGoodBaseLift_xc c γP a haW
    rw [hX] at haev
    rw [haev]
    have hord := order_norm_map_eq_sum_branches b (movedGoodBaseLift c γP a haW) τ
      (fun idx x => by rw [halgAR]; exact hspec.1 idx x)
      (isUnit_det_of_eq (by
        apply Matrix.ext; intro idx₁ idx₂
        exact hspec.2.1 idx₁ (b idx₂)) hspec.2.2.2) g
    change ((movedGoodBaseLift c γP a haW) (Algebra.norm A g)).order = _
    rw [hord]

    let σAlg : AffineTowerIdx (p ^ f) ell places n → (R →ₐ[E] E) := fun idx =>
      { σ idx with
        commutes' := fun e => by
          change σ idx (st.baseMap (movedConst c γP e)) = e
          rw [← hspec.2.1 idx, hspec.1 idx, movedGoodBaseLift_const, PowerSeries.constantCoeff_C] }
    have hσAlg_xc : ∀ idx, σAlg idx (algebraMap E[X] R X) = a := fun idx => by
      change σ idx (algebraMap A R (movedXc c γP)) = a
      rw [halgAR, ← hspec.2.1 idx, hspec.1 idx, movedGoodBaseLift_xc,
        map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    have hφ_comp : ∀ (φ : R →ₐ[E] E), φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a) →
        φ.toRingHom.comp st.baseMap =
          (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom := fun φ hφ => by
      have hφa : φ (st.baseMap (movedXc c γP)) = a := by
        have h1 := (Finset.mem_filter.mp hφ).2
        change φ (algebraMap A R (movedXc c γP)) = a at h1
        rwa [halgAR] at h1
      let xA := movedGoodCoordEquiv c γP ⟨a, haW⟩
      apply localizationAway_ringHom_ext (movedDenom c γP)
      have hcp : (φ.toRingHom.comp st.baseMap).comp (algebraMap E[X] A) =
          (movedBaseEval c γP xA).toRingHom.comp (algebraMap E[X] A) := by
        apply Polynomial.ringHom_ext
        · intro e
          change φ (algebraMap E R e) = movedBaseEval c γP xA (algebraMap E[X] A (C e))
          rw [φ.commutes e, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply E E[X] A,
            (movedBaseEval c γP xA).commutes e]
        · change φ (st.baseMap (movedXc c γP)) = movedBaseEval c γP xA (movedXc c γP)
          rw [hφa, movedBaseEval_xc]
          exact (congrArg Subtype.val ((movedGoodCoordEquiv c γP).symm_apply_apply ⟨a, haW⟩)).symm
      exact fun p => DFunLike.congr_fun hcp p
    let eFib : AffineTowerIdx (p ^ f) ell places n ≃
        { φ : R →ₐ[E] E // φ ∈ Pts.filter (fun φ => φ (algebraMap E[X] R X) = a) } :=
      { toFun := fun idx => ⟨σAlg idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσAlg_xc idx⟩⟩
        invFun := fun ⟨φ, hφ⟩ => Classical.choose (hspec.2.2.1 φ.toRingHom (hφ_comp φ hφ))
        left_inv := fun idx => by
          dsimp only
          have hcomp : (σAlg idx).toRingHom.comp st.baseMap =
              (movedBaseEval c γP (movedGoodCoordEquiv c γP ⟨a, haW⟩)).toRingHom := by
            apply RingHom.ext; intro x
            change σ idx (st.baseMap x) = _
            rw [← hspec.2.1 idx, hspec.1 idx]
            exact DFunLike.congr_fun (movedGoodBaseLift_constComp c γP a haW) x
          exact ((Classical.choose_spec (hspec.2.2.1 (σAlg idx).toRingHom hcomp)).2 idx rfl).symm
        right_inv := fun ⟨φ, hφ⟩ => by
          apply Subtype.ext; apply AlgHom.toRingHom_injective
          exact (Classical.choose_spec (hspec.2.2.1 φ.toRingHom (hφ_comp φ hφ))).1 }
    rw [← Finset.sum_coe_sort (Pts.filter (fun φ => φ (algebraMap E[X] R X) = a))]
    refine Fintype.sum_equiv eFib _ _ fun idx => ?_
    refine congrArg PowerSeries.order ?_

    have hxc_eq : (σAlg idx) (st.baseMap (movedXc c γP)) = a := by
      have h1 := hσAlg_xc idx
      change (σAlg idx) (algebraMap A R (movedXc c γP)) = a at h1
      rwa [halgAR] at h1
    have hbr_match : ∀ (a' : E) (hEq : a' = a) (hEx' : ∃ φ : R →ₐ[E] E, φ (st.baseMap (movedXc c γP)) = a')
        (hidx' : ∃! j : AffineTowerIdx (p ^ f) ell places n,
          Classical.choose (Classical.choose_spec (hgood_branches a' hEx')) j = (σAlg idx).toRingHom),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hgood_branches a' hEx')))
          (Classical.choose hidx') g = τ idx g := by
      intro a' hEq hEx' hidx'
      subst hEq
      have hj : Classical.choose hidx' = idx := ((Classical.choose_spec hidx').2 idx rfl).symm
      rw [hj]
    exact (hbr_match _ hxc_eq ⟨σAlg idx, rfl⟩ (hbr_of_φ (σAlg idx))).symm

  let W : E[X] := movedDenom c γP
  let cExp : AffineTowerIdx (p ^ f) ell places n → ℕ := affineTowerClearExp (p ^ f) ell places n
  let b' : AffineTowerIdx (p ^ f) ell places n → R := fun I =>
    algebraMap E[X] R (W ^ cExp I) * b I
  let cPole : AffineTowerIdx (p ^ f) ell places n → ℕ := fun I => W.natDegree * cExp I
  have hb'_ind : LinearIndependent E[X] b' :=
    clearedBasis_linearIndependent b (movedToFrac c γP) (movedToFrac_injective c γP)
      (fun I => W ^ cExp I) (fun I => pow_ne_zero _ (movedDenom_ne_zero c γP))
  have hb'_mem : ∀ I, b' I ∈ intrinsicSpace (k := E) (R := R) brInf (cPole I) := fun I => by
    refine ⟨?_, fun β => ?_⟩
    · exact movedTowerBasis_cleared_integral (n := n) (p ^ f) hq c ell α_inf β_inf places I
    · dsimp only [b', cPole]
      rw [map_mul, map_pow, map_pow]
      have hW_eval : brInf β (algebraMap E[X] R W) =
          Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) W := by
        have hcomp : (brInf β).toRingHom.comp (algebraMap E[X] R) =
            (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E)).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro e
            change brInf β (algebraMap E[X] R (C e)) = Polynomial.aeval _ (C e)
            rw [Polynomial.aeval_C, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply E E[X] R, (brInf β).commutes e]
          · change brInf β (algebraMap E[X] R X) = Polynomial.aeval _ X
            rw [Polynomial.aeval_X, hbrInf_X β]
        exact DFunLike.congr_fun hcomp W
      rw [hW_eval]
      have hW_pole : HasPoleLe (cExp I * W.natDegree)
          ((Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : E) : LaurentSeries E) W) ^ cExp I) :=
        hasPoleLe_pow (hasPoleLe_poly_aeval_invX W) (cExp I)
      have hmul := hasPoleLe_mul hW_pole (hbrInf_reg β I)
      rw [add_zero, mul_comm] at hmul
      exact hmul
  have hW_deg : W.natDegree ≤ n + 1 := movedDenom_natDegree_le c γP
  have hcPole_le_max : ∀ I, cPole I ≤ uniformClearMax (p ^ f) ell places n := fun I =>
    Nat.mul_le_mul hW_deg (affineTowerClearExp_le (p ^ f) ell places n I)
  have hm_pos : 1 ≤ affineTowerDeg (p ^ f) ell places n :=
    affineTowerDeg_pos hq ell places n
  have hcPole_le_D : ∀ I, cPole I ≤ uniformPointBound_D (p ^ f) ell places n := fun I => by
    unfold uniformPointBound_D
    calc
      cPole I ≤ uniformClearMax (p ^ f) ell places n := hcPole_le_max I
      _ = 1 * uniformClearMax (p ^ f) ell places n := (one_mul _).symm
      _ ≤ affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n :=
          Nat.mul_le_mul_right _ hm_pos
      _ ≤ affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n + 1 := Nat.le_succ _
  have hD_sum : (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I) + 1 ≤
      affineTowerDeg (p ^ f) ell places n + uniformPointBound_D (p ^ f) ell places n := by
    have hsum_le : (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I) ≤
        affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n := by
      calc
        (∑ I : AffineTowerIdx (p ^ f) ell places n, cPole I)
          ≤ ∑ _I : AffineTowerIdx (p ^ f) ell places n, uniformClearMax (p ^ f) ell places n :=
            Finset.sum_le_sum (f := cPole)
              (g := fun _ => uniformClearMax (p ^ f) ell places n) fun I _ => hcPole_le_max I
        _ = Fintype.card (AffineTowerIdx (p ^ f) ell places n) *
              uniformClearMax (p ^ f) ell places n := by simp
        _ = affineTowerDeg (p ^ f) ell places n * uniformClearMax (p ^ f) ell places n := by
            rw [card_affineTowerIdx]
    unfold uniformPointBound_D; omega
  have hκ : Nonempty (AffineTowerIdx (p ^ f) ell places n) :=
    Fintype.card_pos_iff.mp (by rw [card_affineTowerIdx]; exact hm_pos)
  have hV_fin : ∀ L : ℕ, FiniteDimensional E (intrinsicSpace (k := E) (R := R) brInf L) := fun L =>
    intrinsicSpace_finiteDimensional hκ brInf np hnp_ne hnp_inf L
  exact
    ⟨{ m := affineTowerDeg (p ^ f) ell places n
       D := uniformPointBound_D (p ^ f) ell places n
       xc := st.baseMap (movedXc c γP)
       V := intrinsicSpace (k := E) (R := R) brInf
       V_fin := hV_fin
       V_mono := intrinsicSpace_mono brInf
       V_mul := intrinsicSpace_mul brInf
       V_dim := fun L hDL => by
         haveI := hV_fin L
         exact intrinsicSpace_finrank_ge brInf hbrInf_X (affineTowerDeg (p ^ f) ell places n)
           (uniformPointBound_D (p ^ f) ell places n) (card_affineTowerIdx (p ^ f) ell places n)
           b' hb'_ind cPole hb'_mem hcPole_le_D hD_sum L hDL
       Pts := Pts
       br := movedBr
       br_const := fun φ _ g => hbr_const φ g
       br_x := fun φ _ => hbr_x φ
       fibre := fun φ _ => by convert card_movedFibre_eq_mTot p f hq ιF hcardF hfix γ m ell cTwist c φ
       zero_count := fun L g hg hne =>
         intrinsicSpace_zero_count (affineTowerDeg (p ^ f) ell places n)
           (card_affineTowerIdx (p ^ f) ell places n) brInf Pts movedBr np hnp_ne hnp_inf
           hnorm_good L g hg hne },
     rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem sum_splitLang_le_of_isDomain {F E : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (hq : 2 ≤ p ^ f) (ιF : F →+* E)
    (hcardF : Fintype.card F = p ^ f) (hfix : ∀ a : F, (ιF a) ^ (p ^ f) = ιF a)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (ell : ℕ)
    (cTwist : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (S : ℕ) (hQ : Fintype.card E = S ^ 2) (hS : ∃ e, S = ringChar E ^ e)
    (hSD : let places := placeSpecOfTwists γ m cTwist.1
           (uniformPointBound_D (p ^ f) ell places n) ^ 2 + 6 * uniformPointBound_D (p ^ f) ell places n + 5 ≤ S)
    (hDom : ∀ (c : E), (∀ i : Fin n, c ≠ γ i) →
      let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
      let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
      let places := placeSpecOfTwists γ m cTwist.1
      IsDomain (movedTowerStage (n := n) (p ^ f) hq c ell α_inf β_inf places).Ring) :
    let places := placeSpecOfTwists γ m cTwist.1
    (∑ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property) ≤
      S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
        2 * affineTowerDeg (p ^ f) ell places n := by
  intro places
  by_cases hex : ∃ x : { x : E // ∀ i : Fin n, x ≠ γ i },
      0 < splitLangCount p f γ m ell cTwist x.val x.property
  · obtain ⟨⟨c, hc⟩, hc_pos⟩ := hex
    let α_inf : ℕ → E := fun k => truncCoeff ell cTwist.2⁻¹.val.val k
    let β_inf : ℕ → E := fun s => truncCoeff ell cTwist.2⁻¹.val.val (s + 1)
    letI := movedTowerEAlgebra (n := n) (p ^ f) hq c ell α_inf β_inf places
    letI := instFintypeMovedTowerAlgHom (n := n) (p ^ f) hq c ell α_inf β_inf places
    obtain ⟨d, hdm, hdD, hdPts⟩ :=
      exists_movedTowerPointBoundData p f hq ιF hcardF hfix γ m ell cTwist c hc hc_pos (hDom c hc)
    have hPointBound := rationalPointCount_le d S hQ hS (by rwa [hdD])
    have hsum := sum_splitLang_eq_movedPts_add_excluded p f hq γ m ell cTwist c hc
    have hexcl := splitLangCount_le_mTot p f hq ιF hcardF hfix γ m ell cTwist c hc
    rw [hsum, ← hdPts]
    rw [hdm, hdD] at hPointBound
    calc
      d.Pts.card + splitLangCount p f γ m ell cTwist c hc
        ≤ (S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
            affineTowerDeg (p ^ f) ell places n) +
            affineTowerDeg (p ^ f) ell places n := Nat.add_le_add hPointBound hexcl
      _ = S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell places n + 4) * S +
            2 * affineTowerDeg (p ^ f) ell places n := by ring
  · have hall0 : ∀ x : { x : E // ∀ i : Fin n, x ≠ γ i },
        splitLangCount p f γ m ell cTwist x.val x.property = 0 := fun x => by
      by_contra hne
      exact hex ⟨x, Nat.pos_of_ne_zero hne⟩
    rw [Finset.sum_eq_zero fun x _ => hall0 x]
    exact Nat.zero_le _

end
end HayesCharacters.MovedPointBound

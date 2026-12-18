import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.Helpers
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.AlgB
import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.BorelB

namespace JacobsonRefute.Sec7

open JacobsonRefute.Helpers
open JacobsonRefute.Alg
open JacobsonRefute.Borel

noncomputable section

structure CounterexampleInput where
  T : Type
  [instRing : Ring T]
  [instAlg : Algebra ℂ T]
  [instNoZero : NoZeroDivisors T]
  [instNoethL : IsNoetherianRing T]
  [instNoethR : IsNoetherian Tᵐᵒᵖ T]
  𝔪 : Ideal T
  [instMTwo : 𝔪.IsTwoSided]
  hlocal : ∀ a : T, a ∉ 𝔪 → IsUnit a
  hnt : 𝔪 ≠ ⊤
  bT : B →+* T
  tT : T
  htT_eq : tT = bT tB
  htT_mem : tT ∈ 𝔪
  I_T : Submodule Tᵐᵒᵖ T
  hI_le : (I_T : Set T) ⊆ (𝔪 : Set T)
  hI_fg : I_T.FG
  hI_ne : I_T ≠ ⊥
  hfull : ∀ a : T, (∀ i ∈ I_T, a * i ∈ I_T) → a ∈ idealizerSubalg I_T
  hcodim : ∀ G : Submodule Tᵐᵒᵖ T, I_T < G → Module.Finite ℂ (T ⧸ G.restrictScalars ℂ)
  hfred : ∀ a : T, a ≠ 0 →
    Module.Finite ℂ (LinearMap.ker (rightMulOnQuot I_T a)) ∧
    Module.Finite ℂ ((T ⧸ I_T.restrictScalars ℂ) ⧸ LinearMap.range (rightMulOnQuot I_T a))
  sT : Fin 3 → T
  αT : Fin 3 → T
  βT : Fin 3 → T
  hαs : ∀ i j, αT i * sT j = αT j * sT i
  hβα : ∀ i j, βT i * αT j = βT j * αT i
  K_T : Ideal T
  hK_eq : K_T = Ideal.span (Set.range sT)
  hK_le : (K_T : Set T) ⊆ (𝔪 : Set T)
  iotaT : T ≃+* Tᵐᵒᵖ
  hiota_alg : ∀ c : ℂ, iotaT (algebraMap ℂ T c) = MulOpposite.op (algebraMap ℂ T c)
  hiota_IK : ∀ x : T, x ∈ I_T ↔ MulOpposite.unop (iotaT x) ∈ K_T
  ρ : T →ₗ[ℂ] B
  hρ_ker : ∀ x : T, ρ x = 0 ↔ x ∈ I_T
  hρ_surj : Function.Surjective ρ
  hρ_bT : ∀ b : B, ρ (bT b) = b
  hρ_mul_tT : ∀ x : T, ρ (x * tT) = ρ x * tB
  lam : Fin 3 → ℂ
  hlam_def : ∀ j : Fin 3, lam j = Complex.exp (aVal j / 4)
  hρ_α : ∀ (x : T) (j : Fin 3),
    ((ρ (x * αT j) : B) : PowerSeries ℂ) =
      sigmaPS (aVal j) (PowerSeries.X * (ρ x : PowerSeries ℂ)) -
        lam j • (PowerSeries.X * (ρ x : PowerSeries ℂ))
  hρ_β : ∀ (x : T) (j : Fin 3),
    PowerSeries.X * ((ρ (x * βT j) : B) : PowerSeries ℂ) =
      sigmaPS (aVal j) (PowerSeries.X ^ 2 * (ρ x : PowerSeries ℂ)) -
        lam j • (PowerSeries.X ^ 2 * (ρ x : PowerSeries ℂ))
  htT_norm : ∀ y : T, ∃ y' : T, tT * y = y' * tT
  hrel_s : ∀ v : Fin 3 → T, (∑ j : Fin 3, v j * sT j = 0) → ∃ u : Fin 3 → T, v = mulQ αT u
  hker_Q : ∀ v : Fin 3 → T, mulQ αT v = 0 → ∃ a : T, v = mulE βT a

local instance (ci : CounterexampleInput) : Ring ci.T := ci.instRing
local instance (ci : CounterexampleInput) : Algebra ℂ ci.T := ci.instAlg
local instance (ci : CounterexampleInput) : NoZeroDivisors ci.T := ci.instNoZero
local instance (ci : CounterexampleInput) : IsNoetherianRing ci.T := ci.instNoethL
local instance (ci : CounterexampleInput) : IsNoetherian ci.Tᵐᵒᵖ ci.T := ci.instNoethR
local instance (ci : CounterexampleInput) : ci.𝔪.IsTwoSided := ci.instMTwo

section Construction

variable (ci : CounterexampleInput)

private def leftIdealizerSubalg : Subalgebra ℂ ci.T :=
  { carrier := { x : ci.T | ∃ c : ℂ, x - algebraMap ℂ ci.T c ∈ ci.K_T }
    mul_mem' := by
      rintro x y ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      have heq : x * y - algebraMap ℂ ci.T (c₁ * c₂) =
          x * (y - algebraMap ℂ ci.T c₂) + algebraMap ℂ ci.T c₂ * (x - algebraMap ℂ ci.T c₁) := by
        rw [map_mul, mul_sub, mul_sub, Algebra.commutes c₂ x,
          Algebra.commutes c₂ (algebraMap ℂ ci.T c₁)]
        abel
      rw [heq]
      exact ci.K_T.add_mem (ci.K_T.mul_mem_left x h₂) (ci.K_T.mul_mem_left _ h₁)
    , add_mem' := by
      rintro x y ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      have heq : x + y - algebraMap ℂ ci.T (c₁ + c₂) =
          (x - algebraMap ℂ ci.T c₁) + (y - algebraMap ℂ ci.T c₂) := by
        rw [map_add]; abel
      rw [heq]
      exact ci.K_T.add_mem h₁ h₂
    algebraMap_mem' := fun c => ⟨c, by simp⟩ }

private abbrev RAlg : Type := idealizerSubalg ci.I_T
private abbrev R'Alg : Type := leftIdealizerSubalg ci

private def idealizerAntiEquiv : RAlg ci ≃+* (R'Alg ci)ᵐᵒᵖ where
  toFun r :=
    MulOpposite.op ⟨MulOpposite.unop (ci.iotaT (r : ci.T)), by
      rcases r.2 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have h1 : MulOpposite.unop (ci.iotaT ((r : ci.T) - algebraMap ℂ ci.T c)) ∈ ci.K_T :=
        (ci.hiota_IK _).mp hc
      simpa [map_sub, ci.hiota_alg c] using h1⟩
  invFun z :=
    ⟨ci.iotaT.symm (MulOpposite.op ((MulOpposite.unop z : R'Alg ci) : ci.T)), by
      rcases (MulOpposite.unop z).2 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [ci.hiota_IK]
      simpa [map_sub, ci.hiota_alg c] using hc⟩
  left_inv r := Subtype.ext (by simp)
  right_inv z := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    simp
  map_mul' r₁ r₂ := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change MulOpposite.unop (ci.iotaT ((r₁ : ci.T) * (r₂ : ci.T))) =
      MulOpposite.unop (ci.iotaT (r₂ : ci.T)) * MulOpposite.unop (ci.iotaT (r₁ : ci.T))
    rw [map_mul, MulOpposite.unop_mul]
  map_add' r₁ r₂ := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change MulOpposite.unop (ci.iotaT ((r₁ : ci.T) + (r₂ : ci.T))) =
      MulOpposite.unop (ci.iotaT (r₁ : ci.T)) + MulOpposite.unop (ci.iotaT (r₂ : ci.T))
    rw [map_add, MulOpposite.unop_add]

private theorem RAlg_isNoetherianRing : IsNoetherianRing (RAlg ci) :=
  idealizer_isNoetherianRing ci.hfred

private theorem RAlg_isNoetherian_op : IsNoetherian (RAlg ci)ᵐᵒᵖ (RAlg ci) :=
  idealizer_isNoetherian_op ci.hfull ci.hcodim

private theorem R'Alg_isNoetherianRing : IsNoetherianRing (R'Alg ci) := by
  have : IsNoetherian (RAlg ci)ᵐᵒᵖ (RAlg ci) := RAlg_isNoetherian_op ci
  exact isNoetherianRing_of_antiEquiv (idealizerAntiEquiv ci)

private theorem R'Alg_isNoetherian_op : IsNoetherian (R'Alg ci)ᵐᵒᵖ (R'Alg ci) := by
  have : IsNoetherianRing (RAlg ci) := RAlg_isNoetherianRing ci
  exact isNoetherian_op_of_antiEquiv (idealizerAntiEquiv ci)

private def K_R' : Ideal (R'Alg ci) :=
  { carrier := { r' : R'Alg ci | (r' : ci.T) ∈ ci.K_T }
    zero_mem' := ci.K_T.zero_mem
    , add_mem' := fun ha hb => ci.K_T.add_mem ha hb
    smul_mem' := fun a _ hx => ci.K_T.mul_mem_left (a : ci.T) hx }

private theorem K_R'_isTwoSided : (K_R' ci).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    rcases b.2 with ⟨c, hc⟩
    change (a : ci.T) * (b : ci.T) ∈ ci.K_T
    have heq : (a : ci.T) * (b : ci.T) =
        (a : ci.T) * ((b : ci.T) - algebraMap ℂ ci.T c) + algebraMap ℂ ci.T c * (a : ci.T) := by
      rw [mul_sub, Algebra.commutes c (a : ci.T)]
      abel
    rw [heq]
    exact ci.K_T.add_mem (ci.K_T.mul_mem_left (a : ci.T) hc) (ci.K_T.mul_mem_left _ ha)

private theorem K_R'_le_jacobson : K_R' ci ≤ Ring.jacobson (R'Alg ci) := by
  intro k hk
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hyk : ((y * k : R'Alg ci) : ci.T) ∈ ci.K_T := ci.K_T.mul_mem_left (y : ci.T) hk
  have hnotK : ((y * k + 1 : R'Alg ci) : ci.T) ∉ ci.K_T := by
    intro hmem
    have h1K : (1 : ci.T) ∈ ci.K_T := by
      have heq : (1 : ci.T) = ((y * k + 1 : R'Alg ci) : ci.T) - ((y * k : R'Alg ci) : ci.T) := by
        change (1 : ci.T) = ((y : ci.T) * (k : ci.T) + 1) - (y : ci.T) * (k : ci.T)
        abel
      rw [heq]
      exact ci.K_T.sub_mem hmem hyk
    exact ci.hnt (Ideal.eq_top_of_isUnit_mem ci.𝔪 (ci.hK_le h1K) isUnit_one)
  let e := idealizerAntiEquiv ci
  let x : RAlg ci := e.symm (MulOpposite.op (y * k + 1))
  have hx_not_I : (x : ci.T) ∉ ci.I_T := by
    intro hxI
    have hxK : MulOpposite.unop (ci.iotaT (x : ci.T)) ∈ ci.K_T := (ci.hiota_IK (x : ci.T)).mp hxI
    have hval : MulOpposite.unop (ci.iotaT (x : ci.T)) = ((y * k + 1 : R'Alg ci) : ci.T) := by
      change MulOpposite.unop (ci.iotaT (ci.iotaT.symm
        (MulOpposite.op ((y * k + 1 : R'Alg ci) : ci.T)))) = _
      simp
    rw [hval] at hxK
    exact hnotK hxK
  obtain ⟨u, hu⟩ := idealizer_isUnit_of_not_mem ci.hlocal ci.hnt ci.hI_le x hx_not_I
  let z : R'Alg ci := MulOpposite.unop (e (u⁻¹ : (RAlg ci)ˣ))
  refine ⟨z, ?_⟩
  rw [Submodule.mem_bot, sub_eq_zero]
  have heq1 : e x * e (u⁻¹ : (RAlg ci)ˣ) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  have hex : e x = MulOpposite.op (y * k + 1) := e.apply_symm_apply _
  rw [hex] at heq1
  have hmul : z * (y * k + 1) = 1 := by
    have := congr_arg MulOpposite.unop heq1
    simpa [z, MulOpposite.unop_mul] using this
  rw [mul_add, mul_one, ← mul_assoc] at hmul
  exact hmul

private local instance instModuleRI : Module (RAlg ci) ci.I_T :=
  { smul := fun r i =>
      ⟨(r : ci.T) * (i : ci.T), by
        rcases r.2 with ⟨c, hc⟩
        have heq : (r : ci.T) * (i : ci.T) =
            ((r : ci.T) - algebraMap ℂ ci.T c) * (i : ci.T) + (i : ci.T) * algebraMap ℂ ci.T c := by
          rw [sub_mul, Algebra.commutes c (i : ci.T)]
          abel
        rw [heq]
        exact ci.I_T.add_mem (ci.I_T.smul_mem (MulOpposite.op (i : ci.T)) hc)
          (ci.I_T.smul_mem (MulOpposite.op (algebraMap ℂ ci.T c)) i.2)⟩
    one_smul := fun i => Subtype.ext (one_mul _)
    mul_smul := fun r s i => Subtype.ext (mul_assoc _ _ _)
    smul_zero := fun r => Subtype.ext (mul_zero _)
    smul_add := fun r i j => Subtype.ext (mul_add _ _ _)
    , add_smul := fun r s i => Subtype.ext (add_mul _ _ _)
    zero_smul := fun i => Subtype.ext (zero_mul _) }

private instance instSMulCommRI : SMulCommClass (RAlg ci) ci.Tᵐᵒᵖ ci.I_T where
  smul_comm r t i := Subtype.ext (by
    change (r : ci.T) * ((i : ci.T) * MulOpposite.unop t) =
      ((r : ci.T) * (i : ci.T)) * MulOpposite.unop t
    rw [mul_assoc])

private local instance instModuleR'K : Module (R'Alg ci)ᵐᵒᵖ ci.K_T :=
  { smul := fun s k =>
      ⟨(k : ci.T) * ((MulOpposite.unop s : R'Alg ci) : ci.T), by
        rcases (MulOpposite.unop s).2 with ⟨c, hc⟩
        have heq : (k : ci.T) * ((MulOpposite.unop s : R'Alg ci) : ci.T) =
            (k : ci.T) * (((MulOpposite.unop s : R'Alg ci) : ci.T) - algebraMap ℂ ci.T c) +
              algebraMap ℂ ci.T c * (k : ci.T) := by
          rw [mul_sub, Algebra.commutes c (k : ci.T)]
          abel
        rw [heq]
        exact ci.K_T.add_mem (ci.K_T.mul_mem_left (k : ci.T) hc) (ci.K_T.mul_mem_left _ k.2)⟩
    one_smul := fun k => Subtype.ext (mul_one _)
    mul_smul := fun s₁ s₂ k => Subtype.ext (by
      change (k : ci.T) * (((MulOpposite.unop s₂ : R'Alg ci) : ci.T) *
          ((MulOpposite.unop s₁ : R'Alg ci) : ci.T)) =
        ((k : ci.T) * ((MulOpposite.unop s₂ : R'Alg ci) : ci.T)) *
          ((MulOpposite.unop s₁ : R'Alg ci) : ci.T)
      rw [mul_assoc])
    smul_zero := fun s => Subtype.ext (zero_mul _)
    smul_add := fun s k₁ k₂ => Subtype.ext (add_mul _ _ _)
    , add_smul := fun s₁ s₂ k => Subtype.ext (mul_add _ _ _)
    zero_smul := fun k => Subtype.ext (mul_zero _) }

private instance instSMulCommTK : SMulCommClass ci.T (R'Alg ci)ᵐᵒᵖ ci.K_T where
  smul_comm t s k := Subtype.ext (by
    change t * ((k : ci.T) * ((MulOpposite.unop s : R'Alg ci) : ci.T)) =
      (t * (k : ci.T)) * ((MulOpposite.unop s : R'Alg ci) : ci.T)
    rw [mul_assoc])

private abbrev MMod : Type := BimodTensor ci.T ci.I_T ci.K_T

private theorem finite_R_I : Module.Finite (RAlg ci) ci.I_T := by
  have : IsNoetherianRing (RAlg ci) := RAlg_isNoetherianRing ci
  have hjac_fg : (Ring.jacobson (RAlg ci)).FG := IsNoetherian.noetherian _
  have hjac_fin : Module.Finite (RAlg ci) (Ring.jacobson (RAlg ci)) :=
    Module.Finite.iff_fg.mpr hjac_fg
  let e : (Ring.jacobson (RAlg ci)) ≃ₗ[RAlg ci] ci.I_T :=
    { toFun := fun r => ⟨(r.1 : ci.T),
        (idealizer_mem_jacobson_iff ci.hlocal ci.hnt ci.hI_le r.1).mp r.2⟩
      invFun := fun i => ⟨⟨(i : ci.T), ⟨0, by simp⟩⟩,
        (idealizer_mem_jacobson_iff ci.hlocal ci.hnt ci.hI_le _).mpr i.2⟩
      left_inv := fun r => Subtype.ext (Subtype.ext rfl)
      right_inv := fun i => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  exact Module.Finite.equiv e

private theorem finite_T_K : Module.Finite ci.T ci.K_T := by
  have hfg : ci.K_T.FG := by
    rw [ci.hK_eq]
    exact Submodule.fg_span (Set.finite_range ci.sT)
  exact Module.Finite.iff_fg.mpr hfg

private theorem finite_Top_I : Module.Finite ci.Tᵐᵒᵖ ci.I_T :=
  Module.Finite.iff_fg.mpr ci.hI_fg

private theorem finite_R'op_K : Module.Finite (R'Alg ci)ᵐᵒᵖ ci.K_T := by
  have : IsNoetherian (R'Alg ci)ᵐᵒᵖ (R'Alg ci) := R'Alg_isNoetherian_op ci
  have hK2 : (K_R' ci).IsTwoSided := K_R'_isTwoSided ci
  let K_op : Submodule (R'Alg ci)ᵐᵒᵖ (R'Alg ci) :=
    { carrier := K_R' ci
      zero_mem' := (K_R' ci).zero_mem
      , add_mem' := fun ha hb => (K_R' ci).add_mem ha hb
      smul_mem' := fun s x hx => hK2.mul_mem_of_left (MulOpposite.unop s) hx }
  have hfg : K_op.FG := IsNoetherian.noetherian K_op
  have hfin : Module.Finite (R'Alg ci)ᵐᵒᵖ K_op := Module.Finite.iff_fg.mpr hfg
  let e : K_op ≃ₗ[(R'Alg ci)ᵐᵒᵖ] ci.K_T :=
    { toFun := fun k => ⟨(k.1 : ci.T), k.2⟩
      invFun := fun k => ⟨⟨(k : ci.T), ⟨0, by simp⟩⟩, k.2⟩
      left_inv := fun k => Subtype.ext (Subtype.ext rfl)
      right_inv := fun k => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  exact Module.Finite.equiv e

private theorem finite_R_M : Module.Finite (RAlg ci) (MMod ci) := by
  have : Module.Finite (RAlg ci) ci.I_T := finite_R_I ci
  have : Module.Finite ci.T ci.K_T := finite_T_K ci
  exact BimodTensor.finite_left

private theorem finite_R'op_M : Module.Finite (R'Alg ci)ᵐᵒᵖ (MMod ci) := by
  have : Module.Finite ci.Tᵐᵒᵖ ci.I_T := finite_Top_I ci
  have : Module.Finite (R'Alg ci)ᵐᵒᵖ ci.K_T := finite_R'op_K ci
  exact BimodTensor.finite_right

private def sK (j : Fin 3) : ci.K_T :=
  ⟨ci.sT j, ci.hK_eq ▸ Ideal.subset_span ⟨j, rfl⟩⟩

private def piMap : (Fin 3 → ci.I_T) →+ MMod ci where
  toFun c := ∑ j : Fin 3, BimodTensor.tmul (c j) (sK ci j)
  map_zero' := by simp
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, BimodTensor.tmul_add_left, Finset.sum_add_distrib]

private theorem mulQ_left_mul (a : ci.T) (u : Fin 3 → ci.T) :
    mulQ ci.αT (fun j => a * u j) = fun j => a * mulQ ci.αT u j := by
  funext j
  fin_cases j <;> simp [mulQ, mul_add, mul_sub, mul_assoc]

private theorem mulQ_add (u₁ u₂ : Fin 3 → ci.T) :
    mulQ ci.αT (u₁ + u₂) = mulQ ci.αT u₁ + mulQ ci.αT u₂ := by
  funext j
  fin_cases j
  · simp only [mulQ, Pi.add_apply, add_mul]; abel
  · simp only [mulQ, Pi.add_apply, neg_add, add_mul]; abel
  · simp only [mulQ, Pi.add_apply, neg_add, add_mul]; abel

private theorem mulQ_neg (u : Fin 3 → ci.T) :
    mulQ ci.αT (-u) = -mulQ ci.αT u := by
  funext j
  fin_cases j
  · simp only [mulQ, Pi.neg_apply, neg_mul]; abel
  · simp only [mulQ, Pi.neg_apply, neg_neg, neg_mul]; abel
  · simp only [mulQ, Pi.neg_apply, neg_neg, neg_mul]; abel

private theorem mulQ_sub (u₁ u₂ : Fin 3 → ci.T) :
    mulQ ci.αT (u₁ - u₂) = mulQ ci.αT u₁ - mulQ ci.αT u₂ := by
  rw [sub_eq_add_neg, mulQ_add, mulQ_neg, ← sub_eq_add_neg]

private theorem mulQ_zero : mulQ ci.αT 0 = 0 := by
  funext j
  fin_cases j <;> simp [mulQ]

private theorem piMap_eq_zero_iff (c : Fin 3 → ci.I_T) :
    piMap ci c = 0 ↔ ∃ u : Fin 3 → ci.I_T, (fun j => (c j : ci.T)) = mulQ ci.αT (fun j => (u j : ci.T)) := by
  constructor
  · intro hpi
    let Q_img : AddSubgroup (Fin 3 → ci.I_T) :=
      { carrier := { w | ∃ u : Fin 3 → ci.I_T, (fun j => (w j : ci.T)) = mulQ ci.αT (fun j => (u j : ci.T)) }
        zero_mem' := ⟨0, by
          change (0 : Fin 3 → ci.T) = mulQ ci.αT 0
          exact (mulQ_zero ci).symm⟩
        , add_mem' := by
          rintro w₁ w₂ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
          refine ⟨u₁ + u₂, ?_⟩
          have hadd : (fun j => ((w₁ + w₂) j : ci.T)) = (fun j => (w₁ j : ci.T)) + (fun j => (w₂ j : ci.T)) := rfl
          rw [hadd, h₁, h₂, ← mulQ_add]
          rfl
        neg_mem' := by
          rintro w ⟨u, h⟩
          refine ⟨-u, ?_⟩
          have hneg : (fun j => ((-w) j : ci.T)) = -(fun j => (w j : ci.T)) := rfl
          rw [hneg, h, ← mulQ_neg]
          rfl }
    have hK_rep : ∀ k : ci.K_T, ∃ v : Fin 3 → ci.T, ∑ j : Fin 3, v j * ci.sT j = (k : ci.T) := by
      intro k
      have hk : (k : ci.T) ∈ Ideal.span (Set.range ci.sT) := by
        rw [← ci.hK_eq]; exact k.2
      change (k : ci.T) ∈ Submodule.span ci.T (Set.range ci.sT) at hk
      rw [Submodule.mem_span_range_iff_exists_fun] at hk
      rcases hk with ⟨v, hv⟩
      exact ⟨v, by simpa [smul_eq_mul] using hv⟩
    choose repK hrepK using hK_rep
    have hrep_indep : ∀ (i : ci.I_T) (v₁ v₂ : Fin 3 → ci.T),
        (∑ j : Fin 3, v₁ j * ci.sT j = ∑ j : Fin 3, v₂ j * ci.sT j) →
        (QuotientAddGroup.mk (s := Q_img) (fun j => MulOpposite.op (v₁ j) • i)) =
        (QuotientAddGroup.mk (s := Q_img) (fun j => MulOpposite.op (v₂ j) • i)) := by
      intro i v₁ v₂ hsum
      have hdiff0 : ∑ j : Fin 3, (v₁ j - v₂ j) * ci.sT j = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      obtain ⟨u, hu⟩ := ci.hrel_s (v₁ - v₂) hdiff0
      rw [QuotientAddGroup.eq]
      change -(fun j => MulOpposite.op (v₁ j) • i) + (fun j => MulOpposite.op (v₂ j) • i) ∈ Q_img
      refine ⟨fun j => -(MulOpposite.op (u j) • i), ?_⟩
      funext j
      have hneg_eq : (-(fun j => MulOpposite.op (v₁ j) • i) +
          (fun j => MulOpposite.op (v₂ j) • i)) j = -(MulOpposite.op (v₁ j - v₂ j) • i) := by
        apply Subtype.ext
        change -((i : ci.T) * v₁ j) + (i : ci.T) * v₂ j = -((i : ci.T) * (v₁ j - v₂ j))
        rw [mul_sub]
        abel
      rw [hneg_eq]
      have hu_j : v₁ j - v₂ j = mulQ ci.αT u j := congr_fun hu j
      have hneg_u : (fun l => ((-(MulOpposite.op (u l) • i) : ci.I_T) : ci.T)) =
          -(fun l => (i : ci.T) * u l) := rfl
      rw [hneg_u, mulQ_neg, mulQ_left_mul]
      change -((i : ci.T) * (v₁ j - v₂ j)) = -((i : ci.T) * mulQ ci.αT u j)
      rw [hu_j]
    let f : ci.I_T → ci.K_T → ((Fin 3 → ci.I_T) ⧸ Q_img) :=
      fun i k => QuotientAddGroup.mk (fun j => MulOpposite.op (repK k j) • i)
    have hf_any : ∀ (i : ci.I_T) (k : ci.K_T) (v : Fin 3 → ci.T),
        (∑ j : Fin 3, v j * ci.sT j = (k : ci.T)) →
        f i k = QuotientAddGroup.mk (fun j => MulOpposite.op (v j) • i) := by
      intro i k v hv
      exact hrep_indep i (repK k) v ((hrepK k).trans hv.symm)
    let Φ : MMod ci →+ ((Fin 3 → ci.I_T) ⧸ Q_img) :=
      BimodTensor.lift f
        (fun i₁ i₂ k => by
          dsimp only [f]
          rw [← QuotientAddGroup.mk_add]
          congr 1
          funext j
          rw [smul_add]
          rfl)
        (fun i k₁ k₂ => by
          have hsum : ∑ j : Fin 3, (repK k₁ j + repK k₂ j) * ci.sT j = ((k₁ + k₂ : ci.K_T) : ci.T) := by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib, hrepK k₁, hrepK k₂]
            rfl
          rw [hf_any i (k₁ + k₂) (fun j => repK k₁ j + repK k₂ j) hsum]
          dsimp only [f]
          rw [← QuotientAddGroup.mk_add]
          congr 1
          funext j
          rw [MulOpposite.op_add, add_smul]
          rfl)
        (fun t i k => by
          have hsum : ∑ j : Fin 3, (t * repK k j) * ci.sT j = ((t • k : ci.K_T) : ci.T) := by
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, hrepK k]
            rfl
          rw [hf_any i (t • k) (fun j => t * repK k j) hsum]
          dsimp only [f]
          congr 1
          funext j
          rw [MulOpposite.op_mul, mul_smul])
    have hΦ_pi : Φ (piMap ci c) = QuotientAddGroup.mk c := by
      classical
      change Φ (∑ j : Fin 3, BimodTensor.tmul (c j) (sK ci j)) = QuotientAddGroup.mk c
      rw [map_sum]
      have hterm : ∀ j₀ : Fin 3,
          Φ (BimodTensor.tmul (c j₀) (sK ci j₀)) =
            QuotientAddGroup.mk (s := Q_img) (fun j => if j = j₀ then c j₀ else 0) := by
        intro j₀
        dsimp only [Φ]
        rw [BimodTensor.lift_tmul]
        have hsum : ∑ j : Fin 3, (if j = j₀ then (1 : ci.T) else 0) * ci.sT j = (sK ci j₀ : ci.T) := by
          rw [Finset.sum_eq_single j₀]
          · simp [sK]
          · intro j _ hj; simp [hj]
          · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
        rw [hf_any (c j₀) (sK ci j₀) (fun j => if j = j₀ then 1 else 0) hsum]
        congr 1
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      simp_rw [hterm]
      rw [Fin.sum_univ_three]
      have hmk_add : ∀ x y : Fin 3 → ci.I_T,
          QuotientAddGroup.mk (s := Q_img) x + QuotientAddGroup.mk (s := Q_img) y =
            QuotientAddGroup.mk (s := Q_img) (x + y) := fun _ _ => rfl
      rw [hmk_add, hmk_add]
      congr 1
      funext j
      fin_cases j <;> simp
    have hmk0 : QuotientAddGroup.mk (s := Q_img) c = 0 := by
      rw [← hΦ_pi, hpi, map_zero]
    exact (QuotientAddGroup.eq_zero_iff c).mp hmk0
  · rintro ⟨u, hu⟩
    have hc0 : c 0 = MulOpposite.op (ci.αT 1) • u 0 + MulOpposite.op (ci.αT 2) • u 1 :=
      Subtype.ext (congr_fun hu 0)
    have hc1 : c 1 = -(MulOpposite.op (ci.αT 0) • u 0) + MulOpposite.op (ci.αT 2) • u 2 := by
      apply Subtype.ext
      have h1 := congr_fun hu 1
      simpa [mulQ, neg_mul] using h1
    have hc2 : c 2 = -(MulOpposite.op (ci.αT 0) • u 1) - MulOpposite.op (ci.αT 1) • u 2 := by
      apply Subtype.ext
      have h2 := congr_fun hu 2
      simpa [mulQ, neg_mul] using h2
    change (∑ j : Fin 3, BimodTensor.tmul (c j) (sK ci j)) = 0
    rw [Fin.sum_univ_three, hc0, hc1, hc2, sub_eq_add_neg]
    simp only [BimodTensor.tmul_add_left, BimodTensor.tmul_neg_left, BimodTensor.tmul_bal]
    have h10 : ci.αT 1 • sK ci 0 = ci.αT 0 • sK ci 1 := Subtype.ext (ci.hαs 1 0)
    have h20 : ci.αT 2 • sK ci 0 = ci.αT 0 • sK ci 2 := Subtype.ext (ci.hαs 2 0)
    have h21 : ci.αT 2 • sK ci 1 = ci.αT 1 • sK ci 2 := Subtype.ext (ci.hαs 2 1)
    rw [h10, h20, h21]
    abel

private def deltaOp (j : Fin 3) (r : PowerSeries ℂ) : PowerSeries ℂ :=
  sigmaPS (aVal j) r - ci.lam j • r

private theorem deltaOp_add (j : Fin 3) (r₁ r₂ : PowerSeries ℂ) :
    deltaOp ci j (r₁ + r₂) = deltaOp ci j r₁ + deltaOp ci j r₂ := by
  simp only [deltaOp, map_add, smul_add]
  abel

private theorem deltaOp_sub (j : Fin 3) (r₁ r₂ : PowerSeries ℂ) :
    deltaOp ci j (r₁ - r₂) = deltaOp ci j r₁ - deltaOp ci j r₂ := by
  simp only [deltaOp, map_sub, smul_sub]
  abel

private theorem deltaOp_neg (j : Fin 3) (r : PowerSeries ℂ) :
    deltaOp ci j (-r) = -deltaOp ci j r := by
  simp only [deltaOp, map_neg, smul_neg]
  abel

private theorem deltaOp_comm (i j : Fin 3) (r : PowerSeries ℂ) :
    deltaOp ci i (deltaOp ci j r) = deltaOp ci j (deltaOp ci i r) := by
  simp only [deltaOp, map_sub, map_smul, smul_sub, sigmaPS_comp, add_comm (aVal i) (aVal j),
    smul_smul, mul_comm (ci.lam i) (ci.lam j)]
  abel

private theorem powerSeries_X_mul_cancel {f g : PowerSeries ℂ}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have h1 := congr_arg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using h1

private def HasDelta (r : PowerSeries ℂ) : Prop :=
  ∀ j : Fin 3, ∃ f : B, deltaOp ci j r = PowerSeries.X * (f : PowerSeries ℂ)

private def deltaQuot (r : PowerSeries ℂ) (hΔ : HasDelta ci r) (j : Fin 3) : B :=
  Classical.choose (hΔ j)

private theorem deltaQuot_spec (r : PowerSeries ℂ) (hΔ : HasDelta ci r) (j : Fin 3) :
    deltaOp ci j r = PowerSeries.X * ((deltaQuot ci r hΔ j : B) : PowerSeries ℂ) :=
  Classical.choose_spec (hΔ j)

private theorem deltaQuot_unique {r : PowerSeries ℂ} (hΔ : HasDelta ci r) (j : Fin 3)
    {f : B} (hf : deltaOp ci j r = PowerSeries.X * (f : PowerSeries ℂ)) :
    deltaQuot ci r hΔ j = f := by
  apply Subtype.ext
  apply powerSeries_X_mul_cancel
  rw [← deltaQuot_spec ci r hΔ j, hf]

private def pVecB (r : PowerSeries ℂ) (hΔ : HasDelta ci r) : Fin 3 → B
  | 0 => deltaQuot ci r hΔ 2
  | 1 => -deltaQuot ci r hΔ 1
  | 2 => deltaQuot ci r hΔ 0

private def pVecT (r : PowerSeries ℂ) (hΔ : HasDelta ci r) : Fin 3 → ci.T :=
  fun j => ci.bT (pVecB ci r hΔ j)

private theorem mulQ_pVecT_mem_I (r : PowerSeries ℂ) (hΔ : HasDelta ci r) (k : Fin 3) :
    mulQ ci.αT (pVecT ci r hΔ) k ∈ ci.I_T := by
  rw [← ci.hρ_ker]
  apply Subtype.ext
  have h0 : ∀ j : Fin 3,
      ((ci.ρ (pVecT ci r hΔ 0 * ci.αT j) : B) : PowerSeries ℂ) = deltaOp ci j (deltaOp ci 2 r) := by
    intro j
    rw [ci.hρ_α, pVecT, ci.hρ_bT, pVecB, ← deltaQuot_spec ci r hΔ 2]
    rfl
  have h1 : ∀ j : Fin 3,
      ((ci.ρ (pVecT ci r hΔ 1 * ci.αT j) : B) : PowerSeries ℂ) = -deltaOp ci j (deltaOp ci 1 r) := by
    intro j
    rw [ci.hρ_α, pVecT, ci.hρ_bT, pVecB]
    change deltaOp ci j (PowerSeries.X * (-(deltaQuot ci r hΔ 1 : PowerSeries ℂ))) = _
    rw [mul_neg, deltaOp_neg, ← deltaQuot_spec ci r hΔ 1]
  have h2 : ∀ j : Fin 3,
      ((ci.ρ (pVecT ci r hΔ 2 * ci.αT j) : B) : PowerSeries ℂ) = deltaOp ci j (deltaOp ci 0 r) := by
    intro j
    rw [ci.hρ_α, pVecT, ci.hρ_bT, pVecB, ← deltaQuot_spec ci r hΔ 0]
    rfl
  fin_cases k
  · simp only [mulQ, map_add, Subalgebra.coe_add, ZeroMemClass.coe_zero, h0, h1]
    rw [deltaOp_comm ci 1 2 r, add_neg_cancel]
  · simp only [mulQ, neg_mul, map_add, map_neg, Subalgebra.coe_add, Subalgebra.coe_neg,
      ZeroMemClass.coe_zero, h0, h2]
    rw [deltaOp_comm ci 0 2 r, neg_add_cancel]
  · simp only [mulQ, neg_mul, map_sub, map_neg, Subalgebra.coe_sub, Subalgebra.coe_neg,
      ZeroMemClass.coe_zero, h1, h2]
    rw [neg_neg, deltaOp_comm ci 0 1 r, sub_self]

private def etaVec (r : PowerSeries ℂ) (hΔ : HasDelta ci r) : Fin 3 → ci.I_T :=
  fun k => ⟨mulQ ci.αT (pVecT ci r hΔ) k, mulQ_pVecT_mem_I ci r hΔ k⟩

private def eta (r : PowerSeries ℂ) (hΔ : HasDelta ci r) : MMod ci :=
  piMap ci (etaVec ci r hΔ)

private theorem hasDelta_sub {r₁ r₂ : PowerSeries ℂ}
    (h₁ : HasDelta ci r₁) (h₂ : HasDelta ci r₂) : HasDelta ci (r₁ - r₂) := by
  intro j
  refine ⟨deltaQuot ci r₁ h₁ j - deltaQuot ci r₂ h₂ j, ?_⟩
  rw [deltaOp_sub, deltaQuot_spec ci r₁ h₁ j, deltaQuot_spec ci r₂ h₂ j]
  change _ = PowerSeries.X * ((deltaQuot ci r₁ h₁ j : PowerSeries ℂ) -
    (deltaQuot ci r₂ h₂ j : PowerSeries ℂ))
  rw [mul_sub]

private theorem eta_sub {r₁ r₂ : PowerSeries ℂ}
    (h₁ : HasDelta ci r₁) (h₂ : HasDelta ci r₂) (hsub : HasDelta ci (r₁ - r₂)) :
    eta ci (r₁ - r₂) hsub = eta ci r₁ h₁ - eta ci r₂ h₂ := by
  have hq : ∀ j : Fin 3, deltaQuot ci (r₁ - r₂) hsub j =
      deltaQuot ci r₁ h₁ j - deltaQuot ci r₂ h₂ j := by
    intro j
    apply deltaQuot_unique
    rw [deltaOp_sub, deltaQuot_spec ci r₁ h₁ j, deltaQuot_spec ci r₂ h₂ j]
    change _ = PowerSeries.X * ((deltaQuot ci r₁ h₁ j : PowerSeries ℂ) -
      (deltaQuot ci r₂ h₂ j : PowerSeries ℂ))
    rw [mul_sub]
  have hpB : pVecB ci (r₁ - r₂) hsub = pVecB ci r₁ h₁ - pVecB ci r₂ h₂ := by
    funext j
    fin_cases j
    · exact hq 2
    · change -deltaQuot ci (r₁ - r₂) hsub 1 = -deltaQuot ci r₁ h₁ 1 - -deltaQuot ci r₂ h₂ 1
      rw [hq 1]; abel
    · exact hq 0
  have hpT : pVecT ci (r₁ - r₂) hsub = pVecT ci r₁ h₁ - pVecT ci r₂ h₂ := by
    funext j
    change ci.bT (pVecB ci (r₁ - r₂) hsub j) = ci.bT (pVecB ci r₁ h₁ j) - ci.bT (pVecB ci r₂ h₂ j)
    rw [hpB, Pi.sub_apply, map_sub]
  have hvec : etaVec ci (r₁ - r₂) hsub = etaVec ci r₁ h₁ - etaVec ci r₂ h₂ := by
    funext k
    apply Subtype.ext
    change mulQ ci.αT (pVecT ci (r₁ - r₂) hsub) k =
      mulQ ci.αT (pVecT ci r₁ h₁) k - mulQ ci.αT (pVecT ci r₂ h₂) k
    rw [hpT, mulQ_sub, Pi.sub_apply]
  dsimp only [eta]
  rw [hvec, map_sub]

private theorem hasDelta_X_sq_mul (b : B) :
    HasDelta ci (PowerSeries.X ^ 2 * (b : PowerSeries ℂ)) := by
  obtain ⟨a, ha⟩ := ci.hρ_surj b
  intro j
  refine ⟨ci.ρ (a * ci.βT j), ?_⟩
  rw [deltaOp, ← ha, ci.hρ_β a j]

private theorem lam_zero_ne_one : ci.lam 0 ≠ 1 := by
  rw [ci.hlam_def 0]
  have ha0 : aVal 0 = (1 : ℂ) := by simp [aVal, aReal]
  rw [ha0]
  intro h
  have hre : Complex.exp ((1 / 4 : ℝ) : ℂ) = ((Real.exp (1 / 4 : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_exp (1 / 4 : ℝ)).symm
  have hcast : ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, hre] at h
  have hr : Real.exp (1 / 4 : ℝ) = 1 := Complex.ofReal_injective h
  have hgt : (1 : ℝ) < Real.exp (1 / 4 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

private theorem eta_eq_zero_iff (r : PowerSeries ℂ) (hΔ : HasDelta ci r) :
    eta ci r hΔ = 0 ↔ ∃ b : B, r = PowerSeries.X ^ 2 * (b : PowerSeries ℂ) := by
  constructor
  · intro heta0
    rw [eta, piMap_eq_zero_iff] at heta0
    rcases heta0 with ⟨u, hu⟩
    have hmul0 : mulQ ci.αT (pVecT ci r hΔ - fun j => (u j : ci.T)) = 0 := by
      rw [mulQ_sub]
      funext j
      exact sub_eq_zero.mpr (congr_fun hu j)
    obtain ⟨a, ha⟩ := ci.hker_Q _ hmul0
    have h2 : pVecT ci r hΔ 2 - a * ci.βT 0 ∈ ci.I_T := by
      have ha2 : pVecT ci r hΔ 2 - (u 2 : ci.T) = a * ci.βT 0 := congr_fun ha 2
      have heq : pVecT ci r hΔ 2 - a * ci.βT 0 = (u 2 : ci.T) := by
        rw [← ha2]; abel
      rw [heq]
      exact (u 2).2
    have hρ2 : ci.ρ (pVecT ci r hΔ 2) = ci.ρ (a * ci.βT 0) := by
      have h0 : ci.ρ (pVecT ci r hΔ 2 - a * ci.βT 0) = 0 := (ci.hρ_ker _).mpr h2
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    have hΔ0 : deltaOp ci 0 (r - PowerSeries.X ^ 2 * (ci.ρ a : PowerSeries ℂ)) = 0 := by
      rw [deltaOp_sub, deltaQuot_spec ci r hΔ 0]
      have hpb2 : deltaQuot ci r hΔ 0 = ci.ρ (pVecT ci r hΔ 2) := by
        rw [pVecT, ci.hρ_bT]; rfl
      rw [hpb2, hρ2, ci.hρ_β a 0]
      exact sub_self _
    have hdiff0 : r - PowerSeries.X ^ 2 * (ci.ρ a : PowerSeries ℂ) = 0 :=
      delta_injective (aVal 0) (ci.lam 0) (lam_zero_ne_one ci) _ hΔ0
    exact ⟨ci.ρ a, sub_eq_zero.mp hdiff0⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := ci.hρ_surj b
    have hdiff_mem : ∀ j : Fin 3, pVecT ci _ hΔ j - mulE ci.βT a j ∈ ci.I_T := by
      intro j
      rw [← ci.hρ_ker, map_sub]
      apply sub_eq_zero.mpr
      apply Subtype.ext
      apply powerSeries_X_mul_cancel
      fin_cases j
      · change PowerSeries.X * (ci.ρ (ci.bT (deltaQuot ci _ hΔ 2)) : PowerSeries ℂ) =
          PowerSeries.X * (ci.ρ (a * ci.βT 2) : PowerSeries ℂ)
        rw [ci.hρ_bT, ← deltaQuot_spec ci _ hΔ 2, ci.hρ_β a 2, ha]
        rfl
      · change PowerSeries.X * (ci.ρ (ci.bT (-deltaQuot ci _ hΔ 1)) : PowerSeries ℂ) =
          PowerSeries.X * (ci.ρ ((-a) * ci.βT 1) : PowerSeries ℂ)
        rw [ci.hρ_bT, Subalgebra.coe_neg, mul_neg, ← deltaQuot_spec ci _ hΔ 1, neg_mul, map_neg,
          Subalgebra.coe_neg, mul_neg, ci.hρ_β a 1, ha]
        rfl
      · change PowerSeries.X * (ci.ρ (ci.bT (deltaQuot ci _ hΔ 0)) : PowerSeries ℂ) =
          PowerSeries.X * (ci.ρ (a * ci.βT 0) : PowerSeries ℂ)
        rw [ci.hρ_bT, ← deltaQuot_spec ci _ hΔ 0, ci.hρ_β a 0, ha]
        rfl
    rw [eta, piMap_eq_zero_iff]
    refine ⟨fun j => ⟨pVecT ci _ hΔ j - mulE ci.βT a j, hdiff_mem j⟩, ?_⟩
    have hsub : (fun j => ((⟨pVecT ci _ hΔ j - mulE ci.βT a j, hdiff_mem j⟩ : ci.I_T) : ci.T)) =
        pVecT ci _ hΔ - mulE ci.βT a := rfl
    rw [hsub, mulQ_sub, mulQ_mulE ci.hβα a, sub_zero]
    rfl

private theorem tT_pow_norm (k : ℕ) (y : ci.T) : ∃ y' : ci.T, ci.tT ^ k * y = y' * ci.tT ^ k := by
  induction k generalizing y with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁⟩ := ci.htT_norm y
    obtain ⟨y₂, hy₂⟩ := ih y₁
    refine ⟨y₂, ?_⟩
    calc
      ci.tT ^ (k + 1) * y = ci.tT ^ k * (ci.tT * y) := by rw [pow_succ, mul_assoc]
      _ = (ci.tT ^ k * y₁) * ci.tT := by rw [hy₁, mul_assoc]
      _ = y₂ * ci.tT ^ (k + 1) := by rw [hy₂, mul_assoc, ← pow_succ]

private theorem rho_mul_tT_pow (k : ℕ) (x : ci.T) : ci.ρ (x * ci.tT ^ k) = ci.ρ x * tB ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    calc
      ci.ρ (x * ci.tT ^ (k + 1)) = ci.ρ ((x * ci.tT ^ k) * ci.tT) := by rw [pow_succ, mul_assoc]
      _ = ci.ρ (x * ci.tT ^ k) * tB := ci.hρ_mul_tT _
      _ = (ci.ρ x * tB ^ k) * tB := by rw [ih x]
      _ = ci.ρ x * tB ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

private theorem saturation (k : ℕ) {x : ci.T} (hxI : x ∈ ci.I_T)
    (hx_dvd : ∃ z : ci.T, x = ci.tT ^ k * z) :
    ∃ i ∈ ci.I_T, x = i * ci.tT ^ k := by
  rcases hx_dvd with ⟨z, rfl⟩
  obtain ⟨y', hy'⟩ := tT_pow_norm ci k z
  have hρ0 : ci.ρ y' * tB ^ k = 0 := by
    rw [← rho_mul_tT_pow ci k y', ← hy']
    exact (ci.hρ_ker _).mpr hxI
  have htB_ne : (tB : B) ≠ 0 := by
    intro h0
    have hX : (PowerSeries.X : PowerSeries ℂ) = 0 := congr_arg Subtype.val h0
    have h1 := congr_arg (PowerSeries.coeff 1) hX
    simp at h1
  have hρy' : ci.ρ y' = 0 := (mul_eq_zero.mp hρ0).resolve_right (pow_ne_zero k htB_ne)
  exact ⟨y', (ci.hρ_ker y').mp hρy', hy'⟩

private theorem TI_isTwoSided : (Ideal.span (ci.I_T : Set ci.T)).IsTwoSided where
  mul_mem_of_left b ha := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span (ci.I_T.smul_mem (MulOpposite.op b) hx)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
    | smul r x _ hx =>
      change (r * x) * b ∈ Ideal.span (ci.I_T : Set ci.T)
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ r hx

private theorem I_mul_TI_pow_mem (n : ℕ) :
    ∀ (i : ci.T) (hi : i ∈ ci.I_T) (z : ci.T),
      z ∈ Ideal.span (ci.I_T : Set ci.T) ^ n →
      (⟨i * z, ci.I_T.smul_mem (MulOpposite.op z) hi⟩ : ci.I_T) ∈
        (Ring.jacobson (RAlg ci) ^ n) • (⊤ : Submodule (RAlg ci) ci.I_T) := by
  have hTI2 : (Ideal.span (ci.I_T : Set ci.T)).IsTwoSided := TI_isTwoSided ci
  induction n with
  | zero =>
    intro i hi z _
    rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    intro i hi z hz
    rw [ideal_pow_succ_eq_mul_pow (Ideal.span (ci.I_T : Set ci.T)) n] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha w hw
      have hstep : ∀ (u : ci.T), u ∈ Ideal.span (ci.I_T : Set ci.T) →
          ∀ (x : ci.T) (hx : x ∈ ci.I_T),
            (⟨x * (u * w), ci.I_T.smul_mem (MulOpposite.op (u * w)) hx⟩ : ci.I_T) ∈
              (Ring.jacobson (RAlg ci) ^ (n + 1)) • (⊤ : Submodule (RAlg ci) ci.I_T) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem j hj =>
          intro x hx
          let rx : RAlg ci := ⟨x, ⟨0, by simpa using hx⟩⟩
          have hrx_jac : rx ∈ Ring.jacobson (RAlg ci) :=
            (idealizer_mem_jacobson_iff ci.hlocal ci.hnt ci.hI_le rx).mpr hx
          have hright : (⟨j * w, ci.I_T.smul_mem (MulOpposite.op w) hj⟩ : ci.I_T) ∈
              (Ring.jacobson (RAlg ci) ^ n) • (⊤ : Submodule (RAlg ci) ci.I_T) :=
            ih j hj w hw
          have heq : (⟨x * (j * w), ci.I_T.smul_mem (MulOpposite.op (j * w)) hx⟩ : ci.I_T) =
              rx • (⟨j * w, ci.I_T.smul_mem (MulOpposite.op w) hj⟩ : ci.I_T) :=
            Subtype.ext rfl
          rw [heq, ideal_pow_succ_eq_mul_pow (Ring.jacobson (RAlg ci)) n, Submodule.mul_smul]
          exact Submodule.smul_mem_smul hrx_jac hright
        | zero =>
          intro x hx
          have heq : (⟨x * (0 * w), ci.I_T.smul_mem (MulOpposite.op (0 * w)) hx⟩ : ci.I_T) = 0 :=
            Subtype.ext (by simp)
          rw [heq]
          exact Submodule.zero_mem _
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          intro x hx
          have heq : (⟨x * ((u₁ + u₂) * w),
              ci.I_T.smul_mem (MulOpposite.op ((u₁ + u₂) * w)) hx⟩ : ci.I_T) =
              ⟨x * (u₁ * w), ci.I_T.smul_mem (MulOpposite.op (u₁ * w)) hx⟩ +
              ⟨x * (u₂ * w), ci.I_T.smul_mem (MulOpposite.op (u₂ * w)) hx⟩ :=
            Subtype.ext (by
              change x * ((u₁ + u₂) * w) = x * (u₁ * w) + x * (u₂ * w)
              rw [add_mul, mul_add])
          rw [heq]
          exact Submodule.add_mem _ (ih₁ x hx) (ih₂ x hx)
        | smul t u _ ihu =>
          intro x hx
          have hxt : x * t ∈ ci.I_T := ci.I_T.smul_mem (MulOpposite.op t) hx
          have heq : (⟨x * ((t • u) * w),
              ci.I_T.smul_mem (MulOpposite.op ((t • u) * w)) hx⟩ : ci.I_T) =
              ⟨(x * t) * (u * w), ci.I_T.smul_mem (MulOpposite.op (u * w)) hxt⟩ :=
            Subtype.ext (by
              change x * ((t * u) * w) = (x * t) * (u * w)
              rw [mul_assoc, mul_assoc])
          rw [heq]
          exact ihu (x * t) hxt
      exact hstep a ha i hi
    · intro z₁ z₂ hz₁ hz₂
      have heq : (⟨i * (z₁ + z₂), ci.I_T.smul_mem (MulOpposite.op (z₁ + z₂)) hi⟩ : ci.I_T) =
          ⟨i * z₁, ci.I_T.smul_mem (MulOpposite.op z₁) hi⟩ +
          ⟨i * z₂, ci.I_T.smul_mem (MulOpposite.op z₂) hi⟩ :=
        Subtype.ext (mul_add _ _ _)
      rw [heq]
      exact Submodule.add_mem _ hz₁ hz₂

private theorem hasDelta_G : HasDelta ci G_series := by
  intro j
  rw [deltaOp, ci.hlam_def j]
  exact delta_G_mem_tB (aVal j)

private theorem eta_G_ne_zero : eta ci G_series (hasDelta_G ci) ≠ 0 := by
  intro h0
  obtain ⟨b, hb⟩ := (eta_eq_zero_iff ci G_series (hasDelta_G ci)).mp h0
  have hmem : G_series ∈ B := by
    rw [hb]
    have hX : (PowerSeries.X : PowerSeries ℂ) ∈ B := tB.2
    exact B.mul_mem (B.pow_mem hX 2) b.2
  exact G_series_not_mem_B hmem

private theorem eta_G_mem_pow_smul (n : ℕ) :
    eta ci G_series (hasDelta_G ci) ∈
      (Ring.jacobson (RAlg ci) ^ n) • (⊤ : Submodule (RAlg ci) (MMod ci)) := by
  obtain ⟨d, hd⟩ := idealizer_pow_le_TI ci.hlocal ci.hnt ci.hfull ci.hcodim
  let N := d * n
  let bP : B := ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ k),
    algebraMap ℂ B (PowerSeries.coeff k G_series) * tB ^ (k - 2)
  let P_ps : PowerSeries ℂ := PowerSeries.X ^ 2 * (bP : PowerSeries ℂ)
  have hP_coeff : ∀ m : ℕ, PowerSeries.coeff m P_ps =
      if m ≤ N then PowerSeries.coeff m G_series else 0 := by
    intro m
    have hP_sum : P_ps = ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 2 ≤ k),
        PowerSeries.C (PowerSeries.coeff k G_series) * PowerSeries.X ^ k := by
      dsimp only [P_ps, bP]
      change PowerSeries.X ^ 2 * B.val _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      change PowerSeries.X ^ 2 * (PowerSeries.C (PowerSeries.coeff k G_series) *
        PowerSeries.X ^ (k - 2)) = _
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hk2]
    rw [hP_sum, map_sum]
    have hterm : ∀ k : ℕ,
        PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k G_series) * PowerSeries.X ^ k) =
          if m = k then PowerSeries.coeff k G_series else 0 := by
      intro k
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hmN : m ≤ N
    · simp only [hmN, ↓reduceIte]
      by_cases hm2 : 2 ≤ m
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [Ne.symm hkm]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmN), hm2⟩)).elim
      · have hG0 : PowerSeries.coeff m G_series = 0 := by
          interval_cases m
          · exact G_series_coeff_zero
          · exact G_series_coeff_one
        rw [hG0]
        apply Finset.sum_eq_zero
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
        have hne : m ≠ k := by omega
        simp [hne]
    · simp only [hmN, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hne : m ≠ k := by omega
      simp [hne]
  have hΔP : HasDelta ci P_ps := hasDelta_X_sq_mul ci bP
  have hηP : eta ci P_ps hΔP = 0 := (eta_eq_zero_iff ci P_ps hΔP).mpr ⟨bP, rfl⟩
  let r' : PowerSeries ℂ := G_series - P_ps
  have hΔr' : HasDelta ci r' := hasDelta_sub ci (hasDelta_G ci) hΔP
  have hη_eq : eta ci G_series (hasDelta_G ci) = eta ci r' hΔr' := by
    rw [eta_sub ci (hasDelta_G ci) hΔP hΔr', hηP, sub_zero]
  rw [hη_eq]
  have hr'_van : ∀ k < N + 1, PowerSeries.coeff k r' = 0 := by
    intro k hk
    dsimp only [r']
    have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
    rw [map_sub, hP_coeff k]
    simp [hkN]
  have hq_dvd : ∀ j : Fin 3, tB ^ N ∣ deltaQuot ci r' hΔr' j := by
    intro j
    rw [B_dvd_tB_pow_iff]
    intro k hk
    have hΔ_van := delta_preserves_order (aVal j) (ci.lam j) r' (N + 1) hr'_van (k + 1) (by omega)
    change PowerSeries.coeff (k + 1) (deltaOp ci j r') = 0 at hΔ_van
    rw [deltaQuot_spec ci r' hΔr' j, PowerSeries.coeff_succ_X_mul] at hΔ_van
    exact hΔ_van
  have hpB_dvd : ∀ j : Fin 3, ∃ g : B, pVecB ci r' hΔr' j = tB ^ N * g := by
    intro j
    fin_cases j
    · exact hq_dvd 2
    · obtain ⟨g, hg⟩ := hq_dvd 1
      exact ⟨-g, by change -deltaQuot ci r' hΔr' 1 = tB ^ N * -g; rw [hg]; ring⟩
    · exact hq_dvd 0
  choose gB hgB using hpB_dvd
  have hpT_dvd : pVecT ci r' hΔr' = fun j => ci.tT ^ N * ci.bT (gB j) := by
    funext j
    change ci.bT (pVecB ci r' hΔr' j) = ci.tT ^ N * ci.bT (gB j)
    rw [hgB j, map_mul, map_pow, ← ci.htT_eq]
  have htTN_mem : ci.tT ^ N ∈ Ideal.span (ci.I_T : Set ci.T) ^ n := by
    have htd : ci.tT ^ d ∈ ci.𝔪 ^ d := Ideal.pow_mem_pow ci.htT_mem d
    have htd_TI : ci.tT ^ d ∈ Ideal.span (ci.I_T : Set ci.T) := hd htd
    have hpow : ci.tT ^ N = (ci.tT ^ d) ^ n := by dsimp only [N]; rw [pow_mul]
    rw [hpow]
    exact Ideal.pow_mem_pow htd_TI n
  have hvec_mem : ∀ k : Fin 3,
      etaVec ci r' hΔr' k ∈ (Ring.jacobson (RAlg ci) ^ n) • (⊤ : Submodule (RAlg ci) ci.I_T) := by
    intro k
    have hmul_eq : (etaVec ci r' hΔr' k : ci.T) =
        ci.tT ^ N * mulQ ci.αT (fun j => ci.bT (gB j)) k := by
      change mulQ ci.αT (pVecT ci r' hΔr') k = _
      rw [hpT_dvd, mulQ_left_mul]
    obtain ⟨i, hiI, hi_eq⟩ := saturation ci N (etaVec ci r' hΔr' k).2 ⟨_, hmul_eq⟩
    have hsub_eq : etaVec ci r' hΔr' k =
        ⟨i * ci.tT ^ N, ci.I_T.smul_mem (MulOpposite.op (ci.tT ^ N)) hiI⟩ := Subtype.ext hi_eq
    rw [hsub_eq]
    exact I_mul_TI_pow_mem ci n i hiI (ci.tT ^ N) htTN_mem
  change (∑ k : Fin 3, BimodTensor.tmul (etaVec ci r' hΔr' k) (sK ci k)) ∈ _
  refine Submodule.sum_mem _ fun k _ => ?_
  let tmulR : ci.I_T →ₗ[RAlg ci] MMod ci :=
    { toFun := fun i => BimodTensor.tmul i (sK ci k)
      map_add' := fun a b => BimodTensor.tmul_add_left a b (sK ci k)
      map_smul' := fun r a => (BimodTensor.smul_tmul r a (sK ci k)).symm }
  have hmap : tmulR (etaVec ci r' hΔr' k) ∈
      Submodule.map tmulR ((Ring.jacobson (RAlg ci) ^ n) • (⊤ : Submodule (RAlg ci) ci.I_T)) :=
    Submodule.mem_map_of_mem (hvec_mem k)
  rw [Submodule.map_smul''] at hmap
  exact Submodule.smul_mono le_rfl le_top hmap

end Construction

theorem refute_jacobson_of_input (ci : CounterexampleInput) :
    ¬ (∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherian Rᵐᵒᵖ R],
      (⨅ n : ℕ, Ring.jacobson R ^ n) = 0) := by
  intro hconj
  let _ : Module (RAlg ci) ci.I_T := instModuleRI ci
  let _ : Module (R'Alg ci)ᵐᵒᵖ ci.K_T := instModuleR'K ci
  have : IsNoetherianRing (RAlg ci) := RAlg_isNoetherianRing ci
  have : IsNoetherian (RAlg ci)ᵐᵒᵖ (RAlg ci) := RAlg_isNoetherian_op ci
  have : IsNoetherianRing (R'Alg ci) := R'Alg_isNoetherianRing ci
  have : IsNoetherian (R'Alg ci)ᵐᵒᵖ (R'Alg ci) := R'Alg_isNoetherian_op ci
  have : Module.Finite (RAlg ci) (MMod ci) := finite_R_M ci
  have : Module.Finite (R'Alg ci)ᵐᵒᵖ (MMod ci) := finite_R'op_M ci
  let Γ : Type := TriMat (RAlg ci) (MMod ci) (R'Alg ci)
  have : IsNoetherianRing Γ := TriMat.isNoetherianRing
  have : IsNoetherian Γᵐᵒᵖ Γ := TriMat.isNoetherian_op
  have hne : (⨅ n : ℕ, Ring.jacobson Γ ^ n) ≠ 0 :=
    TriMat.jacobson_iInf_ne_bot
      (I := Ring.jacobson (RAlg ci)) (K := K_R' ci)
      le_rfl (K_R'_le_jacobson ci) inferInstance (K_R'_isTwoSided ci)
      (eta ci G_series (hasDelta_G ci)) (eta_G_ne_zero ci) (eta_G_mem_pow_smul ci)
  exact hne (hconj Γ)

end

end JacobsonRefute.Sec7

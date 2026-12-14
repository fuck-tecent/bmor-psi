import Conjectures.Erdos.Ms19VojtaProductCount.ArithmeticLimit
import Conjectures.Erdos.Ms19VojtaProductCount.RationalJacobian
import Conjectures.Erdos.Ms19VojtaProductCount.GainBound
import Conjectures.Erdos.Ms19VojtaProductCount.JacobianDescent
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldJacobianBound
import Conjectures.Erdos.Ms19VojtaProductCount.Northcott
import Conjectures.Erdos.Ms19VojtaProductCount.RationalJacobianBound
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldTransfer

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Jacobian Limit

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel MeasureTheory
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (restrict)

variable {C : Type*}
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)]

namespace Limit

variable {N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat] [M.NFHom .rat N]
variable {E : Type} [Field E] {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

abbrev under (v : ℓ.V) := (M.ratHom N).comap (ℓ.spot v)

variable {L : Type} [Field L]
variable (σ : L →+* E) (ev : L →+* M.Q)
variable (h : ∀ x, φ (σ x) = M.ratHom N (ev x))

include h

lemma val_under (v : ℓ.V) (x : L) :
    ReadAt (ℓ.scale v) (M.logAbs (ev x) (ℓ.under v)) (Real.log (ℓ.G.abs v (σ x))) := by
  rw [under, Hom.logAbs_comap, ← h]
  exact ℓ.val v (σ x)

lemma gap (v : ℓ.V) (x : L) (hne : M.logAbs (ev x) (ℓ.under v) ≠ 0) :
    ReadAt (ℓ.scale v) (ℓ.under v).step (ℓ.τ v) ∧
    ℓ.τ v ≤ |Real.log (ℓ.G.abs v (σ x))| := by
  have le := (ℓ.under v).step_le_abs_logAbs _ hne
  have rh := (ℓ.val_under σ ev h v x).abs
  have rs : ReadAt (ℓ.scale v) (ℓ.under v).step (ℓ.τ v) := by
    refine ⟨rh.scale_pos, rh.modest.of_le (ℓ.under v).step_nonneg le, ?_⟩
    rw [Place.step_rat, under, Hom.logP_comap]
    exact ℓ.τ_eq v
  exact ⟨rs, rs.mono rh le⟩

lemma steps : (restrict ℓ.G σ).Steps ℓ.τ := by
  refine ⟨ℓ.τ_meas.aemeasurable, .of_forall ℓ.τ_nonneg, .of_forall fun v x => ?_⟩
  rcases le_or_gt (Real.log (ℓ.G.abs v (σ x))) 0 with hn | hp
  · exact .inl hn
  · right
    change ℓ.τ v ≤ Real.log (ℓ.G.abs v (σ x))
    rw [← abs_of_pos hp]
    refine (ℓ.gap σ ev h v x ?_).2
    exact ((ReadAt.zero (ℓ.scl_pos v)).lt (ℓ.val_under σ ev h v x) hp).ne'

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

lemma penalty_read (v : ℓ.V) (y : I → L) (hy : ∀ i, y i ≠ 0) :
    ReadAt (ℓ.scale v) (penalty (fun i => ev (y i)) (ℓ.under v))
      (if ∀ i, ℓ.G.abs v (σ (y i)) = 1 then 0 else ℓ.τ v) := by
  rw [penalty_apply]
  split
  next hz =>
    have hunit (i) : ℓ.G.abs v (σ (y i)) = 1 := by
      have hp := (ℓ.G.abs v).pos ((map_ne_zero σ).mpr (hy i))
      rw [← Real.exp_log hp, ← (ℓ.val_under σ ev h v (y i)).eq, hz, zero_div,
        st_zero, Real.exp_zero]
    rw [ite_eq_left hunit]
    exact .zero (ℓ.scl_pos v)
  next hn =>
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨rs, le⟩ := ℓ.gap σ ev h v (y i) hi
    split
    next hu =>
      rw [hu i, Real.log_one, abs_zero] at le
      rw [← le.antisymm (ℓ.τ_nonneg v)]
      exact rs
    next => exact rs

lemma gain_transfer (J : A → L) (y : A → I → L) (hy : ∀ a i, y a i ≠ 0)
    (hJ : Minor H (M.mean (gain (ev ∘ J) (fun a i => ev (y a i))))) :
    ∫ v, ⨆ a, (Real.log (ℓ.G.abs v (σ (J a))) -
      if ∀ i, ℓ.G.abs v (σ (y a i)) = 1 then 0 else ℓ.τ v) ∂ℓ.G.μ ≤ 0 := by
  let c := (M.ratHom N).pull (gain (ev ∘ J) (fun a i => ev (y a i)))
  have ctrl : Controlled ℓ.scl c :=
    ℓ.ctrl_pull_gain (M.ratHom N) (fun a => ⟨_, h (J a)⟩) (fun a i => ⟨_, h (y a i)⟩)
  let g v := ⨆ a, (Real.log (ℓ.G.abs v (σ (J a))) -
    if ∀ i, ℓ.G.abs v (σ (y a i)) = 1 then 0 else ℓ.τ v)
  have read := (ℓ.integral (g := g) ctrl (fun v => by
    unfold c g
    rw [Hom.pull_apply, gain_apply, ← Finset.sup'_univ_eq_ciSup]
    exact .sup' _ fun a _ =>
      (ℓ.val_under σ ev h v (J a)).sub (ℓ.penalty_read σ ev h v (y a) (hy a)))).2
  change ∫ v, g v ∂ℓ.G.μ ≤ 0
  rw [← read.eq, read.modest.st_div_nonpos_iff ℓ.unlimited.pos]
  simpa only [c, Hom.mean_pull] using hJ

omit h

lemma jac [Countable E] (r : RationalLogJacobianBound M)
    (bd : ∀ x, Modest H (M.height (φ x))) : ℓ.Jac := by
  intro L _ _ σ ev h k _ _ _ hk hai
  have : Countable L := σ.injective.countable
  have stp := ℓ.steps σ ev h
  refine ⟨stp, logJac_rat (k := k) _ _ ?_ stp ?_⟩
  · refine .of_forall fun v x => ℓ.trivial (σ (algebraMap k L x)) ?_ v
    rw [h, Hom.height_map]
    exact hk x
  intro F I _ _ x hx hx' b A _ _ y hy hj
  let u := F.val.toRingHom
  let J a := b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog k (y a i))
  refine ℓ.gain_transfer (σ.comp u) (ev.comp u) (fun z => h (u z)) J y hy
    (r H ℓ.unlimited _ ?_ ?_ x hx ?_ hx' b y J (fun _ => rfl) hj)
  · intro z
    change ev (F.val (algebraMap k F z)) ∈ _
    rw [F.val.commutes]
    exact hk z
  · intro z
    have hm := bd (σ (u z))
    rw [h, Hom.height_map] at hm
    exact hm
  · exact hai (F.val ∘ x) (hx.map' F.val.injective)

end Limit

def hasLimits : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat] [M.NFHom .rat N], RationalLogJacobianBound M → HasLimits M N :=
  ((saturated C).and (Build.extra N)).mono <| by
    rintro M ⟨_, X⟩ _ _ _ _ r E _ _ H φ h bd
    obtain ⟨ℓ⟩ := Build.exists_limit X φ h bd
    exact ⟨ℓ, ℓ.jac r bd⟩

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end

-- Jacobian Transfer

section

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open ManySortedModel

def transfer_of_integerJacobianBound (h : Jacobian.IntegerJacobianBound) : ArithmeticEvent := by
  intro C F _ _
  let X := Extension.chosen F
  refine (Event.mp (hasLimits X.N) (Event.mp (rationalLogJacobianBound h) (Event.mp (Northcott.rational C) (Event.mp (markers X.N) (Event.mp (Galois.symmetry F X.N) (Event.mp (nfHom .rat X.N) (Event.mp (nfHom F X.N) (Event.mp (nf X.N) (Event.mp (nf .rat) (Event.mp (X.bounded) (Event.of_forall ?_)))))))))))
  intro M hb _ _ _ _ sym marker rat jac limits
  intro _ _
  have symm (hd : ∃ n : ℕ, M.degree F ≤ n) := sym (hb hd)
  constructor
  · exact numberFieldJacobianBound_of_limits (fun hd => ⟨symm hd, marker (hb hd)⟩) (limits jac)
  · intro hd
    obtain ⟨S⟩ := symm hd
    exact Northcott.algebraic rat S

end OAI.NumberTheory.EffectiveVojta.Transfer

end
end
end

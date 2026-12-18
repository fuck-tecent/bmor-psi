import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalPhaseBOutput
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalSeparatorMeso
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostSimulate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPriceMask
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateNoFork
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorTropical

/-!
# Planar Euclidean Spectral Price Interface

Assembles an unconditional planar Euclidean spectral log-price `q : Price ℂ Plane`
satisfying `q.d = dist`, the triangle half-perimeter width bound
`2 * q.width ![a, b, c] ≤ dist a b + dist b c + dist c a`, and sharp subadditivity
for ordinary sums of tensors on a finite set of sites, from the platform-verified
modules in `OaiDec12B05ExtendedRiemannHypothesis`.
-/

noncomputable section

namespace MagicStateRank

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical

/-- Unconditional existence of a planar Euclidean tensor log-price over `ℂ`. -/
theorem exists_plane_price : ∃ q : Price ℂ Plane, q.d = dist := by
  have hpanels := @Diagonal.HasPanelCert.assemblyStep Diagonal.HasNames.assemblyStep
  have hcomp := @Diagonal.PatchImpliesCompression.assemblyStep hpanels
    Diagonal.HasOpenLift.assemblyStep Diagonal.SparseGenus.assemblyStep
    Diagonal.HasSeparator.assemblyStep
  have hmeso := @Diagonal.HasMeso.assemblyStep Diagonal.Graded.Numeric.assemblyStep
  have hphaseA := @Diagonal.CompressionImpliesPhaseA.assemblyStep
    Diagonal.SparseGenus.assemblyStep hmeso
  have hnc : Diagonal.NoCrossing :=
    Diagonal.NoCrossing.assemblyStep Diagonal.Host.assemblyStep
      Diagonal.CrossingImpliesPatch.assemblyStep hcomp hphaseA Diagonal.Recut.assemblyStep
  have hblock : Tensor.BlockObstruction :=
    @Tensor.Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
      WireGeometry.MetricResults.assemblyStep hnc
  exact @Schanuel.TensorPrice.plane Arith.TransferLaws.assemblyStep
    (@Tensor.RobustPrice.assemblyStep hblock) WireGeometry.PriceGeometry.assemblyStep
    ℂ _ _

/-- For any planar Euclidean log-price, the shared-label width of a triangle
is at most half its perimeter. -/
theorem triangle_width_le (q : Price ℂ Plane) (hq : q.d = dist) (a b c : Plane) :
    2 * q.width ![a, b, c] ≤ dist a b + dist b c + dist c a := by
  let r : Rates ℂ Plane := ⟨q.1, Full.rates q⟩
  have h := triangleWidthLaw r ![a, b, c]
  have hd : ∀ u v : Plane, r.d u v = dist u v := fun u v => by
    change q.d u v = dist u v
    rw [hq]
  simpa only [r, Rates.width, Price.width, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

/-- Monotonicity of a log-price under `Layout.Res`. -/
theorem price_res {S X Y : Type} [Finite X] [Finite Y] (q : Price ℂ S)
    {L : Layout S X} {M : Layout S Y} {T : X → ℂ} {U : Y → ℂ}
    (h : L.Res T M U) :
    q (Raw.of M U).obj ≤ q (Raw.of L T).obj :=
  q.res (Obj.res_obj.mpr h)

/-- A pure tensor has log-price zero. -/
theorem price_pure {S X : Type} [Finite X] (q : Price ℂ S)
    {L : Layout S X} {T : X → ℂ} (h : L.Pure T) :
    q (Raw.of L T).obj = 0 := by
  have hres : (1 : Obj ℂ S).Res (Raw.of L T).obj := Obj.Res.pure one_ne_zero h
  exact le_antisymm ((q.res hres).trans_eq q.one) (q.nonneg _)

/-- Scaling a tensor by a scalar does not increase its log-price. -/
theorem res_smul {S X : Type} [Finite X] (L : Layout S X) (c : ℂ) (T : X → ℂ) :
    L.Res T L (fun x => c * T x) := by
  have h := Layout.res_mul T (Layout.pure_const L c)
  refine Eq.mp ?_ h
  congr 1
  funext x
  ring

/-- Scaling a tensor by a nonzero scalar preserves its log-price. -/
theorem price_smul_eq {S X : Type} [Finite X] (q : Price ℂ S)
    (L : Layout S X) {c : ℂ} (hc : c ≠ 0) (T : X → ℂ) :
    q (Raw.of L (fun x => c * T x)).obj = q (Raw.of L T).obj := by
  apply le_antisymm (price_res q (res_smul L c T))
  have h := res_smul L c⁻¹ (fun x => c * T x)
  have heq : (fun x => c⁻¹ * (c * T x)) = T := by
    funext x
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [heq] at h
  exact price_res q h

/-- Negating a tensor preserves its log-price. -/
theorem price_neg_eq {S X : Type} [Finite X] (q : Price ℂ S)
    (L : Layout S X) (T : X → ℂ) :
    q (Raw.of L (-T)).obj = q (Raw.of L T).obj := by
  have h : (-T : X → ℂ) = fun x => (-1 : ℂ) * T x := by
    funext x; simp
  rw [h]
  exact price_smul_eq q L (by norm_num) T

/-- Equivalent index types with matching layouts give identical `Obj` values. -/
theorem raw_obj_equiv {S X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} (e : X ≃ Y)
    (he : ∀ s x y, L.rel s x y ↔ M.rel s (e x) (e y))
    {T : X → ℂ} {U : Y → ℂ} (hTU : ∀ x, T x = U (e x)) :
    (Raw.of L T).obj = (Raw.of M U).obj :=
  Raw.obj_eq.mpr (.inl ⟨e, fun s x y h => (he s x y).mp h, hTU⟩)

/-- Product of two `Raw.of` objects equals the `tmul` tensor on the product layout. -/
theorem raw_mul_obj {S X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (M : Layout S Y) (T : X → ℂ) (U : Y → ℂ) :
    (Raw.of L T).obj * (Raw.of M U).obj = (Raw.of (L.prod M) (tmul T U)).obj := rfl

/-- Tensor power `tpow` has log-price `n * q T`. -/
theorem price_tpow {S X : Type} [Finite X] (q : Price ℂ S)
    (L : Layout S X) (T : X → ℂ) (n : ℕ) :
    q (Raw.of (L.pow n) (tpow T n)).obj = n * q (Raw.of L T).obj := by
  have hp : ((Raw.of L T).power n).obj = (Raw.of L T).obj ^ n := Raw.power_obj (Raw.of L T) n
  change q ((Raw.of L T).power n).obj = _
  rw [hp, q.pow]

/-- Sharp subadditivity for ordinary sums of tensors supported on `Set.range g`
when `0 < q.width g`. -/
theorem sharp_sum_le {S X I J : Type} [Finite X] [Fintype I] [Nonempty I] [Fintype J]
    (q : Price ℂ S) (L : Layout S X) (t : J → X → ℂ) (g : I → S)
    (hsupp : L.supp ⊆ Set.range g) (hw : 0 < q.width g) :
    (q.ρ (Raw.of L (∑ j, t j)).obj) ^ (q.width g)⁻¹ ≤
      ∑ j, (q.ρ (Raw.of L (t j)).obj) ^ (q.width g)⁻¹ := by
  let Ls : Layout S (I → J) := Layout.shared g J
  let LM : Layout S (X × (I → J)) := L.prod Ls
  let ind : J → (I → J) → ℂ := fun j y => if y = fun _ => j then 1 else 0
  let s : J → X × (I → J) → ℂ := fun j => tmul (t j) (ind j)
  have hLM_supp : LM.supp ⊆ Set.range g := by
    refine (Layout.supp_prod L Ls).trans (Set.union_subset hsupp ?_)
    refine (Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)
    exact (Layout.supp_atom (g i) J).trans (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  have hread : ∀ i : I, Reads LM s (g i) := by
    intro i j k x y hx hy hrel
    have hxj : ind j x.2 ≠ 0 := fun hz => hx (by simp [s, hz])
    have hyk : ind k y.2 ≠ 0 := fun hz => hy (by simp [s, hz])
    have hx2 : x.2 = fun _ => j := by
      by_contra hne; exact hxj (by simp [ind, hne])
    have hy2 : y.2 = fun _ => k := by
      by_contra hne; exact hyk (by simp [ind, hne])
    have hrel_i : x.2 i = y.2 i := hrel.2 i rfl
    rw [hx2, hy2] at hrel_i
    exact hrel_i
  have hsoft := Full.direct q LM s g hLM_supp hread
  simp only [SoftEq, hw, ↓reduceIte] at hsoft
  have hres_sum : LM.Res (∑ j, s j) L (∑ j, t j) := by
    have hcon := Layout.res_contract (K := ℂ) L Ls (∑ j, s j)
    refine Eq.mp ?_ hcon
    congr 1
    funext x
    simp only [Finset.sum_apply, s, tmul, ind]
    rw [Finset.sum_comm]
    congr 1
    funext j
    rw [Finset.sum_eq_single (fun _ => j)]
    · simp
    · intro y _ hy
      simp [hy]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hle_sum : q.ρ (Raw.of L (∑ j, t j)).obj ≤ q.ρ (Raw.of LM (∑ j, s j)).obj :=
    q.ρ_res (Obj.res_obj.mpr hres_sum)
  have hterm : ∀ j : J, q.ρ (Raw.of LM (s j)).obj ≤ q.ρ (Raw.of L (t j)).obj := by
    intro j
    have hind_pure : Ls.Pure (ind j) := by
      have heq : ind j = tpi (fun _ : I => fun a : J => if a = j then (1 : ℂ) else 0) := by
        funext y
        simp only [ind, tpi_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left,
          funext_iff]
      rw [heq]
      refine Layout.pure_tpi (fun i => Layout.At.pure (s := g i) ?_)
      intro a b hrel
      rw [hrel rfl]
    have hprod : (Raw.of LM (s j)).obj = (Raw.of L (t j)).obj * (Raw.of Ls (ind j)).obj := rfl
    rw [hprod, q.ρ_mul]
    have h0 : q (Raw.of Ls (ind j)).obj = 0 := price_pure q hind_pure
    by_cases hne : (Raw.of Ls (ind j)).obj = 0
    · rw [hne, q.ρ_zero, mul_zero]; exact q.nonneg_ρ _
    · rw [q.ρ_of hne, h0, Real.rpow_zero, mul_one]
  calc
    (q.ρ (Raw.of L (∑ j, t j)).obj) ^ (q.width g)⁻¹
        ≤ (q.ρ (Raw.of LM (∑ j, s j)).obj) ^ (q.width g)⁻¹ :=
          Real.rpow_le_rpow (q.nonneg_ρ _) hle_sum (inv_nonneg.mpr hw.le)
    _ = ∑ j, (q.ρ (Raw.of LM (s j)).obj) ^ (q.width g)⁻¹ := hsoft
    _ ≤ ∑ j, (q.ρ (Raw.of L (t j)).obj) ^ (q.width g)⁻¹ :=
          Finset.sum_le_sum fun j _ =>
            Real.rpow_le_rpow (q.nonneg_ρ _) (hterm j) (inv_nonneg.mpr hw.le)

/-- Two-term sharp subadditivity: `q.ρ(T + U)^{1/w} ≤ q.ρ(T)^{1/w} + q.ρ(U)^{1/w}`. -/
theorem sharp_add_le {S X I : Type} [Finite X] [Fintype I] [Nonempty I]
    (q : Price ℂ S) (L : Layout S X) (T U : X → ℂ) (g : I → S)
    (hsupp : L.supp ⊆ Set.range g) (hw : 0 < q.width g) :
    (q.ρ (Raw.of L (T + U)).obj) ^ (q.width g)⁻¹ ≤
      (q.ρ (Raw.of L T).obj) ^ (q.width g)⁻¹ + (q.ρ (Raw.of L U).obj) ^ (q.width g)⁻¹ := by
  let t : Bool → X → ℂ := fun b => cond b U T
  have hsum : (∑ b : Bool, t b) = T + U := by
    funext x
    simp [t, add_comm]
  have h := sharp_sum_le q L t g hsupp hw
  rw [hsum, Fintype.sum_bool] at h
  simpa [t, add_comm] using h

end MagicStateRank

end

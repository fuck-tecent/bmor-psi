import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Rat.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle002
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle024
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle028
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle034
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle036
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle038
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle039
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle041

section
namespace SmoothPred.M3
open Finset Real
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {X : Type*} [Fintype X]




theorem sparse_entrywise_norm (A : Matrix X X ℂ) (S T : Finset X) (e : ℝ) (he : 0 ≤ e)
    (hz : ∀ i j, i ∉ S ∨ j ∉ T → A i j = 0)
    (hb : ∀ i j, ‖A i j‖ ≤ e) :
    ‖A‖ ≤ e * sqrt ((S.card:ℝ) * (T.card:ℝ)) := by
  have h := V4.Actual.matrix_schur A (fun _ => 1) (fun _ => zero_lt_one)
    ((T.card:ℝ)*e) ((S.card:ℝ)*e) (by positivity) (by positivity)
    (fun i => by
      simp only [mul_one]
      have hh : (∑ j, ‖A i j‖) = ∑ j ∈ T, ‖A i j‖ := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro j _ hj
        rw [hz _ _ (Or.inr hj),norm_zero]
      rw [hh]
      exact (sum_le_sum (fun j _ => hb i j)).trans_eq (by simp [nsmul_eq_mul]))
    (fun j => by
      simp only [mul_one]
      have hh : (∑ i, ‖A i j‖) = ∑ i ∈ S, ‖A i j‖ := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro i _ hi
        rw [hz _ _ (Or.inl hi),norm_zero]
      rw [hh]
      exact (sum_le_sum (fun i _ => hb i j)).trans_eq (by simp [nsmul_eq_mul]))
  refine h.trans_eq ?_
  rw [show (T.card:ℝ)*e*((S.card:ℝ)*e) = e^2*((S.card:ℝ)*(T.card:ℝ)) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq he]

theorem dense_entrywise_norm (A : Matrix X X ℂ) (e : ℝ) (he : 0 ≤ e)
    (hb : ∀ i j, ‖A i j‖ ≤ e) :
    ‖A‖ ≤ (Fintype.card X:ℝ)*e := by
  have h := sparse_entrywise_norm A univ univ e he (by simp) hb
  simpa only [card_univ, ← pow_two, sqrt_sq (Nat.cast_nonneg _), mul_comm e] using h

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination SmoothPred.M2GateFibre
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {V : Type*} {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 350000 in
def majorGroupMatrix (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (m r : ℕ) (D : ℝ) : Matrix (V×ZMod N) (V×ZMod N) ℂ :=
  fun x y => W x.1 y.1 x.2 y.2 *
    cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) *
    realGroup q m r D (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs)

set_option maxHeartbeats 350000 in
def uncutGroupMatrix (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (m r : ℕ) (D : ℝ) : Matrix (V×ZMod N) (V×ZMod N) ℂ :=
  fun x y => W x.1 y.1 x.2 y.2 *
    cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) *
    ((N:ℂ)⁻¹*∑ t ∈ sampledGroup N q m r D,
      wave (((cycleDet geo x.1 y.1:ZMod N)-x.2+y.2)*t))

set_option maxHeartbeats 350000 in
theorem exact_major_groups_norm {I : Type*} [Fintype I] [Fintype V]
    {d : ℕ} (hN : N=q*d) (m r : I → ℕ)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, r i < m i)
    (hdistinct : ∀ i j, i≠j → (r i:ℝ)/m i ≠ (r j:ℝ)/m j)
    {D E : ℝ} (hD : 0≤D) (hsep : 2*(q:ℝ)*D<1)
    (hgap : ∀ i j, i≠j → 2*(D+E)<1/((q:ℝ)*m i*m j))
    (T : ℕ) (hcut : (T:ℝ)/(N:ℝ)≤E)
    (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (L R : Finset (V×ZMod N)) (K J ε τ : ℝ)
    (hK : 0≤K) (hJ : 0≤J) (hε : 0≤ε) (hτ : 0≤τ)
    (hw : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2‖≤K)
    (hz : ∀ x y, x∉L ∨ y∉R → W x.1 y.1 x.2 y.2=0)
    (hJact : ∀ x∈L, ∀ y∈R,
      |((cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs:ℤ):ℝ)|≤J)
    (hτact : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2-cutBoth T (W x.1 y.1) x.2 y.2‖≤τ)
    (hPhysical : ∀ i, ‖majorGroupMatrix geo c u v W (m i) (r i) D‖≤ε) :
    ‖∑ i, majorGroupMatrix geo c u v W (m i) (r i) D‖ ≤
      ε+(1+(Fintype.card I:ℝ))*
        ((K*((q:ℝ)*(2+2*Real.pi*J)/(N:ℝ)))*sqrt ((L.card:ℝ)*(R.card:ℝ))+
          (Fintype.card (V×ZMod N):ℝ)*τ) := by
  let e := K*((q:ℝ)*(2+2*Real.pi*J)/(N:ℝ))
  have he : 0≤e := by dsimp [e]; positivity
  refine true_groups_norm hN m r hm hr hdistinct hD hgap T hcut W
    (cycleResidue geo c u v)
    (fun (t : ZMod N) x y => (N:ℂ)⁻¹*wave (t*(cycleDet geo x y:ZMod N)))
    (fun i => majorGroupMatrix geo c u v W (m i) (r i) D)
    (fun i => uncutGroupMatrix geo c u v W (m i) (r i) D)
    ε _ _ hε (by positivity) (by positivity) hPhysical ?_ ?_
  · intro i
    apply sparse_entrywise_norm _ L R e he
    · intro x y hh
      simp only [Matrix.sub_apply,majorGroupMatrix,uncutGroupMatrix,hz x y hh,zero_mul,sub_self]
    · intro x y
      by_cases active : x∈L ∧ y∈R
      · let j := cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs
        let g := cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)
        have ha := uncut_group_error (N:=N) (m:=m i) (r:=r i) hD hsep j
          (W x.1 y.1 x.2 y.2) g
        have hcast : (j:ZMod N)=(cycleDet geo x.1 y.1:ZMod N)-x.2+y.2 := by
          simp only [j,Int.cast_sub,Int.cast_add,ZMod.coe_valMinAbs]
        rw [hcast] at ha
        have hg : ‖g‖≤1 := cycle_residue_bound geo c u v _ _ _ _
        have hj := hJact x active.1 y active.2
        change _ ≤ e
        refine ha.trans ?_
        apply mul_le_mul
        · exact (mul_le_mul (hw x y) hg (norm_nonneg _) hK).trans_eq (mul_one _)
        · apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add_right (mul_le_mul_of_nonneg_left hj (by positivity : 0≤2*Real.pi)) _
        · positivity
        · exact hK
      · have h : x∉L ∨ y∉R := not_and_or.mp active
        simp only [Matrix.sub_apply,majorGroupMatrix,uncutGroupMatrix,hz x y h,zero_mul,sub_self,norm_zero]
        exact he
  · intro i
    apply dense_entrywise_norm _ τ hτ
    intro x y
    have h := arc_trunc_entry_error (V:=V) (q:=q) (N:=N) hN (sampledGroup N q (m i) (r i) D) T W
      (cycleResidue geo c u v) (cycleDet geo) x y (hτact x y)
    have hg := cycle_residue_bound geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)
    have he : uncutGroupMatrix geo c u v W (m i) (r i) D x y =
        ((N:ℂ)⁻¹*∑ t ∈ sampledGroup N q (m i) (r i) D,
          wave (((cycleDet geo x.1 y.1:ZMod N)-x.2+y.2)*t)) *
          W x.1 y.1 x.2 y.2 * cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) := by
      unfold uncutGroupMatrix
      exact mul_comm _ _ |>.trans (mul_assoc _ _ _).symm
    rw [Matrix.sub_apply,he]
    exact h.trans ((mul_le_mul_of_nonneg_left hg hτ).trans_eq (mul_one _))


end
end SmoothPred.M3

end


section
namespace SmoothPred.M1WindowRegularity

open MeasureTheory Set Real SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1Sharp SmoothPred.M1SharpPhysical SmoothPred.M1ShiftNorm SmoothPred.M1Trivial
  SmoothPred.M1Oscillation SmoothPred.M3 SmoothPred.M1WindowBound

noncomputable section

set_option maxHeartbeats 1000000 in
theorem physicalW_continuous (w : X→X→ℂ) (p : Vec) (τ a : ℝ)
    (ha : 0<a) (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y≠0 → a≤x.2 ∧ a≤y.2) :
    Continuous (Function.uncurry (physicalW w p τ)) := by
  let invL (x : X×X) := (max x.1.2 a)⁻¹
  let invR (x : X×X) := (max x.2.2 a)⁻¹
  have hcL : Continuous invL := by
    exact ((continuous_snd.comp continuous_fst).max continuous_const).inv₀
      (fun x => ne_of_gt (ha.trans_le (le_max_right x.1.2 a)))
  have hcR : Continuous invR := by
    exact ((continuous_snd.comp continuous_snd).max continuous_const).inv₀
      (fun x => ne_of_gt (ha.trans_le (le_max_right x.2.2 a)))
  let ph (x : X×X) := (2*Real.pi)*τ*dot p x.1.1*dot p x.2.1*(invL x-invR x)
  have hcph : Continuous ph := by
    unfold ph dot
    fun_prop
  have hcont : Continuous (Function.uncurry (actualWeight w p τ)) := by
    have he : Function.uncurry (actualWeight w p τ) = fun x => w x.1 x.2 * osc (ph x) := by
      funext x
      unfold Function.uncurry actualWeight ph invL invR
      by_cases hx : w x.1 x.2=0
      · simp [hx]
      · obtain ⟨hL,hR⟩ := hs _ _ hx
        rw [max_eq_left hL,max_eq_left hR]
    rw [he]
    exact hw.mul (osc_continuous.comp hcph)
  have hpair : Continuous (fun x : Real3×Real3 => (toReal3.symm x.1,toReal3.symm x.2)) := by
    change Continuous (fun x : Real3×Real3 => (((x.1.1,x.1.2.1),x.1.2.2),((x.2.1,x.2.2.1),x.2.2.2)))
    fun_prop
  change Continuous (Function.uncurry (actualWeight w p τ) ∘ (fun x : Real3×Real3 => (toReal3.symm x.1,toReal3.symm x.2)))
  exact hcont.comp hpair


end
end SmoothPred.M1WindowRegularity

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowRegularity SmoothPred.M1SharpPhysical
  SmoothPred.M1Trivial SmoothPred.M1ShiftNorm
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical

noncomputable section

structure WindowCertificate (P : ℝ) (W : Real3→Real3→ℂ) (σ : ℝ) : Prop where
  P_nonneg : 0≤P
  sigma_nonneg : 0≤σ
  continuousW : Continuous (Function.uncurry W)
  energyLp : ∀ (F : Real3→ℂ) (N : ℝ),
    Measurable F → (∀ x, ‖F x‖≤N) → MemLp F 2 (volume : Measure Real3) →
    l2Energy volume (realAct volume (realWindow P W) F) ≤ σ^2*l2Energy volume F ∧
    MemLp (realAct volume (realWindow P W) F) 2 (volume : Measure Real3)

namespace CellTable
variable {I L X : Type*} [Fintype I] [Fintype L] [MeasurableSpace X] {μ : Measure X}
omit [Fintype I] in
set_option maxHeartbeats 2000000 in
theorem spread_measurable (T : CellTable μ I L) (u : L→ℂ) (i : I) :
    Measurable (T.spread u i) := by
  unfold spread
  apply Finset.measurable_fun_sum
  intro p _
  unfold cellTerm
  split_ifs
  · exact measurable_const.indicator (T.meas p)
  · exact measurable_const

omit [Fintype I] in
set_option maxHeartbeats 2000000 in
theorem spread_bounded (T : CellTable μ I L) (u : L→ℂ) (i : I) (x : X) :
    ‖T.spread u i x‖ ≤ ∑ p, ‖u p‖ := by
  unfold spread
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro p _
  unfold cellTerm
  split_ifs with hp
  · by_cases hx : x∈T.region p <;> simp [hx]
  · exact norm_zero.trans_le (norm_nonneg _)
end CellTable

variable {L M : Type*} [Fintype L] [Fintype M]

set_option maxHeartbeats 2000000 in
theorem m3_single_group_certified :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (W : Real3 → Real3 → ℂ) (f : L → ℂ) (g : M → ℂ) (σ δ : ℝ),
        WindowCertificate P W σ → 0≤δ →
        let V := (volume : Measure Real3)
        let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
        let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
        let K := realWindow P W
        (∀ p' q', ∀ x ∈ T.region p', ∀ y ∈ S.region q',
          ‖K x y-K (anchor A C B (lp p')) (anchor A C B (rp q'))‖≤δ) →
        ‖finitePair (fun p' q' =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp p')) (ringRow R (rp q'))*
          K (anchor A C B (lp p')) (anchor A C B (rp q'))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hcore⟩ := m3_single_group (L:=L) (M:=M)
  refine ⟨C₀,hC₀,?_⟩
  intro R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B P hA hC hB hprod
    lp rp hl hr W f g σ δ hcert hδ
  dsimp only
  intro hMesh
  let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
  have hWindow := window_cell_regularity hcert.P_nonneg hcert.continuousW R A C B
  have hInp (i : Row R) := hcert.energyLp (S.spread g i) (∑ p, ‖g p‖)
    (S.spread_measurable g i) (S.spread_bounded g i) (S.spread_memLp g i)
  exact hcore hR c r hrc u v huv keepL keepR hL hR' A C B P hA hC hB hprod lp rp hl hr W f g σ δ
    hcert.sigma_nonneg hδ (fun x q' => hWindow.1 x (rp q')) (fun p' q' => hWindow.2 (lp p') (rp q'))
    hMesh (fun i => (hInp i).1) (fun i => (hInp i).2)

open SmoothPred.M1Energy
open SmoothPred.M1Fibre (dot)

set_option maxHeartbeats 2000000 in
theorem physical_certificate_low (w : SmoothPred.M1Operator.X→SmoothPred.M1Operator.X→ℂ)
    (p : SmoothPred.M1Fibre.Vec) (τ R R₀ U P a b M₀ : ℝ)
    (ha : 0<a) (hR : 0≤R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P) (hM : 0≤M₀)
    (hw : Continuous (Function.uncurry w)) (hw₀ : ∀ x y, ‖w x y‖≤M₀)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b) :
    WindowCertificate P (physicalW w p τ) (sharpFactor U P*Real.sqrt (trivialBudget R M₀)) := by
  refine ⟨zero_le_one.trans hP,mul_nonneg (sharpFactor_nonneg U P hU hP) (Real.sqrt_nonneg _),?_,?_⟩
  · exact physicalW_continuous w p τ a ha hw (fun x y hn => ⟨(hs x y hn).1.2.1,(hs x y hn).2.2.1⟩)
  · intro F N hF hFN hF2
    exact window_energy_low w p F τ R R₀ U P a b M₀ N ha hR hRR hb hU hUbig hP hM
      hw.measurable hw₀ hs hF hFN hF2

set_option maxHeartbeats 2000000 in
theorem physical_certificate_high (w : SmoothPred.M1Operator.X→SmoothPred.M1Operator.X→ℂ)
    (p : SmoothPred.M1Fibre.Vec) (τ R R₀ U P a b P₀ η M₀ C : ℝ)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P)
    (hP₀ : 0<P₀) (hη : 0<η) (hτ : 1≤|τ|) (hM : 0≤M₀) (hC : 0≤C) (hp : ‖p‖≤P₀)
    (hw : Continuous (Function.uncurry w)) (hw₁ : ∀ x, ContDiff ℝ 1 (w x))
    (hw₀ : ∀ x y, ‖w x y‖≤M₀) (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|) :
    WindowCertificate P (physicalW w p τ)
      (sharpFactor U P*Real.sqrt (decayPrefactor R a b U P₀ η M₀ C*m1Decay τ)) := by
  refine ⟨zero_le_one.trans hP,mul_nonneg (sharpFactor_nonneg U P hU hP) (Real.sqrt_nonneg _),?_,?_⟩
  · exact physicalW_continuous w p τ a ha hw (fun x y hn => ⟨(hs x y hn).1.2.1,(hs x y hn).2.1.2.1⟩)
  · intro F N hF hFN hF2
    exact window_energy_high w p F τ R R₀ U P a b P₀ η M₀ C N ha hab hR hRR hb hU hUbig hP
      hP₀ hη hτ hM hC hp hw.measurable hw₁ hw₀ hwD hs hF hFN hF2




end
end SmoothPred.M3

end


section
open Finset Real Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.liftedWindow (τ : ℝ) (w : X→X→ℂ) (x y : ↥C.geoFin) (b a : ZMod N) : ℂ :=
  ((m.B:ℂ)⁻¹) * cycleWeight Subtype.val C.A₁ C.A₂ m.B (physicalW w C.windowLinear τ) (x,b) (y,a)

theorem ChartEnvelope.majorGroup_physical {d' m' H : ℕ} [NeZero H]
    (hN : N=q*d') (hH : H=q*m') (τ P : ℝ) (r : ℕ)
    (a : ℤ) (γ : (DetOneRows (ZMod q))) (w : X→X→ℂ) (x y : ↥C.geoFin × ZMod N) :
    majorGroupMatrix Subtype.val (a:ZMod q) (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
      (C.liftedWindow τ w) m' r (P/(m.B:ℝ)) x y =
      ((1:ℂ)/(m.B:ℂ)^2) *
      rawRotated (a:ZMod q) (r:ZMod H) (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
        (fun _=>True) (fun _=>True) (ringRow H (cyclePos Subtype.val x)) (ringRow H (cyclePos Subtype.val y)) *
      realWindow P (physicalW w C.windowLinear τ)
        (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val x)) (anchor C.A₁ C.A₂ m.B (cyclePos Subtype.val y)) := by
  have hB : (0:ℝ) < m.B := by exact_mod_cast (Nat.zero_lt_one.trans m.hB)
  have h1 : 0<C.A₁ := (rpow_pos_of_pos hB _).trans_le C.scale₁
  have h2 : 0<C.A₂ := (rpow_pos_of_pos hB _).trans_le C.scale₂
  simpa only [majorGroupMatrix,ChartEnvelope.liftedWindow,Complex.ofReal_natCast] using
    cycle_true_eq hN hH Subtype.val (a:ZMod q) (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
      (C.modular_columns_det_one γ) C.A₁ C.A₂ m.B P h1 h2 C.area
      (physicalW w C.windowLinear τ) x y

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.V5
open Finset Real
open scoped ComplexConjugate
variable {I J : Type*}

theorem diagonal_energy (S : Finset I) (a x : I → ℂ) (A : ℝ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ A) :
    energy S (fun i => a i * x i) ≤ A^2 * energy S x := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)
    (sq_nonneg _)

theorem diagonal_transport (S : Finset I) (T : Finset J) (K H : I → J → ℂ)
    (a : I → ℂ) (b : J → ℂ) (A B δ : ℝ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (hb : ∀ j ∈ T, ‖b j‖ ≤ B)
    (heq : ∀ i ∈ S, ∀ j ∈ T, H i j = a i * b j * K i j)
    (hK : ∀ x, energy S (applyKernel T K x) ≤ δ^2 * energy T x)
    (x : J → ℂ) :
    energy S (applyKernel T H x) ≤ (A*B*δ)^2 * energy T x := by
  let y := fun j => b j * x j
  have he : energy S (applyKernel T H x) =
      energy S (fun i => a i * applyKernel T K y i) := by
    apply sum_congr rfl
    intro i hi
    have hh : applyKernel T H x i = a i * applyKernel T K y i := by
      unfold applyKernel
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [heq i hi j hj]
      dsimp [y]
      ring
    rw [hh]
  rw [he]
  calc
    _ ≤ A^2 * energy S (applyKernel T K y) := diagonal_energy _ _ _ _ ha
    _ ≤ A^2 * (δ^2 * energy T y) := mul_le_mul_of_nonneg_left (hK _) (sq_nonneg _)
    _ ≤ A^2 * (δ^2 * (B^2 * energy T x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (diagonal_energy T b x B hb) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem pair_to_energy (S : Finset I) (T : Finset J) (K : I → J → ℂ) (δ : ℝ)
    (h : ∀ (u : I → ℂ) (x : J → ℂ),
      ‖∑ i ∈ S, ∑ j ∈ T, conj (u i) * K i j * x j‖ ≤
        δ * sqrt (energy S u) * sqrt (energy T x))
    (x : J → ℂ) :
    energy S (applyKernel T K x) ≤ δ^2 * energy T x := by
  let u := applyKernel T K x
  have hu : 0 ≤ energy S u := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 ≤ energy T x := sum_nonneg fun _ _ => sq_nonneg _
  have hp : ∑ i ∈ S, ∑ j ∈ T, conj (u i) * K i j * x j = (energy S u : ℂ) := by
    unfold energy
    push_cast
    apply sum_congr rfl
    intro i hi
    simp only [mul_assoc,← mul_sum]
    change conj (u i)*u i = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h1 := h u x
  rw [hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] at h1
  have h2 := pow_le_pow_left₀ hu h1 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hx] at h2
  change energy S u ≤ _
  rcases hu.eq_or_lt with hz|hp
  · rw [←hz]; positivity
  · apply le_of_mul_le_mul_right _ hp
    nlinarith only [h2]


end SmoothPred.V5

end


section
namespace SmoothPred.V5
open Finset
open scoped Classical
variable {I : Type*} {S T U : Finset I}

theorem energy_restrict (h : S ⊆ U) (x : I → ℂ) :
    energy S x ≤ energy (@univ U _) (fun i => x i.val) := by
  unfold energy
  rw [show (@univ U _) = U.attach from rfl, Finset.sum_attach U (fun i => ‖x i‖^2)]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem energy_extend (h : T ⊆ U) (x : I → ℂ) :
    energy (@univ U _) (fun j => if j.val ∈ T then x j.val else 0) = energy T x := by
  unfold energy
  rw [show (@univ U _) = U.attach from rfl,
    Finset.sum_attach U (fun j => ‖if j ∈ T then x j else 0‖^2)]
  rw [← sum_subset h (f:=fun j => ‖if j ∈ T then x j else 0‖^2)
    (fun j _ hj => by simp [hj])]
  exact sum_congr rfl fun j hj => by simp [hj]

theorem union_transport (hS : S ⊆ U) (hT : T ⊆ U)
    (K : U → U → ℂ) (H : I → I → ℂ) (δ : ℝ)
    (heq : ∀ i j : U, H i.val j.val = K i j)
    (hK : ∀ x, energy univ (applyKernel univ K x) ≤ δ^2 * energy univ x)
    (x : I → ℂ) :
    energy S (applyKernel T H x) ≤ δ^2 * energy T x := by
  let y : U → ℂ := fun j => if j.val ∈ T then x j.val else 0
  have hh (i : U) : applyKernel univ K y i = applyKernel T H x i.val := by
    unfold applyKernel
    simp only [←heq,y]
    rw [show (@univ U _) = U.attach from rfl,
      Finset.sum_attach U (fun j => H i.val j * (if j ∈ T then x j else 0))]
    rw [← sum_subset hT (f:=fun j => H i.val j * (if j ∈ T then x j else 0))
      (fun j _ hj => by simp [hj])]
    exact sum_congr rfl fun j hj => by simp [hj]
  have ha := hK y
  rw [show applyKernel univ K y = (fun i : U => applyKernel T H x i.val) from funext hh,
    show energy univ y = energy T x from energy_extend hT x] at ha
  exact (energy_restrict hS _).trans ha

end SmoothPred.V5

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D6 SmoothPred.D2 SmoothPred.D5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


theorem oscillatory_decay {e f L A q t τ : ℝ}
    (he : 0 < e) (hf : 0 < f) (hL : 1 ≤ L)
    (hq : 1 ≤ q) (htau : t/12 ≤ |τ|) (hminor : L^A < max q t) :
    q^(-e)*(1+|τ|)^(-f) ≤ (12:ℝ)^(min e f) * L^(-(A*min e f)) := by
  have hL0 := zero_lt_one.trans_le hL
  have hq0 := zero_lt_one.trans_le hq
  have hτ : 1 ≤ 1+|τ| := by linarith [abs_nonneg τ]
  have h1 : L^A/12 ≤ q*(1+|τ|) := by
    rcases lt_max_iff.mp hminor with h|h
    · exact (show L^A/12 ≤ q by linarith).trans (le_mul_of_one_le_right hq0.le hτ)
    · exact (show L^A/12 ≤ 1+|τ| by linarith).trans
        (le_mul_of_one_le_left (by positivity) hq)
  have hmin : 0 < min e f := lt_min he hf
  calc
    _ ≤ q^(-(min e f))*(1+|τ|)^(-(min e f)) :=
      mul_le_mul (rpow_le_rpow_of_exponent_le hq (neg_le_neg (min_le_left _ _)))
        (rpow_le_rpow_of_exponent_le hτ (neg_le_neg (min_le_right _ _)))
        (by positivity) (by positivity)
    _ = (q*(1+|τ|))^(-(min e f)) := by rw [mul_rpow hq0.le (by positivity)]
    _ ≤ (L^A/12)^(-(min e f)) :=
      rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← rpow_mul hL0.le,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 12), mul_neg,div_inv_eq_mul,mul_comm]

theorem eventually_m3_budget {e f g c C E A : ℝ} (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hc : 0 < c) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hA : (E+2)/min e f ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (q t τ B ν : ℝ), 1 ≤ q → t/12 ≤ |τ| →
      L^A < max q t → exp (c*L^(1/10:ℝ)) ≤ B → ν ≤ 4*L →
      C*(q^(-e)*(1+|τ|)^(-f)+B^(-g))*ν ≤ L^(-E) := by
  have hm : 0 < min e f := lt_min he hf
  have ha := (div_le_iff₀ hm).mp hA
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (4*C*((12:ℝ)^(min e f)+1)),
    exp_absorb (b:=1/10) (c:=c*g) (a:=0) (by norm_num) (by positivity)
      (by norm_num) (show 0 ≤ E+2 by linarith) 1] with L hL hlarge hsmall
  intro q t τ B ν hq ht hminor hB hν
  have hL0 := zero_lt_one.trans_le hL
  have hq0 := zero_lt_one.trans_le hq
  have hB0 := (exp_pos _).trans_le hB
  have hb : B^(-g) ≤ L^(-(E+2)) := by
    apply (rpow_le_rpow_of_nonpos (exp_pos _) hB (neg_nonpos.mpr hg.le)).trans
    rw [← exp_mul, show (c*L^(1/10:ℝ))*(-g) = -(c*g*L^(1/10:ℝ)) by ring]
    simpa using hsmall
  have hosc := (oscillatory_decay he hf hL hq ht hminor).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (neg_le_neg ha))
      (by positivity))
  calc
    _ ≤ C*(q^(-e)*(1+|τ|)^(-f)+B^(-g))*(4*L) :=
      mul_le_mul_of_nonneg_left hν (by positivity)
    _ ≤ C*((12:ℝ)^(min e f)*L^(-(E+2))+L^(-(E+2)))*(4*L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hosc hb) hC)
        (by positivity)
    _ = (4*C*((12:ℝ)^(min e f)+1))*L*L^(-(E+2)) := by ring
    _ ≤ L*L*L^(-(E+2)) := by gcongr
    _ = _ := by
      calc
        _ = L^(2:ℝ)*L^(-(E+2)) := by rw [rpow_two]; ring
        _ = _ := by rw [← rpow_add hL0, show 2+ -(E+2) = -E by ring]


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end


section
namespace SmoothPred.M3
open Real

theorem choose_period {B : ℝ} {q : ℕ} (hb : 2 ≤ B) (hq : 0 < q) (hqb : (q:ℝ) ≤ B) :
    ∃ N T : ℕ, N = q*⌈B^10⌉₊ ∧ T = ⌊(N:ℝ)*(B^(1/300:ℝ)/B)⌋₊ ∧ 0 < N ∧ 0 < T ∧
      B^10 ≤ (N:ℝ) ∧ (N:ℝ) ≤ B^12 ∧
      (T:ℝ)/(N:ℝ) ≤ (B^(1/600:ℝ))^2/B ∧ (B^(1/600:ℝ))^2/B ≤ 4*(T:ℝ)/(N:ℝ) := by
  let N := q*⌈B^10⌉₊
  let P := B^(1/300:ℝ)
  let T := ⌊(N:ℝ)*(P/B)⌋₊
  have hb0 : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hl : B^10 ≤ (N:ℝ) := by
    dsimp [N]
    rw [Nat.cast_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) hq1)
  have hu : (N:ℝ) ≤ B^12 := by
    dsimp [N]
    rw [Nat.cast_mul]
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ B^10)
    calc
      _ ≤ B*(B^10+B^10) := mul_le_mul hqb (by linarith [show 1 ≤ B^10 from one_le_pow₀ hb1])
          (by positivity) hb0.le
      _ = 2*B^11 := by ring
      _ ≤ B*B^11 := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  have hN : 0 < (N:ℝ) := (by positivity : 0 < B^10).trans_le hl
  have hP : 1 ≤ P := one_le_rpow hb1 (by norm_num)
  have hlarge : 2 ≤ (N:ℝ)*(P/B) := by
    rw [←mul_div_assoc, le_div_iff₀ hb0]
    calc
      _ ≤ B^2 := by nlinarith
      _ ≤ B^10 := pow_le_pow_right₀ hb1 (by norm_num)
      _ ≤ N := hl
      _ ≤ _ := le_mul_of_one_le_right hN.le hP
  have hfloor : (T:ℝ) ≤ N*(P/B) := Nat.floor_le (by linarith)
  have hbot : (N:ℝ)*(P/B) < T+1 := Nat.lt_floor_add_one _
  have hT : (0:ℝ) < T := by linarith
  have he : (B^(1/600:ℝ))^2 = P := by
    rw [← rpow_natCast,←rpow_mul hb0.le]
    norm_num [P]
  refine ⟨N,T,rfl,rfl,by exact_mod_cast hN,by exact_mod_cast hT,hl,hu,?_⟩
  rw [he,div_le_iff₀ hN,le_div_iff₀ hN,mul_comm (P/B)]
  constructor <;> linarith

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real

set_option maxHeartbeats 600000 in
theorem combined_errors {B q N R K J L G V τ : ℝ}
    (hb : 1 ≤ B) (hq : 0 ≤ q) (hqb : q ≤ B) (hN : B^10 ≤ N)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hkb : K ≤ B) (hj : 0 ≤ J) (hjb : J ≤ B^2)
    (hl : 0 ≤ L) (hlb : L ≤ B^3) (hg : 0 ≤ G) (hgb : G ≤ B)
    (hv : 0 ≤ V) (hvb : V ≤ B^15) (ht : 0 ≤ τ) (htb : τ ≤ R/B^24) :
    (1+G)*((K*(q*(2+2*Real.pi*J)/N))*L+V*τ) ≤ 2*(2+2*Real.pi+R)/B^2 := by
  have hb0 := zero_lt_one.trans_le hb
  have hn0 := (by positivity : 0 < B^10).trans_le hN
  have hc : 2+2*Real.pi*J ≤ (2+2*Real.pi)*B^2 := by
    have h := mul_le_mul_of_nonneg_left hjb (by positivity : 0 ≤ 2*Real.pi)
    linarith [show 1 ≤ B^2 from one_le_pow₀ hb]
  have hfirst : (K*(q*(2+2*Real.pi*J)/N))*L ≤ (2+2*Real.pi)/B^3 := by
    calc
      _ ≤ (B*(B*((2+2*Real.pi)*B^2)/B^10))*B^3 := by gcongr
      _ = _ := by field_simp
  have hsecond : V*τ ≤ R/B^3 := by
    calc
      _ ≤ B^15*(R/B^24) := by gcongr
      _ = R/B^9 := by field_simp
      _ ≤ R/B^3 := div_le_div_of_nonneg_left hr (by positivity)
          (pow_le_pow_right₀ hb (by norm_num))
  calc
    _ ≤ (2*B)*((2+2*Real.pi)/B^3+R/B^3) :=
      mul_le_mul (by linarith) (add_le_add hfirst hsecond) (by positivity) (by positivity)
    _ = _ := by field_simp

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Filter Set Real
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
def periodizeSlice {P : ℝ} (hP : 0<P) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (toIcoMod hP (-P/2) x)

set_option maxHeartbeats 1800000 in
theorem periodizeSlice_periodic {P : ℝ} (hP : 0<P) (f : ℝ → ℂ) :
    Function.Periodic (periodizeSlice hP f) P := by
  intro x
  unfold periodizeSlice
  rw [toIcoMod_add_right]

set_option maxHeartbeats 1800000 in
theorem periodizeSlice_eq {P : ℝ} (hP : 0<P) (f : ℝ → ℂ)
    {x : ℝ} (hx : x ∈ Ico (-P/2) (P/2)) : periodizeSlice hP f x=f x := by
  unfold periodizeSlice
  have ht : toIcoMod hP (-P/2) x=x := (toIcoMod_eq_iff hP).mpr
    ⟨⟨hx.1,by linarith only [hx.2]⟩,0,by simp⟩
  rw [ht]

set_option maxHeartbeats 1800000 in
private theorem mod_eventually_interior {P : ℝ} (hP : 0<P) (x : ℝ)
    (hx : -(P/2) < toIcoMod hP (-P/2) x) :
    (fun z => toIcoMod hP (-P/2) z) =ᶠ[𝓝 x]
      (fun z => z-(toIcoDiv hP (-P/2) x : ℝ)*P) := by
  let k := toIcoDiv hP (-P/2) x
  let r := toIcoMod hP (-P/2) x
  have hmove : x-(k:ℝ)*P=r := by
    simp only [r,k,toIcoMod,zsmul_eq_mul]
  have hr : r<P/2 := by
    have hm := (toIcoMod_mem_Ico hP (-P/2) x).2
    linarith only [hm]
  have hn : {z : ℝ | z-(k:ℝ)*P ∈ Ioo (-P/2) (P/2)} ∈ 𝓝 x := by
    apply (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
    change x-(k:ℝ)*P ∈ Ioo (-P/2) (P/2)
    rw [hmove]
    exact ⟨by linarith only [hx],hr⟩
  filter_upwards [hn] with z hz
  change z-(k:ℝ)*P ∈ Ioo (-P/2) (P/2) at hz
  refine (toIcoMod_eq_iff hP).mpr ⟨⟨hz.1.le,by linarith only [hz.2]⟩,k,?_⟩
  rw [zsmul_eq_mul]
  ring

set_option maxHeartbeats 1800000 in
private theorem mod_eventually_zero_at_seam {P S : ℝ} (hP : 0<P)
    (hS : S<P/2) (f : ℝ → ℂ) (hf : ∀ x, S < |x| → f x=0)
    (x : ℝ) (hx : toIcoMod hP (-P/2) x = -P/2) :
    periodizeSlice hP f =ᶠ[𝓝 x] (fun _=>0) := by
  let k := toIcoDiv hP (-P/2) x
  have hmove : x-(k:ℝ)*P= -P/2 := by
    simpa only [toIcoMod,zsmul_eq_mul] using hx
  let δ := min (P/2) (P/2-S)/2
  have hδ : 0<δ := div_pos (lt_min (by linarith only [hP]) (by linarith only [hS])) (by norm_num)
  have hδP : δ<P := by
    have h := min_le_left (P/2) (P/2-S)
    dsimp [δ] at *
    linarith
  have hδS : δ<P/2-S := by
    have h := min_le_right (P/2) (P/2-S)
    dsimp [δ] at *
    linarith
  filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
  have hclose : |z-x|<δ := by
    simpa only [Metric.mem_ball,Real.dist_eq] using hz
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  unfold periodizeSlice
  by_cases hxz : x≤z
  · have hmod : toIcoMod hP (-P/2) z=z-(k:ℝ)*P := by
      refine (toIcoMod_eq_iff hP).mpr ⟨⟨by linarith only [hmove,hxz],
        by linarith only [hmove,hu,hδP]⟩,k,?_⟩
      rw [zsmul_eq_mul]
      ring
    rw [hmod]
    apply hf
    exact (by linarith only [hmove,hu,hδS] : S< -(z-(k:ℝ)*P)).trans_le (neg_le_abs _)
  · have hmod : toIcoMod hP (-P/2) z=z-((k-1:ℤ):ℝ)*P := by
      apply (toIcoMod_eq_iff hP).mpr
      push_cast
      refine ⟨⟨by linarith only [hmove,hl,hδP],
        by linarith only [hmove,lt_of_not_ge hxz]⟩,k-1,?_⟩
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [hmod]
    apply hf
    apply (show S<z-((k-1:ℤ):ℝ)*P by push_cast; linarith only [hmove,hl,hδS]).trans_le
    exact le_abs_self _

set_option maxHeartbeats 1800000 in
theorem periodizeSlice_derivative {P S : ℝ} (hP : 0<P) (hS : S<P/2)
    (f g : ℝ→ℂ) (hf : ∀ x, S < |x| → f x=0) (hg : ∀ x, S < |x| → g x=0)
    (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (periodizeSlice hP f) (periodizeSlice hP g x) x := by
  let k := toIcoDiv hP (-P/2) x
  let r := toIcoMod hP (-P/2) x
  have hmove : x-(k:ℝ)*P=r := by simp only [r,k,toIcoMod,zsmul_eq_mul]
  have hlow : -P/2 ≤ r := (toIcoMod_mem_Ico hP (-P/2) x).1
  by_cases h : r = -P/2
  · have he : periodizeSlice hP g x =0 := by
      unfold periodizeSlice
      rw [show toIcoMod hP (-P/2) x=-P/2 from h]
      exact hg _ (by rw [abs_of_neg (by linarith only [hP])]; linarith only [hS])
    rw [he]
    exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
      (mod_eventually_zero_at_seam hP hS f hf x h)
  · have hlt : -(P/2) < r := by
      rcases lt_or_eq_of_le hlow with H|H
      · linarith only [H]
      · exact (h H.symm).elim
    have hi : HasDerivAt (fun z : ℝ => z-(k:ℝ)*P) 1 x :=
      (hasDerivAt_id x).sub_const ((k:ℝ)*P)
    have hd' := (hd ((fun z : ℝ => z-(k:ℝ)*P) x)).scomp x hi
    change HasDerivAt (f ∘ fun z : ℝ => z-(k:ℝ)*P) ((1:ℝ) • g (x-(k:ℝ)*P)) x at hd'
    rw [hmove,one_smul] at hd'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [mod_eventually_interior hP x hlt] with z hz
    unfold periodizeSlice
    rw [hz]
    rfl



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Set Real
noncomputable section

variable {N : ℕ} [NeZero N]

set_option maxHeartbeats 2100000 in
private theorem periodize_eq_Ioc {P S : ℝ} (hP : 0<P) (hS : S<P/2)
    (f : ℝ → ℂ) (hf : ∀ x, S < |x| → f x=0)
    (x : ℝ) (hx : x∈Ioc (-P/2) (P/2)) :
    periodizeSlice hP f x=f x := by
  rcases lt_or_eq_of_le hx.2 with h|rfl
  · exact periodizeSlice_eq hP f ⟨hx.1.le,h⟩
  · rw [← show -P/2+P=P/2 by ring, periodizeSlice_periodic, periodizeSlice_eq hP f
      (show -P/2∈Ico (-P/2) (P/2) from ⟨le_rfl,by linarith only [hP]⟩)]
    rw [hf _ (by rw [abs_of_neg (by linarith only [hP])]; linarith only [hS])]
    symm
    apply hf
    rw [show -P/2+P=P/2 by ring,abs_of_pos (by linarith only [hP])]
    exact hS

set_option maxHeartbeats 2100000 in
theorem centered_periodicSample {B S : ℝ} (hB : 0<B) (hS : S<(N:ℝ)/B/2)
    (f : ℝ → ℂ) (hf : ∀ x, S < |x| → f x=0) (z : ZMod N) :
    periodicSample (1/B) (periodizeSlice
      (show 0<(N:ℝ)*(1/B) from by exact mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (one_div_pos.mpr hB)) f) z = f ((z.valMinAbs:ℝ)/B) := by
  let hs : 0<(N:ℝ)*(1/B) := mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (one_div_pos.mpr hB)
  have H := nthDiff_periodicSample_cast (N:=N) (1/B) 0 (periodizeSlice hs f)
    (periodizeSlice_periodic hs f) z.valMinAbs
  simp only [ZMod.coe_valMinAbs,nthDiff,nthDiffReal] at H
  rw [H,show (z.valMinAbs:ℝ)*(1/B)=(z.valMinAbs:ℝ)/B by ring]
  change periodizeSlice hs f ((z.valMinAbs:ℝ)/B) = f ((z.valMinAbs:ℝ)/B)
  have hS' : S<(N:ℝ)*(1/B)/2 := by rwa [mul_one_div]
  apply periodize_eq_Ioc hs hS' f hf ((z.valMinAbs:ℝ)/B)
  have hz := ZMod.valMinAbs_mem_Ioc z
  have h₁ : -(N:ℝ)<(z.valMinAbs:ℝ)*2 := by exact_mod_cast hz.1
  have h₂ : (z.valMinAbs:ℝ)*2≤N := by exact_mod_cast hz.2
  constructor
  · change -((N:ℝ)*(1/B))/2 < (z.valMinAbs:ℝ)/B
    rw [show -((N:ℝ)*(1/B))/2 = ((-(N:ℝ))/2)/B by ring]
    exact div_lt_div_of_pos_right (by linarith only [h₁]) hB
  · change (z.valMinAbs:ℝ)/B ≤ (N:ℝ)*(1/B)/2
    rw [show (N:ℝ)*(1/B)/2 = ((N:ℝ)/2)/B by ring]
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) hB.le




set_option maxHeartbeats 2100000 in
theorem centered_two_axis_cutoff {T n : ℕ} (hT : 0<T) {B S M : ℝ}
    (hB : 0<B) (hS : S<(N:ℝ)/B/2) (hM : 0≤M)
    (W : ℝ → ℝ → ℂ)
    (F G : ℝ → ℕ → ℝ → ℂ)
    (hf : ∀ y, F y 0 = (fun x => W x y))
    (hg : ∀ x, G x 0 = W x)
    (hFz : ∀ y k x, S < |x| → F y k x=0)
    (hGz : ∀ x k y, S < |y| → G x k y=0)
    (hfd : ∀ y k, k<n → ∀ t, HasDerivAt (F y k) (F y (k+1) t) t)
    (hgd : ∀ x k, k<n → ∀ t, HasDerivAt (G x k) (G x (k+1) t) t)
    (hfM : ∀ y t, ‖F y n t‖≤M) (hgM : ∀ x t, ‖G x n t‖≤M)
    (x y : ZMod N) :
    let W' := fun a b : ZMod N => W ((a.valMinAbs:ℝ)/B) ((b.valMinAbs:ℝ)/B)
    ‖W' x y-cutBoth T W' x y‖≤
      ((N:ℝ)+(N:ℝ)^2)*(M*|1/B|^n)/(4*(T:ℝ)/(N:ℝ))^n := by
  dsimp only
  let hs : 0<(N:ℝ)*(1/B) := mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) (one_div_pos.mpr hB)
  have hS' : S<(N:ℝ)*(1/B)/2 := by rwa [mul_one_div]
  let F' := fun y : ZMod N => fun k => periodizeSlice hs (F ((y.valMinAbs:ℝ)/B) k)
  let G' := fun x : ZMod N => fun k => periodizeSlice hs (G ((x.valMinAbs:ℝ)/B) k)
  refine two_axis_periodic_cutoff hT hM _ F' G' ?_ ?_
    (fun y => periodizeSlice_periodic hs _) (fun x => periodizeSlice_periodic hs _) ?_ ?_ ?_ ?_ x y
  · intro y
    funext z
    dsimp only [F']
    rw [centered_periodicSample hB hS _ (hFz _ 0) z, hf]
  · intro x
    funext z
    dsimp only [G']
    rw [centered_periodicSample hB hS _ (hGz _ 0) z, hg]
  · intro y k hk t
    exact periodizeSlice_derivative hs hS' _ _ (hFz _ k) (hFz _ (k+1)) (hfd _ _ hk) t
  · intro x k hk t
    exact periodizeSlice_derivative hs hS' _ _ (hGz _ k) (hGz _ (k+1)) (hgd _ _ hk) t
  · intro y t
    exact hfM _ _
  · intro x t
    exact hgM _ _



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real
noncomputable section

set_option maxHeartbeats 1800000 in
theorem two_axis_cut_numerics {H B N T M C : ℝ} (hH : 1≤H) (hB : 0<B) (hN : 0<N)
    (hT : 0<T) (hM : 0≤M) (hC : 0≤C)
    (hNmax : N≤H^7200) (hDeriv : M≤C*H^28800)
    (hCut : H^2/B ≤ 4*T/N) :
    (N+N^2)*(M*|1/B|^(28800:ℕ))/(4*T/N)^(28800:ℕ) ≤ 2*C/H^14400 := by
  have hHp : 0<H := zero_lt_one.trans_le hH
  have hT' : 0<4*T/N := by positivity
  have hRatio : (1/B)/(4*T/N) ≤ 1/H^2 := by
    apply (div_le_iff₀ hT').mpr
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hHp 2)]
    simpa only [div_mul_eq_mul_div,one_mul] using hCut
  have hpow : N+N^2≤2*H^14400 := by
    have h1 : H^7200 ≤ H^14400 := pow_le_pow_right₀ hH (by norm_num)
    have h2 : N^2≤(H^7200)^2 := pow_le_pow_left₀ hN.le hNmax 2
    rw [← pow_mul] at h2
    norm_num only [Nat.reduceMul] at h2
    linarith only [hNmax,h1,h2]
  have hmid : M*((1/B)/(4*T/N))^(28800:ℕ) ≤ C/H^28800 := by
    have hu := mul_le_mul hDeriv
      (pow_le_pow_left₀ (show 0≤(1/B)/(4*T/N) from by positivity) hRatio 28800)
      (show 0≤((1/B)/(4*T/N))^(28800:ℕ) from by positivity) (show 0≤C*H^28800 from by positivity)
    refine hu.trans_eq ?_
    rw [div_pow,one_pow,← pow_mul]
    norm_num only [Nat.reduceMul]
    rw [show (57600:ℕ)=28800+28800 by decide,pow_add]
    field_simp
  calc
    _ = (N+N^2)*(M*((1/B)/(4*T/N))^(28800:ℕ)) := by
      rw [abs_of_pos (one_div_pos.mpr hB),div_pow]
      simp only [div_eq_mul_inv,mul_assoc,mul_pow,inv_pow,one_pow,one_mul]
    _ ≤ (2*H^14400)*(C/H^28800) := by
      exact mul_le_mul hpow hmid (by positivity) (by positivity)
    _ = _ := by
      rw [show (28800:ℕ)=14400+14400 by decide,pow_add]
      field_simp
      <;> ring

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real

theorem actual_cut_choice {B : ℝ} {q : ℕ}
    (hb : 2 ≤ B) (hq : 0 < q) (hqb : (q:ℝ) ≤ B) :
    ∃ N T : ℕ, N = q*⌈B^10⌉₊ ∧ T = ⌊(N:ℝ)*(B^(1/300:ℝ)/B)⌋₊ ∧ 0 < N ∧ 0 < T ∧
      B^10 ≤ (N:ℝ) ∧ (N:ℝ) ≤ B^12 ∧
      (T:ℝ)/(N:ℝ) ≤ B^(1/300:ℝ)/B ∧
      ∀ M C : ℝ, 0 ≤ M → 0 ≤ C → M ≤ C*B^48 →
      ((N:ℝ)+(N:ℝ)^2)*(M*|1/B|^(28800:ℕ))/(4*(T:ℝ)/N)^(28800:ℕ) ≤ 2*C/B^24 := by
  obtain ⟨N,T,hn,ht,hN,hT,hlo,hhi,hsmall,hlarge⟩ := choose_period hb hq hqb
  have hb0 : 0 < B := by linarith
  have h1 : 1 ≤ B^(1/600:ℝ) := one_le_rpow (by linarith) (by norm_num)
  have he : (B^(1/600:ℝ))^2=B^(1/300:ℝ) := by
    rw [← rpow_natCast,←rpow_mul hb0.le]; norm_num
  have hap (n a : ℕ) (hh : (1/600:ℝ)*n=a) : (B^(1/600:ℝ))^n=B^a := by
    rw [← rpow_natCast,←rpow_mul hb0.le,hh,rpow_natCast]
  rw [he] at hsmall
  refine ⟨N,T,hn,ht,hN,hT,hlo,hhi,hsmall,?_⟩
  intro M C hM hC hu
  have hh := two_axis_cut_numerics h1 hb0 (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
    hM hC (by rw [hap 7200 12 (by norm_num)]; exact hhi)
    (by rw [hap 28800 48 (by norm_num)]; exact hu) hlarge
  rw [hap 14400 24 (by norm_num)] at hh
  exact hh

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.L5Kernel AddCircle
open scoped BigOperators Interval ENNReal Classical
noncomputable section

def circleClosedArc (u v : ℝ) : Set Torus := ((↑) : ℝ → Torus) '' Icc u v

private theorem arc_in_fundamental {u v : ℝ} (h : v-u < 1) :
    Icc u v ⊆ Ioc ((u+v-1)/2) ((u+v-1)/2+1) := by
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem fundamental_coe_mem_arc {u v : ℝ} (h : v-u < 1) {x : ℝ}
    (hx : x ∈ Ioc ((u+v-1)/2) ((u+v-1)/2+1)) :
    (x:Torus) ∈ circleClosedArc u v ↔ x ∈ Icc u v := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hye := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p:=(1:ℝ))
      (arc_in_fundamental h hy) hx).mp he
    exact hye ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem circleClosedArc_measurable {u v : ℝ} (h : v-u < 1) :
    MeasurableSet (circleClosedArc u v) := by
  let t := (u+v-1)/2
  let a := (AddCircle.measurableEquivIoc (1:ℝ) t)
  have he : circleClosedArc u v = (Subtype.val ∘ a) ⁻¹' Icc u v := by
    ext θ
    have hx : ((a θ).1:Torus) = θ := a.symm_apply_apply θ
    rw [← hx] at ⊢
    have e := (fundamental_coe_mem_arc h (a θ).2)
    have h2 : a ((a θ).1:Torus) = a θ := congrArg a hx
    simp only [Set.mem_preimage, Function.comp_apply,h2]
    exact e
  rw [he]
  exact (measurable_subtype_coe.comp a.measurable) measurableSet_Icc

theorem torus_haar_eq_volume : (volume : Measure Torus) = μT := by
  rw [volume_eq_smul_haarAddCircle]
  simp

theorem fourier_lift_e (j : ℤ) (x : ℝ) :
    fourier j (x:Torus) = SmoothPred.D5.e ((j:ℝ)*x) := by
  rw [fourier_coe_apply]
  unfold SmoothPred.D5.e
  push_cast
  congr 1
  ring

theorem closedArc_integral {u v : ℝ} (huv : u ≤ v) (h : v-u < 1) (j : ℤ) :
    (∫ θ in circleClosedArc u v, fourier j θ ∂μT) =
      ∫ x in u..v, SmoothPred.D5.e ((j:ℝ)*x) := by
  let t := (u+v-1)/2
  let C := circleClosedArc u v
  have hC : MeasurableSet C := circleClosedArc_measurable h
  rw [← torus_haar_eq_volume, ← integral_indicator hC,
    ← AddCircle.integral_preimage (1:ℝ) t]
  rw [intervalIntegral.integral_of_le huv]
  calc
    _ = ∫ x in Ioc t (t+1), (Icc u v).indicator (fun x => SmoothPred.D5.e ((j:ℝ)*x)) x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change C.indicator (fourier j) (x:Torus) = (Icc u v).indicator (fun x => SmoothPred.D5.e ((j:ℝ)*x)) x
      by_cases hmem : x ∈ Icc u v
      · have hh := (fundamental_coe_mem_arc h hx).mpr hmem
        rw [indicator_of_mem hh,indicator_of_mem hmem,fourier_lift_e]
      · have hh : (x:Torus) ∉ C := fun hy => hmem ((fundamental_coe_mem_arc h hx).mp hy)
        rw [indicator_of_notMem hh,indicator_of_notMem hmem]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr (arc_in_fundamental h),integral_Icc_eq_integral_Ioc]


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.C4Cyclic
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def OnMajor (q : ℕ) (B P θ : ℝ) : Prop :=
  ∃ m r : ℕ, 0 < m ∧ (m:ℝ)≤P ∧ r < m ∧ r.Coprime m ∧
    ∃ k : ℤ, |θ-((r:ℝ)/(q*m)+(k:ℝ)/q)|≤P/B



set_option maxHeartbeats 1000000 in
theorem rational_has_group {q d : ℕ} (hq : 0<q) (hd : 0<d) (p : ℤ) :
    ∃ m r : ℕ, 0 < m ∧ m∣d ∧ r < m ∧ r.Coprime m ∧
      ∃ k : ℤ, (p:ℝ)/d=(r:ℝ)/(q*m)+(k:ℝ)/q := by
  let a : ℚ := (q:ℚ)*(p:ℚ)/(d:ℚ)
  let k : ℤ := ⌊a⌋
  let f : ℚ := a-(k:ℚ)
  let m := f.den
  let r := f.num.natAbs
  have hf0 : 0≤f := sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f<1 := by
    unfold f k
    linarith only [Int.lt_floor_add_one a]
  have hfn : 0≤f.num := Rat.num_nonneg.mpr hf0
  have hnum : (r:ℤ)=f.num := Int.natAbs_of_nonneg hfn
  have hmd : 0 < m := f.pos
  have hdiv : m∣d := by
    have hfd : f = Rat.divInt ((q:ℤ)*p-k*(d:ℤ)) (d:ℤ) := by
      rw [← Rat.intCast_div_eq_divInt]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      unfold f a
      have hd' : (d:ℚ)≠0 := by positivity
      field_simp
    change f.den ∣ d
    rw [hfd]
    exact_mod_cast (Rat.den_dvd ((q:ℤ)*p-k*(d:ℤ)) (d:ℤ))
  have hfr : ((r:ℕ):ℚ)/(m:ℚ)=f := by
    rw [← Int.cast_natCast r,hnum]
    exact (Rat.num_div_den f)
  have hr : r < m := by
    have hm : (0:ℚ) < m := by exact_mod_cast hmd
    have hh : (r:ℚ)/(m:ℚ)<1 := by rwa [hfr]
    exact_mod_cast (div_lt_one hm).mp hh
  refine ⟨m,r,hmd,hdiv,hr,f.reduced,k,?_⟩
  have hfR : (r:ℝ)/(m:ℝ) = (a:ℝ)-(k:ℝ) := by
    exact (by simpa only [f,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast] using
      congrArg (fun x : ℚ => (x:ℝ)) hfr)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hm' : (0:ℝ) < m := by exact_mod_cast hmd
  push_cast [a] at hfR
  change (r:ℝ)/(m:ℝ) = (q:ℝ)*(p:ℝ)/(d:ℝ)-(k:ℝ) at hfR
  calc
    _ = (((q:ℝ)*(p:ℝ)/(d:ℝ))/(q:ℝ)) := by field_simp
    _ = _ := by
      have hd' : (0:ℝ)<d := by exact_mod_cast hd
      field_simp at hfR ⊢
      nlinarith only [hfR]

set_option maxHeartbeats 1000000 in
theorem outside_of_no_group {q : ℕ} (hq : 0<q) {B P θ : ℝ}
    (hP : 0<P) (h : ¬ OnMajor q B P θ) :
    outsideMajor θ B (P/2) := by
  intro p d hd hdp _
  by_contra hn
  obtain ⟨m,r,hm,hdiv,hr,hco,k,hp⟩ := rational_has_group hq hd p
  have hml : (m:ℝ)≤P := ((Nat.cast_le.mpr (Nat.le_of_dvd hd hdiv)).trans hdp).trans
    (by linarith)
  apply h
  refine ⟨m,r,hm,hml,hr,hco,k,?_⟩
  rw [← hp,← show 2*(P/2)/B = P/B by ring]
  exact le_of_not_gt hn



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.L5Kernel AddCircle
open scoped BigOperators Interval ENNReal Classical
noncomputable section

def rationalGroups (P : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 ⌊P⌋₊) ×ˢ (Finset.range ⌊P⌋₊)).filter
    (fun p => p.2 < p.1 ∧ p.2.Coprime p.1)

theorem mem_rationalGroups {P : ℝ} (hP : 0 ≤ P) {m r : ℕ} :
    (m,r) ∈ rationalGroups P ↔ 0 < m ∧ (m:ℝ)≤P ∧ r < m ∧ r.Coprime m := by
  simp only [rationalGroups,mem_filter,mem_product,Finset.mem_Icc,Finset.mem_range]
  have hfloor : m ≤ ⌊P⌋₊ ↔ (m:ℝ)≤P := Nat.le_floor_iff hP
  constructor
  · rintro ⟨⟨⟨hlo,hhi⟩,_⟩,hr,hc⟩
    exact ⟨hlo,hfloor.mp hhi,hr,hc⟩
  · rintro ⟨hm,hmb,hr,hc⟩
    exact ⟨⟨⟨hm,hfloor.mpr hmb⟩,hr.trans_le (hfloor.mpr hmb)⟩,hr,hc⟩

def majorPart (q : ℕ) (B P : ℝ) : Set Torus :=
  ⋃ p ∈ (rationalGroups P ×ˢ Finset.range q),
    circleClosedArc (centre q p.1.1 p.1.2 p.2 - P/B)
      (centre q p.1.1 p.1.2 p.2 + P/B)

theorem majorPart_measurable (q : ℕ) (B P : ℝ) (hD : 2*(P/B) < 1) :
    MeasurableSet (majorPart q B P) := by
  unfold majorPart
  apply MeasurableSet.biUnion (Finset.finite_toSet _).countable
  intro p hp
  exact circleClosedArc_measurable (by linarith)

theorem OnMajor_mem_majorPart {q : ℕ} (hq : 0 < q) {B P θ : ℝ} (hP : 0 ≤ P) :
    OnMajor q B P θ → (θ:Torus) ∈ majorPart q B P := by
  rintro ⟨m,r,hm,hmp,hr,hcop,k,hk⟩
  let j := (k % (q:ℤ)).toNat
  let w := k / (q:ℤ)
  have hqZ : 0 < (q:ℤ) := by exact_mod_cast hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hj : (j:ℤ) = k % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hjq : j < q := by
    exact_mod_cast (hj ▸ Int.emod_lt_of_pos k hqZ : (j:ℤ) < (q:ℤ))
  have he : (j:ℤ) + (q:ℤ)*w = k := by rw [hj,Int.emod_add_mul_ediv]
  have heR : (j:ℝ) + (q:ℝ)*(w:ℝ) = (k:ℝ) := by exact_mod_cast he
  have heq : centre q m r j + (w:ℝ) = (r:ℝ)/(q*m)+(k:ℝ)/q := by
    unfold centre
    push_cast
    field_simp
    linear_combination (m:ℝ)*heR
  rw [← heq] at hk
  have hx : θ-(w:ℝ) ∈ Icc (centre q m r j-P/B) (centre q m r j+P/B) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hk
    exact ⟨by linarith,by linarith⟩
  have hc : (((w:ℝ):Torus)) = 0 := (AddCircle.coe_eq_zero_iff (p:=1)).mpr ⟨w,by rw [zsmul_one]⟩
  have lift : (((θ-(w:ℝ)):ℝ):Torus) = (θ:Torus) := by
    rw [AddCircle.coe_sub,hc,sub_zero]
  exact mem_iUnion.mpr ⟨((m,r),j),mem_iUnion.mpr ⟨mem_product.mpr
    ⟨(mem_rationalGroups hP).mpr ⟨hm,hmp,hr,hcop⟩,Finset.mem_range.mpr hjq⟩,
      ⟨_,hx,lift⟩⟩⟩




theorem determinant_arc_split (q : ℕ) (B P : ℝ) (hD : 0 ≤ P/B) (hwidth : 2*(P/B) < 1)
    (hsep : ∀ i ∈ (rationalGroups P ×ˢ Finset.range q), ∀ j ∈ (rationalGroups P ×ˢ Finset.range q),
      i ≠ j → ∀ w : ℤ,
        2*(P/B) < |centre q i.1.1 i.1.2 i.2 - centre q j.1.1 j.1.2 j.2 - (w:ℝ)|)
    (t b a : ℤ) :
    (if t=b-a then (1:ℂ) else 0) =
      (∑ p ∈ rationalGroups P, realGroup q p.1 p.2 (P/B) (t-b+a)) +
      arc (majorPart q B P)ᶜ t b a := by
  let G := rationalGroups P ×ˢ Finset.range q
  let S := fun p : (ℕ×ℕ)×ℕ => circleClosedArc
    (centre q p.1.1 p.1.2 p.2-P/B) (centre q p.1.1 p.1.2 p.2+P/B)
  have hs (i) (hi : i ∈ G) : MeasurableSet (S i) := circleClosedArc_measurable (by linarith)
  have hd : Set.Pairwise (↑G) (fun i j => Disjoint (S i) (S j)) := by
    intro i hi j hj hne
    refine Set.disjoint_left.mpr ?_
    intro θ hθ hθ'
    obtain ⟨x,hx,hxθ⟩ := hθ
    obtain ⟨y,hy,hyθ⟩ := hθ'
    have hc : (((x-y):ℝ):Torus) = 0 := by rw [AddCircle.coe_sub,hxθ,hyθ,sub_self]
    obtain ⟨w,hw⟩ := (AddCircle.coe_eq_zero_iff (p:=1)).mp hc
    rw [zsmul_one] at hw
    have hn := hsep i hi j hj hne w
    change x ∈ Set.Icc _ _ at hx
    change y ∈ Set.Icc _ _ at hy
    have hh : |centre q i.1.1 i.1.2 i.2-centre q j.1.1 j.1.2 j.2-(w:ℝ)| ≤ 2*(P/B) :=
      abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
    exact (not_le_of_gt hn) hh
  have hmass : Integrable (fourier (T:=1) (t-b+a)) μT :=
    (fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he :
      arc (majorPart q B P) t b a = ∑ p ∈ rationalGroups P, realGroup q p.1 p.2 (P/B) (t-b+a) := by
    unfold arc
    change (∫ θ in ⋃ i ∈ G, S i, fourier (t-b+a) θ ∂μT) = _
    rw [integral_biUnion_finset G hs hd (fun _ _ => hmass.integrableOn),sum_product]
    apply sum_congr rfl
    intro i hi
    unfold realGroup
    apply sum_congr rfl
    intro j hj
    exact closedArc_integral (by linarith) (by linarith) _
  rw [← he]
  unfold arc
  rw [setIntegral_compl (majorPart_measurable q B P hwidth) hmass,ortho]
  have hiff : t-b+a=0 ↔ t=b-a := by omega
  simp only [hiff]
  abel


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real
open scoped BigOperators Classical

private theorem reduced_unique {m n r s : ℕ} (hm : 0 < m) (hn : 0<n)
    (hr : r.Coprime m) (hs : s.Coprime n) (h : (r:ℝ)/m = (s:ℝ)/n) : m=n ∧ r=s := by
  have hx : r*n=s*m := by
    have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    exact_mod_cast (div_eq_div_iff hmR.ne' hnR.ne').mp h
  have h1 : m ∣ n := hr.symm.dvd_of_dvd_mul_left (hx.symm ▸ dvd_mul_left m s)
  have h2 : n ∣ m := hs.symm.dvd_of_dvd_mul_left (hx ▸ dvd_mul_left n r)
  have he := Nat.dvd_antisymm h1 h2
  exact ⟨he,Nat.mul_right_cancel (he.symm ▸ hn) (he.symm ▸ hx)⟩

theorem rationalGroups_distinct {P : ℝ} (hP : 0≤P)
    {i j : ℕ×ℕ} (hi : i ∈ rationalGroups P) (hj : j ∈ rationalGroups P) (hne : i≠j) :
    (i.2:ℝ)/i.1 ≠ (j.2:ℝ)/j.1 := by
  intro H
  obtain ⟨hm,_,_,hc⟩ := (mem_rationalGroups hP).mp hi
  obtain ⟨hn,_,_,hc'⟩ := (mem_rationalGroups hP).mp hj
  obtain ⟨h1,h2⟩ := reduced_unique hm hn hc hc' H
  exact hne (Prod.ext h1 h2)

theorem arc_centres_separated {q : ℕ} (hq : 0<q) {P D : ℝ} (hP : 1≤P)
    (hgap : 2*D < 1/((q:ℝ)*P^2))
    (i j : (ℕ×ℕ)×ℕ)
    (hi : i ∈ rationalGroups P ×ˢ range q) (hj : j ∈ rationalGroups P ×ˢ range q)
    (hne : i≠j) (w : ℤ) :
    2*D < |centre q i.1.1 i.1.2 i.2-centre q j.1.1 j.1.2 j.2-(w:ℝ)| := by
  obtain ⟨hg,hi'⟩ := mem_product.mp hi
  obtain ⟨hg',hj'⟩ := mem_product.mp hj
  obtain ⟨hm,hmb,hr,hc⟩ := (mem_rationalGroups (by linarith : 0≤P)).mp hg
  obtain ⟨hn,hnb,hs,hc'⟩ := (mem_rationalGroups (by linarith : 0≤P)).mp hg'
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  by_cases hKey : i.1=j.1
  · have ht : i.2 ≠ j.2 := fun ht => hne (Prod.ext hKey ht)
    have hqZ : 0 < (q:ℤ) := by exact_mod_cast hq
    have hdZ : (i.2:ℤ)-(j.2:ℤ)-w*q ≠ 0 := by
      intro h
      have hiq : (i.2:ℤ) < (q:ℤ) := by exact_mod_cast mem_range.mp hi'
      have hjq : (j.2:ℤ) < (q:ℤ) := by exact_mod_cast mem_range.mp hj'
      have he : (i.2:ℤ) = (j.2:ℤ)+w*q := by linarith
      have hh := congrArg (fun n : ℤ => n % (q:ℤ)) he
      rw [Int.add_emod,Int.mul_emod_left,add_zero,Int.emod_emod,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) hiq,Int.emod_eq_of_lt (Int.natCast_nonneg _) hjq] at hh
      exact ht (by exact_mod_cast hh)
    have H : 1 ≤ |(i.2:ℤ)-(j.2:ℤ)-w*q| := Int.one_le_abs hdZ
    have HC : (1:ℝ) ≤ |(i.2:ℝ)-(j.2:ℝ)-(w:ℝ)*q| := by exact_mod_cast H
    have HH : centre q i.1.1 i.1.2 i.2-centre q j.1.1 j.1.2 j.2-(w:ℝ) =
        ((i.2:ℝ)-(j.2:ℝ)-(w:ℝ)*q)/q := by
      unfold centre
      rw [hKey]
      push_cast
      field_simp
      ring
    rw [HH,abs_div,abs_of_pos hqR]
    exact hgap.trans_le ((one_div_le_one_div_of_le hqR
      (le_mul_of_one_le_right hqR.le (one_le_pow₀ hP))).trans (div_le_div_of_nonneg_right HC hqR.le))
  · have hb : (q:ℝ)*i.1.1*j.1.1 ≤ (q:ℝ)*P^2 := by
      rw [mul_assoc,pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hmb hnb (Nat.cast_nonneg _) (by linarith)) hqR.le
    exact hgap.trans_le ((one_div_le_one_div_of_le (by positivity) hb).trans
      (group_center_sep hq hm hn hr hs (rationalGroups_distinct (by linarith) hg hg' hKey) _ _ _))

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real MeasureTheory SmoothPred.L5Kernel
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section

variable {X : Type*} [Fintype X]

def literalDetKernel (base : X → X → ℂ) (t : X → X → ℤ) (b : X → ℤ) :
    Matrix X X ℂ :=
  fun i j => base i j * (if t i j = b i - b j then 1 else 0)

def exactMajorGroup (q : ℕ) (B P : ℝ) (base : X → X → ℂ)
    (t : X → X → ℤ) (b : X → ℤ) (mr : ℕ×ℕ) : Matrix X X ℂ :=
  fun i j => base i j * realGroup q mr.1 mr.2 (P/B) (t i j-b i+b j)

def exactMinor (q : ℕ) (B P : ℝ) (base : X → X → ℂ)
    (t : X → X → ℤ) (b : X → ℤ) : Matrix X X ℂ :=
  fun i j => base i j * arc (majorPart q B P)ᶜ (t i j) (b i) (b j)

theorem literal_kernel_split (q : ℕ) (hq : 0<q) (B P : ℝ) (hB : 0<B) (hP : 1≤P)
    (hgap : 2*(P/B) < 1/((q:ℝ)*P^2))
    (base : X → X → ℂ) (t : X → X → ℤ) (b : X → ℤ) :
    literalDetKernel base t b = (∑ mr ∈ rationalGroups P, exactMajorGroup q B P base t b mr) +
      exactMinor q B P base t b := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hden : (1:ℝ) ≤ (q:ℝ)*P^2 :=
    hqR.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP))
  have hwidth : 2*(P/B)<1 := hgap.trans_le
    (by simpa using one_div_le_one_div_of_le (zero_lt_one : (0:ℝ)<1) hden)
  ext i j
  simp only [literalDetKernel, exactMinor, exactMajorGroup, Matrix.add_apply, Matrix.sum_apply,
    ← mul_sum, ← mul_add]
  congr 1
  exact determinant_arc_split q B P (by positivity) hwidth
    (fun i hi j hj hne => arc_centres_separated hq hP hgap i j hi hj hne) (t i j) (b i) (b j)

theorem literal_kernel_norm (q : ℕ) (hq : 0<q) (B P : ℝ) (hB : 0<B) (hP : 1≤P)
    (hgap : 2*(P/B) < 1/((q:ℝ)*P^2))
    (base : X → X → ℂ) (t : X → X → ℤ) (b : X → ℤ)
    (a e : ℝ) (hmajor : ‖∑ mr ∈ rationalGroups P, exactMajorGroup q B P base t b mr‖ ≤ a)
    (hminor : ‖exactMinor q B P base t b‖ ≤ e) :
    ‖literalDetKernel base t b‖ ≤ a+e := by
  rw [literal_kernel_split q hq B P hB hP hgap]
  exact (norm_add_le _ _).trans (add_le_add hmajor hminor)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real Filter
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section

theorem actual_arc_gap {B q : ℝ} (hb : 81 ≤ B) (hq : 1 ≤ q)
    (hqp : q ≤ B^(1/300:ℝ)) :
    let P := B^(1/300:ℝ)
    2*(P/B+P/B) < 1/(q*P^2) := by
  let P := B^(1/300:ℝ)
  have hb0 : 0 < B := by linarith
  have hb1 : 1 ≤ B := by linarith
  have hq0 : 0 < q := by linarith
  have hp : 0 < P := by unfold P; positivity
  have hs : P^4 ≤ sqrt B := by
    unfold P
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le,Real.sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le hb1
    norm_num
  have h4 : 4 < sqrt B :=
    (lt_sqrt (by norm_num : (0:ℝ)≤4)).mpr (by linarith)
  change 2*(P/B+P/B) < 1/(q*P^2)
  rw [←add_div,←mul_div_assoc,div_lt_div_iff₀ hb0 (by positivity),one_mul]
  calc
    _ ≤ 2*(P+P)*(P*P^2) := by gcongr
    _ = 4*P^4 := by ring
    _ ≤ 4*sqrt B := by gcongr
    _ < sqrt B*sqrt B := mul_lt_mul_of_pos_right h4 (by positivity)
    _ = B := Real.mul_self_sqrt hb0.le

set_option maxHeartbeats 1000000 in
theorem literal_numerical_sum {X : Type*} [Fintype X] (q : ℕ) (hq : 0<q)
    (B : ℝ) (hb : 81 ≤ B) (hqp : (q:ℝ) ≤ B^(1/300:ℝ))
    (base : X → X → ℂ) (t : X → X → ℤ) (b : X → ℤ)
    {N R K J L G V τ ε M : ℝ}
    (hN : B^10 ≤ N)
    (hr : 0 ≤ R) (hk : 0 ≤ K) (hkb : K ≤ B) (hj : 0 ≤ J) (hjb : J ≤ B^2)
    (hl : 0 ≤ L) (hlb : L ≤ B^3) (hg : 0 ≤ G) (hgb : G ≤ B)
    (hv : 0 ≤ V) (hvb : V ≤ B^15) (ht : 0 ≤ τ) (htb : τ ≤ 2*R/B^24)
    (hmajor : ‖∑ mr ∈ rationalGroups (B^(1/300:ℝ)),
       exactMajorGroup q B (B^(1/300:ℝ)) base t b mr‖ ≤
       ε + (1+G)*((K*((q:ℝ)*(2+2*Real.pi*J)/N))*L+V*τ))
    (hminor : ‖exactMinor q B (B^(1/300:ℝ)) base t b‖ ≤ M*B^(-(1/600:ℝ))) :
    ‖literalDetKernel base t b‖ ≤ ε + (2*(2+2*Real.pi+2*R)+M)*B^(-(1/600:ℝ)) := by
  have hb1 : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hp : 1 ≤ B^(1/300:ℝ) := one_le_rpow hb1 (by norm_num)
  have hpB : B^(1/300:ℝ) ≤ B := by
    simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1/300:ℝ) ≤ 1)
  have hg' := actual_arc_gap hb (by exact_mod_cast hq : (1:ℝ) ≤ q) hqp
  dsimp only at hg'
  have hg'' := lt_of_le_of_lt (show 2*(B^(1/300:ℝ)/B) ≤
    2*(B^(1/300:ℝ)/B+B^(1/300:ℝ)/B) by linarith [div_nonneg (zero_le_one.trans hp) hb0.le]) hg'
  have he := combined_errors hb1 (Nat.cast_nonneg q) (hqp.trans hpB) hN
    (by positivity : 0 ≤ 2*R) hk hkb hj hjb hl hlb hg hgb hv hvb ht htb
  apply (literal_kernel_norm q hq B _ hb0 hp hg'' base t b _ _
    (hmajor.trans (add_le_add le_rfl he)) hminor).trans
  rw [add_mul,←add_assoc]
  apply add_le_add_left
  apply add_le_add_right
  rw [div_eq_mul_inv,←one_div,one_div,←Real.rpow_natCast,←Real.rpow_neg hb0.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hb1 (by norm_num))
    (by positivity)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Real Finset
open scoped Classical

theorem actual_group_parameters {B : ℝ} {q : ℕ} (hb : 81 ≤ B) (hq : 0<q)
    (hqp : (q:ℝ) ≤ B^(1/300:ℝ)) :
    let P := B^(1/300:ℝ)
    (Fintype.card ↥(rationalGroups P):ℝ) ≤ B ∧ 2*q*(P/B)<1 ∧
    ∀ i j : ↥(rationalGroups P), 2*(P/B+P/B) < 1/((q:ℝ)*i.val.1*j.val.1) := by
  let P := B^(1/300:ℝ)
  have hb1 : 1 ≤ B := by linarith
  have hb0 := zero_lt_one.trans_le hb1
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 1 ≤ P := one_le_rpow hb1 (by norm_num)
  have hp0 := zero_lt_one.trans_le hp
  have hgap := actual_arc_gap hb hq1 hqp
  change 2*(P/B+P/B) < 1/((q:ℝ)*P^2) at hgap
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.card_coe]
    have hc : (rationalGroups P).card ≤ ⌊P⌋₊*⌊P⌋₊ := by
      unfold rationalGroups
      apply (card_filter_le _ _).trans
      rw [Finset.card_product,Finset.card_range,Nat.card_Icc]
      simp
    calc
      _ ≤ (⌊P⌋₊:ℝ)*⌊P⌋₊ := by exact_mod_cast hc
      _ ≤ P*P := mul_le_mul (Nat.floor_le hp0.le) (Nat.floor_le hp0.le)
        (by positivity) hp0.le
      _ ≤ B := by
        unfold P
        rw [←rpow_add hb0]
        simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1/300:ℝ)+1/300 ≤ 1)
  · have hq0 := zero_lt_one.trans_le hq1
    have hh := hgap.trans_le (one_div_le_one_div_of_le hq0
      (le_mul_of_one_le_right hq0.le (show 1 ≤ P^2 from one_le_pow₀ hp)))
    have hh' : 2*(P/B) < 1/(q:ℝ) := by linarith [div_nonneg hp0.le hb0.le]
    change 2*(q:ℝ)*(P/B)<1
    rw [mul_right_comm]
    exact (lt_div_iff₀ hq0).mp hh'
  · intro i j
    obtain ⟨hi,hi',_⟩ := (mem_rationalGroups hp0.le).mp i.property
    obtain ⟨hj,hj',_⟩ := (mem_rationalGroups hp0.le).mp j.property
    apply hgap.trans_le
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two,←mul_assoc]
    gcongr

end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real SmoothPred.M6Elimination SmoothPred.M2GateFibre
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q : ℕ} [NeZero N] [NeZero q]

def baseCycle (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (x y : V×ZMod N) : ℂ :=
    W x.1 y.1 x.2 y.2 * cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)

set_option maxHeartbeats 1800000 in
theorem actual_total {B : ℝ} (hb : 81 ≤ B) (hqp : (q:ℝ) ≤ B^(1/300:ℝ))
    {d : ℕ} (hN : N=q*d) (hn : B^10 ≤ (N:ℝ))
    (T : ℕ) (hcut : (T:ℝ)/(N:ℝ)≤ B^(1/300:ℝ)/B)
    (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (L R : Finset (V×ZMod N)) (K J ε τ C M : ℝ)
    (hK : 0≤K) (hJ : 0≤J) (hε : 0≤ε) (hτ : 0≤τ)
    (hC : 0≤C) (hkb : K ≤ B) (hjb : J ≤ B^2) (htb : τ ≤ 2*C/B^24)
    (hlb : sqrt ((L.card:ℝ)*(R.card:ℝ)) ≤ B^3)
    (hvb : (Fintype.card (V×ZMod N):ℝ) ≤ B^15)
    (hw : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2‖≤K)
    (hz : ∀ x y, x∉L ∨ y∉R → W x.1 y.1 x.2 y.2=0)
    (hJact : ∀ x∈L, ∀ y∈R,
      |((cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs:ℤ):ℝ)|≤J)
    (hτact : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2-cutBoth T (W x.1 y.1) x.2 y.2‖≤τ)
    (hPhysical : ∀ i ∈ rationalGroups (B^(1/300:ℝ)),
      ‖majorGroupMatrix geo c u v W i.1 i.2 (B^(1/300:ℝ)/B)‖≤ε)
    (hMinor : ‖exactMinor q B (B^(1/300:ℝ)) (baseCycle geo c u v W)
      (fun x y => cycleDet geo x.1 y.1) (fun x => x.2.valMinAbs)‖ ≤ M*B^(-(1/600:ℝ))) :
    ‖literalDetKernel (baseCycle geo c u v W)
      (fun x y => cycleDet geo x.1 y.1) (fun x => x.2.valMinAbs)‖ ≤
        ε+(2*(2+2*Real.pi+2*C)+M)*B^(-(1/600:ℝ)) := by
  let P := B^(1/300:ℝ)
  have hb0 : 0 < B := by linarith
  have hp : 0 ≤ P := by unfold P; positivity
  have hq := NeZero.pos q
  obtain ⟨hcard,hsep,hgap⟩ := actual_group_parameters hb hq hqp
  let I := ↥(rationalGroups P)
  have hg (i : I) := (mem_rationalGroups hp).mp i.property
  have hmain := exact_major_groups_norm hN (fun i : I => i.val.1) (fun i : I => i.val.2)
    (fun i => (hg i).1) (fun i => (hg i).2.2.1)
    (fun i j hij => rationalGroups_distinct hp i.property j.property
      (fun he => hij (Subtype.ext he)))
    (div_nonneg hp hb0.le) hsep (fun i j _ => hgap i j) T hcut
    geo c u v W L R K J ε τ hK hJ hε hτ hw hz hJact hτact (fun i => hPhysical _ i.property)
  apply literal_numerical_sum q hq B hb hqp _ _ _ hn hC hK hkb hJ hjb
    (sqrt_nonneg _) hlb (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) hvb hτ htb _ hMinor
  rw [← Finset.sum_coe_sort]
  exact hmain

end
end SmoothPred.M3

end


section
open Finset Real
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.M3 SmoothPred.M1WindowBound SmoothPred.M1Operator
open SmoothPred.M2PhysicalBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

theorem matrix_to_restriction {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℂ) (f : J → I) (hf : Function.Injective f) (K : J → J → ℂ)
    (he : ∀ i j, K i j = A (f i) (f j)) (δ : ℝ) (ha : ‖A‖ ≤ δ) (x : J → ℂ) :
    energy univ (applyKernel univ K x) ≤ δ^2 * energy univ x := by
  rw [energy_image_rect univ univ f f hf.injOn hf.injOn A K (fun i _ j _ => he i j) x,
    ←energy_image_input univ f hf.injOn x]
  let U := univ.image f
  let y := onImage univ f x
  let z := fun i => if i ∈ U then y i else 0
  have hm := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm
    (WithLp.toLp 2 z : EuclideanSpace ℂ I)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq] at hm
  change sqrt (energy univ (applyKernel univ A z)) ≤ ‖A‖ * sqrt (energy univ z) at hm
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm.trans
    (mul_le_mul_of_nonneg_right ha (sqrt_nonneg _))) 2
  have hnn (v : I → ℂ) : 0 ≤ energy univ v := sum_nonneg fun _ _ => sq_nonneg _
  rw [sq_sqrt (hnn _),mul_pow,sq_sqrt (hnn _)] at hh
  have hz : energy univ z = energy U y := by
    unfold energy z
    rw [←sum_subset (subset_univ U) (f:=fun i => ‖if i ∈ U then y i else 0‖^2)
      (fun i _ hi => by simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  have hg : applyKernel univ A z = applyKernel U A y := by
    funext i
    unfold applyKernel z
    rw [←sum_subset (subset_univ U) (f:=fun j => A i j * (if j ∈ U then y j else 0))
      (fun j _ hj => by simp [hj])]
    exact sum_congr rfl fun j hj => by simp [hj]
  rw [hz,hg] at hh
  apply le_trans _ hh
  exact sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)

variable {K d D W q N : ℕ} [NeZero q] [NeZero N] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.cycleMatrix (N : ℕ) [NeZero N] (τ : ℝ) (a : ℤ)
    (γ : DetOneRows (ZMod q)) (w : X → X → ℂ) :
    Matrix (↥C.geoFin × ZMod N) (↥C.geoFin × ZMod N) ℂ :=
  literalDetKernel (baseCycle Subtype.val (a:ZMod q) (scaledRootColumn γ D C.C₁)
    (scaledRootColumn γ D C.C₂) (C.liftedWindow τ w))
    (fun x y => cycleDet Subtype.val x.1 y.1) (fun x => x.2.valMinAbs)

theorem ChartEnvelope.principal_of_cycle {d' : ℕ} (hN : N=q*d') (hn : (4:ℝ)*m.B≤N)
    (hd : m.disjoint) (β U V s t : ℝ) (a : ℤ) (γ : DetOneRows (ZMod q)) (w : X→X→ℂ)
    (hw : ∀ i j, w (C.windowPoint i) (C.windowPoint j)=1)
    (δ : ℝ) (ha : ‖C.cycleMatrix N (β*(U*s)*(V*t)/((D:ℝ)*m.B)) a γ w‖ ≤ δ)
    (x : ↥(S∪T) → ℂ) :
    energy univ (applyKernel univ (C.principalKernel β U V s t a γ) x) ≤
      δ^2 * energy univ x := by
  refine matrix_to_restriction _ _ (C.toCycle_injective hn hd) _ ?_ δ ha x
  intro i j
  rw [C.principal_physical_window β U V s t a γ w i j (hw i j)]
  unfold ChartEnvelope.cycleMatrix literalDetKernel baseCycle ChartEnvelope.liftedWindow
  rw [cycleRes_eq hN]
  have hh : (cycleDet Subtype.val (C.toCycle N i).1 (C.toCycle N j).1 =
      (C.toCycle N i).2.valMinAbs - (C.toCycle N j).2.valMinAbs) ↔
      markGap (C.sample i) (C.sample j) = 0 := by
    rw [← C.cyclePos_toCycle hn i,← C.cyclePos_toCycle hn j,cycleMarkGap]
    omega
  simp only [hh,cycleWeight,C.cyclePos_toCycle hn,mul_ite,mul_one,mul_zero]

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3.Taylor
open Finset Real SmoothPred.D5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {I J : Type*} {S : Finset I} {T : Finset J} {K : I → J → ℂ} {A : ℝ}

def Sep (S : Finset I) (T : Finset J) (K : I → J → ℂ) (A : ℝ) :=
  ∀ (f : I → ℂ) (g : J → ℂ), (∀ i ∈ S, ‖f i‖ ≤ 1) → (∀ j ∈ T, ‖g j‖ ≤ 1) →
    ‖∑ i ∈ S, ∑ j ∈ T, K i j * f i * g j‖ ≤ A

theorem Sep.mono (h : Sep S T K A) {B : ℝ} (hb : A ≤ B) : Sep S T K B :=
  fun _ _ hf hg => (h _ _ hf hg).trans hb

theorem Sep.congr (h : Sep S T K A) {L : I → J → ℂ}
    (he : ∀ i ∈ S, ∀ j ∈ T, K i j = L i j) : Sep S T L A := by
  intro f g hf hg
  refine le_trans (le_of_eq ?_) (h f g hf hg)
  exact congrArg norm (sum_congr rfl fun i hi =>
    sum_congr rfl fun j hj => by rw [he i hi j hj])

theorem Sep.diag (h : Sep S T K A) (a : I → ℂ) (b : J → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ j ∈ T, ‖b j‖ ≤ 1) :
    Sep S T (fun i j => K i j * a i * b j) A := by
  intro f g hf hg
  have hh := h (fun i => a i*f i) (fun j => b j*g j)
    (fun i hi => by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hf i hi)).trans (ha i hi))
    (fun j hj => by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hg j hj)).trans (hb j hj))
  refine le_trans (le_of_eq ?_) hh
  exact congrArg norm (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem Sep.bound (h : Sep S T K A) : ‖∑ i ∈ S, ∑ j ∈ T, K i j‖ ≤ A := by
  simpa using h (fun _ => 1) (fun _ => 1) (by simp) (by simp)

set_option maxHeartbeats 650000 in
theorem Sep.exp_mul (h : Sep S T K A) (c : ℂ) (a : I → ℂ) (b : J → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ j ∈ T, ‖b j‖ ≤ 1) :
    Sep S T (fun i j => K i j * Complex.exp (c*a i*b j)) (Real.exp ‖c‖ * A) := by
  intro f g hf hg
  have h0 := h.diag f g hf hg
  let W (i : I) (j : J) (n : ℕ) :=
    K i j * f i * g j * ((c*a i*b j)^n/(n.factorial:ℂ))
  have h1 (i : I) (j : J) :
      HasSum (W i j) (K i j * Complex.exp (c*a i*b j) * f i * g j) := by
    rw [Complex.exp_eq_exp_ℂ,show K i j * NormedSpace.exp (c*a i*b j) * f i * g j =
      K i j*f i*g j * NormedSpace.exp (c*a i*b j) by ring]
    exact (NormedSpace.expSeries_div_hasSum_exp (c*a i*b j)).mul_left (K i j*f i*g j)
  have h2 := hasSum_sum (s:=S) fun i _ => hasSum_sum (s:=T) fun j _ => h1 i j
  rw [Real.exp_eq_exp_ℝ]
  refine h2.norm_le_of_bounded ((NormedSpace.expSeries_div_hasSum_exp ‖c‖).mul_right A) ?_
  intro n
  have h3 := h0 (fun i => a i ^ n) (fun j => b j ^ n)
    (fun i hi => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i hi))
    (fun j hj => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb j hj))
  have h4 : (∑ i ∈ S, ∑ j ∈ T, W i j n) =
      (c^n/(n.factorial:ℂ)) * (∑ i ∈ S, ∑ j ∈ T, K i j * f i * g j * a i^n * b j^n) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold W
    rw [mul_pow,mul_pow]
    ring
  rw [h4,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem Sep.e_small (h : Sep S T K A) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i ∈ S, |u i| ≤ 1) (hv : ∀ j ∈ T, |v j| ≤ 16) :
    Sep S T (fun i j => K i j * e (u i * v j)) (Real.exp (32*π) * A) := by
  let c := Complex.I * ((32*π:ℝ):ℂ)
  have hc : ‖c‖ = 32*π := by
    unfold c; rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hh := h.exp_mul c (fun i => u i) (fun j => (v j/16:ℝ))
    (fun i hi => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu i hi)
    (fun j hj => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
      exact (div_le_one (by norm_num)).mpr (hv j hj))
  rw [hc] at hh
  refine hh.congr ?_
  intro i hi j hj
  unfold e c
  push_cast
  congr 2
  ring


end
end SmoothPred.M3.Taylor

end


section
namespace SmoothPred.M3.Taylor
open Finset Real SmoothPred.D5
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {I J : Type*} {S : Finset I} {T : Finset J} {K : I → J → ℂ} {A : ℝ}

theorem Sep.nonneg (h : Sep S T K A) : 0 ≤ A := (norm_nonneg _).trans h.bound

theorem add_sep {ι : Type*} (F : Finset ι) (w : ι → I → J → ℂ)
    (hw : ∀ k ∈ F, Sep S T (w k) A) :
    Sep S T (fun i j => ∑ k ∈ F, w k i j) ((F.card:ℝ)*A) := by
  intro f g hf hg
  simp only [sum_mul]
  have hg' : (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ F, w k i j * f i * g j) =
      ∑ k ∈ F, ∑ i ∈ S, ∑ j ∈ T, w k i j * f i * g j := by
    rw [sum_comm (s:=F)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hg']
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun k hk => hw k hk f g hf hg)).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))

set_option maxHeartbeats 500000 in
theorem Sep.one_phase (h : Sep S T K A) (τ : ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i ∈ S, |u i| ≤ 16) (hv : ∀ j ∈ T, |v j| ≤ 16) :
    Sep S T (fun i j => K i j * e (τ*u i*v j))
      (A*(32*Real.exp (32*π))*(1+|τ|)) := by
  let t := 16*|τ|
  let p (i : I) := τ*u i + t
  let k (i : I) := ⌊p i⌋₊
  let F := range (⌊32*|τ|⌋₊ + 1)
  let r (i : I) := p i - k i
  have hp i (hi : i ∈ S) : 0 ≤ p i ∧ p i ≤ 32*|τ| := by
    have h1 : |τ*u i| ≤ |τ| * 16 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu i hi) (abs_nonneg _)
    obtain ⟨h1,h2⟩ := abs_le.mp h1
    dsimp [p,t]
    constructor <;> linarith
  have hk i (hi : i ∈ S) : k i ∈ F :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hp i hi).2))
  have hr i (hi : i ∈ S) : |r i| ≤ 1 := by
    have h1 := Nat.floor_le (hp i hi).1
    have h2 := Nat.lt_floor_add_one (p i)
    unfold r k
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h0 := h.e_small r v hr hv
  let w (l : ℕ) (i : I) (j : J) :=
    K i j * e (r i*v j) * (if k i = l then 1 else 0) * e (((l:ℝ)-t)*v j)
  have hw l (_ : l ∈ F) : Sep S T (w l) (Real.exp (32*π)*A) := by
    refine h0.diag (fun i => if k i = l then 1 else 0) (fun j => e (((l:ℝ)-t)*v j)) ?_ ?_
    · intro i hi; split <;> simp
    · intro j hj; exact (e_norm _).le
  have hh := add_sep F w hw
  have heq : Sep S T (fun i j => K i j*e (τ*u i*v j)) ((F.card:ℝ)*(Real.exp (32*π)*A)) := by
    refine hh.congr ?_
    intro i hi j hj
    rw [sum_eq_single_of_mem (k i) (hk i hi)]
    · unfold w
      rw [ite_eq_left rfl,mul_one,mul_assoc,← e_add]
      congr 2
      dsimp [r,p]
      ring
    · intro l _ hne
      simp [w,Ne.symm hne]
  apply heq.mono
  have ha := h.nonneg
  have hcard : (F.card:ℝ) ≤ 32*(1+|τ|) := by
    simp only [F,card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show (0:ℝ) ≤ 32*|τ| by positivity)]
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Real.exp (32*π)*A)).trans_eq (by ring)

theorem Sep.physical (h : Sep S T K A) (τ : ℝ) (u : I → ℝ) (v : J → ℝ)
    (y : I → ℝ) (z : J → ℝ)
    (hu : ∀ i ∈ S, |u i| ≤ 16) (hv : ∀ j ∈ T, |v j| ≤ 16)
    (hy : ∀ i ∈ S, 1 ≤ y i) (hz : ∀ j ∈ T, 1 ≤ z j) :
    Sep S T (fun i j => K i j * e (τ*u i*v j*((y i)⁻¹-(z j)⁻¹)))
      (A*(32*Real.exp (32*π))^2*(1+|τ|)^2) := by
  have hy' i (hi : i ∈ S) : |u i*(y i)⁻¹| ≤ 16 := by
    rw [abs_mul,abs_inv,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (hy i hi))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (hy i hi))).trans (hu i hi)
  have hz' j (hj : j ∈ T) : |v j*(z j)⁻¹| ≤ 16 := by
    rw [abs_mul,abs_inv,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (hz j hj))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (hz j hj))).trans (hv j hj)
  have h0 := h.one_phase τ (fun i => u i*(y i)⁻¹) v hy' hv
  have h1 := h0.one_phase (-τ) u (fun j => v j*(z j)⁻¹) hu hz'
  rw [abs_neg] at h1
  refine (h1.mono (le_of_eq (by ring))).congr ?_
  intro i hi j hj
  rw [mul_assoc,← e_add]
  congr 2
  ring


end
end SmoothPred.M3.Taylor

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory AddCircle L5Kernel SmoothPred.C4Cyclic
open scoped BigOperators ComplexConjugate Classical
noncomputable section




set_option maxHeartbeats 1500000 in
theorem minor_unweighted {S : Set Torus} (hS : MeasurableSet S)
    {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hminor : ∀ θ : ℝ, (θ:Torus)∈S → ¬OnMajor q B P θ)
    (a b : ℤ) (A C : ℕ) (J K : Finset ℤ) (f g : (ℤ × ℤ) → ℤ → ℂ) :
    let H := ibox a A ×ˢ ibox b C
    let D := P/2
    ‖pairing S H H det (fun _ _ => 1) J K f g‖ ≤ rectBudget D ⌈B/D⌉₊ A C/2 *
      ((∑ i ∈ H, ∑ v ∈ J, ‖f i v‖^2)+(∑ j ∈ H, ∑ v ∈ K, ‖g j v‖^2)) := by
  dsimp only
  let D := P/2
  have hD : 1≤D := by dsimp [D]; linarith
  have hD0 : 0<D := by linarith
  have hQ : 0<⌈B/D⌉₊ := by exact_mod_cast (div_pos hB hD0).trans_le (Nat.le_ceil _)
  have hR : 0 ≤ rectBudget D ⌈B/D⌉₊ A C := rectBudget_nonneg hD0 hQ
  apply fibre_transfer hS _ _ det _ J K f g (by positivity)
  intro θ hθ u v
  obtain ⟨θ',rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hfar : outsideMajor θ' B D :=
    outside_of_no_group hq (by linarith : 0<P) (hminor θ' hθ)
  refine fibre_gram _ _ det _ _ u v hR ?_
  intro i _
  exact shifted_determinant_gram_actual hB hD hfar (by
    rw [sub_self,abs_zero]; positivity) a b A C i

set_option maxHeartbeats 1500000 in
private theorem row_scale_energy (H : Finset (ℤ × ℤ)) (J : Finset ℤ) (f u : (ℤ × ℤ) → ℤ → ℂ)
    (hu : ∀ i ∈ H, ∀ b ∈ J, ‖u i b‖≤1) :
    (∑ i ∈ H, ∑ b ∈ J, ‖f i b*u i b‖^2) ≤ ∑ i ∈ H, ∑ b ∈ J, ‖f i b‖^2 := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro b hb
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hu i hi b hb)) 2




set_option maxHeartbeats 1500000 in
theorem minor_separated {S : Set Torus} (hS : MeasurableSet S)
    {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hminor : ∀ θ : ℝ, (θ:Torus)∈S → ¬OnMajor q B P θ)
    (a b : ℤ) (A C : ℕ) (J K : Finset ℤ) (f g : (ℤ × ℤ) → ℤ → ℂ)
    {E : Type*} (F : Finset E) (w : E → ℂ) (u v : E → (ℤ × ℤ) → ℤ → ℂ)
    (hu : ∀ e ∈ F, ∀ i ∈ ibox a A ×ˢ ibox b C, ∀ b ∈ J, ‖u e i b‖≤1)
    (hv : ∀ e ∈ F, ∀ j ∈ ibox a A ×ˢ ibox b C, ∀ a ∈ K, ‖v e j a‖≤1)
    {Λ : ℝ} (hw : (∑ e ∈ F, ‖w e‖)≤Λ) :
    let H := ibox a A ×ˢ ibox b C
    let D := P/2
    ‖∑ i ∈ H, ∑ j ∈ H, ∑ b ∈ J, ∑ a ∈ K, conj (f i b)*g j a*arc S (det i j) b a*
      (∑ e ∈ F, w e*conj (u e i b)*v e j a)‖ ≤
      Λ*(rectBudget D ⌈B/D⌉₊ A C/2)*
      ((∑ i ∈ H, ∑ v ∈ J, ‖f i v‖^2)+(∑ j ∈ H, ∑ v ∈ K, ‖g j v‖^2)) := by
  let H := ibox a A ×ˢ ibox b C
  let D := P/2
  let E₀ := ((∑ i ∈ H, ∑ v ∈ J, ‖f i v‖^2)+(∑ j ∈ H, ∑ v ∈ K, ‖g j v‖^2))
  let T := rectBudget D ⌈B/D⌉₊ A C/2
  have hD0 : 0<D := by dsimp [D]; linarith
  have hQ : 0<⌈B/D⌉₊ := by exact_mod_cast (div_pos hB hD0).trans_le (Nat.le_ceil _)
  have hR : 0≤T := div_nonneg (rectBudget_nonneg hD0 hQ) (by norm_num)
  have heq :
      (∑ i ∈ H, ∑ j ∈ H, ∑ b ∈ J, ∑ a ∈ K, conj (f i b)*g j a*arc S (det i j) b a*
        (∑ e ∈ F, w e*conj (u e i b)*v e j a)) =
      (∑ e ∈ F, w e * pairing S H H det (fun _ _ => 1) J K
        (fun i b => f i b*u e i b) (fun j a => g j a*v e j a)) := by
    simp only [pairing,one_mul,mul_sum,map_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro b _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro e _
    ring
  change ‖_‖≤Λ*T*E₀
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have hterm (e : E) (he : e∈F) :
      ‖pairing S H H det (fun _ _ => 1) J K (fun i b => f i b*u e i b) (fun j a => g j a*v e j a)‖ ≤
        T*E₀ :=
    (minor_unweighted hS hq hB hP hminor a b A C J K _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (row_scale_energy H J f _ (hu e he))
        (row_scale_energy H K g _ (hv e he))) hR)
  refine (sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hterm e he) (norm_nonneg _))).trans ?_
  rw [← sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (by unfold E₀; positivity)



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3.Taylor
open Finset Real SmoothPred.D5 SmoothPred.C4Cyclic SmoothPred.CResidual.C4
open SmoothPred.L5Kernel MeasureTheory
open scoped BigOperators ComplexConjugate Classical
noncomputable section
variable {I J : Type*} {S : Finset I} {T : Finset J} {K : I → J → ℂ} {A : ℝ}



theorem Sep.residue {R : Type*} [Fintype R] (h : Sep S T K A)
    (r : I → R) (ψ : R → J → ℂ) (hψ : ∀ a j, j ∈ T → ‖ψ a j‖ ≤ 1) :
    Sep S T (fun i j => K i j * ψ (r i) j) ((Fintype.card R:ℝ)*A) := by
  let w (a : R) (i : I) (j : J) := K i j * (if r i=a then 1 else 0) * ψ a j
  have hw (a : R) (_ : a ∈ univ) : Sep S T (w a) A := by
    refine h.diag (fun i => if r i=a then 1 else 0) (ψ a) ?_ (hψ a)
    intro i hi
    split <;> simp
  have h0 := add_sep univ w hw
  rw [card_univ] at h0
  refine h0.congr ?_
  intro i hi j hj
  rw [sum_eq_single_of_mem (r i) (mem_univ _)]
  · simp [w]
  · intro a _ hne
    simp [w,Ne.symm hne]

private theorem data_bound (f u : I → ℂ) (hu : ∀ x ∈ S, ‖u x‖ ≤ 1) :
    ∑ i ∈ S, ‖f i*u i‖^2 ≤ ∑ i ∈ S, ‖f i‖^2 := by
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hu i hi)) 2

def cost (B P : ℝ) (A C : ℕ) := rectBudget (P/2) ⌈B/(P/2)⌉₊ A C

set_option maxHeartbeats 900000 in
theorem minor_sep {Ω : Set Torus} (hΩ : MeasurableSet Ω)
    {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hminor : ∀ θ : ℝ, (θ:Torus)∈Ω → ¬OnMajor q B P θ)
    (a c : ℤ) (A C : ℕ) (x : I → Pos) (y : J → Pos) (b : I → ℤ) (z : J → ℤ)
    (hx : ∀ i ∈ S, x i ∈ ibox a A ×ˢ ibox c C)
    (hy : ∀ j ∈ T, y j ∈ ibox a A ×ˢ ibox c C)
    (hi : Set.InjOn (indexed x b) S) (hj : Set.InjOn (indexed y z) T)
    (f : I → ℂ) (g : J → ℂ) :
    Sep S T (fun i j => conj (f i)*g j*arc Ω (det (x i) (y j)) (b i) (z j))
      (cost B P A C/2 * (V5.energy S f + V5.energy T g)) := by
  intro u v hu hv
  let F (i : I) := f i * conj (u i)
  let G (j : J) := g j * v j
  have h0 := minor_unweighted hΩ hq hB hP hminor a c A C (S.image b) (T.image z)
    (fun i j => pad S (indexed x b) F (i,j)) (fun i j => pad T (indexed y z) G (i,j))
  dsimp only at h0
  rw [encode_energy hx hi F,encode_energy hy hj G] at h0
  have h1 := pad_pair (encode_maps (b:=b) hx) hi (encode_maps (b:=z) hy) hj
    F G (fun s t => arc Ω (det s.1 t.1) s.2 t.2)
  simp only [sum_product _ (S.image b), sum_product _ (T.image z)] at h1
  have hD : 0<P/2 := by linarith
  have hQ : 0<⌈B/(P/2)⌉₊ := by exact_mod_cast (div_pos hB hD).trans_le (Nat.le_ceil _)
  have hR : 0 ≤ cost B P A C/2 := div_nonneg (rectBudget_nonneg hD hQ) (by norm_num)
  have hF := data_bound f (fun i => conj (u i)) (S:=S) (fun i hi => by simpa using hu i hi)
  have hG := data_bound g v hv
  refine le_trans (le_of_eq ?_) (h0.trans (mul_le_mul_of_nonneg_left (add_le_add hF hG) hR))
  unfold pairing
  simp only [one_mul]
  apply congrArg norm
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F,G,indexed,map_mul,starRingEnd_apply,star_star]
    ring
  · exact sum_congr rfl fun _ _ => sum_comm


end
end SmoothPred.M3.Taylor

end


section
namespace SmoothPred.M3.Taylor
open Finset Real SmoothPred.D5 SmoothPred.C4Cyclic SmoothPred.CResidual.C4
open SmoothPred.L5Kernel MeasureTheory
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

def minorMatrix (Ω : Set Torus) (B : ℝ) (x : I → Pos) (b : I → ℤ)
    (τ : ℝ) (u y : I → ℝ) (r : I → R) (ψ : R → I → ℂ) : Matrix I I ℂ :=
  fun i j => (B:ℂ)⁻¹ * e (τ*u i*u j*((y i)⁻¹-(y j)⁻¹)) * ψ (r i) j *
    arc Ω (det (x i) (x j)) (b i) (b j)

def sepCost (n : ℕ) (τ : ℝ) := (n:ℝ)*(32*Real.exp (32*π))^2*(1+|τ|)^2

theorem cost_positive {B P : ℝ} (hB : 0<B) (hP : 2≤P) (A C : ℕ) :
    0 < cost B P A C := by
  have hD : 0<P/2 := by linarith
  have hQ : 0<⌈B/(P/2)⌉₊ := by exact_mod_cast (div_pos hB hD).trans_le (Nat.le_ceil _)
  have hq := Real.log_nonneg (by exact_mod_cast hQ : (1:ℝ) ≤ ⌈B/(P/2)⌉₊)
  unfold cost rectBudget
  positivity

set_option maxHeartbeats 1200000 in
theorem matrix_minor {Ω : Set Torus} (hΩ : MeasurableSet Ω)
    {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hminor : ∀ θ : ℝ, (θ:Torus)∈Ω → ¬OnMajor q B P θ)
    (a c : ℤ) (A C : ℕ) (x : I → Pos) (b : I → ℤ)
    (hx : ∀ i, x i ∈ ibox a A ×ˢ ibox c C)
    (hi : Function.Injective (indexed x b))
    (τ : ℝ) (u y : I → ℝ) (hu : ∀ i, |u i| ≤ 16) (hy : ∀ i, 1 ≤ y i)
    (r : I → R) (ψ : R → I → ℂ) (hψ : ∀ a j, ‖ψ a j‖ ≤ 1) :
    ‖minorMatrix Ω B x b τ u y r ψ‖ ≤ sepCost (Fintype.card R) τ * cost B P A C / B := by
  have hpos : 0 < sepCost (Fintype.card R) τ * cost B P A C / B := by
    have := cost_positive hB hP A C
    have := Fintype.card_pos (α:=R)
    unfold sepCost
    positivity
  apply V5.matrix_norm_of_energy _ _ hpos.le
  apply of_pair hpos
  intro f g
  have h0 := minor_sep (S:=univ) (T:=univ) hΩ hq hB hP hminor a c A C x x b b
    (fun i _ => hx i) (fun i _ => hx i) hi.injOn hi.injOn f g
  have h1 := h0.residue r ψ (fun a j _ => hψ a j)
  have h2 := (h1.physical τ u u y y (fun i _ => hu i) (fun i _ => hu i)
    (fun i _ => hy i) (fun i _ => hy i)).bound
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hB.le)
  refine le_trans (le_of_eq ?_) (h3.trans_eq ?_)
  · have hinv : B⁻¹ = ‖(B:ℂ)⁻¹‖ := by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le]
    rw [hinv,← norm_mul]
    apply congrArg norm
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold minorMatrix
    ring
  · unfold sepCost
    ring

theorem matrix_minor_scales {Ω : Set Torus} (hΩ : MeasurableSet Ω)
    {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hminor : ∀ θ : ℝ, (θ:Torus)∈Ω → ¬OnMajor q B P θ)
    (a c : ℤ) (A C : ℕ) (x : I → Pos) (b : I → ℤ)
    (hx : ∀ i, x i ∈ ibox a A ×ˢ ibox c C)
    (hi : Function.Injective (indexed x b))
    (τ : ℝ) (u y : I → ℝ) (hu : ∀ i, |u i| ≤ 16) (hy : ∀ i, 1 ≤ y i)
    (r : I → R) (ψ : R → I → ℂ) (hψ : ∀ a j, ‖ψ a j‖ ≤ 1)
    {G γ : ℝ} (hp : P/2 ≤ B) (hG : 0 ≤ G)
    (hprod : (A:ℝ)*(C:ℝ) ≤ G*B) (hside : (↑(max A C):ℝ) ≤ G*B^(1-γ)) :
    ‖minorMatrix Ω B x b τ u y r ψ‖ ≤ sepCost (Fintype.card R) τ *
      (8*G*B^(-γ)+(4+6*G)/(P/2)) * (1+Real.log (2*B)) := by
  have hcost := rectBudget_box_scales (show 1 ≤ P/2 by linarith) hp hG hprod hside
  refine (matrix_minor hΩ hq hB hP hminor a c A C x b hx hi τ u y hu hy r ψ hψ).trans ?_
  rw [div_le_iff₀ hB]
  have hs : 0 ≤ sepCost (Fintype.card R) τ := by unfold sepCost; positivity
  exact (mul_le_mul_of_nonneg_left hcost hs).trans_eq (by ring)


end
end SmoothPred.M3.Taylor

end


section
namespace SmoothPred.M3.Taylor
open Finset Real SmoothPred.D5 SmoothPred.C4Cyclic SmoothPred.CResidual.C4
open SmoothPred.L5Kernel MeasureTheory
open scoped BigOperators ComplexConjugate Classical Matrix Matrix.Norms.L2Operator
noncomputable section
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

theorem complement_ok {q : ℕ} (hq : 0<q) {B P : ℝ} (hP : 1≤P)
    (hgap : 2*(P/B)<1/((q:ℝ)*P^2)) :
    MeasurableSet (majorPart q B P)ᶜ ∧
    ∀ θ : ℝ, (θ:Torus) ∈ (majorPart q B P)ᶜ → ¬ OnMajor q B P θ := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hwidth : 2*(P/B)<1 := hgap.trans_le (by
    rw [one_div]
    exact inv_le_one_of_one_le₀ (hqR.trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP))))
  exact ⟨(majorPart_measurable q B P hwidth).compl,
    fun _ hθ h => hθ (OnMajor_mem_majorPart hq (by linarith : 0≤P) h)⟩

def physicalBase (B : ℝ) (τ : ℝ) (u y : I → ℝ) (r : I → R) (ψ : R → I → ℂ) :=
  fun i j => (B:ℂ)⁻¹ * e (τ*u i*u j*((y i)⁻¹-(y j)⁻¹)) * ψ (r i) j



theorem physical_total {q : ℕ} (hq : 0<q) {B P : ℝ} (hB : 0<B) (hP : 2≤P)
    (hgap : 2*(P/B)<1/((q:ℝ)*P^2))
    (a c : ℤ) (A C : ℕ) (x : I → Pos) (b : I → ℤ)
    (hx : ∀ i, x i ∈ ibox a A ×ˢ ibox c C)
    (hi : Function.Injective (indexed x b))
    (τ : ℝ) (u y : I → ℝ) (hu : ∀ i, |u i| ≤ 16) (hy : ∀ i, 1 ≤ y i)
    (r : I → R) (ψ : R → I → ℂ) (hψ : ∀ a j, ‖ψ a j‖ ≤ 1)
    {G γ : ℝ} (hp : P/2 ≤ B) (hG : 0 ≤ G)
    (hprod : (A:ℝ)*(C:ℝ) ≤ G*B) (hside : (↑(max A C):ℝ) ≤ G*B^(1-γ))
    (δ : ℝ) (hmajor : ‖∑ mr ∈ rationalGroups P, exactMajorGroup q B P
      (physicalBase B τ u y r ψ) (fun i j => det (x i) (x j)) b mr‖ ≤ δ) :
    ‖literalDetKernel (physicalBase B τ u y r ψ) (fun i j => det (x i) (x j)) b‖ ≤
      δ + sepCost (Fintype.card R) τ * (8*G*B^(-γ)+(4+6*G)/(P/2)) * (1+Real.log (2*B)) := by
  have hP' : 1 ≤ P := by linarith
  have hm := complement_ok hq hP' hgap
  refine literal_kernel_norm q hq B P hB hP' hgap _ _ _ δ _ hmajor ?_
  exact matrix_minor_scales hm.1 hq hB hP hm.2 a c A C x b hx hi τ u y hu hy r ψ hψ
    hp hG hprod hside


end
end SmoothPred.M3.Taylor

end


section
namespace SmoothPred.M3
open Finset Set Filter Real SmoothPred.TransitionMarkFibre.MarkBox
open scoped ENNReal BigOperators Classical Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem eventually_transition_subpower {c C ε : ℝ} (hc : 0<c) (_hC : 0≤C) (he : 0<ε)
    (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℝ), exp (c*L^((1:ℝ)/10)) ≤ B →
      D*exp (C*L^((1:ℝ)/20)) ≤ B^ε := by
  have hp : 0 < c*ε/2 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop (log (1+|D|)/(c*ε/2)),
    shrink_power (C:=C) (show (1:ℝ)/20<1/10 by norm_num) hp] with L hL hbig hsmall
  intro B hB
  have hD : 0 < 1+|D| := by positivity
  have h := (div_le_iff₀ hp).1 hbig
  calc
    _ ≤ (1+|D|)*exp (C*L^((1:ℝ)/20)) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      linarith only [le_abs_self D]
    _ = exp (log (1+|D|)+C*L^((1:ℝ)/20)) := by rw [exp_add,exp_log hD]
    _ ≤ exp ((c*L^((1:ℝ)/10))*ε) := exp_le_exp.mpr (by nlinarith only [h,hsmall])
    _ = (exp (c*L^((1:ℝ)/10)))^ε := by rw [rpow_def_of_pos (exp_pos _),log_exp]
    _ ≤ _ := rpow_le_rpow (exp_pos _).le hB he.le



set_option maxHeartbeats 1000000 in
theorem mesh_power_budget {B Q R Lip M S : ℝ} (hB : 1≤B) (hQ0 : 0≤Q) (hR0 : 0≤R)
    (hLip : Lip≤B^((1:ℝ)/100)) (hLip0 : 0≤Lip) (hM : 0≤M) (hS : 0≤S)
    (hQ : Q≤B^((1:ℝ)/100)) (hR : R≤Q*B^((1:ℝ)/300)) :
    let P := B^((1:ℝ)/300)
    Q*(2*P*Lip+4*Real.pi*P^2*M*(4*S+2))*(R*B^(-(1:ℝ)/10)) ≤
      (2+4*Real.pi*M*(4*S+2))*B^(-(3:ℝ)/50) := by
  dsimp only
  let P := B^((1:ℝ)/300)
  let T := B^((1:ℝ)/100)
  let K := 4*Real.pi*M*(4*S+2)
  have hB0 : 0<B := by linarith
  have hp1 : 1 ≤ P := one_le_rpow hB (by norm_num)
  have ht1 : 1 ≤ T := one_le_rpow hB (by norm_num)
  have hp0 : 0 ≤ P := by linarith
  have ht0 : 0 ≤ T := by linarith
  have hK : 0≤K := by unfold K; positivity
  have hR' : R≤T*P := hR.trans (mul_le_mul_of_nonneg_right hQ hp0)
  have hexpand : 2*P*Lip+K*P^2 ≤ (2+K)*(P^2*T) := by
    have hsmall : 2*P*Lip≤2*(P^2*T) := by
      have ha : P≤P^2 := by nlinarith only [mul_nonneg hp0 (show 0≤P-1 by linarith)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hLip hLip0
        (by positivity)).trans_eq (by ring)
    have hrest : K*P^2≤K*(P^2*T) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) ht1) hK
    linarith only [hsmall,hrest]
  change Q*(2*P*Lip+4*Real.pi*P^2*M*(4*S+2))*(R*B^(-(1:ℝ)/10)) ≤ (2+K)*_
  have h0 : 2*P*Lip+4*Real.pi*P^2*M*(4*S+2) = 2*P*Lip+K*P^2 := by unfold K; ring
  rw [h0]
  apply (mul_le_mul (mul_le_mul hQ hexpand (by positivity) ht0)
    (mul_le_mul_of_nonneg_right hR' (by positivity)) (by positivity) (by positivity)).trans
  calc
    _ = (2+K)*(T*T*T*P*P*P*B^(-(1:ℝ)/10)) := by ring
    _ ≤ _ := by
      unfold P T
      rw [← rpow_add hB0,← rpow_add hB0,← rpow_add hB0,← rpow_add hB0,
        ← rpow_add hB0,← rpow_add hB0]
      norm_num



end
end SmoothPred.M3

end

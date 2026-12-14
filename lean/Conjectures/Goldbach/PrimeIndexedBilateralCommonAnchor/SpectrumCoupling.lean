import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumTail
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumCoarse
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumJoint
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLocal
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumMeasure

open Finset
namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

noncomputable def specNoiseAvg (x : ZMod q) (f : ZMod Q → ℝ) : ℝ :=
  (∑ u : ZMod Q, f (specNoise x u)) / (Q:ℝ)

omit [NeZero q] in
theorem spec_weighted_noise (h : q ∣ Q) (x : ZMod q) (w : ZMod Q → ℝ)
    (hw : ∀ r u : ZMod Q, w (r + (q:ZMod Q)*u) = w r)
    (hs : ∀ r, w r ≠ 0 → ZMod.castHom h (ZMod q) r = x) (f : ZMod Q → ℝ) :
    (∑ r : ZMod Q, w r * f r) = (∑ r : ZMod Q, w r) * specNoiseAvg x f := by
  have hv (u : ZMod Q) :
      (∑ r : ZMod Q, w r * f (r + (q:ZMod Q)*u)) = ∑ r : ZMod Q, w r * f r := by
    simpa only [Equiv.coe_addRight,hw] using
      Equiv.sum_comp (Equiv.addRight ((q:ZMod Q)*u)) (fun r => w r * f r)
  have he (r : ZMod Q) : w r * (∑ u : ZMod Q, f (specNoise x u)) =
      ∑ u : ZMod Q, w r * f (r + (q:ZMod Q)*u) := by
    by_cases h₀ : w r = 0
    · simp [h₀]
    rw [← mul_sum,specNoise_sum h r,hs r h₀]
  rw [specNoiseAvg,← mul_div_assoc,sum_mul]
  simp_rw [he]
  rw [sum_comm (s := univ) (t := univ) (f := fun r u : ZMod Q => w r * f (r+(q:ZMod Q)*u))]
  simp_rw [hv,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q) : (Q:ℝ) ≠ 0)]

omit [NeZero q] in
theorem spec_noise_route_sum (h : q ∣ Q) (x : ZMod q) (w : ZMod Q → ZMod Q → ℝ)
    (i : Fin 3) (hw : ∀ r s u : ZMod Q, w (r + (q:ZMod Q)*u) s = w r s)
    (hs : ∀ r s, w r s ≠ 0 → ZMod.castHom h (ZMod q) (specRouteMod i r s) = x)
    (f : ZMod Q → ℝ) :
    (∑ r : ZMod Q, ∑ s : ZMod Q, w r s * f (specRouteMod i r s)) =
      (∑ r : ZMod Q, ∑ s : ZMod Q, w r s) * specNoiseAvg x f := by
  let g (s r : ZMod Q) := w (r-specSlope i*s) s
  have hg (s : ZMod Q) := spec_weighted_noise h x (g s)
    (fun r u => by unfold g; rw [add_sub_right_comm, hw])
    (fun r hr => by simpa only [specRouteMod,sub_add_cancel] using hs _ _ hr) f
  have he (F : ZMod Q → ZMod Q → ℝ) (s : ZMod Q) :
      (∑ r, F r s) = ∑ r, F (r-specSlope i*s) s :=
    (Equiv.sum_comp (Equiv.subRight (specSlope i*s)) (fun r => F r s)).symm
  rw [sum_comm, sum_comm (f := w),sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [he (fun r s => w r s * f (specRouteMod i r s)),he w]
  simpa only [specRouteMod,sub_add_cancel,g] using hg s

theorem specMark_singleton {X : Type} (x y : X) [Decidable (y = x)] :
    specMark {x} y = if y = x then 1 else 0 := by
  classical
  by_cases h : y = x <;> simp [specMark,h]

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {q Q : ℕ} [NeZero q] [NeZero Q]

theorem specSingleAvg_gate (a : specForbidden) (h : q ∣ Q)
    (hs : q.primeFactors = Q.primeFactors) (x : ZMod q) (f : ZMod Q → ℝ) :
    let π := ZMod.castHom h (ZMod q)
    specSingleAvg a Q (fun r => specMark {x} (π r) * f r) =
      specSingleAvg a Q (fun r => specMark {x} (π r)) * specNoiseAvg x f := by
  let π := ZMod.castHom h (ZMod q)
  let w (r : ZMod Q) := specLocalProd (specSingle a) Q r * specMark {x} (π r)
  have hw (r u : ZMod Q) : w (r+(q:ZMod Q)*u) = w r := by
    unfold w π
    rw [specNoise_local h hs a (r+(q:ZMod Q)*u),specNoise_local h hs a r,specNoise_cast]
  have ht (r : ZMod Q) (hr : w r ≠ 0) : π r = x := by
    by_contra h'
    exact hr (by simp [w,specMark,h'])
  dsimp only [specSingleAvg]
  simp_rw [← mul_assoc]
  rw [spec_weighted_noise h x w hw ht f,div_mul_eq_mul_div]

theorem specDoubleAvg_gate (a b : specForbidden) (h : q ∣ Q)
    (hs : q.primeFactors = Q.primeFactors) (x y : ZMod q) (i : Fin 3) (f : ZMod Q → ℝ) :
    let π := ZMod.castHom h (ZMod q)
    specDoubleAvg a b Q (fun r s => specMark {(x,y)} (π r,π s) * f (specRouteMod i r s)) =
      specDoubleAvg a b Q (fun r s => specMark {(x,y)} (π r,π s)) *
        specNoiseAvg (specRouteMod i x y) f := by
  let π := ZMod.castHom h (ZMod q)
  let w (r s : ZMod Q) := specLocalPair (specJointWeight a b (fun _ => true)) Q r s *
    specMark {(x,y)} (π r,π s)
  have hw (r s u : ZMod Q) : w (r+(q:ZMod Q)*u) s = w r s := by
    unfold w π
    rw [specNoise_pair h hs _ (r+(q:ZMod Q)*u),specNoise_pair h hs _ r,specNoise_cast]
  have ht (r s : ZMod Q) (hr : w r s ≠ 0) : π (specRouteMod i r s) = specRouteMod i x y := by
    have he : (π r,π s) = (x,y) := by
      by_contra h'
      exact hr (by simp only [w,specMark_singleton,ite_eq_right h',mul_zero])
    obtain ⟨hr',hs'⟩ := Prod.mk.inj he
    exact (specNoise_route h i r s).symm.trans (congrArg₂ (specRouteMod i) hr' hs')
  dsimp only [specDoubleAvg,specFactorTest]
  simp_rw [← mul_assoc]
  rw [spec_noise_route_sum h _ w i hw ht f,div_mul_eq_mul_div,div_mul_eq_mul_div]

end BilateralAnchor

open Finset MeasureTheory
namespace BilateralAnchor

variable {a b : specForbidden} {ρ : Measure specResidueGroup} {ν : Measure specPair}
  {q t : ℕ} [NeZero q] [NeZero t]

theorem specSingleAvg_const_mul (a : specForbidden) (q : ℕ) [NeZero q]
    (c : ℝ) (f : ZMod q → ℝ) :
    specSingleAvg a q (fun r => c * f r) = c * specSingleAvg a q f := by
  unfold specSingleAvg
  simp_rw [mul_left_comm _ c,← mul_sum,mul_div_assoc]

theorem specDoubleAvg_const_mul (a b : specForbidden) (q : ℕ) [NeZero q]
    (c : ℝ) (f : ZMod q → ZMod q → ℝ) :
    specDoubleAvg a b q (fun r s => c * f r s) = c * specDoubleAvg a b q f := by
  unfold specDoubleAvg specFactorTest
  simp_rw [mul_left_comm _ c,← mul_sum,mul_div_assoc]

theorem specJoin_mod (h : Nat.Coprime q t) (r : specResidueGroup) :
    specJoin h (specMod q r) (specMod t r) = specMod (q*t) r := by
  rw [← specMod_cast (dvd_mul_right q t) r,← specMod_cast (dvd_mul_left t q) r]
  generalize specMod (q*t) r = x
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
  apply (ZMod.chineseRemainder h).injective
  rw [specJoin,RingEquiv.apply_symm_apply,map_natCast]
  rfl

theorem specProfile.split_avg [IsFiniteMeasure ρ] (h : specProfile a ρ)
    (hc : Nat.Coprime q t) (f : ZMod q → ZMod t → ℝ) :
    (∫ r, f (specMod q r) (specMod t r) ∂ρ) =
      specSingleAvg a q (fun x => specSingleAvg a t (f x)) := by
  let g (r : ZMod (q*t)) := f (ZMod.castHom (dvd_mul_right q t) (ZMod q) r)
    (ZMod.castHom (dvd_mul_left t q) (ZMod t) r)
  have he := (h.average (q*t) g).trans (specSingleAvg_crt a hc g)
  simpa only [g,specMod_cast,specJoin_left,specJoin_right] using he

theorem specJointLaw.split_avg (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (hc : Nat.Coprime q t)
    (f : ZMod q → ZMod q → ZMod t → ZMod t → ℝ) :
    (∫ p, f (specMod q p.1) (specMod q p.2) (specMod t p.1) (specMod t p.2) ∂ν) =
      ν.real Set.univ * specDoubleAvg a b q (fun r s => specDoubleAvg a b t (f r s)) := by
  let g (r s : ZMod (q*t)) := f (ZMod.castHom (dvd_mul_right q t) (ZMod q) r)
    (ZMod.castHom (dvd_mul_right q t) (ZMod q) s) (ZMod.castHom (dvd_mul_left t q) (ZMod t) r)
    (ZMod.castHom (dvd_mul_left t q) (ZMod t) s)
  have he := h.average ha (q*t) g
  rw [specDoubleAvg_crt a b hc] at he
  simpa only [g,specMod_cast,specJoin_left,specJoin_right] using he

noncomputable def specCell (k : ℕ) (p : specPair) : ZMod (specLow k) × ZMod (specLow k) :=
  (specMod (specLow k) p.1,specMod (specLow k) p.2)

theorem specCell_continuous (k : ℕ) : Continuous (specCell k) :=
  ((specMod_continuous _).comp continuous_fst).prodMk ((specMod_continuous _).comp continuous_snd)

theorem specCell_measurable (k : ℕ) (x y : ZMod (specLow k)) :
    MeasurableSet (specCell k ⁻¹' {(x,y)}) :=
  (isClosed_singleton.preimage (specCell_continuous k)).measurableSet

theorem specMod_measurable (q : ℕ) [NeZero q] (x : ZMod q) :
    MeasurableSet (specMod q ⁻¹' {x}) :=
  (isClosed_singleton.preimage (specMod_continuous q)).measurableSet

end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor

variable {a b : specForbidden} {ρ : Measure specResidueGroup} {ν : Measure specPair}
  {k l : ℕ}

theorem specProfile.split_gate [IsFiniteMeasure ρ] (h : specProfile a ρ)
    (hkl : k ≤ l) (x : ZMod (specLow k)) (f : ZMod (specLow l * specTailMod l) → ℝ) :
    (∫ r, specMark {x} (specMod (specLow k) r) * f (specMod (specLow l * specTailMod l) r) ∂ρ) =
      ρ.real (specMod (specLow k) ⁻¹' {x}) *
        specNoiseAvg x (fun u : ZMod (specLow l) => specSingleAvg a (specTailMod l)
          (fun v => f (specJoin (specLow_coprime l l) u v))) := by
  let π := ZMod.castHom (specLow_dvd hkl) (ZMod (specLow k))
  let J := specJoin (specLow_coprime l l)
  let F (u : ZMod (specLow l)) (v : ZMod (specTailMod l)) := specMark {x} (π u) * f (J u v)
  have hi := h.split_avg (specLow_coprime l l) F
  have hh := h.average (specLow l) (fun u => specMark {x} (π u))
  rw [← specMark_real ρ _ (specMod_measurable _ x)]
  simp only [F,J,π,specMod_cast,specJoin_mod,specSingleAvg_const_mul] at hi hh
  simp_rw [specMark_preimage]
  rw [hh]
  refine hi.trans ?_
  exact specSingleAvg_gate a (specLow_dvd hkl) (specLow_primes k l) x _

set_option maxHeartbeats 410000 in
theorem specJointLaw.split_gate (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (hkl : k ≤ l) (x y : ZMod (specLow k)) (i : Fin 3)
    (f : ZMod (specLow l * specTailMod l) → ℝ) :
    (∫ p, specMark {(x,y)} (specCell k p) * f (specMod (specLow l * specTailMod l) (specRoute i p)) ∂ν) =
      ν.real (specCell k ⁻¹' {(x,y)}) * specNoiseAvg (specRouteMod i x y)
        (fun u : ZMod (specLow l) => specDoubleAvg a b (specTailMod l)
          (fun s t => f (specJoin (specLow_coprime l l) u (specRouteMod i s t)))) := by
  let π := ZMod.castHom (specLow_dvd hkl) (ZMod (specLow k))
  let J := specJoin (specLow_coprime l l)
  let F (r s : ZMod (specLow l)) (u v : ZMod (specTailMod l)) :=
    specMark {(x,y)} (π r,π s) * f (@specRouteMod (specLow l * specTailMod l) i (J r u) (J s v))
  have hi := h.split_avg ha (specLow_coprime l l) F
  have hh := h.average ha (specLow l) (fun r s => specMark {(x,y)} (π r,π s))
  rw [← specMark_real ν _ (specCell_measurable _ x y)]
  simp only [F,J,π,specMod_cast,specJoin_mod,specDoubleAvg_const_mul] at hi hh
  simp_rw [specRouteMod_join] at hi
  simp_rw [specMark_preimage,specCell,specRouteMod_eq]
  rw [hh]
  refine hi.trans ?_
  rw [mul_assoc]
  exact congrArg (ν.real Set.univ * ·)
    (specDoubleAvg_gate a b (specLow_dvd hkl) (specLow_primes k l) x y i
      (fun u : ZMod (specLow l) => specDoubleAvg a b (specTailMod l)
        (fun s t => f (specJoin (specLow_coprime l l) u (specRouteMod i s t)))))

theorem specJointLaw.tail_gate (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (x y : ZMod (specLow k))
    (f : ZMod (specTailMod k) → ZMod (specTailMod k) → ℝ) :
    (∫ p, specMark {(x,y)} (specCell k p) *
      f (specMod (specTailMod k) p.1) (specMod (specTailMod k) p.2) ∂ν) =
      ν.real (specCell k ⁻¹' {(x,y)}) * specDoubleAvg a b (specTailMod k) f := by
  have hi := h.split_avg ha (specLow_coprime k k) (fun r s u v =>
    specMark {(x,y)} (r,s) * f u v)
  have hh := h.average ha (specLow k) (fun r s => specMark {(x,y)} (r,s))
  rw [← specMark_real ν _ (specCell_measurable _ x y)]
  simp_rw [specMark_preimage,specCell,hi,hh,specDoubleAvg_const_mul]
  simp only [specDoubleAvg,specFactorTest,← mul_assoc,← Finset.sum_mul]
  ring

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {a b : specForbidden} {ν : Measure specPair} {k : ℕ}

/-- On a fixed low cell, an event invariant under the fine congruence
is determined by the tail residue of its route. -/
private theorem spec_tail_event (x y : ZMod (specLow k)) (i : Fin 3)
    (A : Set specResidueGroup) (hA : ∀ s t, specSame k s t → (s ∈ A ↔ t ∈ A)) :
    ∃ S : Set (ZMod (specTailMod k)), ∀ p, specCell k p = (x,y) →
      specMark (specRoute i ⁻¹' A) p = specMark S
        (specRouteMod i (specMod (specTailMod k) p.1) (specMod (specTailMod k) p.2)) := by
  classical
  let S := specJoin (specLow_coprime k k) (specRouteMod i x y) ⁻¹' (specMod (specFine k) '' A)
  refine ⟨S, ?_⟩
  intro p hp
  have hr : specRouteMod i x y = specMod (specLow k) (specRoute i p) := by
    change (specMod (specLow k) p.1, specMod (specLow k) p.2) = (x,y) at hp
    obtain ⟨hx, hy⟩ := Prod.mk.inj hp
    rw [specRouteMod_eq, hx, hy]
  have he : specMod (specTailMod k) (specRoute i p) ∈ S ↔ specRoute i p ∈ A := by
    unfold S
    rw [Set.mem_preimage, hr, specJoin_mod]
    exact ⟨fun ⟨t,ht,he⟩ => (hA t _ he).mp ht, fun ht => ⟨_,ht,rfl⟩⟩
  rw [← specRouteMod_eq, specMark_preimage]
  simp only [specMark, Set.indicator_apply, he]

private theorem specJointLaw.cond_tail (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (x y : ZMod (specLow k))
    (hp : 0 < ν.real (specCell k ⁻¹' {(x,y)}))
    (A : Set specPair) (hA : MeasurableSet A)
    (f : ZMod (specTailMod k) → ZMod (specTailMod k) → ℝ)
    (hf : ∀ p, specCell k p = (x,y) →
      specMark A p = f (specMod (specTailMod k) p.1) (specMod (specTailMod k) p.2)) :
    (layerCond ν (specCell k) (x,y)).real A = specDoubleAvg a b (specTailMod k) f := by
  rw [specConditional_mark ν _ _ _ hA (specCell_measurable k x y), div_eq_iff hp.ne',
    mul_comm (specDoubleAvg _ _ _ _), ← h.tail_gate ha x y f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases he : specCell k p = (x,y)
  · simp only [hf p he, mul_comm]
  · simp [specMark, he]

theorem specJointLaw.mix [IsFiniteMeasure ν] (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (x y : ZMod (specLow k))
    (hp : 0 < ν.real (specCell k ⁻¹' {(x,y)})) (i j : Fin 3) (hij : i ≠ j) :
    labelMix (layerCond ν (specCell k) (x,y)) (specSame k) (specRoute i) (specRoute j) := by
  intro A B hmA hmB hA hB
  obtain ⟨S,hS⟩ := spec_tail_event x y i A hA
  obtain ⟨T,hT⟩ := spec_tail_event x y j B hB
  have hu := hmA.preimage (specRoute_continuous i).measurable
  have hv := hmB.preimage (specRoute_continuous j).measurable
  let f (r s : ZMod (specTailMod k)) := specMark S (specRouteMod i r s)
  let g (r s : ZMod (specTailMod k)) := specMark T (specRouteMod j r s)
  rw [h.cond_tail ha x y hp _ (hu.inter hv) (fun r s => f r s * g r s) (by
        intro p he
        rw [specMark_inter, hS p he, hT p he]),
      h.cond_tail ha x y hp _ hu f hS, h.cond_tail ha x y hp _ hv g hT]
  exact spec_tail_mix a b i j hij k S T

end BilateralAnchor

open Finset MeasureTheory
namespace BilateralAnchor

variable {a b : specForbidden} {ρ : Measure specResidueGroup} {ν : Measure specPair}
  {k l : ℕ}

theorem specSame_event (l : ℕ) (A : Set specResidueGroup)
    (h : ∀ s t, specSame l s t → (s ∈ A ↔ t ∈ A)) :
    ∃ T : Set (ZMod (specFine l)), A = specMod (specFine l) ⁻¹' T := by
  refine ⟨specMod (specFine l) '' A,?_⟩
  ext s
  exact ⟨fun hs => ⟨s,hs,rfl⟩, fun ⟨t,ht,he⟩ => (h t s he).mp ht⟩

theorem specProfile.cond_event [IsFiniteMeasure ρ] (h : specProfile a ρ)
    (hkl : k ≤ l) (x : ZMod (specLow k))
    (hp : 0 < ρ.real (specMod (specLow k) ⁻¹' {x})) (T : Set (ZMod (specFine l)))
    (hm : MeasurableSet (specMod (specFine l) ⁻¹' T)) :
    (layerCond ρ (specMod (specLow k)) x).real (specMod (specFine l) ⁻¹' T) =
      specNoiseAvg x (fun u : ZMod (specLow l) => specSingleAvg a (specTailMod l)
        (fun v => specMark T (specJoin (specLow_coprime l l) u v))) := by
  rw [specConditional_mark ρ _ _ _ hm (specMod_measurable _ x)]
  simp_rw [specMark_preimage,mul_comm _ (specMark {x} _)]
  exact (congrArg (· / _) (h.split_gate hkl x (specMark T))).trans (mul_div_cancel_left₀ _ hp.ne')

theorem specJointLaw.cond_event (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (hkl : k ≤ l) (x y : ZMod (specLow k)) (i : Fin 3)
    (hp : 0 < ν.real (specCell k ⁻¹' {(x,y)})) (T : Set (ZMod (specFine l)))
    (hm : MeasurableSet (specMod (specFine l) ⁻¹' T)) :
    (layerCond ν (specCell k) (x,y)).real (specRoute i ⁻¹' (specMod (specFine l) ⁻¹' T)) =
      specNoiseAvg (specRouteMod i x y) (fun u : ZMod (specLow l) =>
        specDoubleAvg a b (specTailMod l)
          (fun s t => specMark T (specJoin (specLow_coprime l l) u (specRouteMod i s t)))) := by
  rw [specConditional_mark ν _ _ _ (hm.preimage (specRoute_continuous i).measurable)
    (specCell_measurable k x y)]
  simp_rw [specMark_preimage,mul_comm _ (specMark {(x,y)} _)]
  exact (congrArg (· / _) (h.split_gate ha hkl x y i (specMark T))).trans (mul_div_cancel_left₀ _ hp.ne')

theorem specNoiseAvg_close {q Q : ℕ} [NeZero Q] (x : ZMod q)
    (f g : ZMod Q → ℝ) (ε : ℝ) (he : ∀ u, |f u - g u| ≤ ε) :
    |specNoiseAvg x f - specNoiseAvg x g| ≤ ε := by
  unfold specNoiseAvg
  have hp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  rw [← sub_div, ← sum_sub_distrib,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => he _)).trans ?_)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor

variable {a b : specForbidden} {ρ : Measure specResidueGroup} {ν : Measure specPair}
    {k : ℕ}

theorem specJointLaw.close (h : specJointLaw a b (fun _ => true) ν)
    (ha : a 2 = b 2) (x y : ZMod (specLow k)) (i : Fin 3)
    (hp : 0 < ν.real (specCell k ⁻¹' {(x,y)})) [IsFiniteMeasure ρ]
    (hρ : specProfile (specFor a b i) ρ)
    (hx : 0 < ρ.real (specMod (specLow k) ⁻¹' {specRouteMod i x y})) :
    labelClose (layerCond ν (specCell k) (x,y)) (specRoute i)
      (layerCond ρ (specMod (specLow k)) (specRouteMod i x y)) := by
  have := layerCond_probability ν (specCell k) (x,y) hp
  have := layerCond_probability ρ (specMod (specLow k)) (specRouteMod i x y) hx
  refine labelClose_of_closed _ _ (fun n => specSame (k+n))
    (fun n => specSame_equiv _) (fun m n hmn => specSame_refine _ _ (Nat.add_le_add_left hmn k))
    (fun n => specSame_closed _) ?_ _ (specRoute_continuous i).measurable ?_
  · exact fun r s he => specSame_separate r s fun n =>
      specSame_refine n (k+n) (Nat.le_add_left ..) r s (he n)
  intro n A hm hA
  obtain ⟨T,rfl⟩ := specSame_event _ A hA
  have hkl := Nat.le_add_right k n
  rw [h.cond_event ha hkl x y i hp T hm,hρ.cond_event hkl _ hx T hm]
  apply specNoiseAvg_close
  intro u
  let J : ZMod (specTailMod (k+n)) → ZMod (specFine (k+n)) := specJoin (specLow_coprime (k+n) (k+n)) u
  have ht := spec_tail_close a b i (k+n) (J ⁻¹' T)
  simp_rw [specMark_preimage] at ht
  exact ht

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {a : Bool → specResidueGroup} {ρ : Bool → Measure specResidueGroup}
    {D : ResidueData specResidueGroup}

/-- At each legal pair of coarse residues, restrict the joint measure to
the corresponding cell. The route order in the coupling is left, centre,
right, namely indices 0, 2, 1. -/
theorem specCoarse.sampling (h : specCoarse a ρ D) (ν : Bool → Measure specPair)
    [∀ b, IsFiniteMeasure (ν b)]
    (hν : ∀ b, specJointLaw (specBad (a b)) (specBad (a (!b))) (fun _ => true) (ν b))
    (ha : specMod 2 (a false) = specMod 2 (a true))
    (hclose : ∀ b k (x y : ZMod (specLow k)), specLowEdge (a b) (a (!b)) k x y →
      ∀ i : Fin 3, labelClose (layerCond (ν b) (specCell k) (x,y)) (specRoute i)
        (layerCond (ρ (specSide b i)) (specMod (specLow k)) (specRouteMod i x y)))
    (hmix : ∀ b k (x y : ZMod (specLow k)), specLowEdge (a b) (a (!b)) k x y →
      ∀ i j : Fin 3, i ≠ j → labelMix (layerCond (ν b) (specCell k) (x,y))
        (specSame k) (specRoute i) (specRoute j)) :
    residueSampling D (fun b => (ν b).map specRoutes) := by
  intro k b
  let P (i j l : D.V k) := residueCoupling (D.same k) ((ν b).map specRoutes)
    (layerCond (D.law b) (D.coarse k b) i)
    (layerCond (D.law (!b)) (D.coarse k (!b)) j)
    (layerCond (D.law b) (D.coarse k b) l)
  refine h.reach k b P ?_
  intro r s he i j l hi hj hl
  have ha' : specMod 2 (a b) = specMod 2 (a (!b)) := by cases b; exact ha; exact ha.symm
  have hc : 0 < (ν b).real (specCell k ⁻¹' {(r,s)}) := by
    have heq : specCell k ⁻¹' {(r,s)} =
        {p : specPair | specMod (specLow k) p.1 = r ∧ specMod (specLow k) p.2 = s} := by
      ext p
      simp [specCell]
    rw [heq]
    exact (hν b).edge_pos ha' (specLow k) r s he
  unfold P
  rw [h.same, h.law, h.law, h.law, hi, hj, hl]
  refine ⟨specPair, inferInstance, layerCond (ν b) (specCell k) (r,s),
    layerCond_probability _ _ _ hc, specRoute 0, specRoute 2, specRoute 1, ?_, ?_, ?_,
    hmix b k r s he 0 2 (by decide), hmix b k r s he 2 1 (by decide),
    hmix b k r s he 0 1 (by decide), ?_⟩
  · simpa [specSide, specRouteMod, specSlope, sub_eq_add_neg] using hclose b k r s he 0
  · simpa [specSide, specRouteMod, specSlope] using hclose b k r s he 2
  · simpa [specSide, specRouteMod, specSlope] using hclose b k r s he 1
  · intro T hT
    have hac : layerCond (ν b) (specCell k) (r,s) ≪ ν b :=
      Measure.absolutelyContinuous_restrict.smul_left _
    have hm : Measurable specRoutes :=
      (specRoute_continuous 0).measurable.prodMk
        ((specRoute_continuous 2).measurable.prodMk (specRoute_continuous 1).measurable)
    exact hac.ae_le (ae_of_ae_map hm.aemeasurable hT)

end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor

variable {a : Bool → specResidueGroup} {ρ : Bool → Measure specResidueGroup}
    [∀ j, IsFiniteMeasure (ρ j)]

private theorem specEdge_valid {k : ℕ} {x y : ZMod (specLow k)} {j : Bool}
    (h : specLowEdge (a j) (a (!j)) k x y) (i : Fin 3) :
    specValid (a (specSide j i)) (specRouteMod i x y) := by
  fin_cases i
  · simpa [specSide,specRouteMod,specSlope,sub_eq_add_neg] using h.1
  · simpa [specSide,specRouteMod,specSlope] using h.2.1
  · simpa [specSide,specRouteMod,specSlope] using h.2.2.1

theorem specProfile.sampling (ha : specMod 2 (a false) = specMod 2 (a true))
    (hρ : ∀ j, specProfile (specBad (a j)) (ρ j)) : specSampling ρ := by
  have he (j : Bool) : specMod 2 (a j) = specMod 2 (a (!j)) := by
    cases j; exact ha; exact ha.symm
  have hf (j : Bool) : specBad (a j) 2 = specBad (a (!j)) 2 := by
    rw [specBad_eq,specBad_eq,he j]
  obtain ⟨D,⟨hd⟩⟩ := specCoarse.exists_of a ρ ha hρ
  choose τ ν hτ hν ht hw hl using
    specProfile.joint (a := fun j => specBad (a j)) hρ (hf false)
  refine ⟨D,τ,ν,hd.ac,hτ,hν,ht,hw,hd.sampling ν hl ha ?_ ?_⟩
  · intro j k x y hx i
    have hp : 0 < (ν j).real (specCell k ⁻¹' {(x,y)}) := by
      simpa only [Set.preimage,Set.mem_singleton_iff,specCell,Prod.mk.injEq] using
        (hl j).edge_pos (he j) (specLow k) x y hx
    have hq : 0 < (ρ (specSide j i)).real
        (specMod (specLow k) ⁻¹' {specRouteMod i x y}) :=
      lt_of_lt_of_le (div_pos zero_lt_one (Nat.cast_pos.mpr (NeZero.pos (specLow k))))
        ((hρ _).cell_pos _ _ (specEdge_valid hx i))
    apply (hl j).close (hf j) x y i hp _ hq
    unfold specSide specFor
    split <;> exact hρ _
  · intro j k x y hx i m him
    have hp : 0 < (ν j).real (specCell k ⁻¹' {(x,y)}) := by
      simpa only [Set.preimage,Set.mem_singleton_iff,specCell,Prod.mk.injEq] using
        (hl j).edge_pos (he j) (specLow k) x y hx
    exact (hl j).mix (hf j) x y hp i m him

end BilateralAnchor

open Filter Topology

namespace BilateralAnchor

def specOffsets (w : ℕ → specFrame) (a : Bool → specResidueGroup) : Prop :=
  specMod 2 (a false) = specMod 2 (a true) ∧
    ∀ (q : ℕ) [NeZero q], ∀ᶠ k in atTop,
      specMod q (a false) = -((w k).t : ZMod q) ∧
      specMod q (a true) = ((w k).N : ZMod q) - ((w k).t : ZMod q)

/-- A compactness limit encodes all stabilized residues of one integer
sequence. Each coordinate agrees eventually along the original sequence. -/
private theorem spec_offset_limit (x : ℕ → ℕ)
    (hx : ∀ q : ℕ, 0 < q → ∃ r : ℕ, ∀ᶠ k in atTop, x k % q = r) :
    ∃ u : specResidueGroup, ∀ (q : ℕ) [NeZero q],
      ∀ᶠ k in atTop, specMod q u = (x k : ZMod q) := by
  obtain ⟨u, σ, hσ, hu⟩ := CompactSpace.tendsto_subseq (fun k => specInteger (x k : ℤ))
  refine ⟨u, ?_⟩
  intro q _
  obtain ⟨r, hr⟩ := hx q (NeZero.pos q)
  have he : ∀ᶠ k in atTop, (x k : ZMod q) = (r : ZMod q) := by
    filter_upwards [hr] with k hk
    rw [← ZMod.natCast_mod, hk]
  have ht := ((specMod_continuous q).tendsto u).comp hu
  have huq : specMod q u = (r : ZMod q) := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [hσ.tendsto_atTop.eventually he] with k hk
    simp only [Function.comp_apply, specMod_integer, Int.cast_natCast]
    exact hk.symm
  exact he.mono fun _ hk => huq.trans hk.symm

theorem spec_offsets {w : ℕ → specFrame} (hw : specSeq w) (hr : specResidues w) :
    ∃ a : Bool → specResidueGroup, specOffsets w a := by
  obtain ⟨n, hn⟩ := spec_offset_limit (fun k => (w k).N) (by
    intro q hq
    obtain ⟨u, _, hu⟩ := hr q hq
    exact ⟨u, hu.mono fun _ h => h.1⟩)
  obtain ⟨t, ht⟩ := spec_offset_limit (fun k => (w k).t) (by
    intro q hq
    obtain ⟨_, v, hv⟩ := hr q hq
    exact ⟨v, hv.mono fun _ h => h.2⟩)
  refine ⟨fun b => if b then n - t else -t, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (hn 2).exists
    have he : specMod 2 n = 0 := hk.trans
      ((ZMod.natCast_eq_zero_iff ..).mpr (even_iff_two_dvd.mp (hw.2.1 k).1))
    simp [he]
  · intro q _
    filter_upwards [hn q, ht q] with k h₁ h₂
    simp [h₁, h₂]

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem spec_profile_unit (a : specForbidden) (p : ℕ) [NeZero p] (hp : p.Prime) :
    (∑ x : ZMod p, specSingle a p x) / (p : ℝ) = 1 := by
  have he : (∑ x ∈ univ.erase (a p), specSingle a p x) =
      ∑ _x ∈ univ.erase (a p), (p : ℝ) / (p - 1 : ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [specSingle, specUnit, ite_eq_right (mem_erase.mp hx).1]
  rw [← sum_erase_add _ _ (mem_univ (a p)), he, sum_const, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    specSingle, specUnit, ite_eq_left rfl, add_zero]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [mul_div_cancel₀ _ (sub_pos.mpr h1).ne', div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]

theorem spec_profile_sum (a : specForbidden) (Q : ℕ) [NeZero Q] :
    (∑ x : ZMod Q, specLocalProd (specSingle a) Q x) / (Q : ℝ) = 1 := by
  rw [spec_average_prod]
  refine prod_eq_one fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  let : NeZero p := ⟨h.ne_zero⟩
  rw [specPrimeAvg_eq]
  exact spec_profile_unit a p h

private theorem spec_profile_ignore (Q : ℕ) [NeZero Q] (f : ZMod Q → ℝ) :
    (∑ r : ZMod Q, ∑ _s : ZMod Q, f r) / (Q : ℝ)^2 = (∑ r, f r) / (Q : ℝ) := by
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum]
  rw [sq, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne Q))]

theorem specSingleAvg_cast (a : specForbidden) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h : q ∣ Q) (f : ZMod q → ℝ) :
    specSingleAvg a Q (fun r => f (ZMod.castHom h (ZMod q) r)) = specSingleAvg a q f := by
  let F (p : ℕ) (x _y : ZMod p) := specSingle a p x
  have he (R : ℕ) : (∏ p ∈ R.primeFactors, specPrimePairAvg F p) = 1 := by
    refine prod_eq_one fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    let : NeZero p := ⟨hpr.ne_zero⟩
    rw [specPrimePairAvg_eq]
    exact (spec_profile_ignore p (specSingle a p)).trans (spec_profile_unit a p hpr)
  have ht := spec_average_condition F h (fun x _ => f x)
  rw [he q, he Q, mul_one, mul_one] at ht
  unfold specSingleAvg
  rw [← spec_profile_ignore Q, ← spec_profile_ignore q]
  exact ht

end BilateralAnchor

open Finset MeasureTheory Filter Topology

namespace BilateralAnchor

private noncomputable def specFiniteProfile (a : specForbidden) (Q : ℕ) [NeZero Q] :
    Measure specResidueGroup :=
  specAtomic (fun x : ZMod Q => specInteger x.val) (specLocalProd (specSingle a) Q)

private theorem spec_profile_nonneg (a : specForbidden) (Q : ℕ) [NeZero Q]
    (x : ZMod Q) : 0 ≤ specLocalProd (specSingle a) Q x :=
  prod_nonneg fun _ _ => specUnit_nonneg _ _

private theorem spec_profile_mass (a : specForbidden) (Q : ℕ) [NeZero Q] :
    (specFiniteProfile a Q).real Set.univ = 1 := by
  rw [specFiniteProfile, specAtomic_mass _ _ (spec_profile_nonneg a Q), spec_profile_sum]

private theorem spec_profile_cylinder (a : specForbidden) {q Q : ℕ} [NeZero q] [NeZero Q]
    (h : q ∣ Q) (t : ZMod q) :
    (∫ z, specCylinder q t z ∂specFiniteProfile a Q) =
      ((specLocalProd (specSingle a) q t / (q : ℝ) : ℝ) : ℂ) := by
  let f (x : ZMod q) : ℝ := if x = t then 1 else 0
  have he (r : ZMod Q) :
      specCylinder q t (specInteger r.val) = (f (ZMod.castHom h (ZMod q) r) : ℂ) := by
    rw [specCylinder, specMod_integer, Int.cast_natCast]
    simp only [f, ZMod.castHom_apply, ZMod.natCast_val, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero]
  have ht := specSingleAvg_cast a h f
  have hs : specSingleAvg a q f = specLocalProd (specSingle a) q t / (q : ℝ) := by
    simp only [specSingleAvg, f, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [specFiniteProfile, specAtomic_integral _ _ (spec_profile_nonneg a Q)]
  simp_rw [he]
  rw [← hs, ← ht, specSingleAvg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp only [Complex.ofReal_mul]

theorem spec_profile_exists (a : specResidueGroup) :
    ∃ ρ : Measure specResidueGroup, IsProbabilityMeasure ρ ∧ specProfile (specBad a) ρ := by
  let μ (n : ℕ) := specFiniteProfile (specBad a) n.factorial
  let : ∀ n, IsFiniteMeasure (μ n) := fun n => by
    unfold μ specFiniteProfile
    infer_instance
  obtain ⟨σ, ρ, hσ, hρ, hlim⟩ := spec_measure_seq μ 1
    (Eventually.of_forall fun n => (spec_profile_mass (specBad a) n.factorial).le)
  have hp : specProfile (specBad a) ρ := by
    intro q _ t
    have ht := hlim _ (specCylinder_continuous q t)
    have hc : ∀ᶠ n in atTop, (∫ z, specCylinder q t z ∂μ (σ n)) =
        ((specLocalProd (specSingle (specBad a)) q t / (q : ℝ) : ℝ) : ℂ) := by
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop q)] with n hn
      exact spec_profile_cylinder _ (Nat.dvd_factorial (NeZero.pos q) hn) t
    have he : (∫ z, specCylinder q t z ∂ρ) =
        ((specLocalProd (specSingle (specBad a)) q t / (q : ℝ) : ℝ) : ℂ) :=
      tendsto_nhds_unique (ht.congr' hc) tendsto_const_nhds
    rw [specCylinder_integral, Complex.ofReal_inj, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne q)),
      mul_comm] at he
    exact he
  exact ⟨ρ, hp.mass_one, hp⟩

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

noncomputable def specMainTerm (a : specResidueGroup) (m : ℤ) (r q : ℕ) [NeZero q] : ℂ :=
  (∫ t : ℝ in (1/4 : ℝ)..3/4, specWave (t * m)) *
    specHat (specLocalProd (specSingle (specBad a)) q) (r : ZMod q)

theorem specMainTerm_mod (a : specResidueGroup) (m : ℤ) (r q : ℕ) [NeZero q] :
    specMainTerm a m (r % q) q = specMainTerm a m r q := by
  unfold specMainTerm
  rw [ZMod.natCast_mod]

theorem specEmbedding.main_term {d : ℕ → specFrame} {hd : specSeq d}
    (e : specEmbedding d hd) {a : specResidueGroup} {ρ : Measure specResidueGroup}
    [IsFiniteMeasure ρ] (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α]
    (hρ : specProfile (specBad a) ρ) (c : specCode) (m : ℤ) (r q : ℕ) [NeZero q]
    (hc : specClass d c = specClass d (m • specOne + specRat r q)) :
    specMoment (e.reference (specArchLaw.prod ρ) α) c = specMainTerm a m r q := by
  rw [e.reference_wave ρ α c m r q (NeZero.pos q) hc, specMainTerm,
    specArchLaw_integral (fun t => specWave (t * m))
      (specWave_continuous.comp (continuous_id.mul continuous_const))]
  congr 1
  simp_rw [specMod_char_nat]
  rw [spec_marginal_average ρ q (fun x => ZMod.stdAddChar (x * (r : ZMod q)))]
  simp only [specHat, hρ q]

end BilateralAnchor

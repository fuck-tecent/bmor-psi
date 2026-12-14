import Conjectures.Tfc.Tf052.Prior45LiftPairBasic
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

theorem gaugeEventual {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) {f : Profile N}
    (hf : DensityClass N (2 / p) f) (hr : CenteredRadial f) {b B : ℝ} (hb : b<B)
    {a : ℕ→ℝ} {g : ℕ→Profile N}
    (tg : Tendsto (fun i => localLq (2/p) (g i)) atTop (𝓝 1))
    (tg' : Tendsto (fun i=>massL2 (g i)) atTop (𝓝 1))
    (he : ∀ᶠ i in atTop, NonnegativeAE (g i) ∧ MemLp (g i) 2 (lebesgue N) ∧ B ≤ l2Pairing (g i) f) :
    ∀ᶠ i in atTop, b < l2Pairing (densityGauge p (a i) (g i)) f := by
  let A i := (localLq (2/p) (g i)/massL2 (g i))^((2*p-2)⁻¹)
  let d i := (A i^2 * localLq (2/p) (g i))^((N:ℝ)⁻¹)
  have ta : Tendsto A atTop (𝓝 1) := by
    simpa [A] using (tg.div tg' one_ne_zero).rpow
      (tendsto_const_nhds (x:=(2*p-2)⁻¹)) (Or.inl (by norm_num))
  have td : Tendsto d atTop (𝓝 1) := by
    simpa [d] using ((ta.pow 2).mul tg).rpow
      (tendsto_const_nhds (x:=(N:ℝ)⁻¹)) (Or.inl (by norm_num))
  have t1 : Tendsto (fun i => (A i)^p * (((d i)⁻¹)^N *
      (B - Real.sqrt (massL2 (g i)) * Real.sqrt |(d i)^N-1|))) atTop (𝓝 B) := by
    simpa using (ta.rpow (tendsto_const_nhds (x:=p)) (Or.inl one_ne_zero)).mul
      (((td.inv₀ one_ne_zero).pow N).mul ((tendsto_const_nhds (x:=B)).sub
        (tg'.sqrt.mul (((td.pow N).sub (tendsto_const_nhds (x:=(1:ℝ)))).abs.sqrt))))
  have hp0 : 0<p := by linarith
  filter_upwards [t1.eventually (lt_mem_nhds hb),he,ta.eventually (lt_mem_nhds zero_lt_one),
    td.eventually (lt_mem_nhds zero_lt_one)] with i hi hi' hA hd
  obtain ⟨hg,hg2,hB⟩ := hi'
  have eA : A i = normalizingAmplitude (zeroParameters N p (2*p) (a i)) (densityRoot p (g i)) := by
    change A i = (massL2 (densityRoot p (g i)) / localLq (2*p) (densityRoot p (g i)))^((2*p-2)⁻¹)
    rw [partial_root_massL2 hp0 hg,partial_root_localLq hp0 hg]
  have ed : d i = normalizingRadius (zeroParameters N p (2*p) (a i)) (densityRoot p (g i)) := by
    unfold normalizingRadius
    rw [← eA]
    change d i = (A i^2 * massL2 (densityRoot p (g i)))^((N:ℝ)⁻¹)
    rw [partial_root_massL2 hp0 hg]
  rw [liftFormula hp0 hg eA ed hd hA]
  refine lt_of_lt_of_le hi (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (inv_nonneg.mpr hd.le) N)) (Real.rpow_nonneg hA.le _))
  have hm := memLp_dilate hf.memLp_two hd
  have hu := liftPairCS (hm.sub hf.memLp_two) hg2
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (liftDilate hN hf.memLp_two hr hf.moment_two hd)) (Real.sqrt_nonneg (massL2 (g i)))
  have e : l2Pairing (g i) (dilate (d i) f-f) = l2Pairing (g i) (dilate (d i) f) - l2Pairing (g i) f := by
    simp only [l2Pairing,Pi.sub_apply,mul_sub]
    exact integral_sub (hg2.integrable_mul hm) (hg2.integrable_mul hf.memLp_two)
  rw [e] at hu
  linarith only [hB, (abs_le.mp hu).1,hh]
end TF45

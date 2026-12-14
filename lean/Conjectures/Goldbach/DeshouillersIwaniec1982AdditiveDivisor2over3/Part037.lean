import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part036

section
namespace DiAdditiveResearch
open MeasureTheory Set BlueMod.FI
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralResolution Erdos287.MaassPoincare
  Erdos287.SpectralProbe
noncomputable section

/-- Spectral cutoff in the Laplace eigenvalue coordinate. -/
def diSpectralBand (T r : ℝ) : ℝ :=
  (Iic (1/4+T^2)).indicator (fun t : ℝ => 1/Real.cosh (Real.pi*tpar t)) r

theorem diSpectralBand_measurable (T : ℝ) : Measurable (diSpectralBand T) := by
  unfold diSpectralBand
  exact (by unfold tpar; fun_prop : Measurable (fun r : ℝ => 1/Real.cosh (Real.pi*tpar r))).indicator measurableSet_Iic

theorem diSpectralBand_mem (T r : ℝ) : 0 ≤ diSpectralBand T r ∧ diSpectralBand T r ≤ 1 := by
  by_cases h : r ∈ Iic (1/4+T^2)
  · rw [diSpectralBand,indicator_of_mem h]
    exact ⟨by positivity, (div_le_one (Real.cosh_pos _)).2 (Real.one_le_cosh _)⟩
  · rw [diSpectralBand,indicator_of_notMem h]
    exact ⟨le_rfl,zero_le_one⟩

/-- The sharp additive shape T²+P for the actual level-one band Fourier
coefficient vectors, uniformly in the auxiliary band parameter U. -/
theorem level_one_band_sieve {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P T U : ℝ) (J : Finset ℤ) (a : ℤ → ℂ)
      (hJ : ∀ n ∈ J, n ≠ 0), 0 < P → 1 ≤ T → (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) →
      (∫ r, diSpectralBand T r ∂scalarMeasure (bandLaplacian (N:=1) one_pos U)
        (bandLaplacian_isSelfAdjoint (N:=1) one_pos U)
        (bandCoefficientVector (N:=1) one_pos U J a hJ)) ≤
        C*(T^2+P)*((P+1)*T)^ε * ∑ n ∈ J, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := fiSieve_sum' ε hε
  refine ⟨C,hC,?_⟩
  intro P T U J a hJ hP hT hsize
  have h0 : 0 < (1:ℕ) ∧ ∀ n ∈ J, n ≠ 0 := ⟨one_pos,hJ⟩
  have hs := h 1 P T U J a one_pos hP hT (fun n hn => ⟨hJ n hn,hsize n hn⟩)
  rw [KuzOpp.integral_band_scalar (N:=1) one_pos U _
    (bandCoefficientVector_projection one_pos U J a hJ) (diSpectralBand_measurable T)]
  unfold diSpectralBand
  rw [integral_indicator measurableSet_Iic]
  simpa only [specModel,repoModel,repoMu,dif_pos h0,Nat.cast_one,div_one,one_mul] using hs

/-- A multiplier supported in one spectral band is bounded in two arbitrary
frequency vectors. They may use opposite signs as in the additive divisor sum. -/
theorem paired_band_sieve {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q T U κ : ℝ) (J M : Finset ℤ) (a b : ℤ → ℂ)
      (hJ : ∀ n ∈ J, n ≠ 0) (hM : ∀ n ∈ M, n ≠ 0)
      (F : C(spectrum ℝ (bandLaplacian (N:=1) one_pos U),ℂ)),
      0 < P → 0 < Q → 1 ≤ T → 0 ≤ κ →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ n ∈ M, (n.natAbs:ℝ) ≤ 2*Q) →
      (∀ r, ‖F r‖ ≤ κ*diSpectralBand T (r:ℝ)) →
      ‖Inner.inner ℂ (bandCoefficientVector (N:=1) one_pos U J a hJ)
        (complexContinuousCalculus (bandLaplacian (N:=1) one_pos U)
          (bandLaplacian_isSelfAdjoint (N:=1) one_pos U) F
          (bandCoefficientVector (N:=1) one_pos U M b hM))‖ ≤
        κ*Real.sqrt (C*(T^2+P)*((P+1)*T)^ε * ∑ n ∈ J, ‖a n‖^2) *
          Real.sqrt (C*(T^2+Q)*((Q+1)*T)^ε * ∑ n ∈ M, ‖b n‖^2) := by
  obtain ⟨C,hC,h⟩ := level_one_band_sieve hε
  refine ⟨C,hC,?_⟩
  intro P Q T U κ J M a b hJ hM F hP hQ hT hκ hj hm hF
  have hh := KuzOpp.weighted_cs (bandLaplacian (N:=1) one_pos U)
    (bandLaplacian_isSelfAdjoint (N:=1) one_pos U) F (diSpectralBand T)
    (diSpectralBand_measurable T) (fun r => (diSpectralBand_mem T r).1)
    (fun r => (diSpectralBand_mem T r).2) hκ
    (bandCoefficientVector (N:=1) one_pos U J a hJ) (bandCoefficientVector (N:=1) one_pos U M b hM)
    (Filter.Eventually.of_forall hF) (Filter.Eventually.of_forall hF)
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h P T U J a hJ hP hT hj)) hκ)
    (Real.sqrt_le_sqrt (h Q T U M b hM hQ hT hm)) (Real.sqrt_nonneg _) (mul_nonneg hκ (Real.sqrt_nonneg _)))

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Filter Complex Set BlueMod.CRK BlueMod.FI
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight
open scoped Topology ComplexConjugate
noncomputable section

def modulatedBandOperator {a b : ℝ} (g : WinTest a b) (v U : ℝ) :=
  complexContinuousCalculus (bandLaplacian (N:=1) one_pos U)
    (bandLaplacian_isSelfAdjoint (N:=1) one_pos U)
    (diTestProfile (operatorCoordinate (bandLaplacian (N:=1) one_pos U))
      (fun t => Complex.exp (I*v*t)*g.physical t))

def modulatedSignedSum {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v : ℝ)
    (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli 1 hn hm ha,
    conj (signedKl q.val m n) * ((1/(q.val:ℝ):ℝ) •
      (Complex.exp (I*v*ordinaryPhysicalArgument n m q)*g.physical (ordinaryPhysicalArgument n m q)))

private theorem vector_attach (U : ℝ) (J : Finset ℤ) (c : ℤ → ℂ) (hJ : ∀ j ∈ J, j ≠ 0) :
    bandCoefficientVector (N:=1) one_pos U J c hJ =
      ∑ j ∈ J.attach, c j • bandRadialCoefficient (N:=1) one_pos U j (hJ j j.2) := by
  classical
  rw [KuzOpp.bcv_eq_sum,← Finset.sum_attach J]
  apply Finset.sum_congr rfl
  intro j _
  rw [dif_pos (hJ j j.2)]

/-- A single spectral bilinear form for both finite signed-frequency sums
in (24). Each vector is the one bounded by the level-one large sieve. -/
theorem paired_modulated_trace {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v : ℝ)
    (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0) :
    Tendsto (fun k : ℕ =>
      Inner.inner ℂ (bandCoefficientVector (N:=1) one_pos (k:ℝ) M d (fun m hm => (hM m hm).ne))
        (modulatedBandOperator g v (k:ℝ)
          (bandCoefficientVector (N:=1) one_pos (k:ℝ) J c (fun n hn => (hJ n hn).ne')))) atTop
      (𝓝 (∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne)) := by
  classical
  let X (k : ℕ) (m : ↥M) := bandRadialCoefficient (N:=1) one_pos (k:ℝ) m (hM m m.2).ne
  let Y (k : ℕ) (n : ↥J) := bandRadialCoefficient (N:=1) one_pos (k:ℝ) n (hJ n n.2).ne'
  let V (k : ℕ) := bandCoefficientVector (N:=1) one_pos (k:ℝ) J c (fun n hn => (hJ n hn).ne')
  let op (k : ℕ) := modulatedBandOperator g v (k:ℝ)
  have row (m : ↥M) := KuzOpp.lin_tendsto J.attach (fun n : ↥J => c n)
    (fun k => X k m) op V Y (fun n : ↥J => modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne)
    (fun k => vector_attach (k:ℝ) J c _) (fun n _ => modulated_opposite_trace (hJ n n.2) (hM m m.2) ha g v)
  have expand (k : ℕ) : Inner.inner ℂ
      (bandCoefficientVector (N:=1) one_pos (k:ℝ) M d (fun m hm => (hM m hm).ne))
      (op k (V k)) = ∑ m ∈ M.attach, conj (d m)*Inner.inner ℂ (X k m) (op k (V k)) := by
    rw [vector_attach,sum_inner]
    apply Finset.sum_congr rfl
    intro m _
    rw [inner_smul_left]
  change Tendsto (fun k : ℕ => Inner.inner ℂ _ (op k (V k))) atTop _
  simp_rw [expand]
  exact tendsto_finsetSum M.attach (fun m _ => (row m).const_mul (conj (d m)))

end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Set Filter Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The complete spectral mass with a cubic tail, for either signed frequency vector. -/
theorem signed_soft_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P y U : ℝ) (J : Finset ℤ) (a : ℤ → ℂ)
      (hJ : ∀ n ∈ J, n ≠ 0), 0 < P → 1 ≤ y → (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) →
      (∫ r, rho y r ∂scalarMeasure (bandLaplacian (N:=1) one_pos U)
        (bandLaplacian_isSelfAdjoint (N:=1) one_pos U) (bandCoefficientVector (N:=1) one_pos U J a hJ))
      ≤ C*(y^2+P)*((P+1)*y)^ε * ∑ n ∈ J, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := fiSieve_sum' ε he
  refine ⟨32*C,by positivity,?_⟩
  intro P y U J a hJ hP hy hsize
  let A := ∑ n ∈ J, ‖a n‖^2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun n _ => by positivity)
  letI := specModel.finite 1 J a U
  have ht := dyadic_maass (specModel.μ 1 J a U) (K:=C*A) hy hP.le (mul_nonneg hC.le hA)
    he.le he' (show 1 ≤ P+1 by linarith) (fun T hT => by
      have hh := h 1 P T U J a one_pos hP hT (fun n hn => ⟨hJ n hn,hsize n hn⟩)
      simp only [Nat.cast_one,div_one,one_mul] at hh
      exact hh.trans_eq (by dsimp only [A]; ring))
  rw [KuzOpp.integral_band_scalar (N:=1) one_pos U _
    (bandCoefficientVector_projection one_pos U J a hJ) (measurable_rho y),
    ← KuzOpp.specModel_mu (R:=1) rfl one_pos J a hJ U]
  exact ht.trans_eq (by dsimp only [A]; ring)

set_option maxHeartbeats 1400000 in
private theorem simple_cs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    {l V y B : ℝ} (hl : 0 < l) (hc : ∀ x, ψ x ≠ 0 → l ≤ x ∧ x ≤ V) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (hk : ∀ t : ℝ, 3/16 ≤ t → ‖multOpp ψ t‖ ≤ B*rho y t)
    (u v : H) (hu : ∀ᵐ r : spectrum ℝ L ∂scalarMeasure L hL u, 3/16 ≤ (r:ℝ))
    (hv : ∀ᵐ r : spectrum ℝ L ∂scalarMeasure L hL v, 3/16 ≤ (r:ℝ)) :
    ‖Inner.inner ℂ u (complexContinuousCalculus L hL (diTestProfile (operatorCoordinate L) ψ) v)‖ ≤
      B*Real.sqrt (∫ r, rho y r ∂scalarMeasure L hL u)*Real.sqrt (∫ r, rho y r ∂scalarMeasure L hL v) := by
  have hh (r : spectrum ℝ L) (hr : 3/16 ≤ (r:ℝ)) :
      ‖diTestProfile (operatorCoordinate L) ψ r‖ ≤ B*rho y r := by
    rw [KuzOpp.diTestProfile_eq_multOpp (operatorCoordinate L) hψ hl hc r,KuzOpp.operatorCoordinate_apply]
    exact hk r hr
  exact KuzOpp.weighted_cs L hL _ (rho y) (measurable_rho y) (rho_nonneg hy) (rho_le_one hy)
    hB u v (hu.mono hh) (hv.mono hh)

set_option maxHeartbeats 1400000 in
/-- The whole modulated signed Kloosterman double sum is controlled by a
pointwise bound on one explicit Bessel multiplier on the spectral support. -/
theorem geometric_bound_of_multiplier {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v P Q y B : ℝ)
      (J M : Finset ℤ) (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0),
      0 < P → 0 < Q → 1 ≤ y → 0 ≤ B →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      (∀ r : ℝ, 3/16 ≤ r → ‖multOpp ((modulateWindow g v).physical) r‖ ≤ B*rho y r) →
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum ha g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
        B*Real.sqrt (C*(y^2+Q)*((Q+1)*y)^ε * ∑ m ∈ M, ‖d m‖^2) *
          Real.sqrt (C*(y^2+P)*((P+1)*y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨C,hC,h⟩ := signed_soft_sieve he he'
  refine ⟨C,hC,?_⟩
  intro a b ha g v P Q y B J M c d hJ hM hP hQ hy hB hj hm hkernel
  have hy0 : 0 ≤ y := by linarith
  have hn (n : ℤ) (h : n ∈ J) : n ≠ 0 := (hJ n h).ne'
  have hneg (n : ℤ) (h : n ∈ M) : n ≠ 0 := (hM n h).ne
  let ψ := (modulateWindow g v).physical
  have hψ : Continuous ψ := ((modulateWindow g v).physical_contDiff ha).continuous
  have Hψ : ψ = fun t : ℝ => Complex.exp (I*v*t)*g.physical t := funext (modulate_physical g v)
  apply le_of_tendsto' (paired_modulated_trace ha g v J M c d hJ hM).norm
  intro j
  have hh := simple_cs (bandLaplacian (N:=1) one_pos (j:ℝ)) (bandLaplacian_isSelfAdjoint (N:=1) one_pos (j:ℝ))
    ψ hψ ha (modulateWindow g v).physical_cut hy0 hB hkernel
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) M d hneg)
    (bandCoefficientVector (N:=1) one_pos (j:ℝ) J c hn)
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) M d hneg).mono (fun _ hr => hr.1))
    ((KuzOpp.bandCoefficientVector_selberg_support one_pos (j:ℝ) J c hn).mono (fun _ hr => hr.1))
  rw [Hψ] at hh
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h Q y j M d hneg hQ hy hm)) hB)
    (Real.sqrt_le_sqrt (h P y j J c hn hP hy hj)) (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

end
end DiAdditiveResearch.Signed
end

import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part035
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part015
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack58

section
namespace DiAdditiveResearch.Arithmetic
open Set Real
noncomputable section

/-- A dyadic pair touching the retained stationary set has small spectral scale
when the longitudinal smoothing width exceeds the square-root scale. -/
theorem retained_spectral_scale {M Δ T d H K : ℝ} {g i j : ℕ} {k l : ℤ}
    (hm : 0 ≤ M) (hΔ : 0 < Δ) (ht : 0 ≤ T) (hd : 0 ≤ d) (hg : 0 < g)
    (hH : 0 ≤ H) (hHk : H ≤ |(k:ℝ)|) (hK : 0 ≤ K) (hKl : K ≤ |(l:ℝ)|)
    (hs : retainedMode M Δ T g (i,j) k l) :
    2*Real.pi*Real.sqrt (d*H*K)/(2:ℝ)^i ≤
      128*Real.pi*Real.sqrt ((g:ℝ)*d*M)*T/Δ := by
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  have hA : 0 < A := by dsimp [A];positivity
  have hR : 0 < R := by dsimp [R];positivity
  have hgr : 0 < (g:ℝ)*R^2 := by positivity
  have h1 : |(l:ℝ)| *g*R^2 ≤ 64* |(k:ℝ)| *M :=
    (lt_of_not_ge (fun he => hs.1.2 (Or.inr (Or.inl he)))).le
  have h2 : Δ* |(k:ℝ)| ≤ 8*(g:ℝ)*A*R*T := (lt_of_not_ge hs.2).le
  have h3 : (Δ* |(k:ℝ)|)^2 ≤ (8*(g:ℝ)*A*R*T)^2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : Δ^2*(d*H*K) ≤ 4096*((g:ℝ)*d*M)*A^2*T^2 := by
    apply (mul_le_mul_iff_right₀ hgr).mp
    calc _ ≤ (g:ℝ)*R^2*(Δ^2*(d* |(k:ℝ)| * |(l:ℝ)|)) := by gcongr
         _ = Δ^2*d* |(k:ℝ)| *(|(l:ℝ)| *g*R^2) := by ring
         _ ≤ Δ^2*d* |(k:ℝ)| *(64* |(k:ℝ)| *M) := by gcongr
         _ = 64*d*M*(Δ* |(k:ℝ)|)^2 := by ring
         _ ≤ 64*d*M*(8*(g:ℝ)*A*R*T)^2 := by gcongr
         _ = _ := by ring
  have hx := Real.sq_sqrt (mul_nonneg (mul_nonneg hd hH) hK)
  have hy := Real.sq_sqrt (show 0 ≤ (g:ℝ)*d*M by positivity)
  have hsqr : (Δ*Real.sqrt (d*H*K))^2 ≤ (64*Real.sqrt ((g:ℝ)*d*M)*A*T)^2 := by
    calc _ = Δ^2*(d*H*K) := by rw [mul_pow,hx]
         _ ≤ _ := h4
         _ = _ := by simp only [mul_pow,hy];ring
  have hlin : Δ*Real.sqrt (d*H*K) ≤ 64*Real.sqrt ((g:ℝ)*d*M)*A*T :=
    le_of_sq_le_sq hsqr (by positivity)
  change 2*Real.pi*Real.sqrt (d*H*K)/A ≤ _
  rw [div_le_div_iff₀ hA hΔ]
  nlinarith only [mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2*Real.pi)]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section

theorem retained_modulation_lower {M Δ T H K x : ℝ} {g i j : ℕ} {k l : ℤ}
    (hm : 0 ≤ M) (ht : 0 ≤ T) (hg : 0 < g) (hx : M/2 ≤ x)
    (hH : 0 ≤ H) (hkH : |(k:ℝ)| ≤ 2*H) (hK : 0 ≤ K) (hlK : |(l:ℝ)| ≤ 2*K)
    (hs : retainedMode M Δ T g (i,j) k l) :
    T^2 ≤ 512*(H*K*x)/((g:ℝ)*((2:ℝ)^i)^2) := by
  let A := (2:ℝ)^i
  let R := (2:ℝ)^j
  let U := |(k:ℝ)| * M/((g:ℝ)*A*R)
  let V := |(l:ℝ)| * R/A
  have hA : 0 < A := by dsimp [A];positivity
  have hR : 0 < R := by dsimp [R];positivity
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  have hu : 0 ≤ U := by dsimp [U];positivity
  have hv : 0 ≤ V := by dsimp [V];positivity
  have h1 : |(l:ℝ)| *g*R^2 ≤ 64*|(k:ℝ)| *M :=
    (lt_of_not_ge (fun he => hs.1.2 (Or.inr (Or.inl he)))).le
  have h2 : |(k:ℝ)| *M ≤ 18*|(l:ℝ)| *g*R^2 :=
    (lt_of_not_ge (fun he => hs.1.2 (Or.inr (Or.inr he)))).le
  have huv : U ≤ 18*V := by dsimp [U,V];field_simp [hA.ne',hR.ne',hg'.ne'];nlinarith only [h2]
  have hvu : V ≤ 64*U := by dsimp [U,V];field_simp [hA.ne',hR.ne',hg'.ne'];nlinarith only [h1]
  have hb : (max U V)^2 ≤ 64*U*V := by
    rcases le_total U V with h|h
    · rw [max_eq_right h];nlinarith only [mul_le_mul_of_nonneg_right hvu hv]
    · rw [max_eq_left h];nlinarith only [mul_le_mul_of_nonneg_left huv hu,mul_nonneg hu hv]
  have htmax : T ≤ max U V := hs.1.1.le
  have h0 := (pow_le_pow_left₀ ht htmax 2).trans hb
  have hbase : U*V = |(k:ℝ)| * |(l:ℝ)| *M / ((g:ℝ)*A^2) := by
    dsimp [U,V];field_simp [hA.ne',hR.ne',hg'.ne'] <;> ring
  calc T^2 ≤ 64*(U*V) := by simpa only [mul_assoc] using h0
       _ = (64*(|(k:ℝ)| * |(l:ℝ)| *M))/((g:ℝ)*A^2) := by rw [hbase];ring
       _ ≤ _ := by
         apply div_le_div_of_nonneg_right _ (by positivity)
         have e := mul_le_mul (mul_le_mul hkH hlK (abs_nonneg _) (by positivity)) (show M ≤ 2*x by linarith)
           hm (by positivity)
         nlinarith only [e]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Filter Complex Set
open BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.DoubleHeight
open scoped Topology ContDiff ComplexConjugate

noncomputable section

set_option maxHeartbeats 1400000 in
/-- Insert the physical oscillation exp(i v t) in the logarithmic coordinates
of the published compact-window trace formula. -/
def modulateWindow {a b : ℝ} (g : WinTest a b) (v : ℝ) : WinTest a b where
  profile u := Complex.exp (I * v * Real.exp u) * g.profile u
  smooth := by
    have he : ContDiff ℝ ∞ (fun u : ℝ => (Real.exp u : ℂ)) := Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
    have hf : ContDiff ℝ ∞ (fun u : ℝ => (I*(v:ℂ))*(Real.exp u : ℂ)) := contDiff_const.mul he
    exact hf.cexp.mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (fun hz => hu (by change _ * g.profile u = 0; rw [hz,mul_zero]))

set_option maxHeartbeats 1400000 in
theorem modulate_physical {a b : ℝ} (g : WinTest a b) (v : ℝ) (t : ℝ) :
    (modulateWindow g v).physical t = Complex.exp (I*v*t) * g.physical t := by
  by_cases h : 0 < t
  · simp only [WinTest.physical,if_pos h,modulateWindow,Real.exp_log h]
  · simp [WinTest.physical,h]

set_option maxHeartbeats 1400000 in
theorem signed_sum_blue (q : ℕ) [NeZero q] (n m : ℤ) :
    Erdos287.Kloosterman.sum q (n:ZMod q) (m:ZMod q) = signedKl q m n := by
  rw [signedKl_eq_complete,
    Conjectures.SieveParity.KloostermanGeneralWeilBound_aux.completeKloosterman_eq_sum_units]
  rfl

set_option maxHeartbeats 1400000 in
/-- At level one, an arbitrary linear oscillation in the physical argument
is paired with the opposite-sign Kloosterman sum and its compact cutoff. -/
theorem modulated_opposite_trace {n m : ℤ} (hn : 0 < n) (hm : m < 0)
    {a b : ℝ} (ha : 0 < a) (g : WinTest a b) (v : ℝ) :
    Tendsto (fun j : ℕ => Inner.inner ℂ (bandRadialCoefficient (N:=1) one_pos (j:ℝ) m hm.ne)
      (complexContinuousCalculus (bandLaplacian (N:=1) one_pos (j:ℝ))
        (bandLaplacian_isSelfAdjoint (N:=1) one_pos (j:ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (N:=1) one_pos (j:ℝ)))
          (fun t : ℝ => Complex.exp (I*v*t)*g.physical t))
        (bandRadialCoefficient (N:=1) one_pos (j:ℝ) n hn.ne'))) atTop
      (𝓝 (∑ q ∈ ordinaryPhysicalModuli 1 hn.ne' hm.ne ha,
        conj (signedKl q.val m n) * ((1/(q.val:ℝ):ℝ) •
          (Complex.exp (I*v*ordinaryPhysicalArgument n m q)*g.physical (ordinaryPhysicalArgument n m q))))) := by
  have h := nAtiveDI_ordinary_opposite_trace_win (N:=1) one_pos hn hm ha (modulateWindow g v)
  have he : (modulateWindow g v).physical = fun t : ℝ => Complex.exp (I*v*t)*g.physical t :=
    funext (modulate_physical g v)
  simpa only [ordinaryPhysicalGeometricSum,he,signed_sum_blue] using h

end
end DiAdditiveResearch.Signed
end

import Conjectures.LogRank.SzProduct.TraceBasic

/- Song–Zhang, Lemma 3.13, equations (48)–(54). Only the trace consequence
of the nuclear norm estimate (7) is needed for a square coefficient list. -/
namespace SZC.Trace

open Matrix Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for the error term and the trace analogue of (52). -/
lemma residual {S R E : Matrix ι ι ℝ} (hs1 : hs S = 1) (hr : E * S = R) :
    hs R ≤ hs E ∧ trace R ^ 2 ≤ hs E := by
  rw [← hr]
  exact ⟨(hs_mul E S).trans_eq (by rw [hs1, mul_one]),
    (trace_mul_sq E S).trans_eq (by rw [hs1, mul_one])⟩

lemma trace_gap (Z B : Matrix ι ι ℝ) {e : ℝ} (h : trace (Z-B)^2 ≤ e) :
    trace Z ^ 2 ≤ 2 * trace B ^ 2 + 2 * e := by
  rw [trace_sub] at h
  linarith only [h, sq_nonneg (trace Z - 2 * trace B)]

/-- Bound the term in (50) without operator monotonicity of the square root. -/
lemma weighted {Z B T : Matrix ι ι ℝ} {d z : ℝ}
    (ht : T.PosSemidef) (hd : 0 ≤ d)
    (hZ : hs Z ≤ z) (hT : hs (Z*T) ≤ d*z)
    (her : hs (Z-B) ≤ hs ((Z-B)*T)) :
    trace (T * (Bᵀ * B)) ≤ 2 * Real.sqrt d * z + 2 * hs ((Z-B)*T) := by
  have hz := (hs_nonneg Z).trans hZ
  have l : quad T Z ≤ Real.sqrt d * z := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd]
    refine (quad_sq T Z).trans ?_
    rw [sq z, ← mul_assoc]
    exact mul_le_mul hT hZ (hs_nonneg _) (by positivity)
  have r : quad T (Z-B) ≤ hs ((Z-B)*T) := by
    refine le_of_sq_le_sq ?_ (hs_nonneg _)
    rw [sq (hs _)]
    exact (quad_sq T (Z-B)).trans (mul_le_mul_of_nonneg_left her (hs_nonneg _))
  have hs := quad_sub ht Z (Z-B)
  rw [sub_sub_cancel] at hs
  rw [← quad_eq]
  linarith only [l,r,hs]

lemma size_bounds {n k d : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hk2 : k^2 ≤ n) (hd : 0 ≤ d) (hdn : d ≤ n+1) :
    1 ≤ n/k ∧ Real.sqrt d ≤ 2 * (n/k) ∧ d/k ≤ 2 * (n/k) := by
  have hk' : k ≤ n := by
    refine le_of_sq_le_sq ?_ (by linarith only [hn])
    nlinarith only [hk2,hn]
  have dd : d ≤ 2*n := by linarith only [hdn,hn]
  have hq : 1 ≤ n/k := by rw [le_div_iff₀ hk]; simpa using hk'
  refine ⟨hq, ?_, ?_⟩
  · have rt : Real.sqrt d * k ≤ 2*n := by
      refine le_of_sq_le_sq ?_ (by linarith only [hn])
      rw [mul_pow,Real.sq_sqrt hd]
      have h := mul_le_mul dd hk2 (sq_nonneg _) (by linarith only [hn])
      nlinarith only [h, sq_nonneg n]
    rw [← mul_div_assoc,le_div_iff₀ hk]
    exact rt
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right dd hk.le

lemma last_step {n k d z b e u v w : ℝ}
    (hn : 1 ≤ n) (hk : 0 < k) (hk2 : k^2 ≤ n)
    (hd : 0 ≤ d) (hdn : d ≤ n+1) (hz : 0 ≤ z)
    (h7 : b^2 ≤ 10^5 * (4*n/k * u + v + d*w))
    (h49 : u ≤ 4*z) (h50 : v ≤ 2*Real.sqrt d*z + 2*e)
    (h51 : w ≤ z/k) (h52 : z^2 ≤ 2*b^2 + 2*e) (h54 : e ≤ z) :
    z ≤ 10^8 * n/k := by
  rcases hz.eq_or_lt with hz | hz
  · rw [← hz]
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) hk.le
  obtain ⟨hq,hs,ht⟩ := size_bounds hn hk hk2 hd hdn
  have h₀ : z ≤ (n/k)*z := by simpa using mul_le_mul_of_nonneg_right hq hz.le
  have h₁ : 4*n/k * u ≤ 16 * (n/k)*z := by
    have h := mul_le_mul_of_nonneg_left h49 (show 0 ≤ 4*n/k by
      have hn' : 0 < n := by linarith only [hn]
      positivity)
    exact h.trans_eq (by ring)
  have h₂ : v ≤ 6 * (n/k)*z := by
    linarith only [mul_le_mul_of_nonneg_right hs hz.le,h50,h54,h₀]
  have h₃ : d*w ≤ 2 * (n/k)*z := by
    calc
      _ ≤ d * (z/k) := mul_le_mul_of_nonneg_left h51 hd
      _ = (d/k)*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht hz.le
  have h53 : b^2 ≤ 10^5 * 24 * (n/k)*z := by
    linarith only [h7,h₁,h₂,h₃]
  rw [mul_div_assoc]
  apply le_of_mul_le_mul_right _ hz
  linarith only [h₀,h53,h52,h54,hz]

/-- Equation (7) applied to the list selected in (48), in the weakened
form where only the trace of B is retained on the left. -/
def traceEstimate (n k d : ℝ) (T J B : Matrix ι ι ℝ) (A : ι → Matrix ι ι ℝ) : Prop :=
  trace B ^ 2 ≤ 10^5 *
    (4*n/k * hs B + trace (T * (Bᵀ * B)) + d * ∑ i, trace (A i * J * A i))

variable [DecidableEq ι]

/-- From the budget (48) and simultaneous estimate (7) to the desired trace bound.
Here S is the singular-value matrix and T its inverse. -/
theorem bound {n k d : ℝ} (hn : 1 ≤ n) (hk : 0 < k) (hk2 : k^2 ≤ n)
    (hd : 0 < d) (hdn : d ≤ n+1)
    {S T J W Z B : Matrix ι ι ℝ} {A : ι → Matrix ι ι ℝ}
    (hs1 : hs S = 1) (hinv : T * S = 1) (ht : T.PosSemidef) (hj : J.PosSemidef)
    (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (ha : ∀ i, (A i)ᵀ = A i)
    (h7 : traceEstimate n k d T J B A)
    (h48 : hs (Z*W) + k * (∑ i, hs (W*A i*W)) + n^10 * hs ((Z-B)*T) ≤ trace Z) :
    trace Z ≤ 10^8 * n/k := by
  have hts : Tᵀ = T := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ht.isHermitian.eq
  have hz0 := hs_nonneg (Z*W)
  have ht0 : 0 ≤ ∑ i, hs (W*A i*W) := sum_nonneg fun i _ => hs_nonneg _
  have hk0 := mul_nonneg hk.le ht0
  have he0 := hs_nonneg ((Z-B)*T)
  have hn10 := one_le_pow₀ hn (n := 10)
  have he1 : hs ((Z-B)*T) ≤ n^10 * hs ((Z-B)*T) :=
    le_mul_of_one_le_left he0 hn10
  have h54 : hs ((Z-B)*T) ≤ trace Z := by linarith only [h48,he1,hz0,hk0]
  have hb : hs (Z*W) ≤ trace Z := by linarith only [h48,hk0,he0,he1]
  obtain ⟨hZ,hT,_⟩ := hs_mono hd hts hj hw hw2 Z
  obtain ⟨her, htr⟩ := residual (R:=Z-B) (E:=(Z-B)*T) hs1
    (by rw [Matrix.mul_assoc,hinv,Matrix.mul_one])
  have h49 : hs B ≤ 4 * trace Z := by
    have hs := hs_sub Z (Z-B)
    rw [sub_sub_cancel] at hs
    linarith only [hs,hZ,hb,her,h54]
  have h50 := weighted ht hd.le (hZ.trans hb)
    (hT.trans (mul_le_mul_of_nonneg_left hb hd.le)) her
  have h51 : (∑ i, trace (A i * J * A i)) ≤ trace Z / k := by
    refine (sum_le_sum fun i _ => tensor_le hd hts hj hw hw2 (A i) (ha i)).trans ?_
    rw [le_div_iff₀ hk, mul_comm]
    linarith only [h48,hz0,he0,he1]
  exact last_step hn hk hk2 hd.le hdn (he0.trans h54) h7 h49 h50 h51
    (trace_gap Z B htr) h54

end
end SZC.Trace

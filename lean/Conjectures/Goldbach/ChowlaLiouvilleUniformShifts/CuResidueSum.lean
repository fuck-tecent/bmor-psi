import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueKernel

/-! Bounds for the two multiplicative waves, following the additive phase estimate
in Goldbach-Proofs, ChowlaTypicalLiouvilleCancellation.lean (Apache-2.0). -/

open Finset MeasureTheory Complex
open scoped BigOperators Classical
noncomputable section
namespace CU.MA

private theorem norm_wave_le (a b c : ℕ) (t : ℝ) :
    ‖((a:ℂ) * b * c) ^ ((t:ℂ) * Complex.I)‖ ≤ 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  refine (Complex.norm_cpow_le _ _).trans ?_
  rw [Complex.natCast_arg]
  simp

theorem ph_norm (h : ℕ) (j : ℤ) (q j_arc : ℕ) (ω t u : ℝ) (a b m n r s : ℕ) :
    ‖ph h j q j_arc ω t u a b m n r s‖ ≤ 1 := by
  have he (x : ℝ) : ‖GoldbachVaughan.eC x‖ = 1 := by
    unfold GoldbachVaughan.eC
    rw [Complex.norm_exp]
    simp
  unfold ph
  split
  · simp only [norm_mul, norm_star, he, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_wave_le a r s (t-u))).trans
      (norm_wave_le b m n t)
  · simp

theorem cTerm_ph_continuous {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h Z : ℕ) (j : ℤ) (q j_arc : ℕ) (ω : ℝ) (β : ℕ → ℂ) (a b : ℕ)
    {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    Continuous (fun p : ℝ × ℝ =>
      cTerm P h Z j β a b m n r s * ph h j q j_arc ω p.2 p.1 a b m n r s) := by
  by_cases hc : cTerm P h Z j β a b m n r s = 0
  · simp only [hc,zero_mul]
    exact continuous_const
  have ha : GoldbachVaughan.jv j a ≠ 0 := by intro he; exact hc (by simp [cTerm,he])
  have hb : GoldbachVaughan.jv j b ≠ 0 := by intro he; exact hc (by simp [cTerm,he])
  have hap : 0 < a := Nat.cast_pos.mp ((by positivity : 0 < (2:ℝ)^j).trans (GoldbachVaughan.q0v ha).2.1)
  have hbp : 0 < b := Nat.cast_pos.mp ((by positivity : 0 < (2:ℝ)^j).trans (GoldbachVaughan.q0v hb).2.1)
  unfold ph
  split
  · simp_rw [Complex.cpow_def_of_ne_zero (show (b:ℂ)*m*n ≠ 0 from mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hbp.ne') (Nat.cast_ne_zero.mpr hm.ne')) (Nat.cast_ne_zero.mpr hn.ne')),
      Complex.cpow_def_of_ne_zero (show (a:ℂ)*r*s ≠ 0 from mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hap.ne') (Nat.cast_ne_zero.mpr hr.ne')) (Nat.cast_ne_zero.mpr hs.ne'))]
    fun_prop
  · exact continuous_const

private lemma slice_continuous (G : ℝ → ℝ → ℂ)
    (hc : Continuous (Function.uncurry G)) (u : ℝ) : Continuous (G u) := by
  have hf : Continuous (fun t : ℝ => (u, t)) := continuous_const.prodMk continuous_id
  have h := hc.comp hf
  exact h

/- Common majorant for the finite sum in the order of integration used in
   Goldbach-Proofs, MoebiusShiftedPrimesSubexpShift.lean, q72_char_mellin_bound. -/
set_option maxHeartbeats 800000 in
private lemma sum_integral_pair {ι : Type} (S : Finset ι) (F : ι → ℝ → ℝ → ℂ)
    (B : ι → ℝ) (hF : ∀ i ∈ S, Continuous (fun x : ℝ × ℝ => F i x.2 x.1) ∧
      ∀ t u : ℝ, ‖F i t u‖ ≤ B i)
    {D R : ℝ} (hD : 0 < D) (hR : 1 ≤ R) (ω : ℝ) :
    (∑ i ∈ S, ∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * F i t u) =
      ∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * ∑ i ∈ S, F i t u := by
  obtain ⟨C, _, hdec⟩ := residueKernel_decay
  let A (i : ι) := C * (1 / R) * (1 + |ω|)^4 * B i
  let K (i : ι) (u t : ℝ) := residueKernel D R ω t u * F i t u
  have hKcont : ∀ i ∈ S, Continuous (Function.uncurry (K i)) :=
    fun i hi => (residueKernel_continuous hD hR ω).mul (hF i hi).1
  have hKbd : ∀ i ∈ S, ∀ u t : ℝ, ‖K i u t‖ ≤ (A i * w 1 u) * w R t := by
    intro i hi u t
    dsimp only [K, A]
    rw [norm_mul]
    calc _ ≤ C * (1/R) * (1 + |ω|)^4 * w R t * w 1 u * B i :=
            mul_le_mul (hdec hD hR ω t u) ((hF i hi).2 t u) (norm_nonneg _)
              ((norm_nonneg _).trans (hdec hD hR ω t u))
        _ = _ := by ring
  have hi_t : ∀ i ∈ S, ∀ u : ℝ, Integrable (K i u) volume := by
    intro i hi u
    have hc := slice_continuous (K i) (hKcont i hi) u
    exact ((w_integrable hR).const_mul (A i * w 1 u)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (hKbd i hi u))
  have hi_u : ∀ i ∈ S, Integrable (fun u : ℝ => ∫ t : ℝ, K i u t) volume := by
    intro i hi
    refine (((w_integrable le_rfl).const_mul (A i)).mul_const (∫ t : ℝ, w R t)).mono'
      (hKcont i hi).aestronglyMeasurable.integral_prod_right' ?_
    refine Filter.Eventually.of_forall fun u => ?_
    calc ‖∫ t : ℝ, K i u t‖ ≤ ∫ t : ℝ, A i * w 1 u * w R t :=
            norm_integral_le_of_norm_le ((w_integrable hR).const_mul _)
              (Filter.Eventually.of_forall (hKbd i hi u))
        _ = _ := MeasureTheory.integral_const_mul _ _
  rw [← integral_finsetSum S hi_u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_finsetSum S (f := fun i => K i u) (fun i hi => hi_t i hi u)]
  simp only [K, Finset.mul_sum]

abbrev ResidueIndex := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def residueBox (A : Finset ℕ) (M N : ℕ) : Finset ResidueIndex :=
  A ×ˢ (A ×ˢ (Ioc M (2*M) ×ˢ (Ioc N (2*N) ×ˢ (Ioc M (2*M) ×ˢ Ioc N (2*N)))))

def sampleResidue (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (x : ResidueIndex) : ℂ :=
  f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

set_option maxHeartbeats 800000 in
theorem residue_box_separate {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (j : ℤ) {R : ℝ} (hR_eq : R = (M:ℝ) * N / h) (hR : 1 ≤ R)
    (β : ℕ → ℂ) (q j_arc : ℕ) (ω : ℝ) (A : Finset ℕ) :
    (∑ x ∈ residueBox A M N, sampleResidue (cTerm P h Z j β) x *
      sampleResidue (residueRaw h ((2:ℝ)^j) q j_arc ω) x) =
    ∫ u : ℝ, ∫ t : ℝ, residueKernel ((2:ℝ)^j * ((M:ℝ)*N)) R ω t u *
      (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        ∑ r ∈ Ioc M (2*M), ∑ s ∈ Ioc N (2*N),
          cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s) := by
  let F := fun (x : ResidueIndex) (t u : ℝ) =>
    sampleResidue (cTerm P h Z j β) x * sampleResidue (ph h j q j_arc ω t u) x
  have hD : 0 < (2:ℝ)^j * ((M:ℝ)*N) := by
    have : 0 < M := hM
    have : 0 < N := hN
    positivity
  have hcomm := sum_integral_pair (residueBox A M N) F
    (fun x => ‖sampleResidue (cTerm P h Z j β) x‖)
    (by
      rintro ⟨a,b,m,n,r,s⟩ hx
      simp only [residueBox, mem_product] at hx
      obtain ⟨_, _, hm, hn, hr, hs⟩ := hx
      constructor
      · exact cTerm_ph_continuous P h Z j q j_arc ω β a b
          (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
          (Nat.zero_lt_of_lt (mem_Ioc.mp hr).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1)
      · intro t u
        dsimp only [F, sampleResidue]
        exact (norm_mul _ _).trans_le
          (mul_le_of_le_one_right (norm_nonneg _) (ph_norm h j q j_arc ω t u a b m n r s)))
    hD hR ω
  refine Eq.trans ?_ (hcomm.trans ?_)
  · refine sum_congr rfl ?_
    rintro ⟨a,b,m,n,r,s⟩ hx
    simp only [residueBox, mem_product] at hx
    obtain ⟨_, _, hm, hn, hr, hs⟩ := hx
    exact residue_separate P hh hM hN j hR_eq hR β q j_arc ω a b hm hn hr hs
  · simp only [residueBox, Finset.sum_product, F, sampleResidue]

end CU.MA
end

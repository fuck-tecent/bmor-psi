import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueRaw
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuBiwaveDefs
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWtInt

/- Adapted from Goldbach-Proofs, Apache-2.0,
   MoebiusShiftedPrimesSubexpShift.lean, G2D_hat_separation and qfx_subexp_inst.
   We keep the two waves on arbitrary residue classes rather than restricting to units. -/

open Finset MeasureTheory Complex
open scoped BigOperators Classical

noncomputable section
namespace CU.MA

def residueKernel (D R ω t u : ℝ) : ℂ :=
  GoldbachSubexp.G2D_hat GoldbachMod8a.q5e R ω t u *
    ((D : ℂ) ^ (-(u : ℂ) * Complex.I))

theorem residueKernel_continuous {D R : ℝ} (hD : 0 < D) (hR : 1 ≤ R) (ω : ℝ) :
    Continuous (fun p : ℝ × ℝ => residueKernel D R ω p.2 p.1) := by
  have hH := GoldbachSubexp.H2D_hat_continuous
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx) hR ω
  have hlin : Continuous (fun p : ℝ × ℝ => (p.2 / (2 * Real.pi * R), p.1 / (2 * Real.pi))) :=
    (continuous_snd.div_const _).prodMk (continuous_fst.div_const _)
  have hpow : Continuous (fun p : ℝ × ℝ => (D : ℂ) ^ (-(p.1 : ℂ) * Complex.I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hD.ne' : (D : ℂ) ≠ 0)]
    fun_prop
  exact (continuous_const.mul (hH.comp hlin)).mul hpow

theorem residueKernel_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ {D R : ℝ}, 0 < D → 1 ≤ R → ∀ ω t u : ℝ,
      ‖residueKernel D R ω t u‖ ≤
        C * (1 / R) * (1 + |ω|)^4 * w R t * w 1 u := by
  obtain ⟨C, hC, hdec⟩ := GoldbachSubexp.G2D_hat_decay
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx)
  refine ⟨C, hC, fun {D R} hD hR ω t u => ?_⟩
  unfold residueKernel w
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hD]
  simpa only [Complex.mul_I_re, neg_im, ofReal_im, neg_zero, Real.rpow_zero, mul_one]
    using (show ‖GoldbachSubexp.G2D_hat GoldbachMod8a.q5e R ω t u‖ *
        D ^ (-(u : ℂ) * Complex.I).re ≤
      C * (1 / R) * (1 + |ω|)^4 * (1 + |t| / (2 * Real.pi * R)) ^ (-(2:ℝ)) *
        (1 + |u| / (2 * Real.pi)) ^ (-(2:ℝ)) from by
      simpa [Complex.mul_I_re] using hdec hR ω t u)

private lemma product_bounds {M N b m n : ℕ} {j : ℤ}
    (hb : GoldbachVaughan.jv j b ≠ 0) (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N)) :
    let D := (2:ℝ)^j * ((M:ℝ)*N)
    D ≤ ((b*m*n:ℕ):ℝ) ∧ ((b*m*n:ℕ):ℝ) ≤ 16 * D := by
  intro D
  have h := GoldbachVaughan.q0v hb
  have hm₁ : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).1.le
  have hm₂ : (m:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).2
  have hn₁ : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1.le
  have hn₂ : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
  dsimp only [D]
  push_cast
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul h.2.1.le hm₁ (by positivity) (by positivity)) hn₁
      (by positivity) (by positivity)
  · calc (b:ℝ) * m * n ≤ (4*(2:ℝ)^j) * (2*M) * (2*N) :=
          mul_le_mul (mul_le_mul h.2.2.le hm₂ (by positivity) (by positivity)) hn₂
            (by positivity) (by positivity)
      _ = _ := by ring

lemma residue_products {k : ℕ} {P : GoldbachQuasiRh.PrimePoolData k}
    {h Z : ℕ} {j : ℤ} {β : ℕ → ℂ} {a b m n r s : ℕ}
    (hc : cTerm P h Z j β a b m n r s ≠ 0) :
    GoldbachVaughan.jv j a ≠ 0 ∧ GoldbachVaughan.jv j b ≠ 0 := by
  constructor <;> intro hz <;> apply hc <;> simp [cTerm, hz]

set_option maxHeartbeats 800000 in
theorem residue_separate {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    {h M N Z : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (j : ℤ) {R : ℝ} (hR_eq : R = (M:ℝ) * N / h) (hR : 1 ≤ R)
    (β : ℕ → ℂ) (q j_arc : ℕ) (ω : ℝ) (a b : ℕ) {m n r s : ℕ}
    (hm : m ∈ Ioc M (2*M)) (hn : n ∈ Ioc N (2*N))
    (hr : r ∈ Ioc M (2*M)) (hs : s ∈ Ioc N (2*N)) :
    cTerm P h Z j β a b m n r s * residueRaw h ((2:ℝ)^j) q j_arc ω a b m n r s =
      ∫ u : ℝ, ∫ t : ℝ, residueKernel ((2:ℝ)^j * ((M:ℝ)*N)) R ω t u *
        (cTerm P h Z j β a b m n r s * ph h j q j_arc ω t u a b m n r s) := by
  by_cases hc : cTerm P h Z j β a b m n r s = 0
  · simp [hc]
  obtain ⟨ha,hb⟩ := residue_products hc
  obtain ⟨h1l, h1u⟩ := product_bounds hb hm hn
  obtain ⟨h2l, h2u⟩ := product_bounds ha hr hs
  have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hden : (2:ℝ)^j * ((M:ℝ)*N) / R = (h:ℝ) * (2:ℝ)^j := by
    rw [hR_eq]; field_simp
  have hsep := GoldbachSubexp.G2D_hat_separation
    (GoldbachMod8a.qod ⊤) (fun x hx => GoldbachMod8a.q8j hx)
    (ω := ω) hR (by positivity) (by positivity) h1l h1u h2l h2u
  have hsub : ((b*m*n:ℕ):ℝ) - ((a*r*s:ℕ):ℝ) =
      (((b*m*n:ℤ) - (a*r*s:ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hden, hsub, ← mul_div_assoc, ← div_mul_eq_mul_div, neg_div] at hsep
  change GoldbachMod8a.q5e _ * GoldbachVaughan.eC _ = _ at hsep
  by_cases he : (b * m * n) % h = (a * r * s) % h
  · simp only [residueRaw, ph, he, ↓reduceIte]
    rw [hsep, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast, ← star_wave (a*r*s) t u]
    simp only [Nat.cast_mul, residueKernel]
    ring
  · simp [residueRaw, ph, he]

end CU.MA
end

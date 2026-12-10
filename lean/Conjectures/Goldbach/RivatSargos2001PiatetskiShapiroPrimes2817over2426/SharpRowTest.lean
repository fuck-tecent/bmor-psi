import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SargosLong
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhysicalModeRow

/-! Translation of the sharp fifth derivative test to actual finite rows. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section
open scoped Classical

/-- Any natural closed interval, including a singleton or a zero left endpoint,
obeys the sharp two-term fifth derivative test at every positive scale. -/
theorem shifted_sargos_fifth {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l r : ℕ}, l ≤ r → ∀ {lam : ℝ}, 0 < lam → ∀ f : ℝ → ℝ,
      (∀ x ∈ Set.Icc (l:ℝ) (r:ℝ), ContDiffAt ℝ 5 f x) →
      (∀ x ∈ Set.Icc (l:ℝ) (r:ℝ), |iteratedDeriv 5 f x| ∈ Set.Icc lam (A*lam)) →
      let M := (r:ℝ)-l+1
      ‖∑ n ∈ Icc l r,eK (f n)‖ ≤ C*M^ε*(M*lam^(7/192:ℝ)+lam^(-(77/192:ℝ))) := by
  obtain ⟨B,hB,hm⟩ := sargos_fifth_lemma10 hA (by positivity : 0 < ε/4)
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left .. 
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro l r hlr lam hl f hf h5
  let M := r-l+1
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hcast : (M:ℝ)=(r:ℝ)-l+1 := by simp [M,Nat.cast_sub hlr]
  have hpow : 1 ≤ (M:ℝ)^ε := Real.one_le_rpow hMr hε.le
  have hCpow : 1 ≤ C*(M:ℝ)^ε := one_le_mul_of_one_le_of_one_le hC hpow
  dsimp only
  rw [←hcast]
  have htriv : ‖∑ n ∈ Icc l r,eK (f n)‖ ≤ (M:ℝ) := by
    apply (norm_sum_le _ _).trans
    simp only [eK_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    exact_mod_cast (show r+1-l ≤ M by dsimp [M]; omega)
  by_cases hl1 : lam ≤ 1
  · by_cases he : l=r
    · have hMeq : M=1 := by simp [M,he]
      have htail := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num : -(77/192:ℝ) ≤ 0)
      have hbr : 1 ≤ (M:ℝ)*lam^(7/192:ℝ)+lam^(-(77/192:ℝ)) := by
        linarith only [htail,show 0 ≤ (M:ℝ)*lam^(7/192:ℝ) by positivity]
      apply htriv.trans
      simpa only [hMeq,Nat.cast_one] using one_le_mul_of_one_le_of_one_le hCpow hbr
    have hlen : (1:ℝ) < M := by exact_mod_cast (show 1 < M by dsimp [M]; omega)
    let s := (l:ℝ)-1
    let g := fun x : ℝ => f (s+x)
    have hbox (x : ℝ) (hx : x ∈ Set.Icc 1 (M:ℝ)) : s+x ∈ Set.Icc (l:ℝ) (r:ℝ) := by
      dsimp [s]
      constructor <;> linarith only [hx.1,hx.2,hcast]
    have hreg (x : ℝ) (hx : x ∈ Set.Icc 1 (M:ℝ)) : ContDiffAt ℝ 5 g x := by
      have hshift : ContDiffAt ℝ 5 (fun w : ℝ => s+w) x := by fun_prop
      exact (hf _ (hbox x hx)).comp x hshift
    have hd (x : ℝ) (hx : x ∈ Set.Icc 1 (M:ℝ)) :
        |iteratedDerivWithin 5 g (Set.Icc 1 (M:ℝ)) x| ∈ Set.Icc lam (A*lam) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlen) (hreg x hx) hx]
      dsimp only [g]
      rw [iteratedDeriv_comp_const_add]
      exact h5 _ (hbox x hx)
    have hsum : (∑ n ∈ Icc l r,eK (f n))=fifthSum M g := by
      unfold fifthSum
      apply sum_bij (fun n _ => n-l+1)
      · intro n hn
        have h := mem_Icc.mp hn
        exact mem_Ioc.mpr ⟨by omega,by dsimp [M]; omega⟩
      · intro n hn m hm he
        have h₁ := mem_Icc.mp hn
        have h₂ := mem_Icc.mp hm
        omega
      · intro j hj
        have h := mem_Ioc.mp hj
        refine ⟨l+(j-1),mem_Icc.mpr ⟨by omega,by dsimp [M] at h; omega⟩,by omega⟩
      · intro n hn
        have h := (mem_Icc.mp hn).1
        dsimp [g,s]
        rw [Nat.cast_add,Nat.cast_sub h,Nat.cast_one]
        congr 2
        ring
    rw [hsum]
    have hh := hm hl hl1 hM (fun x hx => (hreg x hx).contDiffWithinAt) hd
    rw [show 4*(ε/4)=ε by ring] at hh
    apply hh.trans
    gcongr
    exact le_max_right 1 B
  · have hfirst := Real.one_le_rpow (le_of_not_ge hl1) (by norm_num : 0 ≤ (7/192:ℝ))
    have hbr : (M:ℝ) ≤ (M:ℝ)*lam^(7/192:ℝ)+lam^(-(77/192:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg M : 0 ≤ (M:ℝ)),
        Real.rpow_nonneg hl.le (-(77/192:ℝ))]
    exact htriv.trans (hbr.trans (le_mul_of_one_le_left
      ((Nat.cast_nonneg M).trans hbr) hCpow))

end
end RivatSargos2001

/-! The sharp fifth derivative estimate for physical stationary modes on primitive rows. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section
open scoped Classical

/-- A physical stationary mode on an actual primitive integer row, with the
sharp long-interval exponent, arbitrary affine frequency twist, any natural
endpoints in the dyadic range and every positive fifth-derivative scale. -/
theorem rs_mode_row_sharp {γ η : ℝ} (hg : 0 < γ) (hg1 : γ < 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {a b h k N l t : ℕ} {ν : ℤ} (p : ℕ × ℕ) (ξ θ : ℝ),
    let m := (a:ℝ)/b
    let r := (rowIndex a b p:ℝ)/b
    let A := rsModeCoefficient γ ν
    let lam := (b:ℝ)^5*(|A| * (rowAmplitude γ k m N r)^(1-γ)⁻¹/(N:ℝ)^5)*γ^(1-γ)⁻¹
    let W := (t:ℝ)-l+1
    0 < a → 0 < b → 0 < h → 0 < k → 0 < N → ν < 0 → 0 < r →
    ((h:ℝ)/k)^γ⁻¹=m+θ → r/(m*N)<ε → |θ*N/r|<ε →
    l ≤ t → (N:ℝ)≤p.1+b*(l:ℝ) → (p.1:ℝ)+b*(t:ℝ)≤2*N →
    ‖∑ j ∈ Icc l t, modePhase γ (frequencyGap γ ((h,k),rowPoint a b p j)) ξ (rowPoint a b p j) ν‖ ≤
      C*W^η*(W*lam^(7/192:ℝ)+lam^(-(77/192:ℝ))) := by
  obtain ⟨ε,hε,hhalf,h5⟩ := originalRowPhase_uniform_fifth hg hg1
  obtain ⟨C,hC,htest⟩ := shifted_sargos_fifth (by norm_num : (1:ℝ) ≤ 121) hη
  refine ⟨ε,hε,hhalf,C,hC,?_⟩
  intro a b h k N l t ν p ξ θ m r A lam W ha hb hh hk hN hν hr he hσ hτ hlt hdom htop
  let c := ((p.1:ℝ)-p.2)*ξ
  let d := ((b:ℝ)-a)*ξ
  let f (w : ℝ) := originalRowPhase γ h k m r A ((p.1:ℝ)+b*w)+(c+d*w)
  have hid (j : ℕ) : modePhase γ (frequencyGap γ ((h,k),rowPoint a b p j)) ξ (rowPoint a b p j) ν=eK (f j) :=
    rs_mode_phase_on_row hb p ν γ ξ j
  simp_rw [hid]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm : 0 < m := div_pos (by exact_mod_cast ha) hb'
  have hA : 0 < A := rs_mode_coefficient_positive hg hg1 hν
  have hD : 0 < rowAmplitude γ k m N r := by unfold rowAmplitude; positivity
  have hbox (w : ℝ) (hw : w ∈ Set.Icc (l:ℝ) (t:ℝ)) : (p.1:ℝ)+b*w ∈ Set.Icc (N:ℝ) (2*N) := by
    constructor <;> linarith only [hdom,htop,mul_le_mul_of_nonneg_left hw.1 hb'.le,
      mul_le_mul_of_nonneg_left hw.2 hb'.le]
  have hpos (w : ℝ) (hw : w ∈ Set.Icc (l:ℝ) (t:ℝ)) :=
    row_bases_positive hg hh' hk' hm hr hN' he (hσ.trans_le hhalf) (hτ.trans_le hhalf) (hbox w hw)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  apply htest hlt hlam f
  · intro w hw
    have hp := hpos w hw
    have hana := originalRowPhase_analyticAt (A := A) (hN'.trans_le (hbox w hw).1) hp.1 hp.2
    have haff : AnalyticAt ℝ (fun x : ℝ => (p.1:ℝ)+b*x) w := by fun_prop
    have htwist : ContDiffAt ℝ 5 (fun x : ℝ => c+d*x) w := by fun_prop
    exact (hana.comp_of_eq haff rfl).contDiffAt.add htwist
  · intro w hw
    obtain ⟨hmin,hmax⟩ := h5 hh' hk' hm hr hN' hA.ne' he hσ hτ (hbox w hw)
    have hp := hpos w hw
    dsimp only [f]
    rw [originalRowPhase_twisted_lattice_fifth c d (hN'.trans_le (hbox w hw).1)
      hp.1 hp.2,abs_mul,abs_of_pos (pow_pos hb' 5)]
    have h₁ := mul_le_mul_of_nonneg_left hmin.le (pow_pos hb' 5).le
    have h₂ := mul_le_mul_of_nonneg_left hmax.le (pow_pos hb' 5).le
    dsimp only [lam,Set.mem_Icc]
    constructor <;> linarith only [h₁,h₂]

end
end RivatSargos2001

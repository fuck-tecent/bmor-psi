import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.PhaseScaling
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.AveragedWeyl
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ModeLattice

namespace RivatSargos2001

open Set
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)

noncomputable section

/-- On a good rational line both real power bases are strictly positive
    throughout the entire dyadic interval, including between lattice points. -/
theorem row_bases_positive {γ h k m r θ N t : ℝ} (hg : 0 < γ)
    (hh : 0 < h) (hk : 0 < k) (hm : 0 < m) (hr : 0 < r) (hN : 0 < N)
    (he : (h/k)^γ⁻¹=m+θ) (hσ : r/(m*N)<1/2) (hτ : |θ*N/r|<1/2)
    (ht : t ∈ Icc N (2*N)) : 0 < m*t-r ∧ 0 < originalRowBase γ h k m r t := by
  have ht0 := hN.trans_le ht.1
  have hsmall := (div_lt_iff₀ (mul_pos hm hN)).mp hσ
  have hcut : 0 < m*t-r := by linarith only [hsmall,mul_le_mul_of_nonneg_left ht.1 hm.le,hr]
  have he0 : 0 < m+θ := he ▸ Real.rpow_pos_of_pos (div_pos hh hk) _
  have htheta : -r/2 < θ*N := by
    have h := (lt_div_iff₀ hr).mp (abs_lt.mp hτ).1
    linarith only [h]
  have horder : m*t-r < (m+θ)*t := by
    rcases le_total 0 θ with hp | hn
    · nlinarith only [mul_nonneg hp ht0.le,hr]
    · nlinarith only [mul_le_mul_of_nonpos_left ht.2 hn,htheta]
  have hpow := Real.rpow_lt_rpow hcut.le horder hg
  have heq : (m+θ)^γ=h/k := by
    rw [← he, ← Real.rpow_mul (div_pos hh hk).le, inv_mul_cancel₀ hg.ne', Real.rpow_one]
  rw [Real.mul_rpow he0.le ht0.le,heq] at hpow
  have hk' := mul_lt_mul_of_pos_left hpow hk
  have hscale : k*(h/k*t^γ)=h*t^γ := by field_simp
  rw [hscale] at hk'
  exact ⟨hcut,sub_pos.mpr hk'⟩

/-- The classical two-term estimate on a normalized rational row with its
    true fifth derivative scale and arbitrary affine twist. -/
theorem classical_row_test {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ {h k m r θ N A x₀ b l q : ℝ},
      0 < h → 0 < k → 0 < m → 0 < r → 0 < N → A ≠ 0 → 0 < b →
      (h/k)^γ⁻¹=m+θ → r/(m*N)<ε → |θ*N/r|<ε →
      1 ≤ q-l → N ≤ x₀+b*l → x₀+b*q ≤ 2*N → ∀ c d : ℝ,
      let lam := b^5*(|A| * (rowAmplitude γ k m N r)^(1-γ)⁻¹/N^5)*γ^(1-γ)⁻¹
      let f (w : ℝ) := originalRowPhase γ h k m r A (x₀+b*w)+(c+d*w)
      ‖∑ n ∈ Finset.Icc ⌈l⌉ ⌊q⌋, eK (f n)‖ ≤
        64*121*((q-l)*lam^(1/30:ℝ)+(q-l)^(7/8:ℝ)*lam^(-(1/30:ℝ))) := by
  obtain ⟨ε,hε,hhalf,h5⟩ := originalRowPhase_uniform_fifth hg hg'
  refine ⟨ε,hε,hhalf,?_⟩
  intro h k m r θ N A x₀ b l q hh hk hm hr hN hA hb he hσ hτ hlen hl hq c d lam f
  have hlq : l < q := by linarith only [hlen]
  have hposD : 0 < rowAmplitude γ k m N r := by unfold rowAmplitude; positivity
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hbox (w : ℝ) (hw : w ∈ Icc l q) : x₀+b*w ∈ Icc N (2*N) := by
    constructor <;> linarith only [hl,hq,mul_le_mul_of_nonneg_left hw.1 hb.le,
      mul_le_mul_of_nonneg_left hw.2 hb.le]
  have hbases (w : ℝ) (hw : w ∈ Icc l q) :=
    row_bases_positive hg hh hk hm hr hN he (hσ.trans_le hhalf) (hτ.trans_le hhalf) (hbox w hw)
  have hreg (w : ℝ) (hw : w ∈ Icc l q) : ContDiffAt ℝ 5 f w := by
    have hbase := hbases w hw
    have hana := originalRowPhase_analyticAt (A := A) (hN.trans_le (hbox w hw).1) hbase.1 hbase.2
    have haff : AnalyticAt ℝ (fun t : ℝ => x₀+b*t) w := by fun_prop
    have htwist : ContDiffAt ℝ 5 (fun t : ℝ => c+d*t) w := by fun_prop
    exact (hana.comp_of_eq haff rfl).contDiffAt.add htwist
  apply fifth_derivative_test l q hlen hlam (by norm_num : (1:ℝ) ≤ 121) f
    (fun w hw => (hreg w hw).contDiffWithinAt)
  intro w hw
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlq) (hreg w hw) hw]
  obtain ⟨hmin,hmax⟩ := h5 hh hk hm hr hN hA he hσ hτ (hbox w hw)
  have hbases' := hbases w hw
  dsimp only [f]
  rw [originalRowPhase_twisted_lattice_fifth c d (hN.trans_le (hbox w hw).1)
    hbases'.1 hbases'.2, abs_mul, abs_of_pos (pow_pos hb 5)]
  have h₁ := mul_le_mul_of_nonneg_left hmin.le (pow_pos hb 5).le
  have h₂ := mul_le_mul_of_nonneg_left hmax.le (pow_pos hb 5).le
  dsimp only [lam,mem_Icc]
  constructor <;> linarith only [h₁,h₂]

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section

def rsModeCoefficient (γ : ℝ) (ν : ℤ) := ((1-γ)*γ^(γ/(1-γ)))*(-(ν:ℝ))^(-γ/(1-γ))

theorem rs_mode_coefficient_positive {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) {ν : ℤ} (hn : ν < 0) :
    0 < rsModeCoefficient γ ν := by
  unfold rsModeCoefficient
  have ht : 0 < -(ν:ℝ) := neg_pos.mpr (by exact_mod_cast hn)
  exact mul_pos (mul_pos (sub_pos.mpr hg1) (Real.rpow_pos_of_pos hg _)) (Real.rpow_pos_of_pos ht _)

/-- Along an actual primitive lattice row, the mode has precisely the
    nonlinear base of the fifth derivative test, with an affine twist. -/
theorem rs_mode_phase_on_row {a b h k : ℕ} (hb : 0 < b) (p : ℕ × ℕ) (ν : ℤ) (γ ξ : ℝ) (j : ℕ) :
    let m := (a:ℝ)/b
    let r := (rowIndex a b p:ℝ)/b
    let q := rowPoint a b p j
    modePhase γ (frequencyGap γ ((h,k),q)) ξ q ν =
      eK (originalRowPhase γ h k m r (rsModeCoefficient γ ν) ((p.1:ℝ)+b*j)+
        (((p.1:ℝ)-p.2)*ξ+(((b:ℝ)-a)*ξ)*(j:ℝ))) := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hid : (a:ℝ)/b*((p.1:ℝ)+b*j)-(rowIndex a b p:ℝ)/b=(p.2:ℝ)+a*j := by
    unfold rowIndex; push_cast; field_simp; ring
  dsimp only [modePhase,frequencyGap,typeIFrequency,rowPoint,originalRowPhase,originalRowBase,rsModeCoefficient]
  push_cast
  rw [hid]
  congr 1
  rw [one_div]
  ring

private theorem nat_int_interval (f : ℝ → ℂ) (l r : ℕ) :
    (∑ j ∈ Icc l r, f j)=∑ j ∈ Icc (l:ℤ) (r:ℤ), f j := by
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat,Int.ofNat_injective⟩
  have he : (Icc l r).map emb=Icc (l:ℤ) (r:ℤ) := by
    ext j
    simp only [mem_map,mem_Icc]
    constructor
    · rintro ⟨n,⟨hn₁,hn₂⟩,rfl⟩
      change (l:ℤ) ≤ n ∧ (n:ℤ) ≤ r
      exact ⟨by exact_mod_cast hn₁,by exact_mod_cast hn₂⟩
    · rintro ⟨hj₁,hj₂⟩
      lift j to ℕ using (by omega : 0 ≤ j)
      exact ⟨j,⟨by exact_mod_cast hj₁,by exact_mod_cast hj₂⟩,rfl⟩
  rw [← he,sum_map]
  exact sum_congr rfl fun j _ => by simp [emb]

/-- The classical row bound applied to physical stationary modes and
    finite natural summation intervals, including the degenerate interval. -/
theorem rs_mode_row_classical {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∀ {a b h k N l t : ℕ} {ν : ℤ} (p : ℕ × ℕ) (ξ θ : ℝ),
    let m := (a:ℝ)/b
    let r := (rowIndex a b p:ℝ)/b
    let A := rsModeCoefficient γ ν
    let lam := (b:ℝ)^5*(|A| * (rowAmplitude γ k m N r)^(1-γ)⁻¹/(N:ℝ)^5)*γ^(1-γ)⁻¹
    0 < a → 0 < b → 0 < h → 0 < k → 0 < N → ν < 0 → 0 < r →
    ((h:ℝ)/k)^γ⁻¹=m+θ → r/(m*N)<ε → |θ*N/r|<ε →
    l ≤ t → (N:ℝ)≤p.1+b*(l:ℝ) → (p.1:ℝ)+b*(t:ℝ)≤2*N →
    ‖∑ j ∈ Icc l t, modePhase γ (frequencyGap γ ((h,k),rowPoint a b p j)) ξ (rowPoint a b p j) ν‖ ≤
      1+64*121*(((t:ℝ)-l)*lam^(1/30:ℝ)+((t:ℝ)-l)^(7/8:ℝ)*lam^(-(1/30:ℝ))) := by
  obtain ⟨ε,hε,hhalf,htest⟩ := classical_row_test hg hg1
  refine ⟨ε,hε,hhalf,?_⟩
  intro a b h k N l t ν p ξ θ m r A lam ha hb hh hk hN hν hr he hσ hτ hlt hdom htop
  let f (w : ℝ) := originalRowPhase γ h k m r A ((p.1:ℝ)+b*w)+
    (((p.1:ℝ)-p.2)*ξ+(((b:ℝ)-a)*ξ)*w)
  have hid (j : ℕ) : modePhase γ (frequencyGap γ ((h,k),rowPoint a b p j)) ξ (rowPoint a b p j) ν=eK (f j) :=
    rs_mode_phase_on_row hb p ν γ ξ j
  simp_rw [hid]
  have hlam : 0 < lam := by
    dsimp only [lam,A,rowAmplitude]
    have hm : 0 < m := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
    have hA := rs_mode_coefficient_positive hg hg1 hν
    positivity
  rcases eq_or_lt_of_le hlt with heq | hlt
  · subst t
    simp [eK_norm]
  · have hh' := htest (h := h) (k := k) (m := m) (r := r) (θ := θ) (N := N) (A := A)
      (x₀ := p.1) (b := b) (l := l) (q := t) (by exact_mod_cast hh) (by exact_mod_cast hk)
      (div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)) hr (by exact_mod_cast hN)
      (rs_mode_coefficient_positive hg hg1 hν).ne' (by exact_mod_cast hb) he hσ hτ
      (by
        have ht : (l:ℝ)+1 ≤ t := by exact_mod_cast hlt
        linarith only [ht]) hdom htop (((p.1:ℝ)-p.2)*ξ) (((b:ℝ)-a)*ξ)
    rw [nat_int_interval (fun w => eK (f w)) l t]
    simp only [Int.ceil_natCast,Int.floor_natCast] at hh'
    apply hh'.trans
    linarith

end
end RivatSargos2001

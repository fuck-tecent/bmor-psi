import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Comparison
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.MajorCompare
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.MinorBudget
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMass
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ShiftScale
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.WindowCoefficient
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.WindowRestriction

open Finset Filter MeasureTheory KcSqrtLogArcs KcSqrtLogScale KcSqrtLogWindow KcWPM
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)

namespace KcSqrtLogReduction

set_option maxHeartbeats 1600000 in
theorem window_average (hGRH : GRH) (d : ℕ) (hd : 2 ≤ d) :
    ∃ P C : ℝ, 32*(2:ℝ)^d ≤ P ∧ 1 ≤ C ∧ ∀ᶠ M : ℕ in atTop, Even M →
      let W := width C M
      let Y := primeScale C P d M
      ∀ plus : Bool,
        let S := ∑ r ∈ primes Y, RΦ M W (Shift M d r plus)
        W/4*((primes Y).card:ℝ) ≤ S := by
  obtain ⟨s,hs,hp,hv,hvp,hpq,hminor⟩ := minor_budget hd hGRH
  let p := (s:ℝ)/(s-1)
  let v := 2*(s:ℝ)/(s-1)
  change 2 < v at hv
  change v = 2*p at hvp
  obtain ⟨J,hJ,hres⟩ := KcCriticalRestriction.critical_integral v hv
  have hmany := (hminor J hJ).and (eventually_ge_atTop (max 16 (32*(2:ℝ)^d)))
  obtain ⟨P,hYbudget,hPbig⟩ := hmany.exists
  have hP16 : 16 ≤ P := (le_max_left _ _).trans hPbig
  have hPd : 32*(2:ℝ)^d ≤ P := (le_max_right _ _).trans hPbig
  have hP : 0 < P := by linarith
  let Q := ⌊4*P⌋₊
  let K := 4*P^2
  have hQ : 1 ≤ Q := Nat.le_floor (by push_cast; linarith)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1024 : 1024 ≤ K := by dsimp [K]; nlinarith
  obtain ⟨ε,hε,hvol⟩ := major_budget Q hK.le
  obtain ⟨C,hC,happrox⟩ := model_approx Q hK.le hε
  have hYtop := primeScale_atTop (d:=d) hC hP (by omega)
  refine ⟨P,C,hPd,hC,?_⟩
  filter_upwards [hres C hC,hYtop.eventually hYbudget,hYtop.eventually prime_mass,
    hYtop.eventually_gt_atTop 1,shift_geometry hC hPd hd,arcWidth_bounds K Q hC,happrox]
    with M hresM hm hmass hY1 hgeo hτM haM he
  dsimp only
  intro plus
  let W := width C M
  let Y := primeScale C P d M
  let τ := K/W
  let R := primes Y
  let V := ∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s
  change Y/Real.log Y ≤ 4*(R.card:ℝ) ∧ R.Nonempty at hmass
  change 1 < Y at hY1
  obtain ⟨hW16,hWM,hscale,hr⟩ := hgeo
  change 16 ≤ W at hW16
  change P*Y^d = W at hscale
  have hW : 0 < W := by linarith
  have hYd : 0 < Y^d := pow_pos (by linarith) _
  have hτ : 0 < τ := div_pos hK hW
  have htail : 128/τ ≤ W/8 := by
    apply (div_le_iff₀ hτ).mpr
    change 128 ≤ W/8*(K/W)
    field_simp
    nlinarith
  have hcover : major (Y^d) P ⊆ modelArcs Q τ := by
    apply major_subset_model hYd hP.le
    change 4*P/Y^d ≤ K/W
    rw [div_le_div_iff₀ hYd hW, ← hscale]
    dsimp only [K]
    exact le_of_eq (by ring)
  have hmain (r : ℕ) (hr' : r ∈ R) := model_floor M (Shift M d r plus) Q W τ he
    (((hr r hr').2.2.2 plus).1 he) hW16 hWM (((hr r hr').2.2.2 plus).2)
    hQ hτ hτM.1 htail hτM.2
  have hUm : (∫ x in Set.Icc (0:ℝ) 1, ‖WΦ M W x‖^(2*p)) ≤ J*W^(v-1) := by
    rw [← hvp]
    exact hresM he
  have hAV := KcSqrtLogComparison.average_bound (s:=s) (P:=P) (Y:=Y) (ε:=ε) (V:=V)
    plus (by linarith : 1 ≤ W) (by omega) hε.le hτM.2 (fun r hr' => (hr r hr').2.1)
    hcover (fun x hx => (haM he hτM.2 x hx).1) hmain hUm le_rfl
  change (J*(P*Y^d)^(v-1))^(1/p)*V^(1/(s:ℝ)) ≤ P*Y^d*(Y/Real.log Y)/128 at hm
  rw [hscale] at hm
  have hb := hvol W hW
  have hR := hmass.1
  have hRpos : (0:ℝ) < R.card := by exact_mod_cast hmass.2.card_pos
  have hsmall : (J*W^(v-1))^(1/p)*V^(1/(s:ℝ)) ≤ W*(R.card:ℝ)/32 :=
    hm.trans (by nlinarith [mul_le_mul_of_nonneg_left hR hW.le])
  have hmaj : (ε*W*(6*W+ε*W)*(R.card:ℝ))*volume.real (modelArcs Q τ) ≤ W*(R.card:ℝ)/32 := by
    nlinarith only [mul_le_mul_of_nonneg_right hb hRpos.le]
  change (11*W/32)*(R.card:ℝ) ≤ (∑ r ∈ R, RΦ M W (Shift M d r plus)) +
    (ε*W*(6*W+ε*W)*(R.card:ℝ))*volume.real (modelArcs Q τ) +
    (J*W^(v-1))^(1/p)*V^(1/(s:ℝ)) at hAV
  have hsum : (9*W/32)*(R.card:ℝ) ≤ ∑ r ∈ R, RΦ M W (Shift M d r plus) := by
    linarith only [hAV,hsmall,hmaj]
  change W/4*(R.card:ℝ) ≤ _
  exact le_trans (by nlinarith only [mul_nonneg hW.le hRpos.le]) hsum

theorem mean_estimate : MeanEstimate := by
  intro hGRH d hd
  obtain ⟨P,C,hP,hC,ha⟩ := window_average hGRH d hd
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hmass := (primeScale_atTop (d:=d) hC hp0 (by omega)).eventually prime_mass
  have H : ∀ᶠ M : ℕ in atTop, Even M → ∀ plus : Bool, MeanLower d M (1/4) (width C M) plus := by
    filter_upwards [ha,shift_geometry hC hP hd,hmass] with M H hgeom hnon he plus
    let W := width C M
    let R := primes (primeScale C P d M)
    obtain ⟨hW16,_,_,hr⟩ := hgeom
    have hW : 0 < W := lt_of_lt_of_le (by norm_num) hW16
    have hRpos : (0:ℝ) < R.card := by exact_mod_cast hnon.2.card_pos
    apply meanLower_of_window_coefficients hW R (fun _ => 1)
      (fun r hh => ⟨(hr r hh).1,(hr r hh).2.1,(hr r hh).2.2.1⟩) (fun _ _ => zero_le_one)
    · simpa only [sum_const,nsmul_eq_mul,mul_one] using hRpos
    · simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul,one_div,mul_comm (4:ℝ)⁻¹ W,
        div_eq_mul_inv] using H he plus
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.mp H
  refine ⟨1/4,C,by norm_num,hC,max M₁ 4,le_max_right _ _,?_⟩
  intro M hM he
  exact hM₁ M ((le_max_left _ _).trans hM) he

end KcSqrtLogReduction

import Conjectures.Cuts.Task31e1f893f221331ee19710f3

/-! The local B transformation of the quadratic-quartic phase in
Robert–Sargos, Part I, (6.5). -/

namespace RivatSargos2001

open Finset
open scoped Classical
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section

def rsQuartic (a g t : ℝ) := a*t^2+g*t^4
def rsSlope (a g t : ℝ) := 2*a*t+4*g*t^3
def rsCurvature (a g t : ℝ) := 2*a+12*g*t^2

def rsModes (N a g : ℝ) := Ioo ⌊rsSlope a g N⌋ ⌈rsSlope a g (2*N)⌉

def rsStation (N a g y : ℝ) : ℝ :=
  if h : ∃ z ∈ Set.Ioo N (2*N), rsSlope a g z = y then Classical.choose h else 0

theorem rsStation_spec {N a g : ℝ} (hN : 0 ≤ N) {m : ℤ} (hm : m ∈ rsModes N a g) :
    rsStation N a g m ∈ Set.Ioo N (2*N) ∧ rsSlope a g (rsStation N a g m) = m := by
  have hc : Continuous (rsSlope a g) := by unfold rsSlope; fun_prop
  have hy : (m:ℝ) ∈ Set.Ioo (rsSlope a g N) (rsSlope a g (2*N)) :=
    ⟨Int.floor_lt.mp (mem_Ioo.mp hm).1,Int.lt_ceil.mp (mem_Ioo.mp hm).2⟩
  have h := intermediate_value_Ioo (show N ≤ 2*N by linarith) hc.continuousOn hy
  simp only [Set.mem_image] at h
  simp only [rsStation,dite_eq_left h]
  exact Classical.choose_spec h

private theorem rs_deriv (a g t : ℝ) : HasDerivAt (rsQuartic a g) (rsSlope a g t) t := by
  convert! (((hasDerivAt_id t).pow 2).const_mul a).add (((hasDerivAt_id t).pow 4).const_mul g) using 1
  dsimp [rsSlope]
  ring

private theorem rs_deriv2 (a g t : ℝ) : HasDerivAt (rsSlope a g) (rsCurvature a g t) t := by
  convert! ((hasDerivAt_id t).const_mul (2*a)).add (((hasDerivAt_id t).pow 3).const_mul (4*g)) using 1
  dsimp [rsCurvature]
  ring

private theorem rs_deriv3 (a g t : ℝ) : HasDerivAt (rsCurvature a g) (24*g*t) t := by
  convert! ((((hasDerivAt_id t).pow 2).const_mul (12*g)).const_add (2*a)) using 1
  dsimp
  ring

theorem rs_curv_bounds {N a g t : ℝ} (hN : 0 < N) (hpert : 48*|g| *N^2 ≤ a)
    (ht : t ∈ Set.Icc N (2*N)) :
    (a ≤ rsCurvature a g t ∧ rsCurvature a g t ≤ 3*a) ∧
    |24*g*t| ≤ a/N ∧ |24*g| ≤ a/N^2 := by
  have ht0 := hN.le.trans ht.1
  have ht2 := pow_le_pow_left₀ ht0 ht.2 2
  have hb := mul_le_mul_of_nonneg_left ht2 (abs_nonneg g)
  have ha := abs_le.mp (le_refl |g|)
  have hg1 := mul_le_mul_of_nonneg_right ha.1 (sq_nonneg t)
  have hg2 := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg t)
  constructor
  · unfold rsCurvature
    constructor <;> linarith only [hpert,hb,hg1,hg2]
  constructor
  · rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_pos (by norm_num : (0:ℝ)<24)]
    apply (le_div_iff₀ hN).mpr
    have hh := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (abs_nonneg g) hN.le)
    linarith only [hh,hpert]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<24)]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hpert,mul_nonneg (abs_nonneg g) (sq_nonneg N)]

/-- The chosen stationary point is ordered with the integer dual frequency. -/
theorem rs_station_mono {N a g : ℝ} (hN : 0 < N) (ha : 0 < a) (hpert : 48*|g| *N^2 ≤ a) :
    MonotoneOn (fun m : ℤ => rsStation N a g m) (↑(rsModes N a g) : Set ℤ) := by
  have hs : StrictMonoOn (rsSlope a g) (Set.Icc N (2*N)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (show Continuous (rsSlope a g) by unfold rsSlope; fun_prop).continuousOn
    · intro t ht
      rw [(rs_deriv2 a g t).deriv]
      exact ha.trans_le (rs_curv_bounds hN hpert (interior_subset ht)).1.1
  intro i hi j hj hij
  obtain ⟨hzi,hsi⟩ := rsStation_spec hN.le hi
  obtain ⟨hzj,hsj⟩ := rsStation_spec hN.le hj
  apply le_of_not_gt
  intro hlt
  have h := hs (Set.Ioo_subset_Icc_self hzj) (Set.Ioo_subset_Icc_self hzi) hlt
  rw [hsi,hsj] at h
  exact (not_lt_of_ge (show (i:ℝ) ≤ j by exact_mod_cast hij)) h

def rsTransformConstant : ℝ := 60+4*3^2+(1+3)*PSScratch.BProcess.C_sp 3 1 1 0

/-- The complete original sum is replaced by its stationary integer modes,
with a uniform endpoint error, retaining the amplitude and the dual phase. -/
theorem rs_quartic_B {N a g : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hpert : 48*|g| *N^2 ≤ a) :
    ‖(∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, eK (rsQuartic a g n)) - eK (1/8:ℝ) *
      ∑ m ∈ rsModes N a g, eK (rsQuartic a g (rsStation N a g m) - (m:ℝ)*rsStation N a g m) /
        (Real.sqrt (rsCurvature a g (rsStation N a g m)) : ℂ)‖ ≤ rsTransformConstant *
        (1/Real.sqrt a + Real.log (2 + (rsSlope a g (2*N)-rsSlope a g N)) + 1) := by
  have hN0 : 0 < N := by linarith
  have hb (t : ℝ) (ht : t ∈ Set.Icc N (2*N)) := rs_curv_bounds hN0 hpert ht
  apply PSScratch.BProcessReal.vdC_B_process_real (a_ext := N-1) (b_ext := 2*N+1)
    (f3 := fun t => 24*g*t) (f4 := fun _ => 24*g) (f5 := fun _ => 0)
    hN0.le (by linarith) (by linarith) (by linarith) hN (by linarith) ha
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 0)
    (fun t _ => rs_deriv a g t) (fun t _ => rs_deriv2 a g t) (fun t _ => rs_deriv3 a g t)
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul (24*g))
    (fun t _ => hasDerivAt_const t (24*g)) continuousOn_const
    (fun t ht => (hb t ht).1) (fun t ht => by simpa only [one_mul] using (hb t ht).2.1)
    (fun t ht => by simpa only [one_mul] using (hb t ht).2.2) (fun _ _ => by simp)
    (fun m => rsStation N a g m) (fun _ hm => rsStation_spec hN0.le hm)

end
end RivatSargos2001

/-! The polynomial stationary phase approximation in Robert–Sargos, Part I,
(5.7) and (6.7), with total variation uniform throughout the critical range. -/

namespace RivatSargos2001

open Finset
open scoped Classical
noncomputable section

def rsDualPolynomial (a g y : ℝ) : ℝ :=
  -y^2/(4*a) + g*y^4/(16*a^4) - g^2*y^6/(16*a^7)

def rsDualCoeff : Fin 6 → ℝ := ![24,208,624,960,768,256]

def rsDualTerm (a g : ℝ) (j : Fin 6) : ℝ := rsDualCoeff j * a * (g/a)^(3+j.val)

def rsDualRest (a g z : ℝ) : ℝ := ∑ j : Fin 6, rsDualTerm a g j * z^(8+2*j.val)

def rsDualBudget (a g z : ℝ) : ℝ := ∑ j : Fin 6, |rsDualTerm a g j| * z^(8+2*j.val)

set_option maxHeartbeats 1600000 in
theorem rs_dual_polynomial_exact {a g z y : ℝ} (ha : a ≠ 0) (hy : rsSlope a g z = y) :
    rsQuartic a g z - y*z = rsDualPolynomial a g y + rsDualRest a g z := by
  subst y
  norm_num [rsQuartic,rsSlope,rsDualPolynomial,rsDualRest,rsDualTerm,rsDualCoeff,
    Fin.sum_univ_succ]
  field_simp
  ring

theorem rs_dual_rest_increment (a g : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |rsDualRest a g v - rsDualRest a g u| ≤ rsDualBudget a g v - rsDualBudget a g u := by
  unfold rsDualRest rsDualBudget
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv _)),mul_sub]

theorem rs_dual_budget_nonneg (a g : ℝ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ rsDualBudget a g z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hz _)

theorem rs_dual_budget_bound {N a g z : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hpert : 48*|g| *N^2 ≤ a) (hz : 0 ≤ z) (hzN : z ≤ 2*N) :
    rsDualBudget a g z ≤ 727040*|g|^3*N^8/a^2 := by
  have hz2 := pow_le_pow_left₀ hz hzN 2
  have hp : |g| /a*z^2 ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    have hh := mul_le_mul_of_nonneg_left hz2 (abs_nonneg g)
    nlinarith only [hh,hpert,mul_nonneg (abs_nonneg g) (sq_nonneg N)]
  have hpow (j : Fin 6) : (|g| /a*z^2)^j.val ≤ 1 := pow_le_one₀ (by positivity) hp
  have hfact (j : Fin 6) :
      |rsDualTerm a g j| *z^(8+2*j.val) =
      (|rsDualCoeff j| *a*(|g| /a)^3*z^8) * (|g| /a*z^2)^j.val := by
    simp only [rsDualTerm,abs_mul,abs_pow,abs_div,abs_of_pos ha,pow_add,mul_pow,pow_mul]
    ring
  calc
    rsDualBudget a g z ≤ ∑ j : Fin 6, |rsDualCoeff j| *a*(|g| /a)^3*z^8 := by
      apply Finset.sum_le_sum
      intro j _
      rw [hfact]
      exact mul_le_of_le_one_right (by positivity) (hpow j)
    _ = 2840*a*(|g| /a)^3*z^8 := by norm_num [rsDualCoeff,Fin.sum_univ_succ]; ring
    _ ≤ 2840*a*(|g| /a)^3*(2*N)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzN 8) (by positivity)
    _ = _ := by field_simp; ring

/-- The phase error accumulated over any increasing list of stationary points
in the dyadic interval is uniformly bounded. -/
theorem rs_dual_rest_total_variation {N a g : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hpert : 48*|g| *N^2 ≤ a) (hg : |g| *N^3 ≤ 1) (haN : 1 ≤ N*a^2)
    (M : ℕ) (z : ℕ → ℝ) (hm : Monotone z)
    (hz : ∀ j ≤ M, z j ∈ Set.Icc N (2*N)) :
    ∑ j ∈ range M, |rsDualRest a g (z (j+1)) - rsDualRest a g (z j)| ≤ 727040 := by
  have hN8 : |g|^3*N^8 ≤ a^2 := by
    apply (mul_le_mul_iff_of_pos_right hN).mp
    have hcube := pow_le_pow_left₀ (show 0 ≤ |g| *N^3 by positivity) hg 3
    nlinarith only [hcube,haN]
  calc
    _ ≤ ∑ j ∈ range M, (rsDualBudget a g (z (j+1)) - rsDualBudget a g (z j)) := by
      apply sum_le_sum
      intro j hj
      exact rs_dual_rest_increment a g (hN.le.trans (hz j (mem_range.mp hj).le).1)
        (hm (Nat.le_succ j))
    _ = rsDualBudget a g (z M) - rsDualBudget a g (z 0) := Finset.sum_range_sub _ _
    _ ≤ rsDualBudget a g (z M) := sub_le_self _ (rs_dual_budget_nonneg _ _
      (hN.le.trans (hz 0 (Nat.zero_le _)).1))
    _ ≤ 727040*|g|^3*N^8/a^2 := rs_dual_budget_bound hN ha hpert
      (hN.le.trans (hz M le_rfl).1) (hz M le_rfl).2
    _ ≤ 727040 := (div_le_iff₀ (sq_pos_of_pos ha)).2 (by nlinarith only [hN8])

end
end RivatSargos2001

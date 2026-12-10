import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertDualRemainder

/-! Remove the varying stationary-phase weight and the dual polynomial
remainder from the quadratic–quartic B transform, uniformly over critical
scales, by summation by parts. -/

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)
open scoped Classical
noncomputable section

theorem rs_prefix_abel (L : ℕ) (w u : ℕ → ℂ) (P : ℝ)
    (hp : ∀ k ≤ L+1, ‖∑ j ∈ range k, u j‖ ≤ P) :
    ‖∑ j ∈ range (L+1), w j*u j‖ ≤
      (‖w L‖ + ∑ j ∈ range L, ‖w (j+1)-w j‖)*P := by
  have h := Finset.sum_range_by_parts w u (L+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  rw [h,add_mul,Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp _ le_rfl) (norm_nonneg _)
  · apply (norm_sum_le _ _).trans
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp _ (by have := mem_range.mp hj; omega)) (norm_nonneg _)

theorem rs_eK_lipschitz (x y : ℝ) : ‖eK x-eK y‖ ≤ (2*Real.pi)*|x-y| := by
  have h : eK x - eK y = eK y * (eK (x-y) - 1) := by
    rw [mul_sub,mul_one,← eK_add]; congr 2; ring
  rw [h,norm_mul,eK_norm,one_mul]
  have hv := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  simpa only [eK,mul_comm Complex.I,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using hv

private theorem rs_ordered_variation {L : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hm : Monotone f ∨ Antitone f) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ C) :
    ∑ j ∈ range L, |f (j+1)-f j| ≤ C := by
  rcases hm with h|h
  · calc
      _ = ∑ j ∈ range L, (f (j+1)-f j) := sum_congr rfl fun j _ =>
        abs_of_nonneg (sub_nonneg.mpr (h (Nat.le_succ j)))
      _ = f L-f 0 := Finset.sum_range_sub _ _
      _ ≤ C := by linarith [(hf L).2,(hf 0).1]
  · calc
      _ = ∑ j ∈ range L, ((-f (j+1))-(-f j)) := sum_congr rfl fun j _ => by
        rw [abs_of_nonpos (sub_nonpos.mpr (h (Nat.le_succ j)))]; ring
      _ = -f L-(-f 0) := Finset.sum_range_sub (fun j => -f j) _
      _ ≤ C := by linarith [(hf 0).2,(hf L).1]

/-- A maximum of unweighted dual polynomial prefixes controls the exact
stationary-mode sum. An ordered list of modes can be extended constantly after
the final mode, so this includes all subintervals of the B-transformed sum. -/
theorem rs_stationary_prefix_bound {N a g P : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hpert : 48*|g| *N^2 ≤ a) (hg : |g| *N^3 ≤ 1) (haN : 1 ≤ N*a^2)
    (L : ℕ) (m : ℕ → ℤ) (hmode : ∀ j, m j ∈ rsModes N a g) (hm : Monotone m)
    (hp : ∀ k ≤ L+1, ‖∑ j ∈ range k, eK (rsDualPolynomial a g (m j))‖ ≤ P) :
    ‖∑ j ∈ range (L+1), eK (rsQuartic a g (rsStation N a g (m j)) -
        (m j:ℝ)*rsStation N a g (m j)) /
        (Real.sqrt (rsCurvature a g (rsStation N a g (m j))) : ℂ)‖ ≤
        (2 + 2*Real.pi*727040) / Real.sqrt a * P := by
  let z := fun j => rsStation N a g (m j)
  let A := fun j => 1/Real.sqrt (rsCurvature a g (z j))
  let E := fun j => eK (rsDualRest a g (z j))
  let U := fun j => eK (rsDualPolynomial a g (m j))
  let W := fun j => (A j:ℂ)*E j
  let C := 1/Real.sqrt a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hz (j : ℕ) : z j ∈ Set.Icc N (2*N) :=
    Set.Ioo_subset_Icc_self (rsStation_spec hN.le (hmode j)).1
  have hzm : Monotone z := fun i j hij =>
    rs_station_mono hN ha hpert (hmode i) (hmode j) (hm hij)
  have hcur (j : ℕ) := (rs_curv_bounds hN hpert (hz j)).1.1
  have hA (j : ℕ) : 0 ≤ A j ∧ A j ≤ C := by
    constructor
    · dsimp [A]; positivity
    · exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt (hcur j))
  have hr {i j : ℕ} (h : rsCurvature a g (z i) ≤ rsCurvature a g (z j)) : A j ≤ A i :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (ha.trans_le (hcur i))) (Real.sqrt_le_sqrt h)
  have ham : Monotone A ∨ Antitone A := by
    by_cases hg0 : 0 ≤ g
    · right
      intro i j hij
      apply hr
      unfold rsCurvature
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hN.le.trans (hz i).1) (hzm hij) 2) (by positivity)) _
    · left
      intro i j hij
      apply hr
      unfold rsCurvature
      exact add_le_add_right (mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ (hN.le.trans (hz i).1) (hzm hij) 2) (by nlinarith)) _
  have htv := rs_dual_rest_total_variation hN ha hpert hg haN L z hzm (fun j _ => hz j)
  have hd (j : ℕ) : ‖W (j+1) - W j‖ ≤ |A (j+1)-A j| +
      C*(2*Real.pi)*|rsDualRest a g (z (j+1)) - rsDualRest a g (z j)| := by
    have hh : W (j+1)-W j = ((A (j+1):ℂ)-(A j:ℂ))*E (j+1) + (A j:ℂ)*(E (j+1)-E j) := by
      dsimp [W]; ring
    rw [hh]
    apply (norm_add_le _ _).trans
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      eK_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA j).1,mul_assoc]
    exact add_le_add_right (mul_le_mul (hA j).2 (rs_eK_lipschitz _ _) (norm_nonneg _) hC) _
  have hWt : ∑ j ∈ range L, ‖W (j+1)-W j‖ ≤ C+C*(2*Real.pi)*727040 := by
    calc
      _ ≤ _ := sum_le_sum fun j _ => hd j
      _ = (∑ j ∈ range L, |A (j+1)-A j|) + C*(2*Real.pi)*
          ∑ j ∈ range L, |rsDualRest a g (z (j+1))-rsDualRest a g (z j)| := by
        rw [sum_add_distrib,mul_sum]
      _ ≤ _ := add_le_add (rs_ordered_variation ham hA) (mul_le_mul_of_nonneg_left htv (by positivity))
  have hWL : ‖W L‖ ≤ C := by
    rw [show W L = (A L:ℂ)*eK (rsDualRest a g (z L)) by rfl,norm_mul,eK_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA L).1]
    exact (hA L).2
  have hP : 0 ≤ P := (norm_nonneg _).trans (hp 0 (Nat.zero_le _))
  calc
    _ = ‖∑ j ∈ range (L+1), W j*U j‖ := by
      congr 1
      apply sum_congr rfl
      intro j _
      have hs := rs_dual_polynomial_exact ha.ne' (rsStation_spec hN.le (hmode j)).2
      rw [hs,eK_add]
      dsimp [W,A,E,U,z]
      push_cast
      ring
    _ ≤ _ := rs_prefix_abel L W U P hp
    _ ≤ (C+(C+C*(2*Real.pi)*727040))*P := mul_le_mul_of_nonneg_right (add_le_add hWL hWt) hP
    _ = _ := by dsimp [C]; ring

private theorem rs_int_sum_range (lo hi : ℤ) (f : ℤ → ℂ) :
    ∑ m ∈ Ioo lo hi, f m = ∑ j ∈ range (hi-lo-1).toNat, f (lo+1+j) := by
  symm
  apply sum_bij' (fun (j : ℕ) _ => lo+1+(j:ℤ)) (fun (m : ℤ) _ => (m-lo-1).toNat)
  · intro j hj
    simp only [mem_range] at hj
    apply mem_Ioo.mpr
    omega
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioo.mp hm
    apply mem_range.mpr
    omega
  · intro j _
    omega
  · intro m hm
    obtain ⟨h1,_⟩ := mem_Ioo.mp hm
    omega
  · intro _ _
    rfl

/-- Pointwise cross-scale reduction of the original quadratic–quartic sum to
a maximum of actual consecutive dual polynomial prefixes, including empty
mode intervals. In the sixth power the main coefficient is of order a⁻³. -/
theorem rs_original_dual_prefix_bound {N a g P : ℝ} (hN : 1 ≤ N) (ha : 0 < a)
    (hpert : 48*|g| *N^2 ≤ a) (hg : |g| *N^3 ≤ 1) (haN : 1 ≤ N*a^2)
    (hp : ∀ k ≤ (⌈rsSlope a g (2*N)⌉ - ⌊rsSlope a g N⌋ - 1).toNat,
      ‖∑ j ∈ range k, eK (rsDualPolynomial a g ((⌊rsSlope a g N⌋+1+(j:ℤ):ℤ):ℝ))‖ ≤ P) :
    ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, eK (rsQuartic a g n)‖ ≤
      rsTransformConstant * (1/Real.sqrt a + Real.log (2+(rsSlope a g (2*N)-rsSlope a g N))+1) +
        (2+2*Real.pi*727040) / Real.sqrt a * P := by
  let lo := ⌊rsSlope a g N⌋
  let hi := ⌈rsSlope a g (2*N)⌉
  let F := fun (m : ℤ) => eK (rsQuartic a g (rsStation N a g m) - (m:ℝ)*rsStation N a g m) /
    (Real.sqrt (rsCurvature a g (rsStation N a g m)) : ℂ)
  have hp' (k : ℕ) (hk : k ≤ (hi-lo-1).toNat) :
      ‖∑ j ∈ range k, eK (rsDualPolynomial a g ((lo+1+(j:ℤ):ℤ):ℝ))‖ ≤ P := hp k hk
  have hP : 0 ≤ P := (norm_nonneg _).trans (hp' 0 (Nat.zero_le _))
  have hf : ‖∑ m ∈ rsModes N a g, F m‖ ≤ (2+2*Real.pi*727040) / Real.sqrt a * P := by
    change ‖∑ m ∈ Ioo lo hi, F m‖ ≤ _
    rw [rs_int_sum_range]
    cases hcnt : (hi-lo-1).toNat with
    | zero => simp only [range_zero,sum_empty,norm_zero]; positivity
    | succ L =>
      let m := fun (j : ℕ) => lo+1+(min j L:ℕ)
      have hm : Monotone m := by
        intro i j hij
        dsimp [m]
        have hh := min_le_min_right L hij
        omega
      have hmode (j : ℕ) : m j ∈ rsModes N a g := by
        change lo+1+((min j L:ℕ):ℤ) ∈ Ioo lo hi
        apply mem_Ioo.mpr
        have := min_le_right j L
        omega
      have heq (k : ℕ) (hk : k ≤ L+1) (f : ℤ → ℂ) :
          ∑ j ∈ range k, f (m j) = ∑ j ∈ range k, f (lo+1+j) := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        simp only [m,min_eq_left (show j ≤ L by omega)]
      have hmax (k : ℕ) (hk : k ≤ L+1) : ‖∑ j ∈ range k, eK (rsDualPolynomial a g (m j))‖ ≤ P := by
        rw [heq k hk (fun t => eK (rsDualPolynomial a g t))]
        exact hp' k (hcnt.symm ▸ hk)
      rw [← heq _ le_rfl F]
      exact rs_stationary_prefix_bound (by linarith : 0 < N) ha hpert hg haN L m hmode hm hmax
  have h := rs_quartic_B hN ha hpert
  let S := ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, eK (rsQuartic a g n)
  let T := eK (1/8:ℝ) * ∑ m ∈ rsModes N a g, F m
  have hn : ‖T‖ ≤ (2+2*Real.pi*727040) / Real.sqrt a * P := by
    simpa only [T,norm_mul,eK_norm,one_mul] using hf
  calc
    ‖S‖ = ‖(S-T)+T‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h hn

/-- The curvature smallness needed by the local B transform follows from
the critical rectangle hypotheses already when N ≥ 48². -/
theorem rs_critical_perturbation {N a g : ℝ} (hN : 48^2 ≤ N) (ha : 0 < a)
    (hg : |g| *N^3 ≤ 1) (haN : 1 ≤ N*a^2) : 48*|g| *N^2 ≤ a := by
  have hN0 : 0 < N := by linarith
  have h48 : 48 ≤ a*N := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg ha.le hN0.le)).mp
    have hh := mul_le_mul_of_nonneg_left haN hN0.le
    nlinarith only [hh,hN]
  apply (mul_le_mul_iff_of_pos_right hN0).mp
  nlinarith only [hg,h48]

end
end RivatSargos2001

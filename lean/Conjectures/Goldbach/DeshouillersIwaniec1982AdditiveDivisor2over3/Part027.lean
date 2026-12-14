import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part026

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 650000 in
def transverseCutoff (M η R : ℝ) (g i : ℕ) (k : ℤ) : ℝ :=
  max 1 (max (64*|(k:ℝ)| * M/((g:ℝ)*R^2)) ((2*2^i)/(2*Real.pi*R)*M^η))

set_option maxHeartbeats 650000 in
theorem box_scale_size {L j : ℕ} (hj : j ∈ radialScales L) :
    1 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*(L+1:ℕ) := by
  have hj' : j ≤ Nat.log 2 L + 1 := by
    have h := Finset.mem_range.mp hj
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hj'
  have h := Nat.pow_log_le_add_one 2 L
  rw [pow_succ] at hp
  exact ⟨one_le_pow₀ (by norm_num),by exact_mod_cast hp.trans (by omega : 2^Nat.log 2 L*2 ≤ 2*(L+1))⟩

set_option maxHeartbeats 650000 in
/-- The transverse frequency cutoff is independent of a on each modulus box
and independent of the integration variable x. The per-term residual can
be made smaller than any prescribed power of M. -/
theorem uniform_transverse_cutoff {η : ℝ} (hη : 0 < η) (P : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ) (k : ℤ) (i j : ℕ)
      {M Δ x B : ℝ}, 1 ≤ Δ → Δ ≤ M → (h:ℝ) ≤ M → 0 < g → 0 < a → a ≤ weilDivisorLimit M h g →
      j ∈ radialScales (weilDivisorLimit M h g) → radialWeight i a ≠ 0 → x ∈ Icc (M/2) (4*M) →
      ‖W x‖ ≤ B → Δ*‖deriv W x‖ ≤ B →
      let R := (2:ℝ)^j; let K := transverseCutoff M η R g i k
      ‖radialDual W h g a k R x - finiteRadialDual W h g a k R x K‖ ≤ D*B/(M^P) := by
  obtain ⟨n,hn⟩ := choose_tail_order hη
  let N := n*(P+3)
  obtain ⟨C,hC,H⟩ := radialDual_truncation N
  obtain ⟨E,hE,HE⟩ := longitudinal_size_uniform
  have hZ : 0 ≤ reciprocalSquareMass := tsum_nonneg fun k : ℤ => inv_nonneg.mpr (sq_nonneg _)
  refine ⟨42*400*E*C*reciprocalSquareMass,by positivity,?_⟩
  intro W hW h g a k i j M Δ x B hΔ hΔM hh hg ha haL hj hwi hx hs hd
  let R := (2:ℝ)^j
  let T := (a:ℝ)/(2*Real.pi*R)
  let K := transverseCutoff M η R g i k
  have hM := hΔ.trans hΔM
  have hM0 := one_pos.trans_le hM
  have hΔ0 := one_pos.trans_le hΔ
  have hB := (norm_nonneg _).trans hs
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hx0 : 0 < x := by linarith [hx.1]
  have hcut : 16*|(k:ℝ)*x|/((g:ℝ)*R^2) ≤ K := by
    apply le_trans _ ((le_max_left ..).trans (le_max_right ..))
    rw [abs_mul,abs_of_pos hx0]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (k:ℝ))]
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hTH : T*M^η ≤ K := by
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (radialWeight_upper hwi) (by positivity)) (Real.rpow_nonneg hM0.le _)
  have hb := H W h g a k R x K hg ha hR hK hcut
  let L := weilDivisorLimit M h g
  have hLsq := (divisor_range_cost hM hh hg).1
  have hL : (L:ℝ) ≤ 20*M := by
    have he : L ≤ L^2 := by cases L <;> simp [pow_two] <;> nlinarith
    exact (by exact_mod_cast he : (L:ℝ) ≤ (L:ℝ)^2).trans hLsq
  have hR' : R ≤ 42*M := by have he := (box_scale_size hj).2; push_cast at he; dsimp [R]; linarith
  have hT : T ≤ 20*M := by
    have hπ : 1 ≤ 2*Real.pi*R := by
      calc 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
           _ ≤ _ := le_mul_of_one_le_right (by positivity) (box_scale_size hj).1
    exact (div_le_self (Nat.cast_nonneg _) hπ).trans ((by exact_mod_cast haL : (a:ℝ) ≤ L).trans hL)
  have hsize := (HE W hW h g a hg ha hΔ0 hΔM hx.1 hs hd).trans (div_le_self (mul_nonneg hE.le hB) hΔ)
  have hn' := hn hM hT0 hK hTH
  have hsmall : (T/K)^N ≤ (M^(P+3))⁻¹ := by
    dsimp only [N]
    rw [pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hn' (P+3)).trans
    rw [inv_pow]
    have hfour : M ≤ M^4 := by simpa only [pow_one] using (pow_le_pow_right₀ hM (by decide : 1 ≤ 4))
    exact inv_anti₀ (pow_pos hM0 (P+3)) (pow_le_pow_left₀ hM0.le hfour (P+3))
  refine hb.trans ?_
  change longitudinalSize W h g a x*(R*C)*T^2*(T/K)^N*reciprocalSquareMass ≤ _
  calc _ ≤ (E*B)*(42*M*C)*(20*M)^2*(M^(P+3))⁻¹*reciprocalSquareMass := by gcongr
       _ = _ := by rw [pow_add]; field_simp; ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
noncomputable section

def boxOscillation (M A R : ℝ) (g : ℕ) (k l : ℤ) :=
  max (|(k:ℝ)| * M/((g:ℝ)*A*R)) (|(l:ℝ)| * R/A)

theorem actual_box_scales {M : ℝ} (hM : 1 ≤ M) {h g i j : ℕ} (hh : (h:ℝ) ≤ M) (hg : 0 < g)
    (hs : (i,j) ∈ radialGrid (weilDivisorLimit M h g)) :
    (2^i:ℝ)^2 ≤ 200*M ∧ (2^j:ℝ)^2 ≤ 200*M ∧ (2^i:ℝ)*2^j ≤ 200*M := by
  let L := weilDivisorLimit M h g
  have hsq : (L:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hh hg).1
  have bound (d : ℕ) (hd : d ∈ radialScales L) : (2^d:ℝ)^2 ≤ 200*M := by
    have ht := (box_scale_size hd).2
    push_cast at ht
    have he := mul_self_le_mul_self (by positivity : 0 ≤ (2:ℝ)^d) ht
    nlinarith [sq_nonneg ((L:ℝ)-1)]
  have hi := bound i (Finset.mem_product.mp hs).1
  have hj := bound j (Finset.mem_product.mp hs).2
  exact ⟨hi,hj,by nlinarith [sq_nonneg ((2:ℝ)^i-2^j)]⟩

theorem small_box_frequencies {M A R Z : ℝ} {g : ℕ} {k l : ℤ}
    (hM : 0 < M) (hA : 0 < A) (hR : 0 < R) (hg : 0 < g) (hZ : 0 ≤ Z) (hk : k ≠ 0)
    (hasq : A^2 ≤ 200*M) (harea : A*R ≤ 200*M) (hsmall : boxOscillation M A R g k l ≤ Z) :
    |(k:ℝ)| ≤ 200*(g:ℝ)*Z ∧ |(l:ℝ)| ≤ 200*(g:ℝ)*Z^2 := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  obtain ⟨u,v⟩ := max_le_iff.mp hsmall
  have hu := (div_le_iff₀ (by positivity : 0 < (g:ℝ)*A*R)).mp u
  have hv := (div_le_iff₀ hA).mp v
  have hk' : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (by have hp := abs_pos.mpr hk; omega : (1:ℤ) ≤ |k|)
  constructor
  · apply (le_of_mul_le_mul_right _ hM : _)
    nlinarith only [hu,mul_le_mul_of_nonneg_left harea (mul_nonneg hZ hg'.le)]
  · have hmul := mul_le_mul_of_nonneg_left (show M ≤ Z*((g:ℝ)*A*R) by nlinarith only [hu,mul_le_mul_of_nonneg_right hk' hM.le]) (abs_nonneg (l:ℝ))
    have hsum := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Z*(g:ℝ)*A)
    have hm := mul_le_mul_of_nonneg_left hasq (by positivity : 0 ≤ (g:ℝ)*Z^2)
    apply (le_of_mul_le_mul_right _ hM : _)
    nlinarith only [hmul,hsum,hm]

theorem physical_small_box_phase {M A R x r : ℝ} {g : ℕ} {k l : ℤ} (hM : 0 ≤ M)
    (hA : 0 < A) (hR : 0 < R) (hg : 0 < g) (hx : x ∈ Icc (M/2) (4*M)) (hr : r ∈ Icc (R/2) (4*R)) :
    |(-(k:ℝ)*x/((g:ℝ)*r)+(l:ℝ)*r)/A| ≤ 12*boxOscillation M A R g k l := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  let Z := boxOscillation M A R g k l
  have hz : 0 ≤ Z := (show 0 ≤ |(k:ℝ)| * M/((g:ℝ)*A*R) by positivity).trans (le_max_left ..)
  have hu := (div_le_iff₀ (by positivity : 0 < (g:ℝ)*A*R)).mp (le_max_left (|(k:ℝ)| * M/((g:ℝ)*A*R)) (|(l:ℝ)| * R/A))
  have hv := (div_le_iff₀ hA).mp (le_max_right (|(k:ℝ)| * M/((g:ℝ)*A*R)) (|(l:ℝ)| * R/A))
  change |(k:ℝ)| * M ≤ Z*((g:ℝ)*A*R) at hu
  change |(l:ℝ)| * R ≤ Z*A at hv
  rw [abs_div,abs_of_pos hA,div_le_iff₀ hA]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hx0,abs_of_pos (mul_pos hg' hr0),abs_mul,abs_of_pos hr0]
  have h1 : |(k:ℝ)| * x/((g:ℝ)*r) ≤ 8*Z*A := by
    apply (div_le_iff₀ (mul_pos hg' hr0)).mpr
    nlinarith only [hu,mul_le_mul_of_nonneg_left hx.2 (abs_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 8*Z*A*(g:ℝ) by positivity)]
  have h2 : |(l:ℝ)| * r ≤ 4*Z*A := by nlinarith only [hv,mul_le_mul_of_nonneg_left hr.2 (abs_nonneg (l:ℝ))]
  change _ ≤ 12*Z*A
  linarith only [h1,h2]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary
open scoped ContDiff Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 750000 in
theorem dualMode_continuousOn (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g a : ℕ) [NeZero a]
    (hg : 0 < g) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (k l : ℤ) :
    ContinuousOn (fun x => dualMode W h g a k l R x) (Icc (M/2) (4*M)) := by
  let X (x : ℝ) := max x (M/2)
  let S (r : ℝ) := max r (R/2)
  have hX : Continuous X := continuous_id.max continuous_const
  have hS : Continuous S := continuous_id.max continuous_const
  have hx (x : ℝ) : 0 < X x := (by linarith : 0 < M/2).trans_le (le_max_right ..)
  have hs (r : ℝ) : 0 < S r := (by linarith : 0 < R/2).trans_le (le_max_right ..)
  have hx' (x : ℝ) : 0 < X x+h := by linarith [hx x,Nat.cast_nonneg (α:=ℝ) h]
  have ha := Nat.pos_of_neZero a
  let y (x : ℝ) := Real.log (((g:ℝ)*a)^2/(X x+h))
  let L (x : ℝ) := Real.log (((g:ℝ)*R)^2/X x)
  have hy : Continuous y := (continuous_const.div (hX.add continuous_const) (fun x => (hx' x).ne')).log (fun x => (div_pos (by positivity) (hx' x)).ne')
  have hL : Continuous L := (continuous_const.div hX (fun x => (hx x).ne')).log (fun x => (div_pos (by positivity) (hx x)).ne')
  have hc : Continuous (fun x => longitudinal W h g a (X x)) :=
    (hW.continuous.comp hX).mul (Complex.continuous_ofReal.comp (w0_contDiff.continuous.comp hy))
  have hd : Continuous (fun x => deriv (longitudinal W h g a) (X x)) := by
    simp_rw [longitudinal_deriv_formula W (hW.of_le (by norm_num)) h g a hg ha (hx _)]
    exact ((hW.continuous_deriv (by norm_num)).comp hX |>.mul (Complex.continuous_ofReal.comp (w0_contDiff.continuous.comp hy))).sub
      (((hW.continuous.comp hX).div (Complex.continuous_ofReal.comp (hX.add continuous_const))
        (fun x => Complex.ofReal_ne_zero.mpr (hx' x).ne')).mul
        (Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp w0_contDiff).2.continuous.comp hy)))
  have hQ : Continuous (fun p : ℝ × ℝ => radialBoundary W h g a R (X p.1) p.2) := by
    have hm : Continuous (fun p : ℝ × ℝ => (L p.1,p.2/R)) := (hL.comp continuous_fst).prodMk (continuous_snd.div_const _)
    have h₀ := (logWindow_joint radialTest_smooth radialTest_support w0_contDiff).continuous.comp (f:=fun p : ℝ × ℝ => (L p.1,p.2/R)) hm
    have h₁ := (logWindow_joint radialTest_smooth radialTest_support (contDiff_infty_iff_deriv.mp w0_contDiff).2).continuous.comp hm
    exact ((hd.comp continuous_fst).mul h₀).sub (((hc.div (Complex.continuous_ofReal.comp hX)
      (fun x => Complex.ofReal_ne_zero.mpr (hx x).ne')).comp continuous_fst).mul h₁)
  let F (x r : ℝ) := radialBoundary W h g a R (X x) r * eC ((-(k:ℝ)*X x/((g:ℝ)*a))/S r+(l:ℝ)*r/(a:ℝ))
  have hF : Continuous (Function.uncurry F) := by
    have he : Continuous (fun p : ℝ × ℝ => (-(k:ℝ)*X p.1/((g:ℝ)*a))/S p.2+(l:ℝ)*p.2/(a:ℝ)) :=
      ((((continuous_const.mul (hX.comp continuous_fst)).div_const _).div (hS.comp continuous_snd)
        (fun p => (hs p.2).ne'))).add ((continuous_const.mul continuous_snd).div_const _)
    exact hQ.mul (((continuous_const.mul (Complex.continuous_ofReal.comp he)).mul continuous_const).cexp)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=F) hF (R/2) (4*R)
  apply (continuous_const.mul hi).continuousOn.congr
  intro x hxx
  unfold dualMode
  apply congrArg (fun z : ℂ => _*z)
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by linarith)] at hr
  simp only [F,X,S,max_eq_left hxx.1,max_eq_left hr.1]

set_option maxHeartbeats 750000 in
theorem finiteRadialDual_integrable (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) {M R : ℝ} (hM : 0 < M) (hR : 0 < R) (k : ℤ) (K : ℝ) :
    IntervalIntegrable (fun x => finiteRadialDual W h g a k R x K) volume (M/2) (4*M) := by
  letI : NeZero a := ⟨ha.ne'⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by linarith)]
  simp only [finiteRadialDual,dif_neg ha.ne']
  exact continuousOn_finsetSum _ fun l _ => dualMode_continuousOn W hW h g a hg hM hR k l
end
end DiAdditiveResearch.Arithmetic
end

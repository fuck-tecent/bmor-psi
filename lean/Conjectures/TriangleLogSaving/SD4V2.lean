import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   The Gamma and zero estimates here are shared with D06.4-v2.
   For S-D4 the low and high bands are separated by a scalar envelope;
   in the middle each bad pair has one height in a short interval. -/
section

open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform Real ComplexConjugate
namespace FourierPacket

theorem chi_decay (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ,
      ‖∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))‖
        ≤ B / (1 + |d|)^4 := by
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (χ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hs)
  let f : 𝓢(ℝ, ℂ) :=
    (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap hχ
  let F := 𝓕 f
  have hbound : ∃ C : ℝ, ∀ w : ℝ, (1+‖w‖)^4 * ‖F w‖ ≤ C := by
    refine ⟨2 ^ (4:ℕ) * ((Finset.Iic ((4,0):ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) F, fun w => ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0))
      (k := 4) (n := 0) le_rfl le_rfl F w
    simpa only [norm_iteratedFDeriv_zero] using h
  obtain ⟨C,hC⟩ := hbound
  have hp := Real.pi_pos
  refine ⟨(2*Real.pi)^4 * (1+|C|), by positivity, ?_⟩
  intro d
  let w := -d/(2*Real.pi)
  have heq : (∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))) = F w := by
    dsimp only [F]
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hi : inner ℝ x w = w*x := by simp [inner]
    rw [smul_eq_mul,hi, mul_comm (χ x:ℂ), mul_comm Complex.I]
    have h : -2 * Real.pi * (w*x) = d*x := by dsimp [w]; field_simp
    rw [h]
    rfl
  rw [heq, le_div_iff₀ (by positivity), mul_comm]
  have hx : 1 + |d| ≤ 2 * Real.pi * (1 + ‖w‖) := by
    rw [Real.norm_eq_abs]
    dsimp [w]
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    field_simp
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ (2 * Real.pi * (1 + ‖w‖))^4 * ‖F w‖ := by gcongr
    _ = (2*Real.pi)^4 * ((1 + ‖w‖)^4 * ‖F w‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hC w).trans (by linarith [le_abs_self C]))
      (by positivity)

noncomputable def tone (v L x : ℝ) := Complex.exp (Complex.I * ((v*(L+x) : ℝ) : ℂ))

theorem single_packet {χ : ℝ → ℝ} {B : ℝ}
    (hB : ∀ d : ℝ, ‖∫ x : ℝ, (χ x : ℂ) * Complex.exp (Complex.I * ((d*x : ℝ) : ℂ))‖
        ≤ B / (1 + |d|)^4) (a b : ℂ) (u v L : ℝ) :
    ‖∫ x : ℝ, (χ x:ℂ) * (a * tone u L x) * star (b * tone v L x)‖
      ≤ ‖a‖ * ‖b‖ * (B/(1+|u-v|)^4) := by
  have heq (x : ℝ) : (χ x:ℂ) * (a * tone u L x) * star (b * tone v L x) =
      (a * star b * Complex.exp (Complex.I * (((u-v)*L : ℝ) : ℂ))) *
        ((χ x : ℂ) * Complex.exp (Complex.I * (((u-v)*x : ℝ) : ℂ))) := by
    rw [tone,tone,star_mul,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,
      Complex.conj_ofReal]
    have he : Complex.exp (Complex.I * ((u*(L+x):ℝ):ℂ)) *
        Complex.exp (-Complex.I * ((v*(L+x):ℝ):ℂ)) =
        Complex.exp (Complex.I * (((u-v)*L:ℝ):ℂ)) * Complex.exp (Complex.I * (((u-v)*x:ℝ):ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (χ x:ℂ)*a*conj b*he
  simp_rw [heq]
  rw [integral_const_mul,norm_mul,norm_mul,norm_mul,norm_star,
    Complex.norm_exp_I_mul_ofReal,mul_one]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

theorem packet (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ × ℝ → ℂ) (v : ℝ × ℝ → ℝ) (L : ℝ)
      (S T : Finset (ℝ × ℝ)),
      ‖∫ x : ℝ, (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
        star (∑ q ∈ T, c q * tone (v q) L x)‖
      ≤ ∑ p ∈ S, ∑ q ∈ T, ‖c p‖ * ‖c q‖ * (B / (1 + |v p-v q|)^4) := by
  obtain ⟨B,hB,hdec⟩ := chi_decay χ hs hc
  refine ⟨B,hB,?_⟩
  intro c v L S T
  let term (p q : ℝ × ℝ) (x : ℝ) :=
    (χ x:ℂ) * (c p * tone (v p) L x) * star (c q * tone (v q) L x)
  have hi (p q : ℝ × ℝ) : Integrable (term p q) := by
    have hx := (hs 0).continuous
    have hcomp : HasCompactSupport (fun x => (χ x:ℂ)) :=
      hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    apply Continuous.integrable_of_hasCompactSupport
    · unfold term tone
      fun_prop
    · exact (hcomp.mul_right (f' := fun x => c p * tone (v p) L x)).mul_right
        (f' := fun x => star (c q * tone (v q) L x))
  have heq (x : ℝ) : (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
        star (∑ q ∈ T, c q * tone (v q) L x) = ∑ p ∈ S, ∑ q ∈ T, term p q x := by
    rw [Finset.mul_sum S, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [heq]
  rw [integral_finsetSum S (fun p _ => integrable_finsetSum T (fun q _ => hi p q))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [integral_finsetSum T (fun q _ => hi p q)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => single_packet hdec _ _ _ _ _)

theorem diag (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ × ℝ → ℂ) (v : ℝ × ℝ → ℝ) (L : ℝ)
      (S : Finset (ℝ × ℝ)),
      (∫ x : ℝ, χ x * ‖∑ p ∈ S, c p * tone (v p) L x‖^2)
      ≤ ∑ p ∈ S, ∑ q ∈ S, ‖c p‖ * ‖c q‖ * (B / (1 + |v p-v q|)^4) := by
  obtain ⟨B,hB,h⟩ := packet χ hs hc
  refine ⟨B,hB,?_⟩
  intro c v L S
  have he (x : ℝ) : (χ x:ℂ) * (∑ p ∈ S, c p * tone (v p) L x) *
      star (∑ p ∈ S, c p * tone (v p) L x) =
      ((χ x * ‖∑ p ∈ S, c p * tone (v p) L x‖^2:ℝ):ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  have h' := h c v L S S
  simp_rw [he] at h'
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans h'

theorem fourier_packet (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ × ℝ → ℂ) (L : ℝ) (S T : Finset (ℝ × ℝ)),
    ‖∫ x : ℝ, (χ x:ℂ) * (∑ p ∈ S, c p * Complex.exp (Complex.I * (((p.1+p.2)*(L+x):ℝ):ℂ))) *
      star (∑ q ∈ T, c q * Complex.exp (Complex.I * (((q.1+q.2)*(L+x):ℝ):ℂ)))‖
    ≤ ∑ p ∈ S, ∑ q ∈ T, ‖c p‖ * ‖c q‖ * (B / (1 + |(p.1+p.2)-(q.1+q.2)|)^4) := by
  obtain ⟨B,hB,h⟩ := packet χ hs hc
  exact ⟨B,hB,fun c => h c (fun p => p.1+p.2)⟩

theorem fourier_diag (χ : ℝ → ℝ) (hs : ∀ n : ℕ, ContDiff ℝ n χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ × ℝ → ℂ) (L : ℝ) (S : Finset (ℝ × ℝ)),
    (∫ x : ℝ, χ x * ‖∑ p ∈ S, c p * Complex.exp (Complex.I * (((p.1+p.2)*(L+x):ℝ):ℂ))‖^2)
    ≤ ∑ p ∈ S, ∑ q ∈ S, ‖c p‖ * ‖c q‖ * (B / (1 + |(p.1+p.2)-(q.1+q.2)|)^4) := by
  obtain ⟨B,hB,h⟩ := diag χ hs hc
  exact ⟨B,hB,fun c => h c (fun p => p.1+p.2)⟩

end FourierPacket

end

section

open Real
namespace TailPacket

noncomputable def envelope (X j : ℕ) : ℝ :=
  let U := (X:ℝ)^4
  let B := (2:ℝ)^j
  if Real.exp ((Real.log X)^(2/3:ℝ)) ≤ B ∧ B ≤ U*Real.log (2*U)^2 then 1
  else Real.exp (-B/U) * Real.log (4*B)^2

private theorem sum_cap (s : Finset ℕ) (g : ℕ → ℝ) (R W : ℝ)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (h : ∀ j ∈ s, (j:ℝ) ≤ R ∧ g j ≤ W) :
    ∑ j ∈ s, g j ≤ (R+1)*W := by
  have hs : s ⊆ Finset.range (⌊R⌋₊+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h j hj).1))
  have hc : (s.card:ℝ) ≤ R+1 := by
    have hh := Finset.card_le_card hs
    rw [Finset.card_range] at hh
    calc
      (s.card:ℝ) ≤ ((⌊R⌋₊ + 1:ℕ):ℝ) := by exact_mod_cast hh
      _ ≤ R+1 := by push_cast; exact add_le_add (Nat.floor_le hR) le_rfl
  calc
    _ ≤ ∑ _j ∈ s, W := Finset.sum_le_sum fun j hj => (h j hj).2
    _ = (s.card:ℝ)*W := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hW

private noncomputable def farTerm (j : ℕ) := Real.log (4*(2:ℝ)^j)^4 / (2:ℝ)^j

private theorem far_summable : Summable farTerm := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one 4 (r := (2:ℝ)⁻¹) (by norm_num)
  refine (((summable_nat_add_iff 2).mpr hg).mul_left (4*(Real.log 2)^4)).congr ?_
  intro j
  unfold farTerm
  rw [show 4*(2:ℝ)^j = 2^(j+2) by rw [pow_add]; ring, Real.log_pow, inv_pow, pow_add]
  ring

private theorem exp_decay {U B : ℝ} (hu : 0 < U) (hB : 0 < B)
    (hQ : 1 ≤ Real.log (2*U)) (h : U * Real.log (2*U)^2 < B) :
    Real.exp (-B/U)^2 ≤ 1/B := by
  have h1 : Real.log (2*U)^2 < B/U := (lt_div_iff₀ hu).mpr (by rwa [mul_comm])
  have h2 : Real.log U ≤ Real.log (2*U) := Real.log_le_log hu (by linarith)
  have h3 : Real.log U ≤ B/U := by nlinarith only [h2, h1, hQ]
  have h4 := Real.log_le_sub_one_of_pos (div_pos hB hu)
  rw [Real.log_div hB.ne' hu.ne'] at h4
  rw [show 1/B = Real.exp (-Real.log B) by rw [Real.exp_neg, Real.exp_log hB, one_div],
    sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [h3,h4])

private theorem small_sum {X : ℕ} {s : Finset ℕ} {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ j ∈ s, Real.log ((2:ℝ)^j) ≤ L) :
    (∑ j ∈ s, (envelope X j)^2) ≤ 243 * L^5 := by
  refine (sum_cap s (fun j => (envelope X j)^2) (2*L) ((3*L)^4)
    (by linarith) (by positivity) ?_).trans ?_
  · intro j hj
    have hjlog := h j hj
    have hjreal : 0 ≤ (j:ℝ) := by positivity
    constructor
    · rw [Real.log_pow] at hjlog
      have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith only [hjlog, mul_le_mul_of_nonneg_left hlog hjreal]
    · unfold envelope
      dsimp only
      split
      · rw [one_pow]
        exact one_le_pow₀ (by linarith)
      · rw [mul_pow, ← pow_mul]
        have hE : Real.exp (-(2:ℝ)^j / (X:ℝ)^4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
        have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ Real.log (4*(2:ℝ)^j) := Real.log_nonneg (by linarith)
        have hb : Real.log (4*(2:ℝ)^j) ≤ 3*L := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,
            Real.log_pow]
          push_cast
          linarith [Real.log_two_lt_d9]
        exact (mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (Real.exp_pos _).le hE)).trans (pow_le_pow_left₀ hnn hb 4)
  · calc
      (2*L+1) * (3*L)^4 ≤ (3*L) * (3*L)^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

private theorem center_sum {X : ℕ} {s : Finset ℕ} {L : ℝ}
    (hL : 1 ≤ L) (hQ : Real.log (2*(X:ℝ)^4) ≤ 4*L)
    (hQ1 : 1 ≤ Real.log (2*(X:ℝ)^4)) (hx : 0 < (X:ℝ))
    (h : ∀ j ∈ s, Real.exp ((Real.log X)^(2/3:ℝ)) ≤ (2:ℝ)^j ∧
      (2:ℝ)^j ≤ (X:ℝ)^4 * Real.log (2*(X:ℝ)^4)^2) :
    (∑ j ∈ s, (envelope X j)^2) ≤ 25 * L := by
  refine (sum_cap s (fun j => (envelope X j)^2) (24*L) 1
    (by linarith) zero_le_one ?_).trans (by linarith)
  intro j hj
  constructor
  · have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hp : 0 < Real.log (2*(X:ℝ)^4) := by linarith
    have h1 := Real.log_le_log (by positivity) (h j hj).2
    have h2 := Real.log_le_sub_one_of_pos hp
    have h3 : Real.log ((X:ℝ)^4) ≤ Real.log (2*(X:ℝ)^4) :=
      Real.log_le_log (by positivity) (by linarith [show 0 < (X:ℝ)^4 by positivity])
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow (Real.log (2*(X:ℝ)^4))] at h1
    push_cast at h1
    linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j), hQ, h1, h2, h3]
  · simp only [envelope, ite_eq_left (h j hj), one_pow, le_rfl]

private theorem far_sum {X : ℕ} {s : Finset ℕ}
    (hQ1 : 1 ≤ Real.log (2*(X:ℝ)^4)) (hx : 0 < (X:ℝ))
    (h : ∀ j ∈ s, (X:ℝ)^4 * Real.log (2*(X:ℝ)^4)^2 < (2:ℝ)^j) :
    (∑ j ∈ s, (envelope X j)^2) ≤ ∑' j : ℕ, farTerm j := by
  refine (Finset.sum_le_sum (g := farTerm) ?_).trans
    (far_summable.sum_le_tsum s (fun j _ => by unfold farTerm; positivity))
  intro j hj
  have hE := exp_decay (by positivity) (by positivity) hQ1 (h j hj)
  unfold envelope farTerm
  dsimp only
  split
  · rename_i hbad
    exact ((h j hj).not_ge hbad.2).elim
  · rw [mul_pow, ← pow_mul, show (2:ℕ)*2 = 4 by rfl]
    exact (mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ Real.log (4*(2:ℝ)^j)^4)).trans_eq (by ring)

lemma sum_envelope : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ J : ℕ,
    (∑ j ∈ Finset.range J, (envelope X j)^2) ≤ C * (Real.log (2*(X:ℝ)))^(10/3:ℝ) := by
  classical
  have hM : 0 ≤ ∑' j : ℕ, farTerm j := tsum_nonneg fun j => by unfold farTerm; positivity
  refine ⟨268 + (∑' j : ℕ, farTerm j), by positivity, ?_⟩
  intro X hX J
  let L := Real.log (2*(X:ℝ))
  let U := (X:ℝ)^4
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X:ℝ) := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hxl : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hx).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hQ : Real.log (2*U) ≤ 4*L := by
    unfold L U
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity)]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hQ1 : 1 ≤ Real.log (2*U) := by
    unfold U
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  let P := fun j : ℕ => Real.exp ((Real.log X)^(2/3:ℝ)) ≤ (2:ℝ)^j
  let Q := fun j : ℕ => (2:ℝ)^j ≤ U * Real.log (2*U)^2
  let s := (Finset.range J).filter P
  have hlt : 1 ≤ L^(2/3:ℝ) := Real.one_le_rpow hL (by norm_num)
  have hsmall : (∑ j ∈ (Finset.range J).filter (fun j => ¬ P j), (envelope X j)^2)
      ≤ 243 * L^(10/3:ℝ) := by
    rw [show L^(10/3:ℝ) = (L^(2/3:ℝ))^5 by
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ L)]; norm_num]
    apply small_sum hlt
    intro j hj
    have hn : (2:ℝ)^j < Real.exp ((Real.log X)^(2/3:ℝ)) :=
      lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hlog := Real.log_le_log (by positivity) hn.le
    rw [Real.log_exp] at hlog
    exact hlog.trans (Real.rpow_le_rpow (by linarith)
      (Real.log_le_log hx (by linarith)) (by norm_num))
  have hcenter : (∑ j ∈ s.filter Q, (envelope X j)^2) ≤ 25 * L := by
    apply center_sum hL hQ hQ1 hx
    intro j hj
    obtain ⟨hj, hq⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_filter.mp hj).2, hq⟩
  have hfar : (∑ j ∈ s.filter (fun j => ¬ Q j), (envelope X j)^2) ≤
      ∑' j : ℕ, farTerm j := by
    apply far_sum hQ1 hx
    intro j hj
    exact lt_of_not_ge (Finset.mem_filter.mp hj).2
  have hpow : L ≤ L^(10/3:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ) ≤ 10/3)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) P,
    ← Finset.sum_filter_add_sum_filter_not s Q]
  change _ ≤ (268 + (∑' j : ℕ, farTerm j)) * L^(10/3:ℝ)
  linarith only [hsmall, hcenter, hfar, hpow, mul_le_mul_of_nonneg_left (hL.trans hpow) hM]

end TailPacket

end

open Finset
open scoped ComplexConjugate

noncomputable section
namespace TriangleSD4Pack

def rho (y : ℝ) : ℂ := 1 / 2 + (y : ℂ) * Complex.I
def wt (y : ℝ) : ℝ := analyticOrderNatAt riemannZeta (rho y)

lemma wt_nonneg (y : ℝ) : 0 ≤ wt y := Nat.cast_nonneg _

lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

def good (Y : ℝ) (S : Finset ℝ) : Prop :=
  ∀ y ∈ S, 10 ≤ y ∧ y ≤ Y ∧ riemannZeta (rho y) = 0

lemma good.subset {Y : ℝ} {S U : Finset ℝ} (h : good Y S) (hu : U ⊆ S) :
    good Y U := fun y hy => h y (hu hy)

lemma zero_of_mult {y : ℝ} (hm : 0 < analyticOrderNatAt riemannZeta (rho y)) :
    riemannZeta (rho y) = 0 := by
  by_contra h
  have hne : rho y ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    rw [rho_re, Complex.one_re] at this
    norm_num at this
  have ho := (analyticOn_riemannZeta _ hne).analyticOrderAt_eq_zero.mpr h
  simp [analyticOrderNatAt, ho] at hm

set_option maxHeartbeats 800000 in
lemma unit_bound {Y : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ} (hS : good Y S)
    (a : ℝ) (ha : ∀ y ∈ S, a ≤ y ∧ y ≤ a + 1) :
    ∑ y ∈ S, wt y ≤ 100 * Real.log Y := by
  classical
  by_cases hs : S.Nonempty
  · let T := max 10 a
    have hT : 10 ≤ T := le_max_left _ _
    obtain ⟨z, hz⟩ := hs
    have hTY : T ≤ Y := (max_le (hS z hz).1 (ha z hz).1).trans (hS z hz).2.1
    have hlogTY := Real.log_le_log (by linarith : 0 < T) hTY
    have hc_ge12 : (12 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have he1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      nlinarith
    obtain ⟨Zhi, hZhimem, hZhibd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+1) (by linarith)
    obtain ⟨Zlo, hZlomem, hZlobd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T-1) (by linarith)
    have hsub : Zlo ⊆ Zhi := by
      intro s hs'
      obtain ⟨h1,h2,h3,h4,h5⟩ := (hZlomem s).mp hs'
      exact (hZhimem s).mpr ⟨h1,h2,h3,by linarith,h5⟩
    have hSS : S.image rho ⊆ Zhi \ Zlo := by
      intro s hs'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hs'
      obtain ⟨hy1, _, hy3⟩ := hS y hy
      have hyv : T ≤ y := max_le hy1 (ha y hy).1
      have hyu : y ≤ T + 1 := (ha y hy).2.trans (add_le_add_left (le_max_right _ _) _)
      rw [mem_sdiff, hZhimem, hZlomem, rho_re, rho_im]
      refine ⟨⟨by norm_num, by norm_num, by linarith, hyu, hy3⟩, ?_⟩
      intro h
      linarith [h.2.2.2.1]
    have hinj : Function.Injective rho := by
      intro x y h
      simpa only [rho_im] using congrArg Complex.im h
    have hsum_diff : ∑ y ∈ S, wt y ≤
        ((∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) -
        ((∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by
      have h1 := sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hSS
      rw [sum_image hinj.injOn] at h1
      have h2 : (∑ y ∈ S, analyticOrderNatAt riemannZeta (rho y)) +
          ∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r ≤
          ∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r := by
        exact (Nat.add_le_add_right h1 _).trans_eq (sum_sdiff hsub)
      rw [le_sub_iff_add_le]
      unfold wt
      exact_mod_cast h2
    set c : ℝ := 2 * Real.pi * Real.exp 1
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hMdiff : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
        ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) ≤ Real.log (T + 1) + 1 := by
      have hlog_eq : Real.log ((T + 1) / c) - Real.log ((T - 1) / c) = Real.log ((T + 1) / (T - 1)) := by
        rw [← Real.log_div (ne_of_gt (div_pos (by linarith) hc_pos)) (ne_of_gt (div_pos (by linarith) hc_pos))]
        congr 1; field_simp [hc_pos.ne']
      have hlog_rat : Real.log ((T + 1) / (T - 1)) ≤ 2 / (T - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T + 1) (by linarith : 0 < T - 1))
        have h2 : (T + 1) / (T - 1) - 1 = 2 / (T - 1) := by field_simp [show T - 1 ≠ 0 by linarith]; ring
        linarith
      have hid : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
          ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) =
          (2 * Real.log ((T + 1) / c) + (T - 1) * (Real.log ((T + 1) / c) - Real.log ((T - 1) / c))) /
            (2 * Real.pi) := by ring
      rw [hid, hlog_eq]
      have hterm1 : Real.log ((T + 1) / c) ≤ Real.log (T + 1) :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
      have hterm2 : (T - 1) * Real.log ((T + 1) / (T - 1)) ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat (by linarith : 0 ≤ T - 1)
        have hcancel : (T - 1) * (2 / (T - 1)) = 2 := by field_simp [show T - 1 ≠ 0 by linarith]
        linarith
      have hnum : 2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1)) ≤
          2 * Real.log (T + 1) + 2 := by linarith
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hlog_nn : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
      calc (2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1))) / (2 * Real.pi)
          ≤ (2 * Real.log (T + 1) + 2) / (2 * Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * Real.log (T + 1) + 2) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi
        _ = Real.log (T + 1) + 1 := by ring
    have hlog_hi : Real.log (T + 1) ≤ 2 * Real.log T := by
      have hsq : T + 1 ≤ T ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h1; norm_num at h1; exact h1
    have hlog_lo : Real.log (T - 1) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
    have hup := (abs_le.mp hZhibd).2
    have hlo := (abs_le.mp hZlobd).1
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    linarith




lemma half_gamma (y : ℝ) :
    ‖Complex.Gamma (rho y)‖^2 = Real.pi / Real.cosh (Real.pi * y) := by
  have hc : conj (rho y) = 1 - rho y := by
    apply Complex.ext <;> simp [rho]
    norm_num
  have hs : Complex.sin (Real.pi * rho y) = (Real.cosh (Real.pi*y) : ℂ) := by
    rw [show (Real.pi : ℂ) * rho y = (Real.pi : ℂ)/2 + ((Real.pi*y : ℝ) : ℂ)*Complex.I by
      unfold rho; push_cast; ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
        Complex.cos_mul_I, Complex.ofReal_cosh, one_mul, zero_mul, add_zero]
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_mul_Gamma_one_sub, hs, Complex.ofReal_div]

lemma plus_gamma {v : ℝ} (hv : 0 < v) :
    ‖Complex.Gamma (2 + (v:ℂ)*Complex.I)‖^2 =
    (1+v^2) * (Real.pi*v / Real.sinh (Real.pi*v)) := by
  let s := (v:ℂ)*Complex.I
  have hne : s ≠ 0 := mul_ne_zero (by exact_mod_cast hv.ne') Complex.I_ne_zero
  have hne' : s+1 ≠ 0 := by
    intro h
    have t := congrArg Complex.re h
    simp [s] at t
  have hc : conj (s+1) = 1 - s := by simp [s]; ring
  have hs : Complex.sin (Real.pi * s) = (Real.sinh (Real.pi*v) : ℂ)*Complex.I := by
    rw [show (Real.pi:ℂ) * s = ((Real.pi*v : ℝ):ℂ)*Complex.I by unfold s; push_cast;ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hg : ‖Complex.Gamma (s+1)‖^2 = Real.pi*v / Real.sinh (Real.pi*v) := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
       Complex.Gamma_add_one s hne, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs]
    unfold s
    push_cast
    field_simp [Complex.I_ne_zero]
  have hnorm : ‖s+1‖^2 = 1 + v^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [s, pow_two]
  rw [show (2:ℂ)+(v:ℂ)*Complex.I = s + 1 + 1 by unfold s; ring,
    Complex.Gamma_add_one (s+1) hne', norm_mul, mul_pow, hg, hnorm]

lemma sinh_upper {v : ℝ} (hv : 0 < v) :
    Real.sinh (Real.pi*v) * (v+1) ≤ 5 * v * Real.exp (Real.pi*v) := by
  let x := Real.pi*v
  have h1 : Real.sinh x ≤ x * Real.exp x := by
    rw [Real.sinh_eq]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show -x-x+x = -x by ring] at h
    linarith
  have h2 : Real.sinh x ≤ Real.exp x := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos x, Real.exp_pos (-x)]
  have hx : x ≤ 4*v := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hv.le
  change Real.sinh x * (v+1) ≤ 5*v*Real.exp x
  linarith [mul_le_mul_of_nonneg_right h2 hv.le,
    mul_le_mul_of_nonneg_right hx (Real.exp_pos x).le]

lemma cosh_lower (y z : ℝ) :
    Real.exp (Real.pi*(y+z)) ≤ 4 * Real.cosh (Real.pi*y) * Real.cosh (Real.pi*z) := by
  have h (x : ℝ) : Real.exp x ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  rw [mul_add, Real.exp_add]
  linarith [mul_le_mul (h (Real.pi*y)) (h (Real.pi*z)) (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (Real.cosh_pos _).le)]

set_option maxHeartbeats 600000 in
lemma gamma_ratio {y z : ℝ} (hv : 0 < y+z) :
    ‖Complex.Gamma (rho y)‖ * ‖Complex.Gamma (rho z)‖ /
    ‖Complex.Gamma (1+rho y+rho z)‖ ≤ 20 / ((y+z+1)*Real.sqrt (y+z+1)) := by
  have hir : 1 + rho y + rho z = (2:ℂ)+((y+z:ℝ):ℂ)*Complex.I := by
    unfold rho; push_cast; ring
  rw [hir]
  have hav : 0 < y+z+1 := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,half_gamma,half_gamma,plus_gamma hv,div_pow,mul_pow,Real.sq_sqrt hav.le]
  let v := y+z
  have hp := Real.pi_pos
  have hs := Real.sinh_pos_iff.mpr (mul_pos hp hv)
  have hc := Real.cosh_pos (Real.pi*y)
  have hd := Real.cosh_pos (Real.pi*z)
  have h1 : Real.sinh (Real.pi*v)*(v+1) ≤
      20 * v * Real.cosh (Real.pi*y) * Real.cosh (Real.pi*z) := by
    exact (sinh_upper hv).trans ((mul_le_mul_of_nonneg_left (cosh_lower y z)
      (by positivity : 0 ≤ 5*v)).trans_eq (by ring))
  have h2 : Real.pi * (v+1)^2 ≤ 20 * (1+v^2) := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (v+1)),sq_nonneg (v-1)]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  dsimp [v] at h3
  field_simp
  linarith only [h3]



def zeros (S : Finset ℝ) : Prop := ∀ y ∈ S, 0 < y ∧ riemannZeta (rho y) = 0

lemma zeros.subset {S T : Finset ℝ} (h : zeros S) (hs : T ⊆ S) : zeros T :=
  fun y hy => h y (hs hy)

lemma base_count {S : Finset ℝ} (h : zeros S) (hs : ∀ y ∈ S, y ≤ 11) :
    ∑ y ∈ S, wt y ≤ 10 := by
  obtain ⟨Z,hZ,hm⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit 11 (by norm_num)
  have hss : S.image rho ⊆ Z := by
    intro s hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    rw [hZ,rho_re,rho_im]
    exact ⟨by norm_num,by norm_num,(h y hy).1,hs y hy,(h y hy).2⟩
  have hinj : Function.Injective rho := by
    intro x y he
    simpa only [rho_im] using congrArg Complex.im he
  have hsum := sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hss
  rw [sum_image hinj.injOn] at hsum
  have hr : ∑ y ∈ S, wt y ≤ ((∑ r ∈ Z, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by
    unfold wt
    exact_mod_cast hsum
  have hlog : Real.log (11 / (2*Real.pi*Real.exp 1)) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three,Real.exp_one_gt_two]
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 11 / (2*Real.pi)) hlog
  linarith [(abs_le.mp hm).2, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11)]

lemma interval_count {S : Finset ℝ} (h : zeros S) (n : ℕ)
    (hs : ∀ y ∈ S, y < (n:ℝ)+1)
    (a : ℝ) (ha : ∀ y ∈ S, a ≤ y ∧ y ≤ a+1) :
    ∑ y ∈ S, wt y ≤ 1300 * Real.log ((n:ℝ)+2) := by
  have hl : 1/2 ≤ Real.log ((n:ℝ)+2) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ n+2 by simp)]
  by_cases h10 : 10 ≤ a
  · let Y := Real.exp 6 * ((n:ℝ)+2)
    have hY : Real.log Y = 6 + Real.log ((n:ℝ)+2) := by
      unfold Y
      rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    have hS : good Y S := by
      intro y hy
      refine ⟨h10.trans (ha y hy).1,?_,(h y hy).2⟩
      have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 6)
      unfold Y
      exact (show y ≤ (n:ℝ)+2 by linarith [hs y hy]).trans
        (le_mul_of_one_le_left (by positivity) he)
    linarith [unit_bound (by linarith : 6 ≤ Real.log Y) hS a ha]
  · have h11 : ∀ y ∈ S, y ≤ 11 := by
      intro y hy
      linarith [(ha y hy).2]
    linarith [base_count h h11]

lemma total_count {S : Finset ℝ} (h : zeros S) (n : ℕ)
    (hs : ∀ y ∈ S, y < (n:ℝ)+1) :
    ∑ y ∈ S, wt y ≤ ((n:ℝ)+1) * (1300 * Real.log ((n:ℝ)+2)) := by
  have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range (n+1) := by
    intro y hy
    rw [mem_range, Nat.floor_lt (h y hy).1.le]
    simpa using hs y hy
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _i ∈ range (n+1), 1300 * Real.log ((n:ℝ)+2) := by
      apply sum_le_sum
      intro i _
      apply interval_count (h.subset (filter_subset _ _)) n
        (fun y hy => hs _ (mem_filter.mp hy).1) (i : ℝ)
      intro y hy
      obtain ⟨hy, hi⟩ := mem_filter.mp hy
      rw [← hi]
      exact ⟨Nat.floor_le (h y hy).1.le,(Nat.lt_floor_add_one y).le⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; rfl



abbrev Pair := ℝ × ℝ
abbrev v (p : Pair) : ℝ := p.1 + p.2
def band (S : Finset ℝ) (a b : ℝ) : Finset Pair :=
  (S ×ˢ S).filter (fun p => a ≤ v p ∧ v p < b)
def block (S : Finset ℝ) (n : ℕ) := band S n ((n:ℝ)+1)
def weight (p : Pair) := wt p.1 * wt p.2
def amp (U : ℝ) (p : Pair) :=
  ‖((((analyticOrderNatAt riemannZeta (rho p.1)) *
      (analyticOrderNatAt riemannZeta (rho p.2)):ℕ):ℂ) *
    (Real.exp (-(v p)/U):ℂ) * Complex.Gamma (rho p.1) * Complex.Gamma (rho p.2) /
    Complex.Gamma (1+rho p.1+rho p.2))‖

lemma amp_ge (U : ℝ) (p : Pair) : 0 ≤ amp U p := norm_nonneg _

lemma pair_count {S : Finset ℝ} (h : zeros S) (n : ℕ) :
    ∑ p ∈ block S n, weight p ≤
    ((n:ℝ)+1)*(1300 * Real.log ((n:ℝ)+2))^2 := by
  let T := S.filter (fun y => y < (n:ℝ)+1)
  have ht : zeros T := h.subset (filter_subset _ _)
  have hs : ∀ y ∈ T, y < (n:ℝ)+1 := fun y hy => (mem_filter.mp hy).2
  have he : block S n = block T n := by
    apply Finset.ext
    intro p
    simp only [block,band,mem_filter,mem_product,T,v]
    constructor
    · rintro ⟨⟨hy,hz⟩,h1,h2⟩
      exact ⟨⟨⟨hy,by linarith [(h _ hz).1]⟩,⟨hz,by linarith [(h _ hy).1]⟩⟩,h1,h2⟩
    · exact fun hp => ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.2⟩
  rw [he]
  unfold block band
  rw [sum_filter, sum_product]
  calc
    _ ≤ ∑ y ∈ T, wt y * (1300 * Real.log ((n:ℝ)+2)) := by
      apply sum_le_sum
      intro y _
      simp only [weight,v]
      rw [← sum_filter (s:=T) (fun z => (n:ℝ) ≤ y+z ∧ y+z < (n:ℝ)+1) (fun z => wt y * wt z),← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg y)
      apply interval_count (ht.subset (filter_subset _ _)) n
        (fun z hz => hs _ (mem_filter.mp hz).1) (n-y)
      intro z hz
      have hp := (mem_filter.mp hz).2
      exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
    _ ≤ _ := by
      rw [← sum_mul]
      have hn : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
      exact (mul_le_mul_of_nonneg_right (total_count ht n hs)
        (by positivity : 0 ≤ 1300*Real.log ((n:ℝ)+2))).trans_eq (by ring)

def K : ℝ := 20 * 1300^2

lemma Kpos : 0 < K := by norm_num [K]

lemma amp_upper {U : ℝ} (hu : 0 < U) {p : Pair} {n : ℕ} (hp : (n:ℝ) ≤ v p)
    (hp' : 0 < v p) :
    amp U p ≤ weight p * (Real.exp (-(n:ℝ)/U) *
      (20 / (((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)))) := by
  have hnorm : amp U p = weight p * (Real.exp (-(v p)/U) *
      (‖Complex.Gamma (rho p.1)‖ * ‖Complex.Gamma (rho p.2)‖ /
        ‖Complex.Gamma (1+rho p.1+rho p.2)‖)) := by
    unfold amp weight wt
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    push_cast
    ring
  rw [hnorm]
  have hv : (n:ℝ)+1 ≤ v p + 1 := by linarith
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nonneg _) (wt_nonneg _))
  refine mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hp) hu.le))
    ((gamma_ratio hp').trans ?_) (by positivity) (by positivity)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul hv (Real.sqrt_le_sqrt hv) (by positivity) (by unfold v at hp'; linarith))

lemma mass {S : Finset ℝ} (h : zeros S) {U : ℝ} (hu : 0 < U) (n : ℕ) :
    ∑ p ∈ block S n, amp U p ≤
      K*Real.exp (-(n:ℝ)/U)*Real.log ((n:ℝ)+2)^2/Real.sqrt ((n:ℝ)+1) := by
  let d := Real.exp (-(n:ℝ)/U) * (20 / (((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)))
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    _ ≤ ∑ p ∈ block S n, weight p * d := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hl,_⟩ := mem_filter.mp hp
      obtain ⟨hy,hz⟩ := mem_product.mp hp
      exact amp_upper hu hl (add_pos (h _ hy).1 (h _ hz).1)
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right (pair_count h n) hd).trans_eq ?_
      unfold d K
      field_simp



def kernel (L : ℝ) (n m : ℕ) := 1 / (1+L^2 + (Nat.dist n m:ℝ))^4
lemma kernel_ge (L : ℝ) (n m : ℕ) : 0 ≤ kernel L n m := by unfold kernel; positivity

lemma kernel_symm (L : ℝ) (n m : ℕ) : kernel L n m = kernel L m n := by
  unfold kernel
  rw [Nat.dist_comm]

lemma quartic_sum (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ i ∈ range N, 1/(x+(i:ℝ))^4 ≤ 8/x^3 := by
  have hp : 0 < x := by linarith
  let g := fun n : ℕ => 8/(x+(n:ℝ))^3
  have step (y : ℝ) (hy : 1 ≤ y) : 1/y^4 ≤ 8/y^3 - 8/(y+1)^3 := by
    have hy0 : 0 < y := by linarith
    field_simp
    have h1 := pow_le_pow_left₀ (show 0 ≤ y+1 by linarith)
      (show y+1 ≤ 2*y by linarith) 3
    nlinarith [sq_nonneg y,pow_nonneg hy0.le 3]
  have h (i : ℕ) : 1/(x+(i:ℝ))^4 ≤ g i - g (i+1) := by
    unfold g
    push_cast
    rw [← add_assoc]
    exact step _ (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  refine (sum_le_sum (fun i (_ : i ∈ range N) => h i)).trans ?_
  rw [sum_range_sub' g]
  have hn : 0 ≤ g N := by unfold g; positivity
  have h0 : g 0 = 8/x^3 := by simp [g]
  linarith

lemma kernel_row (L : ℝ) {N n : ℕ} (hn : n ∈ range N) :
    ∑ m ∈ range N, kernel L n m ≤ 16/(1+L^2)^3 := by
  have hl : 1 ≤ 1+L^2 := by nlinarith
  have h (s : Finset ℕ) (hs : s ⊆ range N) (hi : Set.InjOn (Nat.dist n) ↑s) :
      ∑ m ∈ s, kernel L n m ≤ 8/(1+L^2)^3 := by
    have hf : s.image (Nat.dist n) ⊆ range N := by
      intro i hi'
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hi'
      have h1 := mem_range.mp (hs hm)
      have h2 := mem_range.mp hn
      rw [mem_range]
      rcases le_total n m with h|h
      · rw [Nat.dist_eq_sub_of_le h]; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; omega
    have hsub := sum_le_sum_of_subset_of_nonneg
      (f:=fun i : ℕ => 1/(1+L^2 + (i:ℝ))^4) hf (by intros; positivity)
    rw [sum_image hi] at hsub
    exact hsub.trans (quartic_sum N hl)
  rw [← sum_filter_add_sum_filter_not _ (fun m => n ≤ m) (kernel L n)]
  have h1 := h ((range N).filter (fun m => n ≤ m)) (filter_subset _ _) (by
    intro a ha b hb he
    rw [Nat.dist_eq_sub_of_le (mem_filter.mp ha).2,
      Nat.dist_eq_sub_of_le (mem_filter.mp hb).2] at he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega)
  have h2 := h ((range N).filter (fun m => ¬n ≤ m)) (filter_subset _ _) (by
    intro a ha b hb he
    have ha' := le_of_not_ge (mem_filter.mp ha).2
    have hb' := le_of_not_ge (mem_filter.mp hb).2
    rw [Nat.dist_eq_sub_of_le_right ha', Nat.dist_eq_sub_of_le_right hb'] at he
    omega)
  exact (add_le_add h1 h2).trans_eq (by ring)


lemma freq_distance {S : Finset ℝ} {n m : ℕ} {p q : Pair}
    (hp : p ∈ block S n) (hq : q ∈ block S m) :
    (Nat.dist n m:ℝ) ≤ 1+|v p-v q| := by
  obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hp
  obtain ⟨_, hq1, hq2⟩ := mem_filter.mp hq
  rcases le_total m n with h|h
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]
    linarith [le_abs_self (v p-v q)]
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
    linarith [neg_le_abs (v p-v q)]



def dyad (S : Finset ℝ) (j : ℕ) := band S (2^j) (2^(j+1))


lemma short_count {S : Finset ℝ} (h : zeros S) (n : ℕ)
    (hs : ∀ y ∈ S, y < (n:ℝ)+1) {c : ℝ} (hc : 0 ≤ c) (ht : ∀ y ∈ S, y ≤ c) :
    ∑ y ∈ S, wt y ≤ (c+1) * (1300 * Real.log ((n:ℝ)+2)) := by
  have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range (⌊c⌋₊+1) := fun y hy =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (ht y hy)))
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _i ∈ range (⌊c⌋₊+1), 1300 * Real.log ((n:ℝ)+2) := by
      apply sum_le_sum
      intro i _
      apply interval_count (h.subset (filter_subset _ _)) n
        (fun y hy => hs _ (mem_filter.mp hy).1) (i : ℝ)
      intro y hy
      obtain ⟨hy, hi⟩ := mem_filter.mp hy
      rw [← hi]
      exact ⟨Nat.floor_le (h y hy).1.le,(Nat.lt_floor_add_one y).le⟩
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hc])
        (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))

lemma side_count {S : Finset ℝ} (h : zeros S) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {Q : Finset Pair} (hq : Q ⊆ block S n) (hx : ∀ p ∈ Q, p.1 ≤ c) :
    ∑ p ∈ Q, weight p ≤ (c+1)*(1300 * Real.log ((n:ℝ)+2))^2 := by
  let T := S.filter (fun y => y < (n:ℝ)+1)
  let A := T.filter (fun y => y ≤ c)
  have ht : zeros T := h.subset (filter_subset _ _)
  have ha : zeros A := ht.subset (filter_subset _ _)
  have hs : ∀ y ∈ T, y < (n:ℝ)+1 := fun y hy => (mem_filter.mp hy).2
  let Q' := (A ×ˢ T).filter (fun p => (n:ℝ) ≤ v p ∧ v p < (n:ℝ)+1)
  have hsub : Q ⊆ Q' := by
    intro p hp
    obtain ⟨hs',hl,hu⟩ := mem_filter.mp (hq hp)
    obtain ⟨hy,hz⟩ := mem_product.mp hs'
    have h1 : p.1 ∈ T := mem_filter.mpr ⟨hy, by unfold v at hu; linarith [(h _ hz).1]⟩
    have h2 : p.2 ∈ T := mem_filter.mpr ⟨hz, by unfold v at hu; linarith [(h _ hy).1]⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1,hx p hp⟩,h2⟩,hl,hu⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (wt_nonneg _) (wt_nonneg _))).trans ?_
  unfold Q'
  rw [sum_filter,sum_product]
  calc
    _ ≤ ∑ y ∈ A, wt y * (1300 * Real.log ((n:ℝ)+2)) := by
      apply sum_le_sum
      intro y _
      simp only [v]
      rw [← sum_filter (s:=T) (fun z => (n:ℝ) ≤ y+z ∧ y+z < (n:ℝ)+1) (fun z => wt y * wt z),← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg y)
      apply interval_count (ht.subset (filter_subset _ _)) n
        (fun z hz => hs _ (mem_filter.mp hz).1) (n-y)
      intro z hz
      have hp := (mem_filter.mp hz).2
      exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
    _ ≤ _ := by
      rw [← sum_mul]
      have hn : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      exact (mul_le_mul_of_nonneg_right (short_count ha n
        (fun y hy => hs y (mem_filter.mp hy).1) hc (fun _ hy => (mem_filter.mp hy).2))
        (by positivity : 0 ≤ 1300*Real.log ((n:ℝ)+2))).trans_eq (by ring)

lemma short_pair_count {S : Finset ℝ} (h : zeros S) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {Q : Finset Pair} (hq : Q ⊆ block S n) (hx : ∀ p ∈ Q, min p.1 p.2 ≤ c) :
    ∑ p ∈ Q, weight p ≤ 2 * (c+1)*(1300 * Real.log ((n:ℝ)+2))^2 := by
  let R := Q.filter (fun p => ¬ p.1 ≤ c)
  have hsub : R.image Prod.swap ⊆ block S n := by
    intro p hp
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hl,hu⟩ := mem_filter.mp (hq (mem_filter.mp hq').1)
    obtain ⟨hy,hz⟩ := mem_product.mp hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩, by simpa [v,add_comm] using hl,
      by simpa [v,add_comm] using hu⟩
  have hright : ∑ p ∈ R, weight p ≤ (c+1)*(1300 * Real.log ((n:ℝ)+2))^2 := by
    have he : ∑ p ∈ R, weight p = ∑ p ∈ R.image Prod.swap, weight p := by
      rw [sum_image Prod.swap_injective.injOn]
      exact sum_congr rfl (fun p _ => mul_comm _ _)
    rw [he]
    apply side_count h n hc hsub
    intro p hp
    obtain ⟨q,hq',rfl⟩ := mem_image.mp hp
    obtain ⟨hm,ha⟩ := mem_filter.mp hq'
    exact (min_le_iff.mp (hx q hm)).resolve_left ha
  rw [← sum_filter_add_sum_filter_not Q (fun p => p.1 ≤ c)]
  exact (add_le_add (side_count h n hc ((filter_subset _ Q).trans hq)
    (fun p hp => (mem_filter.mp hp).2)) hright).trans_eq (by ring)



abbrev height (j : ℕ) : ℝ := 2^j
lemma height_ge (j : ℕ) : 1 ≤ height j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma height_pos (j : ℕ) : 0 < height j := lt_of_lt_of_le one_pos (height_ge j)

abbrev bins (j : ℕ) := Ico (2^j:ℕ) (2*2^j)
lemma bins_size (j : ℕ) : ((bins j).card:ℝ) = height j := by
  unfold bins height
  rw [Nat.card_Ico,show 2*2^j-2^j = (2^j:ℕ) by omega]
  push_cast
  rfl

lemma bin_limits {n j : ℕ} (hn : n ∈ bins j) : height j ≤ n ∧ (n:ℝ)+1 ≤ 2*height j := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  unfold height
  exact ⟨by exact_mod_cast h1, by exact_mod_cast (show n+1 ≤ 2*2^j from h2)⟩

abbrev mid (X j : ℕ) : Prop :=
  Real.exp ((Real.log X)^(2/3:ℝ)) ≤ height j ∧
    height j ≤ (X:ℝ)^4*Real.log (2*(X:ℝ)^4)^2

abbrev cut (j : ℕ) : ℝ := height j/Real.log (2*height j)^2

abbrev mainband (X j : ℕ) (p : Pair) : Prop :=
  mid X j ∧ cut j < min p.1 p.2

def profile (X j : ℕ) : ℝ :=
  if mid X j then 1 else Real.exp (-height j/(X:ℝ)^4)*Real.log (4*height j)^2

lemma profile_ge (X j : ℕ) : 0 ≤ profile X j := by unfold profile; split <;> positivity

lemma small_log (j : ℕ) : Real.log (2*height j)^2 ≤ 8*height j := by
  have hp : 0 < 2*height j := mul_pos (by norm_num) (height_pos _)
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at h1
  have h2 : 0 ≤ Real.log (2*height j) := Real.log_nonneg (by linarith [height_ge j])
  have h3 := pow_le_pow_left₀ h2
    (show Real.log (2*height j) ≤ 2*Real.sqrt (2*height j) by linarith) 2
  nlinarith [Real.sq_sqrt hp.le]

lemma log_cmp {n j : ℕ} (hn : n ∈ bins j) :
    Real.log ((n:ℝ)+2) ≤ 2*Real.log (2*height j) := by
  obtain ⟨_,hu⟩ := bin_limits hn
  have hb := height_ge j
  have hs : (n:ℝ)+2 ≤ (2*height j)^2 := by nlinarith
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at hl
  norm_num at hl
  exact hl

lemma cut_bound {n j : ℕ} (hn : n ∈ bins j) :
    (cut j+1)*Real.log ((n:ℝ)+2)^2 ≤ 36 * height j := by
  have hln : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hb := height_pos j
  have hl : 0 < Real.log (2*height j) := Real.log_pos (by linarith [height_ge j])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hln (log_cmp hn) 2)
    (by unfold cut; positivity : 0 ≤ cut j+1)).trans ?_
  unfold cut
  have he : height j / Real.log (2*height j)^2 * Real.log (2*height j)^2 = height j :=
    div_mul_cancel₀ _ (by positivity)
  linarith [small_log j]



def D : ℝ := 72 * K
lemma Dpos : 0 < D := mul_pos (by norm_num) Kpos

lemma short_unit {S : Finset ℝ} (h : zeros S) {n j : ℕ} (hn : n ∈ bins j)
    {U : ℝ} (hu : 0 < U) {Q : Finset Pair} (hq : Q ⊆ block S n)
    (hs : ∀ p ∈ Q, min p.1 p.2 ≤ cut j) :
    ∑ p ∈ Q, amp U p ≤ D / Real.sqrt (height j) := by
  have hb := height_pos j
  have hc : 0 ≤ cut j := by unfold cut; positivity
  have hs' := short_pair_count h n hc hq hs
  have h1 : ∑ p ∈ Q, weight p ≤ (72*(1300:ℝ)^2)*height j := by
    linarith [cut_bound hn]
  let c := 20 / (height j * Real.sqrt (height j))
  have hc' : 0 ≤ c := by unfold c; positivity
  have hl : height j ≤ (n:ℝ)+1 := by linarith [(bin_limits hn).1]
  calc
    _ ≤ ∑ p ∈ Q, weight p * c := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hv,_⟩ := mem_filter.mp (hq hp)
      obtain ⟨hy,hz⟩ := mem_product.mp hp'
      refine (amp_upper hu hv (add_pos (h _ hy).1 (h _ hz).1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nonneg _) (wt_nonneg _))
      have he : Real.exp (-(n:ℝ)/U) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hu.le)
      refine (mul_le_of_le_one_left (by positivity) he).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul hl (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right h1 hc').trans_eq ?_
      unfold c D K
      field_simp

lemma plain_unit {S : Finset ℝ} (h : zeros S) {n j : ℕ} (hn : n ∈ bins j)
    {U : ℝ} (hu : 0 < U) {Q : Finset Pair} (hq : Q ⊆ block S n) :
    ∑ p ∈ Q, amp U p ≤
      K * (Real.exp (-height j/U)*Real.log (4*height j)^2) / Real.sqrt (height j) := by
  have hb := height_pos j
  have hh := height_ge j
  obtain ⟨hl,hr⟩ := bin_limits hn
  have h0 : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have h1 : Real.log ((n:ℝ)+2) ≤ Real.log (4*height j) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.exp (-(n:ℝ)/U) ≤ Real.exp (-height j/U) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hl) hu.le)
  refine (sum_le_sum_of_subset_of_nonneg hq (fun p _ _ => amp_ge U p)).trans
    ((mass h hu n).trans ?_)
  rw [← mul_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2 Kpos.le)
    (pow_le_pow_left₀ h0 h1 _) (sq_nonneg _) (mul_nonneg Kpos.le (Real.exp_pos _).le))
    (Real.sqrt_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (by have := Kpos; positivity) (by positivity) (Real.sqrt_le_sqrt (by linarith))

lemma bad_unit {S : Finset ℝ} (h : zeros S) {n j : ℕ} (hn : n ∈ bins j)
    {X : ℕ} (hx : 3 ≤ X) {Q : Finset Pair} (hq : Q ⊆ block S n)
    (hout : ∀ p ∈ Q, ¬mainband X j p) :
    ∑ p ∈ Q, amp ((X:ℝ)^4) p ≤ D * profile X j / Real.sqrt (height j) := by
  have hu : 0 < (X:ℝ)^4 := by positivity
  unfold profile
  split
  · rename_i hm
    rw [mul_one]
    apply short_unit h hn hu hq
    intro p hp
    exact le_of_not_gt (fun hv => hout p hp ⟨hm,hv⟩)
  · refine (plain_unit h hn hu hq).trans ?_
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith [Kpos]) (by positivity)



abbrev cell (R : Finset Pair) (n : ℕ) := R.filter (fun p => (n:ℝ) ≤ v p ∧ v p < (n:ℝ)+1)

lemma cell_block {R : Finset Pair} {S : Finset ℝ} {j : ℕ} (hr : R ⊆ dyad S j) (n : ℕ) :
    cell R n ⊆ block S n := by
  intro p hp
  obtain ⟨hp',hv⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (hr hp')).1,hv⟩

lemma sum_cells {R : Finset Pair} {S : Finset ℝ} {j : ℕ} (hr : R ⊆ dyad S j)
    (f : Pair → ℝ) :
    ∑ p ∈ R, f p = ∑ n ∈ bins j, ∑ p ∈ cell R n, f p := by
  have hm : ∀ p ∈ R, ⌊v p⌋₊ ∈ bins j := by
    intro p hp
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (hr hp)
    have hv : 0 ≤ v p := (height_pos j).le.trans hl
    rw [mem_Ico, Nat.le_floor_iff hv, Nat.floor_lt hv]
    push_cast
    rw [pow_succ, mul_comm] at hu
    exact ⟨hl,hu⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro n _
  have he : R.filter (fun p => ⌊v p⌋₊ = n) = cell R n := by
    apply Finset.ext
    intro p
    rw [mem_filter,mem_filter]
    refine and_congr_right (fun hp => ?_)
    exact Nat.floor_eq_iff ((height_pos j).le.trans (mem_filter.mp (hr hp)).2.1)
  rw [he]

def kterm (A U : ℝ) (p q : Pair) :=
  amp U p * amp U q * (A / (1+|v p-v q|)^4)

lemma kterm_cell {S : Finset ℝ} {R : Finset Pair} {j : ℕ} (hr : R ⊆ dyad S j)
    {A : ℝ} (ha : 0 < A) (U : ℝ) (n m : ℕ) :
    ∑ p ∈ cell R n, ∑ q ∈ cell R m, kterm A U p q ≤
      (∑ p ∈ cell R n, amp U p) * (∑ q ∈ cell R m, amp U q) * (16*A*kernel 0 n m) := by
  calc
    _ ≤ ∑ p ∈ cell R n, ∑ q ∈ cell R m, amp U p * amp U q * (16*A*kernel 0 n m) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (amp_ge _ _) (amp_ge _ _))
      have hd := freq_distance (cell_block hr n hp) (cell_block hr m hq)
      have hpow := pow_le_pow_left₀
        (show 0 ≤ 1 + 0^2 + (Nat.dist n m:ℝ) by positivity)
        (show 1 + 0^2 + (Nat.dist n m:ℝ) ≤ 2*(1+|v p-v q|) by linarith [abs_nonneg (v p-v q)]) 4
      unfold kernel
      field_simp
      nlinarith
    _ = _ := by simp only [← sum_mul, ← mul_sum]

lemma row_bins (j : ℕ) {n : ℕ} (hn : n ∈ bins j) :
    ∑ m ∈ bins j, kernel 0 n m ≤ 16 := by
  have hsub : bins j ⊆ range (2*2^j) := fun _ hm => mem_range.mpr (mem_Ico.mp hm).2
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => kernel_ge 0 n m)).trans ?_
  simpa using kernel_row 0 (hsub hn)



lemma diagonal_bound {S : Finset ℝ} (h : zeros S) {R : Finset Pair} {j : ℕ} (hr : R ⊆ dyad S j)
    {A : ℝ} (ha : 0 < A) {X : ℕ} (hx : 3 ≤ X) (hout : ∀ p ∈ R, ¬mainband X j p) :
    (∑ p ∈ R, ∑ q ∈ R, kterm A ((X:ℝ)^4) p q) ≤
      (D^2 * (16*A) * 16) * profile X j ^ 2 := by
  let U := (X:ℝ)^4
  let H := D * profile X j / Real.sqrt (height j)
  have hH : 0 ≤ H := div_nonneg (mul_nonneg Dpos.le (profile_ge _ _)) (Real.sqrt_nonneg _)
  have hcell (n : ℕ) (hn : n ∈ bins j) : ∑ p ∈ cell R n, amp U p ≤ H :=
    bad_unit h hn hx (cell_block hr n) (fun p hp => hout p (mem_filter.mp hp).1)
  have he : (∑ p ∈ R, ∑ q ∈ R, kterm A U p q) =
      ∑ n ∈ bins j, ∑ m ∈ bins j, ∑ p ∈ cell R n, ∑ q ∈ cell R m, kterm A U p q := by
    rw [sum_cells hr]
    apply sum_congr rfl
    intro n _
    rw [sum_comm (s:=bins j)]
    exact sum_congr rfl (fun p _ => sum_cells hr (kterm A U p))
  change (∑ p ∈ R, ∑ q ∈ R, kterm A U p q) ≤ _
  rw [he]
  calc
    _ ≤ ∑ _n ∈ bins j, (H * H * (16*A)) * 16 := by
      apply sum_le_sum
      intro n hn
      refine (sum_le_sum (fun m (hm : m ∈ bins j) =>
        (kterm_cell hr ha U n m).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (hcell n hn) (hcell m hm) (sum_nonneg (fun _ _ => amp_ge _ _)) hH)
            (mul_nonneg (by positivity) (kernel_ge _ _ _))))).trans ?_
      simp only [← mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_bins j hn) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,bins_size]
      have hb := height_pos j
      have h2 : H*H = (D * profile X j)^2 / height j := by
        rw [← sq]
        unfold H
        rw [div_pow, Real.sq_sqrt hb.le]
      rw [h2]
      field_simp



lemma root_log (j : ℕ) : Real.log (4*height j)^2 ≤ 32*Real.sqrt (height j) := by
  have hb := height_pos j
  have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (Real.sqrt (4*height j)) by positivity)
  rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)] at h1
  have h2 : 0 ≤ Real.log (4*height j) := Real.log_nonneg (by linarith [height_ge j])
  have h3 := pow_le_pow_left₀ h2 (show Real.log (4*height j) ≤
    4*Real.sqrt (Real.sqrt (4*height j)) by linarith) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h3
  norm_num at h3
  linarith

lemma dyad_mass {S : Finset ℝ} (h : zeros S) {R : Finset Pair} {j : ℕ} (hr : R ⊆ dyad S j)
    {U : ℝ} (hu : 0 < U) : ∑ p ∈ R, amp U p ≤ height j * (32*K) := by
  have hb := height_pos j
  rw [sum_cells hr]
  calc
    _ ≤ ∑ _n ∈ bins j, 32*K := by
      apply sum_le_sum
      intro n hn
      refine (plain_unit h hn hu (cell_block hr n)).trans ?_
      have he : Real.exp (-height j/U) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul he (root_log j) (sq_nonneg _) zero_le_one) Kpos.le).trans_eq ?_
      ring
    _ = _ := by rw [sum_const,nsmul_eq_mul,bins_size]

lemma split_gap {S : Finset ℝ} {j k : ℕ} (hjk : j+2 ≤ k)
    {p q : Pair} (hp : p ∈ dyad S j) (hq : q ∈ dyad S k) :
    height j^2*height k^2 ≤ (1+|v p-v q|)^4 := by
  have hge : 4*height j ≤ height k := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hjk
    rw [pow_add] at this
    unfold height
    linarith
  have hp' := (mem_filter.mp hp).2.2
  have hq' := (mem_filter.mp hq).2.1
  rw [pow_succ] at hp'
  have hdelta : height k / 2 ≤ 1+|v p-v q| := by
    unfold height at *
    linarith [neg_le_abs (v p-v q)]
  have hb := height_pos j
  have h1 : height j * height k ≤ (height k / 2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hge (height_pos k).le]
  rw [← mul_pow,show 4=2*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg hb.le (height_pos k).le)
    (h1.trans (pow_le_pow_left₀ (by positivity) hdelta 2)) 2

lemma separated {S : Finset ℝ} (h : zeros S) {j k : ℕ} (hjk : j+2 ≤ k)
    {R T : Finset Pair} (hr : R ⊆ dyad S j) (ht : T ⊆ dyad S k)
    {A U : ℝ} (ha : 0 < A) (hu : 0 < U) :
    ∑ p ∈ R, ∑ q ∈ T, kterm A U p q ≤
      ((32*K)^2*A) * (1/height j * (1/height k)) := by
  have hb := height_pos j
  have hc := height_pos k
  calc
    _ ≤ ∑ p ∈ R, ∑ q ∈ T, amp U p * amp U q * (A/(height j^2*height k^2)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha.le (by positivity)
        (split_gap hjk (hr hp) (ht hq))) (mul_nonneg (amp_ge _ _) (amp_ge _ _))
    _ ≤ _ := by
      simp only [← sum_mul, ← mul_sum]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (dyad_mass h hr hu)
        (dyad_mass h ht hu) (sum_nonneg (fun _ _ => amp_ge _ _)) (by have := Kpos; positivity))
        (by positivity : 0 ≤ A/(height j^2*height k^2))).trans_eq ?_
      field_simp

lemma reciprocal_height (J : ℕ) : ∑ j ∈ range J, 1/height j ≤ 2 := by
  have h (j : ℕ) : 1/height j = ((1:ℝ)/2)^j := by rw [div_pow,one_pow]
  simp_rw [h]
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num)]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) J]

lemma separated_sum {A : ℝ} (ha : 0 < A) (J : ℕ) :
    ∑ j ∈ range J, ∑ k ∈ Ico (j+2) J, ((32*K)^2*A) * (1/height j * (1/height k)) ≤
      (32*K)^2*A * 4 := by
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ range J, 1/height j * 2 := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by have := height_pos j; positivity)
      refine (sum_le_sum_of_subset_of_nonneg (t:=range J) ?_ ?_).trans (reciprocal_height J)
      · exact fun k hk => mem_range.mpr (mem_Ico.mp hk).2
      · intro k _ _
        exact one_div_nonneg.mpr (height_pos _).le
    _ ≤ _ := by rw [← sum_mul]; linarith [reciprocal_height J]



def cover (S : Finset ℝ) (J : ℕ) := ∀ y : ℝ, 0 < y → y ≤ height J →
  0 < analyticOrderNatAt riemannZeta (rho y) → y ∈ S

lemma cover_exists (J : ℕ) : ∃ S, zeros S ∧ cover S J := by
  classical
  obtain ⟨Z,hZ,_⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (max 3 (height J)) (le_max_left _ _)
  let S := (Z.image Complex.im).filter (fun y => 0 < y ∧ riemannZeta (rho y) = 0)
  refine ⟨S, fun _ hy => (mem_filter.mp hy).2, ?_⟩
  intro y hy hu hm
  have he := zero_of_mult hm
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨rho y, ?_,rho_im y⟩,hy,he⟩
  rw [hZ,rho_re,rho_im]
  exact ⟨by norm_num,by norm_num,hy,hu.trans (le_max_right _ _),he⟩

def coeff (U : ℝ) (p : Pair) : ℂ :=
  ((((analyticOrderNatAt riemannZeta (rho p.1)) *
      (analyticOrderNatAt riemannZeta (rho p.2)):ℕ):ℂ) *
    (Real.exp (-(v p)/U):ℂ) * Complex.Gamma (rho p.1) * Complex.Gamma (rho p.2) /
    Complex.Gamma (1+rho p.1+rho p.2))

def posCoeff (U : ℝ) (p : Pair) := if 0 < p.1 ∧ 0 < p.2 then coeff U p else 0

lemma posCoeff_mem {J j : ℕ} {S : Finset ℝ} (hc : cover S J) (hj : j < J)
    (U : ℝ) (p : Pair) (hl : height j ≤ v p) (hu : v p < 2*height j)
    (hne : posCoeff U p ≠ 0) : p ∈ dyad S j := by
  unfold posCoeff at hne
  split at hne
  · rename_i hp
    have hmax : 2*height j ≤ height J := by
      have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1 ≤ J from hj)
      rwa [pow_succ,mul_comm] at ht
    have h1 : p.1 ∈ S := by
      refine hc _ hp.1 (by unfold v at hu; linarith [hp.2]) ?_
      by_contra! h
      exact hne (by simp [coeff,Nat.eq_zero_of_le_zero h])
    have h2 : p.2 ∈ S := by
      refine hc _ hp.2 (by unfold v at hu; linarith [hp.1]) ?_
      by_contra! h
      exact hne (by simp [coeff,Nat.eq_zero_of_le_zero h])
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,hl,by rw [pow_succ,mul_comm]; exact hu⟩
  · exact (hne rfl).elim

def wave (U L : ℝ) (R : Finset Pair) (x : ℝ) :=
  ∑ p ∈ R, coeff U p * Complex.exp (Complex.I * ((v p*(L+x):ℝ):ℂ))

lemma truncate {J j : ℕ} {S : Finset ℝ} (h : zeros S) (hc : cover S J) (hj : j < J)
    (U L x : ℝ) (P : Pair → Prop) [DecidablePred P] :
    (∑ᶠ p : Pair, if height j ≤ v p ∧ v p < 2*height j ∧ P p then
        posCoeff U p * Complex.exp (Complex.I * ((v p*(L+x):ℝ):ℂ)) else 0) =
      wave U L ((dyad S j).filter P) x := by
  unfold wave
  rw [finsum_eq_sum_of_support_subset _ (s:=(dyad S j).filter P) ?_]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hp,hP⟩ := mem_filter.mp hp
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hp
    rw [pow_succ,mul_comm] at hu
    obtain ⟨hy,hz⟩ := mem_product.mp hp
    rw [ite_eq_left ⟨hl,hu,hP⟩,posCoeff,ite_eq_left ⟨(h _ hy).1,(h _ hz).1⟩]
  · intro p hp
    change (if height j ≤ v p ∧ v p < 2*height j ∧ P p then
        posCoeff U p * Complex.exp (Complex.I * ((v p*(L+x):ℝ):ℂ)) else 0) ≠ 0 at hp
    split at hp
    · rename_i hm
      exact mem_filter.mpr ⟨posCoeff_mem hc hj U p hm.1 hm.2.1 (left_ne_zero_of_mul hp),hm.2.2⟩
    · exact (hp rfl).elim



lemma compact_window {A : ℝ} {χ : ℝ → ℝ}
    (hχ : ∀ x : ℝ, 0 ≤ χ x ∧ (A < |x| → χ x = 0) ∧ (0 ≤ x → x ≤ Real.log 2 → 1 ≤ χ x)) :
    HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-A) (b:=A))
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun h => hx ((hχ x).2.1 h)))

lemma profile_eq (X j : ℕ) : profile X j = TailPacket.envelope X j := rfl

end TriangleSD4Pack
end
open TriangleSD4Pack

set_option maxHeartbeats 1000000 in
theorem Conjectures.TriangleLogSaving.SD4V2 : RiemannHypothesis →
∀ (A : ℝ) (χ : ℝ → ℝ), 1 ≤ A → (∀ order : ℕ, ContDiff ℝ order χ) →
(∀ x : ℝ, 0 ≤ χ x ∧ (A < |x| → χ x = 0) ∧ (0 ≤ x → x ≤ Real.log 2 → 1 ≤ χ x)) →
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let V : ℝ × ℝ → ℝ := fun p => p.1+p.2
let c : ℝ × ℝ → ℂ := fun p =>
 if 0 < p.1 ∧ 0 < p.2 then
  ((mult p.1 * mult p.2:ℕ):ℂ)*(Real.exp (-V p/U):ℂ)*
    Complex.Gamma (ρ p.1)*Complex.Gamma (ρ p.2)/Complex.Gamma (1+ρ p.1+ρ p.2)
 else 0
let core : ℕ → ℝ × ℝ → Prop := fun j p =>
  let B := (2:ℝ)^j
  Real.exp ((Real.log X)^(2/3:ℝ)) ≤ B ∧ B ≤ U*Real.log (2*U)^2 ∧
    B/Real.log (2*B)^2 < min p.1 p.2
letI : ∀ j p, Decidable (core j p) := fun _ _ => Classical.propDecidable _
let H : ℕ → ℕ → ℝ → ℂ := fun r j x =>
  ∑ᶠ p : ℝ × ℝ, if (2:ℝ)^j ≤ V p ∧ V p < 2*(2:ℝ)^j ∧
    (r = 0 ∨ (r = 1 ∧ core j p) ∨ (r = 2 ∧ ¬ core j p)) then
     c p*e (V p*(Real.log X+x)) else 0
let G : ℕ → ℕ → ℝ := fun r j => ∫ x : ℝ, χ x * ‖H r j x‖^2
∀ J : ℕ,
 (∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ico (j+2) J,
   ‖∫ x : ℝ, (χ x:ℂ)*H 0 j x*star (H 0 k x)‖) ≤ C ∧
 (∑ j ∈ Finset.range J, G 2 j) ≤ C*(Real.log (2*(X:ℝ)))^(10/3:ℝ) := by
  classical
  intro _ A χ _ hs hχ
  have hc := compact_window hχ
  obtain ⟨M,hm,hcross⟩ := FourierPacket.fourier_packet χ hs hc
  obtain ⟨B,hb,hdiag⟩ := FourierPacket.fourier_diag χ hs hc
  obtain ⟨T,ht,hsum⟩ := TailPacket.sum_envelope
  let C₁ := (32*K)^2*M * 4
  let C₂ := D^2 * (16*B) * 16 * T
  have hc₁ : 0 < C₁ := by unfold C₁; have := Kpos; positivity
  have hc₂ : 0 < C₂ := by unfold C₂; have := Dpos; positivity
  refine ⟨C₁+C₂,add_pos hc₁ hc₂,?_⟩
  intro X hx U e ρ mult V c core H G J
  obtain ⟨S,hS,hsupp⟩ := cover_exists J
  have hu : 0 < U := by unfold U; positivity
  let P := fun r j (p : Pair) => (r = (0:ℕ) ∨ (r = 1 ∧ core j p) ∨ (r = 2 ∧ ¬ core j p))
  let R := fun r j => (dyad S j).filter (P r j)
  have hsub (r j : ℕ) : R r j ⊆ dyad S j := filter_subset _ _
  have hex (r j : ℕ) (hj : j < J) : H r j = wave U (Real.log X) (R r j) := by
    funext x
    refine Eq.trans ?_ (truncate hS hsupp hj U (Real.log X) x (P r j))
    unfold H
    congr 1
    funext p
    by_cases hp : height j ≤ v p ∧ v p < 2*height j ∧ P r j p
    · rw [ite_eq_left hp, ite_eq_left hp]
      rfl
    · rw [ite_eq_right hp, ite_eq_right hp]
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right hc₂.le)
    refine le_trans ?_ (separated_sum hm J)
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro k hk
    obtain ⟨hjk,hk'⟩ := mem_Ico.mp hk
    rw [hex 0 j (mem_range.mp hj), hex 0 k hk']
    exact (hcross (coeff U) (Real.log X) (R 0 j) (R 0 k)).trans
      (separated hS hjk (hsub 0 j) (hsub 0 k) hm hu)
  · have hbase : 0 ≤ Real.log (2*(X:ℝ)) := by
      apply Real.log_nonneg
      have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
      linarith
    calc
      _ ≤ ∑ j ∈ range J, (D^2*(16*B)*16)*TailPacket.envelope X j ^ 2 := by
        apply sum_le_sum
        intro j hj
        unfold G
        rw [hex 2 j (mem_range.mp hj), ← profile_eq]
        refine (hdiag (coeff U) (Real.log X) (R 2 j)).trans ?_
        apply diagonal_bound hS (hsub 2 j) hb hx
        intro p hp
        have hp' := (mem_filter.mp hp).2
        have ho : ¬core j p := by simpa [P] using hp'
        exact fun ht' => ho ⟨ht'.1.1,ht'.1.2,ht'.2⟩
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (hsum X hx J) (by positivity : 0 ≤ D^2*(16*B)*16)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₁.le) (by positivity)


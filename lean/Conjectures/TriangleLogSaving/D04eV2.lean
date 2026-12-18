import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

section
/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   The reflection estimate and unit mass argument are shared with our D06.4 derivation. -/
open Finset
open scoped ComplexConjugate

noncomputable section
namespace ClosePairs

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




end ClosePairs
end
end

section
open Finset MeasureTheory
noncomputable section

namespace ClosePairs

abbrev mult (y : ℝ) := analyticOrderNatAt riemannZeta (rho y)

def coeff (U : ℝ) (p : Pair) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((mult p.1 * mult p.2:ℕ):ℂ) * (Real.exp (-(v p)/U):ℂ) *
      Complex.Gamma (rho p.1) * Complex.Gamma (rho p.2) /
        Complex.Gamma (1+rho p.1+rho p.2)
  else 0

def active (p : Pair) : Prop :=
  (0 < p.1 ∧ 0 < p.2) ∧ (0 < mult p.1 ∧ 0 < mult p.2)

lemma inactive_zero {p : Pair} (U : ℝ) (h : ¬active p) : coeff U p = 0 := by
  rw [coeff]
  split
  · rename_i hs
    have hn : ¬ (0 < mult p.1 ∧ 0 < mult p.2) := fun hx => h ⟨hs,hx⟩
    have hz : mult p.1 = 0 ∨ mult p.2 = 0 := by omega
    rcases hz with hz|hz <;> simp [hz]
  · rfl

lemma coeff_norm {p : Pair} (U : ℝ) (hp : active p) :
    ‖coeff U p‖ = amp U p := by
  rw [coeff,ite_eq_left hp.1]
  rfl

lemma zfinite (T : ℝ) : {y : ℝ | y ∈ Set.Ioc 0 T ∧ 0 < mult y}.Finite := by
  have hC : Continuous rho := by unfold rho; fun_prop
  have h := (isCompact_Icc (a := (0:ℝ)) (b := T)).image hC
  apply (h.inter_riemannZetaZeros_finite.image Complex.im).subset
  intro y hy
  exact ⟨rho y, ⟨⟨y, ⟨hy.1.1.le,hy.1.2⟩,rfl⟩,
    mem_riemannZetaZeros.mpr (zero_of_mult hy.2)⟩, rho_im y⟩

def zset (T : ℝ) : Finset ℝ := (zfinite T).toFinset

lemma zmem {T y : ℝ} : y ∈ zset T ↔ y ∈ Set.Ioc 0 T ∧ 0 < mult y :=
  (zfinite T).mem_toFinset

lemma zgood (T : ℝ) : zeros (zset T) := by
  intro y hy
  exact ⟨(zmem.mp hy).1.1,zero_of_mult (zmem.mp hy).2⟩

lemma pgrid {T : ℝ} {p : Pair} (hp : active p) (hv : v p ≤ T) :
    p ∈ zset T ×ˢ zset T := by
  have hp1 := hp.1.1
  have hp2 := hp.1.2
  unfold v at hv
  rw [mem_product, zmem,zmem]
  exact ⟨⟨⟨hp1,by linarith⟩,hp.2.1⟩,⟨⟨hp2,by linarith⟩,hp.2.2⟩⟩

theorem coeff_summable (U : ℝ) (hu : 0 < U)
    (hseries : Summable (fun n : ℕ =>
      Real.exp (-(n:ℝ)/U)*Real.log ((n:ℝ)+2)^2/Real.sqrt ((n:ℝ)+1))) :
    Summable (fun p => ‖coeff U p‖) := by
  classical
  let term := fun n : ℕ => K * (Real.exp (-(n:ℝ)/U)*Real.log ((n:ℝ)+2)^2/Real.sqrt ((n:ℝ)+1))
  have hs : Summable term := hseries.mul_left K
  apply summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' n, term n)
  intro S
  let T := S.filter active
  have he : ∑ p ∈ T, ‖coeff U p‖ = ∑ p ∈ S, ‖coeff U p‖ := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    rw [inactive_zero U (fun h => hn (mem_filter.mpr ⟨hp,h⟩)),norm_zero]
  let s := T.image (fun p => ⌊v p⌋₊)
  have hm : ∀ p ∈ T, ⌊v p⌋₊ ∈ s := fun p hp => mem_image_of_mem _ hp
  rw [← he, ← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hs.sum_le_tsum s (fun _ _ => by have := Kpos; unfold term; positivity))
  refine sum_le_sum ?_
  intro n _
  let Z := zset ((n:ℝ)+1)
  have hsub : T.filter (fun p => ⌊v p⌋₊ = n) ⊆ block Z n := by
    intro p hp
    obtain ⟨hpt,heq⟩ := mem_filter.mp hp
    have ha := (mem_filter.mp hpt).2
    have hlt : v p < (n:ℝ)+1 := by rw [← heq]; exact Nat.lt_floor_add_one _
    have hle : (n:ℝ) ≤ v p := by
      rw [← heq]
      exact Nat.floor_le (add_pos ha.1.1 ha.1.2).le
    exact mem_filter.mpr ⟨pgrid ha hlt.le,hle,hlt⟩
  calc
    _ = ∑ p ∈ T with ⌊v p⌋₊ = n, amp U p :=
      sum_congr rfl (fun p hp => coeff_norm U (mem_filter.mp (mem_filter.mp hp).1).2)
    _ ≤ ∑ p ∈ block Z n, amp U p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => amp_ge _ _)
    _ ≤ term n := by
      refine (mass (zgood _) hu n).trans_eq ?_
      unfold term
      ring

end ClosePairs
end
end

section
open Finset MeasureTheory
noncomputable section
namespace ClosePairs

def region (L R : ℝ) (p q : Pair) : Prop :=
  R ≤ v p ∧ v p ≤ 2*R ∧ |v p - v q| ≤ 1/L

instance regionDec (L R : ℝ) (p q : Pair) : Decidable (region L R p q) := by
  unfold region
  infer_instance

def raw (L R : ℝ) (p q : Pair) : ℝ :=
  if region L R p q then weight p * weight q else 0

lemma weight_nonneg (p : Pair) : 0 ≤ weight p := mul_nonneg (wt_nonneg _) (wt_nonneg _)

lemma raw_nonneg (L R : ℝ) (p q : Pair) : 0 ≤ raw L R p q := by
  unfold raw
  split
  · exact mul_nonneg (weight_nonneg _) (weight_nonneg _)
  · exact le_rfl

def Energy (L A : ℝ) : Prop := ∀ R : ℝ, 2 ≤ R →
  ∀ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Ioc 0 (3*R) ∧ 0 < mult y) →
  (∑ y ∈ Γ, ∑ z ∈ Γ, ∑ r ∈ Γ, ∑ s ∈ Γ,
    if R ≤ y+z ∧ y+z ≤ 2*R ∧ |y+z-(r+s)| ≤ 1/L then
      ((mult y * mult z * mult r * mult s:ℕ):ℝ) else 0)
    ≤ A*R^3*Real.log (2*R)^4*max (1/L) (1/Real.log R)

lemma energy_grid {L A : ℝ} (hE : Energy L A) {R : ℝ} (hR : 2 ≤ R) :
    let grid := zset (3*R) ×ˢ zset (3*R)
    (∑ p ∈ grid, ∑ q ∈ grid, raw L R p q) ≤
      A*R^3*Real.log (2*R)^4*max (1/L) (1/Real.log R) := by
  intro grid
  have he := hE R hR (zset (3*R)) (fun _ => zmem)
  dsimp only [grid]
  simp only [sum_product]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl ?_
  intro y _
  refine sum_congr rfl ?_
  intro z _
  refine sum_congr rfl ?_
  intro r _
  refine sum_congr rfl ?_
  intro s _
  simp only [raw,region,v,weight,wt,mult,Nat.cast_mul,mul_assoc]

def shrink (U R : ℝ) := Real.exp (-R/(2*U)) * (80/(R*Real.sqrt R))

lemma shrink_nonneg {U R : ℝ} (hR : 2 ≤ R) : 0 ≤ shrink U R := by
  have : 0 < R := by linarith
  unfold shrink
  positivity

lemma coeff_bound {U R : ℝ} (hu : 0 < U) (hR : 2 ≤ R) {p : Pair}
    (hp : active p) (hl : R/2 ≤ v p) :
    ‖coeff U p‖ ≤ weight p * shrink U R := by
  have hpos : 0 < R := by linarith
  have hv : 0 < v p := by linarith
  have hnorm : amp U p = weight p * (Real.exp (-(v p)/U) *
      (‖Complex.Gamma (rho p.1)‖ * ‖Complex.Gamma (rho p.2)‖ /
        ‖Complex.Gamma (1+rho p.1+rho p.2)‖)) := by
    unfold amp weight wt
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    push_cast
    ring
  rw [coeff_norm U hp,hnorm,shrink]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
  have hex : Real.exp (-(v p)/U) ≤ Real.exp (-R/(2*U)) := by
    rw [Real.exp_le_exp]
    field_simp
    linarith
  refine mul_le_mul hex ((gamma_ratio hv).trans ?_) (by positivity) (by positivity)
  have ha : 0 < v p+1 := by linarith
  have hs : Real.sqrt R ≤ 2 * Real.sqrt (v p+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hpos.le]
    linarith
  have hmul := mul_le_mul (show R ≤ 2*(v p+1) by linarith) hs
    (Real.sqrt_nonneg R) (by positivity)
  change 20 / ((v p + 1)*Real.sqrt (v p + 1)) ≤ 80 / (R*Real.sqrt R)
  field_simp
  linarith

lemma coeff_crude {U : ℝ} (hu : 0 < U) {p : Pair} (hp : active p) :
    ‖coeff U p‖ ≤ weight p * 20 := by
  have hv : 0 < v p := add_pos hp.1.1 hp.1.2
  rw [coeff_norm U hp]
  simpa using amp_upper (n := 0) hu (by simpa using hv.le) hv

lemma sum_double (S Z : Finset Pair) (f g : Pair → Pair → ℝ)
    (hg : ∀ p q, 0 ≤ g p q)
    (h : ∀ p q, f p q ≠ 0 → p ∈ Z ∧ q ∈ Z ∧ f p q ≤ g p q) :
    (∑ p ∈ S, ∑ q ∈ S, f p q) ≤ ∑ p ∈ Z, ∑ q ∈ Z, g p q := by
  classical
  let U := S ×ˢ S
  let V := Z ×ˢ Z
  let F (r : Pair × Pair) := f r.1 r.2
  let G (r : Pair × Pair) := g r.1 r.2
  have hsub : U.filter (fun r => F r ≠ 0) ⊆ V := by
    intro r hr
    have hh := h r.1 r.2 (mem_filter.mp hr).2
    exact mem_product.mpr ⟨hh.1, hh.2.1⟩
  have he : (∑ p ∈ S, ∑ q ∈ S, f p q) = ∑ r ∈ U, F r :=
    (sum_product S S F).symm
  have he' : (∑ p ∈ Z, ∑ q ∈ Z, g p q) = ∑ r ∈ V, G r :=
    (sum_product Z Z G).symm
  rw [he, he', ← sum_filter_ne_zero U (f := F)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg _ _))
  exact sum_le_sum (fun r hr => (h _ _ (mem_filter.mp hr).2).2.2)

end ClosePairs
end
end

section
open Finset MeasureTheory
noncomputable section
namespace ClosePairs

def closeTerm (U L : ℝ) (p q : Pair) : ℝ :=
  if |v p-v q| ≤ 1/L then ‖coeff U p‖ * ‖coeff U q‖ else 0

theorem close_nonneg (U L : ℝ) (p q : Pair) : 0 ≤ closeTerm U L p q := by
  unfold closeTerm
  split <;> positivity

lemma active_close {U L : ℝ} {p q : Pair} (h : closeTerm U L p q ≠ 0) :
    active p ∧ active q ∧ |v p-v q| ≤ 1/L := by
  have hnear : |v p-v q| ≤ 1/L := by
    by_contra hh
    exact h (by rw [closeTerm,ite_eq_right hh])
  rw [closeTerm,ite_eq_left hnear] at h
  refine ⟨?_,?_,hnear⟩
  · by_contra hn
    exact h (by rw [inactive_zero U hn,norm_zero,zero_mul])
  · by_contra hn
    exact h (by rw [inactive_zero U hn,norm_zero,mul_zero])

def G0 := zset 3 ×ˢ zset 3

def smallC : ℝ := ∑ p ∈ G0, ∑ q ∈ G0, weight p * 20 * (weight q * 20)

lemma smallC_ge : 0 ≤ smallC := by
  apply sum_nonneg
  intro p _
  apply sum_nonneg
  intro q _
  have := weight_nonneg p
  have := weight_nonneg q
  positivity

lemma low {U L : ℝ} (hu : 0 < U) (hl : 1 ≤ L) (S : Finset Pair) :
    (∑ p ∈ S with v p < 2, ∑ q ∈ S, closeTerm U L p q) ≤ smallC := by
  rw [sum_filter]
  let f := fun p q => if v p < 2 then closeTerm U L p q else 0
  have he : (∑ p ∈ S, if v p < 2 then ∑ q ∈ S, closeTerm U L p q else 0) =
      ∑ p ∈ S, ∑ q ∈ S, f p q := by
    refine sum_congr rfl ?_
    intro p _
    by_cases hp : v p < 2 <;> simp [hp,f]
  rw [he]
  refine sum_double S G0 f (fun p q => weight p * 20 * (weight q * 20)) ?_ ?_
  · intro p q
    have := weight_nonneg p
    have := weight_nonneg q
    positivity
  intro p q hf
  have hp : v p < 2 := by
    by_contra hn
    exact hf (by simp [f,hn])
  dsimp only [f] at hf ⊢
  rw [ite_eq_left hp] at hf ⊢
  obtain ⟨hp',hq',hn⟩ := active_close hf
  have hL : 1/L ≤ 1 := (div_le_one (by linarith)).mpr hl
  have hvq : v q ≤ 3 := by linarith [(abs_le.mp hn).1]
  refine ⟨pgrid hp' (by linarith),pgrid hq' hvq,?_⟩
  rw [closeTerm,ite_eq_left hn]
  exact mul_le_mul (coeff_crude hu hp') (coeff_crude hu hq') (norm_nonneg _)
    (mul_nonneg (weight_nonneg _) (by norm_num))

lemma shell {U L R A : ℝ} (hu : 0 < U) (hl : 1 ≤ L) (hr : 2 ≤ R)
    (hE : Energy L A) (S : Finset Pair) :
    (∑ p ∈ S with R ≤ v p ∧ v p ≤ 2*R, ∑ q ∈ S, closeTerm U L p q) ≤
      (80^2 * A) * (Real.exp (-R/(2*U))^2 * Real.log (2*R)^4 * max (1/L) (1/Real.log R)) := by
  rw [sum_filter]
  let f := fun p q => if R ≤ v p ∧ v p ≤ 2*R then closeTerm U L p q else 0
  let g := fun p q => raw L R p q * shrink U R ^ 2
  let grid := zset (3*R) ×ˢ zset (3*R)
  have he : (∑ p ∈ S, if R ≤ v p ∧ v p ≤ 2*R then ∑ q ∈ S, closeTerm U L p q else 0) =
      ∑ p ∈ S, ∑ q ∈ S, f p q := by
    refine sum_congr rfl ?_
    intro p _
    by_cases hp : R ≤ v p ∧ v p ≤ 2*R <;> simp [f,hp]
  rw [he]
  have hmajor : (∑ p ∈ S, ∑ q ∈ S, f p q) ≤ ∑ p ∈ grid, ∑ q ∈ grid, g p q := by
    refine sum_double S grid f g
      (fun _ _ => mul_nonneg (raw_nonneg _ _ _ _) (sq_nonneg _)) ?_
    intro p q hf
    have hp : R ≤ v p ∧ v p ≤ 2*R := by
      by_contra hn
      exact hf (by dsimp only [f]; rw [ite_eq_right hn])
    dsimp only [f,g] at hf ⊢
    rw [ite_eq_left hp] at hf ⊢
    obtain ⟨hap,haq,hn⟩ := active_close hf
    have hL : 1/L ≤ 1 := (div_le_one (by linarith)).mpr hl
    have hvq : R/2 ≤ v q ∧ v q ≤ 3*R := by
      constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2,hp.1,hp.2]
    refine ⟨pgrid hap (by linarith [hp.2]),pgrid haq hvq.2,?_⟩
    rw [closeTerm, ite_eq_left hn, raw, ite_eq_left (show region L R p q from ⟨hp.1,hp.2,hn⟩)]
    exact (mul_le_mul (coeff_bound hu hr hap (by linarith [hp.1]))
      (coeff_bound hu hr haq hvq.1) (norm_nonneg _)
      (mul_nonneg (weight_nonneg _) (shrink_nonneg hr))).trans_eq (by ring)
  refine hmajor.trans ?_
  dsimp only [g]
  simp_rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (energy_grid hE hr) (sq_nonneg (shrink U R))).trans_eq ?_
  have hR : 0 < R := by linarith
  unfold shrink
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hR.le]
  field_simp

end ClosePairs
end
end

section
open Real
namespace NearGrid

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


private noncomputable def gridTerm (X j : ℕ) : ℝ :=
  let B := (2:ℝ)^(j+1)
  Real.exp (-B/(2*(X:ℝ)^4))^2 * Real.log (2*B)^4 * max (1/Real.log X) (1/Real.log B)

private theorem half_log (j : ℕ) : (1:ℝ)/2 ≤ Real.log ((2:ℝ)^(j+1)) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2^(j+1) by rw [pow_succ]; nlinarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)])
  linarith [Real.log_two_gt_d9]

private theorem cap_log {L u v : ℝ} (hL : 1 ≤ L) (hu : (1:ℝ)/2 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 2*u) (hvL : v ≤ 20*L) :
    v^4 * max (1/L) (1/u) ≤ 20^4 * L^3 := by
  have hl : 0 < L := by linarith
  have hu' : 0 < u := by linarith
  have hv' : 0 ≤ v := by linarith
  rcases le_total (1/L) (1/u) with h | h
  · rw [max_eq_right h, ← mul_div_assoc, mul_one]
    calc
      v^4 / u ≤ 2 * v^3 := (div_le_iff₀ hu').mpr (by
        linarith only [mul_le_mul_of_nonneg_right hv (pow_nonneg hv' 3)])
      _ ≤ 2 * (20*L)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv' hvL 3) (by norm_num)
      _ ≤ _ := by nlinarith only [show 0 ≤ L^3 by positivity]
  · rw [max_eq_left h, ← mul_div_assoc, mul_one]
    exact (div_le_iff₀ hl).mpr ((pow_le_pow_left₀ hv' hvL 4).trans_eq (by ring))

private theorem center_grid {X : ℕ} {s : Finset ℕ}
    (hx : 0 < (X:ℝ)) (hL : 1 ≤ Real.log X)
    (h : ∀ j ∈ s, (2:ℝ)^j ≤ (X:ℝ)^4 * Real.log (2*(X:ℝ)^4)^2) :
    (∑ j ∈ s, gridTerm X j) ≤ (41*20^4) * Real.log X^4 := by
  let L := Real.log X
  have hL' : 0 < L := by unfold L; linarith
  refine (sum_cap s (gridTerm X) (40*L) (20^4 * L^3)
    (by positivity) (by positivity) ?_).trans ?_
  · intro j hj
    let U := (X:ℝ)^4
    let B := (2:ℝ)^(j+1)
    have hU : 0 < U := by unfold U; positivity
    have hB : 0 < B := by unfold B; positivity
    have hq : Real.log (2*U) = Real.log 2 + 4*L := by
      unfold U L
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    have hQ : 0 < Real.log (2*U) := by linarith [Real.log_two_gt_d9, show 1 ≤ L from hL]
    have hlogU : Real.log U = 4*L := by unfold U L; rw [Real.log_pow]; norm_num
    have hlog := Real.log_le_log (by positivity) (h j hj)
    rw [Real.log_mul hU.ne' (by positivity), Real.log_pow (Real.log (2*U))] at hlog
    push_cast at hlog
    have hlog2 : Real.log (2*B) = 2*Real.log 2 + Real.log ((2:ℝ)^j) := by
      unfold B
      rw [pow_succ, Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (by norm_num)]
      ring
    have hvL : Real.log (2*B) ≤ 20*L := by
      linarith only [Real.log_le_sub_one_of_pos hQ, hlog, hlog2, hq, hlogU,
        Real.log_two_lt_d9, show 1 ≤ L from hL]
    constructor
    · have hup : Real.log ((2:ℝ)^j) ≤ 20*L := by
        linarith only [hlog2, hvL, Real.log_two_gt_d9]
      rw [Real.log_pow] at hup
      linarith only [hup, mul_le_mul_of_nonneg_left
        (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg j)]
    · have hu : (1:ℝ)/2 ≤ Real.log B := half_log j
      have hbase : Real.log 2 ≤ Real.log B := by
        apply Real.log_le_log (by norm_num)
        unfold B
        rw [pow_succ]
        linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)]
      have hlogB := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hB.ne'
      have hE : Real.exp (-B/(2*U)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      change Real.exp (-B/(2*U))^2 * Real.log (2*B)^4 *
        max (1/L) (1/Real.log B) ≤ _
      rw [mul_assoc]
      refine (mul_le_of_le_one_left ?_ (pow_le_one₀ (Real.exp_pos _).le hE)).trans
        (cap_log hL hu (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_gt_d9]) hvL)
      exact mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  · change (40*L+1)*(20^4*L^3) ≤ 41*20^4*L^4
    exact (mul_le_mul_of_nonneg_right (show 40*L+1 ≤ 41*L by linarith [show 1 ≤ L from hL])
      (by positivity : 0 ≤ 20^4*L^3)).trans_eq (by ring)

private theorem tail_grid {X : ℕ} {s : Finset ℕ}
    (hx : 0 < (X:ℝ)) (hL : 1 ≤ Real.log X)
    (h : ∀ j ∈ s, (X:ℝ)^4 * Real.log (2*(X:ℝ)^4)^2 < (2:ℝ)^j) :
    (∑ j ∈ s, gridTerm X j) ≤ 2 * ∑' j : ℕ, farTerm j := by
  have hQ : 1 ≤ Real.log (2*(X:ℝ)^4) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ ∑ j ∈ s, 2 * farTerm j := by
      apply Finset.sum_le_sum
      intro j hj
      have hE := exp_decay (by positivity) (by positivity) hQ (h j hj)
      have hh := half_log j
      have hmax : max (1/Real.log X) (1/Real.log ((2:ℝ)^(j+1))) ≤ 2 := by
        refine max_le ((div_le_iff₀ (by linarith : 0 < Real.log X)).mpr ?_)
          ((div_le_iff₀ (by linarith : 0 < Real.log ((2:ℝ)^(j+1)))).mpr ?_) <;> linarith
      unfold gridTerm farTerm
      dsimp only
      rw [show -(2:ℝ)^(j+1)/(2*(X:ℝ)^4) = -2^j/(X:ℝ)^4 by rw [pow_succ]; ring,
        show 2*(2:ℝ)^(j+1) = 4*(2:ℝ)^j by rw [pow_succ]; ring]
      refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE
        (by positivity : 0 ≤ Real.log (4*(2:ℝ)^j)^4)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      ring
    _ = 2 * ∑ j ∈ s, farTerm j := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (far_summable.sum_le_tsum s (fun j _ => by unfold farTerm; positivity)) (by norm_num)

theorem dyadic : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ J : ℕ,
    (∑ j ∈ Finset.range J, let B := (2:ℝ)^(j+1); Real.exp (-B/(2*(X:ℝ)^4))^2 * Real.log (2*B)^4 * max (1/Real.log X) (1/Real.log B)) ≤
      C * Real.log X^4 := by
  classical
  have hM : 0 ≤ ∑' j : ℕ, farTerm j := tsum_nonneg fun j => by unfold farTerm; positivity
  refine ⟨41*20^4 + 2*(∑' j : ℕ, farTerm j), by positivity, ?_⟩
  intro X hX J
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X:ℝ) := by linarith
  have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hx).mpr
    (by linarith [Real.exp_one_lt_d9])
  let P := fun j : ℕ => (2:ℝ)^j ≤ (X:ℝ)^4 * Real.log (2*(X:ℝ)^4)^2
  change ∑ j ∈ Finset.range J, gridTerm X j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) P, add_mul]
  refine add_le_add (center_grid hx hL (fun j hj => (Finset.mem_filter.mp hj).2)) ?_
  refine (tail_grid hx hL (fun j hj => lt_of_not_ge (Finset.mem_filter.mp hj).2)).trans ?_
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)

theorem cell_sum (U : ℝ) (hU : 0 < U) :
    Summable (fun n : ℕ => Real.exp (-(n:ℝ)/U)*Real.log ((n:ℝ)+2)^2/Real.sqrt ((n:ℝ)+1)) := by
  let r := Real.exp (-1/U)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hU)
  have hg := summable_pow_mul_geometric_of_norm_lt_one 2 hr1
  have hgs := ((summable_nat_add_iff 1).mpr hg).mul_right r⁻¹
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hgs
  intro n
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hs : 1 ≤ Real.sqrt ((n:ℝ)+1) := by
    simp
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log ((n:ℝ)+2) ≤ (n:ℝ)+1 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+2)]
  have he : Real.exp (-(n:ℝ)/U) = r^n := by
    unfold r
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  calc
    _ ≤ r^n * Real.log ((n:ℝ)+2)^2 := div_le_self (by positivity) hs
    _ ≤ r^n * ((n:ℝ)+1)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog hlog1 2) (by positivity)
    _ = _ := by push_cast; rw [pow_succ]; field_simp; ring

end NearGrid
end

section
open Finset MeasureTheory
noncomputable section
namespace ClosePairs

lemma cover (S : Finset Pair) (f : Pair → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∃ J : ℕ, (∑ p ∈ S, f p) ≤ (∑ p ∈ S with v p < 2, f p) +
      ∑ j ∈ range J, ∑ p ∈ S with (2:ℝ)^(j+1) ≤ v p ∧ v p ≤ 2*(2:ℝ)^(j+1), f p := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (∑ p ∈ S, |v p|) (show (1:ℝ) < 2 by norm_num)
  refine ⟨J,?_⟩
  simp_rw [sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro p hp
  have hnp : ∀ j ∈ range J,
      0 ≤ if (2:ℝ)^(j+1) ≤ v p ∧ v p ≤ 2*(2:ℝ)^(j+1) then f p else 0 :=
    fun _ _ => by split; exact hf _; exact le_rfl
  by_cases h : v p < 2
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg hnp)
  rw [ite_eq_right h, zero_add]
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near (show 1 ≤ v p/2 by linarith)
    (show (1:ℝ) < 2 by norm_num)
  have hl : (2:ℝ)^(j+1) ≤ v p := by rw [pow_succ]; linarith
  have hu : v p ≤ 2*(2:ℝ)^(j+1) := by linarith
  have hv : v p < (2:ℝ)^J := (le_abs_self _).trans_lt
    ((single_le_sum (f := fun p => |v p|) (fun _ _ => abs_nonneg _) hp).trans_lt hJ)
  have hj : j ∈ range J := by
    rw [mem_range]
    by_contra! hn
    exact (not_lt_of_ge ((pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show J ≤ j+1 by omega)).trans hl)) hv
  have he := single_le_sum hnp hj
  rw [ite_eq_left ⟨hl,hu⟩] at he
  exact he

theorem log_bound {X : ℕ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

theorem global_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → Energy (Real.log X) A →
    ∀ S : Finset Pair,
    (∑ p ∈ S, ∑ q ∈ S, closeTerm ((X:ℝ)^4) (Real.log X) p q) ≤ C * Real.log X^4 := by
  obtain ⟨D,hD,hd⟩ := NearGrid.dyadic
  have h0 := smallC_ge
  refine ⟨smallC + (80^2*A)*D,by positivity,?_⟩
  intro X hX hE S
  have hu : 0 < (X:ℝ)^4 := by positivity
  have hl := log_bound hX
  let f := fun p => ∑ q ∈ S, closeTerm ((X:ℝ)^4) (Real.log X) p q
  obtain ⟨J,hJ⟩ := cover S f (fun p => sum_nonneg fun _ _ => close_nonneg _ _ _ _)
  refine hJ.trans ?_
  rw [add_mul,mul_assoc (80^2*A)]
  apply add_le_add
  · exact (low hu hl S).trans (le_mul_of_one_le_right h0 (one_le_pow₀ hl))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd X hX J) (by positivity : 0 ≤ 80^2*A))
    rw [mul_sum]
    refine sum_le_sum ?_
    intro j _
    have hr : (2:ℝ) ≤ 2^(j+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show 1 ≤ j+1 by omega)
    exact shell hu hl hr hE S

end ClosePairs
end
end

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
open Finset

namespace NearGrid

noncomputable def Z (j : ℤ) : ℝ := (if j = 0 then 1 else 0) + |(j:ℝ)|^(-(2:ℝ))

theorem Z_nonneg (j : ℤ) : 0 ≤ Z j := by
  unfold Z
  split <;> positivity

theorem Z_sum : Summable Z := by
  have h : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    exact ite_eq_right (by simpa using hj : j ≠ 0)
  exact h.add (Real.summable_abs_int_rpow (show (1:ℝ) < 2 by norm_num))

theorem Z_le (x y : ℝ) : 1 / (1 + |x-y|)^4 ≤ Z (⌊x⌋ - ⌊y⌋) := by
  have h1 : 1 ≤ 1 + |x-y| := le_add_of_nonneg_right (abs_nonneg _)
  have h : |((⌊x⌋-⌊y⌋:ℤ):ℝ)| ≤ 1 + |x-y| := by
    rw [Int.cast_sub, abs_le]
    have hx := Int.floor_le x
    have hx' := Int.lt_floor_add_one x
    have hy := Int.floor_le y
    have hy' := Int.lt_floor_add_one y
    constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  by_cases hz : ⌊x⌋ - ⌊y⌋ = 0
  · unfold Z
    rw [ite_eq_left hz]
    exact (div_le_self zero_le_one (one_le_pow₀ h1)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hz' : ((⌊x⌋ - ⌊y⌋ : ℤ):ℝ) ≠ 0 := by exact_mod_cast hz
    unfold Z
    rw [ite_eq_right hz, zero_add, Real.rpow_neg (abs_nonneg _), Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem rebin (S : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (r : ℝ × ℝ → ℤ)
    (G : ℤ → ℤ → ℝ) :
    let T := S.image r
    let B := fun i => ∑ p ∈ S with r p = i, w p
    (∑ p ∈ S, ∑ q ∈ S, w p * w q * G (r p) (r q)) =
      ∑ i ∈ T, ∑ j ∈ T, B i * B j * G i j := by
  intro T B
  have hm : ∀ p ∈ S, r p ∈ T := fun p hp => mem_image_of_mem _ hp
  have inner (p : ℝ × ℝ) :
      (∑ q ∈ S, w p * w q * G (r p) (r q)) = ∑ j ∈ T, w p * B j * G (r p) j := by
    rw [← sum_fiberwise_of_maps_to hm (fun q => w p * w q * G (r p) (r q))]
    apply sum_congr rfl
    intro j _
    unfold B
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro q hq
    rw [(mem_filter.mp hq).2]
  simp_rw [inner]
  rw [← sum_fiberwise_of_maps_to hm (fun p => ∑ j ∈ T, w p * B j * G (r p) j)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  change _ = (∑ p ∈ S with r p = i, w p) * B j * G i j
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

theorem convolution (T : Finset ℤ) (B : ℤ → ℝ) :
    (∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j)) ≤
      (∑' j : ℤ, Z j) * (∑ i ∈ T, B i ^ 2) := by
  let C := ∑' j : ℤ, Z j
  have hm (e : ℤ ≃ ℤ) : (∑ j ∈ T, Z (e j)) ≤ C := by
    have hs : Summable (Z ∘ e) := e.summable_iff.mpr Z_sum
    unfold C
    rw [← e.tsum_eq Z]
    exact hs.sum_le_tsum T (fun j _ => Z_nonneg _)
  have ha : (∑ i ∈ T, ∑ j ∈ T, B i ^ 2 * Z (i-j)) ≤ C * ∑ i ∈ T, B i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hm (Equiv.subLeft i)) (sq_nonneg _)
  have hb : (∑ i ∈ T, ∑ j ∈ T, B j ^ 2 * Z (i-j)) ≤ C * ∑ i ∈ T, B i ^ 2 := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hm (Equiv.subRight j)) (sq_nonneg _)
  have hc : 2 * (∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j)) ≤
      (∑ i ∈ T, ∑ j ∈ T, B i ^ 2 * Z (i-j)) + (∑ i ∈ T, ∑ j ∈ T, B j ^ 2 * Z (i-j)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    nlinarith [mul_nonneg (sq_nonneg (B i-B j)) (Z_nonneg (i-j))]
  change _ ≤ C * _
  linarith only [ha,hb,hc]

theorem neighbor : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℝ × ℝ)) (w v : ℝ × ℝ → ℝ),
    (∀ p ∈ S, 0 ≤ w p) →
    (∑ p ∈ S, ∑ q ∈ S, w p * w q / (1 + |v p - v q|)^4) ≤
    C * (∑ p ∈ S, ∑ q ∈ S, if |v p - v q| ≤ 1 then w p * w q else 0) := by
  classical
  let C := ∑' j : ℤ, Z j
  have hC : 0 < C := by
    have h0 : 0 < Z 0 := by unfold Z; rw [ite_eq_left rfl]; positivity
    exact h0.trans_le (Z_sum.le_tsum 0 fun j _ => Z_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro S w v hw
  let r := fun p => ⌊v p⌋
  let T := S.image r
  let B := fun i => ∑ p ∈ S with r p = i, w p
  have hd : (∑ i ∈ T, B i^2) =
      ∑ p ∈ S, ∑ q ∈ S, w p * w q * (if r p = r q then (1:ℝ) else 0) := by
    rw [rebin S w r (fun i j => if i = j then 1 else 0)]
    change _ = ∑ i ∈ T, ∑ j ∈ T, B i * B j * (if i = j then 1 else 0)
    apply sum_congr rfl
    intro i hi
    simp [mul_ite, hi, sq]
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, w p * w q * Z (r p-r q) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (Z_le _ _) (mul_nonneg (hw p hp) (hw q hq))
    _ = ∑ i ∈ T, ∑ j ∈ T, B i * B j * Z (i-j) := rebin S w r (fun i j => Z (i-j))
    _ ≤ C * (∑ i ∈ T, B i^2) := convolution T B
    _ ≤ _ := by
      rw [hd]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases he : r p = r q
      · have hh : |v p-v q| ≤ 1 := by
          unfold r at he
          have hl := Int.floor_le (v p)
          have hu := Int.lt_floor_add_one (v p)
          rw [he] at hl hu
          rw [abs_le]
          constructor <;> linarith [Int.lt_floor_add_one (v q), Int.floor_le (v q)]
        rw [ite_eq_left he, ite_eq_left hh, mul_one]
      · rw [ite_eq_right he, mul_zero]
        split
        · exact mul_nonneg (hw p hp) (hw q hq)
        · exact le_rfl

end NearGrid
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace NearGrid

theorem packet_limit (χ : ℝ → ℝ) (hc : HasCompactSupport χ) (hχ : Continuous χ)
    (w : ℝ × ℝ → ℂ) (v : ℝ × ℝ → ℝ) (C : ℝ) (hs : Summable (fun p => ‖w p‖))
    (hb : ∀ S : Finset (ℝ × ℝ), (∫ t : ℝ, χ t * ‖∑ p ∈ S, w p *
      Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))‖^2) ≤ C) :
    Continuous (fun t : ℝ => ∑' p, w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))) ∧
    (∫ t : ℝ, χ t * ‖∑' p, w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))‖^2) ≤ C := by
  classical
  let f := fun (p : ℝ × ℝ) (t : ℝ) => w p * Complex.exp (Complex.I * ((v p * t:ℝ):ℂ))
  let F := fun t => ∑' p, f p t
  have hfc (p : ℝ × ℝ) : Continuous (f p) := by unfold f; fun_prop
  have hnorm (p : ℝ × ℝ) (t : ℝ) : ‖f p t‖ ≤ ‖w p‖ := by
    simp [f, Complex.norm_exp]
  refine ⟨continuous_tsum hfc hs hnorm, ?_⟩
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum hs hnorm)
  have hex (n : ℕ) : ∃ s : Finset (ℝ × ℝ), ∀ t, dist (F t) (∑ p ∈ s, f p t) < 1/((n:ℝ)+1) :=
    (hu _ (by positivity)).exists
  choose S hS using hex
  let P := fun (n : ℕ) (t : ℝ) => ∑ p ∈ S n, f p t
  have hconv (t : ℝ) : Tendsto (fun n => P n t) atTop (𝓝 (F t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    rw [dist_comm]
    exact (hS n t).le
  let M := ∑' p, ‖w p‖
  have hP (n : ℕ) (t : ℝ) : ‖P n t‖ ≤ M :=
    (norm_sum_le (S n) (fun p => f p t)).trans
      ((Finset.sum_le_sum (fun p _ => hnorm p t)).trans
        (hs.sum_le_tsum (S n) (fun p _ => norm_nonneg _)))
  let G := fun (n : ℕ) (t : ℝ) => χ t * ‖P n t‖^2
  have hGc (n : ℕ) : Continuous (G n) := by
    have hPc : Continuous (P n) := continuous_finsetSum _ fun p _ => hfc p
    exact hχ.mul (hPc.norm.pow 2)
  have hi : Integrable (fun t => ‖χ t‖ * M^2) := (hχ.integrable_of_hasCompactSupport hc).norm.mul_const _
  have hlim : Tendsto (fun n => ∫ t : ℝ, G n t) atTop
      (𝓝 (∫ t : ℝ, χ t * ‖F t‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · filter_upwards with n
      exact (hGc n).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with t
      unfold G
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP n t) 2) (norm_nonneg _)
    · filter_upwards with t
      exact tendsto_const_nhds.mul ((hconv t).norm.pow 2)
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hb (S n))

end NearGrid
end

section
open MeasureTheory Set
open scoped Interval
namespace NearGrid

set_option maxHeartbeats 400000 in
theorem change_log : ∃ χ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧ HasCompactSupport χ ∧
    ∀ X : ℝ, 2 ≤ X → ∀ F : ℝ → ℂ, Continuous F →
    MeasureTheory.IntegrableOn (fun u => ‖F (Real.log u)‖^2/u) (Set.Icc X (X^2+1)) ∧
    (∫ u in Set.Icc X (X^2+1), ‖F (Real.log u)‖^2/u) ≤
      Real.log X * (∫ t : ℝ, χ t * ‖F (Real.log X*t)‖^2) := by
  let χ : ContDiffBump (0:ℝ) := ⟨3,4, by norm_num, by norm_num⟩
  refine ⟨χ, fun _ => χ.contDiff, χ.hasCompactSupport, ?_⟩
  intro X hX F hF
  let L := Real.log X
  let B := X^2+1
  let b := Real.log B/L
  have hx0 : 0 < X := by linarith
  have hl : 0 < L := Real.log_pos (by linarith)
  have hb : 0 < B := by unfold B; positivity
  have hxB : X ≤ B := by unfold B; nlinarith
  have h1 : 1 ≤ b := by
    unfold b
    rw [le_div_iff₀ hl, one_mul]
    exact Real.log_le_log hx0 hxB
  have h3 : b ≤ 3 := by
    unfold b
    rw [div_le_iff₀ hl]
    have hB : B ≤ X^3 := by
      unfold B
      nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sq_nonneg X)]
    have hh := Real.log_le_log hb hB
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  let G := fun u : ℝ => ‖F (Real.log u)‖^2/u
  have hG : ContinuousOn G (Ioi 0) := by
    have h0 : ∀ x ∈ Ioi (0:ℝ), x ≠ 0 := fun _ hx => ne_of_gt hx
    exact ((hF.comp_continuousOn (continuousOn_id.log h0)).norm.pow 2).div continuousOn_id h0
  have hGc : ContinuousOn G (Icc X B) := hG.mono (fun _ hu => hx0.trans_le hu.1)
  refine ⟨hGc.integrableOn_compact isCompact_Icc, ?_⟩
  let f := fun t : ℝ => Real.exp (L*t)
  let f' := fun t : ℝ => Real.exp (L*t)*L
  have hder : ∀ t ∈ [[(1:ℝ),b]], HasDerivAt f (f' t) t := by
    intro t _
    simpa only [mul_one, f, f'] using ((hasDerivAt_id' t).const_mul L).exp
  have hcont : ContinuousOn f' [[(1:ℝ),b]] := by unfold f'; fun_prop
  have hg : ContinuousOn G (f '' [[(1:ℝ),b]]) := by
    apply hG.mono
    rintro _ ⟨t,_,rfl⟩
    exact Real.exp_pos _
  have ht1 : f 1 = X := by unfold f L; rw [mul_one, Real.exp_log hx0]
  have htb : f b = B := by unfold f b; rw [mul_div_cancel₀ _ hl.ne', Real.exp_log hb]
  have hsub := intervalIntegral.integral_comp_mul_deriv' hder hcont hg
  rw [ht1, htb, intervalIntegral.integral_of_le hxB, intervalIntegral.integral_of_le h1] at hsub
  let J := fun t : ℝ => χ t * ‖F (L*t)‖^2
  have hc : Continuous J := χ.continuous.mul (by fun_prop)
  have hi : Integrable J := by
    apply hc.integrable_of_hasCompactSupport
    exact χ.hasCompactSupport.mul_right
  have hn : 0 ≤ᵐ[volume] J := by
    filter_upwards with t
    exact mul_nonneg χ.nonneg (sq_nonneg _)
  change (∫ u in Icc X B, G u) ≤ L * ∫ t : ℝ, J t
  rw [integral_Icc_eq_integral_Ioc, ← hsub]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s := Ioc 1 b) hi hn) hl.le)
  rw [← integral_const_mul]
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have htχ : χ t = 1 := by
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |t| ≤ 3
    rw [abs_of_nonneg (zero_le_one.trans ht.1.le)]
    exact ht.2.trans h3
  simp only [Function.comp_apply, f, G, f', Real.log_exp, J, htχ, one_mul]
  field_simp

end NearGrid
end

section
open MeasureTheory

namespace NearGrid

set_option maxHeartbeats 500000 in
theorem spectral : ∃ D : ℝ, 0 < D ∧ ∀ (X C : ℝ) (w : ℝ × ℝ → ℂ) (v : ℝ × ℝ → ℝ),
    3 ≤ X → Summable (fun p => ‖w p‖) →
    (∀ S : Finset (ℝ × ℝ), (∑ p ∈ S, ∑ q ∈ S,
      if |v p - v q| ≤ 1/Real.log X then ‖w p‖ * ‖w q‖ else 0) ≤ C) →
    let F := fun u : ℝ => ∑' p, w p * Complex.exp (Complex.I * ((v p * Real.log u:ℝ):ℂ))
    let J := Set.Icc X (X^2+1)
    let H := fun u : ℝ => ‖F u‖^2/u
    MeasureTheory.IntegrableOn H J ∧ (∫ u in J, H u) ≤ D * Real.log X * C := by
  obtain ⟨χ,hχ,hc,hlog⟩ := change_log
  obtain ⟨B,hB,hdiag⟩ := FourierPacket.diag χ hχ hc
  obtain ⟨A,hA,hnear⟩ := neighbor
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro X C w v hX hs hC F J H
  let L := Real.log X
  let r := fun p => v p * L
  have hl : 0 < L := Real.log_pos (by linarith)
  have hclose (p q : ℝ × ℝ) : |r p - r q| ≤ 1 ↔ |v p - v q| ≤ 1/Real.log X := by
    unfold r
    rw [← sub_mul, abs_mul, abs_of_pos hl, ← le_div_iff₀ hl]
  have hb (S : Finset (ℝ × ℝ)) :
      (∫ t : ℝ, χ t * ‖∑ p ∈ S, w p * Complex.exp (Complex.I * ((r p * t:ℝ):ℂ))‖^2) ≤
        B * (A * C) := by
    have hd := hdiag w r 0 S
    simp only [FourierPacket.tone, zero_add] at hd
    apply hd.trans
    have hn := hnear S (fun p => ‖w p‖) r (fun _ _ => norm_nonneg _)
    simp only [hclose] at hn
    calc
      _ = B * (∑ p ∈ S, ∑ q ∈ S, ‖w p‖ * ‖w q‖ / (1 + |r p - r q|)^4) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left (hC S) hA.le)) hB.le
  have hh := (packet_limit χ hc (hχ 0).continuous w r _ hs hb).2
  let G := fun z : ℝ => ∑' p, w p * Complex.exp (Complex.I * ((v p * z:ℝ):ℂ))
  have hg : Continuous G := by
    apply continuous_tsum (f := fun p (z : ℝ) => w p * Complex.exp (Complex.I * ((v p * z:ℝ):ℂ))) _ hs
    · intro p z
      simp [Complex.norm_exp]
    · intro p
      fun_prop
  obtain ⟨hi,hu⟩ := hlog X (by linarith) G hg
  refine ⟨hi,hu.trans ?_⟩
  have hsame (t : ℝ) : G (Real.log X * t) =
      ∑' p, w p * Complex.exp (Complex.I * ((r p * t:ℝ):ℂ)) := by
    unfold G r L
    simp only [mul_assoc]
  simp_rw [hsame]
  apply (mul_le_mul_of_nonneg_left hh hl.le).trans
  exact le_of_eq (by unfold L; ring)

end NearGrid
end

open MeasureTheory

theorem Conjectures.TriangleLogSaving.D04eV2 :
RiemannHypothesis →
∀ A : ℝ, 0 < A →
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let energy : ℝ → Prop := fun A =>
 ∀ R : ℝ, 2 ≤ R → ∀ Γ : Finset ℝ, full (Set.Ioc 0 (3*R)) Γ →
 (∑ y ∈ Γ, ∑ z ∈ Γ, ∑ r ∈ Γ, ∑ s ∈ Γ,
   if R ≤ y+z ∧ y+z ≤ 2*R ∧ |y+z-(r+s)| ≤ 1/Real.log X then
    ((mult y*mult z*mult r*mult s:ℕ):ℝ) else 0)
 ≤ A*R^3*Real.log (2*R)^4*max (1/Real.log X) (1/Real.log R)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let V : ℝ → ℝ → ℝ := fun y z => y+z
let c : ℝ → ℝ → ℂ := fun y z =>
  ((mult y * mult z:ℕ):ℂ)*(Real.exp (-(V y z)/U):ℂ)*
  Complex.Gamma (ρ y)*Complex.Gamma (ρ z)/Complex.Gamma (1+ρ y+ρ z)
let w : ℝ × ℝ → ℂ := fun p => if 0 < p.1 ∧ 0 < p.2 then c p.1 p.2 else 0
let F : ℝ → ℂ := fun u => ∑' p : ℝ × ℝ, w p * e (V p.1 p.2 * Real.log u)
energy A →
let J := Set.Icc (X:ℝ) ((X:ℝ)^2+1)
let H : ℝ → ℝ := fun u => ‖F u‖^2/u
Summable (fun p => ‖w p‖) ∧
MeasureTheory.IntegrableOn H J ∧ (∫ u in J, H u) ≤ C*Real.log X^5 := by
  intro _hRH A hA
  obtain ⟨D,hD,hspectral⟩ := NearGrid.spectral
  obtain ⟨C,hC,hbound⟩ := ClosePairs.global_bound A hA
  refine ⟨D*C, by positivity, ?_⟩
  intro X hX U ρ mult full energy e V c w F hE J H
  have hu : 0 < U := by dsimp [U]; positivity
  have hsum := ClosePairs.coeff_summable U hu (NearGrid.cell_sum U hu)
  have hNear := hbound X hX hE
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨hint,hintb⟩ := hspectral (X:ℝ) (C * Real.log X^4)
    (ClosePairs.coeff U) ClosePairs.v hX' hsum hNear
  refine ⟨hsum,hint,hintb.trans_eq ?_⟩
  ring

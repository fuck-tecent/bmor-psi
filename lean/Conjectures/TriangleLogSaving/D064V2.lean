import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   We then use reflection estimates, frequency splitting and a quartic Schur bound. -/
open Finset
open scoped ComplexConjugate

noncomputable section
namespace TriangleD064Pack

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



lemma exp_harmonic (u N : ℕ) (hu : 0 < u) :
    ∑ n ∈ range N, Real.exp (-(n:ℝ)/u)/((n:ℝ)+1) ≤
    2 * (1 + Real.log (u:ℝ)) := by
  let f := fun n : ℕ => 1/((n:ℝ)+1)
  have hf : ∀ n : ℕ, 0 ≤ f n := by intro n; unfold f; positivity
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu)
  have he (n : ℕ) : Real.exp (-(n:ℝ)/u)/((n:ℝ)+1) ≤ 2 * (f n - f (u+n)) := by
    have hx := Real.add_one_le_exp ((n:ℝ)/u)
    rw [neg_div,Real.exp_neg]
    have h1 : (Real.exp ((n:ℝ)/u))⁻¹ ≤ ((n:ℝ)/u + 1)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hx
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    unfold f
    push_cast
    rw [show ((n:ℝ)/u+1)⁻¹ = (u:ℝ)/(n+u) by field_simp]
    field_simp
    nlinarith
  have ht : ∑ i ∈ range N, f i - ∑ i ∈ range N, f (u+i) ≤ ∑ i ∈ range u, f i := by
    have hl : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (u+N), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hf i)
    rw [sum_range_add] at hl
    linarith
  have hhar : ∑ i ∈ range u, f i = (harmonic u:ℝ) := by
    simp [harmonic,f,one_div]
  refine (sum_le_sum (fun n (_ : n ∈ range N) => he n)).trans ?_
  rw [← mul_sum,sum_sub_distrib]
  linarith [harmonic_le_one_add_log u]

lemma log_ge_one {X : ℕ} (hx : 3 ≤ X) : 1 ≤ Real.log (X:ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  linarith [Real.exp_one_lt_d9]

lemma log_absorb {X : ℕ} (hx : 3 ≤ X) (n : ℕ) :
    Real.log ((n:ℝ)+2) ≤ (4 * Real.log (X:ℝ)) * Real.exp ((n:ℝ)/(4*(X:ℝ)^4)) := by
  let U := (X:ℝ)^4
  have hu : 2 ≤ U := by
    have hx3 : (3:ℝ) ≤ X := by exact_mod_cast hx
    exact le_trans (by norm_num : (2:ℝ) ≤ 3^4) (pow_le_pow_left₀ (by norm_num) hx3 _)
  have hu0 : 0 < U := by linarith
  have hl : Real.log U = 4 * Real.log (X:ℝ) := by
    unfold U
    rw [Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+2)/U by positivity)
  rw [Real.log_div (by positivity) (by positivity),hl] at h1
  have h2 : ((n:ℝ)+2)/U-1 ≤ n/U := by field_simp; linarith
  have h3 : (n:ℝ)/U ≤ (4 * Real.log (X:ℝ)) * ((n:ℝ)/(4*U)) := by
    field_simp
    nlinarith [log_ge_one hx]
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)/(4*U)))
    (show 0 ≤ 4 * Real.log (X:ℝ) by linarith [log_ge_one hx])
  change _ ≤ (4 * Real.log (X:ℝ)) * Real.exp ((n:ℝ)/(4*U))
  linarith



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



def bulk (S : Finset ℝ) (U : ℝ) (n : ℕ) := ∑ p ∈ block S n, amp U p
lemma bulk_ge (S : Finset ℝ) (U : ℝ) (n : ℕ) : 0 ≤ bulk S U n :=
  sum_nonneg (fun p _ => amp_ge U p)

lemma mass_square {S : Finset ℝ} (h : zeros S) {X : ℕ} (hx : 3 ≤ X) (n : ℕ) :
    (bulk S ((X:ℝ)^4) n)^2 ≤
    (K^2 * (4*Real.log (X:ℝ))^4) * (Real.exp (-(n:ℝ)/(X:ℝ)^4)/((n:ℝ)+1)) := by
  let U := (X:ℝ)^4
  have hu : 0 < U := by unfold U; positivity
  have h1 := mass h hu n
  have h2 : Real.log ((n:ℝ)+2)^2 ≤
      (4 * Real.log (X:ℝ) * Real.exp ((n:ℝ)/(4*U)))^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])) (log_absorb hx n) _
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg Kpos.le (Real.exp_pos (-(n:ℝ)/U)).le)
  have h4 := h1.trans (div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ (bulk_ge S U n) h4 2).trans_eq ?_
  have he : Real.exp (-(n:ℝ)/U)^2 * Real.exp ((n:ℝ)/(4*U))^4 = Real.exp (-(n:ℝ)/U) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  change _ = K^2 * (4*Real.log (X:ℝ))^4 * (Real.exp (-(n:ℝ)/U)/((n:ℝ)+1))
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = K^2 * (4*Real.log (X:ℝ))^4 *
        ((Real.exp (-(n:ℝ)/U)^2 * Real.exp ((n:ℝ)/(4*U))^4)/((n:ℝ)+1)) := by ring
    _ = _ := by rw [he]

def bulkConst := K^2 * 4^4 * 10
lemma bulkConst_pos : 0 < bulkConst := by unfold bulkConst; have := Kpos; positivity

lemma bulk_total {S : Finset ℝ} (h : zeros S) {X : ℕ} (hx : 3 ≤ X) (N : ℕ) :
    ∑ n ∈ range N, (bulk S ((X:ℝ)^4) n)^2 ≤ bulkConst * (1+Real.log (X:ℝ)^2)^3 := by
  have hsum := sum_le_sum (fun n (_ : n ∈ range N) => mass_square h hx n)
  rw [← mul_sum] at hsum
  have hh := exp_harmonic (X^4) N (by positivity)
  push_cast at hh
  rw [Real.log_pow] at hh
  push_cast at hh
  have hl := log_ge_one hx
  have hle : 2 * (1+4 * Real.log (X:ℝ)) ≤ 10*(Real.log (X:ℝ))^2 := by nlinarith
  refine (hsum.trans (mul_le_mul_of_nonneg_left (hh.trans hle) (by positivity))).trans ?_
  calc
    _ = bulkConst * ((Real.log (X:ℝ))^2)^3 := by unfold bulkConst; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (by linarith : Real.log (X:ℝ)^2 ≤ 1 + Real.log (X:ℝ)^2) _) bulkConst_pos.le



lemma schur (L : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    ∑ n ∈ range N, ∑ m ∈ range N, a n * a m * kernel L n m ≤
      (∑ n ∈ range N, a n ^ 2) * (16/(1+L^2)^3) := by
  let g := fun n m : ℕ => a n ^ 2 * kernel L n m
  have hg : ∑ n ∈ range N, ∑ m ∈ range N, g n m ≤
      (∑ n ∈ range N, a n ^ 2) * (16/(1+L^2)^3) := by
    rw [sum_mul]
    apply sum_le_sum
    intro n hn
    unfold g
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (kernel_row L hn) (sq_nonneg _)
  have h0 (n m : ℕ) : a n*a m*kernel L n m ≤ (g n m + g m n)/2 := by
    unfold g
    rw [kernel_symm L m n]
    linarith [mul_nonneg (sq_nonneg (a n-a m)) (kernel_ge L n m)]
  have hs := sum_le_sum (fun n (_ : n ∈ range N) =>
    sum_le_sum (fun m (_ : m ∈ range N) => h0 n m))
  refine hs.trans ?_
  simp only [← sum_div,sum_add_distrib]
  have hswap : (∑ n ∈ range N, ∑ m ∈ range N, g m n) =
      ∑ n ∈ range N, ∑ m ∈ range N, g n m := sum_comm
  rw [hswap]
  linarith

def term (L U : ℝ) (χ : ℝ → ℂ) (p q : Pair) : ℝ :=
  if L^2 < |v p - v q| then amp U p * amp U q * ‖χ (v p-v q)‖ else 0

lemma term_ge (L U : ℝ) (χ : ℝ → ℂ) (p q : Pair) : 0 ≤ term L U χ p q := by
  unfold term
  split
  · exact mul_nonneg (mul_nonneg (amp_ge _ _) (amp_ge _ _)) (norm_nonneg _)
  · exact le_rfl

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

lemma term_le {B : ℝ} (hB : 0 < B) (L U : ℝ) (χ : ℝ → ℂ)
    (hχ : ∀ d : ℝ, ‖χ d‖ ≤ B/(1+|d|)^4) {S : Finset ℝ} {n m : ℕ} {p q : Pair}
    (hp : p ∈ block S n) (hq : q ∈ block S m) :
    term L U χ p q ≤ amp U p * amp U q * (16 * B * kernel L n m) := by
  unfold term
  split
  · rename_i hd
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (amp_ge _ _) (amp_ge _ _))
    refine (hχ _).trans ?_
    have hk : 1+L^2 + (Nat.dist n m:ℝ) ≤ 2*(1+|v p-v q|) := by
      linarith [freq_distance hp hq]
    have hpow := pow_le_pow_left₀ (by positivity) hk 4
    unfold kernel
    field_simp
    nlinarith
  · exact mul_nonneg (mul_nonneg (amp_ge _ _) (amp_ge _ _))
      (mul_nonneg (by positivity) (kernel_ge _ _ _))



def dyad (S : Finset ℝ) (j : ℕ) := band S (2^j) (2^(j+1))
lemma band_sub (S : Finset ℝ) (a b : ℝ) : band S a b ⊆ S ×ˢ S := filter_subset _ _

lemma dyad_disjoint (S : Finset ℝ) (J : ℕ) :
    (↑(range J) : Set ℕ).PairwiseDisjoint (dyad S) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hp
  obtain ⟨_, hq1, hq2⟩ := mem_filter.mp hq
  rcases lt_or_gt_of_ne hij with h|h
  · exact hp2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ j from h)).trans hq1)
  · exact hq2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1 ≤ i from h)).trans hp1)

lemma block_disjoint (S : Finset ℝ) (N : ℕ) :
    (↑(range N) : Set ℕ).PairwiseDisjoint (block S) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_, hp1, hp2⟩ := mem_filter.mp hp
  obtain ⟨_, hq1, hq2⟩ := mem_filter.mp hq
  rcases lt_or_gt_of_ne hij with h|h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
    linarith
  · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
    linarith

lemma dyad_upper (S : Finset ℝ) (J : ℕ) (f : Pair → Pair → ℝ) (hf : ∀ p q, 0 ≤ f p q) :
    ∑ j ∈ range J, ∑ p ∈ dyad S j, ∑ q ∈ dyad S j, f p q ≤
      ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S, f p q := by
  calc
    _ ≤ ∑ j ∈ range J, ∑ p ∈ dyad S j, ∑ q ∈ S ×ˢ S, f p q := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro p _
      exact sum_le_sum_of_subset_of_nonneg (band_sub S _ _) (fun q _ _ => hf p q)
    _ ≤ _ := by
      rw [← sum_biUnion (dyad_disjoint S J)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
        exact band_sub S _ _ h
      · intro p _ _
        exact sum_nonneg (fun q _ => hf p q)

lemma whole_blocks {S : Finset ℝ} (h : zeros S) :
    ∃ N, (range N).biUnion (block S) = S ×ˢ S := by
  let N := (S ×ˢ S).sup (fun p => ⌊v p⌋₊)+1
  refine ⟨N, Finset.Subset.antisymm ?_ ?_⟩
  · intro p hp
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp hp
    exact band_sub S _ _ hn
  · intro p hp
    have hv : 0 < v p := add_pos (h _ (mem_product.mp hp).1).1 (h _ (mem_product.mp hp).2).1
    apply mem_biUnion.mpr
    exact ⟨⌊v p⌋₊,mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun p => ⌊v p⌋₊) hp)),
      mem_filter.mpr ⟨hp, Nat.floor_le hv.le, Nat.lt_floor_add_one _⟩⟩

lemma dyad_to_blocks {S : Finset ℝ} (h : zeros S) (J : ℕ)
    (f : Pair → Pair → ℝ) (hf : ∀ p q, 0 ≤ f p q) :
    ∃ N, ∑ j ∈ range J, ∑ p ∈ dyad S j, ∑ q ∈ dyad S j, f p q ≤
      ∑ n ∈ range N, ∑ m ∈ range N, ∑ p ∈ block S n, ∑ q ∈ block S m, f p q := by
  obtain ⟨N,hN⟩ := whole_blocks h
  refine ⟨N,(dyad_upper S J f hf).trans_eq ?_⟩
  rw [← hN,sum_biUnion (block_disjoint S N)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s:=range N)]
  apply sum_congr rfl
  intro p _
  rw [sum_biUnion (block_disjoint S N)]



lemma one_block_sum {B : ℝ} (hB : 0 < B) (L U : ℝ) (χ : ℝ → ℂ)
    (hχ : ∀ d : ℝ, ‖χ d‖ ≤ B/(1+|d|)^4) (S : Finset ℝ) (n m : ℕ) :
    (∑ p ∈ block S n, ∑ q ∈ block S m, term L U χ p q) ≤
    (bulk S U n * bulk S U m * kernel L n m) * (16*B) := by
  calc
    _ ≤ ∑ p ∈ block S n, ∑ q ∈ block S m,
        amp U p * amp U q * (16*B*kernel L n m) :=
      sum_le_sum (fun p hp => sum_le_sum (fun q hq => term_le hB L U χ hχ hp hq))
    _ = _ := by
      simp only [← sum_mul,← mul_sum]
      unfold bulk
      ring

lemma tail {B : ℝ} (hB : 0 < B) {S : Finset ℝ} (h : zeros S) {X : ℕ} (hx : 3 ≤ X)
    (J : ℕ) (χ : ℝ → ℂ) (hχ : ∀ d : ℝ, ‖χ d‖ ≤ B/(1+|d|)^4) :
    (∑ j ∈ range J, ∑ p ∈ dyad S j, ∑ q ∈ dyad S j,
      term (Real.log X) ((X:ℝ)^4) χ p q) ≤ bulkConst * 16 * (16*B) := by
  let L := Real.log X
  let U := (X:ℝ)^4
  obtain ⟨N,hN⟩ := dyad_to_blocks h J (term L U χ) (term_ge L U χ)
  refine hN.trans ?_
  have hs := sum_le_sum (fun n (_ : n ∈ range N) =>
    sum_le_sum (fun m (_ : m ∈ range N) => one_block_sum hB L U χ hχ S n m))
  simp only [← sum_mul] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (schur L N (bulk S U)).trans ?_
  have htotal : ∑ n ∈ range N, (bulk S U n)^2 ≤ bulkConst * (1+L^2)^3 := bulk_total h hx N
  refine (mul_le_mul_of_nonneg_right htotal (by positivity : 0 ≤ 16/(1+L^2)^3)).trans_eq ?_
  field_simp

end TriangleD064Pack
end
open TriangleD064Pack

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.D064V2 : RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∀ B : ℝ, 0 < B →
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let V : ℝ → ℝ → ℝ := fun y z => y+z
let c : ℝ → ℝ → ℂ := fun y z =>
  ((mult y * mult z:ℕ):ℂ)*(Real.exp (-(V y z)/U):ℂ)*
  Complex.Gamma (ρ y)*Complex.Gamma (ρ z)/Complex.Gamma (1+ρ y+ρ z)
∀ J : ℕ, ∀ Γ : Finset ℝ, full (Set.Ioc 0 ((2:ℝ)^J)) Γ →
let band : ℝ → ℝ → Finset (ℝ × ℝ) := fun a b =>
 (Γ ×ˢ Γ).filter (fun p => a ≤ V p.1 p.2 ∧ V p.1 p.2 < b)
let a : ℝ × ℝ → ℝ := fun p => ‖c p.1 p.2‖
let gap : ℝ × ℝ → ℝ × ℝ → ℝ := fun p q => V p.1 p.2 - V q.1 q.2
(∀ n : ℕ, n < 2^J →
 (∑ p ∈ band n ((n:ℝ)+1), a p) ≤
   C*Real.exp (-(n:ℝ)/U)*Real.log ((n:ℝ)+2)^2/Real.sqrt ((n:ℝ)+1)) ∧
∀ χ : ℝ → ℂ, (∀ d : ℝ, ‖χ d‖ ≤ B/(1+|d|)^4) →
(∑ j ∈ Finset.range J,
 let I := band ((2:ℝ)^j) ((2:ℝ)^(j+1))
 ∑ p ∈ I, ∑ q ∈ I, if Real.log X^2 < |gap p q| then a p*a q*‖χ (gap p q)‖ else 0) ≤ C := by
  classical
  intro _ ρ mult full B hB
  let C := K + bulkConst * 16 * (16*B)
  have hC : K ≤ C := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg bulkConst_pos.le (by norm_num)) (by positivity))
  refine ⟨C, Kpos.trans_le hC, ?_⟩
  intro X hx U V c J Γ hg I a gap
  have hz : zeros Γ := by
    intro y hy
    obtain ⟨hy', hm⟩ := (hg y).mp hy
    exact ⟨hy'.1, zero_of_mult hm⟩
  have hu : 0 < U := by unfold U; positivity
  constructor
  · intro n _
    refine (mass hz hu n).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) (sq_nonneg _)) (Real.sqrt_nonneg _)
  · intro χ hχ
    exact (tail hB hz hx J χ hχ).trans (le_add_of_nonneg_left Kpos.le)


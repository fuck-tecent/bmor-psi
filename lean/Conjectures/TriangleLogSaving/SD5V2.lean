import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   The Gamma-ratio and mass estimates are shared with D06.4-v2; the finite support
   arguments are shared with S-D4-v2. -/
open Finset
open scoped ComplexConjugate

noncomputable section
namespace TriangleSD5Zeta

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



def dyad (S : Finset ℝ) (j : ℕ) := band S (2^j) (2^(j+1))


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



abbrev cell (R : Finset Pair) (n : ℕ) := R.filter (fun p => (n:ℝ) ≤ v p ∧ v p < (n:ℝ)+1)

lemma cell_block {R : Finset Pair} {S : Finset ℝ} {j : ℕ} (hr : R ⊆ dyad S j) (n : ℕ) :
    cell R n ⊆ block S n := by
  intro p hp
  obtain ⟨hp',hv⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (hr hp')).1,hv⟩

lemma sum_cells {R : Finset Pair} {S : Finset ℝ} {j : ℕ} (hr : R ⊆ dyad S j)
    (f : Pair → ℂ) :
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


end TriangleSD5Zeta
end

section
open Finset TriangleSD5Zeta
noncomputable section
namespace TriangleSD5Pack
open scoped Classical

def phase (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def cells (j : ℕ) := Finset.Ico (2^j:ℕ) (2*2^j)
def cut (X : ℕ) := ⌈(X:ℝ)^4*Real.log (2*(X:ℝ)^4)^2⌉₊

def core (X j : ℕ) (p : Pair) : Prop :=
  let B := (2:ℝ)^j
  Real.exp ((Real.log X)^(2/3:ℝ)) ≤ B ∧ B ≤ (X:ℝ)^4*Real.log (2*(X:ℝ)^4)^2 ∧
    B/Real.log (2*B)^2 < min p.1 p.2

def M (X j n m : ℕ) : ℂ :=
  letI : ∀ j p, Decidable (core X j p) := fun _ _ => Classical.propDecidable _
  ∑ᶠ p : Pair, if core X j p ∧ (n:ℝ) ≤ v p ∧ v p < (n:ℝ)+1 then
    posCoeff ((X:ℝ)^4) p * phase (v p*Real.log X) * (((v p-(n:ℝ)-1/2:ℝ):ℂ)^m) else 0

def H (X j : ℕ) (x : ℝ) : ℂ :=
  letI : ∀ j p, Decidable (core X j p) := fun _ _ => Classical.propDecidable _
  ∑ᶠ p : Pair, if (2:ℝ)^j ≤ v p ∧ v p < 2*(2:ℝ)^j ∧
    ((1:ℕ) = 0 ∨ (1 = (1:ℕ) ∧ core X j p) ∨ (1 = (2:ℕ) ∧ ¬ core X j p)) then
     posCoeff ((X:ℝ)^4) p*phase (v p*(Real.log X+x)) else 0

def couples (S : Finset ℝ) (X j : ℕ) : Finset Pair := by
  classical
  exact (dyad S j).filter (core X j)

def center (n : ℕ) (p : Pair) := v p - (n:ℝ) - 1/2

def base (X : ℕ) (p : Pair) := coeff ((X:ℝ)^4) p * phase (v p*Real.log X)

lemma packet_sub (S : Finset ℝ) (X j : ℕ) : couples S X j ⊆ dyad S j := filter_subset _ _

lemma moments {S : Finset ℝ} (h : zeros S) {J : ℕ} (hc : cover S J)
    (X : ℕ) {j : ℕ} (hj : j < J) {n : ℕ} (hn : n ∈ cells j) (m : ℕ) :
    M X j n m = ∑ p ∈ cell (couples S X j) n, base X p * ((center n p:ℂ)^m) := by
  unfold M
  rw [finsum_eq_sum_of_support_subset _ (s:=cell (couples S X j) n) ?_]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨hd,hm⟩ := mem_filter.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hd).1
    rw [ite_eq_left ⟨hm,hl,hu⟩,posCoeff,ite_eq_left ⟨(h _ hy).1,(h _ hz).1⟩]
    rfl
  · intro p hp
    rw [Function.mem_support] at hp
    split at hp
    · rename_i hm
      obtain ⟨ht,hl,hu⟩ := hm
      obtain ⟨ha,hb⟩ := bin_limits hn
      have hm := posCoeff_mem hc hj ((X:ℝ)^4) p (ha.trans hl) (hu.trans_le hb)
        (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,ht⟩,hl,hu⟩
    · exact (hp rfl).elim

lemma band_zero (X : ℕ) {j : ℕ} (hj : cut X < j) (n m : ℕ) : M X j n m = 0 := by
  have hm : ∀ p, ¬core X j p := by
    intro p hp
    have he : j ≤ 2^j := (Nat.lt_two_pow_self).le
    have hj' : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast he
    have hu : (j:ℝ) ≤ (cut X:ℝ) := (hj'.trans hp.2.1).trans (Nat.le_ceil _)
    exact hj.not_ge (Nat.cast_le.mp hu)
  unfold M
  simp [hm]

lemma phase_norm_sd (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma phase_split_sd (X : ℕ) (n : ℕ) (p : Pair) (x : ℝ) :
    coeff ((X:ℝ)^4) p * phase (v p*(Real.log X+x)) =
    phase (x/2) * (base X p * phase (center n p*x) * phase ((n:ℝ)*x)) := by
  have hp (a b : ℝ) : phase a * phase b = phase (a+b) := by
    unfold phase
    rw [← Complex.exp_add,Complex.ofReal_add,mul_add]
  unfold base
  rw [mul_assoc (coeff _ _),mul_assoc (coeff _ _),mul_left_comm (phase (x/2)),hp,hp,hp]
  congr 2
  unfold center
  ring

lemma signal {S : Finset ℝ} (h : zeros S) {J : ℕ} (hc : cover S J)
    (X : ℕ) {j : ℕ} (hj : j < J) (x : ℝ) :
    H X j x = phase (x/2) * ∑ n ∈ cells j,
      (∑ p ∈ cell (couples S X j) n, base X p * phase (center n p*x)) * phase ((n:ℝ)*x) := by
  classical
  have hh : H X j x = wave ((X:ℝ)^4) (Real.log X) (couples S X j) x := by
    refine Eq.trans ?_ (truncate h hc hj ((X:ℝ)^4) (Real.log X) x (core X j))
    unfold H
    congr 1
    funext p
    simp [phase,height]
  rw [hh]
  unfold wave
  rw [sum_cells (packet_sub S X j),mul_sum]
  apply sum_congr rfl
  intro n _
  rw [sum_mul,mul_sum]
  exact sum_congr rfl (fun p _ => phase_split_sd X n p x)

lemma moment_bound {S : Finset ℝ} (h : zeros S) {J : ℕ} (hc : cover S J)
    (X : ℕ) {j : ℕ} (hj : j < J) {n : ℕ} (hn : n ∈ cells j) (m : ℕ) :
    ‖M X j n m‖ ≤ bulk S ((X:ℝ)^4) n * (1/2:ℝ)^m := by
  rw [moments h hc X hj hn m]
  refine (norm_sum_le _ _).trans ?_
  let R := cell (couples S X j) n
  calc
    _ ≤ ∑ p ∈ R, amp ((X:ℝ)^4) p * (1/2:ℝ)^m := by
      apply sum_le_sum
      intro p hp
      have hd : |center n p| ≤ 1/2 := by
        obtain ⟨_,hl,hu⟩ := mem_filter.mp hp
        unfold center
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      unfold base
      rw [norm_mul, phase_norm_sd,mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd _)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (cell_block (packet_sub S X j) n) (fun p _ _ => amp_ge _ _)) (by positivity)

lemma bins_le_total (J : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ j ∈ range J, ∑ n ∈ cells j, f n ≤ ∑ n ∈ range (2^J), f n := by
  induction J with
  | zero => rw [sum_range_zero]; exact sum_nonneg (fun n _ => hf n)
  | succ J ih =>
    rw [sum_range_succ, cells, sum_Ico_eq_sub f (by omega), pow_succ, Nat.mul_comm (2^J)]
    linarith

theorem bands : ∃ D : ℝ, 0 < D ∧ ∀ (X J : ℕ), 3 ≤ X → ∃ R : ℕ → ℕ → ℝ,
    (∑ j ∈ Finset.range J, ∑ n ∈ cells j, (R j n)^2) ≤ D*(1+Real.log (X:ℝ)^2)^3 ∧
    ∀ j < J, (∀ n ∈ cells j, ∀ m : ℕ, ‖M X j n m‖ ≤ R j n * (1/2:ℝ)^m) ∧
    (cut X < j → ∀ n ∈ cells j, ∀ m, M X j n m = 0) ∧
    ∃ (P : ℕ → Finset (ℝ × ℝ)) (c : ℕ → ℝ × ℝ → ℂ) (d : ℕ → ℝ × ℝ → ℝ),
      (∀ n ∈ cells j, ∀ m, M X j n m = ∑ p ∈ P n, c n p * ((d n p:ℂ)^m)) ∧
      ∀ x : ℝ, H X j x = phase (x/2) * ∑ n ∈ cells j,
        (∑ p ∈ P n, c n p * phase (d n p*x)) * phase ((n:ℝ)*x) := by
  refine ⟨bulkConst,bulkConst_pos,?_⟩
  intro X J hx
  obtain ⟨S,hS,hc⟩ := cover_exists J
  refine ⟨fun _ => bulk S ((X:ℝ)^4),?_,?_⟩
  · exact (bins_le_total J (fun n => (bulk S ((X:ℝ)^4) n)^2)
      (fun _ => sq_nonneg _)).trans (bulk_total hS hx (2^J))
  · intro j hj
    exact ⟨fun _ hn => moment_bound hS hc X hj hn,
      fun hcut n _ => band_zero X hcut n,
      cell (couples S X j), fun _ => base X, center, fun _ hn => moments hS hc X hj hn,
      signal hS hc X hj⟩

end TriangleSD5Pack
end

end

section

open MeasureTheory
open scoped Real ComplexConjugate
namespace TriangleSD5Pack



noncomputable def packet (N : Finset ℕ) (M : ℕ → ℕ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range k, ((Complex.I * (x:ℂ))^m/(m.factorial:ℂ)) *
    (∑ n ∈ N, M n m * phase ((n:ℝ)*x))

noncomputable def periodR (l : ℕ) : ℝ := l * (2*π)

theorem wave_pair (l n m : ℕ) (a b : ℂ) :
    (∫ x in Set.Icc (-(periodR l)) (periodR l),
      (a * phase ((n:ℝ)*x)) * star (b * phase ((m:ℝ)*x))) =
    if n = m then ((2*periodR l : ℝ) : ℂ) * (a * star b) else 0 := by
  let T := periodR l
  have ht : 0 ≤ T := by unfold T periodR; positivity
  let c : ℂ := ((n:ℂ) - (m:ℂ)) * Complex.I
  have he (x : ℝ) : (a * phase ((n:ℝ)*x)) * star (b * phase ((m:ℝ)*x)) =
      a * star b * Complex.exp (c * (x:ℂ)) := by
    rw [phase, phase, star_mul, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [mul_comm (Complex.exp (-Complex.I * (((m:ℝ)*x:ℝ):ℂ))) _, mul_mul_mul_comm,
      ← Complex.exp_add]
    unfold c
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ht)]
  by_cases h : n = m
  · subst m
    simp [c, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
    have he' : Complex.exp (c * (T:ℂ)) = 1 := by
      have hi := Complex.exp_int_mul_two_pi_mul_I (((n:ℤ)-m)*l)
      unfold c T periodR
      push_cast at hi ⊢
      convert hi using 2
      ring
    have he'' : Complex.exp (c * ((-T:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, he', inv_one]
    rw [ite_eq_right h, integral_exp_mul_complex hc, he', he'', sub_self, zero_div, mul_zero]

theorem periodic_parseval (l : ℕ) (N : Finset ℕ) (b : ℕ → ℂ) :
    (∫ x in Set.Icc (-(periodR l)) (periodR l), ‖∑ n ∈ N, b n * phase ((n:ℝ)*x)‖^2) =
      2*periodR l * ∑ n ∈ N, ‖b n‖^2 := by
  let T := periodR l
  let V := fun n : ℕ => fun x : ℝ => b n * phase ((n:ℝ)*x)
  let R := fun n m : ℕ => fun x : ℝ => V n x * star (V m x)
  have hcont (n m : ℕ) : Continuous (R n m) := by
    unfold R V phase
    fun_prop
  have hcell (n : ℕ) :
      (∫ x in Set.Icc (-T) T, ∑ m ∈ N, R n m x) =
      ∑ m ∈ N, if n = m then ((2*T:ℝ):ℂ) * (b n * star (b m)) else 0 := by
    rw [integral_finsetSum N (fun m _ => (hcont n m).integrableOn_Icc)]
    exact Finset.sum_congr rfl fun m _ => wave_pair l n m (b n) (b m)
  have he (x : ℝ) : ((‖∑ n ∈ N, b n * phase ((n:ℝ)*x)‖^2:ℝ):ℂ) =
       ∑ n ∈ N, ∑ m ∈ N, R n m x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul_sum]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  have hc (n : ℕ) : Continuous (fun x => ∑ m ∈ N, R n m x) :=
    continuous_finsetSum _ fun m _ => hcont n m
  rw [integral_finsetSum N (fun n _ => (hc n).integrableOn_Icc)]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hcell]
  simp [hn, Complex.mul_conj', Complex.ofReal_pow, T]

theorem packet_cs (S : Finset ℕ) (w y : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ j ∈ S, w j*y j)^2 ≤ (∑ j ∈ S, w j) * ∑ j ∈ S, w j*(y j)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => Real.sqrt (w j))
    (fun j => Real.sqrt (w j)*y j)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (hw _), mul_pow] at h
  exact h


theorem packet_sq (A : ℝ) (ha : 1 ≤ A) (N : Finset ℕ) (M : ℕ → ℕ → ℂ) (k : ℕ)
    (x : ℝ) (hx : |x| ≤ A) :
    ‖packet N M k x‖^2 ≤ Real.exp A * ∑ m ∈ Finset.range k,
      A^m/(m.factorial:ℝ) * ‖∑ n ∈ N, M n m * phase ((n:ℝ)*x)‖^2 := by
  have ha0 := zero_lt_one.trans_le ha
  let w := fun m : ℕ => A^m/(m.factorial:ℝ)
  let Y := fun m : ℕ => ∑ n ∈ N, M n m * phase ((n:ℝ)*x)
  have hw (m : ℕ) : 0 ≤ w m := by unfold w; positivity
  have h1 : ‖packet N M k x‖ ≤ ∑ m ∈ Finset.range k, w m * ‖Y m‖ := by
    unfold packet
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro m _
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx m) (by positivity)
  have h2 : (∑ m ∈ Finset.range k, w m) ≤ Real.exp A :=
    Real.sum_le_exp_of_nonneg ha0.le k
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((packet_cs _ w (fun m => ‖Y m‖) hw).trans
      (mul_le_mul_of_nonneg_right h2
        (Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (sq_nonneg _))))


set_option maxHeartbeats 800000 in
theorem packet_integral (A : ℝ) (χ : ℝ → ℝ) (ha : 1 ≤ A) (hc : Continuous χ)
    (hp : ∀ x, 0 ≤ χ x) (hs : ∀ x : ℝ, A < |x| → χ x = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : Finset ℕ) (M : ℕ → ℕ → ℂ) (k : ℕ),
      (∫ x : ℝ, χ x * ‖packet N M k x‖^2) ≤ D * ∑ m ∈ Finset.range k,
        A^m/(m.factorial:ℝ) * ∑ n ∈ N, ‖M n m‖^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (A/(2*π))
  let T := periodR l
  have hT : A < T := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hl
  have hT0 : 0 < T := by linarith
  let I := Set.Icc (-T) T
  obtain ⟨Q,hq⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  let B := 1+|Q|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*Real.exp A*(2*T), by positivity, ?_⟩
  intro N M k
  let w := fun m : ℕ => A^m/(m.factorial:ℝ)
  let Y := fun (m : ℕ) (x : ℝ) => ∑ n ∈ N, M n m * phase ((n:ℝ)*x)
  let G := fun (m : ℕ) (x : ℝ) => w m * ‖Y m x‖^2
  have ha0 := zero_lt_one.trans_le ha
  have hw (m : ℕ) : 0 ≤ w m := by unfold w; positivity
  have hg (m : ℕ) : Continuous (G m) := by unfold G Y phase; fun_prop
  have hgi (m : ℕ) : IntegrableOn (G m) I := (hg m).integrableOn_Icc
  have hg' : Continuous (fun x : ℝ => B * Real.exp A * ∑ m ∈ Finset.range k, G m x) :=
    continuous_const.mul (continuous_finsetSum (Finset.range k) fun m _ => hg m)
  have h1 : Continuous (fun x : ℝ => χ x * ‖packet N M k x‖^2) := by
    unfold packet phase
    fun_prop
  have hz : (∫ x in I, χ x * ‖packet N M k x‖^2) =
      (∫ x : ℝ, χ x * ‖packet N M k x‖^2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : T < |x| := lt_of_not_ge (fun hh => hx (abs_le.mp hh))
    rw [hs x (hT.trans hx'), zero_mul]
  rw [← hz]
  calc
    _ ≤ ∫ x in I, B*Real.exp A*(∑ m ∈ Finset.range k, G m x) := by
      apply setIntegral_mono_on h1.integrableOn_Icc hg'.integrableOn_Icc measurableSet_Icc
      intro x hx
      by_cases he : |x| ≤ A
      · have hxB : χ x ≤ B := by
          have h := hq x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hp x)] at h
          exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
        rw [mul_assoc B]
        exact mul_le_mul hxB (packet_sq A ha N M k x he) (sq_nonneg _) hB.le
      · rw [hs x (lt_of_not_ge he), zero_mul]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (sq_nonneg _))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun m _ => hgi m),
        Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold G w Y I T
      rw [integral_const_mul, periodic_parseval l N (fun n => M n m)]
      ring

end TriangleSD5Pack


end

section

namespace TriangleSD5Pack

theorem packet_tendsto (N : Finset ℕ) (M : ℕ → ℕ → ℂ) (H : ℝ → ℂ)
    (P : ℕ → Finset (ℝ × ℝ)) (c : ℕ → ℝ × ℝ → ℂ) (d : ℕ → ℝ × ℝ → ℝ)
    (hM : ∀ n ∈ N, ∀ m, M n m = ∑ p ∈ P n, c n p * ((d n p:ℂ)^m))
    (hH : ∀ x : ℝ, H x = phase (x/2) * ∑ n ∈ N,
      (∑ p ∈ P n, c n p * phase (d n p*x)) * phase ((n:ℝ)*x)) (x : ℝ) :
    Filter.Tendsto (fun k => ‖packet N M k x‖^2) Filter.atTop (nhds (‖H x‖^2)) := by
  let a := fun m : ℕ => (Complex.I * (x:ℂ))^m/(m.factorial:ℂ)
  have hs (n : ℕ) (hn : n ∈ N) :
      HasSum (fun m => a m * M n m) (∑ p ∈ P n, c n p * phase (d n p*x)) := by
    have h (p : ℝ × ℝ) (_hp : p ∈ P n) :
        HasSum (fun m : ℕ => a m * (c n p * (d n p:ℂ)^m)) (c n p * phase (d n p*x)) := by
      rw [phase, Complex.exp_eq_exp_ℂ]
      refine ((NormedSpace.expSeries_div_hasSum_exp
        (Complex.I * ((d n p*x:ℝ):ℂ))).mul_left (c n p)).congr_fun ?_
      intro m
      dsimp only [a]
      rw [Complex.ofReal_mul,mul_pow,mul_pow,mul_pow]
      ring
    refine (hasSum_sum h).congr_fun ?_
    intro m
    rw [hM n hn m, Finset.mul_sum]
  have hfull : HasSum
      (fun m => a m * (∑ n ∈ N, M n m * phase ((n:ℝ)*x)))
      (∑ n ∈ N, (∑ p ∈ P n, c n p * phase (d n p*x)) * phase ((n:ℝ)*x)) := by
    refine (hasSum_sum (s := N) (fun n hn => (hs n hn).mul_right (phase ((n:ℝ)*x)))).congr_fun ?_
    intro m
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  have hnorm : ‖phase (x/2)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [hH x,norm_mul,hnorm,one_mul]
  exact hfull.tendsto_sum_nat.norm.pow 2

end TriangleSD5Pack
end

section

namespace TriangleSD5Pack

theorem absorb (X : ℕ) (hX : 3 ≤ X) :
    (1/4:ℝ)^⌈10*Real.log (Real.log (10*(X:ℝ)))⌉₊ * (1+Real.log (X:ℝ)^2)^3 ≤ 8 := by
  let L := Real.log (10*(X:ℝ))
  let m := ⌈10*Real.log L⌉₊
  have hx : 3 ≤ (X:ℝ) := by exact_mod_cast hX
  have h0 : 0 < (X:ℝ) := by linarith
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have hl : 1 ≤ L := h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hl0 := zero_lt_one.trans_le hl
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hl
  have hm : 10 * Real.log L ≤ (m:ℝ) := Nat.le_ceil _
  have hd : L^6 ≤ (4:ℝ)^m := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    exact (show 6*Real.log L ≤ (m:ℝ) by linarith).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h4)
  have hlx : Real.log X ≤ L := Real.log_le_log h0 (by linarith)
  have hsmall : 1 + Real.log X ^ 2 ≤ 2 * L^2 := by
    nlinarith [pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ (X:ℝ) by linarith)) hlx 2]
  change (1/4:ℝ)^m * (1+Real.log (X:ℝ)^2)^3 ≤ 8
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*L^2)^3 := pow_le_pow_left₀ (by positivity) hsmall 3
    _ = L^6*8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by norm_num)

end TriangleSD5Pack

end
open MeasureTheory Filter Topology Finset
namespace TriangleSD5Pack

private theorem packet_majorant (A x : ℝ) (N : Finset ℕ) (M : ℕ → ℕ → ℂ) (R : ℕ → ℝ)
    (hm : ∀ n ∈ N, ∀ m, ‖M n m‖ ≤ R n * (1/2:ℝ)^m) (hx : |x| ≤ A) (k : ℕ) :
    ‖packet N M k x‖ ≤ Real.exp A * ∑ n ∈ N, R n := by
  have hr : ∀ n ∈ N, 0 ≤ R n := by
    intro n hn
    simpa only [pow_zero, mul_one] using (norm_nonneg _).trans (hm n hn 0)
  have hA : 0 ≤ A := (abs_nonneg _).trans hx
  unfold packet
  calc
    _ ≤ ∑ m ∈ range k, ‖((Complex.I * (x:ℂ))^m/(m.factorial:ℂ)) *
        (∑ n ∈ N, M n m * phase ((n:ℝ)*x))‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ range k, A^m / (m.factorial:ℝ) * ∑ n ∈ N, R n := by
      apply sum_le_sum
      intro m _
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      apply mul_le_mul (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hx m) (by positivity)) _ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n hn
      have hphase : ‖phase ((n:ℝ)*x)‖ = 1 := by
        unfold phase
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hphase, mul_one]
      exact (hm n hn m).trans (mul_le_of_le_one_right (hr n hn) (pow_le_one₀ (by norm_num) (by norm_num)))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hA k) (sum_nonneg hr)

theorem packet_limit_int (A : ℝ) (χ : ℝ → ℝ) (hc : Continuous χ) (hp : ∀ x, 0 ≤ χ x)
    (hs : ∀ x : ℝ, A < |x| → χ x = 0) (N : Finset ℕ) (M : ℕ → ℕ → ℂ)
    (R : ℕ → ℝ) (hm : ∀ n ∈ N, ∀ m, ‖M n m‖ ≤ R n * (1/2:ℝ)^m) (H : ℝ → ℂ)
    (hl : ∀ x : ℝ, Tendsto (fun k => ‖packet N M k x‖^2) atTop (𝓝 (‖H x‖^2))) :
    Tendsto (fun k => ∫ x : ℝ, χ x * ‖packet N M k x‖^2) atTop (𝓝 (∫ x : ℝ, χ x * ‖H x‖^2)) := by
  have hsupp : HasCompactSupport χ := by
    apply HasCompactSupport.intro (K := Set.Icc (-A) A) isCompact_Icc
    intro x hx
    exact hs x (lt_of_not_ge (fun h => hx (abs_le.mp h)))
  let K := (Real.exp A * ∑ n ∈ N, R n)^2
  refine tendsto_integral_of_dominated_convergence (fun x => χ x * K) ?_
    ((hc.integrable_of_hasCompactSupport hsupp).mul_const K) ?_ ?_
  · intro k
    apply Continuous.aestronglyMeasurable
    have hpk : Continuous (packet N M k) := by unfold packet phase; fun_prop
    exact hc.mul (hpk.norm.pow 2)
  · intro k
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp x) (sq_nonneg _))]
    by_cases h : |x| ≤ A
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (packet_majorant A x N M R hm h k) 2) (hp x)
    · rw [hs x (lt_of_not_ge h), zero_mul, zero_mul]
  · filter_upwards with x
    exact (hl x).const_mul _

theorem packet_truncate (A : ℝ) (ha : 0 ≤ A) (N : Finset ℕ) (M : ℕ → ℕ → ℂ)
    (R : ℕ → ℝ) (hm : ∀ n ∈ N, ∀ m, ‖M n m‖ ≤ R n * (1/2:ℝ)^m) (k T : ℕ) :
    (∑ m ∈ range k, A^m/(m.factorial:ℝ) * ∑ n ∈ N, ‖M n m‖^2) ≤
      (∑ m ∈ Icc 0 T, A^m/(m.factorial:ℝ) * ∑ n ∈ N, ‖M n m‖^2) +
      Real.exp A * ((1/4:ℝ)^T * ∑ n ∈ N, (R n)^2) := by
  let F := fun m : ℕ => A^m/(m.factorial:ℝ) * ∑ n ∈ N, ‖M n m‖^2
  have htail : ∀ m : ℕ, T < m →
      (∑ n ∈ N, ‖M n m‖^2) ≤ (1/4:ℝ)^T * ∑ n ∈ N, (R n)^2 := by
    intro m htm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    calc
      _ ≤ (R n * (1/2:ℝ)^m)^2 := pow_le_pow_left₀ (norm_nonneg _) (hm n hn m) _
      _ = (1/4:ℝ)^m * (R n)^2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num,
          mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) htm.le) (sq_nonneg _)
  change (∑ m ∈ range k, F m) ≤ (∑ m ∈ Icc 0 T, F m) + _
  rw [← Finset.sum_filter_add_sum_filter_not (range k) (fun m => m ≤ T) F]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro m hm'
    exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hm').2⟩
  · intro m _ _
    unfold F
    exact mul_nonneg (by positivity) (sum_nonneg fun n _ => sq_nonneg _)
  · let S := (range k).filter (fun m => ¬ m ≤ T)
    have hsub : S ⊆ range k := filter_subset _ _
    calc
      _ ≤ ∑ m ∈ S, A^m/(m.factorial:ℝ) * ((1/4:ℝ)^T * ∑ n ∈ N, (R n)^2) := by
        refine Finset.sum_le_sum ?_
        intro m hm'
        exact mul_le_mul_of_nonneg_left (htail m (lt_of_not_ge (mem_filter.mp hm').2)) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)).trans
          (Real.sum_le_exp_of_nonneg ha k)

private theorem q_reorder (A : ℝ) (ha : 0 ≤ A) (T L J : ℕ) (N : ℕ → Finset ℕ)
    (M : ℕ → ℕ → ℕ → ℂ) (hz : ∀ j < J, L < j → ∀ n ∈ N j, ∀ m, M j n m = 0) :
    (∑ j ∈ range J, ∑ m ∈ Icc 0 T, A^m/(m.factorial:ℝ) * ∑ n ∈ N j, ‖M j n m‖^2) ≤
      ∑ m ∈ Icc 0 T, A^m/(m.factorial:ℝ) * ∑ j ∈ Icc 0 L, ∑ n ∈ N j, ‖M j n m‖^2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let S := (range J).filter (fun j => j ≤ L)
  have he : (∑ j ∈ S, ∑ n ∈ N j, ‖M j n m‖^2) =
      ∑ j ∈ range J, ∑ n ∈ N j, ‖M j n m‖^2 := by
    apply Finset.sum_subset (filter_subset _ _)
    intro j hj hnot
    have hgt : L < j := lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨hj,h⟩))
    exact Finset.sum_eq_zero (fun n hn => by rw [hz j (mem_range.mp hj) hgt n hn m, norm_zero]; norm_num)
  rw [← he]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => sum_nonneg (fun n _ => sq_nonneg _))
  intro j hj
  exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hj).2⟩

noncomputable def truncIndex (X : ℕ) : ℕ :=
  ⌈10*Real.log (Real.log (10*(X:ℝ)))⌉₊

noncomputable def budget (X : ℕ) (A : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 0 (truncIndex X), A^m/(m.factorial:ℝ) *
    ∑ j ∈ Finset.Icc 0 (cut X), ∑ n ∈ cells j, ‖M X j n m‖^2

theorem energy_control (A : ℝ) (χ : ℝ → ℝ) (ha : 1 ≤ A)
    (hc : Continuous χ) (hp : ∀ x, 0 ≤ χ x) (hs : ∀ x : ℝ, A < |x| → χ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ J : ℕ,
      (∑ j ∈ range J, ∫ x : ℝ, χ x * ‖H X j x‖^2) ≤ C*(1+budget X A) := by
  obtain ⟨D, hD, hint⟩ := packet_integral A χ ha hc hp hs
  obtain ⟨E, hE, hbands⟩ := bands
  have hA : 0 < A := zero_lt_one.trans_le ha
  refine ⟨D * (1 + Real.exp A * E * 8), by positivity, ?_⟩
  intro X hX J
  obtain ⟨R, hmass, hpack⟩ := hbands X J hX
  let T := truncIndex X
  let Q := fun j : ℕ => ∑ m ∈ Finset.Icc 0 T, A^m/(m.factorial:ℝ) *
    ∑ n ∈ cells j, ‖M X j n m‖^2
  let V := fun j : ℕ => ∑ n ∈ cells j, (R j n)^2
  have hq : (∑ j ∈ range J, Q j) ≤ budget X A :=
    q_reorder A hA.le T (cut X) J cells (M X) (fun j hj => (hpack j hj).2.1)
  have hq0 : 0 ≤ budget X A := by unfold budget; positivity
  have hab : Real.exp A * ((1/4:ℝ)^T * ∑ j ∈ range J, V j) ≤ Real.exp A * E * 8 := by
    calc
      _ ≤ Real.exp A * ((1/4:ℝ)^T * (E * (1+Real.log (X:ℝ)^2)^3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity))
          (Real.exp_pos _).le
      _ = Real.exp A * E * ((1/4:ℝ)^T * (1+Real.log (X:ℝ)^2)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb X hX) (by positivity)
  have hsingle : ∀ j ∈ range J, (∫ x : ℝ, χ x * ‖H X j x‖^2) ≤
      D * (Q j + Real.exp A * ((1/4:ℝ)^T * V j)) := by
    intro j hj
    obtain ⟨hm, _, P, c, d, hmom, hh⟩ := hpack j (mem_range.mp hj)
    have hl := packet_tendsto (cells j) (M X j) (H X j) P c d hmom hh
    have ht := packet_limit_int A χ hc hp hs (cells j) (M X j) (R j) hm (H X j) hl
    exact le_of_tendsto' ht (fun k => (hint (cells j) (M X j) k).trans
      (mul_le_mul_of_nonneg_left (packet_truncate A hA.le (cells j) (M X j) (R j) hm k T) hD.le))
  refine (Finset.sum_le_sum hsingle).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add hq hab) hD.le).trans ?_
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD.le
  nlinarith only [show 0 ≤ Real.exp A * E * 8 * budget X A by positivity]

end TriangleSD5Pack

theorem Conjectures.TriangleLogSaving.SD5V2 :
RiemannHypothesis →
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
let M : ℕ → ℕ → ℕ → ℂ := fun j n m =>
  ∑ᶠ p : ℝ × ℝ, if core j p ∧ (n:ℝ) ≤ V p ∧ V p < (n:ℝ)+1 then
    c p * e (V p*Real.log X) * (((V p-(n:ℝ)-1/2:ℝ):ℂ)^m) else 0
let Q : ℝ := ∑ m ∈ Finset.Icc 0 ⌈10*Real.log (Real.log (10*(X:ℝ)))⌉₊,
  A^m/(m.factorial:ℝ) * ∑ j ∈ Finset.Icc 0 ⌈U*Real.log (2*U)^2⌉₊,
    ∑ n ∈ Finset.Ico (2^j) (2*2^j), ‖M j n m‖^2
let H : ℕ → ℕ → ℝ → ℂ := fun r j x =>
  ∑ᶠ p : ℝ × ℝ, if (2:ℝ)^j ≤ V p ∧ V p < 2*(2:ℝ)^j ∧
    (r = 0 ∨ (r = 1 ∧ core j p) ∨ (r = 2 ∧ ¬ core j p)) then
     c p*e (V p*(Real.log X+x)) else 0
let G : ℕ → ℕ → ℝ := fun r j => ∫ x : ℝ, χ x * ‖H r j x‖^2
∀ J : ℕ, (∑ j ∈ Finset.range J, G 1 j) ≤ C*(1+Q) := by
  intro _ A χ ha hc hh
  exact TriangleSD5Pack.energy_control A χ ha (hc 0).continuous (fun x => (hh x).1) (fun x => (hh x).2.1)

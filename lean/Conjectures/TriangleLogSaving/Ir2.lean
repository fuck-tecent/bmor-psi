import Mathlib

/- IR2: compare multiples of j and j+1 for every j in a dyadic interval.
Four samples force a discrepancy in each row. The second moment of the
number of rows incident to an integer costs one logarithm. -/
open Real Finset
namespace MultiplicativeOscillation
noncomputable section

def e (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))
def θ (X : ℕ) (w : ℝ) (k : ℕ) := w * log ((k:ℝ)/X)
def target (X : ℕ) (w b s : ℝ) (k : ℕ) := e (b + s*log k + sin (θ X w k))
def err (X : ℕ) (w b s : ℝ) (a : ℕ → ℂ) (k : ℕ) := ‖a k - target X w b s k‖
def gap (w : ℝ) (j : ℕ) := w * (log (j+1:ℕ) - log j)
def step (w t : ℝ) (m : ℕ) := ⌈(m:ℝ)*Real.exp (t/w)⌉₊
def R (X : ℕ) := Finset.Icc X (5*X/4)
def J (n : ℕ) := Finset.Icc n (2*n)
def row (X j : ℕ) := Finset.Icc (X/j+1) ((11*X)/(10*j))
def jump (x h : ℝ) := sin (x+h) - sin x

lemma e_add (u v : ℝ) : e (u+v) = e u * e v := by
  simp [e,mul_add,Complex.exp_add]

lemma e_norm (u : ℝ) : ‖e u‖ = 1 := Complex.norm_exp_I_mul_ofReal u

lemma e_im (u : ℝ) : (e u).im = sin u := by
  rw [e, mul_comm, Complex.exp_ofReal_mul_I_im]

lemma logStep {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    log ((j+1)*m : ℕ) = log (j*m : ℕ) + (log (j+1:ℕ) - log j) := by
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

lemma phaseStep {X j m : ℕ} (hX : 0 < X) (hj : 0 < j) (hm : 0 < m) (w : ℝ) :
    θ X w ((j+1)*m) = θ X w (j*m) + gap w j := by
  unfold θ gap
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    logStep hj hm]
  ring

lemma rowRatio {X j : ℕ} {a : ℕ → ℂ} (hX : 0 < X) (hj : 0 < j)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (w b s : ℝ) :
    ∃ z : ℝ, ∀ m : ℕ, 0 < m →
      |sin (jump (θ X w (j*m)) (gap w j)) - z| ≤
        err X w b s a (j*m) + err X w b s a ((j+1)*m) := by
  let q := a (j+1) / a j
  let d := s * (log (j+1:ℕ) - log j)
  have hq : ‖q‖ = 1 := by unfold q; rw [norm_div, ha _ (by omega), ha j hj, div_one]
  have hn : a j ≠ 0 := norm_ne_zero_iff.mp (by rw [ha j hj]; norm_num)
  refine ⟨(q * e (-d)).im, ?_⟩
  intro m hm
  let x := jump (θ X w (j*m)) (gap w j)
  let u := target X w b s (j*m)
  let v := target X w b s ((j+1)*m)
  have hu : ‖u‖ = 1 := e_norm _
  have hv : v = u * e d * e x := by
    unfold v u target
    rw [← e_add, ← e_add, phaseStep hX hj hm, logStep hj hm]
    unfold x jump d
    congr 1
    ring
  have he : q * a (j*m) = a ((j+1)*m) := by
    rw [hmul _ _ hj hm, hmul _ _ (by omega) hm, ← mul_assoc]
    unfold q
    rw [div_mul_cancel₀ _ hn]
  have hId : (e x - q * e (-d)) * (u * e d) = v - q * u := by
    have hc : e (-d) * e d = 1 := by rw [← e_add, neg_add_cancel]; simp [e]
    rw [hv]
    linear_combination -q*u*hc
  calc
    _ = |(e x - q*e (-d)).im| := by rw [Complex.sub_im, e_im]
    _ ≤ ‖e x - q*e (-d)‖ := Complex.abs_im_le_norm _
    _ = ‖v-q*u‖ := by rw [← hId, norm_mul, norm_mul u, hu, e_norm, one_mul, mul_one]
    _ ≤ ‖v-a ((j+1)*m)‖ + ‖a ((j+1)*m) - q*u‖ := by simpa [dist_eq_norm] using dist_triangle v (a ((j+1)*m)) (q*u)
    _ = _ := by
      rw [show a ((j+1)*m) - q*u = q*(a (j*m)-u) by rw [mul_sub,he],
          norm_mul,hq,one_mul,norm_sub_rev v,add_comm]
      rfl

lemma gap_bounds {j : ℕ} {w : ℝ} (hw : 1000 ≤ w)
    (h1 : w ≤ (j:ℝ)) (h2 : (j:ℝ)+1 ≤ 3*w) : 1/3 ≤ gap w j ∧ gap w j ≤ 1 := by
  have hp : (0:ℝ) < j := by linarith
  have hw' : 0 < w := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (j:ℝ) / (j+1:ℕ) by positivity)
  have h' := log_le_sub_one_of_pos (show 0 < ((j+1:ℕ):ℝ) / j by positivity)
  rw [log_div (by positivity) (by positivity)] at h h'
  unfold gap
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (show 1-(j:ℝ)/(j+1:ℕ) ≤ log (j+1:ℕ)-log j by linarith) hw'.le)
    push_cast
    field_simp
    linarith
  · apply (mul_le_mul_of_nonneg_left h' hw'.le).trans
    push_cast
    field_simp
    linarith

lemma pair (u z : ℝ) (hu : |u| ≤ 1) (h1 : |sin u-z| ≤ 3/100)
    (h2 : |sin (-u)-z| ≤ 3/100) : |u| ≤ 3/50 := by
  rw [sin_neg] at h2
  have hs : |sin u| ≤ 3/100 := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith [(mul_le_mul_of_nonneg_right hp (abs_nonneg u)).trans
    ((Real.mul_abs_le_abs_sin (by linarith [pi_gt_three] : |u| ≤ π/2)).trans hs)]

lemma jumps {x h z : ℝ} (hl : 1/3 ≤ h) (hh : h ≤ 1)
    (h0 : |sin (jump (x+0) h)-z| ≤ 3/100)
    (h1 : |sin (jump (x+π) h)-z| ≤ 3/100)
    (h2 : |sin (jump (x+π/2) h)-z| ≤ 3/100)
    (h3 : |sin (jump (x+(π/2+π)) h)-z| ≤ 3/100) : False := by
  have hb (y : ℝ) : |jump y h| ≤ 1 := by
    apply (abs_sin_sub_sin_le _ _).trans
    rw [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ h)]
    exact hh
  have hn (y : ℝ) : jump (y+π) h = -jump y h := by
    rw [jump, add_right_comm, sin_add_pi, sin_add_pi, jump]; ring
  rw [add_zero] at h0
  rw [hn] at h1
  rw [← add_assoc,hn] at h3
  have a := pair _ _ (hb x) h0 h1
  have b := pair _ _ (hb (x+π/2)) h2 h3
  rw [jump, add_right_comm, sin_add_pi_div_two, sin_add_pi_div_two] at b
  unfold jump at a
  have eq : sin h = (sin (x+h)-sin x)*cos x - (cos (x+h)-cos x)*sin x := by
    have aux := Real.sin_sub (x+h) x
    rw [add_sub_cancel_left] at aux
    rw [aux]; ring
  have small : |sin h| ≤ 3/50*1 + 3/50*1 := by
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul a (abs_cos_le_one _) (abs_nonneg _) (by norm_num))
      (mul_le_mul b (abs_sin_le_one _) (abs_nonneg _) (by norm_num))
  have hp : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have hs := (mul_le_mul hp hl (by linarith) (by positivity)).trans
    (Real.mul_le_sin (by linarith) (by linarith [pi_gt_three] : h ≤ π/2))
  linarith [le_abs_self (sin h)]

lemma step_mono {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : StrictMono (step w t) := by
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  intro i j hij
  apply Nat.lt_ceil.mpr
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ (i:ℝ)*Real.exp (t/w) by positivity)
  have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  unfold step
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (t/w)).le]


lemma rangeFacts {X j m : ℕ} {w t : ℝ} (hw : 1000 ≤ w) (hx : w^3 ≤ X)
    (hj : w ≤ (j:ℝ)) (hj' : (j:ℝ)+1 ≤ 3*w)
    (ht : 0 ≤ t) (ht' : t ≤ 8) (hm : m ∈ row X j) :
    100*w ≤ (m:ℝ) ∧ j*step w t m ∈ R X ∧ (j+1)*step w t m ∈ R X := by
  have hp : 0 < w := by linarith
  have hjp : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
  have hlo : X < m*j := (Nat.div_lt_iff_lt_mul hjp).mp h1
  have hup : m*(10*j) ≤ 11*X := (Nat.le_div_iff_mul_le (by positivity)).mp h2
  have hi : (X:ℝ) < (m:ℝ)*j := by exact_mod_cast hlo
  have htop : (m:ℝ)*(10*j) ≤ 11*X := by exact_mod_cast hup
  have hmw : 100*w ≤ (m:ℝ) := by
    by_contra! h
    have ht1 := mul_le_mul h.le (show (j:ℝ) ≤ 3*w by linarith)
      (Nat.cast_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg w)]
  have ht1 : t/w ≤ 1/100 := (div_le_iff₀ hp).mpr (by linarith)
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (t/w) ≤ 11/10 :=
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-t/w)).mpr (by linarith))
  let r := step w t m
  have hmr : m ≤ r := by
    have hl : (m:ℝ) ≤ r :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans (Nat.le_ceil _)
    exact_mod_cast hl
  have hu : (r:ℝ) < (m:ℝ)*Real.exp (t/w) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hru : (r:ℝ) ≤ (111/100)*(m:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
  have hprod := mul_le_mul (show (j:ℝ)+1 ≤ 101/100*(j:ℝ) by linarith) hru
    (Nat.cast_nonneg _) (by positivity)
  have h5 : 4*((j+1)*r) ≤ 5*X := by
    have h5' : 4*(((j:ℝ)+1)*r) ≤ 5*X := by linarith
    exact_mod_cast h5'
  have h6 := Nat.mul_le_mul_right j hmr
  change _ ∧ j*r ∈ R X ∧ (j+1)*r ∈ R X
  rw [Nat.add_mul,one_mul] at h5
  rw [Nat.add_mul j 1,one_mul]
  rw [mul_comm m j] at hlo h6
  rw [mul_comm r j] at h6
  exact ⟨hmw, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

lemma step_error {X j m : ℕ} {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t)
    (hm : 100*w ≤ (m:ℝ)) (hX : 0 < X) (hj : 0 < j) :
    |θ X w (j*step w t m) - (θ X w (j*m) + t)| ≤ 1/100 := by
  have hmp : (0:ℝ) < m := by linarith
  let a := (m:ℝ)*Real.exp (t/w)
  let r := step w t m
  have hma : (m:ℝ) ≤ a := le_mul_of_one_le_right hmp.le (Real.one_le_exp_iff.mpr (by positivity))
  have ha := lt_of_lt_of_le hmp hma
  have hr : a ≤ r := Nat.le_ceil _
  have hrp := lt_of_lt_of_le ha hr
  have hh : (r:ℝ) < a+1 := Nat.ceil_lt_add_one ha.le
  have he : θ X w (j*r) - (θ X w (j*m) + t) = w * log ((r:ℝ)/a) := by
    unfold θ a
    rw [Nat.cast_mul, Nat.cast_mul, log_div (by positivity) (by positivity),
        log_div (by positivity) (by positivity), log_div hrp.ne' (by positivity),
        log_mul (by positivity) hrp.ne', log_mul (by positivity) hmp.ne',
        log_mul hmp.ne' (by positivity), log_exp]
    field_simp
    ring
  change |θ X w (j*r) - _| ≤ _
  rw [he, abs_of_nonneg (mul_nonneg hw.le (Real.log_nonneg ((one_le_div ha).mpr hr)))]
  calc
    _ ≤ w * ((r:ℝ)/a - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hw.le
    _ ≤ w * (1/a) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      rw [sub_le_iff_le_add, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
      linarith
    _ ≤ 1/100 := by rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ)<100)]
                    rw [div_mul_eq_mul_div, div_le_iff₀ ha]; linarith

lemma perturbed {x y h z : ℝ} (hd : |y-x| ≤ 1/100)
    (hz : |sin (jump y h)-z| ≤ 1/100) : |sin (jump x h)-z| ≤ 3/100 := by
  have h1 := (abs_sin_sub_sin_le _ _).trans hd
  have h2 := (abs_sin_sub_sin_le (y+h) (x+h))
  rw [add_sub_add_right_eq_sub] at h2
  have he : |jump y h - jump x h| ≤ 2/100 := by
    rw [jump,jump,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (h2.trans hd) h1).trans (by norm_num))
  have h3 := (abs_sin_sub_sin_le _ _).trans he
  rw [abs_sub_comm] at h3
  exact (abs_sub_le _ (sin (jump y h)) _).trans ((add_le_add h3 hz).trans (by norm_num))

def weight (X : ℕ) (E : ℕ → ℝ) (j : ℕ) := ∑ k ∈ R X, if j ∣ k then E k else 0

lemma shiftedSum {X j d : ℕ} {E : ℕ → ℝ} (hE : ∀ i, 0 ≤ E i) (hd : 0 < d)
    {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t)
    (hm : ∀ m ∈ row X j, d * step w t m ∈ R X) :
    (∑ m ∈ row X j, E (d * step w t m)) ≤ weight X E d := by
  have hi : Function.Injective (fun m => d * step w t m) := by
    intro a b h
    exact (step_mono hw ht).injective (Nat.eq_of_mul_eq_mul_left hd h)
  unfold weight
  apply Finset.sum_le_sum_of_injOn (fun m => d * step w t m) hi.injOn
  · exact Finset.image_subset_iff.mpr hm
  · intro i _
    simp
  · intro i _ _
    split <;> simp [hE]

lemma rowCost {X j : ℕ} {w : ℝ} (hw : 1000 ≤ w) (hx : w^3 ≤ X)
    (hj : w ≤ (j:ℝ)) (hj' : (j:ℝ)+1 ≤ 3*w)
    {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (b s : ℝ) :
    ((row X j).card:ℝ) ≤ 400 * (weight X (err X w b s a) j + weight X (err X w b s a) (j+1)) := by
  let E := err X w b s a
  have hE (k : ℕ) : 0 ≤ E k := norm_nonneg _
  let F := fun t m => E (j*step w t m) + E ((j+1)*step w t m)
  have hp : 0 < w := by linarith
  have hjp : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have hxp : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < w^3) hx)
  have ht (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 8) :
      (∑ m ∈ row X j, F t m) ≤ weight X E j + weight X E (j+1) := by
    simp only [F,Finset.sum_add_distrib]
    exact add_le_add (shiftedSum hE hjp hp h fun m hm => (rangeFacts hw hx hj hj' h h' hm).2.1)
      (shiftedSum hE (by omega) hp h fun m hm => (rangeFacts hw hx hj hj' h h' hm).2.2)
  obtain ⟨z,hz⟩ := rowRatio hxp hjp ha hmul w b s
  obtain ⟨hlo,hhi⟩ := gap_bounds hw hj hj'
  have lower (m : ℕ) (hm : m ∈ row X j) :
      (1/100:ℝ) ≤ F 0 m + F π m + F (π/2) m + F (π/2+π) m := by
    have hm' := (rangeFacts hw hx hj hj' (le_refl (0:ℝ)) (by norm_num) hm).1
    have hh (t : ℝ) : 0 ≤ F t m := add_nonneg (hE _) (hE _)
    have help (t : ℝ) (h : 0 ≤ t) (hc : F t m ≤ 1/100) :
        |sin (jump (θ X w (j*m)+t) (gap w j)) - z| ≤ 3/100 := by
      have hmp : (0:ℝ) < m := by linarith
      have hr : 0 < step w t m := Nat.ceil_pos.mpr (by positivity)
      exact perturbed (step_error hp h hm' hxp hjp) ((hz _ hr).trans hc)
    by_contra! h
    have a0 := hh 0
    have a1 := hh π
    have a2 := hh (π/2)
    have a3 := hh (π/2+π)
    exact jumps hlo hhi (help 0 le_rfl (by linarith)) (help π pi_pos.le (by linarith))
      (help (π/2) (by positivity) (by linarith)) (help (π/2+π) (by positivity) (by linarith))
  have h := Finset.sum_le_sum lower
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at h
  change _ ≤ 400 * (weight X E j + weight X E (j+1))
  linarith [ht 0 le_rfl (by norm_num),ht π pi_pos.le (by linarith [pi_lt_four]),
    ht (π/2) (by positivity) (by linarith [pi_lt_four]),
    ht (π/2+π) (by positivity) (by linarith [pi_lt_four])]

def band (n : ℕ) := Finset.Icc n (3*n)
def ind (d k : ℕ) : ℝ := if d ∣ k then 1 else 0
def hits (n k : ℕ) : ℝ := ∑ d ∈ band n, ind d k

lemma ind_nonneg (d k : ℕ) : 0 ≤ ind d k := by unfold ind; split <;> norm_num

lemma multiples {U : Finset ℕ} {N d : ℕ} (hd : 0 < d)
    (hU : ∀ k ∈ U, 0 < k ∧ k ≤ N) :
    (∑ k ∈ U, ind d k) ≤ (N:ℝ)/d := by
  have h : U.filter (fun k => d ∣ k) ⊆
      (Finset.range N.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    intro k hk
    obtain ⟨hk,hdiv⟩ := Finset.mem_filter.mp hk
    obtain ⟨hp,hl⟩ := hU k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp.ne',hdiv⟩
  have hc := Finset.card_le_card h
  rw [Nat.card_multiples'] at hc
  unfold ind
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc

lemma joint {n X i j : ℕ} (hn : 0 < n) (hx : 0 < X) (hi : i ∈ band n) (hj : j ∈ band n) :
    (∑ k ∈ R X, ind i k * ind j k) ≤ (2*(X:ℝ)/n^2) * (i.gcd j:ℝ) := by
  have hi' := hn.trans_le (Finset.mem_Icc.mp hi).1
  have hj' := hn.trans_le (Finset.mem_Icc.mp hj).1
  have hl := Nat.lcm_pos hi' hj'
  have hm := Nat.mul_le_mul (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  have he : (n:ℝ)^2 ≤ (i.gcd j:ℝ)*i.lcm j := by
    rw [sq]
    exact_mod_cast (hm.trans_eq (Nat.gcd_mul_lcm i j).symm)
  calc
    _ ≤ ∑ k ∈ R X, ind (i.lcm j) k := by
      apply Finset.sum_le_sum
      intro k _
      unfold ind
      by_cases h : i ∣ k ∧ j ∣ k
      · simp [h.1,h.2,Nat.lcm_dvd h.1 h.2]
      · split_ifs <;> norm_num
        tauto
    _ ≤ ((2*X:ℕ):ℝ) / (i.lcm j:ℝ) := by
      apply multiples hl
      intro k hk
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
      omega
    _ ≤ _ := by
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) X)]

lemma gcd_sum {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ band n, ∑ j ∈ band n, (i.gcd j:ℝ)) ≤
    ((3*n:ℕ):ℝ)^2 * (1 + log (3*n:ℕ)) := by
  let N := 3*n
  let D := Finset.Icc 1 N
  have bounds (i : ℕ) (hi : i ∈ band n) : 0 < i ∧ i ≤ N :=
    ⟨hn.trans_le (Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2⟩
  have localBound (i : ℕ) (hi : i ∈ band n) (j : ℕ) (hj : j ∈ band n) :
      (i.gcd j:ℝ) ≤ ∑ d ∈ D, (d:ℝ)*ind d i*ind d j := by
    have hi' := (bounds i hi).1
    have hg : i.gcd j ∈ D := Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hi',
      (Nat.le_of_dvd hi' (Nat.gcd_dvd_left i j)).trans (bounds i hi).2⟩
    have he := Finset.single_le_sum (f := fun d : ℕ => (d:ℝ)*ind d i*ind d j)
      (fun d _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _ _)) (ind_nonneg _ _)) hg
    simpa only [ind, Nat.gcd_dvd_left, Nat.gcd_dvd_right, ite_true, mul_one] using he
  have hh : (∑ d ∈ D, (d:ℝ)⁻¹) ≤ 1 + log N := by
    simpa only [D,harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  calc
    _ ≤ ∑ i ∈ band n, ∑ j ∈ band n, ∑ d ∈ D, (d:ℝ)*ind d i*ind d j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (localBound i hi)
    _ = ∑ d ∈ D, (d:ℝ) * (∑ i ∈ band n, ind d i)^2 := by
      simp_rw [Finset.sum_comm (s := band n) (t := D)]
      apply Finset.sum_congr rfl
      intro d _
      simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul,mul_assoc]
    _ ≤ ∑ d ∈ D, (N:ℝ)^2 * (d:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
      have hh' := multiples hd' bounds
      have hn' := Finset.sum_nonneg (s := band n) (f := ind d) (fun i _ => ind_nonneg d i)
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn' hh' 2) (Nat.cast_nonneg d)).trans ?_
      field_simp
      exact le_rfl
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma hit_sq {n X : ℕ} (hn : 0 < n) (hx : 0 < X) :
    (∑ k ∈ R X, (hits n k)^2) ≤ 18*(X:ℝ)*(1+log (3*n:ℕ)) := by
  calc
    _ = ∑ i ∈ band n, ∑ j ∈ band n, ∑ k ∈ R X, ind i k * ind j k := by
      unfold hits
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ i ∈ band n, ∑ j ∈ band n, (2*(X:ℝ)/n^2) * (i.gcd j:ℝ) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => joint hn hx hi hj
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (gcd_sum hn) (show 0 ≤ 2*(X:ℝ)/n^2 by positivity)).trans ?_
      push_cast
      field_simp
      ring_nf
      exact le_rfl

lemma rowSize {X j n : ℕ} (hn : 0 < n) (hX : 40*n ≤ X) (hj : j ∈ J n) :
    X ≤ 40*n*(row X j).card := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hjp := hn.trans_le hl
  have h1 := Nat.div_mul_le_self X j
  have h2 := Nat.lt_div_mul_add (a := 11*X) (show 0 < 10*j by positivity)
  have h3 : 11*X/(10*j) ≤ (row X j).card + X/j := by
    rw [row, Nat.card_Icc]; omega
  have h4 := Nat.mul_le_mul_right j h3
  have h5 := Nat.mul_le_mul_left (row X j).card hu
  rw [Nat.add_mul] at h4
  nlinarith

lemma allRows {X n : ℕ} (hn : 0 < n) (hX : 40*n ≤ X)
    (E : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k)
    (hrow : ∀ j ∈ J n, ((row X j).card:ℝ) ≤
      400 * (weight X E j + weight X E (j+1))) :
    (X:ℝ) ≤ 32000 * ∑ k ∈ R X, hits n k * E k := by
  let W := weight X E
  have hp (d : ℕ) : 0 ≤ W d := by
    apply Finset.sum_nonneg
    intro k _
    split <;> simp [hE]
  have s1 : (∑ d ∈ J n, W d) ≤ ∑ d ∈ band n, W d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hp d)
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨h1,by omega⟩
  have s2 : (∑ d ∈ J n, W (d+1)) ≤ ∑ d ∈ band n, W d := by
    apply Finset.sum_le_sum_of_injOn (fun i => i+1) Nat.succ_injective.injOn
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · exact fun _ _ => le_rfl
    · exact fun d _ _ => hp d
  have eq : (∑ k ∈ R X, hits n k * E k) = ∑ d ∈ band n, W d := by
    simp only [hits,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ind,W,weight,ite_mul]
  rw [eq]
  have hc : (n:ℝ) ≤ (J n).card := by
    exact_mod_cast (show n ≤ (J n).card by rw [J,Nat.card_Icc]; omega)
  have h : (∑ _ ∈ J n, (X:ℝ)) ≤ ∑ j ∈ J n, 40*(n:ℝ)*((row X j).card:ℝ) :=
    Finset.sum_le_sum fun j hj => by exact_mod_cast rowSize hn hX hj
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h
  have h' := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h'
  have h'' : (∑ j ∈ J n, ((row X j).card:ℝ)) ≤ 800 * ∑ d ∈ band n, W d := by
    change _ ≤ 400 * ((∑ j ∈ J n, W j) + ∑ j ∈ J n, W (j+1)) at h'
    linarith
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ) by positivity)).mp
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) X),
    mul_le_mul_of_nonneg_left h'' (Nat.cast_nonneg (α := ℝ) n)]

lemma finish {X : ℕ} {w : ℝ} (hw : 1000 ≤ w) (hx : w^3 ≤ X)
    {a : ℕ → ℂ} (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (b s : ℝ) : (1/100000000000:ℝ)*X ≤ log w * ∑ k ∈ R X, (err X w b s a k)^2 := by
  let n := ⌈w⌉₊
  let E := err X w b s a
  have hp : 0 < w := by linarith
  have hlo : w ≤ (n:ℝ) := Nat.le_ceil w
  have hhi : (n:ℝ) < w+1 := Nat.ceil_lt_add_one hp.le
  have hn : 0 < n := Nat.ceil_pos.mpr hp
  have hxp : (0:ℝ) < X := lt_of_lt_of_le (by positivity) hx
  have hX : 40*n ≤ X := by
    have hh : 40*(n:ℝ) ≤ X := by
      nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg w)]
    exact_mod_cast hh
  have hlog : 1 + log (3*n:ℕ) ≤ 3 * log w := by
    have h1 : 1 ≤ log w := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ w)
      rw [Real.log_pow] at h
      push_cast at h
      linarith [Real.log_two_gt_d9]
    have h2 : ((3*n:ℕ):ℝ) ≤ w^2 := by push_cast; nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    norm_num only [Nat.cast_ofNat] at h3 ⊢
    linarith
  have h := allRows hn hX E (fun _ => norm_nonneg _) (by
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
    have ha' : (n:ℝ) ≤ j := by exact_mod_cast hj1
    have hb' : (j:ℝ) ≤ 2*n := by exact_mod_cast hj2
    exact rowCost hw hx (by linarith) (by linarith) ha hmul b s)
  have hsq := hit_sq hn (show 0 < X by exact_mod_cast hxp)
  have h2 : (∑ k ∈ R X, hits n k ^ 2) ≤ 54*(X:ℝ)*log w := by
    linarith [mul_le_mul_of_nonneg_left hlog hxp.le]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq (R X) (hits n) E
  have h4 : 0 ≤ ∑ k ∈ R X, E k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 := pow_le_pow_left₀ hxp.le h 2
  have h6 := h3.trans (mul_le_mul_of_nonneg_right h2 h4)
  change _ ≤ log w * ∑ k ∈ R X, E k ^ 2
  apply (mul_le_mul_iff_right₀ hxp).mp
  linarith [sq_nonneg (X:ℝ)]

end
end MultiplicativeOscillation

theorem Conjectures.TriangleLogSaving.Ir2 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let f := fun (X : ℕ) (ω : ℝ) (x : ℝ) => Real.sin (ω*Real.log (x/X))
∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ ω : ℝ, 1000 ≤ ω → ω^3 ≤ X →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
∀ b σ : ℝ, c*X ≤ Real.log ω *
 (∑ k ∈ R X, ‖a k - e (b + σ*Real.log k + f X ω k)‖^2) := by
  exact ⟨1/100000000000,by norm_num,16,le_rfl,fun _ _ _ hw hx _ ha hmul b s =>
    MultiplicativeOscillation.finish hw hx ha hmul b s⟩

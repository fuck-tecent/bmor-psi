import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle

-- RAEndpoint
section
open Real Finset
open scoped ContDiff SchwartzMap

namespace YoungWu.Angle.RA

variable {b : 𝓢(ℝ, ℂ)} {G : ℝ → ℂ} {K p h r l d : ℕ} {T t U V : ℝ}

noncomputable def shortShift (K h l : ℕ) : ℝ :=
  2*log h + log l + 2*log (4*π/K)

noncomputable def leftShift (K : ℕ) (T t : ℝ) : ℝ :=
  2*log (K/(4*π*T)) + t

noncomputable def rightShift (K r : ℕ) (t : ℝ) : ℝ :=
  2*log (K/(4*π*(r:ℝ))) - t

noncomputable def endpoint (ib : Inside b) (hg : ContDiff ℝ ∞ G)
    (K h r l : ℕ) (T t : ℝ) : 𝓢(ℝ, ℂ) :=
  window ib W_smooth hg (shortShift K h l) (leftShift K T t) (rightShift K r t)

theorem endpoint_inside (ib : Inside b) (hg : ContDiff ℝ ∞ G)
    (K h r l : ℕ) (T t : ℝ) : Inside (endpoint ib hg K h r l T t) :=
  window_inside ib W_smooth hg (shortShift K h l) (leftShift K T t) (rightShift K r t)

theorem shifts_ordered (kp : 0 < K) (rp : 0 < r) (tp : 0 < T) (ht : t ≤ log (T/r)) :
    leftShift K T t ≤ rightShift K r t := by
  unfold leftShift rightShift
  simp (disch := positivity) only [log_div, log_mul] at ht ⊢
  linarith

theorem short_control (hu : UpperTail W U) (up : 0 ≤ U) (kp : 0 < K) (hp : 0 < h)
    (lp : 0 < l) : ShortControl W (shortShift K h l) (U * shortPower K h l) := by
  intro n hn u uy
  apply (hu n hn _).trans
  apply mul_le_mul_of_nonneg_left _ up
  have q : u ≤ log (4*π) := uy.2.trans (log_le_log (by norm_num) (by linarith [pi_gt_three]))
  rw [shortPower, rpow_def_of_pos (by positivity), exp_le_exp, shortShift]
  simp (disch := positivity) only [log_div, log_mul, log_pow] at q ⊢
  push_cast
  linarith

theorem long_control (hv : LeftTail G V) (vp : 0 ≤ V) (kp : 0 < K) (rp : 0 < r)
    (tp : 0 < T) (ht : t ≤ log (T/r)) :
    GapControl G (leftShift K T t) (rightShift K r t)
      (2*V * exp (-(17/40)*t) * longPower K r) := by
  intro n hn u uy
  let m : ℂ := if n = 0 then 2 else 0
  let X := leftShift K T t + 2*u
  let Y := rightShift K r t + 2*u
  have xy : X ≤ Y := add_le_add (shifts_ordered kp rp tp ht) le_rfl
  have q : u ≤ log (4*π) := uy.2.trans (log_le_log (by norm_num) (by linarith [pi_gt_three]))
  have e : exp ((17/40)*Y) ≤ exp (-(17/40)*t)*longPower K r := by
    rw [longPower, rpow_def_of_pos (by positivity), ← exp_add, exp_le_exp]
    unfold Y rightShift
    simp (disch := positivity) only [log_div, log_mul] at q ⊢
    linarith
  have a : ‖iteratedDeriv n G X - m‖ ≤ V * exp ((17/40)*Y) :=
    (hv n hn X).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left xy (by norm_num))) vp)
  have z : ‖iteratedDeriv n G Y - m‖ ≤ V * exp ((17/40)*Y) := hv n hn Y
  change ‖iteratedDeriv n G X - iteratedDeriv n G Y‖ ≤ _
  rw [← sub_sub_sub_cancel_right (iteratedDeriv n G X) (iteratedDeriv n G Y) m]
  apply (norm_sub_le ..).trans
  apply (add_le_add a z).trans
  rw [← two_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*V)).trans_eq
  ring

theorem endpoint_price (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : ℝ → ℂ} (hg : ContDiff ℝ ∞ G) {K h r l : ℕ} {T t U V : ℝ},
      UpperTail W U → LeftTail G V → 0 ≤ U → 0 ≤ V →
      0 < K → 0 < h → 0 < r → 0 < l → 0 < T → t ≤ log (T/r) →
      price (endpoint ib hg K h r l T t) ≤
        C * U * V * exp (-(17/40)*t) * shortPower K h l * longPower K r := by
  obtain ⟨C, cp, hC⟩ := window_price ib
  refine ⟨2*C, by positivity, ?_⟩
  intro G hg K h r l T t U V hu hv up vp kp hp rp lp tp ht
  unfold endpoint
  have sn : 0 ≤ U * shortPower K h l := by unfold shortPower; positivity
  have ln : 0 ≤ 2*V * exp (-(17/40)*t) * longPower K r := by unfold longPower; positivity
  apply (hC W_smooth hg sn ln (short_control hu up kp hp lp)
    (long_control hv vp kp rp tp ht)).trans_eq
  ring

open scoped Classical

def allowed (p : ℕ) (T t : ℝ) (i : ℕ × ℕ × ℕ) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧ p*i.2.1 ≠ i.2.2 ∧ t ≤ log (T/i.2.1)

noncomputable def endpointError (ib : Inside b) (hg : ContDiff ℝ ∞ G)
    (p K : ℕ) (T t : ℝ) (i : ℕ × ℕ × ℕ) : ℂ :=
  if allowed p T t i then
    rowDiff p K i.1 i.2.1 i.2.2 (endpoint ib hg K i.1 i.2.1 i.2.2 T t)
  else 0

theorem endpointError_bound (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : ℝ → ℂ} (hg : ContDiff ℝ ∞ G) {p K : ℕ} {T t V : ℝ},
      LeftTail G V → 0 ≤ V → 0 < p → 0 < K → 0 < T → ∀ i : ℕ × ℕ × ℕ,
      ‖endpointError ib hg p K T t i‖ ≤
        C * V * exp (-(17/40)*t) * scale p K * powerWeight i := by
  obtain ⟨C, cp, hc⟩ := endpoint_price ib
  obtain ⟨D, dp, hd⟩ := rowDiff_bound
  obtain ⟨U, up, hu⟩ := W_upper
  refine ⟨D*C*U, by positivity, ?_⟩
  intro G hg p K T t V hv vp pp kp tp i
  rw [endpointError]
  split
  next ok =>
    obtain ⟨hp,rp,lp,ab,ht⟩ := ok
    have a := hc hg hu hv up.le vp kp hp rp lp tp ht
    apply (hd pp kp hp rp lp ab (endpoint_inside ib hg K i.1 i.2.1 i.2.2 T t) (by positivity) a).trans_eq
    ring
  next =>
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (scale_nonneg _ _)) (powerWeight_nonneg i)

theorem endpointError_total (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : ℝ → ℂ} (hg : ContDiff ℝ ∞ G) {p K : ℕ} {T t V : ℝ},
      LeftTail G V → 0 ≤ V → 0 < p → 0 < K → 0 < T →
      Summable (endpointError ib hg p K T t) ∧
      (∑' i, ‖endpointError ib hg p K T t i‖) ≤ C * V * exp (-(17/40)*t) * scale p K := by
  obtain ⟨C, cp, h⟩ := endpointError_bound ib
  let Z := ∑' i, powerWeight i
  have zn : 0 ≤ Z := tsum_nonneg powerWeight_nonneg
  refine ⟨C*(1+Z), by positivity, ?_⟩
  intro G hg p K T t V hv vp pp kp tp
  have a := sum_major (h hg (t := t) hv vp pp kp tp)
  refine ⟨a.1, a.2.trans ?_⟩
  have s := scale_nonneg p K
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : Z ≤ 1+Z)
    (by positivity : 0 ≤ C*V*exp (-(17/40)*t)*scale p K)).trans_eq
  ring

end YoungWu.Angle.RA
open MeasureTheory

namespace YoungWu.Angle.RA

variable {b : 𝓢(ℝ, ℂ)} {G : ℝ → ℂ} {K p h r l d : ℕ} {T t U V : ℝ}

theorem endpoint_value (ib : Inside b) (hg : ContDiff ℝ ∞ G)
    (kp : 0 < K) (rp : 0 < r) (h l : ℕ) (tp : 0 < T) (t : ℝ) {x : ℝ} (xp : 0 < x) :
    endpoint ib hg K h r l T t (x/K) =
      b (x/K) * W (2*log h + log l - 2*log (x/(4*π))) *
      (G (2*log (x/(4*π*T)) + t) - G (2*log (x/(4*π*(r:ℝ))) - t)) := by
  rw [endpoint, window_apply, shortShift, leftShift, rightShift]
  simp (disch := positivity) only [log_div, log_mul]
  ring_nf

end YoungWu.Angle.RA

open MeasureTheory Real Filter
open scoped ContDiff SchwartzMap

namespace YoungWu.Angle.RA

variable {b : 𝓢(ℝ, ℂ)} {G g : ℝ → ℂ} {V T : ℝ} {p K : ℕ}

end YoungWu.Angle.RA

open Real Finset
open scoped SchwartzMap ContDiff Classical

namespace YoungWu.Angle.RA

noncomputable def stair (x : ℝ) : ℝ := smoothTransition (2*(x-4))

theorem stair_smooth : ContDiff ℝ ∞ stair :=
  smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2*(x-4)) by fun_prop)

theorem stair_mono : Monotone stair :=
  fun _ _ h => smoothTransition.monotone (by linarith)

theorem stair_zero {x : ℝ} (h : x ≤ 4) : stair x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith : 2*(x-4) ≤ 0)

theorem stair_one {x : ℝ} (h : 9/2 ≤ x) : stair x = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(x-4))

theorem stair_range (x : ℝ) : 0 ≤ stair x ∧ stair x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

noncomputable def ratio (m : ℕ) : ℝ := if m = 2 then 2/3 else 3/4

theorem ratio_range (m : ℕ) : 2/3 ≤ ratio m ∧ ratio m ≤ 3/4 := by
  unfold ratio
  split_ifs <;> norm_num

noncomputable def pane (m : ℕ) (x : ℝ) : ℝ := stair x - stair (ratio m * x)

theorem pane_smooth (m : ℕ) : ContDiff ℝ ∞ (pane m) :=
  stair_smooth.sub (stair_smooth.comp
    (show ContDiff ℝ ∞ (fun x : ℝ => ratio m * x) by fun_prop))

theorem pane_out {x : ℝ} (m : ℕ) (h : x < 4 ∨ 7 < x) : pane m x = 0 := by
  obtain ⟨a,b⟩ := ratio_range m
  unfold pane
  rcases h with h|h
  · rw [stair_zero h.le, stair_zero (by nlinarith : ratio m*x ≤ 4), sub_self]
  · rw [stair_one (by linarith : 9/2 ≤ x), stair_one (by nlinarith : 9/2 ≤ ratio m*x), sub_self]

theorem pane_range (m : ℕ) (x : ℝ) : 0 ≤ pane m x ∧ pane m x ≤ 1 := by
  by_cases h : x < 4
  · rw [pane_out m (Or.inl h)]
    exact ⟨le_rfl,zero_le_one⟩
  have e : ratio m*x ≤ x := mul_le_of_le_one_left (by linarith)
    ((ratio_range m).2.trans (by norm_num))
  exact ⟨sub_nonneg.mpr (stair_mono e),
    (sub_le_self _ (stair_range _).1).trans (stair_range x).2⟩

theorem pane_compact (m : ℕ) : HasCompactSupport (fun x => (pane m x : ℂ)) := by
  refine HasCompactSupport.intro' (isCompact_Icc : IsCompact (Set.Icc (4:ℝ) 7)) isClosed_Icc ?_
  intro x hx
  have h : x < 4 ∨ 7 < x := by
    simp only [Set.mem_Icc] at hx
    by_contra! e
    exact hx e
  rw [pane_out m h, Complex.ofReal_zero]

noncomputable def bump (m : ℕ) : 𝓢(ℝ, ℂ) :=
  (pane_compact m).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (pane_smooth m))

theorem bump_apply (m : ℕ) (x : ℝ) : bump m x = (pane m x : ℂ) := rfl

theorem bump_inside (m : ℕ) : Inside (bump m) := by
  intro x hx
  rw [bump_apply,pane_out m hx,Complex.ofReal_zero]

theorem bump_bound (m : ℕ) (x : ℝ) : ‖bump m x‖ ≤ 1 := by
  rw [bump_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pane_range m x).1]
  exact (pane_range m x).2

abbrev Node := ℕ × ℕ

def levels (N : ℕ) : Finset Node := range N ×ˢ ({2,3} : Finset ℕ)

def level (z : Node) : ℕ := z.2*2^z.1

theorem level_pos {N : ℕ} {z : Node} (hz : z ∈ levels N) : 0 < level z := by
  have a := (mem_product.mp hz).2
  simp only [mem_insert, mem_singleton] at a
  have n : 0 < z.2 := by omega
  unfold level
  positivity

noncomputable def share (z : Node) (x : ℝ) : ℝ := pane z.2 (x/level z)

theorem share_nn (z : Node) (x : ℝ) : 0 ≤ share z x := (pane_range ..).1

theorem share_pair (j : ℕ) (x : ℝ) :
    share (j,2) x + share (j,3) x =
      stair (x/(2*2^j)) - stair (x/(2*2^(j+1))) := by
  simp only [share, level, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pane, ratio,
    ite_true, ite_false, show (3:ℕ) = 2 ↔ False by decide]
  have a : 2/3 * (x/(2*2^j)) = x/(3*2^j) := by field_simp <;> ring
  have b : 3/4 * (x/(3*2^j)) = x/(2*2^(j+1)) := by rw [pow_succ]; field_simp <;> ring
  rw [a,b]
  ring

theorem share_grid (N : ℕ) (x : ℝ) :
    ∑ z ∈ levels N, share z x = stair (x/2) - stair (x/(2*2^N)) := by
  rw [levels, sum_product]
  simp only [sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), sum_singleton, share_pair]
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring

theorem share_total_le (N : ℕ) (x : ℝ) : ∑ z ∈ levels N, share z x ≤ 1 := by
  rw [share_grid]
  exact (sub_le_self _ (stair_range _).1).trans (stair_range _).2

def depth (p : ℕ) : ℕ := Nat.log 2 p + 1

theorem share_total_eq {p : ℕ} {x : ℝ} (xl : 9 ≤ x) (xh : x ≤ 8*p) :
    ∑ z ∈ levels (depth p), share z x = 1 := by
  have pd : (p:ℝ) ≤ 2^(depth p) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  rw [share_grid, stair_one (by linarith : 9/2 ≤ x/2),
    stair_zero (by apply (div_le_iff₀ (by positivity)).mpr; linarith : x/(2*2^(depth p)) ≤ 4), sub_zero]

def usable (η : ℝ) (p K : ℕ) : Prop :=
  6 ≤ K ∧ (8*K)^2 < p ∧ (K:ℝ) ≤ (p:ℝ)^(3/7 + η : ℝ)

def kept (η : ℝ) (p K h r l : ℕ) : Prop :=
  usable η p K ∧ h ∈ Icc 1 K ∧ r ∈ Icc 1 (K^2) ∧ l ∈ Icc 1 (K^2)

noncomputable def mask (η : ℝ) (p h r l : ℕ) (x : ℝ) : ℝ :=
  ∑ z ∈ levels (depth p), if kept η p (level z) h r l then share z x else 0

theorem mask_range (η : ℝ) (p h r l : ℕ) (x : ℝ) :
    0 ≤ mask η p h r l x ∧ mask η p h r l x ≤ 1 := by
  constructor
  · refine sum_nonneg fun z _ => ?_
    split
    · exact share_nn z x
    · exact le_rfl
  · refine le_trans ?_ (share_total_le (depth p) x)
    refine sum_le_sum fun z _ => ?_
    split
    · exact le_rfl
    · exact share_nn z x

theorem mask_eq {η x : ℝ} {p h r l : ℕ} (xl : 9 ≤ x) (xh : x ≤ 8*p)
    (full : ∀ z ∈ levels (depth p), share z x ≠ 0 → kept η p (level z) h r l) :
    mask η p h r l x = 1 := by
  refine Eq.trans ?_ (share_total_eq xl xh)
  refine sum_congr rfl fun z hz => ?_
  split
  · rfl
  next a => exact (not_ne_iff.mp (fun hn => a (full z hz hn))).symm

end YoungWu.Angle.RA

open Real Finset
open scoped Classical

namespace YoungWu.Angle.RA

variable {η s t u T₀ T₁ : ℝ} {p h r l K : ℕ}

theorem inner_logs (pp : 0 < p) (big : 500 ≤ log p) (eta : η ≤ 1/100)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ)) (tp : 0 < T₁)
    (rp : 0 < r) (up : 0 < u)
    (a : (r:ℝ) ≤ u*exp (-(s+t)/2))
    (b : T₀*exp ((s-t)/2) < u) (c : u ≤ T₁*exp ((s-t)/2))
    (small : 8 + |s| + |t| ≤ η * log p) :
    log p / 3 ≤ log u ∧ log u + 3 ≤ (3/7+η)*log p ∧ log r ≤ 2*log u := by
  have t₀ : 0 < T₀ := lt_of_lt_of_le (by positivity) low
  have l₀ := log_le_log (by positivity) low
  have l₁ := log_le_log tp high
  have ar := log_le_log (by positivity) a
  have br := log_lt_log (by positivity) b
  have cr := log_le_log up c
  rw [log_rpow (by positivity)] at l₀ l₁
  simp (disch := positivity) only [log_mul, log_exp] at ar br cr
  have e := mul_le_mul_of_nonneg_right eta (by linarith : 0 ≤ log p)
  have S := le_abs_self s
  have S' := neg_le_abs s
  have V := le_abs_self t
  have V' := neg_le_abs t
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem inner_ray (pp : 0 < p) (big : 500 ≤ log p) (eta : η ≤ 1/100) (up : 0 < u)
    (lo : log p / 3 ≤ log u) (hi : log u + 3 ≤ (3/7+η)*log p) :
    9 ≤ 4*π*u ∧ 4*π*u ≤ 8*p := by
  have e := mul_le_mul_of_nonneg_right eta (by linarith : 0 ≤ log p)
  have ul : 1 ≤ u := (log_le_log_iff (by norm_num) up).mp (by rw [log_one]; linarith)
  have uh : 2*u ≤ p := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) up.ne']
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  constructor
  · nlinarith only [pi_gt_three,ul]
  · nlinarith only [pi_lt_four,up,uh]

theorem inner_level (pp : 0 < p) (big : 500 ≤ log p) (eta : η ≤ 1/100)
    (kp : 0 < K) (up : 0 < u)
    (lo : log p / 3 ≤ log u) (hi : log u + 3 ≤ (3/7+η)*log p)
    (ul : u ≤ K) (uh : (K:ℝ) ≤ 4*u) :
    usable η p K := by
  have e := mul_le_mul_of_nonneg_right eta (by linarith : 0 ≤ log p)
  have a := log_le_log up ul
  have b := log_le_log (by positivity) uh
  rw [log_mul (by norm_num) up.ne'] at b
  have k : log K ≤ (3/7+η)*log p := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  refine ⟨?_,?_,?_⟩
  · have g : 6 ≤ (K:ℝ) := by
      apply (log_le_log_iff (by norm_num) (by positivity)).mp
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)]
    exact_mod_cast g
  · have g : (8*(K:ℝ))^2 < p := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_pow, log_mul (by norm_num) (by positivity)]
      norm_num
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)]
    exact_mod_cast g
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow (by positivity)]
    exact k

theorem inner_axes (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (kp : 0 < K) (up : 0 < u)
    (rlog : log r ≤ 2*log u) (w : (h:ℝ)^2*l ≤ 2*u^2) (uk : 12*u ≤ 7*K) :
    h ∈ Icc 1 K ∧ r ∈ Icc 1 (K^2) ∧ l ∈ Icc 1 (K^2) := by
  have bound : (h:ℝ)^2*l ≤ (K:ℝ)^2 := by
    have z := pow_le_pow_left₀ (by positivity) uk 2
    nlinarith only [w,z,sq_nonneg u]
  have hh : (h:ℝ)^2 ≤ (K:ℝ)^2 := le_trans
    (le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast lp : 1 ≤ (l:ℝ))) bound
  have a : (h:ℝ) ≤ K := le_of_sq_le_sq hh (by positivity)
  have b : (r:ℝ) ≤ (K:ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num
    exact rlog.trans (mul_le_mul_of_nonneg_left
      (log_le_log up (by linarith : u ≤ K)) (by norm_num))
  have c : (l:ℝ) ≤ (K:ℝ)^2 := le_trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀
      (by exact_mod_cast hp : 1 ≤ (h:ℝ)))) bound
  exact ⟨mem_Icc.mpr ⟨hp, by exact_mod_cast a⟩,mem_Icc.mpr ⟨rp, by exact_mod_cast b⟩,
    mem_Icc.mpr ⟨lp, by exact_mod_cast c⟩⟩

theorem inner_mask (pp : 0 < p) (big : 500 ≤ log p) (eta : η ≤ 1/100)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ)) (tp : 0 < T₁)
    (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (up : 0 < u)
    (w : (h:ℝ)^2*l ≤ 2*u^2) (a : (r:ℝ) ≤ u*exp (-(s+t)/2))
    (b : T₀*exp ((s-t)/2) < u) (c : u ≤ T₁*exp ((s-t)/2))
    (small : 8 + |s| + |t| ≤ η * log p) :
    mask η p h r l (4*π*u) = 1 := by
  obtain ⟨lo,hi,rlog⟩ := inner_logs pp big eta low high tp rp up a b c small
  obtain ⟨xl,xh⟩ := inner_ray pp big eta up lo hi
  apply mask_eq xl xh
  intro z hz nz
  have kp := level_pos hz
  have g : ¬ (4*π*u/level z < 4 ∨ 7 < 4*π*u/level z) :=
    fun h => nz (pane_out z.2 h)
  push Not at g
  have gl := (le_div_iff₀ (by positivity)).mp g.1
  have gh := (div_le_iff₀ (by positivity)).mp g.2
  have ul : 12*u ≤ 7*level z := by nlinarith only [gh,up,pi_gt_three]
  have uh : (level z:ℝ) ≤ 4*u := by nlinarith only [gl,up,pi_lt_four]
  exact ⟨inner_level pp big eta kp up lo hi (by linarith) uh,
    inner_axes hp rp lp kp up rlog w ul⟩

end YoungWu.Angle.RA
end

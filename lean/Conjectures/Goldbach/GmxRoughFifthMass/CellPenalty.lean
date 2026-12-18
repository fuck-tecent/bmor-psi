import Conjectures.Goldbach.GmxRoughFifthMass.TruncatedDual
import Conjectures.Goldbach.GmxRoughFifthMass.RoundedDistribution
import Conjectures.Goldbach.GmxRoughFifthMass.ExpEnclosure

/-!
For a dual variable with x = -log a, pair the left G value on each mesh
interval with the exponential penalty at its right endpoint. A separate
test at the first interval pays for all smaller x. The last field has a
zero penalty and certifies the cap. Each proposed lower bound H is tested
by a single mask after aligned addition of the two arrays.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Real Products Atoms Rows Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

def growth (f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, e => (e <<< (160*n)) + (forceNat (min (2^70) (e*f/Q)) fun t => growth f n t)

def pen (d N : ℕ) := growth (expPos (2*d)).lo N rate

def top := 2^159
def low (u : ℕ) := u % 2^160

def window (L b d : ℕ) := (L-2*b)/(4*d)
def bump (R : ℕ) := Q + R + R*R/(2*Q)
def denom (L : ℕ) := up (31*(21*L+160*Q)) 400
def amplitude (L v R : ℕ) := min Q (v*bump R / denom L)

def passes (d N E O L v b g H : ℕ) : Bool :=
  forceNat (window L b d) fun k =>
  forceNat (L/2-b-2*k*d) fun R =>
  forceNat (amplitude L v R) fun A =>
    let y := ((g >>> (160*(k-N))) <<< 40) + A*E + O*(top-H*rate)
    let t := O*top
    decide (0 < H ∧ H ≤ Q ∧ 2*b ≤ L ∧ N ≤ k ∧ H*rate ≤ A*low E) && (y &&& t == t)

variable {n i d k g L N E A H f e v b q : ℕ}

private lemma rate_pos : 0 < rate := by decide

private lemma growth_bound (f n : ℕ) (he : e ≤ 2^70) (i : ℕ) :
    word (growth f n e) i ≤ 2^70 ∧ (n ≤ i → word (growth f n e) i = 0) := by
  induction n generalizing e i with
  | zero => simp [growth]
  | succ n ih =>
    let r := min (2^70) (e*f/Q)
    have hr : r ≤ 2^70 := min_le_left _ _
    have hc (j : ℕ) :
        word (e <<< (160*n)) j = if j = n then e else 0 := by
      rw [word_left, word_small (he.trans_lt (by decide))]
      split_ifs <;> first | rfl | omega
    rw [growth, forceNat_eq]
    change word ((e <<< (160*n)) + growth f n r) i ≤ _ ∧ _
    have heq : word ((e <<< (160*n)) + growth f n r) i =
        (if i = n then e else 0) + word (growth f n r) i := by
      rw [word_add, hc]
      intro j _
      rw [hc]
      have := (ih hr j).1
      split <;> omega
    rw [heq]
    have hi := ih hr i
    split <;> omega

private lemma growth_word (f n : ℕ) (he : e ≤ 2^70) (i : ℕ) :
    word (growth f (n+1) e) i = (if i = n then e else 0) +
      word (growth f n (min (2^70) (e*f/Q))) i := by
  have hc (j : ℕ) : word (e <<< (160*n)) j = if j = n then e else 0 := by
    rw [word_left, word_small (he.trans_lt (by decide))]
    split_ifs <;> first | rfl | omega
  rw [growth, forceNat_eq, word_add, hc]
  intro j _
  rw [hc]
  have := (growth_bound f n (e := min (2^70) (e*f/Q)) (min_le_left _ _) j).1
  split <;> omega

private lemma growth_spec (hf : val f ≤ exp (2*val d)) (he : e ≤ 2^70)
    (hi : i < n) :
    (word (growth f n e) i : ℝ) ≤ e * exp (2*val ((n-1-i)*d)) := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    rw [growth_word f n he, Nat.add_sub_cancel]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i
      rw [ite_eq_left rfl, (growth_bound _ _ (min_le_left _ _) _).2 le_rfl]
      simp
    · rw [ite_eq_right h.ne, zero_add]
      refine (ih (min_le_left _ _) h).trans ?_
      have hs : ((min (2^70) (e*f/Q) : ℕ) : ℝ) ≤ e * exp (2*val d) := by
        refine (Nat.cast_le.mpr (min_le_right _ _)).trans ((cast_div_le _ Q_pos).trans ?_)
        rw [Nat.cast_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)
      apply le_trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
      rw [mul_assoc, ← exp_add, show n-i = n-1-i+1 by omega, Nat.succ_mul, val_add]
      exact le_of_eq (by congr 2; ring)

theorem pen_spec (d N i : ℕ) :
    word (pen d N) i ≤ 2^70 ∧ (N ≤ i → word (pen d N) i = 0) ∧
    (i < N → (word (pen d N) i : ℝ) ≤ rate * exp (2*val ((N-1-i)*d))) := by
  have hr : rate ≤ 2^70 := by decide
  have h := growth_bound (expPos (2*d)).lo N hr i
  refine ⟨h.1, h.2, growth_spec ?_ hr⟩
  simpa only [val_mul_left, Nat.cast_ofNat] using (expPos_enclosed (2*d)).1

private lemma mask_fields (hg : Fits g) (hE : ∀ i, word E i ≤ 2^70) (hA : A ≤ Q)
    (hH : H ≤ Q) (k : ℕ)
    (hm : ((g >>> (160*k)) <<< 40) + A*E + ones (N+1)*(top-H*rate) &&&
      (ones (N+1)*top) = ones (N+1)*top) (hi : i ≤ N) :
    H*rate ≤ word g (k+i)*rate + A*word E i := by
  have ht : H*rate ≤ top :=
    (Nat.mul_le_mul_right _ hH).trans (by decide)
  have htop : top < 2^160 := by decide
  have hq : top-H*rate < 2^160 := (Nat.sub_le _ _).trans_lt htop
  have hb (j : ℕ) : rate*word g (k+j) + A*word E j < top :=
    (Nat.add_le_add (Nat.mul_le_mul_left _ (hg _))
      (Nat.mul_le_mul hA (hE j))).trans_lt (by decide)
  rw [Nat.shiftLeft_eq, Nat.mul_comm _ (2^40)] at hm
  have hs (j : ℕ) : word (rate*(g >>> (160*k)) + A*E) j =
      rate * word g (k+j) + A*word E j := by
    rw [word_linear, word_right]
    intro l _
    rw [word_right]
    exact (hb l).trans htop
  have hsum (j : ℕ) :
      word (rate*(g >>> (160*k)) + A*E) j + word (ones (N+1)*(top-H*rate)) j < 2^160 := by
    rw [hs, word_replicate _ _ hq]
    have := hb j
    unfold top at *
    split <;> omega
  have hw := congrArg (fun z => word z i) hm
  change word ((rate*(g >>> (160*k)) + A*E + ones (N+1)*(top-H*rate)) &&&
    (ones (N+1)*top)) i = word (ones (N+1)*top) i at hw
  rw [word_and, word_replicate _ _ htop, ite_eq_left (Nat.lt_succ_of_le hi),
    word_add _ _ _ (fun j _ => hsum j), hs, word_replicate _ _ hq,
    ite_eq_left (Nat.lt_succ_of_le hi)] at hw
  have : top ≤ rate * word g (k+i) + A*word E i + (top-H*rate) := by
    exact hw.ge.trans Nat.and_le_left
  rw [Nat.mul_comm (word g (k+i)) rate]
  omega

noncomputable def budget (L : ℝ) := 21/40 * L + 4

lemma budget_pos (L : ℕ) : 0 < budget (val L) := by
  have := val_nonneg L
  unfold budget
  positivity

lemma window_bound (d : ℕ) (h : 2*b ≤ L) :
    4*(window L b d*d) + 2*b ≤ L := by
  have hh := Nat.div_mul_le_self (L-2*b) (4*d)
  rw [show (L-2*b)/(4*d)*(4*d) = 4*(window L b d*d) by unfold window; ring] at hh
  omega

theorem window_spec (d : ℕ) (h : 2*b ≤ L) :
    val (window L b d*d) ≤ val L/4 - val b/2 := by
  have hh := val_le_val.mpr (window_bound d h)
  rw [val_add, val_mul_left, val_mul_left 2] at hh
  push_cast at hh
  linarith

lemma denom_spec (L : ℕ) : 31/10 * budget (val L) ≤ val (denom L) := by
  apply le_trans _ (scaled_arithmetic _ (by decide : 0 < 400)).2
  rw [val_mul_left, val_add, val_mul_left, val_mul_Q]
  unfold budget
  push_cast
  linarith

lemma bump_spec (R : ℕ) : val (bump R) ≤ exp (val R) := by
  have ht := Real.sum_le_exp_of_nonneg (val_nonneg R) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  rw [bump, val_add, val_add, val_Q]
  have he : val (R*R/(2*Q)) ≤ val R * val R / 2 := by
    rw [Nat.mul_comm 2 Q, ← Nat.div_div_eq_div_mul]
    have hh := (scaled_arithmetic (R*R/Q) (by decide : 0 < 2)).1
    rw [Nat.cast_ofNat] at hh
    exact hh.trans (div_le_div_of_nonneg_right (mul_lower _ _) (by norm_num))
  linarith

lemma amplitude_spec (L v R : ℕ) :
    val (amplitude L v R) ≤ val v * exp (val R) / (31/10 * budget (val L)) := by
  have hb := budget_pos L
  have hd : 0 < denom L := val_lt_val.mp (by
    rw [val_zero]
    exact lt_of_lt_of_le (by positivity) (denom_spec L))
  refine (val_le_val.mpr (min_le_right _ _)).trans ((scale_lower _ _ hd).trans ?_)
  rw [← div_val, ← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (val_nonneg _) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (bump_spec _) (val_nonneg _)) (by positivity) (denom_spec L)

/-- The penalty at a right endpoint is valid throughout the interval. -/
private lemma interval_penalty (hwin : 4*(k*d) + 2*b ≤ L)
    (hi : i < N) (hn : N ≤ k)
    {x : ℝ} (hx : x ≤ val ((k-N+i+1)*d)) :
    val (amplitude L v (L/2-b-2*k*d)) * ((word (pen d N) i : ℝ) / rate) ≤
      val v * exp (val L/2 - val b - 2*x) / (31/10 * budget (val L)) := by
  have hr : 0 < (rate : ℝ) := Nat.cast_pos.mpr rate_pos
  have he : (word (pen d N) i : ℝ) / rate ≤ exp (2*val ((N-1-i)*d)) :=
    (div_le_iff₀' hr).mpr ((pen_spec d N i).2.2 hi)
  have hb := budget_pos L
  refine (mul_le_mul (amplitude_spec _ _ _) he (by positivity)
    (div_nonneg (mul_nonneg (val_nonneg _) (exp_pos _).le) (by positivity))).trans ?_
  rw [div_mul_eq_mul_div, mul_assoc, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
  apply exp_le_exp.mpr
  have hhalf := (scaled_arithmetic L (by decide : 0 < 2)).1
  rw [Nat.cast_ofNat] at hhalf
  have hk : val ((k-N+i+1)*d) + val ((N-1-i)*d) = val (k*d) := by
    rw [← val_add, ← Nat.add_mul, show k-N+i+1+(N-1-i)=k by omega]
  rw [Nat.mul_assoc 2 k d, val_sub (by omega : 2*(k*d) ≤ L/2-b),
    val_sub (by omega : b ≤ L/2), val_mul_left 2, Nat.cast_ofNat]
  linarith

private lemma penalty_cast {u e : ℕ} (h : H*rate ≤ u*rate + A*e) :
    val H ≤ val u + val A * ((e : ℝ) / rate) := by
  have hr : 0 < (rate : ℝ) := Nat.cast_pos.mpr rate_pos
  have hh := val_le_val.mpr h
  rw [val_add, val_mul, val_mul, val_mul] at hh
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hr]
  linarith

theorem penalty_minimum (hN : 0 < N) (hg : Under d g q)
    (hp : passes d N (pen d N) (ones (N+1)) L v b g H = true) :
    0 < H ∧ val (window L b d*d) ≤ val L/4 - val b/2 ∧
    val H ≤ G q (val (window L b d*d)) ∧
    ∀ x : ℝ, x ≤ val (window L b d*d) →
      val H ≤ G q x + val v * exp (val L/2 - val b - 2*x) / (31/10 * budget (val L)) := by
  let k := window L b d
  let A := amplitude L v (L/2-b-2*k*d)
  rw [passes, forceNat_eq, forceNat_eq, forceNat_eq] at hp
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hp
  obtain ⟨⟨hpos, hH, hb, hNk, hfirst⟩, hmask⟩ := hp
  have hf (i : ℕ) (hi : i ≤ N) :
      H*rate ≤ word g (k-N+i)*rate + A*word (pen d N) i :=
    mask_fields hg.fits (fun j => (pen_spec d N j).1) (min_le_left _ _) hH (k-N) hmask hi
  refine ⟨hpos, window_spec d hb, ?_, ?_⟩
  · have hh := hf N le_rfl
    rw [(pen_spec d N N).2.1 le_rfl, mul_zero, add_zero, Nat.sub_add_cancel hNk] at hh
    exact (val_le_val.mpr (Nat.le_of_mul_le_mul_right hh rate_pos)).trans (hg _)
  · intro x hx
    have he (j : ℕ) (hj : j ≤ N) (hxj : x ≤ val ((k-N+j)*d)) :
        val H ≤ G q x + val v * exp (val L/2 - val b - 2*x) / (31/10 * budget (val L)) := by
      induction j with
      | zero =>
        have hx' : x ≤ val ((k-N+0+1)*d) :=
          hxj.trans (val_le_val.mpr (Nat.mul_le_mul_right _ (Nat.le_succ _)))
        have hc : H*rate ≤ 0*rate + A*word (pen d N) 0 := by
          rw [zero_mul, zero_add, word_first]
          exact hfirst
        refine (penalty_cast hc).trans (add_le_add ?_
          (interval_penalty (window_bound d hb) hN hNk hx'))
        rw [val_zero]
        exact G_nonneg _ _
      | succ j ih =>
        rcases le_total x (val ((k-N+j)*d)) with hl|hl
        · exact ih (by omega) hl
        rw [← Nat.add_assoc] at hxj
        exact (penalty_cast (hf j (by omega))).trans (add_le_add
          ((hg _).trans (G_mono _ hl)) (interval_penalty (window_bound d hb) hj hNk hxj))
    exact he N le_rfl (by rwa [Nat.sub_add_cancel hNk])

theorem passes_dual (hN : 0 < N) (hq : 3 ≤ q) (hg : Under d g q)
    (hb : log (q : ℝ) ≤ val b) (hv : val v ≤ V q)
    (hp : passes d N (pen d N) (ones (N+1)) L v b g H = true) :
    0 < H ∧ val (window L b d*d) ≤ val L/4 - log (q : ℝ)/2 ∧
    ∀ a : ℝ, 0 ≤ a → val H ≤ V q *
      dual (truncated q (val (window L b d*d))) c
        (Tail.principal (val L) * budget (val L) * ((q : ℝ)-1)) a := by
  obtain ⟨hh,hk,hcap,hx⟩ := penalty_minimum hN hg hp
  have hB := budget_pos L
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < (q:ℝ)-1 := by linarith
  refine ⟨hh, by linarith, ?_⟩
  rw [← survival_eq]
  apply dual_from_G (by unfold Tail.principal; positivity) hcap
  intro x h
  exact (hx _ h).trans (add_le_add le_rfl (scaled_penalty x hq hb hB hv))

end Conjectures.Goldbach.GmxRoughFifthMass.Medium

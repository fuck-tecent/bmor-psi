import Mathlib
import Conjectures.Goldbach.LiuSmoothBbridge
import Conjectures.Goldbach.LiuSmoothCvariance

-- The odd projection subtracts the reflected correlation from the full
-- variance plus the principal term. Use the variance estimates from
-- LiuSmoothCvariance and extend LiuSmoothBbridge to real scales.

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

def rv (W : ℝ → ℂ) (X : ℝ) (h : ℕ) :=
  ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
def pairs (W : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  ∑' k : ℕ, if k = 0 then (0:ℂ) else rv W X (k*n)

def conv (K : ℕ) (a : ℕ → ℂ) (h : ℕ) :=
  ∑ m ∈ seg K, if m ≤ h then a m * star (a (h-m)) else 0
def anti (n K : ℕ) (a : ℕ → ℂ) :=
  ∑ m ∈ seg K, ∑ j ∈ seg K, if n ∣ m+j then a m * star (a j) else 0

lemma wt_zero (W : ℝ → ℂ) (X : ℝ) : wt W X 0 = 0 := by simp [wt, V]

lemma rv_eq {W : ℝ → ℂ} {X : ℝ} {K : ℕ} (hs : ∀ m, K < m → wt W X m = 0) (h : ℕ) :
    rv W X h = conv K (wt W X) h := by
  let f (m : ℕ) := wt W X m * star (wt W X (h-m))
  have hf : rv W X h = ∑ m ∈ Finset.Icc 1 (h-1), f m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [f, wt, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hf, conv, ← Finset.sum_filter]
  apply Finset.sum_congr_of_eq_on_inter
  · intro i hi hj
    obtain ⟨hu, hv⟩ := Finset.mem_Icc.mp hi
    simp only [Finset.mem_filter, mem_seg] at hj
    have hk : K < i := by omega
    simp [f, hs i hk]
  · intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_Icc] at hj
    rcases (show i = 0 ∨ i = h by omega) with rfl | rfl <;> simp [wt_zero]

  · intro i _ _; rfl

lemma conv_zero {K : ℕ} {a : ℕ → ℂ} (hz : a 0 = 0) : conv K a 0 = 0 := by
  simp [conv, hz]

lemma conv_tail {K : ℕ} {a : ℕ → ℂ} (hs : ∀ m, K < m → a m = 0)
    {h : ℕ} (hh : 2*K < h) : conv K a h = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  have := mem_seg.mp hm
  simp [hs (h-m) (by omega)]

lemma conv_sum {n K : ℕ} {a : ℕ → ℂ} (hn : 0 < n) (hs : ∀ m, K < m → a m = 0) :
    (∑ k ∈ seg (2*K/n), conv K a (k*n)) = anti n K a := by
  unfold conv anti
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := mem_seg.mp hm
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  rw [← Finset.sum_filter_of_ne (p := fun k => k*n-m ≤ K) (by
    intro k _ hk
    by_contra h
    exact hk (by simp [hs _ (not_le.mp h)]))]
  refine Finset.sum_bij (fun k _ => k*n-m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Finset.mem_filter.mpr ⟨mem_seg.mpr hk.2, by rw [Nat.add_sub_of_le hk.1.2]; exact dvd_mul_left _ _⟩
  · intro k hk l hl he
    simp only [Finset.mem_filter] at hk hl
    exact Nat.eq_of_mul_eq_mul_right hn (by omega)
  · intro j hj
    obtain ⟨hj', d⟩ := Finset.mem_filter.mp hj
    have hjK := mem_seg.mp hj'
    obtain ⟨k, hk⟩ := d
    rw [mul_comm] at hk
    simp only [Finset.mem_filter, mem_seg, Nat.le_div_iff_mul_le hn]
    exact ⟨k, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

lemma pairs_eq {W : ℝ → ℂ} {X : ℝ} {K n : ℕ} (hn : 0 < n)
    (hs : ∀ m, K < m → wt W X m = 0) :
    pairs W X n = anti n K (wt W X) := by
  unfold pairs
  have h (k : ℕ) : (if k = 0 then (0:ℂ) else rv W X (k*n)) = conv K (wt W X) (k*n) := by
    split
    · subst k; rw [zero_mul, conv_zero (wt_zero W X)]
    · exact rv_eq hs _
  simp_rw [h]
  rw [tsum_eq_sum (s := seg (2*K/n)), conv_sum hn hs]
  intro k hk
  exact conv_tail hs (lt_of_not_ge (fun e => hk (mem_seg.mpr ((Nat.le_div_iff_mul_le hn).mpr e))))

lemma cast_neg_iff (m j n : ℕ) : (j:ZMod n) = -(m:ZMod n) ↔ n ∣ m+j := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, eq_neg_iff_add_eq_zero]

lemma coprime_neg {m j n : ℕ} (e : n ∣ m+j) : j.Coprime n ↔ m.Coprime n := by
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, (cast_neg_iff m j n).mpr e]
  exact ⟨fun h => by simpa only [neg_neg] using h.neg, fun h => h.neg⟩

lemma conv_loss {W : ℝ → ℂ} {A B X : ℝ} {n : ℕ} (r : Bounds W A B) (hx : 1 ≤ X)
    (hn : 0 < n) (hy : (n:ℝ) ≤ B*X) (k : ℕ) :
    ‖conv ⌊B*X⌋₊ (clean n (wt W X)) (k*n) - conv ⌊B*X⌋₊ (wt W X) (k*n)‖ ≤
      3 * Real.sqrt (B*X) * L (B*X) * (L (B*X) * A^2) := by
  have ha := r.ha
  have h1 := one_le_mul_of_one_le_of_one_le r.hb hx
  have hl := lone h1
  unfold conv
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bad_le hn hy) (by positivity : 0 ≤ L (B*X) * A^2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have hp := mul_nonneg (bad_nn n m) (show 0 ≤ L (B*X) * A^2 by positivity)
  by_cases ht : m ≤ k*n
  · have hd : n ∣ m + (k*n-m) := by rw [Nat.add_sub_of_le ht]; exact dvd_mul_left _ _
    simp only [ite_eq_left ht, clean, coprime_neg hd]
    by_cases hm : m.Coprime n
    · simpa only [ite_eq_left hm, sub_self, norm_zero] using hp
    rw [ite_eq_right hm, zero_mul, zero_sub, norm_neg, norm_mul, norm_star,
      bad, ite_eq_right (fun h => hm h.2)]
    have hj : ‖wt W X (k*n-m)‖ ≤ L (B*X) * A := by
      rcases le_or_gt (k*n-m) ⌊B*X⌋₊ with h | h
      · exact (wt_le r.hW _ _).trans (mul_le_mul_of_nonneg_right (v_le h1 (mem_seg.mpr h))
          (zero_le_one.trans ha))
      rw [r.cut hx _ h, norm_zero]; positivity
    exact (mul_le_mul (wt_le r.hW _ _) hj (norm_nonneg _) (mul_nonneg (vpos _) (by positivity))).trans_eq (by ring)
  · simpa only [ite_eq_right ht, sub_self, norm_zero] using hp

lemma anti_loss {W : ℝ → ℂ} {A B X : ℝ} {n : ℕ} (r : Bounds W A B) (hx : 1 ≤ X)
    (hn : 0 < n) (hy : (n:ℝ) ≤ B*X) :
    ‖anti n ⌊B*X⌋₊ (clean n (wt W X)) - pairs W X n‖ ≤
      (B*X/n) * (9*A^2 * Real.sqrt (B*X) * L (B*X)^2) := by
  have hb := r.hb
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have h1 : 1 ≤ B*X/n := (one_le_div (by positivity : (0:ℝ) < n)).mpr hy
  have hs : ∀ m, ⌊B*X⌋₊ < m → clean n (wt W X) m = 0 := by
    intro m hm; simp [clean, r.cut hx m hm]
  have card : ((seg (2*⌊B*X⌋₊/n)).card : ℝ) ≤ 3*(B*X/n) := by
    simp only [seg, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    have he := (Nat.cast_div_le (m := 2*⌊B*X⌋₊) (n := n) (α := ℝ))
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at he
    linarith [div_le_div_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ B*X))
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [pairs_eq hn (r.cut hx), ← conv_sum hn hs, ← conv_sum hn (r.cut hx), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => conv_loss r hx hn hy k).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right card (by positivity :
    0 ≤ 3 * Real.sqrt (B*X) * L (B*X) * (L (B*X) * A^2))).trans_eq (by ring)

end LiuExplicit
end
end

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds ortho)

variable {n : ℕ} [NeZero n]

theorem minus_ortho (n : ℕ) [NeZero n] (m j : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, χ (-1:ZMod n) *
      (a m*χ (m:ZMod n)) * star (a j*χ (j:ZMod n))) =
      (n.totient:ℂ) * (if n ∣ m+j then clean n a m * star (clean n a j) else 0) := by
  have he (χ : DirichletCharacter ℂ n) :
      χ (-1:ZMod n)*(a m*χ (m:ZMod n))*star (a j*χ (j:ZMod n)) =
      χ (-(m:ZMod n)) * (starRingEnd ℂ) (χ (j:ZMod n)) * (a m * star (a j)) := by
    rw [show χ (-(m:ZMod n)) = χ (-1)*χ (m:ZMod n) by rw [← map_mul, neg_one_mul],
      star_mul, Complex.star_def]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ortho]
  simp only [cast_neg_iff, ZMod.isUnit_iff_coprime]
  by_cases h : n ∣ m+j
  · simp only [clean, coprime_neg h, h, and_true, ↓reduceIte]
    split <;> simp
  · simp [h]

lemma weighted (n : ℕ) [NeZero n] (K : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, χ (-1:ZMod n) * ((‖tr n K a χ‖^2:ℝ):ℂ)) =
      (n.totient:ℂ) * anti n K (clean n a) := by
  have he (χ : DirichletCharacter ℂ n) : χ (-1:ZMod n) * ((‖tr n K a χ‖^2:ℝ):ℂ) =
      ∑ m ∈ seg K, ∑ j ∈ seg K, χ (-1:ZMod n) * (a m*χ (m:ZMod n)) * star (a j*χ (j:ZMod n)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← mul_assoc]
    simp only [tr, Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp_rw [he]
  unfold anti
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => minus_ortho n m j a

lemma odd_id (n : ℕ) [NeZero n] (K : ℕ) (a : ℕ → ℂ) :
    (avg n (tr n K a):ℂ) = (var n K a:ℂ) +
      ((‖∑ m ∈ seg K, clean n a m‖^2 / n.totient : ℝ):ℂ) - anti n K (clean n a) := by
  have hφ : (n.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have h1 : tr n K a 1 = ∑ m ∈ seg K, clean n a m := by
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : m.Coprime n
    · simp [clean, h, MulChar.one_apply ((ZMod.isUnit_iff_coprime m n).mpr h)]
    · have h0 := (1 : DirichletCharacter ℂ n).map_nonunit (mt (ZMod.isUnit_iff_coprime m n).mp h)
      simp [clean, h, h0]
  have hi (χ : DirichletCharacter ℂ n) :
      (2:ℂ)*(if χ (-1:ZMod n) = -1 then ((‖tr n K a χ‖^2:ℝ):ℂ) else 0) =
      (if χ = 1 then 0 else ((‖tr n K a χ‖^2:ℝ):ℂ)) +
      (if χ = 1 then ((‖tr n K a 1‖^2:ℝ):ℂ) else 0) -
      χ (-1:ZMod n) * ((‖tr n K a χ‖^2:ℝ):ℂ) := by
    by_cases e : χ = 1
    · subst χ; rw [show (1:DirichletCharacter ℂ n) (-1:ZMod n) = 1 from DirichletCharacter.even_one]
      norm_num
    rw [ite_eq_right e, ite_eq_right e]
    rcases χ.even_or_odd with h|h
    · rw [show χ (-1:ZMod n) = 1 from h]; norm_num
    · rw [show χ (-1:ZMod n) = -1 from h, ite_eq_left rfl]; ring
  unfold avg odds var
  rw [Finset.sum_filter, ← h1]
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_congr rfl (fun χ _ => hi χ),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, weighted, Finset.sum_ite_eq' _ 1,
    ite_eq_left (Finset.mem_univ _)]
  simp only [Complex.ofReal_pow]
  field_simp

end LiuExplicit
end
end

section
-- Real scale version of LiuSmoothBbridge.lean, sections on the explicit
-- formula and real/imaginary splitting. Adapted from the community proof
-- on main at 6f08df519, now without the upper support restriction.
namespace LiuScale
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open Conjectures.Goldbach.LiuSmoothBbridge_aux (emb mass RH supported)
open scoped ContDiff
noncomputable section

abbrev Nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ℝ → E) :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Set.Ioi 0
def lw (w : ℝ → ℝ) (X t : ℝ) := w (Real.exp t / X)
def r (X : ℝ) := Real.sqrt X
def ph (X t : ℝ) := cexp (((t*Real.log X:ℝ):ℂ)*I)
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def P (W : ℝ → ℂ) (X : ℝ) := ∑' m : ℕ, χ (m : ZMod q) * LiuVariance.wt W X m
def zt (W : ℝ → ℂ) (X : ℝ) (t : ℝ) :=
  dirichletCriticalZeroTerm χ (mellin W) (line t) * ph X t
def Z (W : ℝ → ℂ) (X : ℝ) := ∑' t, zt χ W X t

variable {w : ℝ → ℝ} {X : ℝ}

lemma log_comp (hw : Nice w) : HasCompactSupport (fun t => w (Real.exp t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hw.2.1.isCompact.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      show x ≠ 0 from (show 0 < x from hw.2.2 hx).ne')) ?_
  intro t ht
  exact ⟨Real.exp t,subset_tsupport w ht,Real.log_exp t⟩

lemma lw_shift (w : ℝ → ℝ) (hn : 0 < (X:ℝ)) (t : ℝ) :
    lw w X (t + Real.log X) = w (Real.exp t) := by
  rw [lw, Real.exp_add, Real.exp_log hn, mul_div_cancel_right₀ _ hn.ne']


omit [NeZero q] in
lemma finite_eq (w : ℝ → ℝ) (X : ℝ) :
    mangoldtSum χ (lw w X) = P χ (emb w) X := by
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · simp [hm, LiuVariance.wt, LiuVariance.V]
  rw [lw, Real.exp_log (by positivity), LiuVariance.wt, emb, mul_assoc]

lemma lap (w : ℝ → ℝ) (hn : 0 < (X:ℝ)) (z : ℂ) :
    laplaceTransform (lw w X) z = cexp (z*(Real.log X:ℂ))*mellin (emb w) z := by
  rw [laplaceTransform, ← integral_add_right_eq_self (fun t : ℝ => (lw w X t:ℂ)*cexp (z*t))
    (Real.log X), mellin, ← integral_comp_exp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have ht : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [lw_shift w hn, emb, Complex.real_smul, smul_eq_mul, cpow_def_of_ne_zero ht,
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp, ofReal_add]
  rw [ofReal_exp, mul_add, Complex.exp_add, ← mul_assoc (cexp (t:ℂ)),
    ← Complex.exp_add (t:ℂ), show (t:ℂ) + t*(z-1) = z*t by ring]
  ring

lemma lap_one (w : ℝ → ℝ) (hn : 0 < (X:ℝ)) :
    laplaceTransform (lw w X) 1 = (X:ℂ)*mass w := by
  rw [lap w hn,one_mul,← ofReal_exp,Real.exp_log hn,mellin]
  simp [emb,mass,integral_complex_ofReal]

lemma phase (hn : 0 < (X:ℝ)) (t : ℝ) :
    cexp (line t*(Real.log X:ℂ)) = (r X:ℂ)*ph X t := by
  rw [line,ph,add_mul,Complex.exp_add, r,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn,ofReal_exp]
  push_cast
  congr 2 <;> ring

lemma spec (hg : RH) (hp : χ.IsPrimitive) (w : ℝ → ℝ) (hn : 0 < (X:ℝ)) :
    (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (lw w X)) z) =
      (r X:ℂ)*Z χ (emb w) X := by
  rw [← line_inj.tsum_eq (supported χ hg hp _), Z, ← tsum_mul_left]
  apply tsum_congr
  intro t
  have ht : (line t).re ∈ Set.Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  rw [zt,dirichletCriticalZeroTerm,dirichletCriticalZeroTerm,ite_eq_left ht,ite_eq_left ht,
    lap w hn,phase hn]
  ring

lemma explicit_real (hg : RH) (hw : Nice w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → ‖P ψ (emb w) X + (r X:ℂ)*Z ψ (emb w) X -
        (if q = 1 then (X:ℂ)*mass w else 0)‖ ≤ C := by
  classical
  let F := fun t => w (Real.exp t)
  let C := ∫ t, ‖F t‖
  have hc : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨a,ha⟩ := (log_comp hw).isCompact.bddBelow
  obtain ⟨b,hb⟩ := (log_comp hw).isCompact.bddAbove
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log 2-a)),eventually_gt_atTop 0] with X hn hn0
  intro q _ ψ hp
  have hn' : 0 < (X:ℝ) := by positivity
  change Real.log 2-a ≤ Real.log X at hn
  have hsub : tsupport (lw w X) ⊆ Set.Icc (a+Real.log X) (b+Real.log X) := by
    refine isClosed_Icc.closure_subset_iff.mpr ?_
    intro x hx
    have ht : x-Real.log X ∈ tsupport F := by
      refine subset_tsupport F ?_
      change w (Real.exp (x-Real.log X)) ≠ 0
      rw [← lw_shift w hn',sub_add_cancel]
      exact hx
    exact ⟨by linarith [show a ≤ x-Real.log X from ha ht],
      by linarith [show x-Real.log X ≤ b from hb ht]⟩
  have hsm : ContDiff ℝ ∞ (lw w X) := hw.1.comp (Real.contDiff_exp.div_const _)
  have eq := mangoldtSum_eq_full_zero_sums hp hsm hsub (by linarith [Real.log_two_gt_d9])
  rw [finite_eq ψ w X,lap_one w hn',spec ψ hg hp w hn'] at eq
  rw [eq,sub_add_cancel,sub_right_comm,sub_self,zero_sub,norm_neg]
  have hint := hsm.continuous.integrable_of_hasCompactSupport (μ := volume)
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub)
  have hlow : Function.support (lw w X) ⊆ Set.Ici (Real.log 2) :=
    fun x hx => le_trans (by linarith : Real.log 2 ≤ a+Real.log X) (hsub (subset_tsupport _ hx)).1
  have hm : (∫ t, ‖lw w X t‖) = C := by
    rw [← integral_add_right_eq_self (fun t => ‖lw w X t‖) (Real.log X)]
    simp only [lw_shift w hn']
    rfl
  have bd (k : ℕ) : ‖laplaceTransform (lw w X) (dirichletTrivialZero ψ k)‖ ≤ C*(1/2:ℝ)^k := by
    have hre : (dirichletTrivialZero ψ k).re ≤ -(k:ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    refine (norm_laplaceTransform_le_of_re_nonpos hint hlow (dirichletTrivialZero_re_nonpos ψ k)).trans ?_
    rw [hm,show (1/2 : ℝ)^k = Real.exp ((k : ℝ)*(-Real.log 2)) by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hre (Real.log_nonneg (by norm_num))).trans_eq (by ring))) hc
  have hgeo := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_left C
  have hsum := hgeo.of_nonneg_of_le (fun k => norm_nonneg _) bd
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum bd hgeo).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable {W : ℝ → ℂ}

lemma nice_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (h : Nice f) (hg : ContDiff ℝ ∞ g) (hz : ∀ x, f x = 0 → g x = 0) : Nice g := by
  have hs : Function.support g ⊆ Function.support f :=
    fun x hx he => hx (hz x he)
  exact ⟨hg,h.2.1.mono hs,(closure_mono hs).trans h.2.2⟩

lemma emb_nice (h : Nice w) : Nice (emb w) :=
  nice_of h (Complex.ofRealCLM.contDiff.comp h.1) (fun x hx => by simp [emb,hx])

lemma sumzt (h : Nice W) (X : ℝ) : Summable (zt χ W X) := by
  have hs := (summable_mellin χ h.1 h.2.1 (fun x hx => h.2.2 hx)).comp_injective line_inj
  exact Summable.of_norm (hs.congr fun t => by
    simp only [Function.comp_apply,zt,ph,norm_mul,norm_exp_ofReal_mul_I,mul_one])

lemma zsplit (h : Nice W) (X : ℝ) :
    Z χ W X = Z χ (emb (re ∘ W)) X + Z χ (emb (im ∘ W)) X * I := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have aux (w : ℝ → ℝ) (hw : Nice w) (z : ℂ) :
      mellin (emb w) z = laplaceTransform (fun t => w (Real.exp t)) z := by
    have he := emb_nice hw
    rw [split_mellin he.1.continuous he.2.1 (fun _ hx => he.2.2 hx)]
    simp [emb,laplaceTransform]
  unfold Z
  rw [← tsum_mul_right, ← (sumzt χ (emb_nice hr) X).tsum_add ((sumzt χ (emb_nice hi) X).mul_right I)]
  apply tsum_congr
  intro t
  unfold zt dirichletCriticalZeroTerm
  rw [aux _ hr,aux _ hi,split_mellin h.1.continuous h.2.1 (fun _ hx => h.2.2 hx)]
  simp only [Function.comp_apply]
  split_ifs <;> ring


omit [NeZero q] in
lemma summable_P (h : Nice W) {X : ℝ} (hx : 1 ≤ X) :
    Summable (fun m : ℕ => χ (m:ZMod q) * LiuVariance.wt W X m) := by
  obtain ⟨A, B, _, r⟩ := LiuVariance.bounds (W := W) h 1
  exact summable_of_ne_finset_zero (s := LiuVariance.seg ⌊B*X⌋₊)
    fun m hm => by rw [r.cut hx m (lt_of_not_ge (mt LiuVariance.mem_seg.mpr hm)), mul_zero]

omit [NeZero q] in
lemma psplit (h : Nice W) {X : ℝ} (hx : 1 ≤ X) :
    P χ W X = P χ (emb (re ∘ W)) X + P χ (emb (im ∘ W)) X * I := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  unfold P
  rw [← tsum_mul_right, ← (summable_P χ (emb_nice hr) hx).tsum_add ((summable_P χ (emb_nice hi) hx).mul_right I)]
  refine tsum_congr fun m => ?_
  simp only [LiuVariance.wt,LiuVariance.V,emb,Function.comp_apply]
  linear_combination χ (m:ZMod q) * (vonMangoldt m:ℂ) * (re_add_im (W (m/X))).symm

lemma explicit_complex (hg : RH) (h : Nice W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → q ≠ 1 → ‖P ψ W X + (r X:ℂ)*Z ψ W X‖ ≤ C := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  obtain ⟨A,ha,hA⟩ := explicit_real hg hr
  obtain ⟨B,hb,hB⟩ := explicit_real hg hi
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB,eventually_ge_atTop 1] with X hn hm hx
  intro q _ ψ hp hq
  have a := hn q ψ hp
  have b := hm q ψ hp
  rw [ite_eq_right hq,sub_zero] at a b
  rw [psplit ψ h hx,zsplit ψ h,show ∀ a b c d e : ℂ,
    a+b*I+e*(c+d*I) = (a+e*c)+(b+e*d)*I from fun _ _ _ _ _ => by ring]
  exact (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul,norm_I,mul_one];exact b))

lemma term_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (X : ℝ) (t : ℝ) :
    zt ψ W X t =
      if ψ.completedLFunction (line t) = 0 then
        ((analyticOrderAt ψ.completedLFunction (line t)).toNat:ℂ)*mellin W (line t)*ph X t else 0 := by
  have ht : (line t).re ∈ Set.Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  rw [zt,dirichletCriticalZeroTerm,ite_eq_left ht]
  split
  · rw [order ψ ht]
  next hn =>
    have hne : line t ≠ 1 := by intro he;have := ht.2; norm_num [he] at this
    have hn0 : line t ≠ 0 := by intro he;have := ht.1; norm_num [he] at this
    have hc : ψ.LFunction (line t) ≠ 0 := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor _ (.inl hn0)]
      exact div_ne_zero hn (gammaFactor_ne_zero_of_re_pos ψ ht.1)
    have ha := analyticAt_dirichletL_of_regular_parameter (χ := ψ) (z := line t) (.inl hne)
    simp [dirichletOrder,order_eq_zero_of_analytic_nonzero ha hc]

end
end LiuScale
end

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds bad_card sparse_bd ix)
open LiuScale (P Z)
open DirichletCharacter
variable {W : ℝ → ℂ} {A B X : ℝ} {n : ℕ} [NeZero n]

lemma eqP (r : Bounds W A B) (hx : 1 ≤ X) (χ : DirichletCharacter ℂ n) :
    P χ W X = tr n ⌊B*X⌋₊ (wt W X) χ := by
  unfold P tr
  rw [tsum_eq_sum (s := seg ⌊B*X⌋₊)]
  · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  intro m hm; rw [r.cut hx m (lt_of_not_ge (mt mem_seg.mpr hm)), mul_zero]

omit [NeZero n] in
lemma ixP (r : Bounds W A B) (hx : 1 ≤ X) (h : B*X < (n:ℝ)^3)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    P χ W X = ∑ m ∈ ix (n^3), χ (m:ZMod q) * wt W X m := by
  refine tsum_eq_sum fun m hm => ?_
  by_cases h0 : m = 0
  · simp [h0, wt_zero]
  have hh : n^3 ≤ m := le_of_not_gt fun e =>
    hm (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, Nat.le_sub_one_of_lt e⟩)
  have h' : B*X < m := h.trans_le (by exact_mod_cast hh)
  rw [r.cut hx m ((Nat.floor_lt (by have := r.hb; positivity)).mpr h'), mul_zero]

lemma level (r : Bounds W A B) (hx : 1 ≤ X) (h : B*X < (n:ℝ)^3)
    (hy : (n:ℝ) ≤ B*X) (χ : DirichletCharacter ℂ n) :
    ‖P χ W X - P χ.primitiveCharacter W X‖ ≤ 72 * A * L (B*X)^3 := by
  have ha := r.ha
  have hb := r.hb
  have hn := NeZero.pos n
  have h1 := one_le_mul_of_one_le_of_one_le hb hx
  have hl := lone h1
  have hcard : ((Conjectures.Goldbach.LiuSmoothBbridge_aux.bad (n^3)).card:ℝ) ≤
      4*(3*L (B*X))^2 := by
    apply (bad_card (by positivity : 0 < n^3)).trans
    unfold Conjectures.Goldbach.LiuSmoothBbridge_aux.L
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hl' := Real.log_natCast_nonneg n
    have ht : Real.log n ≤ L (B*X) := (Real.log_le_log (by positivity) hy).trans (by unfold L; linarith)
    gcongr
  rw [ixP r hx h, ixP r hx h, ← Finset.sum_sub_distrib]
  refine le_trans (sparse_bd (s := Conjectures.Goldbach.LiuSmoothBbridge_aux.bad (n^3))
    (Finset.filter_subset ..) ?_ ?_) ((mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 2*(L (B*X)*A) by positivity)).trans_eq (by ring))
  · intro m hm e
    by_cases hp : IsPrimePow m
    · have hc : Nat.Coprime m n := by_contra fun h' => e (Finset.mem_filter.mpr
        ⟨hm,hp,mt (Nat.coprime_pow_right_iff (by decide : 0 < 3) _ _).mp h'⟩)
      have he := changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level
        (Nat.isCoprime_iff_coprime.mpr hc)
      rw [χ.changeLevel_primitiveCharacter] at he
      rw [show χ (m:ZMod n) = χ.primitiveCharacter (m:ZMod χ.conductor) by exact_mod_cast he,sub_self]
    · simp [wt,V,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
  · intro m _
    have hw : ‖wt W X m‖ ≤ L (B*X)*A := by
      rcases le_or_gt m ⌊B*X⌋₊ with hm | hm
      · exact (wt_le r.hW _ _).trans (mul_le_mul_of_nonneg_right (v_le h1 (mem_seg.mpr hm))
          (zero_le_one.trans ha))
      rw [r.cut hx _ hm,norm_zero]; positivity
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans hw)
      ((mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans hw)

def Y (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  Z χ.primitiveCharacter W X

lemma estimate (grh : GRH) (hw : Good W) (r : Bounds W A B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 ≤ X →
    ∀ (n : ℕ) [NeZero n], B*X < (n:ℝ)^3 → (n:ℝ) ≤ B*X →
    ∀ χ ∈ odds n, ‖tr n ⌊B*X⌋₊ (wt W X) χ + (Real.sqrt X:ℂ)*Y W X n χ‖ ≤ D*L (B*X)^3 := by
  obtain ⟨C, hc, hC⟩ := LiuScale.explicit_complex (W := W) grh hw
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hC
  have ha := r.ha
  refine ⟨72*A+C, by positivity, X₀, ?_⟩
  intro X hx₀ hx n inst h hy χ hχ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne : χ.conductor ≠ 1 := by
    intro hc'
    have he := χ.eq_one_iff_conductor_eq_one.mpr hc'
    have ho : χ.Odd := (Finset.mem_filter.mp hχ).2
    exact (DirichletCharacter.not_even_and_odd χ) ⟨he.symm ▸ DirichletCharacter.even_one, ho⟩
  have he := hX₀ X hx₀ _ _ χ.primitiveCharacter_isPrimitive hne
  have hlev := level r hx h hy χ
  have aux (u v w : ℂ) : ‖u+w‖ ≤ ‖u-v‖+‖v+w‖ := by
    simpa only [← add_assoc,sub_add_cancel] using norm_add_le (u-v) (v+w)
  rw [← eqP r hx, add_mul]
  exact (aux _ (P χ.primitiveCharacter W X) _).trans (add_le_add hlev (he.trans
    (le_mul_of_one_le_right hc (one_le_pow₀ (lone (one_le_mul_of_one_le_of_one_le r.hb hx))))))

end LiuExplicit
end
end

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds sq_error)
variable {W : ℝ → ℂ} {A B X D : ℝ} {n : ℕ} [NeZero n]

lemma avg_le (r : Bounds W A B) (hx : 1 ≤ X) (hy : (n:ℝ) ≤ B*X) :
    avg n (tr n ⌊B*X⌋₊ (wt W X)) ≤ 12*A^2 * (B*X/n) * (B*X) * L (B*X)^2 := by
  have hn := NeZero.pos n
  have hφ : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have ha := r.ha
  have hb := r.hb
  have h1 := one_le_mul_of_one_le_of_one_le hb hx
  have hl := lone h1
  let a := clean n (wt W X)
  let K := ⌊B*X⌋₊
  let U := L (B*X)*A
  have hu : 0 ≤ U := by unfold U; positivity
  have hs (m : ℕ) (hm : K < m) : a m = 0 := by simp [a,clean,r.cut hx m hm]
  have hw (m : ℕ) : ‖a m‖ ≤ U := by
    rcases le_or_gt m K with h | h
    · unfold a clean
      split
      · exact (wt_le r.hW _ _).trans (mul_le_mul_of_nonneg_right (v_le h1 (mem_seg.mpr h))
          (zero_le_one.trans ha))
      · rw [norm_zero]; exact hu
    rw [hs _ h,norm_zero]; exact hu
  have card : ((seg K).card:ℝ) ≤ 2*(B*X) := by
    simp only [seg,K,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ B*X)]
  have hd : diag K a ≤ 2*(B*X)*U^2 := by
    apply (Finset.sum_le_sum fun m (_ : m ∈ seg K) =>
      pow_le_pow_left₀ (norm_nonneg _) (hw m) 2).trans
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (sq_nonneg _)
  have hh (k : ℕ) : lag K a (k*n) ≤ 2*(B*X)*U^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right card (sq_nonneg U))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun m _ => ?_
    apply le_trans (Complex.re_le_norm _)
    rw [norm_mul,norm_star,sq]
    exact mul_le_mul (hw _) (hw _) (norm_nonneg _) hu
  have hh' : (∑ k ∈ steps n K, lag K a (k*n)) ≤ (B*X/n)*(2*(B*X)*U^2) := by
    apply (Finset.sum_le_sum fun k _ => hh k).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (step_card n (by positivity)) (by positivity)
  have h₁ := hd.trans (le_mul_of_one_le_left (by positivity) ((one_le_div
    (by positivity : (0:ℝ) < n)).mpr hy))
  have ht : (∑ χ ∈ odds n, ‖tr n K (wt W X) χ‖^2) ≤ ∑ χ, ‖tr n K (wt W X) χ‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [full_norm,split_square n K hn _ hs] at ht
  unfold avg
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans
  have htemp : ∀ x : ℝ, 2/(n.totient:ℝ) * (n.totient * x) = 2*x := by intro x; field_simp
  rw [htemp]
  change 2 * (diag K a + 2 * ∑ k ∈ steps n K, lag K a (k*n)) ≤ _
  unfold U at h₁ hh'
  linarith only [h₁, hh']

-- Real-scale version of the average comparison in LiuSmoothBbridge.
lemma avg_error (f g : DirichletCharacter ℂ n → ℂ) (hx : 1 ≤ X)
    (hd : ∀ χ ∈ odds n, ‖f χ + (Real.sqrt X:ℂ)*g χ‖ ≤ D) :
    Real.sqrt X * |X*avg n g - avg n f| ≤ avg n f + 4*X*D^2 := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hc : ((odds n).card:ℝ) ≤ n.totient := by
    have hall := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
    rw [Nat.card_eq_fintype_card] at hall
    exact_mod_cast ((Finset.card_le_univ (odds n)).trans_eq hall)
  let e := fun χ => X*‖g χ‖^2 - ‖f χ‖^2
  have he : X*avg n g - avg n f = 2/(n.totient:ℝ)*∑ χ ∈ odds n, e χ := by
    unfold avg e
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]; ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2/(n.totient:ℝ)),mul_left_comm]
  have hh : Real.sqrt X * |∑ χ ∈ odds n, e χ| ≤
      ∑ χ ∈ odds n, (‖f χ‖^2 + 2*X*D^2) := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg X)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    simpa only [Real.sq_sqrt (by linarith : 0 ≤ X)] using sq_error (Real.one_le_sqrt.mpr hx) (hd χ hχ)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_add]
  apply add_le_add le_rfl
  calc
    _ ≤ 2/(n.totient:ℝ)*(n.totient*(2*X*D^2)) := by gcongr
    _ = _ := by field_simp; ring

def ac (A B D : ℝ) := 12*A^2*B + 4*D^2

lemma transfer (r : Bounds W A B) (hx : 1 ≤ X) (hy : (n:ℝ) ≤ B*X)
    (hd : ∀ χ ∈ odds n, ‖tr n ⌊B*X⌋₊ (wt W X) χ + (Real.sqrt X:ℂ)*Y W X n χ‖ ≤ D*L (B*X)^3) :
    |X*avg n (Y W X n) - avg n (tr n ⌊B*X⌋₊ (wt W X))| ≤
      (B*X/n) * (ac A B D * Real.sqrt (B*X) * L (B*X)^6) := by
  have ha := r.ha
  have hb := r.hb
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have hx0 : 0 < X := by linarith
  have hn := NeZero.pos n
  have hp : 1 ≤ B*X/n := (one_le_div (by positivity : (0:ℝ) < n)).mpr hy
  have h₁ := (avg_error _ _ hx hd).trans (add_le_add (avg_le r hx hy) le_rfl)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 2 ≤ 6 by decide))
    (show 0 ≤ 12*A^2 * (B*X/n) * (B*X) by positivity)
  have h₃ := le_mul_of_one_le_left (show 0 ≤ 4*X*(D*L (B*X)^3)^2 by positivity) hp
  have h₄ := Real.sqrt_le_sqrt (le_mul_of_one_le_left hx0.le hb)
  have h₅ : ac A B D * Real.sqrt X * L (B*X)^6 ≤ ac A B D * Real.sqrt (B*X) * L (B*X)^6 := by
    unfold ac; gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ B*X/n))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hx0)
  apply h₁.trans
  rw [show Real.sqrt X * (B*X/n * (ac A B D * Real.sqrt X * L (B*X)^6)) =
      (Real.sqrt X)^2*(B*X/n)*(ac A B D * L (B*X)^6) by ring, Real.sq_sqrt hx0.le]
  unfold ac
  linarith only [h₂,h₃]

end LiuExplicit
end
end

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

def ec (B D ε : ℝ) := B * D * Real.sqrt B * (lC B (ε/2))^2

lemma grow {B D ε N X : ℝ} (hb : 1 ≤ B) (hd : 0 ≤ D) (he : 0 < ε)
    (hn : 1 ≤ N) (hx : 1 ≤ X) (hx' : X ≤ N^2) :
    B*X/N * (D * Real.sqrt (B*X) * L (B*X)^6) ≤
      ec B D ε * X^((3:ℝ)/2) * N^(-1+ε) := by
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have h6 : L (B*X)^6 ≤ (lC B (ε/2))^2 * N^ε := by
    rw [show (6:ℕ) = 3*2 by decide, pow_mul]
    apply (pow_le_pow_left₀ (by positivity) (log_pow_le hb (by positivity : 0 < ε/2) hn hx hx') 2).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ N), show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6
    (show 0 ≤ D * Real.sqrt (B*X) by positivity)) (show 0 ≤ B*X/N by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith : 0 ≤ B), Real.sqrt_eq_rpow X,
    show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by linarith : 0 < X), Real.rpow_one,
    Real.rpow_add (by linarith : 0 < N), Real.rpow_neg_one]
  unfold ec
  ring

lemma normalize {N a ε : ℝ} (hn : 0 < N) :
    (N^a)^((3:ℝ)/2) * N^(-1+ε) = N^a * N^(a/2-1+ε) := by
  rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 1
  ring

lemma normsum {x y z : ℂ} {u v w : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) (hz : ‖z‖ ≤ w) :
    ‖x+y+z‖ ≤ u+v+w := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hx hy)) hz)

end LiuExplicit
end
end

section
open LiuVariance Set Filter Topology MeasureTheory
noncomputable section
namespace LiuExplicit

open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds)

def tc (A B D : ℝ) := ac A B D + pC A B + 9*A^2
lemma lift_abs {x y a : ℝ} (h : |x-y| ≤ a) : ‖(x:ℂ) - (y:ℂ)‖ ≤ a := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h

lemma glue {z v p q u : ℝ} {f g : ℂ} {a b c : ℝ}
    (hi : (u:ℂ) = v+p-f) (hz : |z-u| ≤ a) (hp : |p-q| ≤ b) (hf : ‖f-g‖ ≤ c) :
    ‖(z:ℂ) - (v+q:ℝ) + g‖ ≤ a+b+c := by
  have h := normsum (lift_abs hz) (lift_abs hp) (x := (z:ℂ)-u) (z := g-f)
    (by rw [norm_sub_rev]; exact hf : ‖g-f‖ ≤ c)
  rw [hi] at h
  rw [Complex.ofReal_add]
  convert h using 2
  ring

lemma first {W : ℝ → ℂ} {A B X D : ℝ} {n : ℕ} [NeZero n]
    (grh : GRH) (r : Bounds W A B) (hx : 1 ≤ X) (hy : (n:ℝ) ≤ B*X)
    (hd : ∀ χ ∈ odds n, ‖tr n ⌊B*X⌋₊ (wt W X) χ + (Real.sqrt X:ℂ)*Y W X n χ‖ ≤ D*L (B*X)^3) :
    ‖((X*avg n (Y W X n):ℝ):ℂ) -
      (var n ⌊B*X⌋₊ (wt W X) + X^2/n.totient * ‖I W‖^2 : ℝ) + pairs W X n‖ ≤
      (B*X/n)*(tc A B D * Real.sqrt (B*X) * L (B*X)^6) := by
  have hn := NeZero.pos n
  have ha := r.ha
  have hb := r.hb
  have hl := lone (one_le_mul_of_one_le_of_one_le hb hx)
  have h := glue (odd_id n ⌊B*X⌋₊ (wt W X)) (transfer r hx hy hd)
    (principal grh r hx hn hy) (anti_loss r hx hn hy)
  apply h.trans
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 3 ≤ 6 by decide))
    (show 0 ≤ B*X/n * pC A B * Real.sqrt (B*X) by unfold pC; positivity)
  have hp' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (show 2 ≤ 6 by decide))
    (show 0 ≤ B*X/n * (9*A^2) * Real.sqrt (B*X) by positivity)
  unfold tc
  linarith only [hp,hp']

def main (W : ℝ → ℂ) (a : ℝ) (n : ℕ) :=
  a*Real.log n*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)

lemma main_eq (W : ℝ → ℂ) (a : ℝ) (n : ℕ) [NeZero n] : mainD W ((n:ℝ)^a) = (n:ℝ)^a * main W a n := by
  unfold mainD G F main
  rw [Real.log_rpow (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)]
  ring

lemma combine {x y u p v z a b : ℝ} {g : ℂ} (hx : 0 < x)
    (h₁ : ‖((x*z:ℝ):ℂ)-(v+p:ℝ)+g‖ ≤ a)
    (h₂ : |v-(x*y+2*x*u-p)| ≤ b) :
    x*‖(z:ℂ)-y-2*(u:ℂ)+g/x‖ ≤ a+b := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hh := (norm_add_le _ _).trans (add_le_add h₁ (lift_abs h₂))
  have he : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.le]
  conv_lhs => lhs; rw [← he]
  rw [← norm_mul]
  apply le_trans _ hh
  apply le_of_eq; congr 1
  push_cast
  field_simp
  ring

end LiuExplicit
end
end

open LiuVariance LiuExplicit
open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds)

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.LiuSmoothCexplicit : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let T := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℝ) else S (k*n)*(J W (k*n/X)).re
    let ψ := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) =>
      ∑' m : ℕ, (V m:ℂ)*χ (m:ZMod n)*W (m/X)
    let Var := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] =>
      (∑ χ : DirichletCharacter ℂ n, if χ=1 then 0 else ‖ψ W X n χ‖^2)/(n.totient:ℝ)
    let FG := ∀ W, Good W → ∀ b ε : ℝ, 0<b → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ X : ℝ, 1≤X → X≤(n:ℝ)^2 → (n:ℝ)≤b*X →
      let A := X*Real.log X*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2)+X*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
      |Var W X n-(A+2*X*T W X n-X^2/(n.totient:ℝ)*‖∫ u in Set.Ioi (0:ℝ), W u‖^2)| ≤ C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε)
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    let Expansion := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-2*(T W X n:ℂ)+B W X n/(X:ℂ)‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    GRH → FG → Expansion) := by
  intro GRH twin S V R Good Small D J T ψ Var FG f term K main B U Expansion
    grh hfg W hw b ε _hb hb' he
  obtain ⟨A,H,_,r⟩ := bounds hw 1
  obtain ⟨D₀,hd,X₀,hD⟩ := estimate grh hw r
  obtain ⟨C,hc,M,hC⟩ := hfg W hw 1 ε zero_lt_one he
  obtain ⟨N,hN⟩ := exists_nat_gt (max X₀ H)
  have ha := r.ha
  have hh := r.hb
  have hd' : 0 ≤ tc A H D₀ := by unfold tc ac pC; positivity
  refine ⟨ec H (tc A H D₀) ε + C, by unfold ec; positivity, max M N, ?_⟩
  intro n inst hn a ha₁ hab
  let X := (n:ℝ)^a
  have hn₀ : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hn₂ := hN.trans_le (Nat.cast_le.mpr ((le_max_right M N).trans hn) : (N:ℝ) ≤ n)
  have hnX : (n:ℝ) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ ha₁
  have hx : 1 ≤ X := hn₁.trans hnX
  have hx' : X ≤ (n:ℝ)^2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hn₁ (hab.trans hb'.le)
  have hX₀ := ((le_max_left _ _).trans hn₂.le).trans hnX
  have hy : (n:ℝ) ≤ H*X := hnX.trans (le_mul_of_one_le_left (by linarith) hh)
  have hgt : H*X < (n:ℝ)^3 := by
    rw [show (n:ℝ)^3 = n * (n:ℝ)^2 by ring]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((le_max_right _ _).trans_lt hn₂) hx'
      (by linarith) (by positivity)
  have h₁ := (LiuExplicit.first grh r hx hy (hD X hX₀ hx n hgt hy)).trans
    (grow hh hd' he hn₁ hx hx')
  have h₂ := hC n ((le_max_left M N).trans hn) X hx hx' (by simpa using hnX)
  change |Var W X n - (mainD W ((n:ℝ)^a) + 2*X*T W X n - X^2/n.totient * ‖LiuVariance.I W‖^2)| ≤
      C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε) at h₂
  rw [main_eq] at h₂
  have hv : Var W X n = var n ⌊H*X⌋₊ (wt W X) := var_eq r hx n
  rw [hv] at h₂
  have hk : K W a n = avg n (Y W X n) := by
    dsimp only [K,avg,odds]
    rw [Finset.sum_filter]
    refine congrArg (fun x : ℝ => 2/(n.totient:ℝ)*x) (Finset.sum_congr rfl fun χ _ => ?_)
    have hy' : (∑' γ : ℝ, term W a n χ γ) = Y W X n χ := by
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      unfold Y LiuScale.Z
      refine tsum_congr fun t => ?_
      have he' : LiuScale.ph X t = Complex.exp (((a*t*Real.log n:ℝ):ℂ)*Complex.I) := by
        unfold LiuScale.ph X
        rw [Real.log_rpow hn₀,show t*(a*Real.log n) = a*t*Real.log n by ring]
      rw [LiuScale.term_eq, he']
      rfl
    rw [hy']
  have hr := combine (y := LiuExplicit.main W a n) (u := T W X n) (by linarith : 0 < X) h₁ h₂
  rw [hk]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < X)
  apply hr.trans
  rw [mul_assoc (ec _ _ _), mul_assoc C, normalize hn₀]
  apply le_of_eq
  ring

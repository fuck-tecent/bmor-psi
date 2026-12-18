import Mathlib
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Basics

/-! ## Bonferroni -/
section
/-! Counting zero intersections by *finite* odd-order inclusion and exclusion. -/
open Finset Filter Topology
noncomputable section
namespace GN01BoundedBend

def coef (j : ℕ) : ℝ := (-1 : ℝ)^j / j.factorial
def cutExp (J : ℕ) (v : ℝ) : ℝ := ∑ j ∈ range (J+1), coef j * v^j
def cutZero (J z : ℕ) : ℝ := ∑ j ∈ range (J+1), coef j * (z.descFactorial j : ℝ)

theorem coef_desc (z j : ℕ) :
    coef j * (z.descFactorial j : ℝ) = (-1 : ℝ)^j * z.choose j := by
  have h : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [coef, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

theorem cutZero_succ (z J : ℕ) :
    cutZero J (z+1) = (-1 : ℝ)^J * z.choose J := by
  simp only [cutZero, coef_desc]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem cutZero_le {J : ℕ} (hJ : Odd J) (z : ℕ) :
    cutZero J z ≤ if z = 0 then (1:ℝ) else 0 := by
  cases z with
  | zero =>
    simp only [cutZero, coef_desc, ite_true]
    rw [sum_range_succ']
    simp
  | succ z =>
    rw [cutZero_succ, hJ.neg_one_pow]
    simp

theorem cutExp_eq (v : ℝ) (J : ℕ) :
    cutExp J v = ∑ j ∈ range (J+1), (-v)^j / (j.factorial : ℝ) := by
  apply sum_congr rfl
  intro j _
  rw [coef, ← neg_one_mul v, mul_pow]
  ring

theorem has_exp (x : ℝ) :
    HasSum (fun j : ℕ => x^j / j.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem cutExp_error {v T : ℝ} (hv : 0 ≤ v) (ht : v ≤ T) (J : ℕ) :
    |Real.exp (-v) - cutExp J v| ≤ Real.exp T - cutExp J (-T) := by
  rw [cutExp_eq, cutExp_eq, neg_neg]
  have hm := (has_exp (-v)).tendsto_sum_nat
  have hp := (has_exp T).tendsto_sum_nat
  apply le_of_tendsto_of_tendsto (hm.sub tendsto_const_nhds).abs
    (hp.sub tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (J+1)] with k hk
  simp only [sum_range_sub_sum_range hk]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hv, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ))]
  gcongr

theorem exists_cutExp (T : ℝ) :
    ∃ J : ℕ, Odd J ∧ ∀ v : ℝ, 0 ≤ v → v ≤ T → Real.exp (-T) / 2 ≤ cutExp J v := by
  have h := (has_exp T).tendsto_sum_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually
    (lt_mem_nhds (show Real.exp T - Real.exp (-T) / 2 < Real.exp T by
      linarith [Real.exp_pos (-T)])))
  refine ⟨2*N+1, ⟨N, rfl⟩, ?_⟩
  intro v hv ht
  have h1 := hN (2*N+1+1) (by omega)
  have h2 := le_trans (le_abs_self _) (cutExp_error hv ht (2*N+1))
  rw [cutExp_eq (-T), neg_neg] at h2
  have h3 := Real.exp_le_exp.mpr (neg_le_neg ht)
  change Real.exp T - Real.exp (-T) / 2 < _ at h1
  linarith

end GN01BoundedBend
end
end

/-! ## Absence -/
section
/-! An explicit finite error budget for the probability of an empty intersection. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

variable {P Q : Type} [Fintype P] [Fintype Q] {J : ℕ} {T : ℝ}

theorem coef_abs_le (j : ℕ) : |coef j| ≤ 1 := by
  have hh : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  simpa [coef, abs_div, abs_pow] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hh

theorem pairAvg_as_prod (f : P → Q → ℝ) :
    pairAvg f = 𝔼 x : P × Q, f x.1 x.2 := by
  rw [pairAvg, ← Finset.expect_product' _ _ f, univ_product_univ]

theorem pairAvg_mono {f g : P → Q → ℝ} (h : ∀ p q, f p q ≤ g p q) :
    pairAvg f ≤ pairAvg g :=
  expect_le_expect fun p _ => expect_le_expect fun q _ => h p q

theorem pairAvg_sub (f g : P → Q → ℝ) :
    pairAvg (fun p q => f p q - g p q) = pairAvg f - pairAvg g := by
  simp only [pairAvg, expect_sub_distrib]

theorem pairAvg_abs (f : P → Q → ℝ) :
    |pairAvg f| ≤ pairAvg (fun p q => |f p q|) := by
  rw [pairAvg_as_prod, pairAvg_as_prod]
  exact abs_expect_le _ _

theorem pairAvg_cs (f g : P → Q → ℝ) :
    pairAvg (fun p q => f p q * g p q) ^ 2 ≤
      pairAvg (fun p q => f p q ^ 2) * pairAvg (fun p q => g p q ^ 2) := by
  simp only [pairAvg_as_prod]
  exact expect_mul_sq_le_sq_mul_sq univ (fun x : P × Q => f x.1 x.2)
    (fun x : P × Q => g x.1 x.2)

def tol (T : ℝ) (J : ℕ) : ℝ := Real.exp (-T) / 8 / ((J:ℝ) + 1)

lemma tol_pos (T : ℝ) (J : ℕ) : 0 < tol T J := by unfold tol; positivity

theorem weighted_cut_bound {z : P → Q → ℕ} {v w : P → Q → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ J →
      |pairAvg (fun p q => w p q * (((z p q).descFactorial j : ℝ) - v p q ^ j))| ≤ tol T J) :
    |pairAvg (fun p q => w p q * (cutZero J (z p q) - cutExp J (v p q)))| ≤
      Real.exp (-T) / 8 := by
  have he : pairAvg (fun p q => w p q * (cutZero J (z p q) - cutExp J (v p q))) =
      ∑ j ∈ range (J+1), coef j *
        pairAvg (fun p q => w p q * (((z p q).descFactorial j : ℝ) - v p q ^ j)) := by
    simp only [cutZero, cutExp, ← sum_sub_distrib, mul_sum, pairAvg, expect_sum_comm,
      mul_expect, ← mul_sub]
    apply sum_congr rfl
    intro j _
    exact expect_congr rfl fun p _ => expect_congr rfl fun q _ => mul_left_comm _ _ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (J+1), tol T J := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (coef_abs_le _)).trans ?_
      cases j with
      | zero => simpa [pairAvg] using (tol_pos T J).le
      | succ j => exact h (j+1) (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel₀ _ (by positivity)

theorem empty_lower {z : P → Q → ℕ} {v w : P → Q → ℝ}
    (hJ : Odd J)
    (hexp : ∀ u : ℝ, 0 ≤ u → u ≤ T → Real.exp (-T) / 2 ≤ cutExp J u)
    (hv : ∀ p q, 0 ≤ v p q) (hw : ∀ p q, 0 ≤ w p q ∧ w p q ≤ 1)
    (hm : 1/2 ≤ pairAvg w) (ht : ∀ p q, 0 < w p q → v p q ≤ T)
    (h : ∀ j, 1 ≤ j → j ≤ J →
      |pairAvg (fun p q => w p q * (((z p q).descFactorial j : ℝ) - v p q ^ j))| ≤ tol T J) :
    Real.exp (-T) / 8 ≤ pairAvg (fun p q => ind (z p q = 0)) := by
  have hu : pairAvg (fun p q => w p q * cutZero J (z p q)) ≤
      pairAvg (fun p q => ind (z p q = 0)) := by
    refine pairAvg_mono fun p q => ?_
    have he : cutZero J (z p q) ≤ ind (z p q = 0) := by
      have ht0 := cutZero_le hJ (z p q)
      by_cases h0 : z p q = 0 <;> simpa [ind, h0] using ht0
    exact (mul_le_mul_of_nonneg_left he (hw p q).1).trans
      (mul_le_of_le_one_left (ind_nonneg _) (hw p q).2)
  have hl : Real.exp (-T) / 2 * pairAvg w ≤
      pairAvg (fun p q => w p q * cutExp J (v p q)) := by
    simp only [pairAvg, mul_expect]
    apply expect_le_expect
    intro p _
    apply expect_le_expect
    intro q _
    rcases (hw p q).1.eq_or_lt with h0 | hp
    · simp [← h0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp _ (hv p q) (ht p q hp)) hp.le
  have hd := (abs_le.mp (weighted_cut_bound h)).1
  simp only [mul_sub, pairAvg, expect_sub_distrib] at hd
  unfold pairAvg at hu hl hm ⊢
  linarith only [hu, hl, hd, mul_le_mul_of_nonneg_left hm (Real.exp_pos (-T)).le]

end GN01BoundedBend
end
end

/-! ## Power -/
section
/-! Convert a small mean square difference to small weighted power differences.
One common moment of order 2J suffices. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q]

lemma short_power {x : ℝ} (hx : 0 ≤ x) {j J : ℕ} (hj : j ≤ J) :
    x^j ≤ 1 + x^J := by
  rcases le_total x 1 with h|h
  · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (pow_nonneg hx _))
  · exact (pow_le_pow_right₀ h hj).trans (le_add_of_nonneg_left zero_le_one)

lemma max_power_sq {u v : P → Q → ℝ} {M : ℝ} {j J : ℕ}
    (hu : ∀ p q, 0 ≤ u p q) (hv : ∀ p q, 0 ≤ v p q)
    (hm : pairAvg (fun p q => u p q ^ (2*J)) ≤ M)
    (hn : pairAvg (fun p q => v p q ^ (2*J)) ≤ M) (hj : j ≤ J) :
    pairAvg (fun p q => (max |u p q| |v p q| ^ (j - 1))^2) ≤ 1 + M + M := by
  have hpt (p : P) (q : Q) :
      (max |u p q| |v p q| ^ (j-1))^2 ≤ 1 + u p q ^ (2*J) + v p q ^ (2*J) := by
    rw [← pow_mul, abs_of_nonneg (hu p q), abs_of_nonneg (hv p q)]
    rcases le_total (u p q) (v p q) with h|h
    · rw [max_eq_right h]
      have h0 := pow_nonneg (hu p q) (2*J)
      linarith [short_power (hv p q) (show (j-1)*2 ≤ 2*J by omega)]
    · rw [max_eq_left h]
      exact (short_power (hu p q) (by omega : (j-1)*2 ≤ 2*J)).trans
        (le_add_of_nonneg_right (pow_nonneg (hv p q) _))
  refine (pairAvg_mono hpt).trans ?_
  simp only [pairAvg, expect_add_distrib, Fintype.expect_const] at *
  exact add_le_add (add_le_add le_rfl hm) hn

def rad (J : ℕ) (M ε : ℝ) : ℝ :=
  (ε / ((J:ℝ) + 1))^2 / (1 + M + M)

lemma rad_pos (J : ℕ) {M ε : ℝ} (hm : 0 < M) (he : 0 < ε) :
    0 < rad J M ε := by unfold rad; positivity

theorem power_close {u v w : P → Q → ℝ} {M ε : ℝ} {j J : ℕ}
    (hm : 0 < M) (he : 0 < ε) (hj : j ≤ J)
    (hu : ∀ p q, 0 ≤ u p q) (hv : ∀ p q, 0 ≤ v p q)
    (hw : ∀ p q, 0 ≤ w p q ∧ w p q ≤ 1)
    (hm1 : pairAvg (fun p q => u p q ^ (2*J)) ≤ M)
    (hm2 : pairAvg (fun p q => v p q ^ (2*J)) ≤ M)
    (hd : pairAvg (fun p q => (u p q - v p q)^2) ≤ rad J M ε) :
    |pairAvg (fun p q => w p q * (u p q ^ j - v p q ^ j))| ≤ ε := by
  let f := fun p q => |u p q - v p q|
  let g := fun p q => max |u p q| |v p q| ^ (j-1)
  have h0 : 0 ≤ pairAvg (fun p q => g p q ^ 2) :=
    expect_nonneg fun p _ => expect_nonneg fun q _ => sq_nonneg _
  have hc : pairAvg (fun p q => f p q * g p q) ≤ ε / ((J:ℝ)+1) := by
    have hf : pairAvg (fun p q => f p q ^ 2) ≤ rad J M ε := by
      simpa only [f, sq_abs] using hd
    have hs := (pairAvg_cs f g).trans
      (mul_le_mul hf (max_power_sq hu hv hm1 hm2 hj) h0 (rad_pos J hm he).le)
    rw [rad, div_mul_cancel₀ _ (by positivity)] at hs
    exact le_of_sq_le_sq hs (by positivity)
  have hpt (p : P) (q : Q) : |w p q * (u p q ^ j - v p q ^ j)| ≤
      ((J:ℝ)+1) * (f p q * g p q) := by
    rw [abs_mul, abs_of_nonneg (hw p q).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw p q).2).trans ?_
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    dsimp only [f,g]
    rw [mul_comm _ (j:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j ≤ J+1 by omega)) (by positivity)
  refine (pairAvg_abs _).trans ((pairAvg_mono hpt).trans ?_)
  simp only [pairAvg, ← Finset.mul_expect]
  exact (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ J+1)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

omit [Nonempty P] [Nonempty Q] in
theorem power_compare {u v w : P → Q → ℝ} {z : P → Q → ℕ} {ε : ℝ} {j : ℕ}
    (h1 : |pairAvg (fun p q =>
      w p q * (((z p q).descFactorial j : ℝ) - v p q ^ j))| ≤ ε/2)
    (h2 : |pairAvg (fun p q => w p q * (u p q ^ j - v p q ^ j))| ≤ ε/2) :
    |pairAvg (fun p q => w p q * (((z p q).descFactorial j : ℝ) - u p q ^ j))| ≤ ε := by
  simp only [pairAvg, mul_sub, expect_sub_distrib] at h1 h2 ⊢
  linarith only [abs_le.mp h1, abs_le.mp h2, abs_sub_le
    (𝔼 p, 𝔼 q, w p q * ((z p q).descFactorial j : ℝ))
    (𝔼 p, 𝔼 q, w p q * v p q ^ j) (𝔼 p, 𝔼 q, w p q * u p q ^ j),
    abs_sub_comm (𝔼 p, 𝔼 q, w p q * u p q ^ j) (𝔼 p, 𝔼 q, w p q * v p q ^ j), h1, h2]

end GN01BoundedBend
end
end

/-! ## Projection -/
section
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U V W : Type} [Fintype U] [DecidableEq V]

lemma mem_cell (c : U → V) (x y : U) : y ∈ cell c x ↔ c y = c x := by
  simp [cell]

lemma cell_eq (c : U → V) {x y : U} (h : c x = c y) : cell c x = cell c y := by
  ext z
  simp [cell, h]

lemma cell_self (c : U → V) (x : U) : x ∈ cell c x := by simp [cell]

lemma cell_nonempty (c : U → V) (x : U) : (cell c x).Nonempty :=
  ⟨x, cell_self c x⟩

lemma card_cell_pos (c : U → V) (x : U) : 0 < (cell c x).card :=
  Finset.card_pos.mpr (cell_nonempty c x)

lemma proj_eq_of_eq (c : U → V) (f : U → ℝ) {x y : U} (h : c x = c y) :
    proj c f x = proj c f y := by
  simp only [proj]
  rw [cell_eq c h]

lemma proj_constant_on_cell (c : U → V) (f : U → ℝ) {x y : U}
    (h : y ∈ cell c x) : proj c f y = proj c f x := by
  apply proj_eq_of_eq
  exact (mem_cell c x y).mp h

lemma proj_of_constant (c : U → V) (f : U → ℝ)
    (h : ∀ x y, c x = c y → f x = f y) : proj c f = f := by
  funext x
  simp only [proj]
  calc
    𝔼 y ∈ cell c x, f y = 𝔼 _y ∈ cell c x, f x := by
      apply Finset.expect_congr rfl
      intro y hy
      exact h y x ((mem_cell c x y).mp hy)
    _ = f x := Finset.expect_const (cell_nonempty c x) (f x)

lemma proj_idem (c : U → V) (f : U → ℝ) : proj c (proj c f) = proj c f := by
  apply proj_of_constant
  intro x y h
  exact proj_eq_of_eq c f h

lemma expect_cell (c : U → V) (h : U → ℝ) :
    𝔼 x, 𝔼 y ∈ cell c x, h y = 𝔼 y, h y := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine congrArg (· / (Fintype.card U : ℝ)) ?_
  have hmaps : ∀ x ∈ (Finset.univ : Finset U), c x ∈ Finset.univ.image c := by
    intro x _; exact Finset.mem_image_of_mem c (Finset.mem_univ x)
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to hmaps _).symm ?_
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hmaps h)
  apply Finset.sum_congr rfl
  intro w hw
  let s := univ.filter fun y => c y = w
  refine Eq.trans ?_ (Finset.card_mul_expect s h)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hc : c x = w := (mem_filter.mp hx).2
  simp only [cell, hc, s]

lemma ip_comm (f g : U → ℝ) : ip f g = ip g f := by
  unfold ip
  exact Finset.expect_congr rfl fun x _ => mul_comm _ _

lemma ip_self (f : U → ℝ) : ip f f = sq f := by
  simp only [ip, sq, pow_two]

lemma sq_fn_nonneg (f : U → ℝ) : 0 ≤ sq f :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

lemma ip_sq_le (f g : U → ℝ) : (ip f g)^2 ≤ sq f * sq g :=
  Finset.expect_mul_sq_le_sq_mul_sq _ _ _

lemma ip_sub_left (f g h : U → ℝ) : ip (f - g) h = ip f h - ip g h := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.expect_sub_distrib]

lemma ip_sub_right (f g h : U → ℝ) : ip f (g - h) = ip f g - ip f h := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.expect_sub_distrib]

lemma sq_fn_sub (f g : U → ℝ) : sq (f - g) = sq f - 2 * ip f g + sq g := by
  rw [← ip_self, ip_sub_left, ip_sub_right, ip_sub_right, ip_comm g f, ip_self, ip_self]
  ring

lemma ip_proj_both (c : U → V) (f g : U → ℝ) :
    ip (proj c f) g = ip (proj c f) (proj c g) := by
  unfold ip
  rw [← expect_cell c (fun x => proj c f x * g x)]
  apply Finset.expect_congr rfl
  intro x _
  change (𝔼 y ∈ cell c x, proj c f y * g y) =
    proj c f x * (𝔼 y ∈ cell c x, g y)
  rw [Finset.mul_expect]
  exact Finset.expect_congr rfl fun y hy => congrArg (· * g y) (proj_constant_on_cell c f hy)

lemma proj_swap (c : U → V) (f g : U → ℝ) : ip (proj c f) g = ip f (proj c g) := by
  rw [ip_proj_both, ip_comm, ← ip_proj_both, ip_comm]

lemma proj_refines [DecidableEq W] {c : U → V} {d : U → W} (h : refines d c) (f : U → ℝ) :
    proj d (proj c f) = proj c f :=
  proj_of_constant d _ fun x y hxy => proj_eq_of_eq c f (h x y hxy)

lemma proj_pythagoras {c : U → V} {f g : U → ℝ} (h : ∀ x y, c x = c y → g x = g y) :
    sq (f - proj c f) + sq (proj c f - g) = sq (f - g) := by
  have hfg : ip (proj c f) g = ip f g := by
    rw [proj_swap, proj_of_constant c g h]
  have hff : ip f (proj c f) = sq (proj c f) := by
    rw [ip_comm, ip_proj_both, ip_self]
  rw [sq_fn_sub, sq_fn_sub, sq_fn_sub, hfg, hff]
  ring

lemma proj_best {c : U → V} {f g : U → ℝ} (h : ∀ x y, c x = c y → g x = g y) :
    sq (f - proj c f) ≤ sq (f - g) := by
  rw [← proj_pythagoras h]
  exact le_add_of_nonneg_right (sq_fn_nonneg _)

lemma proj_energy [DecidableEq W] {c : U → V} {d : U → W} (h : refines d c) (f : U → ℝ) :
    sq (f - proj d f) + sq (proj d f - proj c f) = sq (f - proj c f) :=
  proj_pythagoras fun x y hxy => proj_eq_of_eq c f (h x y hxy)

lemma proj_sq_decomp (c : U → V) (f : U → ℝ) :
    sq (f - proj c f) + sq (proj c f) = sq f := by
  simpa only [sub_zero] using
    (proj_pythagoras (c := c) (f := f) (g := 0) (fun _ _ _ => rfl))

lemma proj_sq_le (c : U → V) (f : U → ℝ) : sq (proj c f) ≤ sq f :=
  (le_add_of_nonneg_left (sq_fn_nonneg (f - proj c f))).trans_eq (proj_sq_decomp c f)

lemma proj_sq_error_le (c : U → V) (f : U → ℝ) : sq (f - proj c f) ≤ sq f :=
  (le_add_of_nonneg_right (sq_fn_nonneg (proj c f))).trans_eq (proj_sq_decomp c f)

lemma proj_refines_error_le [DecidableEq W] {c : U → V} {d : U → W} (h : refines d c)
    (f : U → ℝ) : sq (f - proj d f) ≤ sq (f - proj c f) :=
  (le_add_of_nonneg_right (sq_fn_nonneg _)).trans_eq (proj_energy h f)

lemma proj_energy_increment [DecidableEq W] {c : U → V} {d : U → W} (h : refines d c)
    (f : U → ℝ) : sq (proj c f) + sq (proj d f - proj c f) = sq (proj d f) := by
  linarith only [proj_energy h f, proj_sq_decomp c f, proj_sq_decomp d f]

omit [Fintype U] [DecidableEq V] in
lemma labelVec_refines {c : U → V} {d : U → W} (h : refines d c) (j : ℕ) :
    refines (labelVec (j := j) d) (labelVec c) := by
  intro x y hxy
  exact funext fun i => h (x i) (y i) (congrFun hxy i)

end GN01BoundedBend
end
end

/-! ## ProjectionProduct -/
section
/-! Product partitions, their densities and the raw moment identity. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U P Q V W : Type} {j n : ℕ}

/-- Each coordinate may have its own partition. -/
def mixLabel (c : Fin j → U → V) (x : Vec U j) : Vec V j := fun i => c i (x i)

lemma mixLabel_const (c : U → V) :
    mixLabel (fun _ : Fin j => c) = labelVec (j := j) c := rfl

lemma mixLabel_refines {c : Fin j → U → V} {d : Fin j → U → W}
    (h : ∀ i, refines (d i) (c i)) : refines (mixLabel d) (mixLabel c) :=
  fun x y hxy => funext fun i => h i (x i) (y i) (congrFun hxy i)

lemma mixLabel_refines_const {c : U → V} {d : Fin j → U → W}
    (h : ∀ i, refines (d i) c) : refines (mixLabel d) (labelVec c) :=
  mixLabel_refines (c := fun _ => c) h

lemma expect_prod_pi (s : Fin j → Finset U) (f : Fin j → U → ℝ) :
    (𝔼 x ∈ Fintype.piFinset s, ∏ i, f i (x i)) = ∏ i, 𝔼 y ∈ s i, f i y := by
  simp only [Finset.expect_eq_sum_div_card, Finset.prod_div_distrib, Finset.prod_univ_sum,
    Fintype.card_piFinset, Nat.cast_prod]

variable [Fintype U] [Fintype P] [Fintype Q]

lemma expect_prod_vec (f : Fin j → U → ℝ) :
    (𝔼 x : Vec U j, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y :=
  expect_prod_pi (fun _ => univ) f

lemma cell_mixLabel [DecidableEq V] (c : Fin j → U → V) (x : Vec U j) :
    cell (mixLabel c) x = Fintype.piFinset (fun i => cell (c i) (x i)) := by
  ext y
  simp only [mem_cell, mixLabel, funext_iff, Fintype.mem_piFinset]

lemma proj_mix_prod [DecidableEq V] (c : Fin j → U → V)
    (f : Fin j → U → ℝ) (x : Vec U j) :
    proj (mixLabel c) (fun y => ∏ i, f i (y i)) x =
      ∏ i, proj (c i) (f i) (x i) := by
  simp only [proj, cell_mixLabel, expect_prod_pi]

lemma proj_fullK [DecidableEq V] (a : P → U → ℝ) (E : P → Prop)
    (c : Fin j → U → V) (x : Vec U j) :
    proj (mixLabel c) (fullK a E j) x =
      𝔼 p, ind (E p) * ∏ i, proj (c i) (a p) (x i) := by
  unfold proj fullK
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun p _ => ?_
  rw [← Finset.mul_expect, cell_mixLabel, expect_prod_pi _ (fun _ => a p)]

theorem fullK_product (a : P → U → ℝ) (b : Q → U → ℝ)
    (E : P → Prop) (F : Q → Prop) (c : Fin j → U → ℕ) :
    (𝔼 p, 𝔼 q, ind (E p) * ind (F q) * ∏ i, lam (c i) (a p) (b q)) =
      ip (proj (mixLabel c) (fullK a E j)) (fullK b F j) := by
  unfold ip
  simp only [proj_fullK, fullK, Finset.expect_mul_expect]
  symm
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun p _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun q _ => ?_
  simp only [lam, ip]
  rw [← expect_prod_vec (fun i y => proj (c i) (a p) y * b q y), Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

lemma proj_nonneg [DecidableEq V] (c : U → V) {f : U → ℝ} (hf : ∀ y, 0 ≤ f y) (x : U) :
    0 ≤ proj c f x := Finset.expect_nonneg fun y _ => hf y

lemma proj_le_of_card_le [DecidableEq V] (c : U → V) {f : U → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : U) {r : ℝ}
    (h : (Fintype.card U : ℝ) ≤ r * ((cell c x).card : ℝ)) : proj c f x ≤ r * mass f := by
  have hp : 0 < ((cell c x).card : ℝ) := by exact_mod_cast card_cell_pos c x
  have hm : 0 ≤ mass f := Finset.expect_nonneg fun y _ => hf y
  refine le_of_mul_le_mul_right ?_ hp
  calc
    proj c f x * ((cell c x).card : ℝ) = ∑ y ∈ cell c x, f y := by
      rw [mul_comm, proj, Finset.card_mul_expect]
    _ ≤ ∑ y, f y := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)
    _ = (Fintype.card U : ℝ) * mass f := (Fintype.card_mul_expect f).symm
    _ ≤ (r * ((cell c x).card : ℝ)) * mass f := mul_le_mul_of_nonneg_right h hm
    _ = r * mass f * ((cell c x).card : ℝ) := by ring

lemma sized_card_le {c : U → ℕ} (hc : sized c n) (x : U) :
    (Fintype.card U : ℝ) ≤ (n : ℝ) * ((cell c x).card : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (hc.1 x)
  have he := hc.2 x
  rw [one_div, inv_mul_le_iff₀ hn] at he
  exact he

lemma sized_mix_card_le {c : Fin j → U → ℕ} (hc : ∀ i, sized (c i) n) (x : Vec U j) :
    (Fintype.card (Vec U j) : ℝ) ≤ (n : ℝ)^j * ((cell (mixLabel c) x).card : ℝ) := by
  have h := Finset.prod_le_prod₀ (s := univ) (f := fun _ : Fin j => (Fintype.card U : ℝ))
      (g := fun i => (n : ℝ) * ((cell (c i) (x i)).card : ℝ))
      (fun _ _ => by positivity) (fun i _ => sized_card_le (hc i) (x i))
  rw [cell_mixLabel, Fintype.card_piFinset, Nat.cast_prod]
  simpa only [Vec, Fintype.card_pi_const, Nat.cast_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem proj_mix_bound {c : Fin j → U → ℕ} (hc : ∀ i, sized (c i) n)
    {f : Vec U j → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Vec U j) :
    |proj (mixLabel c) f x| ≤ (n : ℝ)^j * mass f := by
  rw [abs_of_nonneg (proj_nonneg _ hf x)]
  exact proj_le_of_card_le _ hf x (sized_mix_card_le hc x)

end GN01BoundedBend
end
end

/-! ## BalanceCells -/
section
/-! Bounded refinements with a lower bound on cell sizes. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend.Balance

variable {U : Type} [Fintype U] {n b B j : ℕ} {c d : U → ℕ}

def smallCell (d : U → ℕ) (B : ℕ) (x : U) : Prop :=
  ((cell d x).card : ℝ) < (1 / (B : ℝ)) * (Fintype.card U : ℝ)

lemma card_small (hd : simple d b) (B : ℕ) :
    (((univ.filter (smallCell d B)).card : ℝ)) ≤
    ((b : ℝ) / B) * (Fintype.card U : ℝ) := by
  let s := univ.filter (smallCell d B)
  have hmap : Set.MapsTo d (↑s : Set U) (↑(range b) : Set ℕ) :=
    fun x _ => mem_range.mpr (hd x)
  change (s.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  let z := 1 / (B : ℝ) * (Fintype.card U : ℝ)
  calc
    _ ≤ ∑ _k ∈ range b, z := by
      refine sum_le_sum fun k _ => ?_
      by_cases hk : (s.filter (fun y => d y = k)).Nonempty
      · obtain ⟨x,hx⟩ := hk
        obtain ⟨xs, hdx⟩ := mem_filter.mp hx
        have hx' := (mem_filter.mp xs).2
        have hsub : s.filter (fun y => d y = k) ⊆ cell d x := by
          intro y hy
          exact (mem_cell d x y).mpr (((mem_filter.mp hy).2).trans hdx.symm)
        exact (Nat.cast_le.mpr (card_le_card hsub)).trans (le_of_lt hx')
      · rw [not_nonempty_iff_eq_empty.mp hk, card_empty, Nat.cast_zero]
        unfold z
        positivity
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; unfold z; ring

variable [Nonempty U]

lemma mass_small (hd : simple d b) (B : ℕ) :
    (𝔼 x, ind (smallCell d B x)) ≤ (b : ℝ) / B := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity : 0 < (Fintype.card U : ℝ))]
  unfold ind
  rw [sum_boole]
  exact card_small hd B

lemma move_small (hn : 1 ≤ n) (hB : b * n < B)
    (hc : sized c n) (hd : simple d b) (hdc : refines d c) :
    ∃ m : U → U, sized (fun x => d (m x)) B ∧ refines (fun x => d (m x)) c ∧
      ∀ x, ¬ smallCell d B x → m x = x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnb : b ≤ b * n := by simpa using Nat.mul_le_mul_left b hn
  have hB' : 0 < (B : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hB
  have hratio : (b : ℝ) / B < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ hB' hn', one_mul]
    exact_mod_cast hB
  have hex : ∀ x, ∃ y, c y = c x ∧ ¬ smallCell d B y := by
    intro x
    have hh : (((univ.filter (smallCell d B)).card : ℝ)) < ((cell c x).card : ℝ) :=
      (card_small hd B).trans_lt
        ((mul_lt_mul_of_pos_right hratio (by positivity : 0 < (Fintype.card U : ℝ))).trans_le
          (hc.2 x))
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hh)
    exact ⟨y, (mem_cell c x y).mp hy,
      fun h => hy' (mem_filter.mpr ⟨mem_univ y,h⟩)⟩
  choose r hr hgood using hex
  let m : U → U := fun x => if smallCell d B x then r x else x
  have fixed : ∀ x, ¬ smallCell d B x → m x = x := fun x hx => ite_eq_right hx
  have good : ∀ x, ¬ smallCell d B (m x) := by
    intro x
    unfold m
    split
    · exact hgood x
    · assumption
  have same : ∀ x, c (m x) = c x := by
    intro x
    unfold m
    split
    · exact hr x
    · rfl
  refine ⟨m, ⟨fun x => (hd (m x)).trans (hnb.trans_lt hB), ?_⟩, ?_, fixed⟩
  · intro x
    have hsub : cell d (m x) ⊆ cell (fun y => d (m y)) x := by
      intro y hy
      have heq := (mem_cell d (m x) y).mp hy
      have hy' : ¬ smallCell d B y := by
        unfold smallCell
        rw [cell_eq d heq]
        exact good x
      apply (mem_cell _ _ _).mpr
      rw [fixed y hy']
      exact heq
    exact (le_of_not_gt (good x)).trans (Nat.cast_le.mpr (card_le_card hsub))
  · intro x y hxy
    exact (same x).symm.trans ((hdc _ _ hxy).trans (same y))

lemma coord_mean (f : U → ℝ) (i : Fin j) :
    (𝔼 x : Vec U j, f (x i)) = 𝔼 x, f x := by
  let v : Fin j → U → ℝ := fun k y => if k = i then f y else 1
  have hv (k : Fin j) : (𝔼 y, v k y) = if k = i then (𝔼 y, f y) else 1 := by
    by_cases hk : k = i <;> simp [v,hk]
  have hprod (x : Vec U j) : (∏ k, v k (x k)) = f (x i) := by
    simp [v]
  have h := expect_prod_vec v
  simp_rw [hprod, hv] at h
  simpa using h

lemma changed_mass (hd : simple d b) (B j : ℕ) :
    (𝔼 x : Vec U j, ∑ i, ind (smallCell d B (x i))) ≤ (j : ℝ) * ((b : ℝ)/B) := by
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _i : Fin j, (b : ℝ) / B := by
      refine sum_le_sum fun i _ => ?_
      rw [coord_mean (fun x => ind (smallCell d B x)) i]
      exact mass_small hd B
    _ = _ := by simp

lemma changed_sq (hd : simple d b) (m : U → U)
    (fixed : ∀ x, ¬ smallCell d B x → m x = x)
    {g : Vec U j → ℝ} {R : ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ R) :
    sq (g - fun x => g (fun i => m (x i))) ≤ R^2 * ((j : ℝ) * ((b : ℝ)/B)) := by
  let r (x : Vec U j) := ∑ i, ind (smallCell d B (x i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (changed_mass hd B j) (sq_nonneg R))
  rw [sq, mul_expect]
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.sub_apply]
  by_cases hs : ∃ i, smallCell d B (x i)
  · obtain ⟨i,hi⟩ := hs
    have hi' : ind (smallCell d B (x i)) ≤ r x :=
      single_le_sum (f := fun k => ind (smallCell d B (x k)))
        (fun _ _ => ind_nonneg _) (mem_univ i)
    have hr : 1 ≤ r x := by simpa [ind,hi] using hi'
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg R) hr)
    obtain ⟨hx,hx'⟩ := hg x
    obtain ⟨hy,hy'⟩ := hg (fun i => m (x i))
    apply sq_le_sq' <;> linarith only [hx,hx',hy,hy']
  · have hfix : (fun i => m (x i)) = x := funext fun i =>
      fixed _ (fun hi => hs ⟨i,hi⟩)
    rw [hfix, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => ind_nonneg _)

end GN01BoundedBend.Balance
end
end

/-! ## Weak -/
section
/-! Finite rectangle approximation by a common refinement of a coloring. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace GN01BoundedBend
namespace Weak

variable {U : Type} {j n : ℕ}

def rect (w : Fin j → U → ℝ) (x : Vec U j) : ℝ := ∏ i, w i (x i)

def bump (w : Fin j → U → ℝ) (p : Fin j × U) (v : ℝ) (i : Fin j) (u : U) : ℝ :=
  if (i,u) = p then v else w i u

lemma bump_rect (w : Fin j → U → ℝ) (p : Fin j × U) (v : ℝ) (x : Vec U j) :
    rect (bump w p v) x = bump w p v p.1 (x p.1) *
      ∏ i ∈ univ.erase p.1, w i (x i) := by
  unfold rect
  rw [← mul_prod_erase univ (fun i => bump w p v i (x i)) (mem_univ p.1)]
  refine congrArg (_ * ·) (prod_congr rfl ?_)
  intro i hi
  have h : (i,x i) ≠ p := fun h => (mem_erase.mp hi).1 (congrArg Prod.fst h)
  exact ite_eq_right h

variable [Fintype U]

lemma bump_ip (r : Vec U j → ℝ) (w : Fin j → U → ℝ) (p : Fin j × U) :
    ip r (rect w) =
      ((1 + w p.1 p.2)/2) * ip r (rect (bump w p 1)) +
      ((1 - w p.1 p.2)/2) * ip r (rect (bump w p (-1))) := by
  unfold ip
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [bump_rect, bump_rect, rect,
    ← mul_prod_erase univ (fun i => w i (x i)) (mem_univ p.1)]
  by_cases h : x p.1 = p.2
  · simp only [bump, h, Prod.mk.eta, ite_true]
    ring
  · have hn : (p.1, x p.1) ≠ p := fun he => h (congrArg Prod.snd he)
    simp only [bump, hn, ite_false]
    ring

lemma one_sign (r : Vec U j → ℝ) (w : Fin j → U → ℝ) (p : Fin j × U)
    (hw : |w p.1 p.2| ≤ 1) :
    ∃ v : ℝ, (v = 1 ∨ v = -1) ∧ |ip r (rect w)| ≤ |ip r (rect (bump w p v))| := by
  let a := ip r (rect (bump w p 1))
  let b := ip r (rect (bump w p (-1)))
  let t := (1 + w p.1 p.2)/2
  let s := (1 - w p.1 p.2)/2
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  have ht : 0 ≤ t := by unfold t; linarith
  have hs : 0 ≤ s := by unfold s; linarith
  have ht' : t + s = 1 := by unfold t s; ring
  have h : |ip r (rect w)| ≤ t * |a| + s * |b| := by
    rw [bump_ip r w p]
    change |t*a+s*b| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
  rcases le_total |b| |a| with hb | ha
  · refine ⟨1, Or.inl rfl, h.trans ?_⟩
    calc
      _ ≤ t * |a| + s * |a| := add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hs)
      _ = |a| := by rw [← add_mul, ht', one_mul]
  · refine ⟨-1, Or.inr rfl, h.trans ?_⟩
    calc
      _ ≤ t * |b| + s * |b| := add_le_add (mul_le_mul_of_nonneg_left ha ht) le_rfl
      _ = |b| := by rw [← add_mul, ht', one_mul]

lemma signs_aux (r : Vec U j → ℝ) (w : Fin j → U → ℝ)
    (hw : ∀ i x, |w i x| ≤ 1) (s : Finset (Fin j × U)) :
    ∃ v : Fin j → U → ℝ, (∀ i x, |v i x| ≤ 1) ∧
      (∀ p ∈ s, v p.1 p.2 = 1 ∨ v p.1 p.2 = -1) ∧ |ip r (rect w)| ≤ |ip r (rect v)| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, by simp, le_rfl⟩
  | @insert p s _ ih =>
    obtain ⟨v,hv,hs,h⟩ := ih
    obtain ⟨a,ha,h'⟩ := one_sign r v p (hv _ _)
    refine ⟨bump v p a, ?_, ?_, h.trans h'⟩
    · intro i x
      unfold bump
      split
      · rcases ha with rfl | rfl <;> norm_num
      · exact hv i x
    · intro q hq
      by_cases he : q = p
      · subst q
        simpa only [bump, Prod.mk.eta, ite_true] using ha
      · simpa only [bump, Prod.mk.eta, he, ite_false] using
          hs q (mem_insert.mp hq |>.resolve_left he)

lemma sign_violation {r : Vec U j → ℝ} {δ : ℝ} (h : ¬ cutSmall r δ) :
    ∃ w : Fin j → U → ℝ, (∀ i x, w i x = 1 ∨ w i x = -1) ∧ δ < |ip r (rect w)| := by
  unfold cutSmall at h
  push Not at h
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨v,_,hv,h'⟩ := signs_aux r w hw univ
  exact ⟨v, fun i x => hv (i,x) (mem_univ _), h.trans_le h'⟩

def colors (j : ℕ) := Fintype.card (Fin j → Bool)

lemma colors_pos (j : ℕ) : 0 < colors j := by
  unfold colors
  exact Fintype.card_pos

omit [Fintype U] in
lemma encode {c : U → ℕ} (hc : simple c n) (w : Fin j → U → ℝ)
    (hw : ∀ i x, w i x = 1 ∨ w i x = -1) :
    ∃ d : U → ℕ, simple d (n * colors j) ∧ refines d c ∧
      ∀ x y : Vec U j, labelVec d x = labelVec d y → rect w x = rect w y := by
  let v : U → Fin n × (Fin j → Bool) := fun x => (⟨c x,hc x⟩, fun i => decide (w i x = 1))
  let e := Fintype.equivFin (Fin n × (Fin j → Bool))
  let d := fun x => (e (v x)).val
  have he : ∀ x y, d x = d y → v x = v y := fun x y h => e.injective (Fin.ext h)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x
    refine (e (v x)).isLt.trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    rfl
  · intro x y h
    exact congrArg (fun z => z.1.val) (he x y h)
  · intro x y h
    refine prod_congr rfl fun i _ => ?_
    have h' : decide (w i (x i) = 1) = decide (w i (y i) = 1) :=
      congrArg (fun z => z.2 i) (he _ _ (congrFun h i))
    rcases hw i (x i) with hx | hx <;> rcases hw i (y i) with hy | hy <;>
      first | exact hx.trans hy.symm | norm_num [hx,hy] at h'

variable [Nonempty U]

lemma rect_sq (w : Fin j → U → ℝ) (hw : ∀ i x, w i x = 1 ∨ w i x = -1) :
    sq (rect w) = 1 := by
  unfold sq
  refine Eq.trans ?_ (Fintype.expect_const (ι := Vec U j) (1:ℝ))
  apply expect_congr rfl
  intro x _
  rw [rect, ← Finset.prod_pow]
  apply prod_eq_one
  intro i _
  rcases hw i (x i) with h|h <;> norm_num [h]

lemma refine_step {c : U → ℕ} (hc : simple c n) (h : Vec U j → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (bad : ¬ cutSmall (h - proj (labelVec c) h) δ) :
    ∃ d : U → ℕ, simple d (n * colors j) ∧ refines d c ∧
      sq (h - proj (labelVec d) h) + δ^2 < sq (h - proj (labelVec c) h) := by
  obtain ⟨w,hw,hw'⟩ := sign_violation bad
  obtain ⟨d,hd,hdc,hdw⟩ := encode hc w hw
  refine ⟨d,hd,hdc,?_⟩
  have hi : ip (h - proj (labelVec c) h) (rect w) =
      ip (proj (labelVec d) h - proj (labelVec c) h) (rect w) := by
    rw [ip_sub_left, ip_sub_left, proj_swap (labelVec d), proj_of_constant _ _ hdw]
  rw [hi] at hw'
  rw [← proj_energy (labelVec_refines hdc j)]
  refine add_lt_add_right ?_ _
  have h1 := pow_lt_pow_left₀ hw' hδ.le (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at h1
  have h2 := ip_sq_le (proj (labelVec d) h - proj (labelVec c) h) (rect w)
  rw [rect_sq w hw, mul_one] at h2
  exact h1.trans_le h2

lemma iterate (k : ℕ) {c : U → ℕ} (hc : simple c n) (h : Vec U j → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hk : sq (h - proj (labelVec c) h) ≤ (k:ℝ) * δ^2) :
    ∃ d : U → ℕ, simple d (n * (colors j)^k) ∧ refines d c ∧
      cutSmall (h - proj (labelVec d) h) δ := by
  induction k generalizing n c with
  | zero =>
    refine ⟨c, by simpa using hc, fun _ _ h => h, ?_⟩
    by_contra bad
    obtain ⟨d,_,_,hd⟩ := refine_step hc h hδ bad
    norm_num at hk
    linarith only [hd,hk,sq_fn_nonneg (h - proj (labelVec d) h), sq_nonneg δ]
  | succ k ih =>
    by_cases good : cutSmall (h - proj (labelVec c) h) δ
    · refine ⟨c, ?_, fun _ _ h => h, good⟩
      exact fun x => (hc x).trans_le (Nat.le_mul_of_pos_right n (pow_pos (colors_pos j) _))
    obtain ⟨d,hd,hdc,hd'⟩ := refine_step hc h hδ good
    have hdk : sq (h - proj (labelVec d) h) ≤ (k:ℝ) * δ^2 := by
      rw [Nat.cast_succ] at hk
      linarith only [hd',hk]
    obtain ⟨e,he,hed,good'⟩ := ih hd hdk
    rw [pow_succ', ← mul_assoc]
    exact ⟨e,he,fun x y hxy => hdc x y (hed _ _ hxy),good'⟩

end Weak

theorem weak_regular (j n : ℕ) {R δ : ℝ} (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (U : Type) [Fintype U] [Nonempty U] (c : U → ℕ),
      simple c n → ∀ h : Vec U j → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ R) →
      ∃ d : U → ℕ, simple d b ∧ refines d c ∧ cutSmall (h - proj (labelVec d) h) δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (R^2/δ^2)
  have hk' : R^2 ≤ (k:ℝ) * δ^2 := ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hk).le
  refine ⟨n * Weak.colors j ^ k + 1, Nat.succ_pos _, ?_⟩
  intro U _ _ c hc h hh
  have h1 : sq (h - proj (labelVec c) h) ≤ (k:ℝ) * δ^2 := by
    refine (proj_sq_error_le _ _).trans (le_trans ?_ hk')
    exact expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (hh x).1 (hh x).2 _
  obtain ⟨d,hd,hdc,hsmall⟩ := Weak.iterate k hc h hδ h1
  exact ⟨d,fun x => Nat.lt_succ_of_lt (hd x),hdc,hsmall⟩

end GN01BoundedBend
end
end

/-! ## WeakClip -/
section
/-! The bounded rectangle approximation also controls the square norm
when the tested nonnegative kernel has a bounded fourth moment. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend
namespace Weak

variable {V W : Type} [Fintype V] [DecidableEq W] {R : ℝ}

def clip (R : ℝ) (f : V → ℝ) (x : V) : ℝ := min (f x) R

omit [Fintype V] in
lemma clip_range (hR : 0 < R) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ clip R f x ∧ clip R f x ≤ R :=
  ⟨le_min (hf x) hR.le, min_le_right _ _⟩

lemma tail_bound (hR : 0 < R) (f : V → ℝ) :
    R^2 * sq (f - clip R f) ≤ 𝔼 x, (f x)^4 := by
  rw [sq, mul_expect]
  apply expect_le_expect
  intro x _
  rw [Pi.sub_apply, clip]
  rcases le_total (f x) R with h | h
  · rw [min_eq_left h, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · rw [min_eq_right h]
    have h1 : 0 ≤ f x - R := sub_nonneg.mpr h
    have h2 : f x - R ≤ f x := sub_le_self _ hR.le
    calc
      R^2 * (f x - R)^2 ≤ (f x)^2 * (f x)^2 := by gcongr
      _ = (f x)^4 := by ring

lemma clipped_ip (c : V → W) (f : V → ℝ) (R : ℝ) :
    sq (clip R f - proj c (clip R f)) ≤ ip f (clip R f - proj c (clip R f)) := by
  let h := clip R f
  have orth : ip (proj c h) (h - proj c h) = 0 := by
    rw [ip_sub_right, ← ip_proj_both c h h, sub_self]
  change sq (h - proj c h) ≤ ip f (h - proj c h)
  rw [← ip_self, ip_sub_left, orth, sub_zero]
  apply expect_le_expect
  intro x _
  simp only [Pi.sub_apply]
  rcases le_total (f x) R with hx | hx
  · rw [show h x = f x from min_eq_left hx]
  · have hp : proj c h x ≤ R :=
      expect_le (cell_nonempty c x) fun y _ => min_le_right _ _
    rw [show h x = R from min_eq_right hx]
    exact mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hp)

lemma residual_bound (c : V → W) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ R) (x : V) :
    |(h - proj c h) x| ≤ R := by
  have h1 : 0 ≤ proj c h x := expect_nonneg fun y _ => (hh y).1
  have h2 : proj c h x ≤ R := expect_le (cell_nonempty c x) fun y _ => (hh y).2
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith only [h1,h2,(hh x).1,(hh x).2]

lemma sq_triangle (f g h : V → ℝ) : sq (f - h) ≤ 2 * sq (f - g) + 2 * sq (g - h) := by
  unfold sq
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  simp only [Pi.sub_apply]
  nlinarith only [sq_nonneg (f x - 2 * g x + h x)]

lemma cut_scale {U : Type} [Fintype U] {j : ℕ} {r : Vec U j → ℝ} {δ : ℝ} (hR : 0 < R)
    (hr : cutSmall r (δ * R)) : cutSmall (fun x => r x / R) δ := by
  intro w hw
  simp_rw [div_mul_eq_mul_div, ← expect_div, abs_div, abs_of_pos hR]
  exact (div_le_iff₀ hR).mpr (hr w hw)

lemma clip_size {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ M ≤ R^2 * (ε/4) := by
  let R := 1 + M / (ε/4)
  have h1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le h1
  refine ⟨R,hR, (div_le_iff₀ (by positivity : 0 < ε/4)).mp ?_⟩
  have h2 : M / (ε/4) ≤ R := le_add_of_nonneg_left zero_le_one
  exact h2.trans (by nlinarith only [h1,hR])

end Weak

theorem clip_regular (j n : ℕ) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∃ b : ℕ, 1 ≤ b ∧
      ∀ (U : Type) [Fintype U] [Nonempty U] (c : U → ℕ), simple c n →
      ∀ f : Vec U j → ℝ, (∀ x, 0 ≤ f x) → (𝔼 x, f x ^ 4) ≤ M →
      (∀ g : Vec U j → ℝ, (∀ x, |g x| ≤ 1) → cutSmall g δ → |ip f g| ≤ η) →
      ∃ d : U → ℕ, simple d b ∧ refines d c ∧ sq (f - proj (labelVec d) f) ≤ ε := by
  obtain ⟨R,hR,hsize⟩ := Weak.clip_size hM hε
  refine ⟨(ε/4)/R, by positivity, ?_⟩
  intro δ hδ
  obtain ⟨b,hb,hw⟩ := weak_regular j n hR (mul_pos hδ hR)
  refine ⟨b,hb,?_⟩
  intro U _ _ c hc f hf h4 htest
  let h := Weak.clip R f
  have hh : ∀ x, 0 ≤ h x ∧ h x ≤ R := Weak.clip_range hR hf
  obtain ⟨d,hd,hdc,hcut⟩ := hw U c hc h hh
  refine ⟨d,hd,hdc,?_⟩
  let D := labelVec (j := j) d
  let r := h - proj D h
  have hr : ∀ x, |r x / R| ≤ 1 := by
    intro x
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
    exact Weak.residual_bound D hh x
  have htest' := htest (fun x => r x / R) hr (Weak.cut_scale hR hcut)
  have hi : ip f r ≤ ε/4 := by
    have ht := le_trans (le_abs_self _) htest'
    simp only [ip, ← mul_div_assoc, ← expect_div] at ht
    exact (div_le_div_iff_of_pos_right hR).mp ht
  have htail : sq (f - h) ≤ ε/4 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < R^2)).mp
      ((Weak.tail_bound hR f).trans (h4.trans hsize))
  have he : sq (h - proj D h) ≤ ε/4 := (Weak.clipped_ip D f R).trans hi
  have hbest : sq (f - proj D f) ≤ sq (f - proj D h) :=
    proj_best fun x y hxy => proj_eq_of_eq D h hxy
  refine hbest.trans ((Weak.sq_triangle f h (proj D h)).trans ?_)
  linarith only [htail,he]

end GN01BoundedBend
end
end

/-! ## Balance -/
section
/-! Keep coarse colors while eliminating fine cells of small mass. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem balance (j n b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (U : Type) [Fintype U] [Nonempty U] (c d : U → ℕ),
      sized c n → simple d b → refines d c →
      ∀ f : Vec U j → ℝ, (∀ x, 0 ≤ f x) → (𝔼 x, f x^4) ≤ M →
      sq (f - proj (labelVec d) f) ≤ ε / 4 →
      ∃ e : U → ℕ, sized e B ∧ refines e c ∧ sq (f - proj (labelVec e) f) ≤ ε := by
  obtain ⟨R,hR,hclip⟩ := Weak.clip_size hM (by positivity : 0 < ε / 4)
  obtain ⟨B,hB⟩ := exists_nat_gt
    ((b : ℝ) * n + R^2 * ((j : ℝ) * b) / ((ε / 4) / 4))
  have hBn : b * n < B := by
    have h' : (b : ℝ) * n < B :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hB
    exact_mod_cast h'
  have hB₁ : 1 ≤ B :=
    (one_le_mul_of_one_le_of_one_le hb hn).trans hBn.le
  have hB₀ : 0 < (B : ℝ) := by exact_mod_cast hB₁
  have hscale : R^2 * ((j : ℝ) * ((b : ℝ) / B)) ≤ (ε / 4) / 4 := by
    have h' : R^2 * ((j : ℝ) * b) / ((ε / 4) / 4) ≤ B :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ (b : ℝ) * n)).trans hB.le
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hB₀, mul_comm _ (B : ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < (ε / 4) / 4)).mp h'
  refine ⟨B,hB₁,?_⟩
  intro U _ _ c d hc hd hdc f hf hfour herr
  obtain ⟨m,he,hec,hfix⟩ := Balance.move_small hn hBn hc hd hdc
  let e (x : U) := d (m x)
  let D := labelVec (j := j) d
  let g := proj D (Weak.clip R f)
  let w (x : Vec U j) := g (fun i => m (x i))
  have htail : sq (f - Weak.clip R f) ≤ (ε / 4) / 4 :=
    (mul_le_mul_iff_right₀ (by positivity : 0 < R^2)).mp
      ((Weak.tail_bound hR f).trans (hfour.trans hclip))
  have hgap : sq (proj D f - g) ≤ (ε / 4) / 4 := by
    have heq : proj D f - g = proj D (f - Weak.clip R f) := by
      funext x
      simp only [g, Pi.sub_apply, proj, expect_sub_distrib]
    rw [heq]
    exact (proj_sq_le D _).trans htail
  have hg : ∀ x, 0 ≤ g x ∧ g x ≤ R := by
    intro x
    exact ⟨proj_nonneg D (fun y => (Weak.clip_range hR hf y).1) x,
      expect_le (cell_nonempty D x) fun y _ => (Weak.clip_range hR hf y).2⟩
  have hmove : sq (g - w) ≤ (ε / 4) / 4 :=
    (Balance.changed_sq hd m hfix hg).trans hscale
  have hbest : sq (f - proj (labelVec e) f) ≤ sq (f - w) := by
    apply proj_best
    intro x y hxy
    exact proj_eq_of_eq D (Weak.clip R f) (x := fun i => m (x i))
      (y := fun i => m (y i)) hxy
  refine ⟨e,he,hec,hbest.trans ((Weak.sq_triangle f (proj D f) w).trans ?_)⟩
  change sq (f - proj D f) ≤ ε / 4 at herr
  linarith only [herr,hgap,hmove,Weak.sq_triangle (proj D f) g w]

end GN01BoundedBend
end
end

/-! ## WeakFamilyCore -/
section
/-! A single bounded, balanced refinement for finite families of event kernels. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem sized_zero (U : Type) [Fintype U] : sized (fun _ : U => 0) 1 := by
  refine ⟨fun _ => Nat.zero_lt_one, ?_⟩
  intro x
  simp [cell]

theorem sized.weaken {U : Type} [Fintype U] {n m : ℕ} {c : U → ℕ}
    (hc : sized c n) (hn : 1 ≤ n) (hnm : n ≤ m) : sized c m := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 1 / (m : ℝ) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn' (by exact_mod_cast hnm)
  exact ⟨fun x => (hc.1 x).trans_le hnm, fun x =>
    (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (Fintype.card U : ℝ))).trans (hc.2 x)⟩

namespace Weak

def EntropyInput : Prop :=
  ∀ (C j : ℕ), 1 ≤ C → 1 ≤ j → ∀ η : ℝ, 0 < η →
  ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
    ∀ (E : P → Prop) (g : Vec U j → ℝ), (∀ x, |g x| ≤ 1) →
      cutSmall g δ → |ip (sepK m a E j) g| ≤ η

theorem one_kernel (hcut : EntropyInput) (C j n : ℕ)
    (hC : 1 ≤ C) (hj : 1 ≤ j) (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B L : ℕ, 1 ≤ B ∧ ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
    ∀ c : U → ℕ, sized c n → ∀ E : P → Prop,
      ∃ d : U → ℕ, sized d B ∧ refines d c ∧
        sq (sepK m a E j - proj (labelVec d) (sepK m a E j)) ≤ ε := by
  have hM := zero_lt_one.trans_le (growth_one hC j)
  obtain ⟨η,hη,hweak⟩ := clip_regular j n hM (by positivity : 0 < ε / 4)
  obtain ⟨δ,hδ,L,hent⟩ := hcut C j hC hj η hη
  obtain ⟨b,hb,happrox⟩ := hweak δ hδ
  obtain ⟨B,hB,hbal⟩ := balance j n b hn hb hM he
  refine ⟨B, max L j, hB, ?_⟩
  intro N hN U P _ _ _ _ m a ha c hc E
  have hfour := ha.sep_four E hj ((le_max_right L j).trans hN)
  have hnn := ha.sep_nn E j
  have ht := hent N ((le_max_left L j).trans hN) U P m a ha E
  obtain ⟨d,hd,hdc,herr⟩ := happrox U c hc.1 _ hnn hfour ht
  exact hbal U c d hc hd hdc _ hnn hfour herr

theorem all_degrees (hcut : EntropyInput) (C J n : ℕ)
    (hC : 1 ≤ C) (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B L : ℕ, 1 ≤ B ∧ ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
    ∀ c : U → ℕ, sized c n → ∀ E : P → Prop,
      ∃ d : U → ℕ, sized d B ∧ refines d c ∧ ∀ j, 1 ≤ j → j ≤ J →
        sq (sepK m a E j - proj (labelVec d) (sepK m a E j)) ≤ ε := by
  induction J with
  | zero =>
    refine ⟨n,0,hn,?_⟩
    intro N _ U P _ _ _ _ m a _ c hc E
    exact ⟨c,hc,fun _ _ h => h,fun j hj hj' => by omega⟩
  | succ J ih =>
    obtain ⟨b,l,hb,hprev⟩ := ih
    obtain ⟨B,L,hB,hlast⟩ := one_kernel hcut C (J+1) b hC (Nat.succ_pos J) hb he
    refine ⟨B, max l L, hB, ?_⟩
    intro N hN U P _ _ _ _ m a ha c hc E
    obtain ⟨d,hd,hdc,hold⟩ := hprev N ((le_max_left l L).trans hN) U P m a ha c hc E
    obtain ⟨e,he',hed,hnew⟩ := hlast N ((le_max_right l L).trans hN) U P m a ha d hd E
    refine ⟨e,he',fun x y h => hdc x y (hed x y h),?_⟩
    intro j hj hjJ
    by_cases h : j = J+1
    · subst j
      exact hnew
    · exact (proj_refines_error_le (labelVec_refines hed j) _).trans
        (hold j hj (by omega))

theorem family_of_entropy (hcut : EntropyInput) (C J n r : ℕ)
    (hC : 1 ≤ C) (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B L : ℕ, 1 ≤ B ∧ ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
    ∀ c : U → ℕ, sized c n → ∀ E : Fin r → P → Prop,
      ∃ d : U → ℕ, sized d B ∧ refines d c ∧ ∀ i, ∀ j, 1 ≤ j → j ≤ J →
        sq (sepK m a (E i) j - proj (labelVec d) (sepK m a (E i) j)) ≤ ε := by
  induction r with
  | zero =>
    refine ⟨n,0,hn,?_⟩
    intro N _ U P _ _ _ _ m a _ c hc E
    exact ⟨c,hc,fun _ _ h => h,fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨b,l,hb,hprev⟩ := ih
    obtain ⟨B,L,hB,hlast⟩ := all_degrees hcut C J b hC hb he
    refine ⟨B, max l L, hB, ?_⟩
    intro N hN U P _ _ _ _ m a ha c hc E
    obtain ⟨d,hd,hdc,hold⟩ := hprev N ((le_max_left l L).trans hN) U P m a ha c hc
      (fun i => E i.castSucc)
    obtain ⟨e,he',hed,hnew⟩ := hlast N ((le_max_right l L).trans hN) U P m a ha d hd
      (E (Fin.last r))
    refine ⟨e,he',fun x y h => hdc x y (hed x y h),?_⟩
    intro i j hj hjJ
    by_cases h : i.val < r
    · let k : Fin r := ⟨i.val,h⟩
      have hi : k.castSucc = i := Fin.ext rfl
      rw [← hi]
      exact (proj_refines_error_le (labelVec_refines hed j) _).trans (hold k j hj hjJ)
    · have hi : i = Fin.last r := Fin.ext
        (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h))
      rw [hi]
      exact hnew j hj hjJ

end Weak

end GN01BoundedBend
end
end

/-! ## Edges -/
section
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

def LinearFamily {j s : ℕ} (E : Finset (Fin j → Fin s)) : Prop :=
  (∀ e ∈ E, Function.Injective e) ∧
  ∀ e ∈ E, ∀ d ∈ E, e ≠ d → ∀ i k, e i ∈ Set.range d → e k ∈ Set.range d → i = k

section Lines

variable {j p : ℕ} [Fact p.Prime]

/-- Sample an affine function at the first j field elements, tagging each value with
its coordinate to give a j-element edge in j disjoint blocks of size p. -/
def affineEdge (j : ℕ) (a : ZMod p × ZMod p) (i : Fin j) : Fin (j*p) :=
  finProdFinEquiv (i, ⟨(a.1 + a.2 * (i.val : ZMod p)).val, ZMod.val_lt _⟩)

lemma affineEdge_inj (a : ZMod p × ZMod p) :
    Function.Injective (affineEdge j a) := by
  intro i k h
  exact congrArg Prod.fst (finProdFinEquiv.injective h)

lemma affineEdge_overlap {a b : ZMod p × ZMod p} {i : Fin j}
    (h : affineEdge j a i ∈ Set.range (affineEdge j b)) :
    a.1 + a.2 * (i.val : ZMod p) = b.1 + b.2 * (i.val : ZMod p) := by
  obtain ⟨k, hk⟩ := h
  unfold affineEdge at hk
  replace hk := finProdFinEquiv.injective hk
  have hki : k = i := congrArg Prod.fst hk
  subst k
  have hv := congrArg (fun z : Fin j × Fin p => (z.2.val : ZMod p)) hk
  simpa only [ZMod.natCast_zmod_val] using hv.symm

lemma affineEdge_twice (hjp : j ≤ p) {a b : ZMod p × ZMod p} {i k : Fin j}
    (hik : i ≠ k) (hi : affineEdge j a i ∈ Set.range (affineEdge j b))
    (hk : affineEdge j a k ∈ Set.range (affineEdge j b)) : a = b := by
  have h₁ := affineEdge_overlap hi
  have h₂ := affineEdge_overlap hk
  have hne : (i.val : ZMod p) - (k.val : ZMod p) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hjp),
      ZMod.val_natCast_of_lt (k.isLt.trans_le hjp)] at hv
    exact hik (Fin.ext hv)
  have hz : (a.2 - b.2) * ((i.val : ZMod p) - (k.val : ZMod p)) = 0 := by
    linear_combination h₁ - h₂
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)
  rw [heq] at h₁
  exact Prod.ext (add_right_cancel h₁) heq

lemma affineEdge_params (hj : 2 ≤ j) (hjp : j ≤ p) :
    Function.Injective (affineEdge (p := p) j) := by
  intro a b h
  let i : Fin j := ⟨0, by omega⟩
  let k : Fin j := ⟨1, by omega⟩
  exact affineEdge_twice hjp (i := i) (k := k) (by simp [i,k])
    ⟨i, (congrFun h i).symm⟩ ⟨k, (congrFun h k).symm⟩

lemma affineEdge_linear (hjp : j ≤ p) :
    LinearFamily (univ.image (affineEdge (p := p) j)) := by
  constructor
  · intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact affineEdge_inj a
  · intro e he d hd hed i k hi hk
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp hd
    by_contra hne
    exact hed (congrArg (affineEdge j) (affineEdge_twice hjp hne hi hk))

end Lines

theorem many_edges {j : ℕ} (hj : 2 ≤ j) :
    ∀ N : ℕ, ∃ (s : ℕ) (E : Finset (Fin j → Fin s)),
      N ≤ s ∧ LinearFamily E ∧ s^2 ≤ j^2 * E.card := by
  intro N
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max j N)
  have : Fact p.Prime := ⟨hp⟩
  have hjp : j ≤ p := (le_max_left j N).trans hNp
  refine ⟨j*p, univ.image (affineEdge (p := p) j), ?_, affineEdge_linear hjp, ?_⟩
  · exact ((le_max_right j N).trans hNp).trans (Nat.le_mul_of_pos_left p (by omega))
  · rw [card_image_of_injective _ (affineEdge_params hj hjp), card_univ, Fintype.card_prod,
      ZMod.card, Nat.mul_pow, pow_two p]

section LinearCut
variable {U : Type} {j s : ℕ}

lemma LinearFamily.mono {E F : Finset (Fin j → Fin s)} (hE : LinearFamily E) (hF : F ⊆ E) :
    LinearFamily F :=
  ⟨fun e he => hE.1 e (hF he), fun e he d hd => hE.2 e (hF he) d (hF hd)⟩

/-- Exchange the labels on an edge with a separate vector of labels. -/
def edgeSwap (e : Fin j → Fin s) (z : Vec U s × Vec U j) : Vec U s × Vec U j :=
  (Function.extend e z.2 z.1, z.1 ∘ e)

lemma edgeSwap_inv {e : Fin j → Fin s} (he : Function.Injective e) :
    Function.Involutive (edgeSwap (U := U) e) := by
  rintro ⟨y, x⟩
  refine Prod.ext ?_ ?_ <;> funext i
  · change Function.extend e (y ∘ e) (Function.extend e x y) i = y i
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      exact he.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
  · exact he.extend_apply x y i

/-- Resampling all coordinates on any one edge preserves the uniform distribution. -/
lemma expect_extend [Fintype U] [Nonempty U] {e : Fin j → Fin s}
    (he : Function.Injective e) (f : Vec U s → ℝ) :
    (𝔼 y, f y) = 𝔼 y, 𝔼 x : Vec U j, f (Function.extend e x y) := by
  calc
    (𝔼 y, f y) = 𝔼 y, 𝔼 _x : Vec U j, f y := by simp_rw [Fintype.expect_const]
    _ = 𝔼 z : Vec U s × Vec U j, f z.1 :=
      (expect_product' univ univ (fun y _x => f y)).symm
    _ = 𝔼 z : Vec U s × Vec U j, f (Function.extend e z.2 z.1) := by
      symm
      exact Fintype.expect_equiv ((edgeSwap_inv he).toPerm _) _ _ (fun _ => rfl)
    _ = _ := expect_product' univ univ (fun y x => f (Function.extend e x y))

lemma expect_subtuple [Fintype U] [Nonempty U] {e : Fin j → Fin s}
    (he : Function.Injective e) (f : Vec U j → ℝ) :
    (𝔼 y : Vec U s, f (fun i => y (e i))) = 𝔼 x, f x := by
  rw [expect_extend he]
  simp only [he.extend_apply, Fintype.expect_const]

lemma edge_expect_prod [Fintype U] (f : Fin s → U → ℝ) :
    (𝔼 x : Vec U s, ∏ i, f i (x i)) = ∏ i, 𝔼 u, f i u := by
  simp only [Fintype.expect_eq_sum_div_card, Vec, Fintype.card_fun, Fintype.card_fin,
    ← Fintype.prod_sum (κ := fun _ => U) f, prod_div_distrib, prod_const, card_univ, Nat.cast_pow]

lemma edge_expect_restrict [Fintype U] [Nonempty U] (S : Finset (Fin s)) (a : U → ℝ) :
    (𝔼 x : Vec U s, ∏ i ∈ S, a (x i)) = (𝔼 u, a u) ^ S.card := by
  calc
    _ = 𝔼 x : Vec U s, ∏ i, (if i ∈ S then a (x i) else 1) := by
      exact expect_congr rfl (fun x _ => (prod_ite_mem_eq S (fun i => a (x i))).symm)
    _ = ∏ i, 𝔼 u, (if i ∈ S then a u else 1) := by
      exact edge_expect_prod (fun i u => if i ∈ S then a u else 1)
    _ = ∏ i, (if i ∈ S then (𝔼 u, a u) else 1) := by
      refine prod_congr rfl ?_
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by rw [prod_ite_mem_eq S (fun _ => 𝔼 u, a u), prod_const]

lemma edge_prod_extend {e : Fin j → Fin s} (he : Function.Injective e)
    (a : U → ℝ) (x : Vec U j) (y : Vec U s) :
    (∏ i, a (Function.extend e x y i)) =
      (∏ i, a (x i)) * ∏ k ∈ (univ.image e)ᶜ, a (y k) := by
  rw [← prod_mul_prod_compl (univ.image e), prod_image he.injOn]
  simp only [he.extend_apply]
  congr 1
  refine prod_congr rfl ?_
  intro k hk
  have hn : ¬∃ i, e i = k := by simpa using hk
  rw [Function.extend_apply' _ _ _ hn]

/-- Marginal of a product weight on a subtuple. No normalization of a is needed. -/
theorem expect_subtuple_mul [Fintype U] [Nonempty U] {e : Fin j → Fin s}
    (he : Function.Injective e) (a : U → ℝ) (g : Vec U j → ℝ) :
    (𝔼 x : Vec U s, (∏ i, a (x i)) * g (fun i => x (e i))) =
      (𝔼 x : Vec U j, (∏ i, a (x i)) * g x) * (𝔼 u, a u) ^ (s-j) := by
  have hc : (𝔼 y : Vec U s, ∏ k ∈ (univ.image e)ᶜ, a (y k)) =
      (𝔼 u, a u) ^ (s-j) := by
    rw [edge_expect_restrict, card_compl, card_image_of_injective _ he, card_univ,
      Fintype.card_fin, Fintype.card_fin]
  rw [expect_extend he, ← hc, mul_comm, Fintype.expect_mul_expect]
  refine expect_congr rfl ?_
  intro y _
  refine expect_congr rfl ?_
  intro x _
  simp only [edge_prod_extend he, he.extend_apply]
  ring

lemma one_overlap_index {e d : Fin j → Fin s}
    (hne : e ≠ d) (h : ∀ i k, e i ∈ Set.range d → e k ∈ Set.range d → i = k) :
    ∃ i, ∀ k, e k ∈ Set.range d → k = i := by
  by_cases hm : ∃ i, e i ∈ Set.range d
  · obtain ⟨i, hi⟩ := hm
    exact ⟨i, fun k hk => h k i hk hi⟩
  · obtain ⟨i, _⟩ := Function.ne_iff.mp hne
    exact ⟨i, fun k hk => False.elim (hm ⟨k, hk⟩)⟩

lemma edge_unary {e d : Fin j → Fin s} (he : Function.Injective e)
    {i : Fin j} (hi : ∀ k, e k ∈ Set.range d → k = i) (y : Vec U s) (x : Vec U j) :
    (fun k => Function.extend e x y (d k)) =
      fun k => Function.extend e (fun _ => x i) y (d k) := by
  funext k
  by_cases hk : ∃ l, e l = d k
  · obtain ⟨l, hl⟩ := hk
    have hli := hi l ⟨k, hl.symm⟩
    rw [← hl, he.extend_apply, he.extend_apply, hli]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]

/-- Once labels off e are fixed, every other factor depends on at most one
coordinate of e. This also treats disjoint edges by absorbing a constant. -/
lemma linearized_rest {E : Finset (Fin j → Fin s)} (hE : LinearFamily E)
    {e : Fin j → Fin s} (he : e ∈ E) {g : Vec U j → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (y : Vec U s) (S : Finset (Fin j → Fin s)) (hS : S ⊆ E.erase e) :
    ∃ h : Fin j → U → ℝ, (∀ i u, |h i u| ≤ 1) ∧
      ∀ x : Vec U j, (∏ d ∈ S, g (fun k => Function.extend e x y (d k))) =
        ∏ i, h i (x i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 1, by simp, by simp⟩
  | @insert d S hd ih =>
    obtain ⟨hd', hS'⟩ := insert_subset_iff.mp hS
    obtain ⟨hne, hdE⟩ := mem_erase.mp hd'
    obtain ⟨i, hi⟩ := one_overlap_index hne.symm (hE.2 e he d hdE hne.symm)
    obtain ⟨h, hh, hx⟩ := ih hS'
    let u : U → ℝ := fun z => g (fun k => Function.extend e (fun _ => z) y (d k))
    refine ⟨fun l z => (if i = l then u z else 1) * h l z, ?_, ?_⟩
    · intro l z
      rw [abs_mul]
      have hu : |if i = l then u z else 1| ≤ 1 := by
        split
        · exact hg _
        · simp
      exact (mul_le_mul hu (hh l z) (abs_nonneg _) zero_le_one).trans (by simp)
    · intro x
      rw [prod_insert hd, hx, edge_unary (hE.1 e he) hi y x, prod_mul_distrib,
        prod_ite_eq, ite_eq_left (mem_univ i)]

theorem linear_cut [Fintype U] [Nonempty U] {E : Finset (Fin j → Fin s)}
    (hE : LinearFamily E) (hne : E.Nonempty) {g : Vec U j → ℝ} {δ : ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hc : cutSmall g δ) :
    |𝔼 x : Vec U s, ∏ e ∈ E, g (fun i => x (e i))| ≤ δ := by
  obtain ⟨e, he⟩ := hne
  rw [expect_extend (hE.1 e he)]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro y _
  obtain ⟨h, hh, hh'⟩ := linearized_rest hE he hg y (E.erase e) (Subset.refl _)
  refine le_trans (le_of_eq ?_) (hc h hh)
  congr 1
  refine expect_congr rfl ?_
  intro x _
  rw [← mul_prod_erase _ _ he, hh']
  simp only [(hE.1 e he).extend_apply]

end LinearCut

end GN01BoundedBend
end
end

/-! ## EdgesMGF -/
section
/-! Exponential moments of bounded tests placed on linear families. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U P : Type} {j s : ℕ}

def edgeSum (F : Finset (Fin j → Fin s)) (g : Vec U j → ℝ) (x : Vec U s) : ℝ :=
  ∑ e ∈ F, g (fun i => x (e i))

lemma edgeSum_le (F : Finset (Fin j → Fin s)) {g : Vec U j → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (x : Vec U s) : edgeSum F g x ≤ (F.card : ℝ) := by
  simpa [edgeSum] using (sum_le_sum (s := F) fun e _ =>
    (le_abs_self (g (fun i => x (e i)))).trans (hg _))

lemma edge_binomial (F : Finset (Fin j → Fin s)) (r b : ℝ) :
    (∑ S ∈ F.powerset, r ^ S.card * b ^ (F \ S).card) = (r + b) ^ F.card := by
  simpa only [prod_const] using (prod_add (fun _ => r) (fun _ => b) F).symm

lemma edge_exp_term {r v : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hv : |v| ≤ 1) :
    Real.exp (r*v) ≤ r*v + (1 + r^2) := by
  have hr : |r*v| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr₀]
    exact mul_le_of_le_one_right hr₀ hv
  have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hr.trans hr₁))).2
  have hp := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hp
  linarith

variable [Fintype U] [Nonempty U]

lemma linear_product_bound {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    {g : Vec U j → ℝ} {δ r b : ℝ} (hg : ∀ x, |g x| ≤ 1) (hc : cutSmall g δ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (𝔼 x : Vec U s, ∏ e ∈ F, (r * g (fun i => x (e i)) + b)) ≤
      b ^ F.card + δ * (r+b) ^ F.card := by
  simp_rw [fun x : Vec U s => prod_add (fun e => r * g (fun i => x (e i))) (fun _ => b) F]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ S ∈ F.powerset,
        ((0:ℝ) ^ S.card * b ^ (F \ S).card + δ * (r ^ S.card * b ^ (F \ S).card)) := by
      refine sum_le_sum ?_
      intro S hS
      simp_rw [prod_mul_distrib, prod_const, ← expect_mul, ← mul_expect]
      rcases S.eq_empty_or_nonempty with h | h
      · subst S
        simp only [card_empty, pow_zero, prod_empty, Fintype.expect_one, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · have hs := (le_abs_self _).trans (linear_cut (hF.mono (mem_powerset.mp hS)) h hg hc)
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (pow_nonneg hr S.card)) (pow_nonneg hb _)) ?_
        rw [zero_pow (card_pos.mpr h).ne', zero_mul, zero_add]
        exact le_of_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, edge_binomial, edge_binomial, zero_add]

theorem linear_mgf {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    {g : Vec U j → ℝ} {δ r : ℝ} (hg : ∀ x, |g x| ≤ 1) (hc : cutSmall g δ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (𝔼 x : Vec U s, Real.exp (r * edgeSum F g x)) ≤
      Real.exp (r^2 * F.card) + δ * (r+(1+r^2)) ^ F.card := by
  calc
    _ ≤ 𝔼 x : Vec U s, ∏ e ∈ F, (r * g (fun i => x (e i)) + (1+r^2)) := by
      refine expect_le_expect ?_
      intro x _
      rw [edgeSum, mul_sum, Real.exp_sum]
      exact prod_le_prod₀ (fun e _ => (Real.exp_pos _).le)
        (fun e _ => edge_exp_term hr hr₁ (hg _))
    _ ≤ (1+r^2) ^ F.card + δ * (r+(1+r^2)) ^ F.card :=
      linear_product_bound hF hg hc hδ hr (by positivity)
    _ ≤ _ := by
      rw [mul_comm (r^2) (F.card : ℝ), Real.exp_nat_mul]
      exact add_le_add_left (pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (r^2)) _) _

end GN01BoundedBend
end
end

/-! ## EdgesScale -/
section
/-! The sample size can be fixed *before* choosing the cut tolerance. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

lemma edge_scale_aux {q β : ℝ} (hq : 0 < q) (hb : 0 < β) (C : ℕ) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      3 * ((C : ℝ) * (s+1)) < β^2 * Real.exp (q * s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * (C : ℝ) / (β ^ 2 * q ^ 2))
  refine ⟨N+1, ?_⟩
  intro s hs
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hs'
  have hn : (N : ℝ) ≤ s := by exact_mod_cast (show N ≤ s by omega)
  have hl := (div_lt_iff₀ (by positivity : 0 < β ^ 2 * q ^ 2)).mp (hN.trans_le hn)
  have h₁ := mul_lt_mul_of_pos_right hl hs₀
  have h₂ : (q * s)^2 / 2 ≤ Real.exp (q * s) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (x := q * s) (by positivity) 2
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg β)
  have h₄ := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) C)
  linarith

theorem edge_select {C j : ℕ} (hC : 1 ≤ C) (hj : 2 ≤ j)
    {β : ℝ} (hb : 0 < β) (hb₁ : β ≤ 1) :
    ∃ (s : ℕ) (F : Finset (Fin j → Fin s)), j ≤ s ∧ LinearFamily F ∧
      3 * growth C s * Real.exp (2 * (β/4)^2 * F.card) <
        β^(s+1) * Real.exp (β/4 * β * F.card) := by
  have hc₀ : 0 < C := by omega
  have hj₀ : 0 < j := by omega
  let q := β^2 / (8 * (C : ℝ) * (j : ℝ)^2)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨N, hN⟩ := edge_scale_aux hq hb C
  obtain ⟨s, F, hs, hF, hcard⟩ := many_edges hj (max j N)
  have hjs := (le_max_left j N).trans hs
  have hlin := hN s ((le_max_right j N).trans hs)
  have hs₀ : 0 < s := by omega
  have hcs := Nat.le_mul_of_pos_left s hc₀
  have hcs₀ : C*s ≠ 0 := by omega
  have hcard' : (s : ℝ)^2 ≤ (j : ℝ)^2 * F.card := by exact_mod_cast hcard
  have hqE : ((C*s : ℕ) : ℝ) * (q * s) ≤ (β^2 / 8) * F.card := by
    calc
      _ = (β^2 / 8) * ((s : ℝ)^2 / (j : ℝ)^2) := by
        push_cast
        unfold q
        field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
        simpa only [mul_comm ((j : ℝ) ^ 2)] using hcard'
  refine ⟨s, F, hjs, hF, ?_⟩
  calc
    _ ≤ (3 * ((C : ℝ)*(s+1))) ^ (C*s) * Real.exp (2 * (β/4)^2 * F.card) := by
      rw [mul_pow, growth]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hcs₀) (by positivity))
        (Real.exp_pos _).le
    _ < (β^2 * Real.exp (q*s)) ^ (C*s) * Real.exp (2 * (β/4)^2 * F.card) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlin (by positivity) hcs₀) (Real.exp_pos _)
    _ = β^(2*(C*s)) *
        Real.exp (((C*s : ℕ) : ℝ)*(q * s) + 2 * (β/4)^2 * F.card) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
      exact mul_le_mul (pow_le_pow_of_le_one hb.le hb₁ (by omega))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

end GN01BoundedBend
end
end

/-! ## EdgesWeight -/
section
/-! Weighted sampling and the lower bound from a biased marginal. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U P : Type} {j s : ℕ}

def edgeW [Fintype U] (a : U → ℝ) (f : Vec U j → ℝ) : ℝ :=
  𝔼 x, (∏ i, a (x i)) * f x

def edgeTilt (F : Finset (Fin j → Fin s)) (g : Vec U j → ℝ) (r : ℝ)
    (x : Vec U s) : ℝ := Real.exp (r * edgeSum F g x)

variable [Fintype U]

lemma edge_mass_prod (a : U → ℝ) (j : ℕ) :
    mass (fun x : Vec U j => ∏ i, a (x i)) = mass a ^ j := by
  unfold mass
  rw [edge_expect_prod (fun _ : Fin j => a), prod_const, card_univ, Fintype.card_fin]

lemma edgeW_le {a : U → ℝ} (ha : ∀ u, 0 ≤ a u) {g : Vec U j → ℝ}
    (hg : ∀ x, |g x| ≤ 1) : edgeW a g ≤ mass a ^ j := by
  rw [← edge_mass_prod]
  exact expect_le_expect fun x _ => mul_le_of_le_one_right
    (prod_nonneg (fun _ _ => ha _)) ((le_abs_self _).trans (hg x))

lemma edgeW_total [Nonempty U] {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    (a : U → ℝ) (g : Vec U j → ℝ) :
    edgeW a (edgeSum F g) = (F.card : ℝ) * (edgeW a g * mass a ^ (s-j)) := by
  unfold edgeW edgeSum mass
  simp_rw [mul_sum, expect_sum_comm]
  exact (sum_congr (s₂ := F) rfl (fun e he => expect_subtuple_mul (hF.1 e he) a g)).trans
    (by rw [sum_const, nsmul_eq_mul])

lemma edge_weighted_jensen (w f : U → ℝ) (hw : ∀ u, 0 ≤ w u) (v : ℝ)
    (hb : v * mass w ≤ 𝔼 u, w u * f u) :
    mass w * Real.exp v ≤ 𝔼 u, w u * Real.exp (f u) := by
  have hl : mass w ≤ 𝔼 u, w u * (f u - v + 1) := by
    simp_rw [mul_add, mul_sub, mul_one, expect_add_distrib, expect_sub_distrib, ← expect_mul]
    unfold mass at *
    linarith
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos v).le).trans ?_
  rw [expect_mul]
  refine expect_le_expect ?_
  intro u _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw u)
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f u - v)) (Real.exp_pos v).le).trans ?_
  rw [← Real.exp_add, sub_add_cancel]

lemma edgeW_bias [Nonempty U] {F : Finset (Fin j → Fin s)} (hF : LinearFamily F) (hjs : j ≤ s)
    {a : U → ℝ} (ha : ∀ u, 0 ≤ a u) {g : Vec U j → ℝ}
    {r β : ℝ} (hr : 0 ≤ r) (hb : β * mass a ^ j ≤ edgeW a g) :
    mass a ^ s * Real.exp (r * β * F.card) ≤ edgeW a (edgeTilt F g r) := by
  rw [← edge_mass_prod]
  apply edge_weighted_jensen (fun x : Vec U s => ∏ i, a (x i))
    (fun x => r * edgeSum F g x) (fun x => prod_nonneg fun _ _ => ha _)
  have hn : 0 ≤ mass a := expect_nonneg fun u _ => ha u
  have hl := mul_le_mul_of_nonneg_right hb (pow_nonneg hn (s-j))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjs] at hl
  rw [edge_mass_prod]
  calc
    _ = r * ((F.card : ℝ) * (β * mass a ^ s)) := by ring
    _ ≤ r * ((F.card : ℝ) * (edgeW a g * mass a ^ (s-j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) hr
    _ = _ := by
      rw [← edgeW_total hF, edgeW, mul_expect]
      exact expect_congr rfl (fun x _ => by ring)

lemma edgeW_amplify [Nonempty U] {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    (hj : 1 ≤ j) (hjs : j ≤ s) {a : U → ℝ} (ha : ∀ u, 0 ≤ a u)
    {c : ℝ} (hc : 1 ≤ c) (hbound : mass a ≤ c) {g : Vec U j → ℝ}
    (hg : ∀ x, |g x| ≤ 1) {r β : ℝ} (hr : 0 ≤ r) (hb : 0 < β) (A : Prop) :
    β ^ s * Real.exp (r * β * F.card) * (ind A * edgeW a g - β * c ^ j) ≤
      c ^ j * edgeW a (edgeTilt F g r) := by
  have hn : 0 ≤ mass a := expect_nonneg fun u _ => ha u
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hpos : 0 ≤ edgeW a (edgeTilt F g r) :=
    expect_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => ha _) (Real.exp_pos _).le
  by_cases h : ind A * edgeW a g ≤ β * c ^ j
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (mul_nonneg (pow_nonneg hc₀.le _) hpos)
  have hA : A := by
    by_contra hf
    apply h
    simp only [ind, ite_eq_right hf, zero_mul]
    positivity
  have hInd : ind A = 1 := by simp [ind, hA]
  rw [hInd, one_mul] at h ⊢
  have hh := (not_le.mp h).le
  have hu := edgeW_le ha hg
  have hmc := pow_le_pow_left₀ hn hbound j
  have hbm : β ≤ mass a := by
    apply le_of_mul_le_mul_right _ (pow_pos hc₀ j)
    refine hh.trans (hu.trans ?_)
    calc
      mass a ^ j = mass a * mass a ^ (j-1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj]
      _ ≤ mass a * c ^ (j-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hbound _) hn
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (Nat.sub_le _ _)) hn
  have hJ := edgeW_bias hF hjs ha hr ((mul_le_mul_of_nonneg_left hmc hb.le).trans hh)
  have hJ' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbm s)
    (Real.exp_pos _).le).trans hJ
  rw [mul_comm (c^j)]
  exact mul_le_mul hJ' ((sub_le_self _ (by positivity)).trans (hu.trans hmc))
    (sub_nonneg.mpr hh) hpos

variable [Fintype P]

lemma edgeW_ip (a : P → U → ℝ) (E : P → Prop) (g : Vec U j → ℝ) :
    (𝔼 p, ind (E p) * edgeW (a p) g) = ip (fullK a E j) g := by
  simp only [ip, fullK, edgeW, mul_expect, expect_mul, mul_assoc]
  exact expect_comm _ _ _

lemma edgeW_lower [Nonempty U] [Nonempty P] {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    (hj : 1 ≤ j) (hjs : j ≤ s) {a : P → U → ℝ} (ha : ∀ p u, 0 ≤ a p u)
    {c : ℝ} (hc : 1 ≤ c) (hbound : ∀ p, mass (a p) ≤ c)
    {E : P → Prop} {g : Vec U j → ℝ} (hg : ∀ x, |g x| ≤ 1)
    {r β : ℝ} (hr : 0 ≤ r) (hb : 0 < β) (hh : 2 * β * c^j ≤ ip (fullK a E j) g) :
    β^(s+1) * Real.exp (r * β * F.card) ≤
      ip (fullK a (fun _ => True) s) (edgeTilt F g r) := by
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hm := expect_le_expect (s := univ) fun p _ =>
    edgeW_amplify hF hj hjs (ha p) hc (hbound p) hg hr hb (E p)
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, edgeW_ip, ← mul_expect] at hm
  rw [← edgeW_ip]
  simp only [ind_true, one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hc₀ j)
  refine le_trans ?_ hm
  calc
    _ = β ^ s * Real.exp (r * β * F.card) * (β * c ^ j) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end GN01BoundedBend
end
end

/-! ## EdgesBound -/
section
/-! Cauchy–Schwarz upper bound for weighted sampling. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U P : Type} [Fintype U] [Fintype P] {m : Mask U} {a : P → U → ℝ}
  {C N j s : ℕ}

lemma Side.edge_loss (h : Side m a C N) (E : P → Prop)
    (hj : 1 ≤ j) (hn : j ≤ N) {g : Vec U j → ℝ} {A : ℝ}
    (ha : 0 ≤ A) (hg : ∀ x, |g x| ≤ A) :
    |ip (fullK a E j) g - ip (sepK m a E j) g| ≤ tiny N * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.loss_le E hj hn) ha)
  rw [ip, ip, ← expect_sub_distrib, mass, expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  intro x _
  have hx := sub_nonneg.mpr (h.sep_le E j x)
  rw [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left (hg x) hx

lemma edge_bound_aux {v G A : ℝ} (hG : 1 ≤ G) (hA : 1 ≤ A)
    (h : v ^ 2 ≤ G * (2 * A ^ 2)) : v + 1 ≤ 3 * G * A := by
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hv : v ≤ 2 * G * A := by
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    calc
      G * (2 * A ^ 2) ≤ G * (2 * A ^ 2) * (2 * G) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have h₁ := one_le_mul_of_one_le_of_one_le hG hA
  linarith

lemma edge_tilt_sq [Nonempty U] {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    {g : Vec U j → ℝ} (hg : ∀ x, |g x| ≤ 1) {δ r : ℝ} (hc : cutSmall g δ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hr₁ : 2*r ≤ 1)
    (ht : δ * (2*r + (1 + (2*r)^2)) ^ F.card ≤ 1) :
    sq (edgeTilt F g r) ≤ 2 * Real.exp (2 * r^2 * F.card) ^ 2 := by
  have hmgf := linear_mgf hF hg hc hδ (by positivity) hr₁
  have h₁ : 1 ≤ Real.exp ((2*r)^2 * F.card) :=
    Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ = 𝔼 x, Real.exp ((2*r) * edgeSum F g x) := by
      refine expect_congr rfl ?_
      intro x _
      rw [edgeTilt, pow_two, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((2*r)^2 * F.card) + δ * (2*r + (1 + (2*r)^2)) ^ F.card := hmgf
    _ ≤ 2 * Real.exp ((2*r)^2 * F.card) := by linarith
    _ = _ := by
      rw [pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

theorem edge_upper [Nonempty U] (h : Side m a C N)
    {F : Finset (Fin j → Fin s)} (hF : LinearFamily F) (hs : 1 ≤ s) (hn : s ≤ N)
    {g : Vec U j → ℝ} (hg : ∀ x, |g x| ≤ 1) {δ r : ℝ} (hc : cutSmall g δ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hr₁ : 2*r ≤ 1)
    (ht : δ * (2*r + (1 + (2*r)^2)) ^ F.card ≤ 1)
    (htiny : tiny N * Real.exp (r * F.card) ≤ 1) :
    ip (fullK a (fun _ => True) s) (edgeTilt F g r) ≤
      3 * growth C s * Real.exp (2 * r^2 * F.card) := by
  have htilt : ∀ x, |edgeTilt F g r x| ≤ Real.exp (r * F.card) := by
    intro x
    rw [edgeTilt, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (edgeSum_le _ hg x) hr)
  have hl := (h.edge_loss (fun _ => True) hs hn (Real.exp_pos _).le htilt).trans htiny
  have hsq := edge_tilt_sq hF hg hc hδ hr hr₁ ht
  have hG := growth_one h.pos s
  have hu := (expect_mul_sq_le_sq_mul_sq univ
    (sepK m a (fun _ => True) s) (edgeTilt F g r)).trans
      (mul_le_mul (h.two s hs hn) hsq (expect_nonneg fun _ _ => sq_nonneg _)
        (zero_le_one.trans hG))
  have hv := edge_bound_aux hG (Real.one_le_exp_iff.mpr (by positivity)) hu
  refine le_trans ?_ hv
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hl))

end GN01BoundedBend
end
end

/-! ## EdgesEntropy -/
section
/-! Uniform control of the correlation with a bounded test of small rectangle norm. -/
open Finset Filter
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {U P : Type} [Fintype U] [Fintype P] {m : Mask U} {a : P → U → ℝ}
  {C N j s : ℕ}

lemma edge_unary_sq {g : Vec U 1 → ℝ} {δ : ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hc : cutSmall g δ) : sq g ≤ δ := by
  let h : Fin 1 → U → ℝ := fun _ u => g (fun _ => u)
  have hh : ∀ x : Vec U 1, (∏ i, h i (x i)) = g x := by
    intro x
    rw [Fin.prod_univ_one]
    exact congrArg g (funext fun i => congrArg x (Subsingleton.elim 0 i))
  have hb := hc h (fun _ _ => hg _)
  simp_rw [hh, ← pow_two] at hb
  exact (le_abs_self _).trans hb

lemma edge_unary_cut (h : Side m a C N) (hN : 1 ≤ N)
    {η : ℝ} (hη : 0 < η) (E : P → Prop) {g : Vec U 1 → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hc : cutSmall g (η^2 / growth C 1)) :
    |ip (sepK m a E 1) g| ≤ η := by
  have hG : 0 < growth C 1 := zero_lt_one.trans_le (growth_one h.pos _)
  refine abs_le_of_sq_le_sq ?_ hη.le
  refine (expect_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  refine (mul_le_mul (h.sep_sq E le_rfl hN) (edge_unary_sq hg hc)
    (expect_nonneg fun _ _ => sq_nonneg _) hG.le).trans ?_
  rw [mul_div_cancel₀ _ hG.ne']

lemma edge_neg_cut {g : Vec U j → ℝ} {δ : ℝ} (hc : cutSmall g δ) : cutSmall (-g) δ := by
  intro h hh
  simp only [Pi.neg_apply, neg_mul, expect_neg_distrib, abs_neg]
  exact hc h hh

lemma edge_entropy_one_side [Nonempty U] [Nonempty P]
    (h : Side m a C N) (hj : 1 ≤ j) {F : Finset (Fin j → Fin s)} (hF : LinearFamily F)
    (hjs : j ≤ s) (hsN : s ≤ N) {E : P → Prop} {g : Vec U j → ℝ}
    (hg : ∀ x, |g x| ≤ 1) {η β r δ : ℝ} (hc : cutSmall g δ)
    (hβ : 0 < β) (hr : 0 ≤ r) (hr₁ : 2*r ≤ 1) (hδ : 0 ≤ δ)
    (hη : 3 * β * (C : ℝ)^j ≤ η)
    (hgap : 3 * growth C s * Real.exp (2 * r^2 * F.card) <
      β^(s+1) * Real.exp (r * β * F.card))
    (ht : δ * (2*r + (1 + (2*r)^2)) ^ F.card ≤ 1)
    (htiny : tiny N * Real.exp (r * F.card) ≤ 1) (htiny' : tiny N ≤ β * (C : ℝ)^j) :
    ip (sepK m a E j) g ≤ η := by
  by_contra! he
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast h.pos
  have hl := h.edge_loss E hj (hjs.trans hsN) zero_le_one hg
  rw [mul_one] at hl
  have hfull : 2 * β * (C : ℝ)^j ≤ ip (fullK a E j) g := by
    linarith [(abs_le.mp hl).1]
  exact hgap.not_ge ((edgeW_lower hF hj hjs h.nn hC h.bound hg hr hβ hfull).trans
    (edge_upper h hF (hj.trans hjs) hsN hg hc hδ hr hr₁ ht htiny))

/-- Finite uniform entropy estimate. First choose a fixed family of test edges,
then make the cut tolerance small and the error index large. No power of the
sample size appears in the requested moment order other than that size itself. -/
theorem entropy_cut (C j : ℕ) (hC : 1 ≤ C) (hj : 1 ≤ j) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
      ∀ (E : P → Prop) (g : Vec U j → ℝ), (∀ x, |g x| ≤ 1) → cutSmall g δ →
        |ip (sepK m a E j) g| ≤ η := by
  by_cases hj₁ : j = 1
  · subst j
    have hG : 0 < growth C 1 := zero_lt_one.trans_le (growth_one hC _)
    refine ⟨η^2 / growth C 1, by positivity, 1, ?_⟩
    intro N hN U P _ _ _ _ m a h E g hg hc
    exact edge_unary_cut h hN hη E hg hc
  have hc₀ : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  let β := min 1 (η / (3 * (C : ℝ)^j))
  have hb : 0 < β := by unfold β; positivity
  have hb₁ : β ≤ 1 := min_le_left _ _
  have hη' : 3 * β * (C : ℝ)^j ≤ η := by
    have ha : β ≤ η / (3 * (C : ℝ)^j) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp ha]
  obtain ⟨s, F, hjs, hF, hgap⟩ := edge_select hC (show 2 ≤ j by omega) hb hb₁
  let r := β/4
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : 2*r ≤ 1 := by unfold r; linarith
  let d := (2*r + (1 + (2*r)^2)) ^ F.card
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp
    (tiny_small (by positivity : 0 < 1 / Real.exp (r * F.card)))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp
    (tiny_small (by positivity : 0 < β * (C : ℝ)^j))
  refine ⟨1 / d, by positivity, max s (max L₁ L₂), ?_⟩
  intro N hN U P _ _ _ _ m a h E g hg hc
  have hsN : s ≤ N := by omega
  have h₁ : tiny N * Real.exp (r * F.card) ≤ 1 :=
    (le_div_iff₀ (Real.exp_pos _)).mp (hL₁ N (by omega))
  have h₂ := hL₂ N (by omega)
  have ht : 1 / d * d ≤ 1 := (div_mul_cancel₀ _ hd.ne').le
  have hδ : 0 ≤ 1 / d := by positivity
  refine abs_le.mpr ⟨?_, edge_entropy_one_side h hj hF hjs hsN hg hc hb hr hr₁ hδ
    hη' hgap ht h₁ h₂⟩
  have hn : ∀ x, |(-g) x| ≤ 1 := by simpa using hg
  have hneg := edge_entropy_one_side (E := E) h hj hF hjs hsN hn (edge_neg_cut hc) hb
    hr hr₁ hδ hη' hgap ht h₁ h₂
  simp only [ip, Pi.neg_apply, mul_neg, expect_neg_distrib] at hneg ⊢
  exact neg_le.mp hneg

end GN01BoundedBend
end
end

/-! ## WeakFamily -/
section
/-! Uniform balanced approximation for a finite family of event kernels. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem family (C J n r : ℕ) (hC : 1 ≤ C) (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∃ B L : ℕ, 1 ≤ B ∧ ∀ N ≥ L,
    ∀ (U P : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      (m : Mask U) (a : P → U → ℝ), Side m a C N →
    ∀ c : U → ℕ, sized c n → ∀ E : Fin r → P → Prop,
      ∃ d : U → ℕ, sized d B ∧ refines d c ∧ ∀ i, ∀ j, 1 ≤ j → j ≤ J →
        sq (sepK m a (E i) j - proj (labelVec d) (sepK m a (E i) j)) ≤ ε :=
  Weak.family_of_entropy entropy_cut C J n r hC hn he

end GN01BoundedBend
end
end

/-! ## ProjectionMoment -/
section
/-! Comparison of ordinary mixed moments with projected separated kernels. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {P Q U : Type} [Fintype U] [Fintype P] [Fintype Q] {j C N n : ℕ}
  {m : Mask U} {a : P → U → ℝ} {b : Q → U → ℝ} {z : P → Q → ℕ}

lemma mass_fullK (a : P → U → ℝ) (E : P → Prop) (j : ℕ) :
    mass (fullK a E j) = 𝔼 p, ind (E p) * mass (a p)^j := by
  unfold mass fullK
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun p _ => ?_
  rw [← Finset.mul_expect, Finset.expect_pow]
  rfl

theorem Side.mass_full (h : Side m a C N) (E : P → Prop) (j : ℕ) :
    mass (fullK a E j) ≤ (C : ℝ)^j := by
  rw [mass_fullK]
  rcases isEmpty_or_nonempty P with hp | hp
  · simp only [Finset.expect, univ_eq_empty, sum_empty, smul_zero]
    positivity
  refine Finset.expect_le univ_nonempty fun p _ => ?_
  have hm : 0 ≤ mass (a p) := Finset.expect_nonneg fun x _ => h.nn p x
  exact (mul_le_of_le_one_left (pow_nonneg hm _) (ind_le _)).trans
    (pow_le_pow_left₀ hm (h.bound p) _)

theorem Side.mass_sep (h : Side m a C N) (E : P → Prop) (j : ℕ) :
    mass (sepK m a E j) ≤ (C : ℝ)^j :=
  le_trans (Finset.expect_le_expect fun x _ => h.sep_le E j x) (h.mass_full E j)

lemma ip_abs_le_mass {f g : U → ℝ} {r : ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, |g x| ≤ r) :
    |ip f g| ≤ r * mass f := by
  unfold ip mass
  rw [Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro x _
  rw [abs_mul, abs_of_nonneg (hf x), mul_comm r]
  exact mul_le_mul_of_nonneg_left (hg x) (hf x)

theorem Side.mix_loss (h : Side m a C N) (E : P → Prop) (hj : 1 ≤ j) (hn : j ≤ N)
    {c : Fin j → U → ℕ} (hc : ∀ i, sized (c i) n) {g : Vec U j → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hmg : mass g ≤ (C : ℝ)^j) :
    |ip (fullK a E j - sepK m a E j) (proj (mixLabel c) g)| ≤
      (n : ℝ)^j * (C : ℝ)^j * tiny N := by
  refine le_trans (ip_abs_le_mass (r := (n : ℝ)^j * (C : ℝ)^j)
    (fun x => sub_nonneg.mpr (h.sep_le E j x)) ?_)
    (mul_le_mul_of_nonneg_left (h.loss_le E hj hn) (by positivity))
  intro x
  exact (proj_mix_bound hc hg x).trans (mul_le_mul_of_nonneg_left hmg (by positivity))

/-- Equation (9) with an explicit finite error, uniform over endpoint events. -/
theorem Joint.mix_moment (h : Joint m a b z C N) (E : P → Prop) (F : Q → Prop)
    (hj : 1 ≤ j) (hn : j ≤ N) {c : Fin j → U → ℕ} (hc : ∀ i, sized (c i) n) :
    |rectAvg E F (fun p q => ∏ i, lam (c i) (a p) (b q)) -
      ip (proj (mixLabel c) (sepK m a E j)) (sepK m b F j)| ≤
        (n : ℝ)^j * (C : ℝ)^j * (2 * tiny N) := by
  unfold rectAvg pairAvg
  rw [fullK_product]
  have ha := h.left.mix_loss E hj hn hc (h.right.full_nn F j) (h.right.mass_full F j)
  have hb := h.right.mix_loss F hj hn hc (h.left.sep_nn E j) (h.left.mass_sep E j)
  rw [ip_sub_left, ← proj_swap, ← proj_swap] at ha
  rw [ip_sub_left, ip_comm (fullK b F j), ip_comm (sepK m b F j)] at hb
  refine (abs_sub_le _ (ip (proj (mixLabel c) (sepK m a E j)) (fullK b F j)) _).trans ?_
  refine (add_le_add ha hb).trans_eq ?_
  ring

theorem Joint.lam_moment (h : Joint m a b z C N) (E : P → Prop) (F : Q → Prop)
    (hj : 1 ≤ j) (hn : j ≤ N) {c : U → ℕ} (hc : sized c n) :
    |rectAvg E F (fun p q => lam c (a p) (b q)^j) -
      ip (proj (labelVec c) (sepK m a E j)) (sepK m b F j)| ≤
        (n : ℝ)^j * (C : ℝ)^j * (2 * tiny N) := by
  simpa only [prod_const, card_univ, Fintype.card_fin, mixLabel_const] using
    h.mix_moment E F hj hn (c := fun _ => c) (fun _ => hc)

end GN01BoundedBend
end
end

/-! ## ProjectionFinal -/
section
/-! Uniform moment bounds and stability under refining a coloring. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

variable {P Q U : Type} [Fintype U] [Fintype P] [Fintype Q] {j C N n : ℕ}
  {m : Mask U} {a : P → U → ℝ} {b : Q → U → ℝ} {z : P → Q → ℕ}

def lamVar (c : U → ℕ) (a : P → U → ℝ) (b : Q → U → ℝ) (p : P) (q : Q) : ℝ :=
  lam c (a p) (b q)

theorem Joint.lam_nn (h : Joint m a b z C N) (c : U → ℕ) (p : P) (q : Q) :
    0 ≤ lamVar c a b p q :=
  Finset.expect_nonneg fun x _ => mul_nonneg (proj_nonneg c (h.left.nn p) x) (h.right.nn q x)

theorem Joint.mix_compare (h : Joint m a b z C N) (E : P → Prop) (F : Q → Prop)
    (hj : 1 ≤ j) (hn : j ≤ N) {c : U → ℕ} {d : Fin j → U → ℕ}
    (hd : ∀ i, sized (d i) n) (hr : ∀ i, refines (d i) c) :
    |rectAvg E F (fun p q => ∏ i, lamVar (d i) a b p q) -
      ip (sepK m a E j) (sepK m b F j)| ≤
        (n : ℝ)^j * (C : ℝ)^j * (2 * tiny N) +
          Real.sqrt (sq (sepK m a E j - proj (labelVec c) (sepK m a E j)) * growth C j) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (h.mix_moment E F hj hn hd) ?_)
  rw [abs_sub_comm, ← ip_sub_left]
  refine Real.abs_le_sqrt ((ip_sq_le _ _).trans ?_)
  exact mul_le_mul (proj_refines_error_le (mixLabel_refines_const hr) _)
    (h.right.sep_sq F hj hn) (sq_fn_nonneg _) (sq_fn_nonneg _)

theorem Joint.lam_compare (h : Joint m a b z C N) (E : P → Prop) (F : Q → Prop)
    (hj : 1 ≤ j) (hn : j ≤ N) {c : U → ℕ} (hc : sized c n) :
    |rectAvg E F (fun p q => ((z p q).descFactorial j : ℝ) - (lamVar c a b p q)^j)| ≤
      tiny N + (n : ℝ)^j * (C : ℝ)^j * (2 * tiny N) +
        Real.sqrt (sq (sepK m a E j - proj (labelVec c) (sepK m a E j)) * growth C j) := by
  have he := h.mix_compare E F hj hn (c := c) (d := fun _ => c)
    (fun _ => hc) (fun _ _ _ hxy => hxy)
  simp only [prod_const, card_univ, Fintype.card_fin] at he
  have hw (f g : P → Q → ℝ) : rectAvg E F (fun p q => f p q - g p q) =
      rectAvg E F f - rectAvg E F g := by
    simp only [rectAvg, pairAvg, mul_sub, Finset.expect_sub_distrib]
  rw [hw (fun p q => ((z p q).descFactorial j : ℝ)) (fun p q => (lamVar c a b p q)^j), add_assoc]
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add (h.pair j hj hn E F) he)

/-- Ordinary moments need no dependence on the partition except in the error term. -/
theorem Joint.lam_bound (h : Joint m a b z C N) (hj : 1 ≤ j) (hn : j ≤ N)
    {c : U → ℕ} (hc : sized c n) :
    pairAvg (fun p q => (lamVar c a b p q)^j) ≤
      growth C j + (n : ℝ)^j * (C : ℝ)^j * (2 * tiny N) := by
  have he := h.lam_moment (fun _ => True) (fun _ => True) hj hn hc
  simp only [rectAvg, ind_true, one_mul] at he
  have hbig : 0 ≤ growth C j := le_trans zero_le_one (growth_one h.left.pos _)
  have hi (f g : Vec U j → ℝ) (hf : sq f ≤ growth C j) (hg : sq g ≤ growth C j) :
      ip f g ≤ growth C j := by
    have hsq : (ip f g)^2 ≤ (growth C j)^2 := by
      rw [pow_two (growth C j)]
      exact (ip_sq_le _ _).trans (mul_le_mul hf hg (sq_fn_nonneg _) hbig)
    simpa only [Real.sqrt_sq hbig] using Real.le_sqrt_of_sq_le hsq
  exact (sub_le_iff_le_add'.mp (abs_le.mp he).2).trans
    (add_le_add_left (hi _ _ ((proj_sq_le _ _).trans (h.left.two j hj hn)) (h.right.two j hj hn)) _)

lemma pairAvg_sq_sub_proj (f g : P → Q → ℝ) :
    pairAvg (fun p q => (f p q - g p q)^2) =
      pairAvg (fun p q => (f p q)^2) - 2 * pairAvg (fun p q => f p q * g p q) +
        pairAvg (fun p q => (g p q)^2) := by
  simp only [pairAvg, sub_sq, mul_assoc, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.mul_expect]

/-- All three mixed projections refine the same coarse product partition. -/
theorem Joint.lam_variance (h : Joint m a b z C N) (hn : 2 ≤ N)
    {c d : U → ℕ} (hc : sized c n) (hd : sized d n) (hr : refines d c) :
    pairAvg (fun p q => (lamVar c a b p q - lamVar d a b p q)^2) ≤
      4 * ((n : ℝ)^2 * (C : ℝ)^2 * (2 * tiny N) +
        Real.sqrt (sq (sepK m a (fun _ => True) 2 -
          proj (labelVec c) (sepK m a (fun _ => True) 2)) * growth C 2)) := by
  have hrfl : refines c c := fun _ _ hxy => hxy
  have hcc := h.mix_compare (fun _ => True) (fun _ => True) (by decide) hn (c := c)
    (d := fun _ => c) (fun _ => hc) (fun _ => hrfl)
  have hdd := h.mix_compare (fun _ => True) (fun _ => True) (by decide) hn (c := c)
    (d := fun _ => d) (fun _ => hd) (fun _ => hr)
  have hcd := h.mix_compare (fun _ => True) (fun _ => True) (by decide) hn (c := c)
    (d := ![c,d]) (by intro i; fin_cases i; exact hc; exact hd)
    (by intro i; fin_cases i; exact hrfl; exact hr)
  simp only [prod_const, card_univ, Fintype.card_fin, rectAvg, ind_true, one_mul] at hcc hdd
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rectAvg,
    ind_true, one_mul] at hcd
  rw [pairAvg_sq_sub_proj (lamVar c a b) (lamVar d a b)]
  linarith only [(abs_le.mp hcc).2, (abs_le.mp hdd).2, (abs_le.mp hcd).1]

end GN01BoundedBend
end
end

/-! ## ProjectionWindow -/
section
/-! A finite union of rectangles on which the coarse intensity is bounded.
Round the left cell averages down to multiples of 1/C. The estimates use
the averages multiplied by C, so the construction needs no division. -/
open Finset
open scoped BigOperators
noncomputable section
namespace GN01BoundedBend

def windowCount (n C : ℕ) := (n * C^2 + 1)^n

theorem windowCount_pos (n C : ℕ) : 0 < windowCount n C := by
  unfold windowCount
  positivity

variable {P Q U : Type} [Fintype U] [Fintype P] [Fintype Q] {C N n : ℕ}
  {m : Mask U} {a : P → U → ℝ} {b : Q → U → ℝ} {z : P → Q → ℕ}

namespace Window

def encode (n C : ℕ) : (Fin n → Fin (n * C^2 + 1)) ≃ Fin (windowCount n C) :=
  Fintype.equivFinOfCardEq (by simp [windowCount])

def record (n C : ℕ) (c : U → ℕ) (f : U → ℝ) : Fin (windowCount n C) :=
  encode n C fun i =>
    ⟨min ⌊(C : ℝ) * (𝔼 x ∈ univ with c x = i.val, f x)⌋₊ (n * C^2),
      Nat.lt_succ_of_le (min_le_right _ _)⟩

def entry {c : U → ℕ} (hc : sized c n) (r : Fin (windowCount n C)) (x : U) : ℝ :=
  ((encode n C).symm r ⟨c x, hc.1 x⟩).val

lemma entry_record (h : Side m a C N) {c : U → ℕ} (hc : sized c n) (p : P) (x : U) :
    entry hc (record n C c (a p)) x = (⌊(C : ℝ) * proj c (a p) x⌋₊ : ℝ) := by
  have hu : proj c (a p) x ≤ (n : ℝ) * C :=
    (proj_le_of_card_le c (h.nn p) x (sized_card_le hc x)).trans
      (mul_le_mul_of_nonneg_left (h.bound p) (by positivity))
  have hf : ⌊(C : ℝ) * proj c (a p) x⌋₊ ≤ n * C^2 := by
    apply Nat.floor_le_of_le
    push_cast
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg C)).trans_eq (by ring)
  unfold entry record
  rw [Equiv.symm_apply_apply]
  change ((min ⌊(C : ℝ) * proj c (a p) x⌋₊ (n * C^2) : ℕ) : ℝ) = _
  rw [min_eq_left hf]

lemma intensity (h : Joint m a b z C N) {c : U → ℕ} (hc : sized c n) (p : P) (q : Q) :
    (C : ℝ) * lamVar c a b p q - C ≤ ip (entry hc (record n C c (a p))) (b q) ∧
      ip (entry hc (record n C c (a p))) (b q) ≤ (C : ℝ) * lamVar c a b p q := by
  have hn : ∀ x, 0 ≤ (C : ℝ) * proj c (a p) x :=
    fun x => mul_nonneg (Nat.cast_nonneg C) (proj_nonneg c (h.left.nn p) x)
  constructor
  · refine (sub_le_sub_left (h.right.bound q) _).trans ?_
    unfold lamVar lam ip mass
    rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [entry_record h.left hc p x, ← mul_assoc, ← sub_one_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr
      (Nat.lt_floor_add_one _).le) (h.right.nn q x)
  · unfold lamVar lam ip
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [entry_record h.left hc p x, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (hn x)) (h.right.nn q x)

lemma mean [Nonempty P] [Nonempty Q] {T D : ℝ} {f w : P → Q → ℝ}
    (hd : 0 < D) (ht : 2*D + 1 ≤ T) (hf : pairAvg f ≤ D)
    (hw : ∀ p q, T - 1 ≤ f p q + (T - 1) * w p q) : 1/2 ≤ pairAvg w := by
  have hm : T - 1 ≤ pairAvg f + (T - 1) * pairAvg w := by
    unfold pairAvg
    simp only [Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.le_expect univ_nonempty fun p _ =>
      Finset.le_expect univ_nonempty fun q _ => hw p q
  apply le_of_mul_le_mul_left _ (show 0 < T - 1 by linarith)
  linarith

end Window

theorem Joint.window [Nonempty P] [Nonempty Q] (h : Joint m a b z C N)
    {c : U → ℕ} (hc : sized c n) {T : ℝ} (hT : 2 * (growth C 1 + 1) + 1 ≤ T)
    (hmean : pairAvg (lamVar c a b) ≤ growth C 1 + 1) :
    ∃ (w : P → Q → ℝ) (E : Fin (windowCount n C) → P → Prop)
      (F : Fin (windowCount n C) → Q → Prop),
      (∀ p q, 0 ≤ w p q ∧ w p q ≤ 1) ∧
      1/2 ≤ pairAvg w ∧
      (∀ p q, 0 < w p q → lamVar c a b p q ≤ T) ∧
      (∀ p q, w p q = ∑ i, ind (E i p) * ind (F i q)) := by
  classical
  let r := fun p => Window.record n C c (a p)
  let E := fun i p => r p = i
  let F := fun (i : Fin (windowCount n C)) (q : Q) =>
    ip (Window.entry hc i) (b q) ≤ (C : ℝ) * (T - 1)
  let w := fun p q => ind (F (r p) q)
  have hC : 0 < (C : ℝ) := by exact_mod_cast h.left.pos
  have hp : 0 < growth C 1 + 1 := by linarith only [growth_one h.left.pos 1]
  refine ⟨w, E, F, fun p q => ⟨ind_nonneg _, ind_le _⟩, ?_, ?_, ?_⟩
  · refine Window.mean hp hT hmean fun p q => ?_
    by_cases ht : F (r p) q
    · have hw : w p q = 1 := by simp [w, ht]
      rw [hw, mul_one]
      exact le_add_of_nonneg_left (h.lam_nn c p q)
    · have hw : w p q = 0 := by simp [w, ht]
      rw [hw, mul_zero, add_zero]
      apply le_of_mul_le_mul_left _ hC
      exact (not_le.mp ht).le.trans (Window.intensity h hc p q).2
  · intro p q hw
    have ht : F (r p) q := by
      by_contra hn
      simp [w, hn] at hw
    have he := (Window.intensity h hc p q).1.trans ht
    apply le_of_mul_le_mul_left _ hC
    linarith only [he]
  · intro p q
    rw [Finset.sum_eq_single (r p)]
    · simp [E, w]
    · intro i _ hi
      simp [E, Ne.symm hi]
    · simp

theorem window_bound {r : ℕ} {w : P → Q → ℝ} {E : Fin r → P → Prop}
    {F : Fin r → Q → Prop} {g : P → Q → ℝ} {ε : ℝ}
    (hw : ∀ p q, w p q = ∑ i, ind (E i p) * ind (F i q))
    (he : ∀ i, |rectAvg (E i) (F i) g| ≤ ε) :
    |pairAvg (fun p q => w p q * g p q)| ≤ (r : ℝ) * ε := by
  have heq : pairAvg (fun p q => w p q * g p q) = ∑ i, rectAvg (E i) (F i) g := by
    simp only [pairAvg, rectAvg, hw, Finset.sum_mul, Finset.expect_sum_comm]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)

end GN01BoundedBend
end
end

/-! ## Uniform -/
section
/-! Choose the accuracy of a partition before its size bound is known. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

def err (n C j N : ℕ) : ℝ := (n:ℝ)^j * (C:ℝ)^j * (2*tiny N)

theorem all_small (J : ℕ) (p : ℕ → ℕ → Prop)
    (h : ∀ j, j ≤ J → ∀ᶠ N in atTop, p N j) :
    ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ J → p N j := by
  induction J with
  | zero =>
    filter_upwards [h 0 le_rfl] with N hN j hj
    simpa [Nat.eq_zero_of_le_zero hj] using hN
  | succ J ih =>
    filter_upwards [ih fun j hj => h j (Nat.le_succ_of_le hj), h (J+1) le_rfl]
      with N hN htop j hj
    rcases hj.eq_or_lt with rfl|hlt
    · exact htop
    · exact hN j (by omega)

theorem err_small (J n C : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j, j ≤ J → tiny N + err n C j N ≤ ε := by
  apply all_small J
  intro j _
  have hd : 0 < 1 + (n:ℝ)^j * (C:ℝ)^j * 2 := by positivity
  filter_upwards [tiny_small (div_pos he hd)] with N hN
  unfold err
  linarith only [(le_div_iff₀ hd).mp hN]

theorem growth_mono_j {C i j : ℕ} (hC : 1 ≤ C) (hij : i ≤ j) :
    growth C i ≤ growth C j := by
  unfold growth
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hh : 1 ≤ (C:ℝ)*(j+1) := one_le_mul_of_one_le_of_one_le hc (by simp)
  exact (pow_le_pow_left₀ (by positivity) (show (C:ℝ)*(i+1) ≤ (C:ℝ)*(j+1) by gcongr) _).trans
    (pow_le_pow_right₀ hh (Nat.mul_le_mul_left _ hij))

def acc (C J : ℕ) (ε : ℝ) : ℝ := ε^2 / growth C J

theorem acc_pos {C : ℕ} (hc : 1 ≤ C) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    0 < acc C J ε :=
  div_pos (pow_pos he _) (zero_lt_one.trans_le (growth_one hc J))

theorem sqrt_acc {C j J : ℕ} (hc : 1 ≤ C) (hj : j ≤ J) {ε a : ℝ}
    (he : 0 < ε) (ha : a ≤ acc C J ε) :
    Real.sqrt (a * growth C j) ≤ ε := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨he.le, ?_⟩
  have hg := zero_lt_one.trans_le (growth_one hc j)
  have hp := zero_lt_one.trans_le (growth_one hc J)
  exact (mul_le_mul ha (growth_mono_j hc hj) hg.le (acc_pos hc J he).le).trans_eq
    (div_mul_cancel₀ _ hp.ne')

variable {U P Q : Type} [Fintype U] [Fintype P] [Fintype Q] [Nonempty P] [Nonempty Q]
    {m : Mask U} {a : P → U → ℝ} {b : Q → U → ℝ} {z : P → Q → ℕ}
    {C N J n k r : ℕ} {w : P → Q → ℝ} {c d : U → ℕ}

def secondCap (C J : ℕ) : ℝ := growth C (2*J) + 1
def stepCap (C J : ℕ) (ε : ℝ) : ℝ := rad J (secondCap C J) ε / 8

lemma secondCap_pos (C J : ℕ) : 0 < secondCap C J := by
  unfold secondCap growth
  positivity

lemma stepCap_pos (C J : ℕ) {ε : ℝ} (he : 0 < ε) : 0 < stepCap C J ε :=
  div_pos (rad_pos J (secondCap_pos C J) he) (by norm_num)

omit [Nonempty P] [Nonempty Q] in
theorem Joint.lam_first (h : Joint m a b z C N) (hn : 1 ≤ N)
    (hc : sized c n) (her : tiny N + err n C 1 N ≤ 1) :
    pairAvg (lamVar c a b) ≤ growth C 1 + 1 := by
  have he : err n C 1 N ≤ 1 := le_trans (le_add_of_nonneg_left (tiny_pos N).le) her
  simpa only [pow_one] using (h.lam_bound (j:=1) le_rfl hn hc).trans
    (add_le_add le_rfl he)

theorem Joint.stability (h : Joint m a b z C N) (hJ : 1 ≤ J) (hn : 2*J ≤ N)
    (hc : sized c k) (hd : sized d k) (hr : refines d c)
    (hw : ∀ p q, 0 ≤ w p q ∧ w p q ≤ 1)
    {ε : ℝ} (he : 0 < ε)
    (hmax : tiny N + err k C (2*J) N ≤ 1)
    (her : tiny N + err k C 2 N ≤ stepCap C J ε)
    (hc2 : sq (sepK m a (fun _ => True) 2 -
      proj (labelVec c) (sepK m a (fun _ => True) 2)) ≤ acc C 2 (stepCap C J ε))
    (j : ℕ) (hj : j ≤ J) :
    |pairAvg (fun p q => w p q * (lamVar c a b p q ^ j - lamVar d a b p q ^ j))| ≤ ε := by
  have hx : err k C (2*J) N ≤ 1 :=
    le_trans (le_add_of_nonneg_left (tiny_pos N).le) hmax
  have hy : err k C 2 N ≤ stepCap C J ε :=
    le_trans (le_add_of_nonneg_left (tiny_pos N).le) her
  apply power_close (secondCap_pos C J) he hj (h.lam_nn c) (h.lam_nn d) hw
  · exact (h.lam_bound (by omega) hn hc).trans (add_le_add le_rfl hx)
  · exact (h.lam_bound (by omega) hn hd).trans (add_le_add le_rfl hx)
  refine (h.lam_variance (by omega) hc hd hr).trans ?_
  have hs := sqrt_acc h.left.pos le_rfl (stepCap_pos C J he) hc2
  unfold err stepCap at hy
  unfold stepCap at hs
  linarith only [hs,hy]

omit [Nonempty P] [Nonempty Q] in
theorem Joint.fine (h : Joint m a b z C N) (hn : J ≤ N) (hd : sized d k)
    {E : Fin r → P → Prop} {F : Fin r → Q → Prop}
    (hw : ∀ p q, w p q = ∑ i, ind (E i p) * ind (F i q))
    {δ : ℝ} (he : 0 < δ)
    (her : ∀ j, j ≤ J → tiny N + err k C j N ≤ δ)
    (hd2 : ∀ i, ∀ j, 1 ≤ j → j ≤ J →
      sq (sepK m a (E i) j - proj (labelVec d) (sepK m a (E i) j)) ≤ acc C J δ)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ J) :
    |pairAvg (fun p q => w p q * (((z p q).descFactorial j : ℝ) -
      lamVar d a b p q ^ j))| ≤ (r:ℝ) * (δ+δ) := by
  apply window_bound hw
  intro i
  exact (h.lam_compare (E i) (F i) hj (hj'.trans hn) hd).trans
    (add_le_add (her j hj') (sqrt_acc h.left.pos hj' he (hd2 i j hj hj')))

end GN01BoundedBend
end
end

/-! ## Disjoint -/
section
/-! Disjointness criterion using finitely many moment estimates.
The order is coarse accuracy, number of rectangles, fine accuracy, and finally N.
In particular, no determination of a probability measure by its moments is used. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

def cutHeight (C : ℕ) := 2 * (growth C 1 + 1) + 1
def floorProb (C : ℕ) := Real.exp (-cutHeight C) / 8

lemma floorProb_pos (C : ℕ) : 0 < floorProb C := by unfold floorProb; positivity

set_option maxHeartbeats 1200000 in
theorem disjoint (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (U P Q : Type) [Fintype U] [Nonempty U] [Fintype P] [Nonempty P]
      [Fintype Q] [Nonempty Q] (m : Mask U) (a : P → U → ℝ) (b : Q → U → ℝ)
      (z : P → Q → ℕ), Joint m a b z C N →
    floorProb C ≤ pairAvg (fun p q => ind (z p q = 0)) := by
  let T := cutHeight C
  obtain ⟨J,hodd,hpoly⟩ := exists_cutExp T
  have hj : 1 ≤ J := by obtain ⟨l,ht⟩ := hodd; omega
  let ε := tol T J / 2
  have he : 0 < ε := half_pos (tol_pos _ _)
  have hs := stepCap_pos C J he
  obtain ⟨n,L,hn,hcoarse⟩ := family C 2 1 1 hC le_rfl (acc_pos hC 2 hs)
  let r := windowCount n C
  have hr : 0 < (r : ℝ) := by exact_mod_cast windowCount_pos n C
  let δ := ε / (r : ℝ) / 2
  have hδ : 0 < δ := half_pos (div_pos he hr)
  obtain ⟨k,L',hk,hfine⟩ := family C J n r hC hn (acc_pos hC J hδ)
  let D := max n k
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop L', eventually_ge_atTop (2*J),
    err_small 1 n C zero_lt_one, err_small (2*J) D C zero_lt_one, err_small 2 D C hs,
    err_small J D C hδ] with N hN hN' hNJ h1 h2 h3 h4
  intro U P Q _ _ _ _ _ _ m a b z h
  obtain ⟨c,hc,_,hc'⟩ := hcoarse N hN U P m a h.left _ (sized_zero U) (fun _ _ => True)
  have hc2 := hc' 0 2 (by decide) le_rfl
  have hmean := h.lam_first (by omega) hc (h1 1 le_rfl)
  obtain ⟨w,E,F,hw,hw',hcap,hrect⟩ := h.window hc (T:=T) le_rfl hmean
  obtain ⟨d,hd,href,hd'⟩ := hfine N hN' U P m a h.left c hc E
  have hcD : sized c D := hc.weaken hn (le_max_left _ _)
  have hdD : sized d D := hd.weaken hk (le_max_right _ _)
  refine empty_lower (z:=z) hodd hpoly (h.lam_nn c) hw hw' hcap ?_
  intro j hj1 hjJ
  have hp := h.stability hj hNJ hcD hdD href hw he (h2 _ le_rfl) (h3 _ le_rfl)
    hc2 j hjJ
  have hf := h.fine (show J ≤ N by omega) hdD hrect hδ h4 hd' j hj1 hjJ
  have ht : (r:ℝ) * (δ+δ) = ε := by
    unfold δ
    rw [add_halves, mul_div_cancel₀ _ hr.ne']
  exact power_compare (hf.trans_eq ht) hp

end GN01BoundedBend
end
end

import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTriples

/-!
Multiplicative boxes and the sharp product cutoff. The construction
follows §2 of Heath-Brown, Acta Arith. 47 (1986). An initial singleton
and half-open integer intervals avoid any exception at an endpoint.
-/

noncomputable section
open Finset

namespace Dwork.Tau
namespace Partition

def edge (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ⌊r ^ i⌋₊

def cell (r : ℝ) (i : ℕ) := Ioc (edge r i) (edge r (i + 1))

def hits (S : Finset ℕ) (r : ℝ) (i j k : ℕ) : ℝ :=
  ∑ x ∈ cell r i, ∑ y ∈ cell r j, ∑ z ∈ cell r k,
    if x * y * z ∈ S then 1 else 0

def progression (X q a : ℕ) : Finset ℕ := (Icc 1 X).filter (fun n => n % q = a % q)

def fringe (X q a : ℕ) (r : ℝ) : Finset ℕ :=
  (progression X q a).filter (fun n => (X : ℝ) < r ^ 3 * n)

private lemma edge_step {r : ℝ} (hr : 1 ≤ r) (i : ℕ) : edge r i ≤ edge r (i + 1) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    simp only [edge]
    exact Nat.floor_mono (pow_le_pow_right₀ hr (Nat.le_succ i))

private lemma cell_upper {r : ℝ} (hr : 1 ≤ r) {i n : ℕ} (hn : n ∈ cell r i) :
    (edge r (i + 1) : ℝ) ≤ r * n := by
  obtain ⟨hh,_⟩ := mem_Ioc.mp hn
  cases i with
  | zero =>
    have hn' : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n from hh)
    simp only [edge, pow_zero, Nat.floor_one, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hr hn'
  | succ i =>
    simp only [edge] at hh ⊢
    have h := (Nat.floor_lt (by positivity : 0 ≤ r ^ i)).mp hh
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by positivity)

private lemma sum_cells {r : ℝ} (hr : 1 ≤ r) (L : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range L, ∑ x ∈ cell r i, f x) = ∑ x ∈ Ioc 0 (edge r L), f x := by
  induction L with
  | zero => simp [edge]
  | succ L ih =>
    rw [sum_range_succ, ih]
    exact sum_Ioc_consecutive f (Nat.zero_le _) (edge_step hr L)

lemma sum_hits {r : ℝ} (hr : 1 ≤ r) (L : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ edge r L) :
    (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, hits S r i j k) =
    ∑ n ∈ S, (tau3 n : ℝ) := by
  have h₂ (i j : ℕ) : (∑ k ∈ range L, hits S r i j k) =
      ∑ x ∈ cell r i, ∑ y ∈ cell r j, ∑ z ∈ Ioc 0 (edge r L),
        if x * y * z ∈ S then (1 : ℝ) else 0 := by
    unfold hits
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_cells hr L _
  simp_rw [h₂]
  rw [sum_tau3_eq hS, ← sum_cells hr L]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_cells hr L _

private lemma hits_nonneg (S : Finset ℕ) (r : ℝ) (i j k : ℕ) :
    0 ≤ hits S r i j k := by
  unfold hits
  positivity

private lemma inside {r : ℝ} {i j k X : ℕ}
    (h : edge r (i+1) * edge r (j+1) * edge r (k+1) ≤ X) (q a : ℕ) :
    hits (progression X q a) r i j k = N q a (cell r i) (cell r j) (cell r k) := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_Ioc.mp hy
  obtain ⟨hz₁, hz₂⟩ := mem_Ioc.mp hz
  have h1 : 1 ≤ x * y * z :=
    Nat.mul_pos (Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hx₁)
      (lt_of_le_of_lt (Nat.zero_le _) hy₁)) (lt_of_le_of_lt (Nat.zero_le _) hz₁)
  have h2 := (Nat.mul_le_mul (Nat.mul_le_mul hx₂ hy₂) hz₂).trans h
  exact if_congr (by rw [progression, mem_filter, and_iff_right (mem_Icc.mpr ⟨h1,h2⟩)]) rfl rfl

private lemma outside {r : ℝ} (hr : 1 ≤ r) {i j k X : ℕ}
    (h : X < edge r (i+1) * edge r (j+1) * edge r (k+1)) (q a : ℕ) :
    hits (progression X q a) r i j k = hits (fringe X q a r) r i j k := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  have hh : (X : ℝ) < r ^ 3 * ((x * y * z : ℕ) : ℝ) := by
    calc
      _ < (edge r (i+1) : ℝ) * edge r (j+1) * edge r (k+1) := by exact_mod_cast h
      _ ≤ r * x * (r * y) * (r * z) :=
        mul_le_mul (mul_le_mul (cell_upper hr hx) (cell_upper hr hy)
          (by positivity) (by positivity)) (cell_upper hr hz) (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  exact if_congr (by rw [fringe, mem_filter, and_iff_left hh]) rfl rfl

private lemma bound_grid {B : ℝ} (L : ℕ) (F G A D : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ i j k, |F i j k - G i j k| ≤ B + A i j k + D i j k) :
    |(∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, F i j k) -
      (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, G i j k)| ≤
    (L : ℝ) ^ 3 * B + (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, A i j k) +
      (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, D i j k) := by
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, (B + A i j k + D i j k) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => h i j k)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      ring

/-- Transfer a uniform estimate on product boxes to the hyperbolic region.
Only the narrow boundary fringe is charged using divisor bounds. -/
theorem comparison {r : ℝ} (hr : 1 ≤ r) {L X : ℕ} (hL : X ≤ edge r L)
    {q a b : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hbox : ∀ u U v V w W : ℕ, U * V * W ≤ X →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤ B) :
    |APCount X q a - APCount X q b| ≤ (L : ℝ) ^ 3 * B +
      (∑ n ∈ fringe X q a r, (tau3 n : ℝ)) + (∑ n ∈ fringe X q b r, (tau3 n : ℝ)) := by
  have hm (c : ℕ) (n : ℕ) (hn : n ∈ progression X q c) : 0 < n ∧ n ≤ edge r L :=
    ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_Icc.mp (mem_filter.mp hn).1).2.trans hL⟩
  have hf (c : ℕ) (n : ℕ) (hn : n ∈ fringe X q c r) : 0 < n ∧ n ≤ edge r L :=
    hm c n (mem_filter.mp hn).1
  have he (c : ℕ) :
      (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, hits (progression X q c) r i j k) =
        APCount X q c := sum_hits hr L _ (hm c)
  rw [← he a, ← he b, ← sum_hits hr L _ (hf a), ← sum_hits hr L _ (hf b)]
  apply bound_grid
  intro i j k
  rcases le_or_gt (edge r (i+1) * edge r (j+1) * edge r (k+1)) X with h|h
  · rw [inside h, inside h]
    exact (hbox _ _ _ _ _ _ h).trans ((le_add_of_nonneg_right (hits_nonneg _ _ _ _ _)).trans
      (le_add_of_nonneg_right (hits_nonneg _ _ _ _ _)))
  · rw [outside hr h, outside hr h]
    have ha := hits_nonneg (fringe X q a r) r i j k
    have hb' := hits_nonneg (fringe X q b r) r i j k
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ha, abs_of_nonneg hb']; linarith)

private lemma upper_fringe {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2)
    {X q a n : ℕ} (hn : n ∈ fringe X q a r) :
    (X : ℝ) - n ≤ 7 * (r - 1) * X := by
  obtain ⟨h, hn'⟩ := mem_filter.mp hn
  have hnx : (n : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).2
  have h2 : r ^ 2 + r + 1 ≤ 7 := by nlinarith
  have h3 : r ^ 3 - 1 ≤ 7 * (r - 1) := by
    rw [show r ^ 3 - 1 = (r ^ 2 + r + 1) * (r - 1) by ring]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hr)
  calc
    _ ≤ (r ^ 3 - 1) * n := by linarith
    _ ≤ _ := mul_le_mul h3 hnx (by positivity) (by have := sub_nonneg.mpr hr; positivity)

lemma card_fringe {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 2) (X q a : ℕ) (hq : 0 < q) :
    ((fringe X q a r).card : ℝ) ≤ 7 * (r - 1) * X / q + 1 := by
  have hr0 := sub_nonneg.mpr hr
  classical
  let S := fringe X q a r
  rcases S.eq_empty_or_nonempty with h|h
  · change (S.card : ℝ) ≤ _
    rw [h, card_empty, Nat.cast_zero]
    positivity
  let m := S.min' h
  have hm : m ∈ S := S.min'_mem h
  have hmn (n : ℕ) (hn : n ∈ S) : m ≤ n := S.min'_le n hn
  have hcong (n : ℕ) (hn : n ∈ S) : n % q = a % q := (mem_filter.mp (mem_filter.mp hn).1).2
  have hd (n : ℕ) (hn : n ∈ S) : q ∣ n - m :=
    (Nat.modEq_iff_dvd' (hmn n hn)).mp ((hcong m hm).trans (hcong n hn).symm)
  let A : ℝ := 7 * (r - 1) * X / q
  have hle : S.card ≤ (Icc 0 ⌊A⌋₊).card := by
    refine card_le_card_of_injOn (fun n => (n - m) / q) ?_ ?_
    · intro n hn
      refine mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩
      rw [Nat.cast_div (hd n hn) (by positivity : (q : ℝ) ≠ 0),
        Nat.cast_sub (hmn n hn)]
      have hnX : (n : ℝ) ≤ X := by
        exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
      have hbound := upper_fringe (X := X) (n := m) (q := q) (a := a) hr hr' hm
      unfold A
      exact div_le_div_of_nonneg_right (by linarith only [hbound, hnX]) (by positivity)
    · intro n hn k hk he
      have ht : n - m = k - m := by
        calc
          _ = (n - m) / q * q := (Nat.div_mul_cancel (hd n hn)).symm
          _ = (k - m) / q * q := congrArg (· * q) he
          _ = _ := Nat.div_mul_cancel (hd k hk)
      have := hmn n hn
      have := hmn k hk
      omega
  rw [Nat.card_Icc, Nat.sub_zero] at hle
  calc
    _ ≤ ((⌊A⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ A + 1 := by
      push_cast
      gcongr
      exact Nat.floor_le (by unfold A; positivity)

private lemma log_lower {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    s / 2 ≤ Real.log (1 + s) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + s)⁻¹ by positivity)
  rw [Real.log_inv] at h1
  have h2 : (1 + s)⁻¹ ≤ 1 - s / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

/-- For a relative mesh of X^{-η}, at most O_η(X^{2η}) intervals suffice. -/
lemma cover {X : ℕ} (hX : 1 ≤ X) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, X ≤ edge (1 + (X : ℝ) ^ (-η)) L ∧
      (L : ℝ) ≤ (2 / η + 2) * (X : ℝ) ^ (2 * η) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  have hs : 0 < (X : ℝ) ^ (-η) := by positivity
  have hs' : (X : ℝ) ^ (-η) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hx (neg_nonpos.mpr hη.le)
  let B := (2 / η) * (X : ℝ) ^ (2 * η)
  refine ⟨⌈B⌉₊ + 1, ?_, ?_⟩
  · rw [edge]
    apply Nat.le_floor
    apply (Real.log_le_log_iff hx0 (by positivity)).mp
    rw [Real.log_pow]
    calc
      _ ≤ (X : ℝ) ^ η / η := Real.log_le_rpow_div hx0.le hη
      _ = B * ((X : ℝ) ^ (-η) / 2) := by
        unfold B
        rw [mul_div_assoc', mul_assoc (2 / η), ← Real.rpow_add hx0,
          show 2 * η + -η = η by ring]
        ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (log_lower hs hs') (by positivity) (by positivity)
  · push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ B by unfold B; positivity)
    have h2 := Real.one_le_rpow hx (show 0 ≤ 2 * η by positivity)
    unfold B at h1 ⊢
    linarith

end Partition
end Dwork.Tau

import Conjectures.Erdos.P1045.Defs

noncomputable section
open Real Finset
namespace Conjectures.Erdos.P1045.Geometry

theorem discProd_erase (n : ℕ) (z : Fin n → ℂ) :
    discProd n z = ∏ ii, ∏ jj ∈ univ.erase ii, ‖z ii - z jj‖ := by
  refine prod_congr rfl fun ii _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ ii), ite_eq_left rfl, one_mul]
  exact prod_congr rfl fun jj hj => ite_eq_right (mem_erase.mp hj).1.symm

theorem discProd_nonneg (n : ℕ) (z : Fin n → ℂ) : 0 ≤ discProd n z := by
  rw [discProd_erase]
  exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _

theorem discProd_le {n : ℕ} {z : Fin n → ℂ} {bound : ℝ}
    (h : ∀ ii jj, ‖z ii - z jj‖ ≤ bound) : discProd n z ≤ bound ^ (n * (n - 1)) := by
  rw [discProd_erase]
  calc
    _ ≤ ∏ ii : Fin n, ∏ _jj ∈ univ.erase ii, bound :=
      by
        gcongr with ii _ jj _
        exact h ii jj
    _ = _ := by simp [card_erase_of_mem, ← pow_mul, Nat.mul_comm]

theorem triangle (z : Fin 3 → ℂ) (h : ∀ ii jj, ‖z ii - z jj‖ ≤ 2) :
    discProd 3 z ≤ (1 / cos (π / 6)) ^ 6 * 3 ^ 3 := by
  refine (discProd_le h).trans_eq ?_
  rw [show 6 = 2 * 3 from rfl, pow_mul (1 / cos (π / 6)) 2 3, div_pow, sq_cos_pi_div_six]
  norm_num

theorem discProd_scale {n : ℕ} (z : Fin n → ℂ) (scale : ℝ) (hs : 0 ≤ scale) :
    discProd n (fun ii => (scale : ℂ) * z ii) = scale ^ (n * (n - 1)) * discProd n z := by
  rw [discProd_erase, discProd_erase]
  simp only [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, prod_mul_distrib]
  simp [card_erase_of_mem, ← pow_mul, Nat.mul_comm]

def unitRoot (n : ℕ) (ii : Fin n) : ℂ :=
  Complex.exp (2 * (π : ℂ) * Complex.I * (ii.val : ℂ) / n)

theorem unitRoot_pow {n : ℕ} (ii : Fin n) :
    unitRoot n ii = Complex.exp (2 * (π : ℂ) * Complex.I / n) ^ ii.val := by
  rw [unitRoot, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem norm_unitRoot {n : ℕ} (ii : Fin n) : ‖unitRoot n ii‖ = 1 := by
  rw [unitRoot, Complex.norm_exp]
  simp [Complex.div_re]

open Polynomial in
theorem root_polynomial {n : ℕ} (hn : 0 < n) :
    (X ^ n - 1 : ℂ[X]) = ∏ ii, (X - C (unitRoot n ii)) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have hp := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [X_pow_sub_one_eq_prod hn hp]
  symm
  refine prod_bij (fun ii _ => unitRoot n ii) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ii _
    rw [mem_nthRootsFinset hn, unitRoot_pow, ← pow_mul, Nat.mul_comm, pow_mul,
      hp.pow_eq_one, one_pow]
  · intro ii _ jj _ he
    rw [unitRoot_pow, unitRoot_pow] at he
    exact Fin.ext (hp.pow_inj ii.isLt jj.isLt he)
  · intro root hr
    obtain ⟨idx, hi, he⟩ := hp.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hn _).mp hr)
    exact ⟨⟨idx, hi⟩, mem_univ _, (unitRoot_pow _).trans he⟩

open Polynomial in
theorem root_row {n : ℕ} (hn : 0 < n) (ii : Fin n) :
    (∏ jj ∈ univ.erase ii, ‖unitRoot n ii - unitRoot n jj‖) = (n : ℝ) := by
  have he := congrArg (fun poly : ℂ[X] => eval (unitRoot n ii) (derivative poly))
    (root_polynomial hn)
  rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_pow,
    eval_X, eval_C, derivative_prod_finset, eval_finsetSum] at he
  simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C] at he
  rw [sum_eq_single ii] at he
  · rw [← norm_prod, ← he, norm_mul, norm_pow, norm_unitRoot, one_pow, mul_one,
      Complex.norm_natCast]
  · intro kk _ hki
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hki, mem_univ ii⟩) (sub_self _)
  · simp

theorem unit_roots_product {n : ℕ} (hn : 0 < n) : discProd n (unitRoot n) = (n : ℝ) ^ n := by
  rw [discProd_erase]
  simp only [root_row hn, prod_const, card_univ, Fintype.card_fin]

theorem root_chord {n : ℕ} (ii jj : Fin n) (hle : jj ≤ ii) :
    ‖unitRoot n ii - unitRoot n jj‖ = 2 * sin ((ii.val - (jj.val : ℝ)) * π / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_le _ |>.trans_lt ii.isLt
  have hj : (jj.val : ℝ) ≤ ii.val := by exact_mod_cast (show jj.val ≤ ii.val from hle)
  have hi : (ii.val : ℝ) < n := by exact_mod_cast ii.isLt
  let ang := (ii.val - (jj.val : ℝ)) * π / n
  have hpos : 0 ≤ ang := div_nonneg (mul_nonneg (sub_nonneg.mpr hj) pi_pos.le) hn.le
  have hpi : ang ≤ π := by
    apply (div_le_iff₀ hn).mpr
    rw [mul_comm π]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans hi.le) pi_pos.le
  have he : unitRoot n ii = Complex.exp (Complex.I * ((2 * ang : ℝ) : ℂ)) * unitRoot n jj := by
    rw [unitRoot, unitRoot, ← Complex.exp_add]
    congr 1
    dsimp [ang]
    push_cast
    ring
  rw [he, ← sub_one_mul, norm_mul, norm_unitRoot, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hpos hpi))]

def radius (n : ℕ) : ℝ := 1 / cos (π / (2 * n))

def regular (n : ℕ) (ii : Fin n) : ℂ := (radius n : ℂ) * unitRoot n ii

theorem cos_half_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cos (π / (2 * n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply cos_pos_of_mem_Ioo
  exact ⟨by linarith [show 0 < π / (2 * n) by positivity, Real.pi_pos],
    div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)⟩

theorem regular_product {n : ℕ} (hn : 2 ≤ n) :
    discProd n (regular n) = (1 / cos (π / (2 * n))) ^ (n * (n - 1)) * (n : ℝ) ^ n := by
  change discProd n (fun ii => (radius n : ℂ) * unitRoot n ii) = _
  rw [discProd_scale (unitRoot n) (radius n) (one_div_nonneg.mpr (cos_half_pos hn).le),
    unit_roots_product (by omega), radius]

theorem odd_sine_bound {n k : ℕ} (ho : Odd n) (hk : k ≤ n) :
    sin (k * π / n) ≤ cos (π / (2 * n)) := by
  obtain ⟨m, rfl⟩ := ho
  have hp : (0 : ℝ) < (↑(2 * m + 1 : ℕ) : ℝ) := by positivity
  have hmid : (m : ℝ) * π / ↑(2 * m + 1 : ℕ) = π / 2 - π / (2 * ↑(2 * m + 1 : ℕ)) := by
    field_simp
    push_cast
    ring
  rw [← sin_pi_div_two_sub, ← hmid]
  have hsmall : ∀ t : ℕ, t ≤ m → sin (t * π / ↑(2 * m + 1 : ℕ)) ≤
      sin (m * π / ↑(2 * m + 1 : ℕ)) := by
    intro t ht
    apply sin_le_sin_of_le_of_le_pi_div_two
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    · rw [hmid]
      exact sub_le_self _ (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
        pi_pos.le) hp.le
  by_cases h : k ≤ m
  · exact hsmall _ h
  · rw [← sin_pi_sub, show π - k * π / ↑(2 * m + 1 : ℕ) =
        ↑(2 * m + 1 - k : ℕ) * π / ↑(2 * m + 1 : ℕ) by
      rw [Nat.cast_sub hk]
      field_simp]
    exact hsmall _ (by omega)

theorem regular_diameter {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) :
    (∀ ii jj, ‖regular n ii - regular n jj‖ ≤ 2) ∧
      ∃ ii jj, ‖regular n ii - regular n jj‖ = 2 := by
  have hc := cos_half_pos (n := n) (by omega)
  have hd : ∀ ii jj : Fin n, jj ≤ ii → ‖regular n ii - regular n jj‖ =
      2 * sin (↑(ii.val - jj.val) * π / n) / cos (π / (2 * n)) := by
    intro ii jj hij
    rw [regular, regular, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ radius n from one_div_nonneg.mpr hc.le),
      root_chord ii jj hij, Nat.cast_sub (show jj.val ≤ ii.val from hij), radius]
    ring
  constructor
  · intro ii jj
    wlog h : jj ≤ ii generalizing ii jj
    · rw [norm_sub_rev]
      exact this jj ii (le_of_not_ge h)
    rw [hd ii jj h, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (odd_sine_bound ho (by omega)) (by norm_num)
  · obtain ⟨m, rfl⟩ := ho
    refine ⟨⟨m, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [hd _ _ (Nat.zero_le _), Nat.sub_zero, div_eq_iff hc.ne']
    change 2 * sin (↑m * π / ↑(2 * m + 1 : ℕ)) = _
    rw [← sin_pi_div_two_sub]
    congr 2
    have hp : (0 : ℝ) < (↑(2 * m + 1 : ℕ) : ℝ) := by positivity
    field_simp
    push_cast
    ring

theorem half_angle_sum {n : ℕ} (hn : 0 < n) (arg : ℕ → ℝ) (hm : Monotone arg)
    (ht : arg n = arg 0 + π) :
    (∑ k ∈ range n, sin ((arg (k + 1) - arg k) / 2)) ≤ n * sin (π / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∑ k ∈ range n, (arg (k + 1) - arg k) / 2 = π / 2 := by
    rw [← sum_div, sum_range_sub, ht, add_sub_cancel_left]
  have hmem : ∀ k ∈ range n, (arg (k + 1) - arg k) / 2 ∈ Set.Icc 0 π := by
    intro k hk
    have htop := hm (show k + 1 ≤ n from mem_range.mp hk)
    exact ⟨by linarith [hm (Nat.le_succ k)], by linarith [hm (Nat.zero_le k), pi_pos]⟩
  have hsum : ∑ _k ∈ range n, (1 : ℝ) / n = 1 := by
    simp [hn.ne']
  have hj := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := range n) (w := fun _ => (1 : ℝ) / n)
    (fun _ _ => by positivity) hsum hmem
  simp only [smul_eq_mul, ← mul_sum, hs] at hj
  rw [show (1 : ℝ) / n * (π / 2) = π / (2 * n) by ring, one_div, inv_mul_le_iff₀ hn'] at hj
  exact hj

theorem turn_variation {n : ℕ} (arg : ℕ → ℝ) (hm : Monotone arg)
    (ht : arg n = arg 0 + π) (jj : ℕ) (hj : jj ≤ n) :
    ∑ k ∈ range n, |cos (arg k - arg jj) - cos (arg (k + 1) - arg jj)| = 2 := by
  let acc := fun k => if k ≤ jj then cos (arg k - arg jj) else 2 - cos (arg k - arg jj)
  have left : ∀ k, k ≤ jj → acc k = cos (arg k - arg jj) :=
    fun k hk => ite_eq_left hk
  have right : ∀ k, jj ≤ k → acc k = 2 - cos (arg k - arg jj) := by
    intro k hk
    rcases hk.eq_or_lt with he | hl
    · subst k
      rw [left _ le_rfl, sub_self, cos_zero]
      norm_num
    · exact ite_eq_right hl.not_ge
  calc
    _ = ∑ k ∈ range n, (acc (k + 1) - acc k) := by
      refine sum_congr rfl fun k hk => ?_
      have hn : k + 1 ≤ n := mem_range.mp hk
      by_cases h : k < jj
      · have he : cos (arg k - arg jj) ≤ cos (arg (k + 1) - arg jj) := by
          rw [← cos_neg (arg k - arg jj), ← cos_neg (arg (k + 1) - arg jj)]
          apply cos_le_cos_of_nonneg_of_le_pi
          · linarith [hm (show k + 1 ≤ jj from h)]
          · linarith [hm hj, hm (Nat.zero_le k)]
          · linarith [hm (Nat.le_succ k)]
        rw [left _ h, left _ h.le, abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
      · have he : cos (arg (k + 1) - arg jj) ≤ cos (arg k - arg jj) := by
          apply cos_le_cos_of_nonneg_of_le_pi
          · exact sub_nonneg.mpr (hm (le_of_not_gt h))
          · linarith [hm hn, hm (Nat.zero_le jj)]
          · linarith [hm (Nat.le_succ k)]
        rw [right _ (by omega), right _ (by omega), abs_of_nonneg (sub_nonneg.mpr he)]
        ring
    _ = 2 := by
      rw [sum_range_sub, left _ (Nat.zero_le _), right _ hj, ht,
        show arg 0 + π - arg jj = arg 0 - arg jj + π by ring, cos_add_pi]
      ring

theorem perimeter_of_widths {n : ℕ} (hn : 0 < n) (arg length : ℕ → ℝ) (hm : Monotone arg)
    (ht : arg n = arg 0 + π)
    (hw : ∀ θ : ℝ, (∑ jj ∈ range n, length jj * |sin (θ - arg jj)|) ≤ 4) :
    ∑ jj ∈ range n, length jj ≤ 4 * n * sin (π / (2 * n)) := by
  let gap := fun k => (arg (k + 1) - arg k) / 2
  let mid := fun k => (arg k + arg (k + 1)) / 2
  have hp : ∀ k ∈ range n, 0 ≤ sin (gap k) := by
    intro k hk
    apply sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ k))) (by norm_num)
    · dsimp [gap]
      linarith [hm (show k + 1 ≤ n from mem_range.mp hk), hm (Nat.zero_le k), pi_pos]
  have hv : ∀ jj ∈ range n, ∑ k ∈ range n, sin (gap k) * |sin (mid k - arg jj)| = 1 := by
    intro jj hj
    have he := turn_variation arg hm ht jj (mem_range.mp hj).le
    have aux : ∀ k ∈ range n, |cos (arg k - arg jj) - cos (arg (k + 1) - arg jj)| =
        2 * (sin (gap k) * |sin (mid k - arg jj)|) := by
      intro k hk
      rw [show arg k - arg jj = mid k - arg jj - gap k by dsimp [mid, gap]; ring,
        show arg (k + 1) - arg jj = mid k - arg jj + gap k by dsimp [mid, gap]; ring,
        cos_sub, cos_add, show ∀ a b : ℝ, a + b - (a - b) = 2 * b by intros; ring,
        abs_mul, abs_mul, abs_of_nonneg (hp k hk), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [sum_congr rfl aux, ← mul_sum] at he
    linarith
  calc
    _ = ∑ k ∈ range n, sin (gap k) * ∑ jj ∈ range n, length jj * |sin (mid k - arg jj)| := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun jj hj => ?_
      conv_lhs => rw [← mul_one (length jj), ← hv jj hj, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k ∈ range n, sin (gap k) * 4 :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hw _) (hp k hk)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith [show (∑ k ∈ range n, sin (gap k)) ≤ n * sin (π / (2 * n)) from
        half_angle_sum hn arg hm ht]

theorem perimeter_to_diameter {n : ℕ} (hn : 3 ≤ n) {L value : ℝ} (hpos : 0 ≤ L)
    (hper : L ≤ 4 * n * sin (π / (2 * n)))
    (hdisc : value ≤ (n : ℝ) ^ n * (L / (2 * n * sin (π / n))) ^ (n * (n - 1))) :
    value ≤ (1 / cos (π / (2 * n))) ^ (n * (n - 1)) * (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := cos_half_pos (n := n) (by omega)
  have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega)))
  have hle : L / (2 * n * sin (π / n)) ≤ 1 / cos (π / (2 * n)) := by
    rw [div_le_div_iff₀ (by positivity) hc, one_mul,
      show π / n = 2 * (π / (2 * n)) by ring, sin_two_mul]
    linarith [mul_le_mul_of_nonneg_right hper hc.le]
  refine hdisc.trans ?_
  rw [mul_comm _ ((n : ℝ) ^ n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity)

theorem orient_eq (u v w : ℂ) : orient u v w =
    (v.re-u.re)*(w.im-u.im) - (v.im-u.im)*(w.re-u.re) := by
  simp [orient]
  ring

theorem orient_rotate (u v w : ℂ) : orient u v w = orient v w u := by
  simp only [orient_eq]
  ring

theorem add_order {n : ℕ} [NeZero n] {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (s : Fin n) :
    (a+s < b+s ∧ b+s < c+s) ∨ (b+s < c+s ∧ c+s < a+s) ∨ (c+s < a+s ∧ a+s < b+s) := by
  have hmod : ∀ t : Fin n, (t+s).val = if t.val+s.val < n then t.val+s.val else t.val+s.val-n := by
    intro t
    rw [Fin.val_add]
    split
    next h => exact Nat.mod_eq_of_lt h
    next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [Fin.lt_def, hmod] at *
  split_ifs <;> omega

theorem orient_add {n : ℕ} [NeZero n] {z : Fin n → ℂ} (hz : StrictlyConvexPosPolygon n z)
    (s : Fin n) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    0 < orient (z (a+s)) (z (b+s)) (z (c+s)) := by
  rcases add_order hab hbc s with h|h|h
  · exact hz.2.2 _ _ _ h.1 h.2
  · rw [orient_rotate]
    exact hz.2.2 _ _ _ h.1 h.2
  · rw [orient_rotate, orient_rotate]
    exact hz.2.2 _ _ _ h.1 h.2

def height (u x : ℂ) : ℝ := (x*u).im

theorem middle_height (u o a b c : ℂ) (hab : 0 < orient o a b)
    (hbc : 0 < orient o b c) (htri : 0 < orient a b c)
    (hmin : height u o ≤ height u b) : min (height u a) (height u c) ≤ height u b := by
  by_contra! h
  rw [lt_min_iff] at h
  have he : (height u a - height u b) * orient o b c +
      (height u c - height u b) * orient o a b +
      (height u b - height u o) * orient a b c = 0 := by
    simp only [height, Complex.mul_im, orient_eq]
    ring
  linarith [mul_pos (sub_pos.mpr h.1) hbc, mul_pos (sub_pos.mpr h.2) hab,
    mul_nonneg (sub_nonneg.mpr hmin) htri.le]

def slot (n : ℕ) [NeZero n] (k : ℕ) : Fin n := ⟨Nat.mod k n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem slot_val {n k : ℕ} [NeZero n] (hk : k < n) : (slot n k).val = k := Nat.mod_eq_of_lt hk

theorem slot_add {n : ℕ} [NeZero n] (a b : ℕ) : slot n (a+b) = slot n a + slot n b := by
  apply Fin.ext
  rw [Fin.val_add]
  exact Nat.add_mod _ _ _

theorem slot_fin {n : ℕ} [NeZero n] (i : Fin n) : slot n i.val = i := Fin.ext (slot_val i.isLt)

theorem slot_zero {n : ℕ} [NeZero n] : slot n 0 = 0 := Fin.ext (Nat.zero_mod _)

theorem slot_self {n : ℕ} [NeZero n] : slot n n = 0 := Fin.ext (Nat.mod_self _)

theorem cyclic_variation {n : ℕ} [NeZero n] (f : Fin n → ℝ)
    (hmin : ∀ i, f 0 ≤ f i) (hbound : ∀ i, f i - f 0 ≤ 2)
    (hmid : ∀ i j k, i < j → j < k → min (f i) (f k) ≤ f j) :
    ∑ i, |f (i + slot n 1) - f i| ≤ 4 := by
  obtain ⟨top,_,ht⟩ := exists_max_image univ f ⟨0,mem_univ _⟩
  let F := fun k => f (slot n k)
  have hfront : ∀ k ∈ range top.val, |F (k+1)-F k| = F (k+1)-F k := by
    intro k hk
    have hlt := mem_range.mp hk
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    rcases (show k+1 ≤ top.val from hlt).eq_or_lt with he|he
    · rw [he]
      simp only [F,slot_fin]
      exact ht _ (mem_univ _)
    · have hlo : slot n k < slot n (k+1) := by
        rw [Fin.lt_def,slot_val (by omega),slot_val (by omega)]
        omega
      have hhi : slot n (k+1) < top := by rw [Fin.lt_def,slot_val (by omega)]; exact he
      simpa only [min_eq_left (ht _ (mem_univ _))] using hmid _ _ _ hlo hhi
  have hback : ∀ k ∈ Ico top.val n, |F (k+1)-F k| = -(F (k+1)-F k) := by
    intro k hk
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
    apply abs_of_nonpos
    apply sub_nonpos.mpr
    rcases (show k+1 ≤ n from hhi).eq_or_lt with he|he
    · rw [he]
      simp only [F,slot_self]
      exact hmin _
    rcases hlo.eq_or_lt with hh|hh
    · subst k
      simp only [F,slot_fin]
      exact ht _ (mem_univ _)
    · have ha : top < slot n k := by rw [Fin.lt_def,slot_val hhi]; exact hh
      have hb : slot n k < slot n (k+1) := by
        rw [Fin.lt_def,slot_val hhi,slot_val he]
        omega
      simpa only [min_eq_right (ht _ (mem_univ _))] using hmid _ _ _ ha hb
  have hsum : (∑ i, |f (i + slot n 1) - f i|) = ∑ k ∈ range n, |F (k+1)-F k| := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [F,slot_add,slot_fin]
  rw [hsum, ← sum_range_add_sum_Ico _ top.isLt.le, sum_congr rfl hfront, sum_congr rfl hback,
    sum_range_sub, sum_neg_distrib, sum_Ico_sub _ top.isLt.le]
  simp only [F,slot_zero,slot_self,slot_fin]
  linarith [hbound top]

theorem diameter_width {n : ℕ} [NeZero n] {z : Fin n → ℂ}
    (hconv : StrictlyConvexPosPolygon n z) (hdiam : ∀ i j, ‖z i - z j‖ ≤ 2)
    (u : ℂ) (hu : ‖u‖ = 1) : ∑ i, |height u (z (i+slot n 1)) - height u (z i)| ≤ 4 := by
  obtain ⟨s,_,hs⟩ := exists_min_image univ (fun i => height u (z i)) ⟨0,mem_univ _⟩
  let f := fun i => height u (z (i+s))
  have hmin : ∀ i, f 0 ≤ f i := by
    intro i
    simp only [f, zero_add]
    exact hs _ (mem_univ _)
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun i => |height u (z (i+slot n 1)) - height u (z i)|)]
  simp only [Equiv.coe_addRight, add_right_comm _ s (slot n 1)]
  apply cyclic_variation f hmin
  · intro i
    dsimp [f,height]
    rw [← Complex.sub_im, ← sub_mul]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (by rw [norm_mul,hu,mul_one]; exact hdiam _ _))
  intro i j k hij hjk
  rcases (Fin.zero_le i).eq_or_lt with he|he
  · subst i
    exact min_le_of_left_le (hmin j)
  exact middle_height u _ _ _ _ (orient_add hconv s he hij)
    (orient_add hconv s (he.trans hij) hjk)
    (orient_add hconv s hij hjk) (hmin j)

def folded (e : ℂ) : ℝ := if e.arg < 0 then e.arg + π else e.arg

theorem folded_mem (e : ℂ) : folded e ∈ Set.Icc 0 π := by
  unfold folded
  split <;> constructor <;> linarith [Complex.neg_pi_lt_arg e, Complex.arg_le_pi e]

theorem folded_height (x y : ℂ) (t : ℝ) :
    ‖x-y‖ * |sin (t - folded (x-y))| =
    |height (Complex.exp (↑(π-t) * Complex.I)) x - height (Complex.exp (↑(π-t) * Complex.I)) y| := by
  have ha : ∀ z : ℂ, |sin (t - folded z)| = |sin (t - z.arg)| := by
    intro z
    unfold folded
    split
    · rw [← sub_sub, sin_sub_pi, abs_neg]
    · rfl
  rw [ha, ← abs_of_nonneg (norm_nonneg (x-y)), ← abs_mul, height, height, ← Complex.sub_im,
    ← sub_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    sin_sub, mul_sub, mul_left_comm, Complex.norm_mul_cos_arg, mul_left_comm ‖x-y‖,
    Complex.norm_mul_sin_arg, sin_pi_sub, cos_pi_sub]
  congr 1
  ring

theorem sorted_perimeter {n : ℕ} [NeZero n] (e : Fin n → ℂ)
    (hw : ∀ t : ℝ, (∑ i, ‖e i‖ * |sin (t - folded (e i))|) ≤ 4) :
    ∑ i, ‖e i‖ ≤ 4 * n * sin (π / (2 * n)) := by
  let β := fun i => folded (e i)
  let σ := Tuple.sort β
  let arg := fun k : ℕ => if h : k < n then β (σ ⟨k,h⟩) else β (σ 0) + π
  let len := fun k : ℕ => if h : k < n then ‖e (σ ⟨k,h⟩)‖ else 0
  have hmon : Monotone arg := by
    intro a b hab
    by_cases hb : b < n
    · have ha := hab.trans_lt hb
      simp only [arg, dite_eq_left ha, dite_eq_left hb]
      exact Tuple.monotone_sort β (show (⟨a,ha⟩ : Fin n) ≤ ⟨b,hb⟩ from hab)
    by_cases ha : a < n
    · simp only [arg, dite_eq_left ha, dite_eq_right hb]
      exact (folded_mem _).2.trans (le_add_of_nonneg_left (folded_mem _).1)
    · simp only [arg,dite_eq_right ha,dite_eq_right hb,le_refl]
  have ht : arg n = arg 0 + π := by simp [arg,NeZero.pos n]
  have hv : ∀ t : ℝ, (∑ k ∈ range n, len k * |sin (t-arg k)|) ≤ 4 := by
    intro t
    rw [← Fin.sum_univ_eq_sum_range]
    have he := Equiv.sum_comp σ (fun i => ‖e i‖ * |sin (t-folded (e i))|)
    simpa only [len,arg,dite_eq_left (Fin.isLt _),Fin.eta,β] using he.le.trans (hw t)
  have hf := perimeter_of_widths (NeZero.pos n) arg len hmon ht hv
  rw [← Fin.sum_univ_eq_sum_range] at hf
  rw [← Equiv.sum_comp σ (fun i => ‖e i‖)]
  simpa only [len,dite_eq_left (Fin.isLt _),Fin.eta] using hf

theorem perimeter_edges {n : ℕ} [NeZero n] (z : Fin n → ℂ) :
    perimeter n z = ∑ i, ‖z (i+slot n 1) - z i‖ := by
  unfold perimeter
  refine sum_congr rfl fun i _ => ?_
  have he : i + slot n 1 = slot n (i.val+1) := by rw [slot_add,slot_fin]
  rw [he]
  rfl

theorem reinhardt_perimeter {n : ℕ} {z : Fin n → ℂ}
    (hconv : StrictlyConvexPosPolygon n z) (hdiam : ∀ i j, ‖z i - z j‖ ≤ 2) :
    perimeter n z ≤ 4 * n * Real.sin (Real.pi / (2 * n)) := by
  have hn := hconv.1
  let : NeZero n := ⟨by omega⟩
  rw [perimeter_edges]
  apply sorted_perimeter (fun i => z (i+slot n 1) - z i)
  intro t
  simp only [folded_height]
  exact diameter_width hconv hdiam _ (Complex.norm_exp_ofReal_mul_I (π-t))

def discComplex {n : ℕ} (z : Fin n → ℂ) : ℂ := ∏ i, ∏ j ∈ univ.erase i, (z i-z j)

theorem norm_discComplex {n : ℕ} (z : Fin n → ℂ) : ‖discComplex z‖ = discProd n z := by
  simp only [discProd_erase, discComplex, norm_prod]

theorem collision_zero {n : ℕ} {z : Fin n → ℂ} {i j : Fin n} (hne : i ≠ j)
    (he : z i = z j) : discProd n z = 0 := by
  rw [discProd_erase]
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)
  simp [he]

theorem disc_translate {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    discProd n (fun i => z i - w) = discProd n z := by
  simp [discProd,sub_sub_sub_cancel_right]

theorem maximal_tuple {n : ℕ} [NeZero n] : ∃ w : Fin n → ℂ, (∀ i j, ‖w i-w j‖ ≤ 2) ∧
    ∀ z : Fin n → ℂ, (∀ i j, ‖z i-z j‖ ≤ 2) → discProd n z ≤ discProd n w := by
  let S := {w : Fin n → ℂ | ∀ i j, ‖w i-w j‖ ≤ 2}
  let K := Set.univ.pi (fun _ : Fin n => Metric.closedBall (0 : ℂ) 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hne : (K ∩ S).Nonempty := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i _
      simp
    · intro i j
      simp
  have hcont : Continuous (discProd n) := by
    rw [show discProd n = fun w => ‖discComplex w‖ from funext fun w => (norm_discComplex w).symm]
    unfold discComplex
    fun_prop
  obtain ⟨w,hw,hmax⟩ := (hK.inter_right hS).exists_isMaxOn hne hcont.continuousOn
  refine ⟨w,hw.2,fun z hz => ?_⟩
  rw [← disc_translate z (z 0)]
  apply hmax
  constructor
  · intro i _
    simpa [Metric.mem_closedBall] using hz i 0
  · intro i j
    simpa only [sub_sub_sub_cancel_right] using hz i j

open Filter Topology in
theorem reaches_diameter {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℂ) (hw : ∀ i j, ‖w i - w j‖ ≤ 2)
    (hp : 0 < discProd n w)
    (hmax : ∀ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) → discProd n z ≤ discProd n w)
    (i : Fin n) : ∃ j, ‖w i - w j‖ = 2 := by
  by_contra! h
  let v := fun (x : ℂ) (k : Fin n) => if k = i then x else w k
  have he : v (w i) = w := by funext k; dsimp [v]; split <;> simp_all only
  let P := fun x => discComplex (v x)
  have hd : Differentiable ℂ P := by
    have hv : ∀ k, Differentiable ℂ (fun x => v x k) := by
      intro k
      by_cases hk : k = i <;> simp only [v,hk,ite_true,ite_false] <;> fun_prop
    dsimp only [P,discComplex]
    fun_prop
  have hnear : ∀ᶠ x in 𝓝 (w i), ∀ j, ‖x - w j‖ < 2 := by
    rw [Filter.eventually_all]
    intro j
    exact (isOpen_lt (by fun_prop : Continuous (fun x : ℂ => ‖x - w j‖)) continuous_const).mem_nhds
      ((hw i j).lt_of_ne (h j))
  have hm : IsLocalMax (Norm.norm ∘ P) (w i) := by
    filter_upwards [hnear] with x hx
    change ‖discComplex (v x)‖ ≤ ‖discComplex (v (w i))‖
    rw [he,norm_discComplex,norm_discComplex]
    apply hmax
    intro a b
    dsimp [v]
    split_ifs
    · simp
    · exact (hx _).le
    · rw [norm_sub_rev]; exact (hx _).le
    · exact hw a b
  have hloc : P =ᶠ[𝓝 (w i)] (fun _ => P (w i)) :=
    Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hd) hm
  have han : AnalyticOnNhd ℂ P Set.univ := fun z _ => hd.analyticAt z
  have hglobal := han.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ (w i)) hloc
  obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro heq; have := congrArg Fin.val heq; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro heq; exact hi (congrArg Fin.val heq)⟩
  have heq : discComplex (v (w j)) = discComplex (v (w i)) := hglobal (Set.mem_univ (w j))
  rw [he] at heq
  have hz : discProd n (v (w j)) = 0 := collision_zero hj (by simp [v])
  rw [← norm_discComplex, heq, norm_discComplex] at hz
  exact hp.ne' hz

theorem exposed_vertex {n : ℕ} (w : Fin n → ℂ) (hw : ∀ i j, ‖w i-w j‖ ≤ 2)
    (hp : 0 < discProd n w) (i j : Fin n) (hij : ‖w i-w j‖ = 2) :
    ∃ u : ℂ, ∀ k, k ≠ i → height u (w i) < height u (w k) := by
  refine ⟨star (w j - w i) * Complex.I, fun k hk => ?_⟩
  have hki : w k ≠ w i := fun he => hp.ne' (collision_zero hk he)
  have hpos := sq_pos_of_pos (norm_sub_pos_iff.mpr hki)
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hw k j) 2
  have heq := congrArg (fun a : ℝ => a ^ 2) hij
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hpos hle heq
  simp [height]
  nlinarith

theorem no_ray_aux (o a b u v : ℂ) (ha : height u o < height u a)
    (ho : height v a < height v o) (hb : height v a < height v b) (he : orient o a b = 0) :
    height u b < height u a := by
  have hdet : (height u a - height u o) * (height v b - height v a) =
      (height u a - height u b) * (height v o - height v a) := by
    simp only [height, Complex.mul_im, orient_eq] at *
    linear_combination (u.im*v.re - u.re*v.im)*he
  have hpos := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  rw [hdet] at hpos
  exact sub_pos.mp (pos_of_mul_pos_left hpos (sub_pos.mpr ho).le)

def lateral (u x : ℂ) : ℝ := -(x*u).re

theorem slope_orient (u o a b : ℂ) (ha : height u o < height u a) (hb : height u o < height u b)
    (hs : (lateral u a - lateral u o) / (height u a - height u o) ≤
      (lateral u b - lateral u o) / (height u b - height u o)) : 0 ≤ orient o a b := by
  have hu : u ≠ 0 := by intro h; simp [h,height] at ha
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [Complex.sq_norm, Complex.normSq_apply] at hpos
  rw [div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)] at hs
  apply nonneg_of_mul_nonneg_left _ hpos
  simp only [orient_eq, lateral, height, Complex.mul_im, Complex.mul_re] at hs ⊢
  linarith

theorem anchor_order {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (hex : ∀ i, ∃ u, ∀ j, j ≠ i → height u (w i) < height u (w j)) :
    ∃ σ : Equiv.Perm (Fin n), σ 0 = 0 ∧ ∀ i j, 0 < i → i < j →
      0 < orient (w 0) (w (σ i)) (w (σ j)) := by
  choose U hU using hex
  let u := U 0
  let key : Fin n → WithBot ℝ := fun i => if i = 0 then ⊥ else
    ↑((lateral u (w i) - lateral u (w 0)) / (height u (w i) - height u (w 0)))
  let σ := Tuple.sort key
  have hsort : ∀ i j, i ≤ j → key (σ i) ≤ key (σ j) := fun _ _ h => Tuple.monotone_sort key h
  have h0 : σ 0 = 0 := by
    by_contra he
    have hh := hsort 0 (σ.symm 0) (Fin.zero_le _)
    rw [σ.apply_symm_apply] at hh
    simp [key,he] at hh
  refine ⟨σ,h0,?_⟩
  intro i j hi hij
  have ha : σ i ≠ 0 := h0 ▸ σ.injective.ne hi.ne'
  have hb : σ j ≠ 0 := h0 ▸ σ.injective.ne (hi.trans hij).ne'
  have hc := σ.injective.ne hij.ne
  have hs := hsort i j hij.le
  simp only [key,ite_eq_right ha,ite_eq_right hb,WithBot.coe_le_coe] at hs
  refine (slope_orient u _ _ _ (hU _ _ ha) (hU _ _ hb) hs).lt_of_ne ?_
  intro he
  have h1 := no_ray_aux _ _ _ u _ (hU _ _ ha) (hU _ _ ha.symm) (hU _ _ hc.symm) he.symm
  have hr : orient (w 0) (w (σ j)) (w (σ i)) = 0 := by
    rw [orient_eq] at he ⊢
    linarith
  exact h1.asymm (no_ray_aux _ _ _ u _ (hU _ _ hb) (hU _ _ hb.symm) (hU _ _ hc) hr)

theorem exposed_order {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n → ℂ)
    (hex : ∀ i, ∃ u, ∀ j, j ≠ i → height u (w i) < height u (w j)) :
    ∃ σ : Equiv.Perm (Fin n), StrictlyConvexPosPolygon n (w ∘ σ) := by
  obtain ⟨σ,h0,hs⟩ := anchor_order w hex
  refine ⟨σ,hn,?_,?_⟩
  · rw [perimeter_edges]
    apply sum_pos' (fun i _ => norm_nonneg _)
    have h1 : slot n 1 ≠ 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [slot_val (by omega),Fin.val_zero] at hv
      omega
    obtain ⟨u,hu⟩ := hex (σ 0)
    refine ⟨0,mem_univ _,norm_sub_pos_iff.mpr ?_⟩
    simp only [zero_add,Function.comp_apply]
    intro he
    have := hu _ (σ.injective.ne h1)
    rw [he] at this
    exact lt_irrefl _ this
  intro i j k hij hjk
  simp only [Function.comp_apply]
  rcases (Fin.zero_le i).eq_or_lt with hi|hi
  · subst i
    rw [h0]
    exact hs _ _ hij hjk
  obtain ⟨u,hu⟩ := hex (σ j)
  have ho : height u (w (σ j)) < height u (w 0) := by
    have hh := hu _ (σ.injective.ne (hi.trans hij).ne)
    rwa [h0] at hh
  have ha := hu _ (σ.injective.ne hij.ne)
  have hc := hu _ (σ.injective.ne hjk.ne')
  have hab := hs _ _ hi hij
  have hbc := hs _ _ (hi.trans hij) hjk
  have he : (height u (w (σ i)) - height u (w (σ j))) * orient (w 0) (w (σ j)) (w (σ k)) +
      (height u (w (σ k)) - height u (w (σ j))) * orient (w 0) (w (σ i)) (w (σ j)) =
      (height u (w 0) - height u (w (σ j))) * orient (w (σ i)) (w (σ j)) (w (σ k)) := by
    simp only [height,Complex.mul_im,orient_eq]
    ring
  have hh := add_pos (mul_pos (sub_pos.mpr ha) hbc) (mul_pos (sub_pos.mpr hc) hab)
  rw [he] at hh
  exact pos_of_mul_pos_right hh (sub_pos.mpr ho).le

theorem disc_permute {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    discProd n (z ∘ σ) = discProd n z := by
  unfold discProd
  rw [← Equiv.prod_comp σ (fun i => ∏ j, if i = j then (1 : ℝ) else ‖z i - z j‖)]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp σ (fun j => if σ i = j then (1 : ℝ) else ‖z (σ i) - z j‖)]
  simp

theorem diameter_reduction {n : ℕ} (_ho : Odd n) (hn : 5 ≤ n)
    (hpoly : ∀ w : Fin n → ℂ, StrictlyConvexPosPolygon n w →
      discProd n w ≤ (n : ℝ) ^ n * (perimeter n w / (2 * n * Real.sin (Real.pi / n))) ^ (n * (n - 1))) :
    ∀ z : Fin n → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) →
      discProd n z ≤ (1 / Real.cos (Real.pi / (2 * n))) ^ (n * (n - 1)) * (n : ℝ) ^ n := by
  let : NeZero n := ⟨by omega⟩
  intro z hz
  obtain ⟨w,hw,hmax⟩ := maximal_tuple (n := n)
  refine (hmax z hz).trans ?_
  by_cases hp : 0 < discProd n w
  · have hex : ∀ i, ∃ u, ∀ j, j ≠ i → height u (w i) < height u (w j) := by
      intro i
      obtain ⟨j,hj⟩ := reaches_diameter (by omega) w hw hp hmax i
      exact exposed_vertex w hw hp i j hj
    obtain ⟨σ,hσ⟩ := exposed_order (by omega) w hex
    rw [← disc_permute w σ]
    exact perimeter_to_diameter (by omega) hσ.2.1.le
      (reinhardt_perimeter hσ fun i j => hw (σ i) (σ j)) (hpoly _ hσ)
  · have hc := cos_half_pos (n := n) (by omega)
    exact (le_of_not_gt hp).trans (by positivity)

end Conjectures.Erdos.P1045.Geometry

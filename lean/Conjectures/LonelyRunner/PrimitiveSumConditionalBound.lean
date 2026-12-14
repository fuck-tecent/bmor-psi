import Mathlib
namespace LR19Aux
open scoped BigOperators RealInnerProductSpace
open Finset hiding sum_apply mem_map
open Submodule hiding add_mem sub_mem smul_mem sum_mem coe_sum coe_add mem_map
open Matrix (det_mul det_diagonal det_transpose det_one det_of_isUpperTriangular of_apply transpose_apply diagonal_apply diagonal_mul map_apply)
open LinearMap (ker range domRestrict mem_ker finrank_range_add_finrank_ker)
open Module (finrank finrank_pi finrank_self finrank_eq_card_basis)
open Fin (castLE castLE_injective cons_zero cons_succ sum_univ_succ sum_univ_castSucc prod_univ_succ succ_ne_zero succ_injective val_zero val_castLE)
open Fintype (card_option card_coe card_subtype_compl card_unique card_pos_iff sum_option)
noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
lemma rho_nonneg (x : ℝ) : 0 ≤ rho x := by unfold rho; exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
lemma rho_zero : rho 0 = 0 := by simp [rho]
lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + k) = rho x := by simp [rho, Int.fract_add_intCast]
lemma rho_sub_int (x : ℝ) (k : ℤ) : rho (x - k) = rho x := by
  have h : x - k = x + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [h, rho_add_int]
lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  unfold rho
  by_cases hx : Int.fract x = 0
  · have h1 : ∃ k : ℤ, x = k := by
      refine ⟨⌊x⌋, ?_⟩
      have := Int.fract_add_floor x
      linarith
    rcases h1 with ⟨k, rfl⟩
    have h2 : (-(k : ℝ)) = ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [h2, Int.fract_intCast, Int.fract_intCast]
  · rw [Int.fract_neg hx]
    have h1 : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [h1, min_comm]
lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - k| := by
  unfold rho
  set f := Int.fract x
  set n := ⌊x⌋
  have hfx : x = f + n := by
    have := Int.fract_add_floor x
    linarith
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  have hsub : x - k = f + ((n - k : ℤ) : ℝ) := by push_cast; linarith
  rw [hsub]
  rcases le_or_gt k n with hkn | hnk
  · have h0 : (0 : ℝ) ≤ ((n - k : ℤ) : ℝ) := by
      exact_mod_cast Int.sub_nonneg.mpr hkn
    have h1 : f ≤ |f + ((n - k : ℤ) : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
    exact le_trans (min_le_left _ _) h1
  · have hle : n + 1 ≤ k := Int.add_one_le_iff.mpr hnk
    have h1 : ((n - k : ℤ) : ℝ) ≤ -1 := by
      have : n - k ≤ -1 := by omega
      exact_mod_cast this
    have h2 : 1 - f ≤ |f + ((n - k : ℤ) : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
    exact le_trans (min_le_right _ _) h2
lemma exists_int_rho_eq_abs_sub (x : ℝ) : ∃ k : ℤ, rho x = |x - k| := by
  unfold rho
  set f := Int.fract x
  set n := ⌊x⌋
  have hfx : x = f + n := by
    have := Int.fract_add_floor x
    linarith
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  by_cases h : f ≤ 1 - f
  · refine ⟨n, ?_⟩
    rw [min_eq_left h, hfx]
    have : f + n - n = f := by ring
    rw [this, abs_of_nonneg hf0]
  · refine ⟨n + 1, ?_⟩
    rw [min_eq_right (le_of_not_ge h), hfx]
    have : f + n - ((n + 1 : ℤ) : ℝ) = -(1 - f) := by push_cast; ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
lemma rho_ge_sub_abs (x y : ℝ) : rho x - |y - x| ≤ rho y := by
  obtain ⟨k, hk⟩ := exists_int_rho_eq_abs_sub y
  have h1 : rho x ≤ |x - k| := rho_le_abs_sub_int x k
  have h2 : |x - k| ≤ |y - k| + |y - x| := by
    calc |x - k| = |(y - k) - (y - x)| := by ring_nf
      _ ≤ |y - k| + |y - x| := abs_sub _ _
  linarith
lemma ce_all_real {n : ℕ} [NeZero n] {v : Fin n → ℕ}
    (hce : ∀ t : ℝ, 0 < t → ∃ i, rho ((v i : ℝ) * t) < 1 / 20) :
    ∀ t : ℝ, ∃ i, rho ((v i : ℝ) * t) < 1 / 20 := by
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨i, hi⟩ := hce (-t) (by linarith)
    refine ⟨i, ?_⟩
    have h1 : (v i : ℝ) * (-t) = -((v i : ℝ) * t) := by ring
    rw [h1, rho_neg] at hi; exact hi
  · refine ⟨0, ?_⟩
    simp [rho_zero]
  · exact hce t ht
lemma prod_1add_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hfs
    have hih := ih hfs
    nlinarith
lemma prod_1add_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i + (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_1add_sum s f hfs
    have hpair :
        ∑ i ∈ insert a s, ∑ j ∈ (insert a s).erase i, f i * f j = (∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j) + 2 * f a * ∑ j ∈ s, f j := by
      rw [sum_insert ha, erase_insert ha]
      have h1 : ∑ j ∈ s, f a * f j = f a * ∑ j ∈ s, f j := by rw [mul_sum]
      have h2 : ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, f i * f j = (∑ i ∈ s, f i * f a) + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hia : a ≠ i := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia, sum_insert (by simp [ha])]
      have h3 : ∑ i ∈ s, f i * f a = f a * ∑ i ∈ s, f i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, h2, h3]; ring
    rw [sum_insert ha, hpair]; nlinarith
lemma shape_ge_1 {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    let m := (univ.exists_max_image v univ_nonempty).choose
    let M := v m
    let q : Fin n → ℝ := fun i => 1 + 2 * (v i / M) - (v i / M) ^ 2
    (∑ i, v i) ^ 2 ≤ (∏ i, q i) * ∑ i, (v i) ^ 2 / q i := by
  intro m M q
  have hm_spec := (univ.exists_max_image v univ_nonempty).choose_spec
  have hM_pos : 0 < M := hv m
  have hle_M : ∀ i, v i ≤ M := fun i => hm_spec.2 i (mem_univ i)
  set u : Fin n → ℝ := fun i => v i / M
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (hv i) hM_pos
  have hu_le : ∀ i, u i ≤ 1 := fun i => (div_le_one hM_pos).mpr (hle_M i)
  have hu_m : u m = 1 := div_self (ne_of_gt hM_pos)
  set a : Fin n → ℝ := fun i => 2 * u i - (u i) ^ 2
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => by
    have := hu_pos i; have := hu_le i; dsimp [a]; nlinarith
  have hq_eq : ∀ i, q i = 1 + a i := fun i => by dsimp [q, a, u]; ring
  have hq_pos : ∀ i, 0 < q i := fun i => by rw [hq_eq]; linarith [ha_nonneg i]
  have hq_m : q m = 2 := by
    dsimp [q]
    have : v m / M = 1 := hu_m
    rw [this]; norm_num
  suffices hmain : (∑ i, u i) ^ 2 ≤ ∑ i, (u i) ^ 2 * ∏ j ∈ univ.erase i, q j by
    have hprod_eq : (∏ i, q i) * ∑ i, (v i) ^ 2 / q i = M ^ 2 * ∑ i, (u i) ^ 2 * ∏ j ∈ univ.erase i, q j := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hsplit : ∏ j, q j = q i * ∏ j ∈ univ.erase i, q j := (mul_prod_erase univ q (mem_univ i)).symm
      have hvi : v i = M * u i := by dsimp [u]; field_simp [ne_of_gt hM_pos]
      rw [hsplit, hvi]
      field_simp [ne_of_gt (hq_pos i)]
    have hsum_eq : ∑ i, v i = M * ∑ i, u i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp [u]; field_simp [ne_of_gt hM_pos]
    rw [hprod_eq, hsum_eq, mul_pow]; exact mul_le_mul_of_nonneg_left hmain (sq_nonneg M)
  set s : Finset (Fin n) := univ.erase m
  have hrhs_split :
      ∑ i, (u i) ^ 2 * ∏ j ∈ univ.erase i, q j = (∏ j ∈ s, (1 + a j)) +
        ∑ i ∈ s, 2 * (u i) ^ 2 * ∏ j ∈ s.erase i, (1 + a j) := by
    rw [← add_sum_erase _ _ (mem_univ m)]; congr 1
    · rw [hu_m, one_pow, one_mul]
      exact prod_congr rfl fun j _ => hq_eq j
    · refine sum_congr rfl fun i hi => ?_
      have him : m ∈ univ.erase i := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, mem_univ m⟩
      rw [← mul_prod_erase _ q him, hq_m]
      have herase : (univ.erase i).erase m = s.erase i := erase_right_comm
      rw [herase]
      have hprod : ∏ j ∈ s.erase i, q j = ∏ j ∈ s.erase i, (1 + a j) := prod_congr rfl fun j _ => hq_eq j
      rw [hprod]; ring
  have hterm_m :
      1 + ∑ j ∈ s, a j + (1 / 2 : ℝ) * ∑ j ∈ s, ∑ k ∈ s.erase j, a j * a k ≤ ∏ j ∈ s, (1 + a j) :=
    prod_1add_pairs s a (fun j _ => ha_nonneg j)
  have hterm_s :
      ∑ i ∈ s, 2 * (u i) ^ 2 * (1 + ∑ k ∈ s.erase i, a k) ≤ ∑ i ∈ s, 2 * (u i) ^ 2 * ∏ k ∈ s.erase i, (1 + a k) := by
    refine sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left
      (prod_1add_sum (s.erase i) a (fun k _ => ha_nonneg k))
      (by positivity)
  have hlhs_expand :
      (∑ i, u i) ^ 2 = 1 + ∑ j ∈ s, (2 * u j + (u j) ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, u j * u k := by
    rw [← add_sum_erase _ _ (mem_univ m), hu_m]
    have hsq : (∑ j ∈ s, u j) ^ 2 = (∑ j ∈ s, (u j) ^ 2) + ∑ j ∈ s, ∑ k ∈ s.erase j, u j * u k := by
      rw [sq, sum_mul]; rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_sum, ← add_sum_erase _ _ hj, sq]
    rw [show (1 + ∑ j ∈ s, u j) ^ 2 = 1 + 2 * ∑ j ∈ s, u j + (∑ j ∈ s, u j) ^ 2 by ring]; rw [hsq, mul_sum, sum_add_distrib]; ring
  have hsymm :
      ∑ i ∈ s, ∑ k ∈ s.erase i, (2 * (u i) ^ 2 * a k) = ∑ i ∈ s, ∑ k ∈ s.erase i, (2 * (u k) ^ 2 * a i) := by
    have h1 : ∀ f : Fin n → Fin n → ℝ,
        ∑ i ∈ s, ∑ k ∈ s.erase i, f i k = ∑ i ∈ s, ∑ k ∈ s, if k ≠ i then f i k else 0 := by
      intro f
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]; congr 1; ext k; simp [mem_erase, and_comm]
    rw [h1, h1, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  have hpairs :
      ∑ j ∈ s, ∑ k ∈ s.erase j, u j * u k ≤ (1 / 2 : ℝ) * ∑ j ∈ s, ∑ k ∈ s.erase j, a j * a k +
          ∑ j ∈ s, ∑ k ∈ s.erase j, 2 * (u j) ^ 2 * a k := by
    have hcomb :
        (1 / 2 : ℝ) * ∑ j ∈ s, ∑ k ∈ s.erase j, a j * a k + ∑ j ∈ s, ∑ k ∈ s.erase j, 2 * (u j) ^ 2 * a k =
        ∑ j ∈ s, ∑ k ∈ s.erase j,
          ((1 / 2 : ℝ) * (a j * a k + 2 * (u j) ^ 2 * a k + 2 * (u k) ^ 2 * a j)) := by
      have hhalf : ∑ j ∈ s, ∑ k ∈ s.erase j, 2 * (u j) ^ 2 * a k = (1 / 2 : ℝ) * (∑ j ∈ s, ∑ k ∈ s.erase j, 2 * (u j) ^ 2 * a k +
            ∑ j ∈ s, ∑ k ∈ s.erase j, 2 * (u k) ^ 2 * a j) := by
        rw [← hsymm]; ring
      rw [hhalf]; simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [hcomb]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    have huj0 := hu_pos j; have huj1 := hu_le j
    have huk0 := hu_pos k; have huk1 := hu_le k
    have hdiff :
        (1 / 2 : ℝ) * (a j * a k + 2 * (u j) ^ 2 * a k + 2 * (u k) ^ 2 * a j) - u j * u k = (1 / 2 : ℝ) * (u j * u k) * (2 * (1 - u j * u k) + u j * (2 - u k) + 2 * u k) := by
      dsimp [a]; ring
    have hfac1 : 0 ≤ 1 - u j * u k := by nlinarith
    have hfac2 : 0 ≤ u j * (2 - u k) := by nlinarith
    have hpos : 0 ≤ (1 / 2 : ℝ) * (u j * u k) * (2 * (1 - u j * u k) + u j * (2 - u k) + 2 * u k) := by positivity
    linarith
  have hsingletons :
      ∑ j ∈ s, (2 * u j + (u j) ^ 2) = (∑ j ∈ s, a j) + ∑ j ∈ s, 2 * (u j) ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => by dsimp [a]; ring
  have hterm_s_expand :
      ∑ i ∈ s, 2 * (u i) ^ 2 * (1 + ∑ k ∈ s.erase i, a k) = (∑ i ∈ s, 2 * (u i) ^ 2) + ∑ i ∈ s, ∑ k ∈ s.erase i, 2 * (u i) ^ 2 * a k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => by rw [mul_add, mul_one, mul_sum]
  rw [hlhs_expand, hrhs_split, hsingletons]; linarith [hterm_m, hterm_s, hterm_s_expand, hpairs]
lemma ellip_sub_cube {n : ℕ} [NeZero n] (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    {M : ℝ} (hM_pos : 0 < M) (hvM : ∀ i, v i ≤ M)
    (y : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (hy : ∑ i, (y i) ^ 2 / (1 + 2 * (v i / M) - (v i / M) ^ 2) ≤ β ^ 2) :
    ∃ t : ℝ, ∀ i, |y i + t * v i| ≤ β := by
  set q : Fin n → ℝ := fun i => 1 + 2 * (v i / M) - (v i / M) ^ 2
  have hq_pos : ∀ i, 0 < q i := fun i => by
    have h1 : 0 < v i / M := div_pos (hv i) hM_pos
    have h2 : v i / M ≤ 1 := (div_le_one hM_pos).mpr (hvM i)
    dsimp [q]; nlinarith
  have hpair : ∀ i j : Fin n, (-β - y i) / v i ≤ (β - y j) / v j := by
    intro i j
    have hvi := hv i
    have hvj := hv j
    suffices hdiff : v i * y j - v j * y i ≤ (v i + v j) * β by
      rw [div_le_div_iff₀ hvi hvj]; linarith
    by_cases hij : i = j
    · subst hij
      have : 0 ≤ (v i + v i) * β := by positivity
      linarith
    · have hcs : (v i * y j - v j * y i) ^ 2 ≤ ((v i) ^ 2 * q j + (v j) ^ 2 * q i) * ((y j) ^ 2 / q j + (y i) ^ 2 / q i) := by
        have hqi := hq_pos i; have hqj := hq_pos j
        have hnonneg : 0 ≤ (v i * y i * q j + v j * y j * q i) ^ 2 / (q i * q j) := by positivity
        have hid : ((v i) ^ 2 * q j + (v j) ^ 2 * q i) * ((y j) ^ 2 / q j + (y i) ^ 2 / q i) - (v i * y j - v j * y i) ^ 2 = (v i * y i * q j + v j * y j * q i) ^ 2 / (q i * q j) := by
          field_simp [ne_of_gt hqi, ne_of_gt hqj]
          ring
        linarith
      have hsum2 : (y j) ^ 2 / q j + (y i) ^ 2 / q i ≤ β ^ 2 := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ univ := subset_univ _
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun k => (y k) ^ 2 / q k) hsub
          (fun k _ _ => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos k)))
        rw [sum_pair hij] at hle; linarith
      have hq_pair : (v i) ^ 2 * q j + (v j) ^ 2 * q i ≤ (v i + v j) ^ 2 := by
        have hui : v i / M ≤ 1 := (div_le_one hM_pos).mpr (hvM i)
        have huj : v j / M ≤ 1 := (div_le_one hM_pos).mpr (hvM j)
        have hui0 : 0 < v i / M := div_pos (hv i) hM_pos
        have huj0 : 0 < v j / M := div_pos (hv j) hM_pos
        have hscaled : (v i / M) ^ 2 * q j + (v j / M) ^ 2 * q i ≤ (v i / M + v j / M) ^ 2 := by
          dsimp [q]
          have hfac : (v i / M + v j / M) ^ 2 - ((v i / M) ^ 2 * (1 + 2 * (v j / M) - (v j / M) ^ 2) +
                (v j / M) ^ 2 * (1 + 2 * (v i / M) - (v i / M) ^ 2)) =
              2 * (v i / M) * (v j / M) * (1 - v i / M) * (1 - v j / M) := by ring
          have : 0 ≤ 2 * (v i / M) * (v j / M) * (1 - v i / M) * (1 - v j / M) := by
            have := sub_nonneg.mpr hui; have := sub_nonneg.mpr huj
            positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_left hscaled (sq_nonneg M)
        have hMne : M ≠ 0 := ne_of_gt hM_pos
        have hL : M ^ 2 * ((v i / M) ^ 2 * q j + (v j / M) ^ 2 * q i) = (v i) ^ 2 * q j + (v j) ^ 2 * q i := by field_simp [hMne]
        have hR : M ^ 2 * (v i / M + v j / M) ^ 2 = (v i + v j) ^ 2 := by field_simp [hMne]
        linarith
      have hsq : (v i * y j - v j * y i) ^ 2 ≤ ((v i + v j) * β) ^ 2 := by
        have hqi := hq_pos i; have hqj := hq_pos j
        calc (v i * y j - v j * y i) ^ 2
            ≤ ((v i) ^ 2 * q j + (v j) ^ 2 * q i) * ((y j) ^ 2 / q j + (y i) ^ 2 / q i) := hcs
          _ ≤ (v i + v j) ^ 2 * β ^ 2 := mul_le_mul hq_pair hsum2 (by positivity) (sq_nonneg _)
          _ = ((v i + v j) * β) ^ 2 := by ring
      nlinarith [sq_nonneg (v i * y j - v j * y i - (v i + v j) * β),
                 mul_pos (add_pos hvi hvj) hβ]
  let t : ℝ := univ.sup' univ_nonempty (fun i => (-β - y i) / v i)
  refine ⟨t, fun i => ?_⟩
  have h1 : (-β - y i) / v i ≤ t := Finset.le_sup' (f := fun j => (-β - y j) / v j) (mem_univ i)
  have h2 : t ≤ (β - y i) / v i := sup'_le _ _ fun j _ => hpair j i
  have hvi := hv i
  rw [div_le_iff₀ hvi] at h1; rw [le_div_iff₀ hvi] at h2; rw [abs_le]
  constructor <;> linarith
lemma ex_pos_few :
    ∀ k : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (V : Submodule ℚ (ι → ℚ)),
      finrank ℚ V = k + 1 →
      (∃ v ∈ V, ∀ i, 0 < v i) →
      ∃ a ∈ V, (∀ i, 0 < a i) ∧ (univ.image a).card + (k + 1) ≤ Fintype.card ι + 1 := by
  intro k
  induction k with
  | zero =>
    intro ι _ _ V _ ⟨v, hvV, hv_pos⟩
    refine ⟨v, hvV, hv_pos, ?_⟩
    have hcard : (univ.image v).card ≤ Fintype.card ι := by simpa using card_image_le (f := v) (s := univ)
    omega
  | succ k ih =>
    intro ι _ _ V hdim ⟨v, hvV, hv_pos⟩
    have hcard_pos : 0 < Fintype.card ι := by
      have h1 := finrank_le V
      rw [finrank_pi] at h1; omega
    have : Nonempty ι := card_pos_iff.mp hcard_pos
    have hex_u : ∃ u ∈ V, u ∉ span ℚ ({v} : Set (ι → ℚ)) := by
      by_contra h
      push Not at h
      have hle : V ≤ span ℚ ({v} : Set (ι → ℚ)) := fun x hx => h x hx
      have h1 : finrank ℚ V ≤ finrank ℚ (span ℚ ({v} : Set (ι → ℚ))) := finrank_mono hle
      have h2 : finrank ℚ (span ℚ ({v} : Set (ι → ℚ))) ≤ 1 := by simpa using finrank_span_le_card ({v} : Set (ι → ℚ))
      omega
    rcases hex_u with ⟨u, huV, hu_not_span⟩
    let r : ι → ℚ := fun i => u i / v i
    obtain ⟨j_min, _, hj_min⟩ := univ.exists_min_image r univ_nonempty
    obtain ⟨j_max, _, hj_max⟩ := univ.exists_max_image r univ_nonempty
    have hlt : r j_min < r j_max := by
      have hle : r j_min ≤ r j_max := hj_min j_max (mem_univ _)
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        apply hu_not_span; rw [mem_span_singleton]
        refine ⟨r j_min, funext fun i => ?_⟩
        have hri : r i = r j_min := le_antisymm (heq ▸ hj_max i (mem_univ _)) (hj_min i (mem_univ _))
        have hvi : v i ≠ 0 := ne_of_gt (hv_pos i)
        simp only [Pi.smul_apply, smul_eq_mul]; rw [← hri]; dsimp [r]; exact div_mul_cancel₀ _ hvi
    let c : ℚ := (r j_min + r j_max) / 2
    let u' : ι → ℚ := u - c • v
    have hu'V : u' ∈ V := V.sub_mem huV (V.smul_mem c hvV)
    have hr' : ∀ i, u' i / v i = r i - c := fun i => by
      dsimp [u', r]
      have hvi : v i ≠ 0 := ne_of_gt (hv_pos i)
      field_simp [hvi]
    have hu'_min_neg : u' j_min < 0 := by
      have h1 : u' j_min / v j_min < 0 := by rw [hr']; dsimp [c]; linarith
      rw [div_lt_iff₀ (hv_pos j_min)] at h1; linarith
    have hu'_max_pos : 0 < u' j_max := by
      have h1 : 0 < u' j_max / v j_max := by rw [hr']; dsimp [c]; linarith
      rw [lt_div_iff₀ (hv_pos j_max)] at h1; linarith
    have hj_ne : j_min ≠ j_max := fun h => by rw [h] at hu'_min_neg; linarith
    let lam : ℚ := (v j_min - v j_max) / (u' j_max - u' j_min)
    let w0 : ι → ℚ := v + lam • u'
    have hw0V : w0 ∈ V := V.add_mem hvV (V.smul_mem lam hu'V)
    have hden_pos : 0 < u' j_max - u' j_min := by linarith
    have hw0_eq : w0 j_min = w0 j_max := by
      dsimp [w0, lam]
      field_simp [ne_of_gt hden_pos]
      ring
    have hw0_pos : ∀ i, 0 < w0 i := by
      intro i
      have hvi := hv_pos i
      have hvmin := hv_pos j_min
      have hvmax := hv_pos j_max
      have h1 : u' j_min / v j_min ≤ u' i / v i := by rw [hr', hr']; linarith [hj_min i (mem_univ _)]
      have h2 : u' i / v i ≤ u' j_max / v j_max := by rw [hr', hr']; linarith [hj_max i (mem_univ _)]
      have h1' : v i * u' j_min ≤ v j_min * u' i := by rw [div_le_div_iff₀ hvmin hvi] at h1; linarith
      have h2' : v j_max * u' i ≤ v i * u' j_max := by rw [div_le_div_iff₀ hvi hvmax] at h2; linarith
      have hnum : 0 < v i * (u' j_max - u' j_min) + (v j_min - v j_max) * u' i := by
        rcases le_or_gt (u' i) 0 with hui | hui
        · have : 0 < v i * u' j_max := mul_pos hvi hu'_max_pos
          have : 0 ≤ -v j_max * u' i := by nlinarith
          linarith
        · have : 0 < v j_min * u' i := mul_pos hvmin hui
          have : 0 < -(v i * u' j_min) := by nlinarith
          linarith
      have heq : w0 i = (v i * (u' j_max - u' j_min) + (v j_min - v j_max) * u' i) / (u' j_max - u' j_min) := by
        dsimp [w0, lam]
        field_simp [ne_of_gt hden_pos]
      rw [heq]; exact div_pos hnum hden_pos
    let f : V →ₗ[ℚ] ℚ :=
      { toFun := fun x => x.1 j_min - x.1 j_max
        map_add' := fun x y => by simp; ring
        map_smul' := fun r x => by simp; ring }
    have hf_surj : range f = ⊤ := by
      rw [eq_top_iff]; intro q _
      have hfu' : f ⟨u', hu'V⟩ ≠ 0 := by dsimp [f]; linarith
      refine ⟨(q / f ⟨u', hu'V⟩) • ⟨u', hu'V⟩, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu']
    have hker_dim : finrank ℚ (ker f) = k + 1 := by
      have hrn := finrank_range_add_finrank_ker f
      rw [hf_surj, finrank_top, finrank_self, hdim] at hrn; omega
    let V' : Submodule ℚ (ι → ℚ) := (ker f).map V.subtype
    have hV'_le : V' ≤ V := by rintro x ⟨y, _, rfl⟩; exact y.2
    have hV'_dim : finrank ℚ V' = k + 1 := by rw [finrank_map_subtype_eq]; exact hker_dim
    have hw0V' : w0 ∈ V' := by
      refine ⟨⟨w0, hw0V⟩, ?_, rfl⟩
      change f ⟨w0, hw0V⟩ = 0; dsimp [f]; linarith
    have hV'_eq : ∀ x ∈ V', x j_min = x j_max := by
      rintro x ⟨y, hy, rfl⟩
      have hfy : f y = 0 := hy
      dsimp [f] at hfy; change y.1 j_min = y.1 j_max; linarith
    let proj : (ι → ℚ) →ₗ[ℚ] ({i : ι // i ≠ j_max} → ℚ) :=
      { toFun := fun x i => x i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let W : Submodule ℚ ({i : ι // i ≠ j_max} → ℚ) := V'.map proj
    have hproj_inj : Set.InjOn proj V' := by
      intro x hx y hy hxy
      funext i
      by_cases hi : i = j_max
      · subst hi
        rw [← hV'_eq x hx, ← hV'_eq y hy]; exact congrFun hxy ⟨j_min, hj_ne⟩
      · exact congrFun hxy ⟨i, hi⟩
    have hW_dim : finrank ℚ W = k + 1 := by
      have hker0 : ker (proj.domRestrict V') = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨x, hx⟩ h0; rw [mem_ker] at h0
        have h1 : proj x = proj 0 := by simpa [LinearMap.domRestrict_apply] using h0
        have h2 := hproj_inj hx V'.zero_mem h1
        exact Subtype.ext h2
      have hrange : range (proj.domRestrict V') = W := by ext y; simp [W, Submodule.mem_map]
      have hrn := finrank_range_add_finrank_ker (proj.domRestrict V')
      rw [hrange, hker0, finrank_bot, add_zero, hV'_dim] at hrn; exact hrn
    have hw0W : ∃ w ∈ W, ∀ i : {i : ι // i ≠ j_max}, 0 < w i := ⟨proj w0, mem_map_of_mem hw0V', fun i => hw0_pos i.1⟩
    obtain ⟨b, hbW, hb_pos, hb_card⟩ := ih W hW_dim hw0W
    rcases hbW with ⟨a, haV', rfl⟩
    refine ⟨a, hV'_le haV', ?_, ?_⟩
    · intro i
      by_cases hi : i = j_max
      · subst hi
        rw [← hV'_eq a haV']; exact hb_pos ⟨j_min, hj_ne⟩
      · exact hb_pos ⟨i, hi⟩
    · have himg : univ.image a ⊆ univ.image (proj a) := by
        intro q hq
        rcases mem_image.mp hq with ⟨i, _, rfl⟩
        by_cases hi : i = j_max
        · subst hi
          rw [← hV'_eq a haV']; exact mem_image.mpr ⟨⟨j_min, hj_ne⟩, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩
      have hle := card_le_card himg
      have hsub_card : Fintype.card {i : ι // i ≠ j_max} + 1 = Fintype.card ι := by
        have h1 : Fintype.card {i : ι // ¬ i = j_max} = Fintype.card ι - Fintype.card {i : ι // i = j_max} := card_subtype_compl (fun i : ι => i = j_max)
        have h2 : Fintype.card {i : ι // i = j_max} = 1 := card_unique
        change Fintype.card {i : ι // ¬ i = j_max} + 1 = Fintype.card ι; omega
      omega
lemma ex_sep_pt
    (hLRC : ∀ m : ℕ, 1 ≤ m → m < 19 → ∀ w : Fin m → ℕ, (∀ i, 0 < w i) → ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((m : ℝ) + 1) ≤ rho ((w i : ℝ) * t))
    (r : ℕ) (hr1 : 1 ≤ r) (hr18 : r ≤ 18)
    (V : Submodule ℚ (Fin 19 → ℚ))
    (hdim : finrank ℚ V = r + 1)
    (hv_mem : ∃ v ∈ V, ∀ i, 0 < v i) :
    ∃ a ∈ V, ∃ t : ℝ, 0 < t ∧ ∀ i : Fin 19, 1 / (20 - (r : ℝ)) ≤ rho ((a i : ℝ) * t) := by
  obtain ⟨a, haV, ha_pos, ha_card⟩ := ex_pos_few r V hdim hv_mem
  have hcard19 : Fintype.card (Fin 19) = 19 := Fintype.card_fin 19
  rw [hcard19] at ha_card
  obtain ⟨D, hD_pos, hD_dvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i : Fin 19, (a i).den ∣ D :=
    ⟨∏ i : Fin 19, (a i).den, prod_pos fun i _ => (a i).pos,
      fun i => dvd_prod_of_mem (fun j : Fin 19 => (a j).den) (mem_univ i)⟩
  let b_int : Fin 19 → ℤ := fun i => (a i).num * ((D / (a i).den : ℕ) : ℤ)
  have hb_eq : ∀ i : Fin 19, ((b_int i : ℚ)) = (D : ℚ) * a i := by
    intro i
    have hdvd : (a i).den ∣ D := hD_dvd i
    have hDmul : ((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ) = (D : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((a i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (a i).pos)
    have hnum_div : ((a i).num : ℚ) / ((a i).den : ℚ) = a i := Rat.num_div_den (a i)
    dsimp [b_int]; push_cast
    calc ((a i).num : ℚ) * ((D / (a i).den : ℕ) : ℚ)
        = (((a i).num : ℚ) / ((a i).den : ℚ)) * (((D / (a i).den : ℕ) : ℚ) * ((a i).den : ℚ)) := by field_simp [hden_ne]
      _ = a i * (D : ℚ) := by rw [hnum_div, hDmul]
      _ = (D : ℚ) * a i := mul_comm _ _
  have hb_pos : ∀ i : Fin 19, 0 < b_int i := by
    intro i
    have h1 : (0 : ℚ) < (b_int i : ℚ) := by rw [hb_eq]; exact mul_pos (Nat.cast_pos.mpr hD_pos) (ha_pos i)
    exact_mod_cast h1
  let b : Fin 19 → ℕ := fun i => (b_int i).toNat
  have hb_nat_eq : ∀ i : Fin 19, (b i : ℚ) = (D : ℚ) * a i := by
    intro i
    have h1 : ((b i : ℕ) : ℤ) = b_int i := Int.toNat_of_nonneg (le_of_lt (hb_pos i))
    have h2 : ((b i : ℕ) : ℚ) = (b_int i : ℚ) := by exact_mod_cast h1
    rw [h2, hb_eq]
  have hb_nat_pos : ∀ i : Fin 19, 0 < b i := fun i => Int.lt_toNat.mpr (by simpa using hb_pos i)
  let S : Finset ℕ := univ.image b
  let m : ℕ := S.card
  have hm_pos : 1 ≤ m := by
    have : b 0 ∈ S := mem_image.mpr ⟨0, mem_univ _, rfl⟩
    exact one_le_card.mpr ⟨b 0, this⟩
  have hm_le_a : m ≤ (univ.image a).card := by
    have hS_eq : S = (univ.image a).image (fun q : ℚ => ((D : ℚ) * q).num.toNat) := by
      ext y; simp only [S, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨a i, ⟨i, rfl⟩, ?_⟩
        rw [← hb_nat_eq i]
        simp
      · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hb_nat_eq i]
        simp
    dsimp [m]; rw [hS_eq]; exact card_image_le
  have hm_bound : m + r ≤ 19 := by omega
  have hm_lt19 : m < 19 := by omega
  let e : Fin m ≃ {x : ℕ // x ∈ S} := (Fintype.equivFinOfCardEq (card_coe S)).symm
  let w : Fin m → ℕ := fun j => (e j).1
  have hw_pos : ∀ j : Fin m, 0 < w j := by
    intro j
    have hmem : (e j).1 ∈ S := (e j).2
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    dsimp [w]; rw [← hi]; exact hb_nat_pos i
  obtain ⟨t, ht_pos, ht⟩ := hLRC m hm_pos hm_lt19 w hw_pos
  refine ⟨a, haV, (D : ℝ) * t, mul_pos (Nat.cast_pos.mpr hD_pos) ht_pos, fun i => ?_⟩
  have hbi_mem : b i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  let j : Fin m := e.symm ⟨b i, hbi_mem⟩
  have hwj : w j = b i := by simp [w, j]
  have hrho := ht j
  rw [hwj] at hrho
  have hcast : ((a i : ℝ) * ((D : ℝ) * t)) = (b i : ℝ) * t := by
    have hq : ((b i : ℚ) : ℝ) = (((D : ℚ) * a i : ℚ) : ℝ) := congrArg (fun x : ℚ => (x : ℝ)) (hb_nat_eq i)
    push_cast at hq; linarith [mul_comm (D : ℝ) (a i : ℝ), congrArg (· * t) hq]
  rw [hcast]
  have hden_le : (m : ℝ) + 1 ≤ 20 - (r : ℝ) := by
    have : (m + r + 1 : ℕ) ≤ 20 := by omega
    have hR : ((m + r + 1 : ℕ) : ℝ) ≤ (20 : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  exact le_trans (one_div_le_one_div_of_le hm1_pos hden_le) hrho
private lemma card_lt_fin {d r : ℕ} (hr : r ≤ d) :
    (univ.filter fun i : Fin d => i.1 < r).card = r := by
  have h1 : univ.filter (fun i : Fin d => i.1 < r) = univ.image (castLE hr) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [h1, card_image_of_injective univ (castLE_injective hr)]
  simp
private lemma card_ge_fin {m k : ℕ} (hk : k ≤ m) :
    (univ.filter fun j : Fin m => k ≤ j.1).card = m - k := by
  let f : Fin (m - k) → Fin m := fun j => ⟨k + j.1, by omega⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  have h1 : univ.filter (fun j : Fin m => k ≤ j.1) = univ.image f := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hj; exact ⟨⟨j.1 - k, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    · rintro ⟨l, rfl⟩; dsimp [f]; omega
  rw [h1, card_image_of_injective univ hf]
  simp
private lemma sum_lt_castLE {m d r : ℕ} (hm : m ≤ d) (hr : r ≤ m) (f : Fin d → ℝ) :
    ∑ j : Fin m with j.1 < r, f (castLE hm j) = ∑ i : Fin d with i.1 < r, f i := by
  refine sum_bij (fun p _ => castLE hm p) ?_ ?_ ?_ ?_
  · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  · intro _ _ _ _ h; exact castLE_injective hm h
  · intro i hi
    have hlt : i.1 < r := (mem_filter.mp hi).2
    exact ⟨⟨i.1, lt_of_lt_of_le hlt hr⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
  · intro _ _; rfl
private lemma sum_sdiff_inter {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    ∑ x ∈ A, f x = (∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x := by
  rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
lemma sort_psum_ge {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (c t : Fin d → ℝ)
    (hc_pos : ∀ i, 0 < c i)
    (hc_ratio : ∀ i : Fin d, (hi : i.1 + 1 < d) → c i ≤ ρ * c ⟨i.1 + 1, hi⟩)
    (ht_ratio : ∀ i : Fin d, (hi : i.1 + 1 < d) → ρ * t i ≤ t ⟨i.1 + 1, hi⟩)
    (hpref : ∀ r : ℕ, r ≤ d → ∑ i : Fin d with i.1 < r, c i ≤ ∑ i : Fin d with i.1 < r, t i) :
    ∀ r : ℕ, r ≤ d → ∑ i : Fin d with i.1 < r, c i ≤ ∑ i : Fin d with i.1 < r, t (Tuple.sort t i) := by
  have ht_pos : ∀ i : Fin d, 0 < t i := by
    intro i
    have haux : ∀ s : ℕ, (hs : s < d) → 0 < t ⟨s, hs⟩ := by
      intro s
      induction s with
      | zero =>
        intro hs
        have h1 := hpref 1 (by omega)
        have hf : univ.filter (fun x : Fin d => x.1 < 1) = {⟨0, hs⟩} := by ext x; simp [Fin.ext_iff]
        rw [hf, sum_singleton, sum_singleton] at h1; exact lt_of_lt_of_le (hc_pos _) h1
      | succ s ihs =>
        intro hs; exact lt_of_lt_of_le (mul_pos hρ0 (ihs (by omega))) (ht_ratio ⟨s, by omega⟩ hs)
    exact haux i.1 i.2
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  set σ : Equiv.Perm (Fin d) := Tuple.sort t
  have hs_mono : Monotone (t ∘ σ) := Tuple.monotone_sort t
  let I : Finset (Fin d) := (univ.filter fun i : Fin d => i.1 < r).image σ
  have hI_nonempty : I.Nonempty := by
    refine ⟨σ ⟨0, by omega⟩, mem_image.mpr ⟨⟨0, by omega⟩, ?_, rfl⟩⟩
    simp [Nat.pos_of_ne_zero hr0]
  have hI_card : I.card = r := by rw [card_image_of_injective _ σ.injective, card_lt_fin hr]
  have hsum_I : ∑ i ∈ I, t i = ∑ i : Fin d with i.1 < r, t (σ i) := by rw [sum_image (fun _ _ _ _ h => σ.injective h)]
  rw [← hsum_I]
  let mFin : Fin d := I.max' hI_nonempty
  let m : ℕ := mFin.1 + 1
  have hm_le_d : m ≤ d := mFin.2
  have hI_sub_m : ∀ x ∈ I, x.1 < m := fun x hx => Nat.lt_succ_of_le (Finset.le_max' I x hx)
  have hr_le_m : r ≤ m := by
    have hsub : I ⊆ univ.filter (fun x : Fin d => x.1 < m) := fun x hx => mem_filter.mpr ⟨mem_univ x, hI_sub_m x hx⟩
    have hcard_m := card_lt_fin hm_le_d
    have := card_le_card hsub
    omega
  let tm : Fin m → ℝ := fun j => t (castLE hm_le_d j)
  let τ : Equiv.Perm (Fin m) := Tuple.sort tm
  let u : Fin m → ℝ := fun j => tm (τ j)
  have hu_mono : Monotone u := Tuple.monotone_sort tm
  let rPrev : Fin d := ⟨r - 1, by omega⟩
  have hI_le_rPrev : ∀ x ∈ I, t x ≤ t (σ rPrev) := by
    intro x hx
    rcases mem_image.mp hx with ⟨j, hj, rfl⟩
    have hjlt : j.1 < r := (mem_filter.mp hj).2
    exact hs_mono (show j ≤ rPrev by change j.1 ≤ r - 1; omega)
  have hnotI_ge_rPrev : ∀ x : Fin d, x ∉ I → t (σ rPrev) ≤ t x := by
    intro x hx
    have hlt : ¬ (σ.symm x).1 < r := by intro h; apply hx; exact mem_image.mpr ⟨σ.symm x, mem_filter.mpr ⟨mem_univ _, h⟩, by simp⟩
    have hle : rPrev ≤ σ.symm x := by change r - 1 ≤ (σ.symm x).1; omega
    have := hs_mono hle
    simpa [Function.comp] using this
  let I_m : Finset (Fin m) := univ.filter fun j : Fin m => castLE hm_le_d j ∈ I
  have hI_eq_img : I = I_m.image (castLE hm_le_d) := by
    ext x; simp only [I_m, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hx; exact ⟨⟨x.1, hI_sub_m x hx⟩, hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  have hIm_card : I_m.card = r := by rw [hI_eq_img, card_image_of_injective I_m (castLE_injective hm_le_d)] at hI_card; exact hI_card
  have hsum_Im : ∑ j ∈ I_m, tm j = ∑ i ∈ I, t i := by rw [hI_eq_img, sum_image (fun _ _ _ _ h => castLE_injective hm_le_d h)]
  let val : ℝ := t (σ rPrev)
  let P : Finset (Fin m) := (univ.filter fun j : Fin m => j.1 < r).image τ
  have hP_card : P.card = r := by rw [card_image_of_injective _ τ.injective, card_lt_fin hr_le_m]
  have hsum_u_eq : ∑ j : Fin m with j.1 < r, u j = ∑ j ∈ I_m, tm j := by
    have hsumP : ∑ j ∈ P, tm j = ∑ j : Fin m with j.1 < r, u j := by rw [sum_image (fun _ _ _ _ h => τ.injective h)]
    rw [← hsumP]
    have hdiff_card : (P \ I_m).card = (I_m \ P).card := by
      have h1 := card_sdiff_add_card_inter P I_m
      have h2 := card_sdiff_add_card_inter I_m P
      rw [inter_comm] at h2; omega
    have hP_le : ∑ j ∈ P, tm j ≤ ∑ j ∈ I_m, tm j := by
      let rM : Fin m := ⟨r - 1, by omega⟩
      have hP_max : ∀ j ∈ P, tm j ≤ u rM := by
        intro j hj
        rcases mem_image.mp hj with ⟨k, hk, rfl⟩
        exact hu_mono (show k ≤ rM by change k.1 ≤ r - 1; have := (mem_filter.mp hk).2; omega)
      have hnotP_min : ∀ j : Fin m, j ∉ P → u rM ≤ tm j := by
        intro j hj
        have hlt : ¬ (τ.symm j).1 < r := by intro h; apply hj; exact mem_image.mpr ⟨τ.symm j, mem_filter.mpr ⟨mem_univ _, h⟩, by simp⟩
        have hle : rM ≤ τ.symm j := by change r - 1 ≤ (τ.symm j).1; omega
        have := hu_mono hle
        simpa [u] using this
      have h1 : ∑ j ∈ P \ I_m, tm j ≤ (P \ I_m).card • u rM := by
        calc ∑ j ∈ P \ I_m, tm j
            ≤ ∑ _j ∈ P \ I_m, u rM := sum_le_sum fun j hj => hP_max j (mem_sdiff.mp hj).1
          _ = (P \ I_m).card • u rM := by simp
      have h2 : (I_m \ P).card • u rM ≤ ∑ j ∈ I_m \ P, tm j := by
        calc (I_m \ P).card • u rM
            = ∑ _j ∈ I_m \ P, u rM := by simp
          _ ≤ ∑ j ∈ I_m \ P, tm j := sum_le_sum fun j hj => hnotP_min j (mem_sdiff.mp hj).2
      have hspP := sum_sdiff_inter P I_m tm
      have hspI := sum_sdiff_inter I_m P tm
      rw [inter_comm I_m P] at hspI; rw [hdiff_card] at h1; linarith
    have hI_le : ∑ j ∈ I_m, tm j ≤ ∑ j ∈ P, tm j := by
      have h1 : ∑ j ∈ I_m \ P, tm j ≤ (I_m \ P).card • val := by
        calc ∑ j ∈ I_m \ P, tm j
            ≤ ∑ _j ∈ I_m \ P, val := sum_le_sum fun j hj => hI_le_rPrev _ (mem_filter.mp (mem_sdiff.mp hj).1).2
          _ = (I_m \ P).card • val := by simp
      have h2 : (P \ I_m).card • val ≤ ∑ j ∈ P \ I_m, tm j := by
        calc (P \ I_m).card • val
            = ∑ _j ∈ P \ I_m, val := by simp
          _ ≤ ∑ j ∈ P \ I_m, tm j := sum_le_sum fun j hj =>
                hnotI_ge_rPrev _ (by
                  intro hmem; exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, hmem⟩))
      have hspP := sum_sdiff_inter P I_m tm
      have hspI := sum_sdiff_inter I_m P tm
      rw [inter_comm I_m P] at hspI; rw [hdiff_card] at h2; linarith
    exact le_antisymm hP_le hI_le
  have htm_le_ur : tm ⟨m - 1, by omega⟩ ≤ u ⟨r - 1, by omega⟩ := by
    let rM : Fin m := ⟨r - 1, by omega⟩
    let lastM : Fin m := ⟨m - 1, by omega⟩
    have hlast_in_Im : lastM ∈ I_m := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have heq : castLE hm_le_d lastM = mFin := by ext; change m - 1 = mFin.1; dsimp [m]
      rw [heq]; exact max'_mem I hI_nonempty
    by_cases hcmp : tm lastM ≤ u rM
    · exact hcmp
    · exfalso
      push Not at hcmp
      have hlt_val : u rM < val := lt_of_lt_of_le hcmp (hI_le_rPrev _ (mem_filter.mp hlast_in_Im).2)
      have hP_sub_Im : P ⊆ I_m := by
        intro j hj
        rcases mem_image.mp hj with ⟨k, hk, rfl⟩
        have hle : u k ≤ u rM := hu_mono (show k ≤ rM by change k.1 ≤ r - 1; have := (mem_filter.mp hk).2; omega)
        have hlt' : tm (τ k) < val := lt_of_le_of_lt hle hlt_val
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hnot
        have := hnotI_ge_rPrev _ hnot
        linarith
      have hP_eq_Im : P = I_m := eq_of_subset_of_card_le hP_sub_Im (by omega)
      have hlast_in_P : lastM ∈ P := hP_eq_Im ▸ hlast_in_Im
      rcases mem_image.mp hlast_in_P with ⟨k, hk, hk_eq⟩
      have hle : u k ≤ u rM := hu_mono (show k ≤ rM by change k.1 ≤ r - 1; have := (mem_filter.mp hk).2; omega)
      have : tm lastM = u k := by dsimp [u]; rw [hk_eq]
      linarith
  have hgap : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m),
      u ⟨k - 1, by omega⟩ < ρ * u ⟨k, hkm⟩ →
      (∀ j : Fin m, j.1 < k ↔ (τ j).1 < k) := by
    intro k hk1 hkm hgap_k
    let uk : ℝ := u ⟨k - 1, by omega⟩
    let uk1 : ℝ := u ⟨k, hkm⟩
    have huk1_pos : 0 < uk1 := ht_pos _
    have huk_lt : uk < uk1 := by nlinarith
    let U : Finset (Fin m) := univ.filter fun p : Fin m => uk1 ≤ tm p
    have hU_eq : U = (univ.filter fun j : Fin m => k ≤ j.1).image τ := by
      ext p; simp only [U, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hp
        refine ⟨τ.symm p, ?_, by simp⟩
        by_contra hlt
        push Not at hlt
        have hle : u (τ.symm p) ≤ uk := hu_mono (show τ.symm p ≤ ⟨k - 1, by omega⟩ by change (τ.symm p).1 ≤ k - 1; omega)
        have : u (τ.symm p) = tm p := by simp [u]
        linarith
      · rintro ⟨j, hj, rfl⟩
        exact hu_mono (show ⟨k, hkm⟩ ≤ j from hj)
    have hU_up : ∀ (p : ℕ) (hp : p + 1 < m),
        (⟨p, by omega⟩ : Fin m) ∈ U → (⟨p + 1, hp⟩ : Fin m) ∈ U := by
      intro p hp hpU
      have htp : uk1 ≤ tm ⟨p, by omega⟩ := (mem_filter.mp hpU).2
      have hrat : ρ * tm ⟨p, by omega⟩ ≤ tm ⟨p + 1, hp⟩ := ht_ratio ⟨p, by omega⟩ (lt_of_lt_of_le hp hm_le_d)
      have hgt : uk < tm ⟨p + 1, hp⟩ := by nlinarith
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hlt
      push Not at hlt
      have hnotU : (⟨p + 1, hp⟩ : Fin m) ∉ U := by simp [U, hlt]
      rw [hU_eq] at hnotU
      have hlt_k : (τ.symm ⟨p + 1, hp⟩).1 < k := by
        by_contra hge
        push Not at hge; apply hnotU; exact mem_image.mpr ⟨τ.symm ⟨p + 1, hp⟩, mem_filter.mpr ⟨mem_univ _, hge⟩, by simp⟩
      have hle_uk : u (τ.symm ⟨p + 1, hp⟩) ≤ uk := hu_mono (show τ.symm ⟨p + 1, hp⟩ ≤ ⟨k - 1, by omega⟩ by change _ ≤ k - 1; omega)
      have : u (τ.symm ⟨p + 1, hp⟩) = tm ⟨p + 1, hp⟩ := by simp [u]
      linarith
    have hU_card : U.card = m - k := by rw [hU_eq, card_image_of_injective _ τ.injective, card_ge_fin (le_of_lt hkm)]
    have hU_nonempty : U.Nonempty := card_pos.mp (by omega)
    let p0 : Fin m := U.min' hU_nonempty
    have hU_ge_p0 : ∀ p : Fin m, p0.1 ≤ p.1 → p ∈ U := by
      intro p hp
      have haux : ∀ d' : ℕ, (hd' : p0.1 + d' < m) → (⟨p0.1 + d', hd'⟩ : Fin m) ∈ U := by
        intro d'
        induction d' with
        | zero => intro hd'; convert min'_mem U hU_nonempty
        | succ d' ihd => intro hd'; exact hU_up (p0.1 + d') hd' (ihd (by omega))
      have heq : p = ⟨p0.1 + (p.1 - p0.1), by omega⟩ := by ext; dsimp; omega
      rw [heq]; exact haux (p.1 - p0.1) (by omega)
    have hU_iff_p0 : ∀ p : Fin m, p ∈ U ↔ p0.1 ≤ p.1 := fun p => ⟨fun hp => min'_le U p hp, hU_ge_p0 p⟩
    have hp0_eq : p0.1 = k := by
      have hU_eq2 : U = univ.filter (fun p : Fin m => p0.1 ≤ p.1) := by ext p; simp [hU_iff_p0]
      have hcard2 := card_ge_fin (le_of_lt p0.2)
      rw [hU_eq2, hcard2] at hU_card; omega
    intro j
    have hj_iff : k ≤ j.1 ↔ τ j ∈ U := by
      rw [hU_eq, mem_image]
      constructor
      · intro hj; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
      · rintro ⟨j', hj', heq⟩
        have := τ.injective heq
        subst this; exact (mem_filter.mp hj').2
    rw [hU_iff_p0, hp0_eq] at hj_iff; omega
  have hno_gap_ge : ∀ (k : ℕ) (hkr : r ≤ k) (hkm : k < m),
      ρ * u ⟨k, hkm⟩ ≤ u ⟨k - 1, by omega⟩ := by
    intro k hkr hkm
    by_contra hlt
    push Not at hlt
    have hiff := hgap k (by omega) hkm hlt
    have hlast_ge : k ≤ (τ.symm ⟨m - 1, by omega⟩).1 := by
      by_contra hlt'
      push Not at hlt'
      have := (hiff (τ.symm ⟨m - 1, by omega⟩)).mp hlt'
      simp at this; omega
    have hle1 : u ⟨k, hkm⟩ ≤ tm ⟨m - 1, by omega⟩ := by
      have := hu_mono (show ⟨k, hkm⟩ ≤ τ.symm ⟨m - 1, by omega⟩ from hlast_ge)
      simpa [u] using this
    have hle2 : u ⟨r - 1, by omega⟩ ≤ u ⟨k - 1, by omega⟩ := hu_mono (show (⟨r - 1, by omega⟩ : Fin m) ≤ ⟨k - 1, by omega⟩ by change r - 1 ≤ k - 1; omega)
    have hu_pos : 0 < u ⟨k, hkm⟩ := ht_pos _
    nlinarith [htm_le_ur]
  let gaps : Finset ℕ := (Finset.range r).filter fun k => ∃ (hk1 : 1 ≤ k) (hkm : k < m), u ⟨k - 1, by omega⟩ < ρ * u ⟨k, hkm⟩
  let a : ℕ := if hne : gaps.Nonempty then gaps.max' hne else 0
  have ha_lt_r : a < r := by
    dsimp [a]
    split_ifs with hne
    · exact mem_range.mp (mem_filter.mp (max'_mem gaps hne)).1
    · omega
  have ha_le_m : a ≤ m := by omega
  have ha_pref : ∑ j : Fin d with j.1 < a, c j ≤ ∑ j : Fin m with j.1 < a, u j := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have hne : gaps.Nonempty := by
        by_contra h
        simp [a, h] at ha0
      have ha_mem : a ∈ gaps := by simp [a, hne, max'_mem]
      rcases (mem_filter.mp ha_mem).2 with ⟨ha1, ham, hgap_a⟩
      have hiff := hgap a ha1 ham hgap_a
      have hsum_eq : ∑ j : Fin m with j.1 < a, u j = ∑ j : Fin d with j.1 < a, t j := by
        have h1 : (univ.filter fun j : Fin m => j.1 < a).image τ = univ.filter fun j : Fin m => j.1 < a := by
          ext p; simp only [mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact (hiff j).mp hj
          · intro hp; exact ⟨τ.symm p, (hiff (τ.symm p)).mpr (by simpa using hp), by simp⟩
        calc ∑ j : Fin m with j.1 < a, u j
            = ∑ p ∈ (univ.filter fun j : Fin m => j.1 < a).image τ, tm p := by rw [sum_image (fun _ _ _ _ h => τ.injective h)]
          _ = ∑ p : Fin m with p.1 < a, tm p := by rw [h1]
          _ = ∑ j : Fin d with j.1 < a, t j := sum_lt_castLE hm_le_d ha_le_m t
      rw [hsum_eq]; exact hpref a (by omega)
  have hno_gap_after_a : ∀ (k : ℕ) (hak : a < k) (hkm : k < m),
      ρ * u ⟨k, hkm⟩ ≤ u ⟨k - 1, by omega⟩ := by
    intro k hak hkm
    by_cases hkr : r ≤ k
    · exact hno_gap_ge k hkr hkm
    · by_contra hlt
      push Not at hlt
      have hk_in : k ∈ gaps := mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨by omega, hkm, hlt⟩⟩
      have hne : gaps.Nonempty := ⟨k, hk_in⟩
      have hle : k ≤ a := by simp only [a, hne, ↓reduceDIte]; exact Finset.le_max' gaps k hk_in
      omega
  have hu_pow : ∀ (j k : Fin m), a ≤ j.1 → j.1 ≤ k.1 → ρ ^ (k.1 - j.1) * u k ≤ u j := by
    intro j k haj hjk
    have haux : ∀ s : ℕ, (hs : j.1 + s < m) → ρ ^ s * u ⟨j.1 + s, hs⟩ ≤ u j := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        have hstep := hno_gap_after_a (j.1 + s + 1) (by omega) hs
        have hprev := ihs (by omega)
        have hpow : ρ ^ (s + 1) * u ⟨j.1 + (s + 1), hs⟩ = ρ ^ s * (ρ * u ⟨j.1 + s + 1, hs⟩) := by
          have hfin : (⟨j.1 + (s + 1), hs⟩ : Fin m) = ⟨j.1 + s + 1, hs⟩ := Fin.ext (by dsimp; omega)
          rw [pow_succ, hfin]; ring
        rw [hpow]; exact le_trans (mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt hρ0) s)) hprev
    have hk_eq : k = ⟨j.1 + (k.1 - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa [← hk_eq] using haux (k.1 - j.1) (by omega)
  have hc_pow : ∀ (j k : Fin m), j.1 ≤ k.1 → c (castLE hm_le_d j) ≤ ρ ^ (k.1 - j.1) * c (castLE hm_le_d k) := by
    intro j k hjk
    have haux : ∀ s : ℕ, (hs : j.1 + s < m) → c (castLE hm_le_d j) ≤ ρ ^ s * c (castLE hm_le_d ⟨j.1 + s, hs⟩) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        have hstep := hc_ratio ⟨j.1 + s, by omega⟩ (lt_of_lt_of_le hs hm_le_d)
        have hprev := ihs (by omega)
        have hpow : ρ ^ (s + 1) * c (castLE hm_le_d ⟨j.1 + (s + 1), hs⟩) = ρ ^ s * (ρ * c ⟨j.1 + s + 1, lt_of_lt_of_le hs hm_le_d⟩) := by
          rw [pow_succ]
          have hfin : castLE hm_le_d ⟨j.1 + (s + 1), hs⟩ = ⟨j.1 + s + 1, lt_of_lt_of_le hs hm_le_d⟩ := by ext; dsimp; omega
          rw [hfin]; ring
        rw [hpow]; exact le_trans hprev (mul_le_mul_of_nonneg_left hstep (pow_nonneg (le_of_lt hρ0) s))
    have hk_eq : k = ⟨j.1 + (k.1 - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
    simpa [← hk_eq] using haux (k.1 - j.1) (by omega)
  let Sr : Finset (Fin m) := univ.filter fun j : Fin m => a ≤ j.1 ∧ j.1 < r
  let Sm : Finset (Fin m) := univ.filter fun j : Fin m => r ≤ j.1
  let cm : Fin m → ℝ := fun j => c (castLE hm_le_d j)
  let Xr : ℝ := ∑ j ∈ Sr, u j
  let Xtail : ℝ := ∑ j ∈ Sm, u j
  let Cr : ℝ := ∑ j ∈ Sr, cm j
  let Ctail : ℝ := ∑ j ∈ Sm, cm j
  have hcross : Xtail * Cr ≤ Xr * Ctail := by
    dsimp [Xr, Xtail, Cr, Ctail]; rw [sum_mul, sum_mul]; simp only [mul_sum]; rw [sum_comm]
    refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
    have hj_mem := (mem_filter.mp hj).2
    have hk_mem := (mem_filter.mp hk).2
    have hjk : j.1 ≤ k.1 := by omega
    have hu_le := hu_pow j k hj_mem.1 hjk
    have hc_le := hc_pow j k hjk
    have huk_pos : 0 ≤ u k := le_of_lt (ht_pos _)
    have hck_pos : 0 < cm k := hc_pos _
    have hmul1 : u k * cm j ≤ u k * (ρ ^ (k.1 - j.1) * cm k) := mul_le_mul_of_nonneg_left hc_le huk_pos
    have hmul2 : (ρ ^ (k.1 - j.1) * u k) * cm k ≤ u j * cm k := mul_le_mul_of_nonneg_right hu_le (le_of_lt hck_pos)
    linarith [show u k * (ρ ^ (k.1 - j.1) * cm k) = (ρ ^ (k.1 - j.1) * u k) * cm k by ring]
  have hfilt_m : univ.filter (fun j : Fin m => j.1 < m) = univ := by ext j; simp
  have hsum_m_u : ∑ j : Fin m, u j = ∑ j : Fin d with j.1 < m, t j := by
    calc ∑ j : Fin m, u j = ∑ j : Fin m, tm j := Equiv.sum_comp τ tm
      _ = ∑ j : Fin m with j.1 < m, t (castLE hm_le_d j) := by rw [hfilt_m]
      _ = ∑ j : Fin d with j.1 < m, t j := sum_lt_castLE hm_le_d (le_refl m) t
  have hsum_m_c : ∑ j : Fin m, cm j = ∑ j : Fin d with j.1 < m, c j := by
    calc ∑ j : Fin m, cm j
        = ∑ j : Fin m with j.1 < m, c (castLE hm_le_d j) := by rw [hfilt_m]
      _ = ∑ j : Fin d with j.1 < m, c j := sum_lt_castLE hm_le_d (le_refl m) c
  have hdisj_a_Sr : Disjoint (univ.filter fun j : Fin m => j.1 < a) Sr := by rw [disjoint_left]; intro j hj1 hj2; simp only [Sr, mem_filter, mem_univ, true_and] at hj1 hj2; omega
  have hunion_a_Sr : (univ.filter fun j : Fin m => j.1 < a) ∪ Sr = univ.filter fun j : Fin m => j.1 < r := by
    ext j; simp only [Sr, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj_r_Sm : Disjoint (univ.filter fun j : Fin m => j.1 < r) Sm := by rw [disjoint_left]; intro j hj1 hj2; simp only [Sm, mem_filter, mem_univ, true_and] at hj1 hj2; omega
  have hunion_r_Sm : (univ.filter fun j : Fin m => j.1 < r) ∪ Sm = univ := by ext j; simp only [Sm, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hr_u_eq : ∑ j : Fin m with j.1 < r, u j = (∑ j : Fin m with j.1 < a, u j) + Xr := by rw [← sum_union hdisj_a_Sr, hunion_a_Sr]
  have hsplit_u : ∑ j : Fin m, u j = (∑ j : Fin m with j.1 < a, u j) + Xr + Xtail := by rw [← hr_u_eq, ← sum_union hdisj_r_Sm, hunion_r_Sm]
  have hr_c_eq : ∑ j : Fin d with j.1 < r, c j = (∑ j : Fin d with j.1 < a, c j) + Cr := by
    rw [← sum_lt_castLE hm_le_d hr_le_m c, ← sum_lt_castLE hm_le_d ha_le_m c]; change ∑ j : Fin m with j.1 < r, cm j = (∑ j : Fin m with j.1 < a, cm j) + ∑ j ∈ Sr, cm j
    rw [← sum_union hdisj_a_Sr, hunion_a_Sr]
  have hsplit_c : ∑ j : Fin m, cm j = (∑ j : Fin d with j.1 < a, c j) + Cr + Ctail := by rw [← hr_c_eq, ← sum_lt_castLE hm_le_d hr_le_m c]; change ∑ j : Fin m, cm j = (∑ j : Fin m with j.1 < r, cm j) + ∑ j ∈ Sm, cm j; rw [← sum_union hdisj_r_Sm, hunion_r_Sm]
  set Δ : ℝ := (∑ j : Fin m with j.1 < a, u j) - ∑ j : Fin d with j.1 < a, c j
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ha_pref
  have htot : Cr + Ctail ≤ Δ + Xr + Xtail := by
    have hpm := hpref m hm_le_d
    rw [← hsum_m_c, ← hsum_m_u, hsplit_c, hsplit_u] at hpm; linarith only [hpm]
  have hCr_pos : 0 < Cr := by
    refine sum_pos (fun j _ => hc_pos _) ?_
    refine ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ⟨le_refl a, ha_lt_r⟩⟩⟩
  have hCtail_nonneg : 0 ≤ Ctail := sum_nonneg fun j _ => le_of_lt (hc_pos _)
  have hCm_pos : 0 < Cr + Ctail := by linarith only [hCr_pos, hCtail_nonneg]
  have hkey : (Cr + Ctail) * Cr ≤ (Cr + Ctail) * (Δ + Xr) := by
    have h1 : Cr * (Cr + Ctail) ≤ Cr * (Δ + Xr + Xtail) := mul_le_mul_of_nonneg_left htot (le_of_lt hCr_pos)
    have h2 : 0 ≤ Ctail * Δ := mul_nonneg hCtail_nonneg hΔ
    linarith only [h1, h2, hcross,
      show (Cr + Ctail) * Cr = Cr * (Cr + Ctail) by ring,
      show (Cr + Ctail) * (Δ + Xr) = Cr * (Δ + Xr + Xtail) + Ctail * Δ + (Xr * Ctail - Xtail * Cr) by ring]
  have hfinal : Cr ≤ Δ + Xr := le_of_mul_le_mul_left hkey hCm_pos
  rw [← hsum_Im, ← hsum_u_eq, hr_c_eq, hr_u_eq]; linarith only [hfinal]
lemma prod_mono_psum {d : ℕ} (c s : Fin d → ℝ)
    (hc_pos : ∀ i, 0 < c i) (hs_pos : ∀ i, 0 < s i) (hs_mono : Monotone s)
    (hpref : ∀ r : ℕ, r ≤ d → ∑ i : Fin d with i.1 < r, c i ≤ ∑ i : Fin d with i.1 < r, s i) :
    ∏ i : Fin d, c i ≤ ∏ i : Fin d, s i := by
  by_cases hd : d = 0
  · subst hd; simp
  have hlog : ∑ i : Fin d, (Real.log (s i) - Real.log (c i)) ≥ 0 := by
    have hterm : ∀ i : Fin d, (s i - c i) / s i ≤ Real.log (s i) - Real.log (c i) := by
      intro i
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hc_pos i) (hs_pos i))
      rw [Real.log_div (ne_of_gt (hc_pos i)) (ne_of_gt (hs_pos i))] at h1
      have h2 : 1 - c i / s i = (s i - c i) / s i := by field_simp [ne_of_gt (hs_pos i)]
      linarith
    have hsum_ge : ∑ i : Fin d, (s i - c i) / s i ≤ ∑ i : Fin d, (Real.log (s i) - Real.log (c i)) := sum_le_sum fun i _ => hterm i
    have habel : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hrd : r ≤ d) → (1 / s ⟨r - 1, by omega⟩) * (∑ i : Fin d with i.1 < r, (s i - c i)) ≤
          ∑ i : Fin d with i.1 < r, (s i - c i) / s i := by
      intro r
      induction r with
      | zero => intro hr1; omega
      | succ r ihr =>
        intro _ hrd; simp only [Nat.add_sub_cancel]
        by_cases hr0 : r = 0
        · subst hr0
          have hf : univ.filter (fun i : Fin d => i.1 < 1) = {⟨0, by omega⟩} := by ext x; simp [Fin.ext_iff]
          rw [hf, sum_singleton, sum_singleton]; ring_nf; exact le_refl _
        · have hsplit : ∀ f : Fin d → ℝ,
              ∑ i : Fin d with i.1 < r + 1, f i = (∑ i : Fin d with i.1 < r, f i) + f ⟨r, by omega⟩ := by
            intro f
            have hf : univ.filter (fun i : Fin d => i.1 < r + 1) = insert ⟨r, by omega⟩ (univ.filter fun i : Fin d => i.1 < r) := by
              ext x; simp only [mem_filter, mem_univ, true_and, mem_insert,
                Fin.ext_iff]; omega
            rw [hf, sum_insert (by simp)]; ring
          rw [hsplit (fun i => s i - c i), hsplit (fun i => (s i - c i) / s i)]
          have hprev := ihr (by omega) (by omega)
          have hD_nonneg : 0 ≤ ∑ i : Fin d with i.1 < r, (s i - c i) := by rw [sum_sub_distrib]; exact sub_nonneg.mpr (hpref r (by omega))
          have hmono_inv : 1 / s ⟨r, by omega⟩ ≤ 1 / s ⟨r - 1, by omega⟩ :=
            one_div_le_one_div_of_le (hs_pos _)
              (hs_mono (show (⟨r - 1, by omega⟩ : Fin d) ≤ ⟨r, by omega⟩ by change r - 1 ≤ r; omega))
          have hstep : (1 / s ⟨r, by omega⟩) * (∑ i : Fin d with i.1 < r, (s i - c i)) ≤ (1 / s ⟨r - 1, by omega⟩) * (∑ i : Fin d with i.1 < r, (s i - c i)) :=
            mul_le_mul_of_nonneg_right hmono_inv hD_nonneg
          have hlast : (1 / s ⟨r, by omega⟩) * (s ⟨r, by omega⟩ - c ⟨r, by omega⟩) = (s ⟨r, by omega⟩ - c ⟨r, by omega⟩) / s ⟨r, by omega⟩ := by ring
          linarith
    have hfull := habel d (by omega) (le_refl d)
    have hfilt : univ.filter (fun i : Fin d => i.1 < d) = univ := by ext i; simp
    rw [hfilt] at hfull
    have hD_d : 0 ≤ ∑ i : Fin d, (s i - c i) := by
      rw [sum_sub_distrib]
      have hpd := hpref d (le_refl d)
      rw [hfilt] at hpd; exact sub_nonneg.mpr hpd
    have h0 : 0 ≤ (1 / s ⟨d - 1, by omega⟩) * ∑ i : Fin d, (s i - c i) := mul_nonneg (one_div_nonneg.mpr (le_of_lt (hs_pos _))) hD_d
    linarith
  have hexp : Real.exp (∑ i : Fin d, Real.log (c i)) ≤ Real.exp (∑ i : Fin d, Real.log (s i)) := by apply Real.exp_le_exp.mpr; rw [sum_sub_distrib] at hlog; linarith
  rw [Real.exp_sum, Real.exp_sum] at hexp
  have hL : ∏ i : Fin d, Real.exp (Real.log (c i)) = ∏ i : Fin d, c i := prod_congr rfl fun i _ => Real.exp_log (hc_pos i)
  have hR : ∏ i : Fin d, Real.exp (Real.log (s i)) = ∏ i : Fin d, s i := prod_congr rfl fun i _ => Real.exp_log (hs_pos i)
  linarith
lemma prod_min {d : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (c t : Fin d → ℝ)
    (hc_pos : ∀ i, 0 < c i) (ht_pos : ∀ i, 0 < t i)
    (hc_ratio : ∀ i : Fin d, (hi : i.1 + 1 < d) → c i ≤ ρ * c ⟨i.1 + 1, hi⟩)
    (ht_ratio : ∀ i : Fin d, (hi : i.1 + 1 < d) → ρ * t i ≤ t ⟨i.1 + 1, hi⟩)
    (hpref : ∀ r : ℕ, r ≤ d → ∑ i : Fin d with i.1 < r, c i ≤ ∑ i : Fin d with i.1 < r, t i) :
    ∏ i : Fin d, c i ≤ ∏ i : Fin d, t i := by
  let s : Fin d → ℝ := fun i => t (Tuple.sort t i)
  have hspref := sort_psum_ge hρ0 hρ1 c t hc_pos hc_ratio ht_ratio hpref
  have hprod_le := prod_mono_psum c s hc_pos (fun i => ht_pos _) (Tuple.monotone_sort t) hspref
  have hperm : ∏ i : Fin d, s i = ∏ i : Fin d, t i := Equiv.prod_comp (Tuple.sort t) t
  linarith
def B_rat (r : ℕ) : ℚ := 4 * (1 / (20 - (r : ℚ)) - 1 / 20) ^ 2
def c_rat (i : Fin 18) : ℚ := B_rat (i.1 + 1) - B_rat i.1
def c_num : Fin 18 → ℕ := ![1, 14, 22, 29, 7, 8, 44, 47, 49, 2, 2, 49, 47, 44, 8, 7, 29, 22]
def c_den : Fin 18 → ℕ := ![36100, 146205, 117045, 92480, 14400, 11025, 41405, 30420, 21780, 605, 405, 6480, 3920, 2205, 225, 100, 180, 45]
lemma B_rat_zero : B_rat 0 = 0 := by norm_num [B_rat]
lemma sum_c_eq_B (r : ℕ) (hr : r ≤ 18) :
    ∑ i : Fin 18 with i.1 < r, c_rat i = B_rat r := by
  induction r with
  | zero => simp [B_rat_zero]
  | succ r ih =>
    have hf : univ.filter (fun i : Fin 18 => i.1 < r + 1) = insert ⟨r, by omega⟩ (univ.filter fun i : Fin 18 => i.1 < r) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert,
        Fin.ext_iff]; omega
    rw [hf, sum_insert (by simp), ih (by omega)]; dsimp [c_rat]; ring
lemma c_rat_eq_div (i : Fin 18) : c_rat i = (c_num i : ℚ) / (c_den i : ℚ) := by fin_cases i <;> norm_num [c_rat, B_rat, c_num, c_den]
lemma c_rat_pos (i : Fin 18) : 0 < c_rat i := by
  rw [c_rat_eq_div]
  have h1 : 0 < c_num i := by revert i; decide
  have h2 : 0 < c_den i := by revert i; decide
  exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)
lemma c_rat_ratio (i : Fin 18) (hi : i.1 + 1 < 18) :
    c_rat i ≤ (3 / 4 : ℚ) * c_rat ⟨i.1 + 1, hi⟩ := by
  rw [c_rat_eq_div, c_rat_eq_div]
  have hden1 : (0 : ℚ) < (c_den i : ℚ) := Nat.cast_pos.mpr (by revert i; decide)
  have hden2 : (0 : ℚ) < (c_den ⟨i.1 + 1, hi⟩ : ℚ) := Nat.cast_pos.mpr (by revert i hi; decide)
  have hnat : 4 * c_num i * c_den ⟨i.1 + 1, hi⟩ ≤ 3 * c_num ⟨i.1 + 1, hi⟩ * c_den i := by revert i hi; decide
  have hq : (4 : ℚ) * (c_num i : ℚ) * (c_den ⟨i.1 + 1, hi⟩ : ℚ) ≤ (3 : ℚ) * (c_num ⟨i.1 + 1, hi⟩ : ℚ) * (c_den i : ℚ) := by exact_mod_cast hnat
  rw [show (3 / 4 : ℚ) * ((c_num ⟨i.1 + 1, hi⟩ : ℚ) / (c_den ⟨i.1 + 1, hi⟩ : ℚ)) = (3 * (c_num ⟨i.1 + 1, hi⟩ : ℚ)) / (4 * (c_den ⟨i.1 + 1, hi⟩ : ℚ)) by ring]
  rw [div_le_div_iff₀ hden1 (by positivity)]; linarith
lemma inv_flag_lt_sq :
    (1 : ℚ) < (29118232291370609660314 : ℚ) ^ 2 * ∏ i : Fin 18, c_rat i := by
  have hprod : ∏ i : Fin 18, c_rat i = ((∏ i : Fin 18, c_num i : ℕ) : ℚ) / ((∏ i : Fin 18, c_den i : ℕ) : ℚ) := by
    rw [prod_congr rfl fun i _ => c_rat_eq_div i, prod_div_distrib]; push_cast; rfl
  rw [hprod]
  have hden_pos : (0 : ℚ) < ((∏ i : Fin 18, c_den i : ℕ) : ℚ) := Nat.cast_pos.mpr (by decide)
  have hnat : ∏ i : Fin 18, c_den i < 29118232291370609660314 ^ 2 * ∏ i : Fin 18, c_num i := by decide
  have hq : ((∏ i : Fin 18, c_den i : ℕ) : ℚ) <
      (29118232291370609660314 : ℚ) ^ 2 * ((∏ i : Fin 18, c_num i : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [show (29118232291370609660314 : ℚ) ^ 2 * (((∏ i : Fin 18, c_num i : ℕ) : ℚ) / ((∏ i : Fin 18, c_den i : ℕ) : ℚ)) =
      ((29118232291370609660314 : ℚ) ^ 2 * ((∏ i : Fin 18, c_num i : ℕ) : ℚ)) / ((∏ i : Fin 18, c_den i : ℕ) : ℚ) by ring]
  rwa [one_lt_div hden_pos]
abbrev E19 := EuclideanSpace ℝ (Fin 19)
private lemma sp_add (K : Submodule ℝ E19) (w : E19) : K.starProjection w + Kᗮ.starProjection w = w :=
  starProjection_add_starProjection_orthogonal w
private lemma sp_mem (K : Submodule ℝ E19) (w : E19) : K.starProjection w ∈ K :=
  starProjection_apply_mem K w
private lemma sp_self {K : Submodule ℝ E19} {w : E19} : K.starProjection w = w ↔ w ∈ K :=
  starProjection_eq_self_iff
noncomputable def pSpan {d : ℕ} (b : Fin d → E19) (k : ℕ) : Submodule ℝ E19 := span ℝ (b '' {j : Fin d | j.1 < k})
noncomputable def gs {d : ℕ} (b : Fin d → E19) (i : Fin d) : E19 := (pSpan b i.1)ᗮ.starProjection (b i)
lemma pSpan_mono {d : ℕ} (b : Fin d → E19) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    pSpan b k₁ ≤ pSpan b k₂ := by
  apply span_mono; rintro x ⟨j, hj, rfl⟩; exact ⟨j, lt_of_lt_of_le hj h, rfl⟩
lemma pSpan_zero {d : ℕ} (b : Fin d → E19) : pSpan b 0 = ⊥ := by simp [pSpan]
lemma pSpan_succ {d : ℕ} (b : Fin d → E19) {k : ℕ} (hk : k < d) :
    pSpan b (k + 1) = pSpan b k ⊔ span ℝ {b ⟨k, hk⟩} := by
  unfold pSpan; rw [← span_union]; congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjk : j.1 < k
    · exact Or.inl ⟨j, hjk, rfl⟩
    · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      exact Or.inr (heq ▸ rfl)
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨⟨k, hk⟩, by dsimp; omega, rfl⟩
lemma gs_orth {d : ℕ} (b : Fin d → E19) (i : Fin d) :
    gs b i ∈ (pSpan b i.1)ᗮ :=
  sp_mem _ _
lemma gs_zero {d : ℕ} (hd : 0 < d) (b : Fin d → E19) : gs b ⟨0, hd⟩ = b ⟨0, hd⟩ := by
  unfold gs
  refine sp_self.mpr ?_
  rw [mem_orthogonal]; intro u hu
  have hbot : pSpan b (⟨0, hd⟩ : Fin d).1 = ⊥ := pSpan_zero b
  rw [hbot, mem_bot] at hu; rw [hu, inner_zero_left]
lemma sub_gs_pSpan {d : ℕ} (b : Fin d → E19) (i : Fin d) :
    b i - gs b i ∈ pSpan b i.1 := by
  have h := sp_add (pSpan b i.1) (b i)
  have heq : b i - gs b i = (pSpan b i.1).starProjection (b i) := by unfold gs; exact sub_eq_of_eq_add h.symm
  rw [heq]; exact sp_mem _ _
lemma gs_pSpan_succ {d : ℕ} (b : Fin d → E19) (i : Fin d) :
    gs b i ∈ pSpan b (i.1 + 1) := by
  have hbi : b i ∈ pSpan b (i.1 + 1) := subset_span ⟨i, Nat.lt_succ_self i.1, rfl⟩
  have hsub : b i - gs b i ∈ pSpan b (i.1 + 1) := pSpan_mono b (Nat.le_succ i.1) (sub_gs_pSpan b i)
  have heq : gs b i = b i - (b i - gs b i) := by abel
  rw [heq]; exact sub_mem hbi hsub
lemma gs_inner0 {d : ℕ} (b : Fin d → E19) {i j : Fin d} (hij : i ≠ j) :
    inner ℝ (gs b i) (gs b j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi : gs b i ∈ pSpan b j.1 :=
      pSpan_mono b (Nat.succ_le_of_lt hlt) (gs_pSpan_succ b i)
    exact (mem_orthogonal _ _).mp (gs_orth b j) _ hi
  · have hj : gs b j ∈ pSpan b i.1 :=
      pSpan_mono b (Nat.succ_le_of_lt hgt) (gs_pSpan_succ b j)
    rw [real_inner_comm]; exact (mem_orthogonal _ _).mp (gs_orth b i) _ hj
lemma pSpan_gs {d : ℕ} (b : Fin d → E19) :
    ∀ k ≤ d, pSpan b k = span ℝ (gs b '' {j : Fin d | j.1 < k}) := by
  intro k
  induction k with
  | zero => intro _; simp [pSpan]
  | succ k ih =>
    intro hk
    have hk' : k < d := by omega
    rw [pSpan_succ b hk', ih (by omega)]
    have hset : gs b '' {j : Fin d | j.1 < k + 1} = (gs b '' {j : Fin d | j.1 < k}) ∪ {gs b ⟨k, hk'⟩} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j.1 < k
        · exact Or.inl ⟨j, hjk, rfl⟩
        · exact Or.inr (by congr 1; exact Fin.ext (by dsimp; omega))
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨⟨k, hk'⟩, by dsimp; omega, rfl⟩
    rw [hset, span_union]; apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [span_singleton_le_iff_mem]
      have hsub : b ⟨k, hk'⟩ - gs b ⟨k, hk'⟩ ∈ span ℝ (gs b '' {j : Fin d | j.1 < k}) := by rw [← ih (by omega)]; exact sub_gs_pSpan b ⟨k, hk'⟩
      have hgs : gs b ⟨k, hk'⟩ ∈ span ℝ {gs b ⟨k, hk'⟩} := subset_span rfl
      have heq : b ⟨k, hk'⟩ = (b ⟨k, hk'⟩ - gs b ⟨k, hk'⟩) + gs b ⟨k, hk'⟩ := by abel
      rw [heq]; exact add_mem (mem_sup_left hsub) (mem_sup_right hgs)
    · refine sup_le le_sup_left ?_
      rw [span_singleton_le_iff_mem]
      have hsub : b ⟨k, hk'⟩ - gs b ⟨k, hk'⟩ ∈ span ℝ (gs b '' {j : Fin d | j.1 < k}) := by rw [← ih (by omega)]; exact sub_gs_pSpan b ⟨k, hk'⟩
      have hb : b ⟨k, hk'⟩ ∈ span ℝ {b ⟨k, hk'⟩} := subset_span rfl
      have heq : gs b ⟨k, hk'⟩ = b ⟨k, hk'⟩ - (b ⟨k, hk'⟩ - gs b ⟨k, hk'⟩) := by abel
      rw [heq]; exact sub_mem (mem_sup_right hb) (mem_sup_left hsub)
lemma gs_ne0 {d : ℕ} {b : Fin d → E19}
    (hb : LinearIndependent ℝ b) (i : Fin d) : gs b i ≠ 0 := by
  intro h0
  have hmem : b i ∈ pSpan b i.1 := by
    have := sub_gs_pSpan b i
    rwa [h0, sub_zero] at this
  have hsub : pSpan b i.1 ≤ span ℝ (b '' {j : Fin d | j ≠ i}) := by
    apply span_mono; rintro x ⟨j, hj, rfl⟩
    have hjlt : j.1 < i.1 := hj
    have hjne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hjlt
    exact ⟨j, hjne, rfl⟩
  exact hb.notMem_span_image (Set.notMem_ofPred_iff.mpr (not_not.mpr rfl)) (hsub hmem)
noncomputable def colMatrix (b : Fin 19 → E19) : Matrix (Fin 19) (Fin 19) ℝ := Matrix.of fun r c => (b c).ofLp r
lemma det_sq_gs (b : Fin 19 → E19) (hb : LinearIndependent ℝ b) :
    (colMatrix b).det ^ 2 = ∏ i : Fin 19, ‖gs b i‖ ^ 2 := by
  let U : Matrix (Fin 19) (Fin 19) ℝ := Matrix.of fun i j => if i < j then inner ℝ (b j) (gs b i) / ‖gs b i‖ ^ 2 else if i = j then 1 else 0
  have hgs_ne : ∀ i : Fin 19, gs b i ≠ 0 := gs_ne0 hb
  have hgs_norm_pos : ∀ i : Fin 19, 0 < ‖gs b i‖ ^ 2 := fun i => sq_pos_of_pos (norm_pos_iff.mpr (hgs_ne i))
  have hb_eq : ∀ j : Fin 19, b j = ∑ i : Fin 19, U i j • gs b i := by
    intro j
    let w : E19 := b j - ∑ i : Fin 19, U i j • gs b i
    suffices hw : w = 0 from sub_eq_zero.mp hw
    have hw_span : w ∈ span ℝ (gs b '' {i : Fin 19 | i.1 < j.1}) := by
      have hsplit : ∑ i : Fin 19, U i j • gs b i = gs b j + ∑ i : Fin 19 with i < j, U i j • gs b i := by
        rw [← add_sum_erase _ _ (mem_univ j)]
        have hdiag : U j j • gs b j = gs b j := by simp [U]
        rw [hdiag]; congr 1
        have hsub : (univ.filter fun i : Fin 19 => i < j) ⊆ univ.erase j := by intro i hi; exact mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hi).2, mem_univ i⟩
        rw [← sum_subset hsub]; intro i hi hnot
        have hne : i ≠ j := (mem_erase.mp hi).1
        have hnotlt : ¬ i < j := fun h => hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
        simp [U, hne, hnotlt]
      have hw_eq : w = (b j - gs b j) - ∑ i : Fin 19 with i < j, U i j • gs b i := by dsimp [w]; rw [hsplit]; abel
      rw [hw_eq]; apply Submodule.sub_mem
      · rw [← pSpan_gs b j.1 (le_of_lt j.2)]
        exact sub_gs_pSpan b j
      · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        exact subset_span ⟨i, (mem_filter.mp hi).2, rfl⟩
    have hw_orth : ∀ i : Fin 19, i.1 < j.1 → inner ℝ w (gs b i) = 0 := by
      intro i hi
      have hilt : i < j := hi
      dsimp [w]; rw [inner_sub_left, sum_inner]
      have hsum : ∑ k : Fin 19, inner ℝ (U k j • gs b k) (gs b i) = inner ℝ (b j) (gs b i) := by
        rw [sum_eq_single i]
        · rw [inner_smul_left]
          simp only [conj_trivial, U, of_apply, hilt, ↓reduceIte, real_inner_self_eq_norm_sq]; exact div_mul_cancel₀ _ (ne_of_gt (hgs_norm_pos i))
        · intro k _ hki
          rw [inner_smul_left, gs_inner0 b hki, mul_zero]
        · intro hi_abs; exact (hi_abs (mem_univ i)).elim
      linarith
    have hw_orth_span : w ∈ (span ℝ (gs b '' {i : Fin 19 | i.1 < j.1}))ᗮ := by
      rw [mem_orthogonal]; intro u hu
      induction hu using span_induction with
      | mem x hx =>
        rcases hx with ⟨i, hi, rfl⟩
        rw [real_inner_comm]; exact hw_orth i hi
      | zero => simp
      | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
      | smul r x _ ihx => rw [inner_smul_left, ihx, mul_zero]
    have hbot : w ∈ span ℝ (gs b '' {i : Fin 19 | i.1 < j.1}) ⊓
        (span ℝ (gs b '' {i : Fin 19 | i.1 < j.1}))ᗮ := ⟨hw_span, hw_orth_span⟩
    rw [inf_orthogonal_eq_bot, mem_bot] at hbot; exact hbot
  have hmul : colMatrix b = colMatrix (gs b) * U := by
    ext r j; simp only [colMatrix, of_apply, Matrix.mul_apply]
    have hval := congrArg (fun x : E19 => x.ofLp r) (hb_eq j)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval; rw [hval]
    refine sum_congr rfl fun i _ => mul_comm _ _
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnotlt : ¬ i < j := not_lt.mpr (le_of_lt hij)
    simp [U, hne, hnotlt]
  have hU_det : U.det = 1 := by
    rw [det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ i : Fin 19, U i i = 1 := fun i => by simp [U]
    simp [hdiag]
  have hdet_eq : (colMatrix b).det = (colMatrix (gs b)).det := by rw [hmul, det_mul, hU_det, mul_one]
  have hgram : (colMatrix (gs b)).transpose * colMatrix (gs b) = Matrix.diagonal (fun i => ‖gs b i‖ ^ 2) := by
    ext i j; simp only [Matrix.mul_apply, transpose_apply, colMatrix, of_apply, diagonal_apply]
    have hinner : inner ℝ (gs b j) (gs b i) = ∑ r : Fin 19, (gs b i).ofLp r * (gs b j).ofLp r := by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [← hinner]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, gs_inner0 b (Ne.symm hij)]
  calc (colMatrix b).det ^ 2
      = (colMatrix (gs b)).det ^ 2 := by rw [hdet_eq]
    _ = ((colMatrix (gs b)).transpose * colMatrix (gs b)).det := by rw [det_mul, det_transpose, sq]
    _ = (Matrix.diagonal (fun i => ‖gs b i‖ ^ 2)).det := by rw [hgram]
    _ = ∏ i : Fin 19, ‖gs b i‖ ^ 2 := det_diagonal
lemma babai_np {d : ℕ} (b : Fin d → E19) :
    ∀ (r : ℕ) (hr : r ≤ d) (x : E19), x ∈ pSpan b r → ∃ m : Fin r → ℤ,
        ‖x - ∑ j : Fin r, (m j : ℝ) • b (castLE hr j)‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ j : Fin r, ‖gs b (castLE hr j)‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro hr x hx; rw [pSpan_zero, mem_bot] at hx; subst hx; exact ⟨Fin.elim0, by simp⟩
  | succ r ih =>
    intro hr x hx
    have hrd : r < d := by omega
    rw [pSpan_succ b hrd] at hx
    rcases mem_sup.mp hx with ⟨x', hx', y, hy, hxy⟩
    rcases mem_span_singleton.mp hy with ⟨c, rfl⟩
    let k : ℤ := round c
    have hck : |c - (k : ℝ)| ≤ 1 / 2 := abs_sub_round c
    let br : E19 := b ⟨r, hrd⟩
    let gsr : E19 := gs b ⟨r, hrd⟩
    let proj_r : E19 := (pSpan b r).starProjection br
    have hbr_split : br = proj_r + gsr := (sp_add (pSpan b r) br).symm
    let target : E19 := x' + (c - (k : ℝ)) • proj_r
    have htarget_mem : target ∈ pSpan b r := add_mem hx' (Submodule.smul_mem _ _ (sp_mem _ _))
    obtain ⟨m', hm'⟩ := ih (by omega) target htarget_mem
    let m : Fin (r + 1) → ℤ := Fin.snoc m' k
    refine ⟨m, ?_⟩
    have hsum_m : ∑ j : Fin (r + 1), (m j : ℝ) • b (castLE hr j) = (∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j)) + (k : ℝ) • br := by
      rw [sum_univ_castSucc]; congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [m, Fin.snoc_castSucc]; rfl
      · simp only [m, Fin.snoc_last]; rfl
    have hsum_gs : ∑ j : Fin (r + 1), ‖gs b (castLE hr j)‖ ^ 2 = (∑ j : Fin r, ‖gs b (castLE (by omega) j)‖ ^ 2) + ‖gsr‖ ^ 2 := by
      rw [sum_univ_castSucc]; rfl
    let u : E19 := ∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j)
    have hu_mem : u ∈ pSpan b r := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact subset_span ⟨castLE (by omega) j, j.2, rfl⟩
    have hdiff : x - ∑ j : Fin (r + 1), (m j : ℝ) • b (castLE hr j) = (target - u) + (c - (k : ℝ)) • gsr := by
      rw [← hxy, hsum_m]; dsimp [target, u]
      have h1 : c • br - (k : ℝ) • br = (c - (k : ℝ)) • br := (sub_smul c (k : ℝ) br).symm
      calc x' + c • br - (∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j) + (k : ℝ) • br)
          = x' - ∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j) + (c • br - (k : ℝ) • br) := by abel
        _ = x' - ∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j) + (c - (k : ℝ)) • (proj_r + gsr) := by rw [h1, hbr_split]
        _ = x' + (c - (k : ℝ)) • proj_r - ∑ j : Fin r, (m' j : ℝ) • b (castLE (by omega) j) + (c - (k : ℝ)) • gsr := by rw [smul_add]; abel
    have horth : inner ℝ (target - u) ((c - (k : ℝ)) • gsr) = 0 := by
      rw [inner_smul_right]
      have h0 : inner ℝ (target - u) gsr = 0 := (mem_orthogonal _ _).mp (gs_orth b ⟨r, hrd⟩) _ (sub_mem htarget_mem hu_mem)
      rw [h0, mul_zero]
    rw [hdiff, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, hsum_gs]
    have hck_sq : |c - (k : ℝ)| ^ 2 ≤ 1 / 4 := by
      have h1 : |c - (k : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hck 2
      linarith
    have hterm2 : |c - (k : ℝ)| ^ 2 * ‖gsr‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖gsr‖ ^ 2 := mul_le_mul_of_nonneg_right hck_sq (sq_nonneg _)
    linarith [hm']
lemma sub_int_tf (L : Submodule ℤ E19) : Module.IsTorsionFree ℤ L := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]; intro r x hrx
  have h0 : (r • x).1 = 0 := congrArg Subtype.val hrx
  have h1 : (r : ℝ) • x.1 = 0 := by rw [Int.cast_smul_eq_zsmul ℝ r x.1]; exact h0
  rcases smul_eq_zero.mp h1 with hr | hx
  · exact Or.inl (Int.cast_eq_zero.mp hr)
  · exact Or.inr (Subtype.ext hx)
lemma ex_short_vec {d : ℕ} (hd : 0 < d) (L : Submodule ℤ E19)
    (g : Fin d → E19) (hg_ind : LinearIndependent ℝ g) (hL : L = span ℤ (Set.range g)) :
    ∃ b0 ∈ L, b0 ≠ 0 ∧ ∀ x ∈ L, x ≠ 0 → ‖b0‖ ≤ ‖x‖ := by
  let U : Submodule ℝ E19 := span ℝ (Set.range g)
  let basis_g : Module.Basis (Fin d) ℝ U := Module.Basis.span hg_ind
  let eL : (Fin d → ℝ) ≃L[ℝ] U := basis_g.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨C, hC_pos, hC_bound⟩ := eL.symm.toContinuousLinearMap.bound
  have hball_fin : ∀ R : ℝ, {x : E19 | x ∈ L ∧ ‖x‖ ≤ R}.Finite := by
    intro R
    let K : ℤ := Int.ceil (C * max R 0)
    let box : Set (Fin d → ℤ) := Set.univ.pi fun _ : Fin d => Set.Icc (-K) K
    have hbox_fin : box.Finite := Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-K) K
    let evalZ : (Fin d → ℤ) → E19 := fun c => ∑ i : Fin d, (c i : ℝ) • g i
    refine (hbox_fin.image evalZ).subset ?_
    intro x ⟨hxL, hxR⟩; rw [hL, mem_span_range_iff_exists_fun] at hxL
    rcases hxL with ⟨c, rfl⟩
    have hx_eq : ∑ i : Fin d, c i • g i = evalZ c := by
      dsimp [evalZ]
      refine sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ (c i) (g i)).symm
    refine ⟨c, ?_, hx_eq.symm⟩
    intro i _
    have hxU : evalZ c ∈ U := by refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    have heval_c : eL (fun j => (c j : ℝ)) = ⟨evalZ c, hxU⟩ := by
      apply Subtype.ext; change (basis_g.equivFun.symm (fun j => (c j : ℝ))).1 = evalZ c; rw [Module.Basis.equivFun_symm_apply]; simp only [Submodule.coe_sum, SetLike.val_smul, evalZ]
      refine sum_congr rfl fun j _ => by
        congr 1; exact congrArg Subtype.val (Module.Basis.span_apply hg_ind j)
    have hsymm : eL.symm ⟨evalZ c, hxU⟩ = fun j => (c j : ℝ) := by rw [← heval_c, eL.symm_apply_apply]
    have hnorm_c : ‖(fun j => (c j : ℝ))‖ ≤ C * ‖evalZ c‖ := by rw [← hsymm]; exact hC_bound ⟨evalZ c, hxU⟩
    have hci : |(c i : ℝ)| ≤ C * ‖evalZ c‖ := by
      calc |(c i : ℝ)| = ‖(c i : ℝ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(fun j => (c j : ℝ))‖ := norm_le_pi_norm (fun j => (c j : ℝ)) i
        _ ≤ C * ‖evalZ c‖ := hnorm_c
    have hnorm_le : ‖evalZ c‖ ≤ max R 0 := by rw [← hx_eq]; exact le_trans hxR (le_max_left R 0)
    have hci_K : |(c i : ℝ)| ≤ (K : ℝ) := by
      calc |(c i : ℝ)| ≤ C * ‖evalZ c‖ := hci
        _ ≤ C * max R 0 := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hC_pos)
        _ ≤ (K : ℝ) := Int.le_ceil _
    rw [abs_le] at hci_K; exact ⟨by exact_mod_cast hci_K.1, by exact_mod_cast hci_K.2⟩
  let g0 : E19 := g ⟨0, hd⟩
  have hg0_mem : g0 ∈ L := by rw [hL]; exact subset_span ⟨⟨0, hd⟩, rfl⟩
  have hg0_ne : g0 ≠ 0 := hg_ind.ne_zero ⟨0, hd⟩
  let Sset : Set E19 := {x : E19 | x ∈ L ∧ x ≠ 0 ∧ ‖x‖ ≤ ‖g0‖}
  have hS_fin : Sset.Finite := (hball_fin ‖g0‖).subset fun x hx => ⟨hx.1, hx.2.2⟩
  let S : Finset E19 := hS_fin.toFinset
  have hS_ne : S.Nonempty := ⟨g0, hS_fin.mem_toFinset.mpr ⟨hg0_mem, hg0_ne, le_refl _⟩⟩
  obtain ⟨b0, hb0_mem, hb0_min⟩ := S.exists_min_image (fun x => ‖x‖) hS_ne
  have hb0_spec := hS_fin.mem_toFinset.mp hb0_mem
  refine ⟨b0, hb0_spec.1, hb0_spec.2.1, fun x hxL hxne => ?_⟩
  by_cases hle : ‖x‖ ≤ ‖g0‖
  · exact hb0_min x (hS_fin.mem_toFinset.mpr ⟨hxL, hxne, hle⟩)
  · push Not at hle
    exact le_trans hb0_spec.2.2 (le_of_lt hle)
lemma ex_kz :
    ∀ (d : ℕ) (L : Submodule ℤ E19),
      (∃ g : Fin d → E19, LinearIndependent ℝ g ∧ L = span ℤ (Set.range g)) →
      ∃ b : Fin d → E19,
        LinearIndependent ℝ b ∧
        L = span ℤ (Set.range b) ∧
        (∀ i : Fin d, (hi : i.1 + 1 < d) → (3 / 4 : ℝ) * ‖gs b i‖ ^ 2 ≤ ‖gs b ⟨i.1 + 1, hi⟩‖ ^ 2) := by
  intro d
  induction d with
  | zero =>
    intro L ⟨g, hg_ind, hL⟩; exact ⟨g, hg_ind, hL, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro L ⟨g, hg_ind, hL⟩
    obtain ⟨b0, hb0_mem, hb0_ne, hb0_min⟩ := ex_short_vec (Nat.succ_pos d) L g hg_ind hL
    have hprim_b0 : ∀ c : ℝ, c • b0 ∈ L → ∃ k : ℤ, c = (k : ℝ) := by
      intro c hcL
      let k : ℤ := round c
      have hmem : (c - (k : ℝ)) • b0 ∈ L := by rw [sub_smul, Int.cast_smul_eq_zsmul ℝ k b0]; exact L.sub_mem hcL (L.smul_mem k hb0_mem)
      by_cases h0 : (c - (k : ℝ)) • b0 = 0
      · rcases smul_eq_zero.mp h0 with hck | hb
        · exact ⟨k, sub_eq_zero.mp hck⟩
        · exact (hb0_ne hb).elim
      · exfalso
        have hle := hb0_min _ hmem h0
        rw [norm_smul, Real.norm_eq_abs] at hle
        have hck : |c - (k : ℝ)| ≤ 1 / 2 := abs_sub_round c
        have hpos : 0 < ‖b0‖ := norm_pos_iff.mpr hb0_ne
        nlinarith
    let K0 : Submodule ℝ E19 := span ℝ {b0}
    let P : E19 →L[ℝ] E19 := K0ᗮ.starProjection
    let Pz : E19 →ₗ[ℤ] E19 := P.toLinearMap.restrictScalars ℤ
    let L' : Submodule ℤ E19 := L.map Pz
    have hL'_lb : ∀ y ∈ L', y ≠ 0 → (3 / 4 : ℝ) * ‖b0‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      intro y hyL' hy_ne
      rcases hyL' with ⟨x, hxL, rfl⟩
      have hdecomp := (sp_add (K0) x).symm
      have hproj_mem : K0.starProjection x ∈ K0 := sp_mem K0 x
      rcases mem_span_singleton.mp hproj_mem with ⟨c, hc⟩
      let k : ℤ := round c
      let x' : E19 := x - k • b0
      have hx'L : x' ∈ L := L.sub_mem hxL (L.smul_mem k hb0_mem)
      have hx'_eq : x' = (c - (k : ℝ)) • b0 + Pz x := by
        have h1 : x = c • b0 + Pz x := by change x = c • b0 + K0ᗮ.starProjection x; rw [hc]; exact hdecomp
        calc x' = x - (k : ℝ) • b0 := by dsimp [x']; rw [Int.cast_smul_eq_zsmul ℝ]
          _ = (c • b0 + Pz x) - (k : ℝ) • b0 := congrArg (· - (k : ℝ) • b0) h1
          _ = (c - (k : ℝ)) • b0 + Pz x := by rw [sub_smul]; abel
      have hx'_ne : x' ≠ 0 := by
        intro h0
        have hPx : Pz x = -((c - (k : ℝ)) • b0) := eq_neg_of_add_eq_zero_right (hx'_eq.symm.trans h0)
        have hmemK0 : Pz x ∈ K0 := by rw [hPx, ← neg_smul]; exact mem_span_singleton.mpr ⟨-(c - (k : ℝ)), rfl⟩
        have hmemOrt : Pz x ∈ K0ᗮ := sp_mem K0ᗮ x
        have hbot : Pz x ∈ K0 ⊓ K0ᗮ := ⟨hmemK0, hmemOrt⟩
        rw [inf_orthogonal_eq_bot, mem_bot] at hbot; exact hy_ne hbot
      have hmin_sq : ‖b0‖ ^ 2 ≤ ‖x'‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb0_min x' hx'L hx'_ne) 2
      have horth : inner ℝ ((c - (k : ℝ)) • b0) (Pz x) = 0 := by
        rw [inner_smul_left]
        have h0 : inner ℝ b0 (Pz x) = 0 :=
          (mem_orthogonal _ _).mp (sp_mem K0ᗮ x)
            b0 (subset_span rfl)
        rw [h0, mul_zero]
      rw [hx'_eq, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow] at hmin_sq
      have hck_sq : |c - (k : ℝ)| ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round c) 2
        linarith
      have h1 : |c - (k : ℝ)| ^ 2 * ‖b0‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖b0‖ ^ 2 := mul_le_mul_of_nonneg_right hck_sq (sq_nonneg _)
      linarith
    have hL_fg : Module.Finite ℤ L := by
      have hfg : L.FG := by rw [hL]; exact ⟨univ.image g, by simp⟩
      exact Module.Finite.iff_fg.mpr hfg
    have hL'_fg : Module.Finite ℤ L' := by
      have hfg : L'.FG := (Module.Finite.iff_fg.mp hL_fg).map Pz
      exact Module.Finite.iff_fg.mpr hfg
    have hL'_tf : Module.IsTorsionFree ℤ L' := sub_int_tf L'
    have hL'_free : Module.Free ℤ L' := Module.free_of_finite_type_torsion_free'
    let ι' := Module.Free.ChooseBasisIndex ℤ L'
    have : Fintype ι' := inferInstance
    let β' : Module.Basis ι' ℤ L' := Module.Free.chooseBasis ℤ L'
    let e' : ι' → E19 := fun i => (β' i).1
    have hlift_ex : ∀ i : ι', ∃ x ∈ L, Pz x = e' i := fun i => (β' i).2
    let lift_h : ι' → E19 := fun i => (hlift_ex i).choose
    have hlift_mem : ∀ i : ι', lift_h i ∈ L := fun i => (hlift_ex i).choose_spec.1
    have hlift_P : ∀ i : ι', Pz (lift_h i) = e' i := fun i => (hlift_ex i).choose_spec.2
    let fullL : Option ι' → L := fun o => match o with
      | none => ⟨b0, hb0_mem⟩
      | some i => ⟨lift_h i, hlift_mem i⟩
    have hfullL_ind : LinearIndependent ℤ fullL := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc_val : c none • b0 + ∑ i : ι', c (some i) • lift_h i = 0 := by
        have h0 := congrArg Subtype.val hc
        simp only [sum_option, Submodule.coe_add, Submodule.coe_sum,
          SetLike.val_smul, ZeroMemClass.coe_zero, fullL] at h0
        exact h0
      have hP_b0 : Pz b0 = 0 := by
        dsimp [Pz, P]
        have h := sp_add (K0) b0
        have hself : K0.starProjection b0 = b0 := sp_self.mpr (subset_span rfl)
        rw [hself] at h; exact add_left_cancel (h.trans (add_zero b0).symm)
      have hP_sum : ∑ i : ι', c (some i) • (β' i) = 0 := by
        apply Subtype.ext
        have hmap := congrArg Pz hc_val
        simp only [map_add, map_sum, map_smul, map_zero, hP_b0, smul_zero, zero_add, hlift_P] at hmap; simpa [e'] using hmap
      have hc_some : ∀ i : ι', c (some i) = 0 := Fintype.linearIndependent_iff.mp β'.linearIndependent _ hP_sum
      have hc_none_eq : c none • b0 = 0 := by simp only [hc_some, zero_smul, sum_const_zero, add_zero] at hc_val; exact hc_val
      have hc_none : c none = 0 := by
        have h1 : (c none : ℝ) • b0 = 0 := by rw [Int.cast_smul_eq_zsmul ℝ]; exact hc_none_eq
        exact Int.cast_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hb0_ne)
      intro o
      cases o with
      | none => exact hc_none
      | some i => exact hc_some i
    have hfullL_span : ⊤ ≤ span ℤ (Set.range fullL) := by
      intro x _
      have hPx : Pz x.1 ∈ L' := ⟨x.1, x.2, rfl⟩
      let c := β'.repr ⟨Pz x.1, hPx⟩
      have hrepr : ∑ i : ι', c i • (β' i) = ⟨Pz x.1, hPx⟩ := by simp [c]
      have hP_diff : Pz (x.1 - ∑ i : ι', c i • lift_h i) = 0 := by
        rw [map_sub, map_sum]
        have hsum_val : ∑ i : ι', Pz (c i • lift_h i) = Pz x.1 := by
          have hv := congrArg Subtype.val hrepr
          simp only [Submodule.coe_sum, SetLike.val_smul] at hv
          calc ∑ i : ι', Pz (c i • lift_h i)
              = ∑ i : ι', c i • e' i := sum_congr rfl fun i _ => by rw [map_smul, hlift_P]
            _ = Pz x.1 := hv
        rw [hsum_val, sub_self]
      have hdiff_K0 : x.1 - ∑ i : ι', c i • lift_h i ∈ K0 := by
        have h := sp_add (K0) (x.1 - ∑ i : ι', c i • lift_h i)
        change K0.starProjection _ + Pz _ = _ at h; rw [hP_diff, add_zero] at h; rw [← h]; exact sp_mem K0 _
      rcases mem_span_singleton.mp hdiff_K0 with ⟨r_real, hr_eq⟩
      have hdiff_L : x.1 - ∑ i : ι', c i • lift_h i ∈ L := L.sub_mem x.2 (Submodule.sum_mem _ fun i _ => L.smul_mem (c i) (hlift_mem i))
      obtain ⟨k0, rfl⟩ := hprim_b0 r_real (hr_eq ▸ hdiff_L)
      have hx_eq : x = k0 • fullL none + ∑ i : ι', c i • fullL (some i) := by apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, fullL]; rw [← Int.cast_smul_eq_zsmul ℝ k0 b0, hr_eq]; abel
      rw [hx_eq]
      refine add_mem (Submodule.smul_mem _ _ (subset_span ⟨none, rfl⟩)) ?_
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨some i, rfl⟩)
    let basis_opt : Module.Basis (Option ι') ℤ L := Module.Basis.mk hfullL_ind hfullL_span
    let gL : Fin (d + 1) → L := fun i => ⟨g i, hL ▸ subset_span ⟨i, rfl⟩⟩
    have hgL_ind : LinearIndependent ℤ gL := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hval : ∑ i : Fin (d + 1), (c i : ℝ) • g i = 0 := by
        have h0 := congrArg Subtype.val hc
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, gL] at h0; simpa [Int.cast_smul_eq_zsmul ℝ] using h0
      intro i; exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hg_ind (fun j => (c j : ℝ)) hval i)
    have hgL_span : ⊤ ≤ span ℤ (Set.range gL) := by
      intro x _
      have hx : x.1 ∈ span ℤ (Set.range g) := hL ▸ x.2
      rw [mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨c, hc⟩
      have hx_eq : x = ∑ i : Fin (d + 1), c i • gL i := by apply Subtype.ext; simpa [gL] using hc.symm
      rw [hx_eq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
    let basis_gL : Module.Basis (Fin (d + 1)) ℤ L := Module.Basis.mk hgL_ind hgL_span
    have hcard_opt : Fintype.card (Option ι') = d + 1 := by
      have h1 := finrank_eq_card_basis basis_opt
      have h2 := finrank_eq_card_basis basis_gL
      rw [Fintype.card_fin] at h2; omega
    have hcard_ι' : Fintype.card ι' = d := by rw [card_option] at hcard_opt; omega
    let eqv : Fin d ≃ ι' := (Fintype.equivFinOfCardEq hcard_ι').symm
    let g' : Fin d → E19 := fun j => e' (eqv j)
    have hL'_span : L' = span ℤ (Set.range g') := by
      apply le_antisymm
      · intro y hy
        let c := β'.repr ⟨y, hy⟩
        have hrepr := congrArg Subtype.val (β'.sum_repr ⟨y, hy⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr; rw [← hrepr]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact subset_span ⟨eqv.symm i, by simp [g', e']⟩
      · rw [span_le]
        rintro y ⟨j, rfl⟩; exact (β' (eqv j)).2
    have hg'_ind : LinearIndependent ℝ g' := by
      let U : Submodule ℝ E19 := span ℝ (Set.range g)
      have hU_dim : finrank ℝ U = d + 1 := by rw [finrank_span_eq_card hg_ind, Fintype.card_fin]
      have hU_eq_L : U = span ℝ (L : Set E19) := by
        apply le_antisymm
        · rw [span_le]
          rintro x ⟨i, rfl⟩; exact subset_span (hL ▸ subset_span ⟨i, rfl⟩)
        · rw [span_le]
          intro x hx
          have hx' : x ∈ span ℤ (Set.range g) := hL ▸ hx
          rw [mem_span_range_iff_exists_fun] at hx'
          rcases hx' with ⟨c, rfl⟩
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
      have hP_mem_span : ∀ x ∈ span ℝ (L : Set E19), P x ∈ span ℝ (Set.range g') := by
        intro x hx
        induction hx using span_induction with
        | mem z hz =>
          have hPz : P z ∈ L' := ⟨z, hz, rfl⟩
          rw [hL'_span, mem_span_range_iff_exists_fun] at hPz
          rcases hPz with ⟨c, hc⟩
          rw [← hc]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
        | zero => simp
        | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
        | smul r x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ r ihx
      have hrange_P : range (P.toLinearMap.domRestrict U) = span ℝ (Set.range g') := by
        apply le_antisymm
        · rintro y ⟨⟨x, hx⟩, rfl⟩
          exact hP_mem_span x (hU_eq_L ▸ hx)
        · rw [span_le]
          rintro y ⟨j, rfl⟩
          have hyL' : g' j ∈ L' := hL'_span ▸ subset_span ⟨j, rfl⟩
          rcases hyL' with ⟨x, hxL, hPx⟩
          exact ⟨⟨x, hU_eq_L ▸ subset_span hxL⟩, hPx⟩
      have hker_P : finrank ℝ (ker (P.toLinearMap.domRestrict U)) = 1 := by
        have hker_eq : (ker (P.toLinearMap.domRestrict U)).map U.subtype = K0 := by
          apply le_antisymm
          · rintro x ⟨⟨y, hyU⟩, hyker, rfl⟩
            have hPy : P y = 0 := hyker
            have h := sp_add (K0) y
            change K0.starProjection y + P y = y at h; rw [hPy, add_zero] at h; change y ∈ K0; rw [← h]; exact sp_mem K0 y
          · rw [span_singleton_le_iff_mem]
            have hb0U : b0 ∈ U := hU_eq_L ▸ subset_span hb0_mem
            refine ⟨⟨b0, hb0U⟩, ?_, rfl⟩
            change P b0 = 0
            have h := sp_add (K0) b0
            have hself : K0.starProjection b0 = b0 := sp_self.mpr (subset_span rfl)
            rw [hself] at h; exact add_left_cancel (h.trans (add_zero b0).symm)
        rw [← finrank_map_subtype_eq U, hker_eq]; exact finrank_span_singleton hb0_ne
      have hrn := finrank_range_add_finrank_ker (P.toLinearMap.domRestrict U)
      rw [hrange_P, hker_P, hU_dim] at hrn
      have hdim_g' : finrank ℝ (span ℝ (Set.range g')) = d := by omega
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]; change d = finrank ℝ (span ℝ (Set.range g')); exact hdim_g'.symm
    obtain ⟨b', hb'_ind, hL'_b', hb'_ratio⟩ := ih L' ⟨g', hg'_ind, hL'_span⟩
    have hlift_b_ex : ∀ j : Fin d, ∃ x ∈ L, Pz x = b' j := fun j => by
      have hmem : b' j ∈ L' := hL'_b' ▸ subset_span ⟨j, rfl⟩
      exact hmem
    let lift_b : Fin d → E19 := fun j => (hlift_b_ex j).choose
    have hlift_b_mem : ∀ j : Fin d, lift_b j ∈ L := fun j => (hlift_b_ex j).choose_spec.1
    have hlift_b_P : ∀ j : Fin d, Pz (lift_b j) = b' j := fun j => (hlift_b_ex j).choose_spec.2
    let b : Fin (d + 1) → E19 := Fin.cons b0 lift_b
    have hP_b0_real : P b0 = 0 := by
      have h := sp_add (K0) b0
      have hself : K0.starProjection b0 = b0 := sp_self.mpr (subset_span rfl)
      rw [hself] at h; exact add_left_cancel (h.trans (add_zero b0).symm)
    have hb_ind : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [sum_univ_succ] at hc
      have hP_hc := congrArg P hc
      simp only [map_add, map_sum, map_smul, map_zero, b, cons_zero, cons_succ,
        hP_b0_real, smul_zero, zero_add] at hP_hc
      have hP_eq : ∑ j : Fin d, c j.succ • b' j = 0 := by
        have hP_lift : ∀ j : Fin d, P (lift_b j) = b' j := hlift_b_P
        simpa [hP_lift] using hP_hc
      have hc_succ : ∀ j : Fin d, c j.succ = 0 := Fintype.linearIndependent_iff.mp hb'_ind _ hP_eq
      simp only [hc_succ, zero_smul, sum_const_zero, add_zero, b, cons_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hb0_ne
      intro i
      refine Fin.cases hc0 hc_succ i
    have hL_b : L = span ℤ (Set.range b) := by
      apply le_antisymm
      · intro x hxL
        have hPx : Pz x ∈ L' := ⟨x, hxL, rfl⟩
        rw [hL'_b', mem_span_range_iff_exists_fun] at hPx
        rcases hPx with ⟨c, hc⟩
        have hP_diff : Pz (x - ∑ j : Fin d, c j • lift_b j) = 0 := by
          rw [map_sub, map_sum]
          have hsum_P : ∑ j : Fin d, Pz (c j • lift_b j) = Pz x := by
            rw [← hc]
            refine sum_congr rfl fun j _ => by rw [map_smul, hlift_b_P]
          rw [hsum_P, sub_self]
        have hdiff_K0 : x - ∑ j : Fin d, c j • lift_b j ∈ K0 := by
          have h := sp_add (K0) (x - ∑ j : Fin d, c j • lift_b j)
          change K0.starProjection _ + Pz _ = _ at h; rw [hP_diff, add_zero] at h; rw [← h]; exact sp_mem K0 _
        rcases mem_span_singleton.mp hdiff_K0 with ⟨r_real, hr_eq⟩
        have hdiff_L : x - ∑ j : Fin d, c j • lift_b j ∈ L := L.sub_mem hxL (Submodule.sum_mem _ fun j _ => L.smul_mem (c j) (hlift_b_mem j))
        obtain ⟨k0, rfl⟩ := hprim_b0 r_real (hr_eq ▸ hdiff_L)
        have hx_eq : x = k0 • b 0 + ∑ j : Fin d, c j • b j.succ := by simp only [b, cons_zero, cons_succ]; rw [← Int.cast_smul_eq_zsmul ℝ k0 b0, hr_eq]; abel
        rw [hx_eq]
        refine add_mem (Submodule.smul_mem _ _ (subset_span ⟨0, rfl⟩)) ?_
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j.succ, rfl⟩)
      · rw [span_le]
        rintro x ⟨i, rfl⟩; exact Fin.cases hb0_mem hlift_b_mem i
    have hgs0 : gs b 0 = b0 := gs_zero (Nat.succ_pos d) b
    have hgs_succ : ∀ j : Fin d, gs b j.succ = gs b' j := by
      intro j
      have hspan_eq : pSpan b (j.1 + 1) = K0 ⊔ pSpan b' j.1 := by
        apply le_antisymm
        · rw [pSpan, span_le]
          rintro x ⟨i, hi, rfl⟩
          refine Fin.cases ?_ ?_ i hi
          · intro _
            exact mem_sup_left (subset_span rfl)
          · intro k hk
            have hk_lt : k.1 < j.1 := by simpa using hk
            have hdecomp := (sp_add (K0) (lift_b k)).symm
            change lift_b k = K0.starProjection (lift_b k) + Pz (lift_b k) at hdecomp; rw [hlift_b_P k] at hdecomp; change lift_b k ∈ K0 ⊔ pSpan b' j.1; rw [hdecomp]; exact Submodule.add_mem _
              (mem_sup_left (sp_mem K0 _))
              (mem_sup_right (subset_span ⟨k, hk_lt, rfl⟩))
        · refine sup_le ?_ ?_
          · rw [span_singleton_le_iff_mem]
            exact subset_span ⟨0, Nat.succ_pos _, rfl⟩
          · rw [pSpan, span_le]
            rintro x ⟨k, hk, rfl⟩
            have hdecomp := (sp_add (K0) (lift_b k)).symm
            change lift_b k = K0.starProjection (lift_b k) + Pz (lift_b k) at hdecomp; rw [hlift_b_P k] at hdecomp
            have hb'k : b' k = lift_b k - K0.starProjection (lift_b k) := eq_sub_of_add_eq' hdecomp.symm
            rw [hb'k]; apply Submodule.sub_mem
            · exact subset_span ⟨k.succ, Nat.succ_lt_succ hk, rfl⟩
            · have hK0_le : K0 ≤ pSpan b (j.1 + 1) := by
                rw [span_singleton_le_iff_mem]; exact subset_span ⟨0, Nat.succ_pos _, rfl⟩
              exact hK0_le (sp_mem K0 _)
      have hb'_orth_K0 : ∀ k : Fin d, b' k ∈ K0ᗮ := fun k => by
        rw [← hlift_b_P k]; exact sp_mem K0ᗮ _
      have hU'_orth_K0 : pSpan b' j.1 ≤ K0ᗮ := by rw [pSpan, span_le]; rintro x ⟨k, _, rfl⟩; exact hb'_orth_K0 k
      have hgs'_orth_K0 : gs b' j ∈ K0ᗮ := by
        have h1 : b' j ∈ K0ᗮ := hb'_orth_K0 j
        have h2 : b' j - gs b' j ∈ K0ᗮ := hU'_orth_K0 (sub_gs_pSpan b' j)
        have heq : gs b' j = b' j - (b' j - gs b' j) := by abel
        rw [heq]; exact sub_mem h1 h2
      have hgs'_orth_W : gs b' j ∈ (pSpan b (j.1 + 1))ᗮ := by
        rw [hspan_eq, mem_orthogonal]; intro u hu
        rcases mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
        rw [inner_add_left,
          (mem_orthogonal _ _).mp hgs'_orth_K0 u1 hu1,
          (mem_orthogonal _ _).mp (gs_orth b' j) u2 hu2, add_zero]
      have hdiff_W : b j.succ - gs b' j ∈ pSpan b (j.1 + 1) := by
        rw [hspan_eq]
        have hdecomp := (sp_add (K0) (lift_b j)).symm
        change lift_b j = K0.starProjection (lift_b j) + Pz (lift_b j) at hdecomp; rw [hlift_b_P j] at hdecomp
        have heq : b j.succ - gs b' j = K0.starProjection (lift_b j) + (b' j - gs b' j) := by
          calc b j.succ - gs b' j = lift_b j - gs b' j := rfl
            _ = (K0.starProjection (lift_b j) + b' j) - gs b' j := congrArg (· - gs b' j) hdecomp
            _ = K0.starProjection (lift_b j) + (b' j - gs b' j) := by abel
        rw [heq]; exact Submodule.add_mem _
          (mem_sup_left (sp_mem K0 _))
          (mem_sup_right (sub_gs_pSpan b' j))
      have hkill : (pSpan b (j.1 + 1))ᗮ.starProjection (b j.succ - gs b' j) = 0 := by
        have h := sp_add (pSpan b (j.1 + 1)) (b j.succ - gs b' j)
        have hself := sp_self.mpr hdiff_W
        rw [hself] at h; exact add_left_cancel (h.trans (add_zero _).symm)
      have hfix : (pSpan b (j.1 + 1))ᗮ.starProjection (gs b' j) = gs b' j := sp_self.mpr hgs'_orth_W
      have heq : gs b j.succ = (pSpan b (j.1 + 1))ᗮ.starProjection ((b j.succ - gs b' j) + gs b' j) := by unfold gs; congr 1; abel
      rw [heq, map_add, hkill, hfix, zero_add]
    refine ⟨b, hb_ind, hL_b, fun i hi => ?_⟩
    refine Fin.cases ?_ ?_ i hi
    · intro h1
      have hd_pos : 0 < d := by omega
      have hnext : (⟨(0 : Fin (d + 1)).1 + 1, h1⟩ : Fin (d + 1)) = (⟨0, hd_pos⟩ : Fin d).succ := Fin.ext rfl
      rw [hgs0, hnext, hgs_succ ⟨0, hd_pos⟩, gs_zero hd_pos b']; exact hL'_lb (b' ⟨0, hd_pos⟩) (hL'_b' ▸ subset_span ⟨⟨0, hd_pos⟩, rfl⟩)
        (hb'_ind.ne_zero ⟨0, hd_pos⟩)
    · intro k hk
      have hk' : k.1 + 1 < d := by simpa using hk
      have hnext : (⟨k.succ.1 + 1, hk⟩ : Fin (d + 1)) = (⟨k.1 + 1, hk'⟩ : Fin d).succ := Fin.ext rfl
      rw [hgs_succ k, hnext, hgs_succ ⟨k.1 + 1, hk'⟩]; exact hb'_ratio k hk'
lemma prim_ker_zspan (v : Fin 19 → ℕ) (hv_pos : ∀ i, 0 < v i)
    (hv_prim : ∀ d : ℕ, (∀ i, d ∣ v i) → d = 1)
    (z : Fin 19 → ℤ) (c : ℝ) (hzc : ∀ i : Fin 19, (z i : ℝ) = c * (v i : ℝ)) :
    ∃ k : ℤ, ∀ i : Fin 19, z i = k * (v i : ℤ) := by
  let q : ℚ := (z 0 : ℚ) / (v 0 : ℚ)
  have hv0_ne : (v 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos 0))
  have hc_eq : c = (q : ℝ) := by
    have h0 := hzc 0
    dsimp [q]; push_cast
    field_simp [hv0_ne] at h0 ⊢
    linarith
  have hzq : ∀ i : Fin 19, (z i : ℚ) = q * (v i : ℚ) := by
    intro i
    have hi := hzc i
    rw [hc_eq] at hi
    exact_mod_cast hi
  have hden_dvd : ∀ i : Fin 19, q.den ∣ v i := by
    intro i
    have hi := hzq i
    have hq_nd : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt q.pos)
    have hmul_q : (z i : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (v i : ℚ) := by
      calc (z i : ℚ) * (q.den : ℚ)
          = q * (v i : ℚ) * (q.den : ℚ) := by rw [hi]
        _ = ((q.num : ℚ) / (q.den : ℚ)) * (v i : ℚ) * (q.den : ℚ) := by rw [hq_nd]
        _ = (q.num : ℚ) * (v i : ℚ) := by field_simp [hden_ne]
    have hmul_z : z i * (q.den : ℤ) = q.num * (v i : ℤ) := by exact_mod_cast hmul_q
    have hdvd_z : (q.den : ℤ) ∣ q.num * (v i : ℤ) := ⟨z i, by linarith⟩
    have hdvd_n : q.den ∣ q.num.natAbs * v i := by
      have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_z
      simpa [Int.natAbs_mul] using hnat
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_n
  have hden1 : q.den = 1 := hv_prim q.den hden_dvd
  refine ⟨q.num, fun i => ?_⟩
  have hi := hzq i
  have hq_eq : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hden1]; simp
  rw [hq_eq] at hi
  exact_mod_cast hi
lemma main_bound
    (hLRC : ∀ m : ℕ, 1 ≤ m → m < 19 → ∀ w : Fin m → ℕ, (∀ i, 0 < w i) → ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((m : ℝ) + 1) ≤ rho ((w i : ℝ) * t))
    (v : Fin 19 → ℕ) (hv_pos : ∀ i, 0 < v i)
    (hv_prim : ∀ d : ℕ, (∀ i, d ∣ v i) → d = 1)
    (hv_ce : ∀ t : ℝ, 0 < t → ∃ i, rho ((v i : ℝ) * t) < 1 / 20) :
    (∑ i, v i) ≤ 29118232291370609660313 := by
  have hce_all := ce_all_real hv_ce
  let vR : Fin 19 → ℝ := fun i => (v i : ℝ)
  have hvR_pos : ∀ i, 0 < vR i := fun i => Nat.cast_pos.mpr (hv_pos i)
  let mIdx := (univ.exists_max_image vR univ_nonempty).choose
  have hm_spec := (univ.exists_max_image vR univ_nonempty).choose_spec
  let M : ℝ := vR mIdx
  have hM_pos : 0 < M := hvR_pos mIdx
  have hvM : ∀ i, vR i ≤ M := fun i => hm_spec.2 i (mem_univ i)
  let q : Fin 19 → ℝ := fun i => 1 + 2 * (vR i / M) - (vR i / M) ^ 2
  have hq_pos : ∀ i, 0 < q i := fun i => by
    have h1 : 0 < vR i / M := div_pos (hvR_pos i) hM_pos
    have h2 : vR i / M ≤ 1 := (div_le_one hM_pos).mpr (hvM i)
    dsimp [q]; nlinarith
  have hsqrtq_pos : ∀ i, 0 < Real.sqrt (q i) := fun i => Real.sqrt_pos.mpr (hq_pos i)
  let Φ : (Fin 19 → ℝ) →ₗ[ℝ] E19 :=
    { toFun := fun z => WithLp.toLp 2 (fun i => z i / Real.sqrt (q i))
      map_add' := fun x y => by
        ext i; simp [add_div]
      map_smul' := fun r x => by
        ext i; simp [mul_div_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    funext i
    have hi := congrArg (fun u : E19 => u.ofLp i) hxy
    dsimp [Φ] at hi; exact (div_left_inj₀ (ne_of_gt (hsqrtq_pos i))).mp hi
  have hΦ_norm_sq : ∀ z : Fin 19 → ℝ, ‖Φ z‖ ^ 2 = ∑ i : Fin 19, (z i) ^ 2 / q i := by
    intro z; rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    dsimp [Φ]; rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt (hq_pos i))]
  let vtilde : E19 := Φ vR
  have hvtilde_ne : vtilde ≠ 0 := by
    intro h0
    have := hΦ_inj (h0.trans (map_zero Φ).symm)
    have hpos := hvR_pos 0
    have hzero : vR 0 = 0 := congrFun this 0
    linarith
  let Kv : Submodule ℝ E19 := span ℝ {vtilde}
  let πH : E19 →L[ℝ] E19 := Kvᗮ.starProjection
  let Ψ : (Fin 19 → ℝ) →ₗ[ℝ] E19 := πH.toLinearMap.comp Φ
  have hΨ_shift : ∀ z : Fin 19 → ℝ, ∃ t0 : ℝ, Ψ z = Φ (z + t0 • vR) := by
    intro z
    have hdecomp := (sp_add (Kv) (Φ z)).symm
    rcases mem_span_singleton.mp (sp_mem Kv (Φ z)) with ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have h1 : Φ z = c • vtilde + πH (Φ z) := by change Φ z = c • vtilde + Kvᗮ.starProjection (Φ z); rw [hc]; exact hdecomp
    calc Ψ z = πH (Φ z) := rfl
      _ = (c • vtilde + πH (Φ z)) + (-c) • vtilde := by rw [neg_smul]; abel
      _ = Φ z + (-c) • vtilde := congrArg (· + (-c) • vtilde) h1.symm
      _ = Φ (z + (-c) • vR) := by rw [map_add, map_smul]
  let zToR : (Fin 19 → ℤ) →ₗ[ℤ] (Fin 19 → ℝ) :=
    { toFun := fun z i => (z i : ℝ)
      map_add' := fun x y => funext fun i => by simp
      map_smul' := fun r x => funext fun i => by simp }
  let castZ : (Fin 19 → ℤ) →ₗ[ℤ] E19 := (Ψ.restrictScalars ℤ).comp zToR
  let vInt : Fin 19 → ℤ := fun i => (v i : ℤ)
  have hcastZ_vInt : castZ vInt = 0 := by
    change πH vtilde = 0
    have h := sp_add (Kv) vtilde
    have hself : Kv.starProjection vtilde = vtilde := sp_self.mpr (subset_span rfl)
    rw [hself] at h; exact add_left_cancel (h.trans (add_zero vtilde).symm)
  have hker_castZ : ∀ z : Fin 19 → ℤ, castZ z = 0 → ∃ k : ℤ, z = k • vInt := by
    intro z hz
    have hmem : Φ (zToR z) ∈ Kv := by
      have h := sp_add (Kv) (Φ (zToR z))
      change Kv.starProjection _ + castZ z = _ at h; rw [hz, add_zero] at h; rw [← h]; exact sp_mem Kv _
    rcases mem_span_singleton.mp hmem with ⟨c, hc⟩
    have heq : Φ (zToR z) = Φ (c • vR) := by rw [map_smul]; exact hc.symm
    have hzc : ∀ i : Fin 19, (z i : ℝ) = c * (v i : ℝ) := fun i => congrFun (hΦ_inj heq) i
    obtain ⟨k, hk⟩ := prim_ker_zspan v hv_pos hv_prim z c hzc
    exact ⟨k, funext hk⟩
  let Λ : Submodule ℤ E19 := range castZ
  have hΛ_fg : Module.Finite ℤ Λ := by
    have : Module.Finite ℤ (Fin 19 → ℤ) := inferInstance
    exact Module.Finite.range castZ
  have hΛ_tf : Module.IsTorsionFree ℤ Λ := sub_int_tf Λ
  have hΛ_free : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let ιΛ := Module.Free.ChooseBasisIndex ℤ Λ
  have : Fintype ιΛ := inferInstance
  let βΛ : Module.Basis ιΛ ℤ Λ := Module.Free.chooseBasis ℤ Λ
  have hliftΛ_ex : ∀ j : ιΛ, ∃ z : Fin 19 → ℤ, castZ z = (βΛ j).1 := fun j => (βΛ j).2
  let liftΛ : ιΛ → (Fin 19 → ℤ) := fun j => (hliftΛ_ex j).choose
  have hliftΛ_eq : ∀ j : ιΛ, castZ (liftΛ j) = (βΛ j).1 := fun j => (hliftΛ_ex j).choose_spec
  let fullZ : Option ιΛ → (Fin 19 → ℤ) := fun o => match o with
    | none => vInt
    | some j => liftΛ j
  have hfullZ_ind : LinearIndependent ℤ fullZ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmap := congrArg castZ hc
    simp only [sum_option, map_add, map_sum, map_smul, map_zero, fullZ,
      hcastZ_vInt, smul_zero, zero_add, hliftΛ_eq] at hmap
    have hβ0 : ∑ j : ιΛ, c (some j) • βΛ j = 0 := by apply Subtype.ext; simpa using hmap
    have hc_some : ∀ j : ιΛ, c (some j) = 0 := Fintype.linearIndependent_iff.mp βΛ.linearIndependent _ hβ0
    simp only [sum_option, hc_some, zero_smul, sum_const_zero, add_zero, fullZ] at hc
    have hc0 : c none = 0 := by
      have h0 := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vInt] at h0; exact (mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr (ne_of_gt (hv_pos 0)))
    intro o; cases o with | none => exact hc0 | some j => exact hc_some j
  have hfullZ_span : ⊤ ≤ span ℤ (Set.range fullZ) := by
    intro z _
    have hzΛ : castZ z ∈ Λ := ⟨z, rfl⟩
    let c := βΛ.repr ⟨castZ z, hzΛ⟩
    have hrepr := congrArg Subtype.val (βΛ.sum_repr ⟨castZ z, hzΛ⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    have hdiff_ker : castZ (z - ∑ j : ιΛ, c j • liftΛ j) = 0 := by
      rw [map_sub, map_sum]
      have hsum : ∑ j : ιΛ, castZ (c j • liftΛ j) = castZ z := by
        calc ∑ j : ιΛ, castZ (c j • liftΛ j)
            = ∑ j : ιΛ, c j • (βΛ j).1 := sum_congr rfl fun j _ => by rw [map_smul, hliftΛ_eq]
          _ = castZ z := hrepr
      rw [hsum, sub_self]
    obtain ⟨k0, hk0⟩ := hker_castZ _ hdiff_ker
    have hz_eq : z = k0 • fullZ none + ∑ j : ιΛ, c j • fullZ (some j) := by simp only [fullZ]; rw [← hk0]; abel
    rw [hz_eq]
    refine add_mem (Submodule.smul_mem _ _ (subset_span ⟨none, rfl⟩)) ?_
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨some j, rfl⟩)
  let basis_fullZ : Module.Basis (Option ιΛ) ℤ (Fin 19 → ℤ) := Module.Basis.mk hfullZ_ind hfullZ_span
  have hcard_ιΛ : Fintype.card ιΛ = 18 := by
    have h1 := finrank_eq_card_basis basis_fullZ
    have h2 : finrank ℤ (Fin 19 → ℤ) = 19 := by simp
    rw [card_option] at h1; omega
  let eqv18 : Fin 18 ≃ ιΛ := (Fintype.equivFinOfCardEq hcard_ιΛ).symm
  let gΛ : Fin 18 → E19 := fun j => (βΛ (eqv18 j)).1
  have hΛ_span_g : Λ = span ℤ (Set.range gΛ) := by
    apply le_antisymm
    · intro y hy
      have hrepr := congrArg Subtype.val (βΛ.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr; rw [← hrepr]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact subset_span ⟨eqv18.symm j, by simp [gΛ]⟩
    · rw [span_le]
      rintro y ⟨j, rfl⟩; exact (βΛ (eqv18 j)).2
  have hgΛ_ind : LinearIndependent ℝ gΛ := by
    have hspan_eq : span ℝ (Set.range gΛ) = Kvᗮ := by
      apply le_antisymm
      · rw [span_le]
        rintro y ⟨j, rfl⟩
        rcases (βΛ (eqv18 j)).2 with ⟨z, hz⟩
        dsimp [gΛ]; rw [← hz]; exact sp_mem Kvᗮ _
      · intro y hy
        let x : Fin 19 → ℝ := fun i => y.ofLp i * Real.sqrt (q i)
        have hΦx : Φ x = y := by ext i; dsimp [Φ, x]; exact mul_div_cancel_right₀ _ (ne_of_gt (hsqrtq_pos i))
        have hΨx : Ψ x = y := by change πH (Φ x) = y; rw [hΦx]; exact sp_self.mpr hy
        have hx_std : x = ∑ i : Fin 19, x i • (fun k => if k = i then (1 : ℝ) else 0) := by funext k; simp
        rw [← hΨx, hx_std, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        let eiZ : Fin 19 → ℤ := fun k => if k = i then 1 else 0
        have hei : Ψ (fun k => if k = i then (1 : ℝ) else 0) = castZ eiZ := by change Ψ _ = Ψ (zToR eiZ); congr 1; funext k; dsimp [zToR, eiZ]; split_ifs <;> simp
        rw [hei]
        have hmemΛ : castZ eiZ ∈ Λ := ⟨eiZ, rfl⟩
        rw [hΛ_span_g, mem_span_range_iff_exists_fun] at hmemΛ
        rcases hmemΛ with ⟨c, hc⟩
        rw [← hc]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
    have hdim_Kv_orth : finrank ℝ Kvᗮ = 18 := by
      have hsum := finrank_add_finrank_orthogonal Kv
      have hdimE : finrank ℝ E19 = 19 := by simp [E19]
      have hdimKv : finrank ℝ Kv = 1 := finrank_span_singleton hvtilde_ne
      omega
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]; change 18 = finrank ℝ (span ℝ (Set.range gΛ)); rw [hspan_eq, hdim_Kv_orth]
  obtain ⟨b, hb_ind, hΛ_b, hb_ratio⟩ := ex_kz 18 Λ ⟨gΛ, hgΛ_ind, hΛ_span_g⟩
  have ha_ex : ∀ j : Fin 18, ∃ z : Fin 19 → ℤ, castZ z = b j := fun j => by
    have hmem : b j ∈ Λ := hΛ_b ▸ subset_span ⟨j, rfl⟩
    exact hmem
  let a : Fin 18 → (Fin 19 → ℤ) := fun j => (ha_ex j).choose
  have ha_eq : ∀ j : Fin 18, castZ (a j) = b j := fun j => (ha_ex j).choose_spec
  let A_int : Fin 19 → (Fin 19 → ℤ) := Fin.cons vInt a
  have hA_ind : LinearIndependent ℤ A_int := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [sum_univ_succ] at hc
    have hmap := congrArg castZ hc
    simp only [map_add, map_sum, map_smul, map_zero, A_int, cons_zero, cons_succ,
      hcastZ_vInt, smul_zero, zero_add, ha_eq] at hmap
    have hreal : ∑ j : Fin 18, (c j.succ : ℝ) • b j = 0 := by simpa [Int.cast_smul_eq_zsmul ℝ] using hmap
    have hc_succ : ∀ j : Fin 18, c j.succ = 0 := fun j => Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hb_ind _ hreal j)
    simp only [hc_succ, zero_smul, sum_const_zero, add_zero, A_int, cons_zero] at hc
    have hc0 : c 0 = 0 := by
      have h0 := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vInt] at h0; exact (mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr (ne_of_gt (hv_pos 0)))
    intro i; refine Fin.cases hc0 hc_succ i
  have hA_span : ⊤ ≤ span ℤ (Set.range A_int) := by
    intro z _
    have hzΛ : castZ z ∈ Λ := ⟨z, rfl⟩
    rw [hΛ_b, mem_span_range_iff_exists_fun] at hzΛ
    rcases hzΛ with ⟨c, hc⟩
    have hdiff_ker : castZ (z - ∑ j : Fin 18, c j • a j) = 0 := by
      rw [map_sub, map_sum]
      have hsum : ∑ j : Fin 18, castZ (c j • a j) = castZ z := by rw [← hc]; refine sum_congr rfl fun j _ => by rw [map_smul, ha_eq]
      rw [hsum, sub_self]
    obtain ⟨k0, hk0⟩ := hker_castZ _ hdiff_ker
    have hz_eq : z = k0 • A_int 0 + ∑ j : Fin 18, c j • A_int j.succ := by simp only [A_int, cons_zero, cons_succ]; rw [← hk0]; abel
    rw [hz_eq]
    refine add_mem (Submodule.smul_mem _ _ (subset_span ⟨0, rfl⟩)) ?_
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j.succ, rfl⟩)
  let M_int : Matrix (Fin 19) (Fin 19) ℤ := Matrix.of fun r c => A_int c r
  have hM_det_sq : ((M_int.det : ℤ) : ℝ) ^ 2 = 1 := by
    let basisA : Module.Basis (Fin 19) ℤ (Fin 19 → ℤ) := Module.Basis.mk hA_ind hA_span
    let N_int : Matrix (Fin 19) (Fin 19) ℤ := Matrix.of fun r c => basisA.repr (Pi.single c 1) r
    have hMN : M_int * N_int = 1 := by
      ext r c; simp only [Matrix.mul_apply, M_int, N_int, of_apply, Matrix.one_apply]
      have hrepr := congrFun (basisA.sum_repr (Pi.single c (1 : ℤ))) r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisA, Module.Basis.coe_mk] at hrepr
      have hswap : ∑ x : Fin 19, A_int x r * (basisA.repr (Pi.single c 1)) x = ∑ x : Fin 19, (basisA.repr (Pi.single c 1)) x * A_int x r :=
        sum_congr rfl fun x _ => mul_comm _ _
      rw [hswap, hrepr]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    have hunit : IsUnit M_int.det := by
      have h1 : M_int.det * N_int.det = 1 := by rw [← det_mul, hMN, det_one]
      exact isUnit_iff_exists_inv.mpr ⟨N_int.det, h1⟩
    rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> simp [h1]
  let B_full : Fin 19 → E19 := Fin.cons vtilde b
  have hb_orth_v : ∀ j : Fin 18, b j ∈ Kvᗮ := fun j => by
    rw [← ha_eq j]; exact sp_mem Kvᗮ _
  have hB_full_ind : LinearIndependent ℝ B_full := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [sum_univ_succ] at hc
    have hP_v : πH vtilde = 0 := hcastZ_vInt
    have hP_b : ∀ j : Fin 18, πH (b j) = b j := fun j => sp_self.mpr (hb_orth_v j)
    have hP_hc := congrArg πH hc
    simp only [map_add, map_sum, map_smul, map_zero, B_full, cons_zero, cons_succ,
      hP_v, smul_zero, zero_add, hP_b] at hP_hc
    have hc_succ : ∀ j : Fin 18, c j.succ = 0 := Fintype.linearIndependent_iff.mp hb_ind _ hP_hc
    simp only [hc_succ, zero_smul, sum_const_zero, add_zero, B_full, cons_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hvtilde_ne
    intro i; refine Fin.cases hc0 hc_succ i
  have hB_full_det_sq : (colMatrix B_full).det ^ 2 = ∏ i : Fin 19, (q i)⁻¹ := by
    let B_lift : Fin 19 → E19 := fun j => Φ (zToR (A_int j))
    have hμ_ex : ∀ j : Fin 18, ∃ μ : ℝ, b j = Φ (zToR (a j)) + μ • vtilde := fun j => by
      obtain ⟨t0, ht0⟩ := hΨ_shift (zToR (a j))
      refine ⟨t0, ?_⟩
      rw [← ha_eq j]; change Ψ (zToR (a j)) = _; rw [ht0, map_add, map_smul]
    let μ : Fin 18 → ℝ := fun j => (hμ_ex j).choose
    have hμ_eq : ∀ j : Fin 18, b j = Φ (zToR (a j)) + μ j • vtilde := fun j => (hμ_ex j).choose_spec
    let U_proj : Matrix (Fin 19) (Fin 19) ℝ := Matrix.of fun i j => if i = j then 1 else if i = 0 then Fin.cases 0 μ j else 0
    have hU_tri : U_proj.IsUpperTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hij
      simp [U_proj, hne, hi0]
    have hU_det : U_proj.det = 1 := by rw [det_of_isUpperTriangular hU_tri]; simp [U_proj]
    have hcol_mul : colMatrix B_full = colMatrix B_lift * U_proj := by
      ext r j; simp only [colMatrix, of_apply, Matrix.mul_apply]
      refine Fin.cases ?_ ?_ j
      · rw [sum_eq_single (0 : Fin 19)]
        · simp [U_proj, B_full, B_lift, A_int, vtilde, vInt, zToR, vR]
        · intro k _ hk0
          simp [U_proj, hk0]
        · intro h; exact (h (mem_univ 0)).elim
      · intro k
        have hk0 : k.succ ≠ 0 := succ_ne_zero k
        have hsum_2 : ∑ i : Fin 19, (B_lift i).ofLp r * U_proj i k.succ = (B_lift 0).ofLp r * μ k + (B_lift k.succ).ofLp r := by
          rw [sum_univ_succ]
          have h0 : U_proj 0 k.succ = μ k := by simp [U_proj, hk0.symm]
          have hrest : ∑ i : Fin 18, (B_lift i.succ).ofLp r * U_proj i.succ k.succ = (B_lift k.succ).ofLp r := by
            rw [sum_eq_single k]
            · simp [U_proj]
            · intro i _ hik
              have hne : i.succ ≠ k.succ := fun h => hik (succ_injective _ h)
              simp [U_proj, hne, succ_ne_zero i]
            · intro h; exact (h (mem_univ k)).elim
          rw [h0, hrest]
        rw [hsum_2]
        have hval := congrArg (fun x : E19 => x.ofLp r) (hμ_eq k)
        simp only [B_full, cons_succ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul] at hval ⊢
        have hB0 : B_lift 0 = vtilde := by dsimp [B_lift, A_int, vtilde, vInt, zToR, vR]; rfl
        have hBk : B_lift k.succ = Φ (zToR (a k)) := rfl
        rw [hval, hB0, hBk]; ring
    have hB_lift_eq : colMatrix B_lift = Matrix.diagonal (fun i : Fin 19 => (Real.sqrt (q i))⁻¹) * M_int.map Int.cast := by
      ext r c; simp only [colMatrix, B_lift, of_apply, diagonal_mul, map_apply,
        M_int, Φ, zToR, div_eq_inv_mul]
      rfl
    have hdet_lift : (colMatrix B_lift).det ^ 2 = ∏ i : Fin 19, (q i)⁻¹ := by
      rw [hB_lift_eq, det_mul, det_diagonal]
      have hmap_det : (M_int.map (Int.cast : ℤ → ℝ)).det = (M_int.det : ℝ) := by simpa using (RingHom.map_det (Int.castRingHom ℝ) M_int).symm
      rw [hmap_det, mul_pow, hM_det_sq, mul_one, ← prod_pow]
      refine prod_congr rfl fun i _ => ?_
      rw [inv_pow, Real.sq_sqrt (le_of_lt (hq_pos i))]
    rw [hcol_mul, det_mul, hU_det, mul_one, hdet_lift]
  have hgs_B0 : gs B_full 0 = vtilde := by simpa [B_full] using gs_zero (by omega) B_full
  have hgs_Bsucc : ∀ j : Fin 18, gs B_full j.succ = gs b j := by
    intro j
    have hspan_eq : pSpan B_full (j.1 + 1) = Kv ⊔ pSpan b j.1 := by
      apply le_antisymm
      · rw [pSpan, span_le]
        rintro x ⟨i, hi, rfl⟩
        refine Fin.cases ?_ ?_ i hi
        · intro _; exact mem_sup_left (subset_span rfl)
        · intro k hk
          exact mem_sup_right (subset_span ⟨k, by simpa using hk, rfl⟩)
      · refine sup_le ?_ ?_
        · rw [span_singleton_le_iff_mem]
          exact subset_span ⟨0, Nat.succ_pos _, rfl⟩
        · rw [pSpan, span_le]
          rintro x ⟨k, hk, rfl⟩; exact subset_span ⟨k.succ, Nat.succ_lt_succ hk, rfl⟩
    have hU_orth_Kv : pSpan b j.1 ≤ Kvᗮ := by rw [pSpan, span_le]; rintro x ⟨k, _, rfl⟩; exact hb_orth_v k
    have hgs_orth_Kv : gs b j ∈ Kvᗮ := by
      have h1 := hb_orth_v j
      have h2 := hU_orth_Kv (sub_gs_pSpan b j)
      have heq : gs b j = b j - (b j - gs b j) := by abel
      rw [heq]; exact sub_mem h1 h2
    have hgs_orth_W : gs b j ∈ (pSpan B_full (j.1 + 1))ᗮ := by
      rw [hspan_eq, mem_orthogonal]; intro u hu
      rcases mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [inner_add_left,
        (mem_orthogonal _ _).mp hgs_orth_Kv u1 hu1,
        (mem_orthogonal _ _).mp (gs_orth b j) u2 hu2, add_zero]
    have hdiff_W : B_full j.succ - gs b j ∈ pSpan B_full (j.1 + 1) := by rw [hspan_eq]; exact mem_sup_right (sub_gs_pSpan b j)
    have hkill : (pSpan B_full (j.1 + 1))ᗮ.starProjection (B_full j.succ - gs b j) = 0 := by
      have h := sp_add (pSpan B_full (j.1 + 1)) (B_full j.succ - gs b j)
      have hself := sp_self.mpr hdiff_W
      rw [hself] at h; exact add_left_cancel (h.trans (add_zero _).symm)
    have hfix : (pSpan B_full (j.1 + 1))ᗮ.starProjection (gs b j) = gs b j := sp_self.mpr hgs_orth_W
    have heq : gs B_full j.succ = (pSpan B_full (j.1 + 1))ᗮ.starProjection ((B_full j.succ - gs b j) + gs b j) := by
      unfold gs; congr 1; abel
    rw [heq, map_add, hkill, hfix, zero_add]
  have hcovol :
      ((∏ i : Fin 19, q i) * ∑ i : Fin 19, (vR i) ^ 2 / q i) * ∏ j : Fin 18, ‖gs b j‖ ^ 2 = 1 := by
    have hdet := det_sq_gs B_full hB_full_ind
    rw [hB_full_det_sq] at hdet; rw [prod_univ_succ (f := fun i => ‖gs B_full i‖ ^ 2), hgs_B0] at hdet
    have hprod_gs : ∏ j : Fin 18, ‖gs B_full j.succ‖ ^ 2 = ∏ j : Fin 18, ‖gs b j‖ ^ 2 := prod_congr rfl fun j _ => by rw [hgs_Bsucc j]
    rw [hprod_gs, hΦ_norm_sq] at hdet
    calc ((∏ i : Fin 19, q i) * ∑ i : Fin 19, (vR i) ^ 2 / q i) * ∏ j : Fin 18, ‖gs b j‖ ^ 2
        = (∏ i : Fin 19, q i) * ((∑ i : Fin 19, (vR i) ^ 2 / q i) * ∏ j : Fin 18, ‖gs b j‖ ^ 2) := by ring
      _ = (∏ i : Fin 19, q i) * ∏ i : Fin 19, (q i)⁻¹ := by rw [← hdet]
      _ = ∏ i : Fin 19, (q i * (q i)⁻¹) := (prod_mul_distrib).symm
      _ = 1 := by refine prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
  let t : Fin 18 → ℝ := fun j => ‖gs b j‖ ^ 2
  have ht_pos : ∀ j : Fin 18, 0 < t j := fun j => sq_pos_of_pos (norm_pos_iff.mpr (gs_ne0 hb_ind j))
  have hpref : ∀ r : ℕ, r ≤ 18 → ∑ j : Fin 18 with j.1 < r, (c_rat j : ℝ) ≤ ∑ j : Fin 18 with j.1 < r, t j := by
    intro r hr
    have hsum_c : ∑ j : Fin 18 with j.1 < r, (c_rat j : ℝ) = (B_rat r : ℝ) := by
      have hq_sum := sum_c_eq_B r hr
      exact_mod_cast hq_sum
    rw [hsum_c]
    by_cases hr0 : r = 0
    · subst hr0; simp [B_rat_zero]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr19 : r + 1 ≤ 19 := by omega
    let Aq : Fin (r + 1) → (Fin 19 → ℚ) := fun k i => (A_int (castLE hr19 k) i : ℚ)
    let Vr : Submodule ℚ (Fin 19 → ℚ) := span ℚ (Set.range Aq)
    have hAq_ind : LinearIndependent ℚ Aq := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      obtain ⟨D, hD_pos, hD_dvd⟩ : ∃ D : ℕ, 0 < D ∧ ∀ k : Fin (r + 1), (c k).den ∣ D :=
        ⟨∏ k : Fin (r + 1), (c k).den, prod_pos fun k _ => (c k).pos,
          fun k => dvd_prod_of_mem (fun j : Fin (r + 1) => (c j).den) (mem_univ k)⟩
      let cz : Fin 19 → ℤ := fun j => if hj : j.1 < r + 1 then (c ⟨j.1, hj⟩).num * ((D / (c ⟨j.1, hj⟩).den : ℕ) : ℤ) else 0
      have hcz_eq : ∀ k : Fin (r + 1), (cz (castLE hr19 k) : ℚ) = (D : ℚ) * c k := by
        intro k
        have hdvd := hD_dvd k
        have hDmul : ((D / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ) = (D : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (c k).pos)
        have hnum_div : ((c k).num : ℚ) / ((c k).den : ℚ) = c k := Rat.num_div_den (c k)
        simp only [cz, val_castLE, k.2, ↓reduceDIte]; push_cast
        calc ((c k).num : ℚ) * ((D / (c k).den : ℕ) : ℚ)
            = (((c k).num : ℚ) / ((c k).den : ℚ)) * (((D / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ)) := by field_simp [hden_ne]
          _ = c k * (D : ℚ) := by rw [hnum_div, hDmul]
          _ = (D : ℚ) * c k := mul_comm _ _
      have hsum_z : ∑ j : Fin 19, cz j • A_int j = 0 := by
        funext i
        have hi_q : ((∑ j : Fin 19, cz j • A_int j) i : ℚ) = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
          have hfilt : ∑ j : Fin 19, (cz j : ℚ) * (A_int j i : ℚ) = ∑ k : Fin (r + 1), (cz (castLE hr19 k) : ℚ) * (A_int (castLE hr19 k) i : ℚ) := by
            have h1 : univ.filter (fun j : Fin 19 => j.1 < r + 1) = univ.image (castLE hr19) := by
              ext j; simp only [mem_filter, mem_univ, true_and, mem_image]; exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
            have hsub : univ.filter (fun j : Fin 19 => j.1 < r + 1) ⊆ univ := subset_univ _
            rw [← sum_subset hsub]
            · rw [h1, sum_image (fun _ _ _ _ h => castLE_injective hr19 h)]
            · intro j _ hnot
              have hge : ¬ j.1 < r + 1 := fun h => hnot (mem_filter.mpr ⟨mem_univ j, h⟩)
              simp only [cz, hge, ↓reduceDIte, Int.cast_zero, zero_mul]
          rw [hfilt]
          have h2 : ∑ k : Fin (r + 1), (cz (castLE hr19 k) : ℚ) * Aq k i = (D : ℚ) * ∑ k : Fin (r + 1), c k * Aq k i := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => by rw [hcz_eq k]; ring
          have hc_i := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_i; change ∑ k : Fin (r + 1), (cz (castLE hr19 k) : ℚ) * Aq k i = 0; rw [h2, hc_i, mul_zero]
        exact_mod_cast hi_q
      have hcz0 : ∀ j : Fin 19, cz j = 0 := Fintype.linearIndependent_iff.mp hA_ind cz hsum_z
      intro k
      have hk0 : (D : ℚ) * c k = 0 := by rw [← hcz_eq k, hcz0]; simp
      exact (mul_eq_zero.mp hk0).resolve_left (Nat.cast_ne_zero.mpr (ne_of_gt hD_pos))
    have hVr_dim : finrank ℚ Vr = r + 1 := by rw [finrank_span_eq_card hAq_ind, Fintype.card_fin]
    have hv_in_Vr : ∃ vq ∈ Vr, ∀ i : Fin 19, 0 < vq i := by
      refine ⟨Aq 0, subset_span ⟨0, rfl⟩, fun i => ?_⟩
      dsimp [Aq, A_int, vInt]; exact Nat.cast_pos.mpr (hv_pos i)
    obtain ⟨aq, haq_mem, ts, _, hsep⟩ := ex_sep_pt hLRC r hr1 hr Vr hVr_dim hv_in_Vr
    let s : Fin 19 → ℝ := fun i => (aq i : ℝ) * ts
    have hΨs_mem : Ψ s ∈ pSpan b r := by
      rw [mem_span_range_iff_exists_fun] at haq_mem
      rcases haq_mem with ⟨cq, hcq⟩
      have hs_eq : s = ∑ k : Fin (r + 1), ((cq k : ℝ) * ts) • zToR (A_int (castLE (by omega) k)) := by
        funext i
        have hi := congrArg (fun x : ℚ => (x : ℝ)) (congrFun hcq i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
          Aq, Rat.cast_intCast] at hi
        dsimp [s, zToR]; rw [← hi, sum_mul]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => by ring
      rw [hs_eq, map_sum, sum_univ_succ]
      have h0_term : Ψ (((cq 0 : ℝ) * ts) • zToR (A_int 0)) = 0 := by rw [map_smul]; change ((cq 0 : ℝ) * ts) • castZ vInt = 0; rw [hcastZ_vInt, smul_zero]
      rw [show castLE (by omega : r + 1 ≤ 19) (0 : Fin (r + 1)) = 0 from rfl, h0_term, zero_add]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      have hk_eq : castLE (by omega : r + 1 ≤ 19) k.succ = (castLE hr k).succ := Fin.ext rfl
      rw [hk_eq]; change castZ (a (castLE hr k)) ∈ pSpan b r; rw [ha_eq]; exact subset_span ⟨castLE hr k, k.2, rfl⟩
    obtain ⟨m_babai, hbabai⟩ := babai_np b r hr (Ψ s) hΨs_mem
    let z_int : Fin 19 → ℤ := ∑ j : Fin r, m_babai j • a (castLE hr j)
    have hu_eq : ∑ j : Fin r, (m_babai j : ℝ) • b (castLE hr j) = Ψ (zToR z_int) := by
      change _ = castZ z_int; dsimp [z_int]; rw [map_sum]
      refine sum_congr rfl fun j _ => by
        rw [map_smul, ha_eq, Int.cast_smul_eq_zsmul ℝ]
    rw [hu_eq, ← map_sub] at hbabai
    let β : ℝ := 1 / (20 - (r : ℝ)) - 1 / 20
    have hβ_pos : 0 < β := by
      dsimp [β]
      have h1 : (0 : ℝ) < 20 - (r : ℝ) := by
        have : (r : ℝ) ≤ 18 := by exact_mod_cast hr
        linarith
      have h2 : 20 - (r : ℝ) < 20 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have := one_div_lt_one_div_of_lt h1 h2
      linarith
    have hlb : β ^ 2 ≤ ‖Ψ (s - zToR z_int)‖ ^ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨t0, ht0⟩ := hΨ_shift (s - zToR z_int)
      have hsum_le : ∑ i : Fin 19, ((s - zToR z_int + t0 • vR) i) ^ 2 / q i ≤ β ^ 2 := by rw [← hΦ_norm_sq, ← ht0]; exact le_of_lt hlt
      obtain ⟨t1, ht1⟩ := ellip_sub_cube vR hvR_pos hM_pos hvM
        (s - zToR z_int + t0 • vR) hβ_pos hsum_le
      obtain ⟨i, hi_ce⟩ := hce_all (-(t0 + t1))
      have hdist : |vR i * (-(t0 + t1)) - (s i - (z_int i : ℝ))| ≤ β := by
        have h1 := ht1 i
        have heq : vR i * (-(t0 + t1)) - (s i - (z_int i : ℝ)) = -((s - zToR z_int + t0 • vR) i + t1 * vR i) := by
          simp [zToR]; ring
        rw [heq, abs_neg]; exact h1
      have hrho_i : 1 / 20 ≤ rho (vR i * (-(t0 + t1))) := by
        have htri := rho_ge_sub_abs (s i - (z_int i : ℝ)) (vR i * (-(t0 + t1)))
        rw [rho_sub_int] at htri
        have hs_sep : 1 / (20 - (r : ℝ)) ≤ rho (s i) := hsep i
        dsimp [β] at hdist; linarith
      change rho (vR i * (-(t0 + t1))) < 1 / 20 at hi_ce; linarith
    have hsum_t : ∑ j : Fin r, ‖gs b (castLE hr j)‖ ^ 2 = ∑ j : Fin 18 with j.1 < r, t j := by
      refine sum_bij (fun j _ => castLE hr j) ?_ ?_ ?_ ?_
      · intro j _; exact mem_filter.mpr ⟨mem_univ _, j.2⟩
      · intro _ _ _ _ h; exact castLE_injective hr h
      · intro j hj; exact ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    have hB_eq : (B_rat r : ℝ) = 4 * β ^ 2 := by dsimp [B_rat, β]; push_cast; rfl
    rw [hB_eq, ← hsum_t]; linarith
  let cR : Fin 18 → ℝ := fun i => (c_rat i : ℝ)
  have hcR_pos : ∀ i : Fin 18, 0 < cR i := fun i => Rat.cast_pos.mpr (c_rat_pos i)
  have hcR_ratio : ∀ i : Fin 18, (hi : i.1 + 1 < 18) → cR i ≤ (3 / 4 : ℝ) * cR ⟨i.1 + 1, hi⟩ := by
    intro i hi
    have hq := c_rat_ratio i hi
    have hcast : ((c_rat i : ℚ) : ℝ) ≤ (((3 / 4 : ℚ) * c_rat ⟨i.1 + 1, hi⟩ : ℚ) : ℝ) := Rat.cast_le.mpr hq
    push_cast at hcast; exact hcast
  have hprod_ge : ∏ i : Fin 18, cR i ≤ ∏ i : Fin 18, t i :=
    prod_min (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      cR t hcR_pos ht_pos hcR_ratio hb_ratio hpref
  have hshape : (∑ i : Fin 19, vR i) ^ 2 ≤ (∏ i : Fin 19, q i) * ∑ i : Fin 19, (vR i) ^ 2 / q i := shape_ge_1 vR hvR_pos
  have hK_pos : 0 < ∏ i : Fin 18, cR i := prod_pos fun i _ => hcR_pos i
  have hbound_one : (∑ i : Fin 19, vR i) ^ 2 * ∏ i : Fin 18, cR i ≤ 1 := by
    calc (∑ i : Fin 19, vR i) ^ 2 * ∏ i : Fin 18, cR i
        ≤ ((∏ i : Fin 19, q i) * ∑ i : Fin 19, (vR i) ^ 2 / q i) * ∏ i : Fin 18, t i :=
          mul_le_mul hshape hprod_ge (le_of_lt hK_pos)
            (mul_nonneg (prod_nonneg fun i _ => le_of_lt (hq_pos i))
              (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos i))))
      _ = 1 := hcovol
  have hnum_lt : (1 : ℝ) < (29118232291370609660314 : ℝ) ^ 2 * ∏ i : Fin 18, cR i := by
    have hq := inv_flag_lt_sq
    have hr : ((1 : ℚ) : ℝ) < (((29118232291370609660314 : ℚ) ^ 2 * ∏ i : Fin 18, c_rat i : ℚ) : ℝ) := Rat.cast_lt.mpr hq
    push_cast at hr; exact hr
  have hsq_lt : (∑ i : Fin 19, vR i) ^ 2 < (29118232291370609660314 : ℝ) ^ 2 := by
    have hlt := lt_of_le_of_lt hbound_one hnum_lt
    exact lt_of_mul_lt_mul_right hlt (le_of_lt hK_pos)
  have hsum_cast : (∑ i : Fin 19, vR i) = ((∑ i : Fin 19, v i : ℕ) : ℝ) := (Nat.cast_sum univ v).symm
  rw [hsum_cast] at hsq_lt
  have hnat_sq : (∑ i : Fin 19, v i) ^ 2 < 29118232291370609660314 ^ 2 := by exact_mod_cast hsq_lt
  have hnat_lt : ∑ i : Fin 19, v i < 29118232291370609660314 := by
    by_contra hge
    push Not at hge
    have := Nat.pow_le_pow_left hge 2
    omega
  omega
end LR19Aux


theorem Conjectures.LonelyRunner.PrimitiveSumConditionalBound : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    (∀ m : ℕ, 1 ≤ m → m < 19 → ∀ w : Fin m → ℕ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((m : ℝ) + 1) ≤ ρ ((w i : ℝ) * t)) →
    ∀ v : Fin 19 → ℕ, (∀ i, 0 < v i) → (∀ d : ℕ, (∀ i, d ∣ v i) → d = 1) →
      (∀ t : ℝ, 0 < t → ∃ i, ρ ((v i : ℝ) * t) < 1 / 20) →
      (∑ i, v i) ≤ 29118232291370609660313) := by
  exact LR19Aux.main_bound

import Conjectures.Legendre.RedAThetaRemainderModel
import Conjectures.TwinPrimes.ChenMidRangeGrh.Core1D
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.TwinPrimes.ApShortError

open Finset

namespace ThetaDyadic

noncomputable def delta (x : ℝ) (m : ℕ) : ℝ :=
  Theta.H (2 * x) m - Theta.H x m

theorem delta_eq_min {x : ℝ} (hx : 0 < x) (m : ℕ) :
    delta x m = min (1 / (2 * x)) (Theta.H (2 * x) m) := by
  have e : x⁻¹ - (2*x)⁻¹ = 1 / (2*x) := by
    field_simp [hx.ne']
    <;> ring
  have hp : 0 ≤ 1 / (2*x) := by positivity
  unfold delta Theta.H
  by_cases h : x⁻¹ ≤ (m : ℝ)⁻¹
  · have hs : 0 ≤ (m : ℝ)⁻¹ - x⁻¹ := sub_nonneg.mpr h
    have ht : (m : ℝ)⁻¹ - (2*x)⁻¹ = ((m : ℝ)⁻¹ - x⁻¹) + 1 / (2*x) := by linarith
    rw [max_eq_right hs, max_eq_right (show 0 ≤ (m : ℝ)⁻¹ - (2*x)⁻¹ by linarith)]
    rw [min_eq_left (show 1 / (2*x) ≤ (m : ℝ)⁻¹ - (2*x)⁻¹ by linarith)]
    linarith
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), sub_zero]
    exact (min_eq_right (max_le hp (by linarith))).symm

theorem delta_bounds {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 ≤ delta x m ∧ delta x m ≤ 1 / (2*x) := by
  rw [delta_eq_min hx]
  exact ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩

theorem delta_of_le {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ x) :
    delta x m = 1 / (2*x) := by
  have hmi := inv_anti₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m) hmx
  have e : x⁻¹ - (2*x)⁻¹ = 1 / (2*x) := by
    field_simp [hx.ne']
    <;> ring
  rw [delta_eq_min hx]
  refine min_eq_left ?_
  exact (show 1 / (2*x) ≤ (m : ℝ)⁻¹ - (2*x)⁻¹ by linarith).trans (le_max_right _ _)

theorem delta_of_ge {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2*x ≤ (m : ℝ)) :
    delta x m = 0 := by
  have ht : (m : ℝ)⁻¹ ≤ (2*x)⁻¹ := inv_anti₀ (by positivity) hm
  rw [delta_eq_min hx, Theta.H, max_eq_left (sub_nonpos.mpr ht), min_eq_right]
  positivity

theorem delta_gap {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ delta x a - delta x b ∧
      delta x a - delta x b ≤ ((b : ℝ) - (a : ℝ)) / x^2 := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have habR : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hbR : (0 : ℝ) < b := haR.trans_le habR
  have hmono : (b : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ := inv_anti₀ haR habR
  constructor
  · rw [sub_nonneg, delta_eq_min hx, delta_eq_min hx]
    exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hmono _))
  by_cases hbx : (b : ℝ) ≤ x
  · rw [delta_of_le hx ha (habR.trans hbx), delta_of_le hx (Nat.cast_pos.mp hbR) hbx, sub_self]
    exact div_nonneg (sub_nonneg.mpr habR) (sq_nonneg x)
  have hbx' : x ≤ (b : ℝ) := le_of_not_ge hbx
  let t := max x (a : ℝ)
  have ht : 0 < t := hx.trans_le (le_max_left _ _)
  have htb : t ≤ (b : ℝ) := max_le hbx' habR
  let f (u : ℝ) := max 0 (u⁻¹ - (2*x)⁻¹)
  have he : delta x a = f t := by
    by_cases hax : (a : ℝ) ≤ x
    · rw [delta_of_le hx ha hax]
      have e : x⁻¹ - (2*x)⁻¹ = 1 / (2*x) := by
        field_simp [hx.ne']
        <;> ring
      simp only [f, t, max_eq_left hax, e, max_eq_right (show 0 ≤ 1 / (2*x) by positivity)]
    · have hxa : x ≤ (a : ℝ) := le_of_not_ge hax
      have hi := inv_anti₀ hx hxa
      simp only [delta, Theta.H, max_eq_left (sub_nonpos.mpr hi), sub_zero, f, t, max_eq_right hxa]
  have hb : delta x b = f b := by
    simp only [delta, Theta.H, max_eq_left (sub_nonpos.mpr (inv_anti₀ hx hbx')), sub_zero, f]
  rw [he, hb]
  have hi := inv_anti₀ ht htb
  have hcap : f t - f b ≤ t⁻¹ - (b : ℝ)⁻¹ := by
    dsimp only [f]
    by_cases hp : 0 ≤ t⁻¹ - (2*x)⁻¹
    · rw [max_eq_right hp]
      linarith [le_max_right (0:ℝ) ((b:ℝ)⁻¹ - (2*x)⁻¹)]
    · rw [max_eq_left (le_of_not_ge hp)]
      linarith [le_max_left (0:ℝ) ((b:ℝ)⁻¹ - (2*x)⁻¹)]
  refine hcap.trans ?_
  rw [inv_sub_inv ht.ne' hbR.ne']
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr htb) (by positivity)
    (show x^2 ≤ t * (b:ℝ) by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) hbx' hx.le ht.le)).trans
    (div_le_div_of_nonneg_right (by linarith [le_max_right x (a:ℝ)]) (sq_nonneg x))

theorem delta_sum_bound (s : Finset ℕ) (a : ℕ → ℝ) {x C : ℝ}
    (hx : 0 < x) (hC : ∑ m ∈ s, |a m| ≤ C) :
    |∑ m ∈ s, a m * delta x m| ≤ C / (2*x) := by
  calc
    _ ≤ ∑ m ∈ s, |a m| * (1 / (2*x)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
      rw [abs_mul, abs_of_nonneg (delta_bounds hx m).1]
      exact mul_le_mul_of_nonneg_left (delta_bounds hx m).2 (abs_nonneg _)
    _ = (∑ m ∈ s, |a m|) * (1 / (2*x)) := (sum_mul _ _ _).symm
    _ ≤ C / (2*x) := by
      rw [div_eq_mul_one_div C]
      exact mul_le_mul_of_nonneg_right hC (by positivity)

theorem delta_cancelled_bound (a : ℕ → ℝ) {L R : ℕ} {x C : ℝ}
    (hL : 0 < L) (hLR : L ≤ R) (hx : 0 < x)
    (hZ : ∑ m ∈ Ioc L R, a m = 0) (hC : ∑ m ∈ Ioc L R, |a m| ≤ C) :
    |∑ m ∈ Ioc L R, a m * delta x m| ≤ C * (((R : ℝ) - L) / x^2) := by
  have he : (∑ m ∈ Ioc L R, a m * delta x m) =
        ∑ m ∈ Ioc L R, a m * (delta x m - delta x L) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hZ, zero_mul, sub_zero]
  rw [he]
  calc
      _ ≤ ∑ m ∈ Ioc L R, |a m| * (((R : ℝ) - L) / x^2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
        obtain ⟨hmL, hmR⟩ := mem_Ioc.mp hm
        have hg := delta_gap hx hL hmL.le
        rw [abs_mul, abs_sub_comm, abs_of_nonneg hg.1]
        exact mul_le_mul_of_nonneg_left (hg.2.trans
          (div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hmR) _) (sq_nonneg x)))
          (abs_nonneg _)
      _ = (∑ m ∈ Ioc L R, |a m|) * (((R : ℝ) - L) / x^2) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC
        (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLR)) (sq_nonneg x))

theorem beta_abs_le_mangoldt (q d m : ℕ) :
    |Theta.beta q d m| ≤ 2 * ArithmeticFunction.vonMangoldt m := by
  classical
  have h : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  unfold Theta.beta
  split_ifs <;> simp only [mul_one, mul_zero, abs_zero, abs_mul, abs_of_nonneg h,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] <;> linarith

theorem bounded_pivots {ι : Type*} [DecidableEq ι] (r : ℕ)
    (s : Finset ι) (v : ι → ℕ → ℝ) :
    ∃ P : Finset ι, P ⊆ s ∧ P.card ≤ r ∧ ∃ c : ι → ι → ℝ,
      ∀ i ∈ s, (∑ j ∈ P, |c i j|) ≤ (3 : ℝ)^r ∧
        ∀ k < r, v i k = ∑ j ∈ P, c i j * v j k := by
  induction r generalizing s v with
  | zero =>
    refine ⟨∅, empty_subset _, by simp only [card_empty, le_refl], fun _ _ => 0, ?_⟩
    exact fun i hi => ⟨by norm_num, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ r ih =>
    by_cases hz : ∀ i ∈ s, v i 0 = 0
    · obtain ⟨P, hPs, hPr, c, hc⟩ := ih s (fun i k => v i (k+1))
      refine ⟨P, hPs, hPr.trans (Nat.le_succ _), c, fun i hi => ⟨?_, ?_⟩⟩
      · rw [pow_succ]
        nlinarith only [(hc i hi).1, show 0 ≤ (3:ℝ)^r by positivity]
      · intro k hk
        cases k with
        | zero =>
          rw [hz i hi]
          exact (sum_eq_zero fun j hj => by rw [hz j (hPs hj), mul_zero]).symm
        | succ k =>
          exact (hc i hi).2 k (Nat.lt_of_succ_lt_succ hk)
    push Not at hz
    obtain ⟨i₀, hi₀, h₀⟩ := hz
    obtain ⟨p, hp, hmax⟩ := s.exists_max_image (fun i => |v i 0|) ⟨i₀, hi₀⟩
    have hp0 : 0 < |v p 0| := (abs_pos.mpr h₀).trans_le (hmax i₀ hi₀)
    have hpne : v p 0 ≠ 0 := abs_pos.mp hp0
    let t (i : ι) := v i 0 / v p 0
    have ht (i : ι) (hi : i ∈ s) : |t i| ≤ 1 := by
      dsimp only [t]
      rw [abs_div, div_le_one hp0]
      exact hmax i hi
    have ht0 (i : ι) : t i * v p 0 = v i 0 := div_mul_cancel₀ _ hpne
    obtain ⟨P, hPs, hPr, c, hc⟩ :=
      ih (s.erase p) (fun i k => v i (k+1) - t i * v p (k+1))
    have hpP : p ∉ P := fun he => (mem_erase.mp (hPs he)).1 rfl
    have hP (j : ι) (hj : j ∈ P) : j ∈ s := (mem_erase.mp (hPs hj)).2
    let a (i : ι) := t i - ∑ j ∈ P, c i j * t j
    let b (i j : ι) := if i = p then (if j = p then 1 else 0)
      else (if j = p then a i else c i j)
    refine ⟨insert p P, insert_subset hp hP, ?_, b, ?_⟩
    · rw [card_insert_of_notMem hpP]
      exact Nat.succ_le_succ hPr
    intro i hi
    by_cases hiP : i = p
    · subst i
      have hzero (j : ι) (hj : j ∈ P) : b p j = 0 := by
        simp only [b, if_pos (rfl : p = p), if_neg (ne_of_mem_of_not_mem hj hpP)]
      have hone : b p p = 1 := by
        dsimp only [b]
        rw [if_pos rfl, if_pos rfl]
      constructor
      · rw [sum_insert hpP, hone, abs_one,
          sum_eq_zero (fun j hj => by rw [hzero j hj, abs_zero]), add_zero]
        exact one_le_pow₀ (by norm_num)
      · intro k hk
        rw [sum_insert hpP, hone, one_mul,
          sum_eq_zero (fun j hj => by rw [hzero j hj, zero_mul]), add_zero]
    · have hiE : i ∈ s.erase p := mem_erase.mpr ⟨hiP, hi⟩
      have hbi : b i p = a i := by
        dsimp only [b]
        rw [if_neg hiP, if_pos rfl]
      have hbj (j : ι) (hj : j ∈ P) : b i j = c i j := by
        simp only [b, if_neg hiP, if_neg (ne_of_mem_of_not_mem hj hpP)]
      have ha : |a i| ≤ 1 + (3:ℝ)^r := by
        refine (abs_sub _ _).trans (add_le_add (ht i hi) ?_)
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans (hc i hiE).1)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (ht j (hP j hj))
      constructor
      · rw [sum_insert hpP, hbi, sum_congr rfl (fun j hj => congrArg abs (hbj j hj)), pow_succ]
        linarith only [ha, (hc i hiE).1, one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := r)]
      · intro k hk
        rw [sum_insert hpP, hbi, sum_congr rfl (fun j hj => by rw [hbj j hj])]
        unfold a
        rw [sub_mul, sum_mul]
        cases k with
        | zero =>
          simp only [mul_assoc _ (t _) (v p 0), ht0]
          ring
        | succ k =>
          have he := (hc i hiE).2 k (Nat.lt_of_succ_lt_succ hk)
          simp only [mul_sub, sum_sub_distrib, mul_assoc _ (t _) (v p (k+1))] at he
          simp only [mul_assoc _ (t _) (v p (k+1))]
          linarith only [he]

theorem sparse_kernel {ι : Type*} [DecidableEq ι] (r : ℕ)
    (s : Finset ι) (v : ι → ℕ → ℝ)
    (hs : r + (2 * 3^r * (r+1) + 1)^r < s.card) :
    ∃ a : ι → ℝ, (∀ i, |a i| ≤ 1) ∧ (∃ i ∈ s, a i = -1) ∧
      (∑ i ∈ s, |a i|) ≤ 3 ∧ ∀ k < r, ∑ i ∈ s, a i * v i k = 0 := by
  classical
  obtain ⟨P, hPs, hPr, c, hc⟩ := bounded_pivots r s v
  let D : ℕ := r+1
  let C : ℕ := 3^r
  let J : ℕ := 2*C*D+1
  have hD : 0 < (D : ℝ) := by dsimp only [D]; positivity
  have hC : (C : ℝ) = (3:ℝ)^r := by simp only [C, Nat.cast_pow, Nat.cast_ofNat]
  have hcoord (i : ι) (hi : i ∈ s) (j : P) : |c i j| ≤ (C : ℝ) := by
    rw [hC]
    exact (single_le_sum (fun j _ => abs_nonneg (c i j)) j.2).trans (hc i hi).1
  let y (i : ι) (j : P) := (D : ℝ) * (c i j + C)
  have hy (i : ι) (hi : i ∈ s) (j : P) : 0 ≤ y i j ∧ y i j < (J : ℝ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hcoord i hi j)
    constructor
    · exact mul_nonneg hD.le (by linarith)
    · dsimp only [y, J]
      push_cast
      have ht := mul_le_mul_of_nonneg_left hu hD.le
      nlinarith only [ht]
  let t := s \ P
  have ht (i : t) : (i : ι) ∈ s := (mem_sdiff.mp i.2).1
  let code (i : t) (j : P) : Fin J :=
    ⟨⌊y i j⌋₊, (Nat.floor_lt (hy i (ht i) j).1).mpr (hy i (ht i) j).2⟩
  have hcard : Fintype.card (P → Fin J) < Fintype.card t := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
    have hp := Nat.pow_le_pow_right (show 0 < J by dsimp only [J]; omega) hPr
    have hsum : t.card + P.card = s.card := card_sdiff_add_card_eq_card hPs
    change r + J^r < s.card at hs
    omega
  obtain ⟨i, l, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  have hil : (i : ι) ≠ (l : ι) := fun h => hne (Subtype.ext h)
  have hiP : (i : ι) ∉ P := (mem_sdiff.mp i.2).2
  have hlP : (l : ι) ∉ P := (mem_sdiff.mp l.2).2
  let b (j : ι) := c i j - c l j
  have hb (j : ι) (hj : j ∈ P) : |b j| ≤ 1 / (D : ℝ) := by
    let k : P := ⟨j,hj⟩
    have heq : ⌊y i k⌋₊ = ⌊y l k⌋₊ := congrArg Fin.val (congrFun he k)
    have hi₁ := Nat.floor_le (hy i (ht i) k).1
    have hl₁ := Nat.floor_le (hy l (ht l) k).1
    have hi₂ := Nat.lt_floor_add_one (y i k)
    have hl₂ := Nat.lt_floor_add_one (y l k)
    rw [heq] at hi₁ hi₂
    apply abs_le.mpr
    constructor
    · have hd : -(1 / (D : ℝ)) * (D : ℝ) = -1 := by field_simp
      apply (mul_le_mul_iff_of_pos_right hD).mp
      rw [hd]
      dsimp only [y, k] at hi₁ hl₂
      dsimp only [b]
      linarith only [hi₁, hl₂]
    · apply (le_div_iff₀ hD).mpr
      dsimp only [y, k] at hi₂ hl₁
      dsimp only [b]
      linarith only [hi₂, hl₁]
  let a (j : ι) := if j = (i : ι) then -1 else
    if j = (l : ι) then 1 else if j ∈ P then b j else 0
  have hai : a i = -1 := by simp only [a, if_pos (rfl : (i : ι) = i)]
  have hal : a l = 1 := by
    dsimp only [a]
    rw [if_neg hil.symm, if_pos rfl]
  have hja (j : ι) (hj : j ∈ P) : a j = b j := by
    have hji : j ≠ (i : ι) := ne_of_mem_of_not_mem hj hiP
    have hjl : j ≠ (l : ι) := ne_of_mem_of_not_mem hj hlP
    simp only [a, if_neg hji, if_neg hjl, if_pos hj]
  have hsub : insert (i : ι) (insert (l : ι) P) ⊆ s :=
    insert_subset (ht i) (insert_subset (ht l) hPs)
  have hni : (i : ι) ∉ insert (l : ι) P := by
    simp only [mem_insert, hil, hiP, or_self, not_false_eq_true]
  have haout (j : ι) (hj : j ∉ insert (i : ι) (insert (l : ι) P)) : a j = 0 := by
    simp only [mem_insert, not_or] at hj
    simp only [a, if_neg hj.1, if_neg hj.2.1, if_neg hj.2.2]
  refine ⟨a, ?_, ⟨i, ht i, hai⟩, ?_, ?_⟩
  · intro j
    by_cases hji : j = (i : ι)
    · rw [hji, hai, abs_neg, abs_one]
    by_cases hjl : j = (l : ι)
    · rw [hjl, hal, abs_one]
    by_cases hj : j ∈ P
    · have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr (Nat.succ_pos _)
      rw [hja j hj]
      exact (hb j hj).trans ((div_le_one hD).mpr hD1)
    · rw [haout j (by simp only [mem_insert, hji, hjl, hj, or_self, not_false_eq_true]),
        abs_zero]
      exact zero_le_one
  · rw [← sum_subset hsub (fun j _ hj => by rw [haout j hj, abs_zero]),
      sum_insert hni, sum_insert hlP, hai, hal, abs_neg, abs_one]
    have hsum : (∑ j ∈ P, |a j|) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ P, 1 / (D : ℝ) :=
          sum_le_sum fun j hj => by rw [hja j hj]; exact hb j hj
        _ = (P.card : ℝ) / D := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 := (div_le_one hD).mpr (Nat.cast_le.mpr (hPr.trans (Nat.le_succ _)))
    linarith only [hsum]
  · intro k hk
    rw [← sum_subset hsub (fun j _ hj => by rw [haout j hj, zero_mul]),
      sum_insert hni, sum_insert hlP, hai, hal, neg_one_mul, one_mul,
      sum_congr rfl (fun j hj => by rw [hja j hj])]
    simp only [b, sub_mul, sum_sub_distrib, ← (hc i (ht i)).2 k hk, ← (hc l (ht l)).2 k hk]
    ring

noncomputable def rampSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, ((N : ℝ) - k) * a k

theorem rampSum_succ (a : ℕ → ℝ) (N : ℕ) :
    rampSum a (N+1) = rampSum a N + ∑ k ∈ range (N+1), a k := by
  have he (k : ℕ) :
      (((N+1 : ℕ) : ℝ) - k) * a k = ((N : ℝ) - k) * a k + a k := by
    rw [Nat.cast_succ]
    ring
  unfold rampSum
  simp only [sum_range_succ (n := N), he, sum_add_distrib, sub_self, zero_mul, zero_add]
  ring

theorem double_summation_by_parts (a g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, a k * g k) =
      (∑ k ∈ range N, rampSum a (k+1) * (g k - 2*g (k+1) + g (k+2))) +
        (∑ k ∈ range N, a k) * g N + rampSum a N * (g N - g (N+1)) := by
  induction N with
  | zero => simp only [range_zero, sum_empty, rampSum, zero_mul, add_zero]
  | succ n ih =>
    simp only [sum_range_succ (n := n), rampSum_succ a n]
    rw [ih]
    ring

theorem double_summation_bound (a g : ℕ → ℝ) {N : ℕ} {C : ℝ}
    (hg : g N = 0) (hg' : g (N+1) = 0)
    (ha : ∀ k < N, |rampSum a (k+1)| ≤ C) :
    |∑ k ∈ range N, a k * g k| ≤ C * ∑ k ∈ range N, |g k - 2*g (k+1) + g (k+2)| := by
  simp only [double_summation_by_parts a g N, hg, hg', mul_zero, sub_self, add_zero, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha k (mem_range.mp hk)) (abs_nonneg _)

noncomputable def squareMass (n : ℕ) : ℝ :=
  ∑ m ∈ Ioc (n^2) ((n+1)^2), ArithmeticFunction.vonMangoldt m

theorem squareMass_sum (N H : ℕ) :
    (∑ j ∈ range H, squareMass (N+j)) =
      ∑ m ∈ Ioc (N^2) ((N+H)^2), ArithmeticFunction.vonMangoldt m := by
  induction H with
  | zero => simp only [range_zero, sum_empty, Nat.add_zero, Ioc_eq_empty_of_le le_rfl]
  | succ H ih =>
    rw [sum_range_succ, ih, squareMass]
    exact (Theta.pieces _ (Nat.pow_le_pow_left (Nat.le_add_right N H) _)
      (Nat.pow_le_pow_left (by omega : N+H ≤ N+(H+1)) _)).symm

theorem many_good_square_windows (N : ℕ) (hN : 1 ≤ N) :
    N ≤ 2 * ((range N).filter (fun j =>
      squareMass (N+j) ≤ 10 * (Real.log 4 + 4) * N)).card := by
  classical
  let C := Real.log 4 + 4
  have hC : 0 < C := by dsimp only [C]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hNR : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have htotal : (∑ j ∈ range N, squareMass (N+j)) ≤ 5 * C * (N : ℝ)^2 := by
    rw [squareMass_sum]
    have hsub : Ioc (N^2) ((N+N)^2) ⊆ range ((N+N)^2+1) :=
      fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hm).2)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg (n := m))).trans ?_
    refine (Chebyshev.sum_range_vonMangoldt_le _).trans ?_
    change C * (((N+N)^2+1 : ℕ) : ℝ) ≤ 5*C*(N:ℝ)^2
    have hcast : (((N+N)^2+1 : ℕ) : ℝ) ≤ 5*(N:ℝ)^2 := by
      push_cast
      nlinarith only [hNR, sq_nonneg ((N:ℝ)-1)]
    linarith only [mul_le_mul_of_nonneg_left hcast hC.le]
  let G := (range N).filter (fun j => squareMass (N+j) ≤ 10*C*N)
  let B := range N \ G
  have hG : G ⊆ range N := filter_subset _ _
  have hBG : B.card + G.card = N := by rw [card_sdiff_add_card_eq_card hG, card_range]
  have hB : (B.card : ℝ) * (10*C*N) ≤ 5*C*(N:ℝ)^2 := by
    calc
      _ = ∑ _j ∈ B, 10*C*N := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ B, squareMass (N+j) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hjR, hjG⟩ := mem_sdiff.mp hj
        exact (le_of_not_ge fun he => hjG (mem_filter.mpr ⟨hjR,he⟩))
      _ ≤ ∑ j ∈ range N, squareMass (N+j) := by
        refine sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => ?_)
        exact sum_nonneg fun m _ => ArithmeticFunction.vonMangoldt_nonneg (n := m)
      _ ≤ _ := htotal
  have hBN : (2 : ℝ) * B.card ≤ N := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 5*C*(N:ℝ) by positivity)).mp
    linarith only [hB, show 2*(B.card:ℝ)*(5*C*N) = (B.card:ℝ)*(10*C*N) by ring,
      show (N:ℝ)*(5*C*N) = 5*C*(N:ℝ)^2 by ring]
  have hBN' : 2 * B.card ≤ N := by exact_mod_cast hBN
  change N ≤ 2 * G.card
  omega

theorem sparse_window_block (B : ℕ → ℕ → ℝ) (j n h : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Ico n (n+h))
    (hcard : 2*j + (2*3^(2*j)*(2*j+1)+1)^(2*j) < s.card)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ k ∈ s, squareMass k ≤ C) :
    ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
      (∀ m, m ∉ Ioc (n^2) ((n+h)^2) → u m = 0) ∧
      (∃ k ∈ s, ∀ m ∈ Ioc (k^2) (k^2+2*k), u m = -1) ∧
      (∑ m ∈ Ioc (n^2) ((n+h)^2), |u m| * ArithmeticFunction.vonMangoldt m) ≤ 3*C ∧
      ∀ i < j, Theta.A (B i) u (n^2) ((n+h)^2) = 0 ∧
        Theta.M (B i) u (n^2) ((n+h)^2) = 0 := by
  classical
  let R := Ioc (n^2) ((n+h)^2)
  let W (k : ℕ) := Ioc (k^2) ((k+1)^2)
  have hsub (k : ℕ) (hk : k ∈ s) : W k ⊆ R := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hs hk)
    obtain ⟨hmlo, hmhi⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨(Nat.pow_le_pow_left hlo _).trans_lt hmlo,
      hmhi.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hhi) _)⟩
  have hsep (k l m : ℕ) (hkl : k < l) (hk : m ∈ W k) (hl : m ∈ W l) : False :=
    (not_lt_of_ge ((mem_Ioc.mp hk).2.trans
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt hkl) _))) (mem_Ioc.mp hl).1
  let V (k i : ℕ) := if i < j then ∑ m ∈ W k, B i m
    else ∑ m ∈ W k, B (i-j) m * (m:ℝ)⁻¹
  obtain ⟨c, hc, ⟨k₀, hk₀, hck⟩, hsum, hV⟩ := sparse_kernel (2*j) s V hcard
  let weight (c' : ℕ → ℝ) (m : ℕ) := ∑ k ∈ s, if m ∈ W k then c' k else 0
  have hweight (c' : ℕ → ℝ) (m k : ℕ) (hk : k ∈ s) (hm : m ∈ W k) :
      weight c' m = c' k := by
    unfold weight
    rw [sum_eq_single_of_mem k hk]
    · exact if_pos hm
    · intro l _ hlk
      have hnot (hl : m ∈ W l) : False := by
        rcases lt_or_gt_of_ne hlk with hlt | hlt
        · exact hsep l k m hlt hl hm
        · exact hsep k l m hlt hm hl
      exact if_neg hnot
  have hwzero (c' : ℕ → ℝ) (m : ℕ) (hm : ∀ k ∈ s, m ∉ W k) : weight c' m = 0 :=
    sum_eq_zero (fun k hk => if_neg (hm k hk))
  have hsum' (c' f : ℕ → ℝ) :
      (∑ m ∈ R, weight c' m * f m) = ∑ k ∈ s, c' k * ∑ m ∈ W k, f m := by
    unfold weight
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum, ← sum_subset (hsub k hk)
      (f := fun m => (if m ∈ W k then c' k else 0) * f m)
      (fun m _ hm => by rw [if_neg hm, zero_mul])]
    exact sum_congr rfl fun m hm => by rw [if_pos hm]
  have habs (m : ℕ) : |weight c m| = weight (fun k => |c k|) m := by
    by_cases he : ∃ k ∈ s, m ∈ W k
    · obtain ⟨k, hk, hm⟩ := he
      rw [hweight c m k hk hm, hweight _ m k hk hm]
    · have hz : ∀ k ∈ s, m ∉ W k := fun k hk hmk => he ⟨k,hk,hmk⟩
      rw [hwzero c m hz, hwzero _ m hz, abs_zero]
  refine ⟨weight c, ?_, ?_, ⟨k₀,hk₀,?_⟩, ?_, ?_⟩
  · intro m
    by_cases he : ∃ k ∈ s, m ∈ W k
    · obtain ⟨k, hk, hm⟩ := he
      rw [hweight c m k hk hm]
      exact hc k
    · rw [hwzero _ _ (fun k hk hmk => he ⟨k,hk,hmk⟩), abs_zero]
      exact zero_le_one
  · intro m hm
    exact hwzero _ _ (fun k hk hmk => hm (hsub k hk hmk))
  · intro m hm
    obtain ⟨hmL, hmR⟩ := mem_Ioc.mp hm
    exact (hweight c m k₀ hk₀ (mem_Ioc.mpr ⟨hmL, by nlinarith⟩)).trans hck
  · change (∑ m ∈ R, |weight c m| * ArithmeticFunction.vonMangoldt m) ≤ 3*C
    simp only [habs]
    rw [hsum']
    calc
      _ ≤ ∑ k ∈ s, |c k| * C :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmass k hk) (abs_nonneg _)
      _ = (∑ k ∈ s, |c k|) * C := (sum_mul _ _ _).symm
      _ ≤ 3*C := mul_le_mul_of_nonneg_right hsum hC
  · intro i hi
    constructor
    · unfold Theta.A
      rw [hsum']
      simpa only [V, if_pos hi] using hV i (by omega)
    · unfold Theta.M
      simp_rw [mul_assoc]
      rw [hsum']
      simpa only [V, if_neg (show ¬ i+j < j by omega), Nat.add_sub_cancel] using hV (i+j) (by omega)

theorem good_cluster (G : Finset ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hG : G ⊆ range ((2*k)*l)) (hm : (2*k)*l ≤ 2*G.card) :
    ∃ a < l, k ≤ (G.filter (fun j => j / (2*k) = a)).card := by
  have he : G.card = ∑ a ∈ range l, (G.filter (fun j => j / (2*k) = a)).card := by
    refine card_eq_sum_card_fiberwise (f := fun j => j / (2*k)) fun j hj => ?_
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k)).mpr ?_)
    simpa only [Nat.mul_comm l] using mem_range.mp (hG hj)
  by_contra! hn
  have hb : G.card ≤ l * (k-1) := by
    rw [he]
    calc
      _ ≤ ∑ _a ∈ range l, (k-1) := sum_le_sum fun a ha => by
        have h := hn a (mem_range.mp ha)
        omega
      _ = l * (k-1) := by rw [sum_const, card_range, Nat.nsmul_eq_mul]
  have hsmall : l*(k-1) < l*k := Nat.mul_lt_mul_of_pos_left (by omega) hl
  have hbig : l*k ≤ G.card := by
    have hm' : 2*(l*k) ≤ 2*G.card := by
      simpa only [Nat.mul_assoc, Nat.mul_comm k l] using hm
    omega
  exact (not_lt_of_ge hbig) (hb.trans_lt hsmall)

theorem build_sparse_window (B : ℕ → ℕ → ℝ) (hb : ∀ i m, |B i m| ≤ 2 * Real.log (m:ℝ))
    (j R Nmin : ℕ) :
    ∃ N n h : ℕ, Nmin ≤ N ∧ N ≤ n ∧ R ≤ n^2 ∧ n^2 < (n+h)^2 ∧
      ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
        (∀ m, m ∉ Ioc (n^2) ((n+h)^2) → u m = 0) ∧
        (∃ k ≥ max 3 j, n^2 ≤ k^2 ∧ k^2+2*k ≤ (n+h)^2 ∧
          ∀ m ∈ Ioc (k^2) (k^2+2*k), u m = -1) ∧
        (∑ m ∈ Ioc (n^2) ((n+h)^2), |u m| * ArithmeticFunction.vonMangoldt m) ≤
          30 * (Real.log 4 + 4) * N ∧
        ∀ i ≤ j, Theta.A (B i) u (n^2) ((n+h)^2) = 0 ∧
          Theta.M (B i) u (n^2) ((n+h)^2) = 0 ∧
          ∀ x : ℝ, 2 ≤ x → |Theta.T (B i) u (n^2) ((n+h)^2) x| ≤ 1 / x ^ (3/4:ℝ) := by
  classical
  let r := 2*(j+1)
  let k := r + (2*3^r*(r+1)+1)^r + 1
  have hk : 0 < k := by dsimp only [k]; omega
  let h := 2*k
  have hh : 0 < h := by dsimp only [h]; omega
  obtain ⟨P,hP⟩ := Theta.estimate h
  let l := P+R+Nmin+j+3
  have hl : 0 < l := by dsimp only [l]; omega
  let N := h*l
  have hlN : l ≤ N := Nat.le_mul_of_pos_left _ hh
  have hN : 1 ≤ N := hl.trans_le hlN
  let G := (range N).filter (fun z => squareMass (N+z) ≤ 10 * (Real.log 4 + 4) * N)
  have hgood : N ≤ 2*G.card := many_good_square_windows N hN
  obtain ⟨a, ha, hcard⟩ := good_cluster G hk hl (filter_subset _ _) hgood
  let n := N+h*a
  let D := G.filter (fun z => z / h = a)
  let s := D.image (fun z => N+z)
  have hs (q : ℕ) (hq : q ∈ s) : n ≤ q ∧ q < n+h ∧
      squareMass q ≤ 10*(Real.log 4 + 4)*N := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    obtain ⟨hzG,hza⟩ := mem_filter.mp hz
    have hzMod := Nat.mod_lt z hh
    have hzDiv := Nat.div_add_mod z h
    rw [hza] at hzDiv
    refine ⟨?_, ?_, (mem_filter.mp hzG).2⟩ <;> dsimp only [n] <;> omega
  have hcs : k ≤ s.card := by
    rw [card_image_of_injective _ (fun x y he => Nat.add_left_cancel he)]
    exact hcard
  have hNn : N ≤ n := Nat.le_add_right _ _
  have hln := hlN.trans hNn
  have hn0 : 0 < n := hl.trans_le hln
  have hRn : R ≤ n := by dsimp only [l] at hln; omega
  have hRn2 : R ≤ n^2 := hRn.trans (by nlinarith)
  have hwidth : n^2 < (n+h)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hCn : 0 ≤ 10 * (Real.log 4 + 4) * (N:ℝ) := by
    have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    positivity
  obtain ⟨u,hu,hout,⟨w,hws,hw⟩,hM,hzero⟩ :=
    sparse_window_block B (j+1) n h s (fun q hq => mem_Ico.mpr ⟨(hs q hq).1,(hs q hq).2.1⟩)
      (by dsimp only [k,r] at hcs; omega) hCn (fun q hq => (hs q hq).2.2)
  have hwI := hs w hws
  have hn3 : max 3 j ≤ n := by
    dsimp only [l] at hln
    exact max_le (by omega) (by omega)
  refine ⟨N,n,h,by dsimp only [l] at hlN; omega,hNn,hRn2,hwidth,u,hu,hout,?_,?_,?_⟩
  · refine ⟨w,hn3.trans hwI.1,Nat.pow_le_pow_left hwI.1 _,?_,hw⟩
    have hpow := Nat.pow_le_pow_left (Nat.succ_le_of_lt hwI.2.1) 2
    nlinarith
  · linarith only [hM]
  · intro i hi
    obtain ⟨ha,hm⟩ := hzero i (Nat.lt_succ_of_le hi)
    refine ⟨ha,hm,?_⟩
    intro x hx
    have hx0 : 0 < x := by linarith
    rcases le_total x ((n^2:ℕ):ℝ) with h₁ | h₁
    · rw [Theta.emptyT hx0 h₁, abs_zero]
      positivity
    rcases le_total (((n+h)^2:ℕ):ℝ) x with h₂ | h₂
    · rw [Theta.full h₂, hm, ha, zero_mul, sub_zero, abs_zero]
      positivity
    push_cast at h₁ h₂
    exact hP n (by dsimp only [l] at hln; omega) (B i) u (hb i) hu x h₁ h₂

theorem scaled_delta_formula {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (m:ℝ) * delta x m = min ((m:ℝ)/(2*x)) (max 0 (1-(m:ℝ)/(2*x))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, max_eq_right zero_le_one,
      min_eq_left zero_le_one]
  rw [delta_eq_min hx, Theta.H, mul_min_of_nonneg _ _ (Nat.cast_nonneg m),
    mul_max_of_nonneg _ _ (Nat.cast_nonneg m), mul_zero, mul_sub,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm)]
  simp only [div_eq_mul_inv, one_mul]

theorem hinge_step (a t : ℝ) :
    max 0 (t+1-a) - max 0 (t-a) = min 1 (max 0 (t+1-a)) := by
  by_cases h : a ≤ t
  · rw [max_eq_right (show 0 ≤ t-a by linarith),
      max_eq_right (show 0 ≤ t+1-a by linarith),
      min_eq_left (show 1 ≤ t+1-a by linarith)]
    ring
  · rw [max_eq_left (show t-a ≤ 0 by linarith [le_of_not_ge h]),
      sub_zero, min_eq_right (max_le zero_le_one (by linarith [le_of_not_ge h]))]

theorem hinge_second_sum_le (a : ℝ) (N : ℕ) :
    (∑ n ∈ range N, |max 0 ((n:ℝ)-a) - 2*max 0 ((n:ℝ)+1-a) +
      max 0 ((n:ℝ)+2-a)|) ≤ 1 := by
  let f (n : ℕ) := max 0 ((n:ℝ)-a)
  let d (n : ℕ) := min 1 (max 0 ((n:ℝ)+1-a))
  have he (n : ℕ) : f (n+1) - f n = d n := by
    simpa only [f,d,Nat.cast_succ] using hinge_step a (n:ℝ)
  have hm (n : ℕ) : d n ≤ d (n+1) := by
    dsimp only [d]
    rw [Nat.cast_succ]
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hs (n : ℕ) : |f n - 2*f (n+1) + f (n+2)| = d (n+1) - d n := by
    have hh : f n - 2*f (n+1) + f (n+2) = d (n+1) - d n := by
      linarith only [he n, he (n+1)]
    rw [hh, abs_of_nonneg (sub_nonneg.mpr (hm n))]
  have hsum (L : ℕ) : (∑ n ∈ range L, (d (n+1) - d n)) = d L - d 0 := by
    induction L with
    | zero => simp only [range_zero, sum_empty, sub_self]
    | succ L ih => rw [sum_range_succ, ih]; ring
  have hs' (n : ℕ) : |max 0 ((n:ℝ)-a) - 2*max 0 ((n:ℝ)+1-a) +
      max 0 ((n:ℝ)+2-a)| = d (n+1) - d n := by
    simpa only [f,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hs n
  simp only [hs', hsum]
  exact (sub_le_self _ (le_min zero_le_one (le_max_left _ _))).trans (min_le_left _ _)

theorem second_diff_product (s₀ s₁ s₂ v₀ v₁ v₂ : ℝ) :
    s₀*v₀ - 2*(s₁*v₁) + s₂*v₂ =
      s₂*(v₀-2*v₁+v₂) + 2*(s₂-s₁)*(v₁-v₀) + v₀*(s₀-2*s₁+s₂) := by
  ring

end ThetaDyadic

open Finset Real
open BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.SmoothExplicitFormula

namespace ThetaDyadic

def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem primitive_quad_norm (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hn : χ ≠ 1)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖smoothedPsiChar ordQuadKernel y χ‖ ≤ (2 + 71 / log 2) * sqrt y * log (2*q) := by
  have hline : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine :=
    fun Q _ ψ _ s h₀ h₁ hz => hGRH Q ψ s h₀ h₁ hz
  have h₀ : 0 < log 2 := log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hlog := log_nonneg hq
  have hlog' : log (q : ℝ) ≤ log (2*q) := log_le_log (by positivity) (by linarith)
  have h₂ : log 2 ≤ log (2*q) := log_le_log (by norm_num) (by linarith)
  have hs : 1 ≤ sqrt y := by simpa only [sqrt_one] using sqrt_le_sqrt hy
  have hpow : y ^ (-(1/4 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Z,hZ,h⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum χ hp hn hline
    (zero_lt_one.trans_le hy) hε
  have hz := mul_le_mul_of_nonneg_right (quad_zero_sum_bound_primitive χ hp hn hline Z hZ)
    (sqrt_nonneg y)
  have hpar : (if χ (-1) = 1 then (1/2 : ℝ) else 0) ≤ 1/2 := by split_ifs <;> norm_num
  have hrem := mul_le_of_le_one_right (show 0 ≤ log (q:ℝ) + 70 by linarith) hpow
  have ha := mul_le_mul_of_nonneg_right hlog' (sqrt_nonneg y)
  have hb := mul_le_mul_of_nonneg_left hs hlog
  have hc := mul_le_mul (a:=log 2) (b:=log (2*q)) h₂ hs (by positivity) (h₀.le.trans h₂)
  rw [mul_one] at hc
  have he : (71 / log 2) * log 2 = (71 : ℝ) := div_mul_cancel₀ _ h₀.ne'
  have hd := mul_le_mul_of_nonneg_left hc (show 0 ≤ 71 / log 2 by positivity)
  rw [he] at hd
  have hz' := hz.trans (mul_le_mul_of_nonneg_right
    (show 50/193 * log (q:ℝ) - 1/16 ≤ log (q:ℝ) by linarith only [hlog]) (sqrt_nonneg y))
  have hnorm : (2 + 71/log 2)*sqrt y*log (2*(q:ℝ)) =
      2*(log (2*(q:ℝ))*sqrt y) + (71/log 2)*(log (2*(q:ℝ))*sqrt y) := by ring
  rw [hnorm]
  linarith only [h,hz',hpar,hrem,ha,hb,hd]

theorem prime_factor_count_le_log {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) * log 2 ≤ log (q : ℝ) := by
  have h : 2 ^ q.primeFactors.card ≤ q := by
    have hp : (∏ _p ∈ q.primeFactors, 2) ≤ ∏ p ∈ q.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [prod_const] at hp
    exact hp.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  have hh : (2:ℝ)^q.primeFactors.card ≤ q := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rwa [log_pow] at ht

theorem quad_kernel_bounds (u : ℝ) :
    0 ≤ ordQuadKernel u ∧ ordQuadKernel u ≤ 1 := by
  unfold ordQuadKernel
  split_ifs with h
  · exact ⟨mul_nonneg h.1.le (sub_nonneg.mpr h.2), by nlinarith [sq_nonneg (u - 1/2)]⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem primitive_quad_deletion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {Y : ℕ} (hY : 1 ≤ Y) :
    ‖smoothedPsiChar ordQuadKernel (Y:ℝ) χ -
      smoothedPsiChar ordQuadKernel (Y:ℝ) χ.primitiveCharacter‖ ≤
        (q.primeFactors.card : ℝ) * log (Y:ℝ) := by
  let W (m : ℕ) := ArithmeticFunction.vonMangoldt m * ordQuadKernel ((m:ℝ)/Y)
  have hW (m : ℕ) : 0 ≤ W m ∧ W m ≤ ArithmeticFunction.vonMangoldt m :=
    ⟨mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (quad_kernel_bounds _).1,
      mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (quad_kernel_bounds _).2⟩
  unfold smoothedPsiChar
  simp only [Nat.floor_natCast]
  rw [← sum_sub_distrib]
  change ‖∑ m ∈ Icc 1 Y, (((W m : ℝ) : ℂ) * χ m -
    ((W m : ℝ) : ℂ) * χ.primitiveCharacter m)‖ ≤ _
  apply (norm_sum_le _ _).trans
  let S := (Icc 1 Y).filter (fun m => ¬m.Coprime q)
  have hS : S ⊆ (range (Y+1)).filter (fun m => ¬m.Coprime q) := by
    intro m hm
    obtain ⟨hi,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2),hc⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans
    (Conjectures.Goldbach.FiniteFixedNonunitMangoldt q Y NeZero.one_le hY))
  unfold S
  rw [sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases h : m.Coprime q
  · have he : χ.primitiveCharacter (m : ZMod χ.conductor) = χ (m : ZMod q) := by
      exact_mod_cast χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [he,sub_self,norm_zero,if_neg (not_not.mpr h)]
  · have he : χ (m : ZMod q) = 0 := by
      exact_mod_cast (χ.apply_eq_zero_iff (m : ℤ)).mpr (fun hh =>
        h (Nat.isCoprime_iff_coprime.mp hh))
    rw [he,mul_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hW m).1,if_pos h]
    exact (mul_le_of_le_one_right (hW m).1 (χ.primitiveCharacter.norm_le_one _)).trans (hW m).2

theorem character_quad_norm (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) {Y : ℕ} (hY : 1 ≤ Y) :
    ‖smoothedPsiChar ordQuadKernel (Y:ℝ) χ‖ ≤
      (2 + 73 / log 2) * sqrt Y * log (2*q) := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply hn
    rw [← χ.changeLevel_primitiveCharacter, he, DirichletCharacter.changeLevel_one]
  have hy : (1:ℝ) ≤ Y := Nat.one_le_cast.mpr hY
  have hq : (1:ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hf : (1:ℝ) ≤ χ.conductor := Nat.one_le_cast.mpr NeZero.one_le
  have hfq : (χ.conductor:ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
  have hL := log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := log_le_log (show (0:ℝ) < 2*χ.conductor by positivity)
    (show 2*(χ.conductor:ℝ) ≤ 2*q by linarith)
  have hlo : log (q:ℝ) ≤ log (2*q) := log_le_log (by positivity) (by linarith)
  have hlogY := log_le_rpow_div (show (0:ℝ) ≤ Y by positivity) (show (0:ℝ) < 1/2 by norm_num)
  rw [← sqrt_eq_rpow] at hlogY
  have hc := prime_factor_count_le_log (NeZero.pos q)
  have ha := (primitive_quad_norm hGRH _ χ.primitiveCharacter_isPrimitive hp hy).trans
    (mul_le_mul_of_nonneg_left hl (show 0 ≤ (2 + 71 / log 2) * sqrt (Y:ℝ) by positivity))
  calc
    _ ≤ ‖smoothedPsiChar ordQuadKernel (Y:ℝ) χ -
      smoothedPsiChar ordQuadKernel (Y:ℝ) χ.primitiveCharacter‖ +
        ‖smoothedPsiChar ordQuadKernel (Y:ℝ) χ.primitiveCharacter‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by
      have hd := (primitive_quad_deletion χ hY).trans (mul_le_mul_of_nonneg_left
        hlogY (Nat.cast_nonneg _))
      have hcount : (q.primeFactors.card : ℝ) ≤ log (2*q)/log 2 :=
        (le_div_iff₀ hL).mpr (hc.trans hlo)
      have hd' := hd.trans (mul_le_mul_of_nonneg_right hcount
        (show 0 ≤ sqrt (Y:ℝ)/(1/2) by positivity))
      linarith only [ha,hd',show log (2*(q:ℝ))/log 2 * (sqrt (Y:ℝ)/(1/2)) +
        (2 + 71/log 2)*sqrt (Y:ℝ)*log (2*q) = (2 + 73/log 2)*sqrt (Y:ℝ)*log (2*q) by ring]

theorem character_riesz_sum (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) {Y : ℕ} (hY : 1 ≤ Y) :
    ‖∑ m ∈ range Y,
      (((Y:ℝ) - m) * m * ArithmeticFunction.vonMangoldt m : ℝ) * (χ m : ℂ)‖ ≤
        (2 + 73 / log 2) * ((Y:ℝ)^2 * sqrt Y) * log (2*q) := by
  have hy : (0:ℝ) < Y := Nat.cast_pos.mpr hY
  have he : (∑ m ∈ range Y,
      (((Y:ℝ) - m) * m * ArithmeticFunction.vonMangoldt m : ℝ) * (χ m : ℂ)) =
        ((Y:ℝ)^2 : ℂ) * smoothedPsiChar ordQuadKernel (Y:ℝ) χ := by
    have hi : Icc 1 Y = insert Y (Ioc 0 (Y-1)) := by
      ext m
      simp only [mem_Icc,mem_insert,mem_Ioc]
      omega
    have hr : range Y = insert 0 (Ioc 0 (Y-1)) := by
      ext m
      simp only [mem_range,mem_insert,mem_Ioc]
      omega
    unfold smoothedPsiChar
    rw [Nat.floor_natCast,hi,hr,sum_insert (by simp only [mem_Ioc]; omega),
      sum_insert (by simp only [mem_Ioc]; omega)]
    have hy0 : ordQuadKernel ((Y:ℝ)/Y) = 0 := by
      rw [div_self hy.ne',ordQuadKernel]
      norm_num
    simp only [Nat.cast_zero,Nat.cast_sub hY,Nat.cast_one,sub_self,zero_mul,mul_zero,
      Complex.ofReal_zero,zero_add,hy0]
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Ioc.mp hm).1
    have hmY : (m:ℝ) ≤ Y := Nat.cast_le.mpr (by have := (mem_Ioc.mp hm).2; omega)
    rw [ordQuadKernel,if_pos ⟨div_pos hm0 hy,(div_le_one hy).mpr hmY⟩]
    push_cast
    have hyC : (Y:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hyC]
    <;> ring
  rw [he,norm_mul,← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (character_quad_norm hGRH χ hn hY) (sq_nonneg _)).trans ?_
  ring_nf
  exact le_rfl

end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def hinge (a : ℝ) (m : ℕ) : ℝ := max 0 ((m:ℝ)-a)

def secondDiff (v : ℕ → ℝ) (m : ℕ) : ℝ := v m - 2*v (m+1) + v (m+2)

def tent (X m : ℕ) : ℝ := max 0 (1 - |(m:ℝ)/X - 2|)

def scaledDelta (x : ℝ) (m : ℕ) : ℝ := (m:ℝ) * delta x m

def repairWeight (X m : ℕ) : ℝ := ((m:ℝ)/X)^2 * tent X m

theorem tent_bounds (X m : ℕ) : 0 ≤ tent X m ∧ tent X m ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩

theorem tent_eq_hinges {X : ℕ} (hX : 0 < X) (m : ℕ) :
    tent X m = (hinge X m - 2*hinge (2*X) m + hinge (3*X) m) / X := by
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have he (a : ℝ) : (m:ℝ)/X - a = ((m:ℝ)-a*X)/X := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  unfold tent hinge
  rw [he,abs_div,abs_of_pos hp]
  apply (eq_div_iff hp.ne').mpr
  rw [mul_comm, mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub,
    mul_one, mul_div_cancel₀ _ hp.ne']
  rcases le_total (m:ℝ) X with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith),
      max_eq_left (show (m:ℝ)-X ≤ 0 by linarith),
      max_eq_left (show (m:ℝ)-2*X ≤ 0 by linarith),
      max_eq_left (show (m:ℝ)-3*X ≤ 0 by linarith)]
    ring
  rcases le_total (m:ℝ) (2*X) with h' | h'
  · rw [abs_of_nonpos (by linarith),
      max_eq_right (by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-X by linarith),
      max_eq_left (show (m:ℝ)-2*X ≤ 0 by linarith),
      max_eq_left (show (m:ℝ)-3*X ≤ 0 by linarith)]
    ring
  rcases le_total (m:ℝ) (3*X) with h'' | h''
  · rw [abs_of_nonneg (by linarith),
      max_eq_right (by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-X by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-2*X by linarith),
      max_eq_left (show (m:ℝ)-3*X ≤ 0 by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith),
      max_eq_left (by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-X by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-2*X by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-3*X by linarith)]
    ring

theorem tent_eq_zero {X m : ℕ} (hX : 0 < X) (hm : m ≤ X ∨ 3*X ≤ m) :
    tent X m = 0 := by
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hX
  unfold tent
  refine max_eq_left (sub_nonpos.mpr ?_)
  rcases hm with hm | hm
  · have hh : (m:ℝ)/X ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hm)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : 3 ≤ (m:ℝ)/X := (le_div_iff₀ hp).mpr (by exact_mod_cast hm)
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem scaledDelta_eq_hinges {x : ℝ} (hx : 0 < x) (m : ℕ) :
    scaledDelta x m = ((m:ℝ) - 2*hinge x m + hinge (2*x) m) / (2*x) := by
  have hp : 0 < 2*x := by positivity
  rw [scaledDelta,scaled_delta_formula hx]
  apply (eq_div_iff hp.ne').mpr
  rw [mul_comm,mul_min_of_nonneg _ _ hp.le,mul_max_of_nonneg _ _ hp.le,mul_zero,
    mul_div_cancel₀ _ hp.ne',mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
  unfold hinge
  rcases le_total (m:ℝ) x with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_left (show (m:ℝ)-x ≤ 0 by linarith),
      max_eq_left (show (m:ℝ)-2*x ≤ 0 by linarith)]
    ring
  rcases le_total (m:ℝ) (2*x) with h' | h'
  · rw [max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-x by linarith),
      max_eq_left (show (m:ℝ)-2*x ≤ 0 by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_right (Nat.cast_nonneg m),
      max_eq_right (show 0 ≤ (m:ℝ)-x by linarith),
      max_eq_right (show 0 ≤ (m:ℝ)-2*x by linarith)]
    ring

theorem hinge_variation (a : ℝ) (N : ℕ) :
    (∑ m ∈ range N, |secondDiff (hinge a) m|) ≤ 1 := by
  simpa only [secondDiff,hinge,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    using hinge_second_sum_le a N

theorem tent_second_variation {X : ℕ} (hX : 0 < X) (N : ℕ) :
    (∑ m ∈ range N, |secondDiff (tent X) m|) ≤ 4 / X := by
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have he (m : ℕ) : secondDiff (tent X) m =
      (secondDiff (hinge X) m - 2*secondDiff (hinge (2*X)) m +
        secondDiff (hinge (3*X)) m) / X := by
    simp only [secondDiff,tent_eq_hinges hX]
    ring
  calc
    _ ≤ ∑ m ∈ range N, (|secondDiff (hinge X) m| + 2*|secondDiff (hinge (2*X)) m| +
        |secondDiff (hinge (3*X)) m|)/X := by
      refine sum_le_sum fun m _ => ?_
      rw [he,abs_div,abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans_eq ?_) le_rfl)
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum]
      exact div_le_div_of_nonneg_right
        (by linarith only [hinge_variation X N,hinge_variation (2*X) N,
          hinge_variation (3*X) N]) hp.le

theorem scaledDelta_second_variation {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ m ∈ range N, |secondDiff (scaledDelta x) m|) ≤ 3 / (2*x) := by
  have hp : 0 < 2*x := by positivity
  have he (m : ℕ) : secondDiff (scaledDelta x) m =
      (-(2*secondDiff (hinge x) m) + secondDiff (hinge (2*x)) m) / (2*x) := by
    simp only [secondDiff,scaledDelta_eq_hinges hx,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  calc
    _ ≤ ∑ m ∈ range N, (2*|secondDiff (hinge x) m| +
        |secondDiff (hinge (2*x)) m|)/(2*x) := by
      refine sum_le_sum fun m _ => ?_
      rw [he,abs_div,abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib,← mul_sum]
      have h₁ := hinge_variation x N
      have h₂ := hinge_variation (2*x) N
      exact div_le_div_of_nonneg_right (by linarith only [h₁,h₂]) hp.le

theorem scaledDelta_step_bound {x : ℝ} (hx : 0 < x) (m : ℕ) :
    |scaledDelta x (m+1) - scaledDelta x m| ≤ 1 / (2*x) := by
  let a : ℝ := ((m:ℝ)+1)/(2*x)
  let b : ℝ := (m:ℝ)/(2*x)
  have ha : scaledDelta x (m+1) = min a (max 0 (1-a)) := by
    simpa only [scaledDelta,a,Nat.cast_succ] using scaled_delta_formula hx (m+1)
  have hb : scaledDelta x m = min b (max 0 (1-b)) := scaled_delta_formula hx m
  rw [ha,hb]
  refine (abs_min_sub_min_le_max a (max 0 (1-a)) b (max 0 (1-b))).trans (max_le ?_ ?_)
  · dsimp only [a,b]
    rw [add_div,add_sub_cancel_left,abs_of_nonneg (show 0 ≤ 1/(2*x) by positivity)]
  · dsimp only [a,b]
    refine (abs_max_sub_max_le_max (0:ℝ) _ 0 _).trans (max_le (by simp only [sub_self,abs_zero]; positivity) ?_)
    rw [show 1 - ((m:ℝ)+1)/(2*x) - (1 - (m:ℝ)/(2*x)) = -(1/(2*x)) by ring,
      abs_neg,abs_of_nonneg (by positivity)]


theorem tent_step_bound {X : ℕ} (hX : 0 < X) (m : ℕ) :
    |tent X (m+1) - tent X m| ≤ 1 / (X:ℝ) := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp only [sub_self,abs_zero]; positivity) ?_)
  rw [show 1 - |((m+1:ℕ):ℝ)/X-2| - (1 - |(m:ℝ)/X-2|) =
    -(|((m+1:ℕ):ℝ)/X-2| - |(m:ℝ)/X-2|) by ring,abs_neg]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show ((m+1:ℕ):ℝ)/X-2 - ((m:ℝ)/X-2) = 1/X by push_cast; ring,
    abs_of_nonneg (by positivity)]

theorem tent_shifted_variation {X : ℕ} (hX : 0 < X) :
    (∑ m ∈ range (3*X), |tent X (m+2) - tent X (m+1)|) ≤ 2 := by
  let S := Ico (X-1) (3*X-1)
  have hS : S ⊆ range (3*X) := by
    intro m hm
    exact mem_range.mpr (by have := (mem_Ico.mp hm).2; omega)
  rw [← sum_subset hS (fun m _ hm => ?_)]
  · calc
      _ ≤ ∑ _m ∈ S, 1/(X:ℝ) := sum_le_sum fun m _ => by
        simpa only [Nat.add_assoc] using tent_step_bound hX (m+1)
      _ = 2 := by
        have hc : S.card = 2*X := by dsimp only [S]; rw [Nat.card_Ico]; omega
        rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
  · have h : m+2 ≤ X ∨ 3*X ≤ m+1 := by
      simp only [S,mem_Ico,not_and_or,not_le,not_lt] at hm
      omega
    rcases h with h | h
    · rw [tent_eq_zero hX (Or.inl h),tent_eq_zero hX (Or.inl (by omega)),sub_self,abs_zero]
    · rw [tent_eq_zero hX (Or.inr (by omega)),tent_eq_zero hX (Or.inr h),sub_self,abs_zero]

theorem tent_delta_second_variation {X : ℕ} (hX : 0 < X) {x : ℝ} (hx : 0 < x) :
    (∑ m ∈ range (3*X),
      |secondDiff (fun m => tent X m * scaledDelta x m) m|) ≤ 10 / x := by
  let s := tent X
  let v := scaledDelta x
  have hX' : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have h (m : ℕ) (hm : m ∈ range (3*X)) :
      |secondDiff (fun m => s m * v m) m| ≤
      |secondDiff v m| + (2*(1/(2*x)))*|s (m+2)-s (m+1)| +
        (3*(X:ℝ)/(2*x))*|secondDiff s m| := by
    have he : secondDiff (fun m => s m * v m) m =
        s (m+2)*secondDiff v m + 2*(s (m+2)-s (m+1))*(v (m+1)-v m) +
          v m*secondDiff s m := second_diff_product _ _ _ _ _ _
    have ha : |s (m+2)*secondDiff v m| ≤ |secondDiff v m| := by
      rw [abs_mul,abs_of_nonneg (tent_bounds _ _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (tent_bounds _ _).2
    have hb : |2*(s (m+2)-s (m+1))*(v (m+1)-v m)| ≤
        (2*(1/(2*x)))*|s (m+2)-s (m+1)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_left
        (scaledDelta_step_bound hx m) (show 0 ≤ 2*|s (m+2)-s (m+1)| by positivity)
    have hv : |v m| ≤ 3*(X:ℝ)/(2*x) := by
      have hm' : (m:ℝ) ≤ 3*X := by exact_mod_cast (mem_range.mp hm).le
      dsimp only [v]
      rw [scaledDelta,scaled_delta_formula hx,abs_of_nonneg
        (le_min (by positivity) (le_max_left _ _))]
      exact (min_le_left _ _).trans (div_le_div_of_nonneg_right hm' (by positivity))
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ha hb))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)))
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  change (∑ m ∈ range (3*X), |secondDiff (scaledDelta x) m|) +
    (2*(1/(2*x)))*(∑ m ∈ range (3*X), |tent X (m+2)-tent X (m+1)|) +
    (3*(X:ℝ)/(2*x))*(∑ m ∈ range (3*X), |secondDiff (tent X) m|) ≤ _
  apply (add_le_add (add_le_add (scaledDelta_second_variation hx _)
    (mul_le_mul_of_nonneg_left (tent_shifted_variation hX) (by positivity)))
    (mul_le_mul_of_nonneg_left (tent_second_variation hX _) (by positivity))).trans
  have he : 3/(2*x) + (2*(1/(2*x)))*2 + (3*(X:ℝ)/(2*x))*(4/X) = 19/(2*x) := by
    field_simp
    <;> ring
  rw [he]
  apply (div_le_iff₀ (show 0 < 2*x by positivity)).mpr
  rw [show (10/x)*(2*x) = 20 by field_simp; norm_num]
  norm_num

end
end ThetaDyadic

open Finset

namespace ThetaDyadic

theorem repair_base {q d : ℕ} (h : Theta.Valid q d) {b : ℕ} (hb : b.Coprime d) :
    ∃ a : ℕ, a.Coprime (q*q*Theta.crtB q d*d) ∧
      ∀ m : ℕ, Nat.ModEq (q*q*Theta.crtB q d*d) m a →
        Nat.ModEq (q*q) m (q+1) ∧ Nat.ModEq (Theta.crtB q d) m 4 ∧
          Nat.ModEq d m b := by
  obtain ⟨hq,hdiv,hd,he⟩ := h
  obtain ⟨_,_,_,_,hnd⟩ := Theta.crtData hq hdiv hd he
  have hqB : Nat.Coprime q (Theta.crtB q d) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_,hpr,_,hn⟩ := mem_filter.mp hp
    exact (hpr.coprime_iff_not_dvd.mpr hn).symm
  have hdB : Nat.Coprime d (Theta.crtB q d) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_,hpr,hne,_⟩ := mem_filter.mp hp
    exact (Nat.coprime_primes hd hpr).mpr hne.symm
  have hqd := (hd.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨r,hrq,hrB⟩ := Nat.chineseRemainder (hqB.mul_left hqB) (q+1) 4
  obtain ⟨a,har,had⟩ := Nat.chineseRemainder ((hqd.mul_left hqd).mul_left hdB.symm) r b
  have haq := (har.of_dvd (dvd_mul_right _ _)).trans hrq
  have haB := (har.of_dvd (dvd_mul_left _ _)).trans hrB
  refine ⟨a,?_,?_⟩
  · have hqq : Nat.Coprime (q+1) q :=
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    have h4B : Nat.Coprime 4 (Theta.crtB q d) :=
      hqB.of_dvd_left (dvd_trans (by decide : 4 ∣ 18480) hdiv)
    exact ((Theta.crtUnit haq (hqq.mul_right hqq)).mul_right
      (Theta.crtUnit haB h4B)).mul_right (Theta.crtUnit had hb)
  · intro m hm
    have hm' := hm.of_dvd (dvd_mul_right _ d)
    exact ⟨(hm'.of_dvd (dvd_mul_right _ _)).trans haq,
      (hm'.of_dvd (dvd_mul_left _ _)).trans haB,(hm.of_dvd (dvd_mul_left _ _)).trans had⟩

theorem repair_mod_q {q m : ℕ} (hq : 1 < q) (hm : Nat.ModEq (q*q) m (q+1)) :
    Nat.mod m q = 1 := by
  have h := hm.of_dvd (dvd_mul_right q q)
  change Nat.mod m q = Nat.mod (q+1) q at h
  have ha : Nat.mod (q+1) q = Nat.mod (Nat.mod q q + Nat.mod 1 q) q := Nat.add_mod q 1 q
  have hself : Nat.mod q q = 0 := Nat.mod_self q
  have h1 : Nat.mod 1 q = 1 := Nat.mod_eq_of_lt hq
  rw [ha,hself,zero_add,h1,h1] at h
  exact h

theorem repair_earlier_zero {q d q' d' m : ℕ}
    (h : Theta.Valid q d) (h' : Theta.Valid q' d')
    (ho : d' < d ∨ d' = d ∧ q < q')
    (hmq : Nat.ModEq (q*q) m (q+1)) (hmB : Nat.ModEq (Theta.crtB q d) m 4) :
    Theta.beta q' d' m = 0 := by
  obtain ⟨hq,hb,hd,he⟩ := h
  obtain ⟨hq',hb',hd',he'⟩ := h'
  obtain ⟨h1,_,_,_,_⟩ := Theta.crtData hq hb hd he
  obtain ⟨h1',h2',_,h4',h5'⟩ := Theta.crtData hq' hb' hd' he'
  have hmq' := repair_mod_q (by omega) hmq
  apply Theta.beta_zero
  intro hm'
  have hm1 : Nat.ModEq q m 1 := by
    change Nat.mod m q = Nat.mod 1 q
    exact hmq'.trans (show Nat.mod 1 q = 1 from Nat.mod_eq_of_lt (by omega)).symm
  rcases ho with hlt|⟨rfl,hlt⟩
  · by_cases hdq : d' ∣ q
    · have hm := hm1.of_dvd hdq
      exact ⟨fun t => hd'.not_dvd_one ((hm.dvd_iff (dvd_refl _)).mp t),
        1,mem_range.mpr (by omega),by rw [one_pow];exact hm.symm⟩
    · have hm := hmB.of_dvd (Theta.crtB_dvd hd' (by omega) (by omega) hdq)
      have hh : ¬ d' ∣ 4 := by
        intro t
        have := hd'.dvd_of_dvd_pow (n:=2) (m:=2) t
        have := Nat.le_of_dvd (by decide : 0 < 2) this
        omega
      exact ⟨fun t => hh ((hm.dvd_iff (dvd_refl _)).mp t),
        2,mem_range.mpr (by omega),hm.symm⟩
  · exfalso
    let t := m / q
    have heq : m = q*t+1 := by
      have h := Nat.mod_add_div m q
      change Nat.mod m q + q*(m/q) = m at h
      rw [hmq'] at h
      dsimp only [t]
      omega
    have ht1 : Nat.ModEq q t 1 := by
      apply Nat.ModEq.mul_left_cancel' hq.ne'
      rw [mul_one]
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=q*q) 1)
      rw [← heq]
      exact hmq
    have hcop : Nat.Coprime q' t := by
      apply Nat.coprime_of_dvd
      intro p hp hpp hpt
      by_cases hpq : p ∣ q
      · exact hp.not_dvd_one ((ht1.dvd_iff hpq).mp hpt)
      have hpne : p ≠ d' := fun h => h5' (h ▸ hpp)
      have hpb := Theta.crtB_dvd hp hpne ((Nat.le_of_dvd hq' hpp).trans h4') hpq
      have hpm : Nat.ModEq p m 1 := by
        rw [heq]
        simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_right hpt q)).add_right 1
      have h4p : Nat.ModEq p 1 4 := hpm.symm.trans (hmB.of_dvd hpb)
      have hp3 : p ∣ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 4)).mp h4p
      exact hpq (dvd_trans hp3 (dvd_trans (by decide : 3 ∣ 18480) hb))
    have hmod : Nat.ModEq q' m 1 := by
      change Nat.mod m q' = Nat.mod 1 q'
      exact hm'.trans (show Nat.mod 1 q' = 1 from Nat.mod_eq_of_lt (by omega)).symm
    have hdiv := (Nat.modEq_iff_dvd' (show 1 ≤ m by omega)).mp hmod.symm
    rw [heq,Nat.add_sub_cancel] at hdiv
    exact hlt.not_ge (Nat.le_of_dvd hq (hcop.dvd_of_dvd_mul_right hdiv))

structure RepairClasses (B : ℕ → ℕ → ℝ) (j : ℕ) where
  M : ℕ
  pos : 0 < M
  minus : ℕ
  plus : ℕ
  unitMinus : minus.Coprime M
  unitPlus : plus.Coprime M
  notSame : ¬ Nat.ModEq M minus plus
  base : ∀ m, Nat.ModEq M m minus ∨ Nat.ModEq M m plus → Nat.mod m 18480 = 1
  earlier : ∀ i < j, ∀ m, Nat.ModEq M m minus ∨ Nat.ModEq M m plus → B i m = 0
  negative : ∀ m, Nat.ModEq M m minus → B j m = 2*ArithmeticFunction.vonMangoldt m
  positive : ∀ m, Nat.ModEq M m plus → B j m = 0

theorem two_repair_classes {B : ℕ → ℕ → ℝ} {j q d : ℕ}
    (h : Theta.Valid q d) (hj : B j = Theta.beta q d)
    (hearlier : ∀ i < j, (∀ m, B i m = 0) ∨ ∃ q' d',
      Theta.Valid q' d' ∧ B i = Theta.beta q' d' ∧ (d' < d ∨ d' = d ∧ q < q')) :
    Nonempty (RepairClasses B j) := by
  obtain ⟨hq,hb,hd,he⟩ := h
  obtain ⟨hbig,hd3,hd4,_,_⟩ := Theta.crtData hq hb hd he
  have hB : 0 < Theta.crtB q d := Finset.prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hdM : d ∣ q*q*Theta.crtB q d*d := dvd_mul_left _ _
  have hc : (d-1).Coprime d :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  obtain ⟨a,ha,hn⟩ := repair_base ⟨hq,hb,hd,he⟩ hc
  obtain ⟨b,hb',hp⟩ := repair_base ⟨hq,hb,hd,he⟩ (Nat.coprime_one_left d)
  have hcommon (m : ℕ) (hm : Nat.ModEq (q*q*Theta.crtB q d*d) m a ∨
      Nat.ModEq (q*q*Theta.crtB q d*d) m b) :
      Nat.ModEq (q*q) m (q+1) ∧ Nat.ModEq (Theta.crtB q d) m 4 := by
    rcases hm with hm | hm
    · exact ⟨(hn m hm).1,(hn m hm).2.1⟩
    · exact ⟨(hp m hm).1,(hp m hm).2.1⟩
  refine ⟨⟨_,by positivity,a,b,ha,hb',?_,?_,?_,?_,?_⟩⟩
  · intro hab
    have hx := ((hn a (Nat.ModEq.refl a)).2.2.symm.trans (hab.of_dvd hdM)).trans
      (hp b (Nat.ModEq.refl b)).2.2
    change Nat.mod (d-1) d = Nat.mod 1 d at hx
    have ha : Nat.mod (d-1) d = d-1 := Nat.mod_eq_of_lt (by omega)
    have hb : Nat.mod 1 d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [ha,hb] at hx
    omega
  · intro m hm
    have h1 := repair_mod_q (by omega) (hcommon m hm).1
    have h2 : Nat.ModEq q m 1 := by
      change Nat.mod m q = Nat.mod 1 q
      exact h1.trans (show Nat.mod 1 q = 1 from Nat.mod_eq_of_lt (by omega)).symm
    have hx := h2.of_dvd hb
    change Nat.mod m 18480 = Nat.mod 1 18480 at hx
    exact hx
  · intro i hi m hm
    rcases hearlier i hi with hz | ⟨q',d',hv,he',ho⟩
    · exact hz m
    · rw [he']
      exact repair_earlier_zero ⟨hq,hb,hd,he⟩ hv ho (hcommon m hm).1 (hcommon m hm).2
  · intro m hm
    have hh := hn m hm
    obtain ⟨hnd,hnr⟩ := Theta.crtNonres hd hd4 hh.2.2
    have hq₁ := repair_mod_q (by omega) hh.1
    rw [hj]
    change (if Nat.mod m q = 1 then ArithmeticFunction.vonMangoldt m *
      (if d ∣ m then 1 else if ∃ j ∈ range d, Nat.mod (j^2) d = Nat.mod m d then 0 else 2) else 0) = _
    rw [if_pos hq₁,if_neg hnd]
    split_ifs with hs
    · exact False.elim (hnr hs)
    · ring
  · intro m hm
    have hmd := (hp m hm).2.2
    rw [hj]
    apply Theta.beta_zero
    intro _
    exact ⟨fun hv => hd.not_dvd_one ((hmd.dvd_iff (dvd_refl _)).mp hv),
      1,mem_range.mpr (by omega),by rw [one_pow]; exact hmd.symm⟩

end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def residueIndicator (M a m : ℕ) : ℝ := if Nat.ModEq M m a then 1 else 0

def signedClasses (M a b m : ℕ) : ℝ := residueIndicator M a m - residueIndicator M b m

theorem signed_classes_bound (M a b m : ℕ) : |signedClasses M a b m| ≤ 1 := by
  unfold signedClasses residueIndicator
  split_ifs <;> norm_num

def quadraticCharacter (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)

theorem beta_quadratic {d m : ℕ} [Fact d.Prime] (hm : Nat.mod m 18480 = 1) :
    (Theta.beta 18480 d m : ℂ) =
      (ArithmeticFunction.vonMangoldt m : ℂ) * (1 - quadraticCharacter d m) := by
  classical
  have square_iff : (∃ j ∈ range d, Nat.mod (j^2) d = Nat.mod m d) ↔ IsSquare (m:ZMod d) := by
    constructor
    · rintro ⟨j,_,hj⟩
      refine ⟨(j:ZMod d),?_⟩
      have he := ((ZMod.natCast_eq_natCast_iff (j^2) m d).mpr hj).symm
      rw [Nat.cast_pow,pow_two] at he
      exact he
    · rintro ⟨z,hz⟩
      refine ⟨z.val,mem_range.mpr (ZMod.val_lt z),?_⟩
      apply (ZMod.natCast_eq_natCast_iff (z.val^2) m d).mp
      rw [Nat.cast_pow,ZMod.natCast_zmod_val,pow_two,← hz]
  have hcast : quadraticCharacter d (m:ZMod d) = (legendreSym d (m:ℤ):ℂ) := by
    simp only [quadraticCharacter,MulChar.ringHomComp_apply,legendreSym,Int.cast_natCast]
    rfl
  change ((if Nat.mod m 18480 = 1 then ArithmeticFunction.vonMangoldt m *
    (if d ∣ m then 1 else if ∃ j ∈ range d, Nat.mod (j^2) d = Nat.mod m d then 0 else 2)
    else 0 : ℝ) : ℂ) = _
  rw [if_pos hm,hcast]
  by_cases hz : d ∣ m
  · have he : legendreSym d (m:ℤ) = 0 := by
      apply (legendreSym.eq_zero_iff d _).mpr
      simpa only [Int.cast_natCast] using (ZMod.natCast_eq_zero_iff m d).mpr hz
    simp only [if_pos hz,he,Int.cast_zero,sub_zero,mul_one]
  rw [if_neg hz]
  have hne : ((m:ℤ):ZMod d) ≠ 0 := by
    simpa only [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff] using hz
  by_cases hs : IsSquare (m:ZMod d)
  · have he := (legendreSym.eq_one_iff d hne).mpr (by simpa only [Int.cast_natCast] using hs)
    simp only [if_pos (square_iff.mpr hs),he,Int.cast_one,sub_self,mul_zero,Complex.ofReal_zero]
  · have he := (legendreSym.eq_neg_one_iff' (p:=d) (a:=m)).mpr hs
    simp only [if_neg (fun h => hs (square_iff.mp h)),he,Int.cast_neg,Int.cast_one,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring

theorem character_lift_nat {M P m : ℕ} [NeZero P]
    (h : M ∣ P) (χ : DirichletCharacter ℂ M) (hm : m.Coprime P) :
    DirichletCharacter.changeLevel h χ (m:ZMod P) = χ (m:ZMod M) := by
  simpa only [Int.cast_natCast] using χ.changeLevel_eq_cast_of_dvd' h
    (Nat.isCoprime_iff_coprime.mpr hm)

theorem character_zero_nat {M m : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (h : ¬m.Coprime M) : χ (m:ZMod M) = 0 := by
  simpa only [Int.cast_natCast] using (χ.apply_eq_zero_iff (m:ℤ)).mpr
    (fun hc => h (Nat.isCoprime_iff_coprime.mp hc))

def classCoeff {M : ℕ} (a b : ℕ) (χ : DirichletCharacter ℂ M) : ℂ :=
  (χ ((a:ZMod M)⁻¹) - χ ((b:ZMod M)⁻¹)) / (M.totient:ℂ)

theorem class_coeff_one {M : ℕ} [NeZero M] {a b : ℕ} (ha : a.Coprime M) (hb : b.Coprime M) :
    classCoeff a b (1 : DirichletCharacter ℂ M) = 0 := by
  have ha' := (ZMod.isUnit_iff_coprime a M).mpr ha
  have hb' := (ZMod.isUnit_iff_coprime b M).mpr hb
  have hai : IsUnit ((a:ZMod M)⁻¹) := by
    simpa only [Int.cast_natCast] using ZMod.isUnit_inv (n:=(a:ℤ)) (by simpa only [Int.cast_natCast] using ha')
  have hbi : IsUnit ((b:ZMod M)⁻¹) := by
    simpa only [Int.cast_natCast] using ZMod.isUnit_inv (n:=(b:ℤ)) (by simpa only [Int.cast_natCast] using hb')
  simp only [classCoeff,MulChar.one_apply hai,MulChar.one_apply hbi,sub_self,zero_div]

theorem class_coeff_norm {M : ℕ} [NeZero M] (a b : ℕ) :
    (∑ χ : DirichletCharacter ℂ M, ‖classCoeff a b χ‖) ≤ 2 := by
  have hφ : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ M, (2:ℝ)/(M.totient:ℝ) := by
      apply sum_le_sum
      intro χ _
      rw [classCoeff,norm_div,← Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hφ]
      apply div_le_div_of_nonneg_right _ hφ.le
      exact (norm_sub_le _ _).trans (by
        have h₁ := χ.norm_le_one ((a:ZMod M)⁻¹)
        have h₂ := χ.norm_le_one ((b:ZMod M)⁻¹)
        linarith only [h₁,h₂])
    _ = 2 := by
      rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      field_simp

theorem classes_fourier {M : ℕ} [NeZero M] {a b : ℕ} (ha : a.Coprime M) (hb : b.Coprime M) (m : ℕ) :
    (signedClasses M a b m : ℂ) = ∑ χ : DirichletCharacter ℂ M, classCoeff a b χ * χ m := by
  have hφ : (M.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have h (c : ℕ) (hc : c.Coprime M) :
      (∑ χ : DirichletCharacter ℂ M, χ ((c:ZMod M)⁻¹) * χ m) / (M.totient:ℂ) =
        (residueIndicator M c m : ℂ) := by
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime c M).mpr hc)]
    by_cases he : Nat.ModEq M m c
    · have hcast := (ZMod.natCast_eq_natCast_iff m c M).mpr he
      simp only [hcast,if_true,div_self hφ,residueIndicator,if_pos he,Complex.ofReal_one]
    · have hcast : (c:ZMod M) ≠ (m:ZMod M) :=
        fun h => he ((ZMod.natCast_eq_natCast_iff m c M).mp h.symm)
      simp only [if_neg hcast,zero_div,residueIndicator,if_neg he,Complex.ofReal_zero]
  unfold signedClasses classCoeff
  push_cast
  simp_rw [div_mul_eq_mul_div,sub_mul]
  rw [← sum_div,sum_sub_distrib,sub_div,h a ha,h b hb]

theorem signed_classes_zero_of_nonunit {M a b m : ℕ}
    (ha : a.Coprime M) (hb : b.Coprime M) (hm : ¬m.Coprime M) :
    signedClasses M a b m = 0 := by
  simp only [signedClasses,residueIndicator,
    if_neg (fun h => hm (Theta.crtUnit h ha)),
    if_neg (fun h => hm (Theta.crtUnit h hb)),sub_self]

theorem quadratic_at_minus_one {d : ℕ} [Fact d.Prime] (hd4 : Nat.mod d 4 = 3) :
    quadraticCharacter d (-1) = -1 := by
  have hs : ¬ IsSquare (-1 : ZMod d) := by
    rintro ⟨j,hj⟩
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by rw [pow_two,← hj]) hd4
  have h := (legendreSym.eq_neg_one_iff (p:=d) (a := -1)).mpr (by
    simpa only [Int.cast_neg,Int.cast_one] using hs)
  change (((quadraticChar (ZMod d)) (-1) : ℤ):ℂ) = -1
  simpa only [legendreSym,Int.cast_neg,Int.cast_one] using congrArg (fun z : ℤ => (z:ℂ)) h

theorem lifted_twist_nonprincipal {M d : ℕ} [NeZero M] [Fact d.Prime]
    (hc : M.Coprime d) (hd4 : Nat.mod d 4 = 3) (χ : DirichletCharacter ℂ M) :
    DirichletCharacter.changeLevel (dvd_mul_right M d) χ *
      DirichletCharacter.changeLevel (dvd_mul_left d M) (quadraticCharacter d) ≠ 1 := by
  have hd := (Fact.out : d.Prime)
  letI : NeZero (M*d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.ne_zero⟩
  obtain ⟨m,hm,hm'⟩ := Nat.chineseRemainder hc 1 (d-1)
  have hcop := (Theta.crtUnit hm (Nat.coprime_one_left M)).mul_right
    (Theta.crtUnit hm' ((Nat.coprime_self_sub_left hd.one_le).mpr (Nat.coprime_one_left d)))
  have hz : (m:ZMod d) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff m (d-1) d).mpr hm'
    rwa [Nat.cast_sub hd.one_le,ZMod.natCast_self,Nat.cast_one,zero_sub] at he
  have hz' : (m:ZMod M) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 M).mpr hm
  intro h
  have he := congrArg (fun f : DirichletCharacter ℂ (M*d) => f (m:ZMod (M*d))) h
  rw [MulChar.mul_apply,character_lift_nat _ _ hcop,character_lift_nat _ _ hcop,hz',hz,map_one,
    quadratic_at_minus_one hd4,one_mul,MulChar.one_apply ((ZMod.isUnit_iff_coprime m _).mpr hcop)] at he
  norm_num at he

theorem twisted_classes_fourier {M d : ℕ} [NeZero M] [Fact d.Prime] {a b : ℕ}
    (ha : a.Coprime M) (hb : b.Coprime M) (m : ℕ) :
    (signedClasses M a b m : ℂ) * quadraticCharacter d m =
      ∑ χ : DirichletCharacter ℂ M, classCoeff a b χ *
        (DirichletCharacter.changeLevel (dvd_mul_right M d) χ *
          DirichletCharacter.changeLevel (dvd_mul_left d M) (quadraticCharacter d)) (m:ZMod (M*d)) := by
  have hd := (Fact.out : d.Prime)
  letI : NeZero d := ⟨hd.ne_zero⟩
  letI : NeZero (M*d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.ne_zero⟩
  by_cases hm : m.Coprime (M*d)
  · rw [classes_fourier ha hb,sum_mul]
    exact sum_congr rfl fun χ _ => by
      rw [MulChar.mul_apply,character_lift_nat _ _ hm,character_lift_nat _ _ hm,mul_assoc]
  have he : (signedClasses M a b m : ℂ) * quadraticCharacter d m = 0 := by
    by_cases hM : m.Coprime M
    · rw [character_zero_nat _ (fun hh => hm (hM.mul_right hh)),mul_zero]
    · rw [signed_classes_zero_of_nonunit ha hb hM,Complex.ofReal_zero,zero_mul]
  rw [he]
  exact (sum_eq_zero fun χ _ => by rw [character_zero_nat _ hm,mul_zero]).symm

end
end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def Middle (d : ℕ) (x : ℝ) : Prop :=
  d.Prime ∧ Nat.mod d 18480 = 9239 ∧ 2 ≤ x ∧
    x^(1/8:ℝ) < (d:ℝ) ∧ (d:ℝ) < x^(3/8:ℝ)*sqrt (log (2*x))

def D (b u : ℕ → ℝ) (L R : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Ioc L R, u m * b m * delta x m

def CanRepairEnhanced (B : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ j L : ℕ, ∀ u : ℕ → ℝ, ∃ R : ℕ, L < R ∧ ∃ z : ℕ → ℝ,
    (∀ m, |z m| ≤ 1) ∧ (∀ m, m ∉ Ioc L R → z m = 0) ∧
    (∀ i < j, ∀ m, z m * B i m = 0) ∧ Theta.M (B j) z L R = -Theta.M (B j) u 0 L ∧
    ∀ d x, Middle d x →
      |D (Theta.beta 18480 d) z L R x| ≤ C * (1/2:ℝ)^j / sqrt x

def windowCost (N : ℕ) (x : ℝ) : ℝ :=
  if (N:ℝ) ≤ sqrt (2*x) then (N:ℝ) else 0

def windowConstant : ℝ := 60*(log 4+4)

theorem window_constant_pos : 0 < windowConstant := by
  unfold windowConstant
  nlinarith [log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

theorem window_delta_bound {N P S : ℕ} {v : ℕ → ℝ} (hP : N^2 ≤ P)
    (hmass : (∑ m ∈ Ioc P S, |v m| * ArithmeticFunction.vonMangoldt m) ≤
      30*(log 4+4)*N) (d : ℕ) {x : ℝ} (hx : 0 < x) :
    |D (Theta.beta 18480 d) v P S x| ≤ windowConstant * windowCost N x / (2*x) := by
  by_cases h : (N:ℝ) ≤ sqrt (2*x)
  · unfold D windowCost
    rw [if_pos h]
    apply delta_sum_bound _ _ hx
    calc
      _ ≤ ∑ m ∈ Ioc P S, 2*(|v m| * ArithmeticFunction.vonMangoldt m) := by
        refine sum_le_sum fun m _ => ?_
        rw [abs_mul,← mul_assoc,mul_comm 2 |v m|,mul_assoc]
        exact mul_le_mul_of_nonneg_left (beta_abs_le_mangoldt 18480 d m) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        unfold windowConstant
        linarith only [hmass]
  · unfold D windowCost
    rw [if_neg h,mul_zero,zero_div]
    have he : 2*x ≤ (P:ℝ) := by
      have hs := sq_sqrt (show 0 ≤ 2*x by positivity)
      have hh := lt_of_not_ge h
      have hp : (N:ℝ)^2 ≤ P := by exact_mod_cast hP
      nlinarith only [hs,hp,mul_nonneg (sub_nonneg.mpr hh.le)
        (show 0 ≤ (N:ℝ)+sqrt (2*x) by positivity)]
    rw [sum_eq_zero fun m hm => by
      rw [delta_of_ge hx (he.trans (Nat.cast_le.mpr (mem_Ioc.mp hm).1.le)),mul_zero],abs_zero]

structure EnhancedStage (B : ℕ → ℕ → ℝ) (j : ℕ) extends Theta.Stage B j where
  lower : ℕ

structure EnhancedExt {B : ℕ → ℕ → ℝ} (C : ℝ) (j : ℕ)
    (p : EnhancedStage B j) (q : EnhancedStage B (j+1)) : Prop where
  ext : Theta.Ext B j p.l q.l p.u q.u
  growth : 2*p.lower ≤ q.lower
  increment : ∀ d x, Middle d x →
    |D (Theta.beta 18480 d) q.u p.l q.l x| ≤
      C*(1/2:ℝ)^j/sqrt x + windowConstant*windowCost q.lower x/(2*x)

theorem enhanced_extend {B : ℕ → ℕ → ℝ} {C : ℝ} (hrep : CanRepairEnhanced B C)
    (hb : ∀ i m, |B i m| ≤ 2*log (m:ℝ)) (j : ℕ) (p : EnhancedStage B j) :
    ∃ q : EnhancedStage B (j+1), EnhancedExt C j p q := by
  obtain ⟨R,hl,z,hz,hout,hzero,hnew,hDz⟩ :=
    hrep j p.l p.u
  obtain ⟨N,n,h,hNl,hNn,hp,hs,w,hw,_,⟨k,hk,hpk,hks,hkw⟩,hmass,hblk⟩ :=
    build_sparse_window B hb j R (2*p.lower)
  let P := n^2
  let S := (n+h)^2
  let v := fun m => if m ≤ p.l then p.u m else if m ≤ P then z m else w m
  have hv (m : ℕ) : |v m| ≤ 1 := by
    unfold v
    split
    · exact p.bound m
    split <;> [exact hz m; exact hw m]
  have hpre (m : ℕ) (hm : m ≤ p.l) : v m = p.u m := if_pos hm
  have hpost (m : ℕ) (hm : P < m) : v m = w m := by
    simp only [v,if_neg (not_le_of_gt ((hl.le.trans hp).trans_lt hm)),if_neg (not_le_of_gt hm)]
  have hjoin (b f : ℕ → ℝ) :
      (∑ m ∈ Ioc p.l S, v m * b m * f m) =
        (∑ m ∈ Ioc p.l R, z m * b m * f m) + ∑ m ∈ Ioc P S, w m * b m * f m := by
    rw [Theta.pieces _ (hl.le.trans hp) hs.le, Theta.pieces _ hl.le hp]
    have hg : ∑ m ∈ Ioc R P, v m * b m * f m = 0 := by
      apply sum_eq_zero
      intro m hm
      obtain ⟨a,c⟩ := mem_Ioc.mp hm
      have he := hout m (fun hm' => a.not_ge (mem_Ioc.mp hm').2)
      simp only [v,if_neg (not_le_of_gt (hl.trans a)),if_pos c,he,zero_mul]
    rw [hg,add_zero]
    congr 1
    · apply sum_congr rfl
      intro m hm
      obtain ⟨a,c⟩ := mem_Ioc.mp hm
      have hc : m ≤ P := c.trans hp
      simp only [v,if_neg a.not_ge,if_pos hc]
    · exact sum_congr rfl fun m hm => by rw [hpost m (mem_Ioc.mp hm).1]
  have hkeep (i : ℕ) (hi : i < j) (f : ℕ → ℝ) :
      (∑ m ∈ Ioc p.l S, v m * B i m * f m) = ∑ m ∈ Ioc P S, w m * B i m * f m := by
    rw [hjoin]
    simp only [hzero i hi,zero_mul,sum_const_zero,zero_add]
  have hMz (i : ℕ) (hi : i < j) : Theta.M (B i) z p.l R = 0 :=
    sum_eq_zero fun m _ => by rw [hzero i hi,zero_mul]
  have hM (i : ℕ) (hi : i ≤ j) : Theta.M (B i) v 0 S = 0 := by
    unfold Theta.M
    rw [Theta.pieces _ (Nat.zero_le p.l) (hl.le.trans (hp.trans hs.le)),hjoin]
    have h0 : Theta.M (B i) v 0 p.l = Theta.M (B i) p.u 0 p.l :=
      sum_congr rfl fun m hm => by rw [hpre m (mem_Ioc.mp hm).2]
    change Theta.M (B i) v 0 p.l + (Theta.M (B i) z p.l R + Theta.M (B i) w P S) = 0
    rw [h0,(hblk i hi).2.1,add_zero]
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hnew,add_neg_cancel]
    · rw [p.zero i hlt,hMz i hlt,add_zero]
  refine ⟨⟨⟨S,v,hv,fun i hi => hM i (by omega)⟩,N⟩,
    ⟨⟨hl.trans_le (hp.trans hs.le),hv,hpre,⟨k,hk,hks,?_⟩,hM,?_⟩,hNl,?_⟩⟩
  · intro m hm
    exact (hpost m (hpk.trans_lt (mem_Ioc.mp hm).1)).trans (hkw m hm)
  · intro i hi
    constructor
    · have hA : Theta.A (B i) v p.l S = Theta.A (B i) w P S := by
        simpa only [Theta.A,mul_one] using hkeep i hi (fun _ => 1)
      unfold Theta.A
      rw [Theta.pieces _ (Nat.zero_le p.l) (hl.le.trans (hp.trans hs.le))]
      change Theta.A (B i) v 0 p.l + Theta.A (B i) v p.l S = Theta.A (B i) p.u 0 p.l
      rw [hA,(hblk i hi.le).1,add_zero]
      exact sum_congr rfl fun m hm => by rw [hpre m (mem_Ioc.mp hm).2]
    · intro x hx
      unfold Theta.T
      rw [hkeep i hi (Theta.H x)]
      exact (hblk i hi.le).2.2 x hx
  · intro d x hx
    unfold D
    rw [hjoin]
    exact (abs_add_le _ _).trans (add_le_add (hDz d x hx)
      (window_delta_bound (Nat.pow_le_pow_left hNn 2) hmass d (by have := hx.2.2.1; linarith)))

theorem enhanced_chain {B : ℕ → ℕ → ℝ} {C : ℝ} (hrep : CanRepairEnhanced B C)
    (hb : ∀ i m, |B i m| ≤ 2*log (m:ℝ)) :
    ∃ s : (j : ℕ) → EnhancedStage B j,
      (s 0).l = 0 ∧ ∀ j, EnhancedExt C j (s j) (s (j+1)) := by
  let start : EnhancedStage B 0 := ⟨⟨0,fun _ => 0,
    fun _ => by rw [abs_zero]; exact zero_le_one,fun i hi => (Nat.not_lt_zero i hi).elim⟩,0⟩
  let f (j : ℕ) (p : EnhancedStage B j) := Classical.choose (enhanced_extend hrep hb j p)
  let s : (j : ℕ) → EnhancedStage B j := Nat.rec (motive:=EnhancedStage B) start f
  exact ⟨s,rfl,fun j => Classical.choose_spec (enhanced_extend hrep hb j (s j))⟩

theorem truncated_doubling_sum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hg : ∀ k, 2*a k ≤ a (k+1)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∑ k ∈ range n, if a k ≤ t then a k else 0) ≤ 2*t := by
  have hsum (n : ℕ) : (∑ k ∈ range n, a k) ≤ a n := by
    induction n with
    | zero => simpa only [range_zero,sum_empty] using ha 0
    | succ n ih => rw [sum_range_succ]; linarith only [ih,hg n]
  induction n with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ n ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have hle : (∑ k ∈ range n, if a k ≤ t then a k else 0) ≤ a n :=
        (sum_le_sum fun k _ => by split_ifs <;> [exact le_rfl; exact ha k]).trans (hsum n)
      linarith only [hle,h]
    · rwa [add_zero]

theorem half_geometric_bound (n : ℕ) : (∑ j ∈ range n, (1/2:ℝ)^j) ≤ 2 := by
  have h (k : ℕ) : (∑ j ∈ range k, (1/2:ℝ)^j) = 2 - 2*(1/2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem limit_delta_split (b u : ℕ → ℝ) {R : ℕ} {x : ℝ} (hx : 0 < x)
    (hR : ⌊2*x⌋₊ ≤ R) :
    Theta.T b u 0 ⌊2*x⌋₊ (2*x) - Theta.T b u 0 ⌊x⌋₊ x = D b u 0 R x := by
  have e (y : ℝ) (hy : 0 < y) (h : ⌊y⌋₊ ≤ R) :
      Theta.T b u 0 ⌊y⌋₊ y = Theta.T b u 0 R y := by
    unfold Theta.T
    refine sum_subset (fun m hm => mem_Ioc.mpr
      ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans h⟩) ?_
    intro m hm hnm
    have hh : ⌊y⌋₊ < m := by
      by_contra! hh
      exact hnm (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,hh⟩)
    have hcast : y ≤ (m:ℝ) := (Nat.lt_floor_add_one y).le.trans
      (by exact_mod_cast hh)
    rw [Theta.H,max_eq_left (sub_nonpos.mpr (inv_anti₀ hy hcast)),mul_zero]
  rw [e _ (by positivity) hR,e _ hx ((Nat.floor_mono (by linarith)).trans hR)]
  unfold D Theta.T
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by rw [delta,mul_sub]

theorem enhanced_realize {B : ℕ → ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrep : CanRepairEnhanced B C) (hb : ∀ i m, |B i m| ≤ 2*log (m:ℝ)) :
    ∃ u : ℕ → ℝ, (∀ m, |u m| ≤ 1) ∧
      (∀ N : ℕ, ∃ n ≥ max 3 N, ∀ m ∈ Ioc (n^2) (n^2+2*n), u m = -1) ∧
      (∀ i, ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 2 ≤ x →
        |Theta.T (B i) u 0 ⌊x⌋₊ x| ≤ A / x^(3/4:ℝ)) ∧
      ∀ d x, Middle d x →
        |Theta.T (Theta.beta 18480 d) u 0 ⌊2*x⌋₊ (2*x) -
          Theta.T (Theta.beta 18480 d) u 0 ⌊x⌋₊ x| ≤
            (2*C+2*windowConstant)/sqrt x := by
  obtain ⟨s,hstart,h⟩ := enhanced_chain hrep hb
  have mono : StrictMono (fun j => (s j).l) := strictMono_nat_of_lt_succ (fun j => (h j).ext.1)
  have big (j : ℕ) : j ≤ (s j).l := mono.id_le j
  have agree (j k : ℕ) (hjk : j ≤ k) (m : ℕ) (hm : m ≤ (s j).l) :
      (s k).u m = (s j).u m := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ((h k).ext.2.2.1 m (hm.trans (mono.monotone hk))).trans ih
  let u : ℕ → ℝ := fun m => (s m).u m
  have stab (j m : ℕ) (hm : m ≤ (s j).l) : u m = (s j).u m := by
    rcases le_total j m with hj | hj
    · exact agree j m hj m hm
    · exact (agree m j hj m (big m)).symm
  refine ⟨u,fun m => (s m).bound m,?_,?_,?_⟩
  · intro N
    obtain ⟨n,hn,hr,hw⟩ := (h N).ext.2.2.2.1
    exact ⟨n,hn,fun m hm => (stab (N+1) m ((mem_Ioc.mp hm).2.trans hr)).trans (hw m hm)⟩
  · intro i
    have eqA (j : ℕ) : Theta.A (B i) u 0 (s j).l = Theta.A (B i) (s j).u 0 (s j).l :=
      sum_congr rfl fun m hm => by rw [stab j m (mem_Ioc.mp hm).2]
    have fixed (j : ℕ) (hj : i+1 ≤ j) :
        Theta.A (B i) u 0 (s j).l = Theta.A (B i) u 0 (s (i+1)).l := by
      induction j,hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        rw [eqA (j+1), ((h j).ext.2.2.2.2.2 i hj).1,← eqA j]
        exact ih
    obtain ⟨A,hA,hh⟩ := Theta.uniform (B i) u (s (i+1)).l (fun m => (s m).bound m)
    refine ⟨A,hA,fun x hx => hh x hx ?_⟩
    by_cases hsmall : ⌊x⌋₊ ≤ (s (i+1)).l
    · exact Or.inl hsmall
    right
    have hEx : ∃ k : ℕ, ⌊x⌋₊ ≤ (s k).l := ⟨_,big _⟩
    classical
    let k := Nat.find hEx
    have hr : ⌊x⌋₊ ≤ (s k).l := Nat.find_spec hEx
    have hik : i+1 < k := by
      by_contra! hk
      exact hsmall (hr.trans (mono.monotone hk))
    let j := k-1
    have hj : i+1 ≤ j := by unfold j; omega
    have hjk : j+1 = k := by unfold j; omega
    have hlt : (s j).l < ⌊x⌋₊ := by
      apply lt_of_not_ge
      intro h'
      have hk : k ≤ j := Nat.find_min' hEx h'
      omega
    rw [← hjk] at hr
    refine ⟨(s j).l,(s (j+1)).l,(Nat.cast_le.mpr hlt.le).trans (Nat.floor_le (by linarith)),
      hr,?_,fixed j hj,?_⟩
    · refine Eq.trans ?_ ((s j).zero i hj)
      exact sum_congr rfl fun m hm => by rw [stab j m (mem_Ioc.mp hm).2]
    · have et : Theta.T (B i) u (s j).l (s (j+1)).l x =
          Theta.T (B i) (s (j+1)).u (s j).l (s (j+1)).l x :=
        sum_congr rfl fun m hm => by rw [stab (j+1) m (mem_Ioc.mp hm).2]
      rw [et]
      exact ((h j).ext.2.2.2.2.2 i hj).2 x hx
  · intro d x hd
    have hx : 0 < x := by have := hd.2.2.1; linarith
    let b := Theta.beta 18480 d
    let k := ⌊2*x⌋₊
    rw [limit_delta_split b u hx (big k)]
    have hA (n : ℕ) : D b u 0 (s n).l x =
        ∑ j ∈ range n, D b (s (j+1)).u (s j).l (s (j+1)).l x := by
      induction n with
      | zero => simp only [D,hstart,Ioc_eq_empty_of_le le_rfl,range_zero,sum_empty]
      | succ n ih =>
        unfold D
        rw [Theta.pieces _ (Nat.zero_le _) (mono.monotone (Nat.le_succ n)),sum_range_succ]
        change D b u 0 (s n).l x + D b u (s n).l (s (n+1)).l x = _
        rw [ih]
        congr 1
        exact sum_congr rfl fun m hm => by rw [stab (n+1) m (mem_Ioc.mp hm).2]
    have hwin : (∑ j ∈ range k, windowCost (s (j+1)).lower x) ≤ 2*sqrt (2*x) := by
      unfold windowCost
      refine truncated_doubling_sum _ (fun _ => Nat.cast_nonneg _) ?_ (sqrt_nonneg _) k
      intro n
      exact_mod_cast (h (n+1)).growth
    rw [hA]
    calc
      _ ≤ ∑ j ∈ range k, |D b (s (j+1)).u (s j).l (s (j+1)).l x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range k, (C*(1/2:ℝ)^j/sqrt x + windowConstant*windowCost (s (j+1)).lower x/(2*x)) :=
        sum_le_sum fun j _ => (h j).increment d x hd
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_div,← mul_sum,← sum_div,← mul_sum]
        have hs := sqrt_pos.mpr hx
        have he := sq_sqrt hx.le
        have hsq : sqrt (2*x) ≤ 2*sqrt x := by
          rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_right (by
            rw [show (2:ℝ) = sqrt 4 by norm_num]
            exact sqrt_le_sqrt (by norm_num)) hs.le
        have hW : windowConstant*(2*sqrt (2*x))/(2*x) ≤ (2*windowConstant)/sqrt x := by
          rw [div_le_div_iff₀ (by positivity) hs]
          have hhp := mul_le_mul_of_nonneg_right hsq
            (show 0 ≤ 2*windowConstant*sqrt x by have := window_constant_pos; positivity)
          have he' := congrArg (fun r : ℝ => (4*windowConstant)*r) he
          linarith only [hhp,he']
        calc
          _ ≤ C*2/sqrt x + windowConstant*(2*sqrt (2*x))/(2*x) := add_le_add (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (half_geometric_bound k) hC) hs.le)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwin window_constant_pos.le) (by positivity))
          _ ≤ _ := by
            rw [add_div,mul_comm 2 C]
            exact add_le_add le_rfl hW

end
end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def rieszConstant : ℝ := 2 + 73/log 2

theorem riesz_constant_pos : 0 < rieszConstant := by
  unfold rieszConstant
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  positivity

theorem riesz_combination {ι : Type*} [Fintype ι] {Q Y : ℕ} [NeZero Q]
    (hGRH : GRH) (hY : 1 ≤ Y) (c : ι → ℂ) (ψ : ι → DirichletCharacter ℂ Q)
    (hn : ∀ i, c i ≠ 0 → ψ i ≠ 1) (hc : (∑ i, ‖c i‖) ≤ 2) :
    ‖∑ m ∈ range Y, (((Y:ℝ)-m)*m*ArithmeticFunction.vonMangoldt m:ℝ) *
        ∑ i, c i * ψ i m‖ ≤
      2 * (rieszConstant * ((Y:ℝ)^2*sqrt Y) * log (2*Q)) := by
  let W (m : ℕ) : ℂ := (((Y:ℝ)-m)*m*ArithmeticFunction.vonMangoldt m:ℝ)
  let C : ℝ := rieszConstant * ((Y:ℝ)^2*sqrt Y) * log (2*Q)
  have hC : 0 ≤ C := by
    unfold C
    have hq : (1:ℝ) ≤ Q := Nat.one_le_cast.mpr NeZero.one_le
    exact mul_nonneg (mul_nonneg riesz_constant_pos.le (by positivity)) (log_nonneg (by linarith))
  change ‖∑ m ∈ range Y, W m * ∑ i, c i * ψ i m‖ ≤ 2*C
  simp_rw [mul_sum]
  rw [sum_comm]
  have he (i : ι) : ∑ m ∈ range Y, W m * (c i * ψ i m) =
      c i * ∑ m ∈ range Y, W m * ψ i m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  simp_rw [he]
  calc
    _ ≤ ∑ i, ‖c i * ∑ m ∈ range Y, W m * ψ i m‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * C := by
      apply sum_le_sum
      intro i _
      by_cases hz : c i = 0
      · rw [hz,zero_mul,norm_zero,zero_mul]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (character_riesz_sum hGRH _ (hn i hz) hY) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hc hC

theorem signed_classes_ramp {B : ℕ → ℕ → ℝ} {j d Y : ℕ} (hGRH : GRH)
    (p : RepairClasses B j) [Fact d.Prime] (hd4 : Nat.mod d 4 = 3) (hMd : p.M < d)
    (hY : 1 ≤ Y) :
    |rampSum (fun m => (m:ℝ) * signedClasses p.M p.minus p.plus m *
        Theta.beta 18480 d m) Y| ≤
      4*(rieszConstant*((Y:ℝ)^2*sqrt Y)*log (2*(p.M:ℝ)*d)) := by
  letI : NeZero p.M := ⟨p.pos.ne'⟩
  have hd := (Fact.out : d.Prime)
  letI : NeZero (p.M*d) := ⟨Nat.mul_ne_zero p.pos.ne' hd.ne_zero⟩
  have hc : p.M.Coprime d := (hd.coprime_iff_not_dvd.mpr
    (fun h => hMd.not_ge (Nat.le_of_dvd p.pos h))).symm
  let A := fun χ : DirichletCharacter ℂ p.M => classCoeff p.minus p.plus χ
  let ψ := fun χ : DirichletCharacter ℂ p.M =>
    DirichletCharacter.changeLevel (dvd_mul_right p.M d) χ *
      DirichletCharacter.changeLevel (dvd_mul_left d p.M) (quadraticCharacter d)
  let W (m : ℕ) : ℂ := (((Y:ℝ)-m)*m*ArithmeticFunction.vonMangoldt m:ℝ)
  have hF (m : ℕ) :
      ((((Y:ℝ)-m)*((m:ℝ)*signedClasses p.M p.minus p.plus m *
        Theta.beta 18480 d m) : ℝ) : ℂ) =
      W m * (∑ χ, A χ * χ m) - W m * (∑ χ, A χ * ψ χ (m:ZMod (p.M*d))) := by
    change _ = W m * (∑ χ : DirichletCharacter ℂ p.M, classCoeff p.minus p.plus χ * χ m) -
      W m * (∑ χ : DirichletCharacter ℂ p.M, classCoeff p.minus p.plus χ *
        (DirichletCharacter.changeLevel (dvd_mul_right p.M d) χ *
          DirichletCharacter.changeLevel (dvd_mul_left d p.M) (quadraticCharacter d)) (m:ZMod (p.M*d)))
    rw [← classes_fourier p.unitMinus p.unitPlus,← twisted_classes_fourier p.unitMinus p.unitPlus]
    by_cases hm : Nat.ModEq p.M m p.minus ∨ Nat.ModEq p.M m p.plus
    · push_cast
      rw [beta_quadratic (p.base m hm)]
      unfold W
      push_cast
      ring
    · have hz : signedClasses p.M p.minus p.plus m = 0 := by
        simp only [signedClasses,residueIndicator,if_neg (fun h => hm (.inl h)),
          if_neg (fun h => hm (.inr h)),sub_self]
      rw [hz]
      push_cast
      ring
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  unfold rampSum
  push_cast only [Complex.ofReal_sum]
  simp_rw [hF,sum_sub_distrib]
  have hA := class_coeff_norm (M:=p.M) p.minus p.plus
  have h₁ := riesz_combination hGRH hY A id (fun i hi he => hi (by
    change i = 1 at he
    rw [he]; exact class_coeff_one p.unitMinus p.unitPlus)) hA
  have h₂ := riesz_combination hGRH hY A ψ (fun i _ => lifted_twist_nonprincipal hc hd4 i) hA
  have hlog : log (2*(p.M:ℝ)) ≤ log (2*(p.M:ℝ)*d) := by
    apply log_le_log (show 0 < 2*(p.M:ℝ) by exact mul_pos (by norm_num) (Nat.cast_pos.mpr p.pos))
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hd.one_le)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ rieszConstant*((Y:ℝ)^2*sqrt Y) by exact mul_nonneg riesz_constant_pos.le (by positivity)))
    (by norm_num))
  have he₀ : log (2*((p.M*d:ℕ):ℝ)) = log (2*(p.M:ℝ)*d) := by
    rw [Nat.cast_mul,mul_assoc]
  rw [he₀] at h₂
  simp only [id_eq] at h₁'
  refine (norm_sub_le _ _).trans ?_
  have hsum := add_le_add h₁' h₂
  convert hsum using 1 <;> ring

theorem repair_block_delta {B : ℕ → ℕ → ℝ} {j X d : ℕ} (hGRH : GRH)
    (p : RepairClasses B j) [Fact d.Prime] (hd4 : Nat.mod d 4 = 3) (hMd : p.M < d)
    (hX : 0 < X) {x : ℝ} (hx : 0 < x) :
    |∑ m ∈ Ioc X (3*X), signedClasses p.M p.minus p.plus m * repairWeight X m *
      Theta.beta 18480 d m * delta x m| ≤
      (720*rieszConstant)*sqrt X*log (2*(p.M:ℝ)*d)/x := by
  let a (m : ℕ) := (m:ℝ) * signedClasses p.M p.minus p.plus m * Theta.beta 18480 d m
  let g (m : ℕ) := tent X m * scaledDelta x m
  have hX' : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hLg : 0 ≤ log (2*(p.M:ℝ)*d) := by
    apply log_nonneg
    have hp : (1:ℝ) ≤ p.M := Nat.one_le_cast.mpr p.pos
    have hd : (1:ℝ) ≤ d := Nat.one_le_cast.mpr (Fact.out : d.Prime).one_le
    nlinarith only [hp,hd,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)]
  have hg : g (3*X) = 0 := by unfold g; rw [tent_eq_zero hX (.inr le_rfl),zero_mul]
  have hg' : g (3*X+1) = 0 := by unfold g; rw [tent_eq_zero hX (.inr (by omega)),zero_mul]
  have he :
      (∑ m ∈ Ioc X (3*X), signedClasses p.M p.minus p.plus m * repairWeight X m *
      Theta.beta 18480 d m * delta x m) = (∑ m ∈ range (3*X), a m * g m)/(X:ℝ)^2 := by
    have hI : Ioc X (3*X) = insert (3*X) (Ioo X (3*X)) := by
      ext m
      simp only [mem_Ioc,mem_insert,mem_Ioo]
      omega
    have hS : Ioo X (3*X) ⊆ range (3*X) := fun m hm => mem_range.mpr (mem_Ioo.mp hm).2
    have hend : repairWeight X (3*X) = 0 := by
      unfold repairWeight
      rw [tent_eq_zero hX (.inr le_rfl),mul_zero]
    rw [hI,sum_insert (by simp only [mem_Ioo]; omega),hend,mul_zero,zero_mul,zero_mul,zero_add,
      ← sum_subset hS (fun m hm hn => ?_),sum_div]
    · exact sum_congr rfl fun m _ => by
        unfold a g repairWeight scaledDelta
        ring
    · have hm' : m ≤ X := by
        have := mem_range.mp hm
        simp only [mem_Ioo] at hn
        omega
      unfold g
      rw [tent_eq_zero hX (.inl hm'),zero_mul,mul_zero]
  have hR (k : ℕ) (hk : k < 3*X) : |rampSum a (k+1)| ≤
      4*(rieszConstant*((3*(X:ℝ))^2*(2*sqrt X))*log (2*(p.M:ℝ)*d)) := by
    have h := signed_classes_ramp hGRH p hd4 hMd (show 1 ≤ k+1 by omega)
    refine h.trans ?_
    have hk' : (((k+1:ℕ):ℝ)) ≤ 3*X := by exact_mod_cast Nat.succ_le_of_lt hk
    have hsq : sqrt ((k+1:ℕ):ℝ) ≤ 2*sqrt X := by
      apply (sqrt_le_sqrt hk').trans
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
      refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
      rw [show (2:ℝ) = sqrt 4 by norm_num]
      exact sqrt_le_sqrt (by norm_num)
    have hC := riesz_constant_pos.le
    gcongr
  have hn := double_summation_bound a g hg hg' hR
  have hvar := tent_delta_second_variation hX hx
  rw [he,abs_div,abs_of_nonneg (sq_nonneg (X:ℝ))]
  apply (div_le_iff₀ (sq_pos_of_pos hX')).mpr
  refine hn.trans ((mul_le_mul_of_nonneg_left hvar
    (show 0 ≤ 4*(rieszConstant*((3*(X:ℝ))^2*(2*sqrt X))*log (2*(p.M:ℝ)*d)) by
      exact mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg riesz_constant_pos.le (by positivity)) hLg))).trans_eq ?_)
  ring

end
end ThetaDyadic

namespace ThetaDyadic

open Finset Real Filter
noncomputable section

def progressionMass (M a L R : ℕ) : ℝ :=
  ∑ m ∈ Ioc L R, residueIndicator M a m * ArithmeticFunction.vonMangoldt m

theorem progression_large (hGRH : GRH) {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |progressionMass M a 0 n - (n:ℝ)/M.totient| ≤ ε*n := by
  obtain ⟨C,hC,hP⟩ := TwinAPShortGRH.grh_progression_error hGRH
  have hM' : (1:ℝ) ≤ M := Nat.one_le_cast.mpr hM
  let L := log (2*(M:ℝ)) + 8
  have hL : 0 ≤ L := by
    unfold L
    linarith [log_nonneg (show (1:ℝ) ≤ 2*M by linarith)]
  have htail := (tendsto_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))) (C*L^2/ε))
  obtain ⟨N,hN⟩ := eventually_atTop.1 htail
  refine ⟨max 2 N,fun n hn => ?_⟩
  have hn2 := (le_max_left 2 N).trans hn
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hn0 := zero_lt_one.trans_le hn'
  have hN' : C*L^2 ≤ ε*(n:ℝ)^(1/4:ℝ) := by
    have ht := hN n ((le_max_right 2 N).trans hn)
    exact (div_le_iff₀ he).mp ht |>.trans_eq (mul_comm _ _)
  have hsum : progressionMass M a 0 n =
      ∑ k ∈ (range (n + 1)).filter (fun k => Nat.mod k M = Nat.mod a M),
        ArithmeticFunction.vonMangoldt k := by
    rw [progressionMass,sum_filter]
    have hi : range (n+1) = insert 0 (Ioc 0 n) := by
      ext k
      simp only [mem_range,mem_insert,mem_Ioc]
      omega
    change _ = ∑ k ∈ range (n+1), if Nat.ModEq M k a then ArithmeticFunction.vonMangoldt k else 0
    rw [hi,sum_insert (by simp only [mem_Ioc]; omega)]
    have hz : (if Nat.ModEq M 0 a then ArithmeticFunction.vonMangoldt 0 else 0) = 0 := by
      split_ifs <;> rfl
    rw [hz,zero_add]
    exact sum_congr rfl fun k _ => by
      unfold residueIndicator
      split_ifs <;> simp only [one_mul,zero_mul]
  have hlog : log (2*(M:ℝ)*(n:ℝ)) ≤ L*(n:ℝ)^(1/8:ℝ) := by
    have hbase : 0 ≤ log (2*(M:ℝ)) := log_nonneg (by linarith)
    have hpower : 1 ≤ (n:ℝ)^(1/8:ℝ) := one_le_rpow hn' (by norm_num)
    have ht := log_le_rpow_div hn0.le (show (0:ℝ) < 1/8 by norm_num)
    rw [log_mul (by positivity) hn0.ne']
    unfold L
    linarith only [ht,mul_le_mul_of_nonneg_left hpower hbase]
  have hnlog : 0 ≤ log (2*(M:ℝ)*(n:ℝ)) :=
    log_nonneg (by nlinarith only [hM',hn',mul_nonneg (sub_nonneg.mpr hM') (sub_nonneg.mpr hn')])
  have hsq : (log (2*(M:ℝ)*(n:ℝ)))^2 ≤ (L*(n:ℝ)^(1/8:ℝ))^2 := by
    gcongr
  rw [hsum]
  refine (hP M a n hM ha hn2).trans ?_
  calc
    _ ≤ C*sqrt n*(L*(n:ℝ)^(1/8:ℝ))^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (C*L^2)*(n:ℝ)^(3/4:ℝ) := by
      rw [sqrt_eq_rpow,mul_pow,← rpow_mul_natCast hn0.le]
      have hp : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^((1/8:ℝ)*(2:ℕ)) = (n:ℝ)^(3/4:ℝ) := by
        rw [← rpow_add hn0]
        norm_num
      rw [← hp]
      ring
    _ ≤ (ε*(n:ℝ)^(1/4:ℝ))*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = _ := by rw [mul_assoc,← rpow_add hn0]; norm_num

theorem progression_central_mass (hGRH : GRH) {M a : ℕ} (hM : 0 < M)
    (ha : a.Coprime M) :
    ∃ N : ℕ, ∀ X ≥ N, (X:ℝ)/(6*(M.totient:ℝ)) ≤
      progressionMass M a (2*X) (2*X+X/2) := by
  have hφ : 0 < (M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  obtain ⟨N,hN⟩ := progression_large hGRH hM ha
    (show 0 < 1/(30*(M.totient:ℝ)) by positivity)
  refine ⟨max N 2,fun X hX => ?_⟩
  let a₀ := 2*X
  let b₀ := 2*X+X/2
  have hNX := (le_max_left N 2).trans hX
  have h2 := (le_max_right N 2).trans hX
  have he₁ := abs_le.mp (hN a₀ (by dsimp only [a₀]; omega))
  have he₂ := abs_le.mp (hN b₀ (by dsimp only [b₀]; omega))
  have hsplit : progressionMass M a 0 b₀ =
      progressionMass M a 0 a₀ + progressionMass M a a₀ b₀ :=
    Theta.pieces _ (Nat.zero_le _) (Nat.le_add_right _ _)
  have hdiff : (X:ℝ) / 3 ≤ (b₀:ℝ) - (a₀:ℝ) := by
    have h : X ≤ 3*(X/2) := by omega
    have h' : (X:ℝ) ≤ 3*((X/2:ℕ):ℝ) := by exact_mod_cast h
    dsimp only [a₀,b₀]
    push_cast
    linarith only [h']
  have hsum : (a₀:ℝ)+(b₀:ℝ) ≤ 5*X := by
    have h : (X/2 : ℕ) ≤ X := Nat.div_le_self _ _
    have h' : ((X/2:ℕ):ℝ) ≤ X := Nat.cast_le.mpr h
    dsimp only [a₀,b₀]
    push_cast
    linarith only [h']
  have ha' := mul_le_mul_of_nonneg_right he₁.2 hφ.le
  have hb' := mul_le_mul_of_nonneg_right he₂.1 hφ.le
  field_simp at ha' hb'
  change (X:ℝ)/(6*(M.totient:ℝ)) ≤ progressionMass M a a₀ b₀
  apply (div_le_iff₀ (show 0 < 6*(M.totient:ℝ) by positivity)).mpr
  nlinarith only [ha',hb',hsplit,hdiff,hsum,
    show 0 ≤ (5*(X:ℝ)-((a₀:ℝ)+(b₀:ℝ))) by linarith]

def blockProfile {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j) (X m : ℕ) : ℝ :=
  signedClasses p.M p.minus p.plus m * repairWeight X m / log (2*(X:ℝ))

def capacity {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j) (X : ℕ) : ℝ :=
  Theta.M (B j) (blockProfile p X) X (3*X)

theorem block_profile_support {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j)
    {X m : ℕ} (hX : 0 < X) (hm : m ∉ Ioc X (3*X)) :
    blockProfile p X m = 0 := by
  have h' : m ≤ X ∨ 3*X ≤ m := by simp only [mem_Ioc,not_and_or,not_lt,not_le] at hm; omega
  simp only [blockProfile,repairWeight,tent_eq_zero hX h',mul_zero,zero_div]

theorem block_profile_bound {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j)
    {X : ℕ} (hX : 0 < X) (m : ℕ) :
    |blockProfile p X m| ≤ 9/log 2 := by
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  by_cases hm : m ∈ Ioc X (3*X)
  · have hX₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX
    have hp : (0:ℝ) < X := Nat.cast_pos.mpr hX
    have hv : (m:ℝ)/X ≤ 3 := (div_le_iff₀ hp).mpr (by exact_mod_cast (mem_Ioc.mp hm).2)
    have hw : 0 ≤ repairWeight X m ∧ repairWeight X m ≤ 9 := by
      refine ⟨mul_nonneg (sq_nonneg _) (tent_bounds X m).1,?_⟩
      refine (mul_le_of_le_one_right (sq_nonneg _) (tent_bounds X m).2).trans ?_
      nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 3+(m:ℝ)/X by positivity)]
    have hlog : log 2 ≤ log (2*(X:ℝ)) := log_le_log (by norm_num) (by linarith)
    unfold blockProfile
    rw [abs_div,abs_mul,abs_of_nonneg hw.1,abs_of_pos (h₂.trans_le hlog)]
    exact (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left hw.1 (signed_classes_bound _ _ _ _)).trans hw.2)
      (h₂.trans_le hlog).le).trans (div_le_div_of_nonneg_left (by norm_num) h₂ hlog)
  · rw [block_profile_support p hX hm,abs_zero]
    positivity

theorem block_profile_earlier {B : ℕ → ℕ → ℝ} {i j : ℕ} (p : RepairClasses B j)
    (hi : i < j) (X m : ℕ) : blockProfile p X m * B i m = 0 := by
  by_cases hm : Nat.ModEq p.M m p.minus ∨ Nat.ModEq p.M m p.plus
  · rw [p.earlier i hi m hm,mul_zero]
  · simp only [blockProfile,signedClasses,residueIndicator,if_neg (fun h => hm (.inl h)),
      if_neg (fun h => hm (.inr h)),sub_self,zero_mul,zero_div]

theorem block_profile_current {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j) (X m : ℕ) :
    blockProfile p X m * B j m =
      (residueIndicator p.M p.minus m * ArithmeticFunction.vonMangoldt m) *
        (2 * repairWeight X m / log (2*(X:ℝ))) := by
  by_cases hm : Nat.ModEq p.M m p.minus
  · have hp : ¬ Nat.ModEq p.M m p.plus := fun hp => p.notSame (hm.symm.trans hp)
    rw [p.negative m hm]
    simp only [blockProfile,signedClasses,residueIndicator,if_pos hm,if_neg hp,sub_zero,one_mul]
    ring
  by_cases hp : Nat.ModEq p.M m p.plus
  · simp only [p.positive m hp,mul_zero,residueIndicator,if_neg hm,zero_mul]
  · simp only [blockProfile,signedClasses,residueIndicator,if_neg hm,if_neg hp,sub_self,zero_mul,zero_div]

theorem capacity_lower (hGRH : GRH) {B : ℕ → ℕ → ℝ} {j : ℕ} (p : RepairClasses B j) :
    ∃ N : ℕ, ∀ X ≥ N, 1/(18*(p.M.totient:ℝ)*log (2*(X:ℝ))) ≤ capacity p X := by
  obtain ⟨N,hN⟩ := progression_central_mass hGRH p.pos p.unitMinus
  refine ⟨max N 2,fun X hX => ?_⟩
  have hX₂ := (le_max_right N 2).trans hX
  have hX' : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hφ : 0 < (p.M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p.pos)
  have hlog : 0 < log (2*(X:ℝ)) := log_pos (by exact_mod_cast (show 1 < 2*X by omega))
  have hsub : Ioc (2*X) (2*X+X/2) ⊆ Ioc X (3*X) := by
    intro m hm
    have h := Nat.div_le_self X 2
    obtain ⟨hs,ht⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  let f (m : ℕ) := residueIndicator p.M p.minus m * ArithmeticFunction.vonMangoldt m
  have hf (m : ℕ) : 0 ≤ f m := by
    unfold f residueIndicator
    split_ifs
    · rw [one_mul]; exact ArithmeticFunction.vonMangoldt_nonneg
    · rw [zero_mul]
  have hcoef (m : ℕ) (hm : m ∈ Ioc (2*X) (2*X+X/2)) :
      1/(3*(X:ℝ)*log (2*(X:ℝ))) ≤ (2*repairWeight X m/log (2*(X:ℝ)))*(m:ℝ)⁻¹ := by
    have hm₁ : 2 ≤ (m:ℝ)/X := (le_div_iff₀ hX').mpr (by exact_mod_cast (mem_Ioc.mp hm).1.le)
    have hm₂ : (m:ℝ)/X ≤ 5/2 := by
      apply (div_le_iff₀ hX').mpr
      have hh := (mem_Ioc.mp hm).2
      have h : 2*m ≤ 5*X := by omega
      have h' : (2:ℝ)*m ≤ 5*X := by exact_mod_cast h
      linarith only [h']
    have ht : 1/2 ≤ tent X m := by
      unfold tent
      rw [abs_of_nonneg (by linarith only [hm₁])]
      exact le_max_of_le_right (by linarith only [hm₂])
    have hw : 1/2 ≤ repairWeight X m := by
      unfold repairWeight
      have hsq : 1 ≤ ((m:ℝ)/X)^2 := by nlinarith only [hm₁,sq_nonneg ((m:ℝ)/X-2)]
      simpa only [one_mul] using mul_le_mul hsq ht (by norm_num) (sq_nonneg _)
    have hm₃ : (m:ℝ) ≤ 3*X := by exact_mod_cast (mem_Ioc.mp (hsub hm)).2
    have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr (by have := (mem_Ioc.mp hm).1; omega)
    calc
      _ = (1/log (2*(X:ℝ))) * (3*(X:ℝ))⁻¹ := by ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hw]) hlog.le)
        (inv_anti₀ hm₀ hm₃) (by positivity) (by positivity)
  unfold capacity Theta.M
  simp_rw [block_profile_current p X]
  change _ ≤ ∑ m ∈ Ioc X (3*X), f m * _ * _
  calc
    _ = ((X:ℝ)/(6*(p.M.totient:ℝ)))*(1/(3*(X:ℝ)*log (2*(X:ℝ)))) := by
      field_simp
      <;> ring
    _ ≤ progressionMass p.M p.minus (2*X) (2*X+X/2) *
        (1/(3*(X:ℝ)*log (2*(X:ℝ)))) :=
        mul_le_mul_of_nonneg_right (hN X ((le_max_left N 2).trans hX)) (by positivity)
    _ ≤ ∑ m ∈ Ioc (2*X) (2*X+X/2), f m * (2*repairWeight X m/log (2*(X:ℝ))) * (m:ℝ)⁻¹ := by
      unfold progressionMass
      rw [sum_mul]
      exact sum_le_sum fun m hm => by
        change f m * (1/(3*(X:ℝ)*log (2*(X:ℝ)))) ≤
          (f m * (2*repairWeight X m/log (2*(X:ℝ)))) * (m:ℝ)⁻¹
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hcoef m hm) (hf m)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
        mul_nonneg (mul_nonneg (hf m) (div_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (tent_bounds X m).1))
          hlog.le)) (by positivity))

end
end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def rootFour (x : ℝ) : ℝ := sqrt (sqrt x)

theorem rootFour_eq (x : ℝ) (hx : 0 ≤ x) : rootFour x = x^(1/4:ℝ) := by
  unfold rootFour
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx]
  norm_num

theorem rootFour_le_two_mul {x : ℝ} (hx : 0 ≤ x) : rootFour (2*x) ≤ 2*rootFour x := by
  unfold rootFour
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul (sqrt_nonneg 2)]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  calc
    _ ≤ sqrt 2 := sqrt_le_sqrt (by
      rw [show (2:ℝ) = sqrt 4 by norm_num]; exact sqrt_le_sqrt (by norm_num))
    _ ≤ _ := by rw [show (2:ℝ) = sqrt 4 by norm_num]; exact sqrt_le_sqrt (by norm_num)

theorem middle_prime_data {d : ℕ} {x : ℝ} (h : Middle d x) :
    Nat.mod d 4 = 3 ∧ (d:ℝ) ≤ 2*x := by
  obtain ⟨hp,hm,hx,h₁,h₂⟩ := h
  have h4 := (Theta.crtData (q:=18480) (d:=d) (by decide) (dvd_refl _) hp
    hm).2.2.1
  refine ⟨h4,h₂.le.trans ?_⟩
  have h₀ : 0 < x := by linarith
  have ha : x^(3/8:ℝ) ≤ sqrt x := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hb : sqrt (log (2*x)) ≤ 2*sqrt x := by
    apply (sqrt_le_sqrt (log_le_self (by positivity))).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
    rw [show (2:ℝ) = sqrt 4 by norm_num]
    exact sqrt_le_sqrt (by norm_num)
  have hc := mul_le_mul ha hb (sqrt_nonneg _) (sqrt_nonneg _)
  nlinarith only [hc,sq_sqrt h₀.le]

theorem small_modulus_for_block {M X d : ℕ} {x : ℝ} (hx : Middle d x)
    (hMX : 4*M^8 ≤ X) (hX : (X:ℝ) < 2*x) : M < d := by
  have hMx : (M:ℝ)^8 < x := by
    have hM : (4:ℝ)*(M:ℝ)^8 ≤ X := by exact_mod_cast hMX
    nlinarith only [hM,hX,pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) 8]
  have h := rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M) 8) hMx
    (show (0:ℝ) < 1/8 by norm_num)
  rw [← rpow_natCast_mul (Nat.cast_nonneg M : (0:ℝ) ≤ M)] at h
  norm_num at h
  exact_mod_cast h.trans hx.2.2.2.1

def logRatioConstant : ℝ := 4 + 4/log 2

theorem log_ratio_constant_pos : 0 < logRatioConstant := by
  unfold logRatioConstant
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  positivity

theorem log_ratio_for_block {M X d : ℕ} {x : ℝ} (hM : 0 < M) (hd : 0 < d)
    (hX : 0 < X) (hMX : M ≤ X) (hdx : (d:ℝ) ≤ 2*x) (hx : 0 < x) (hXx : (X:ℝ) < 2*x) :
    log (2*(M:ℝ)*d) / log (2*(X:ℝ)) ≤
      logRatioConstant * (rootFour x / rootFour X) := by
  have hX' : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hX₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hlog₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hlog : log 2 ≤ log (2*(X:ℝ)) := log_le_log (by norm_num) (by linarith)
  have hlog' := hlog₂.trans_le hlog
  have hmd := log_le_log (show 0 < 2*(M:ℝ)*d by
    have : (0:ℝ) < M := Nat.cast_pos.mpr hM
    have : (0:ℝ) < d := Nat.cast_pos.mpr hd
    positivity) (show 2*(M:ℝ)*d ≤ 4*(X:ℝ)*x by
      have he := mul_le_mul (Nat.cast_le.mpr hMX : (M:ℝ) ≤ X) hdx (Nat.cast_nonneg _) hX'.le
      nlinarith only [he])
  have he : log (4*(X:ℝ)*x) = 2*log (2*(X:ℝ)) + log (x/X) := by
    rw [show 4*(X:ℝ)*x = (2*X)^2*(x/X) by field_simp; ring,
      log_mul (by positivity) (by positivity),log_pow]
    push_cast
    ring
  let v := rootFour x / rootFour X
  have hv : 0 ≤ v := by unfold v rootFour; positivity
  have hq : rootFour (x/X) = v := by
    unfold v rootFour
    rw [sqrt_div hx.le,sqrt_div (sqrt_nonneg x)]
  have hpower := log_le_rpow_div (show 0 ≤ x/(X:ℝ) by positivity)
    (show (0:ℝ) < 1/4 by norm_num)
  rw [← rootFour_eq _ (by positivity), hq] at hpower
  have hhalf : 1/2 ≤ v := by
    have hh : 1/2 ≤ x/(X:ℝ) := (le_div_iff₀ hX').mpr (by linarith)
    have h₀ : (1/2:ℝ) ≤ sqrt (1/2) := by
      rw [show (1/2:ℝ) = sqrt (1/4) by norm_num] at *
      exact sqrt_le_sqrt (by norm_num)
    rw [← hq]
    exact (h₀.trans (sqrt_le_sqrt h₀)).trans (sqrt_le_sqrt (sqrt_le_sqrt hh))
  calc
    _ ≤ (2*log (2*(X:ℝ)) + 4*v)/log (2*(X:ℝ)) := by
      rw [he] at hmd
      exact div_le_div_of_nonneg_right (by linarith only [hmd,hpower]) hlog'.le
    _ = 2 + (4*v)/log (2*(X:ℝ)) := by
      field_simp
      <;> ring
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_left (show 0 ≤ 4*v by positivity) hlog₂ hlog
      unfold logRatioConstant
      linarith only [hh,hhalf,show (4+4/log 2)*v = 4*v+(4*v)/log 2 by ring]

def blockConstant : ℝ := 720*rieszConstant*logRatioConstant

theorem block_constant_pos : 0 < blockConstant :=
  mul_pos (mul_pos (by norm_num) riesz_constant_pos) log_ratio_constant_pos

theorem normalized_block_delta (hGRH : GRH) {B : ℕ → ℕ → ℝ} {j X d : ℕ}
    (p : RepairClasses B j) (hX : 0 < X) (hMX : 4*p.M^8 ≤ X) {x : ℝ} (hmid : Middle d x) :
    |D (Theta.beta 18480 d) (blockProfile p X) X (3*X) x| ≤
      blockConstant * (if (X:ℝ) ≤ 2*x then rootFour X else 0) / (rootFour x * sqrt x) := by
  have hx : 0 < x := by have := hmid.2.2.1; linarith
  have hXX : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hp : p.M ≤ X := by
    have h₁ : p.M ≤ p.M^8 := by
      simpa only [pow_one] using Nat.pow_le_pow_right p.pos (by decide : 1 ≤ 8)
    omega
  by_cases hlt : (X:ℝ) < 2*x
  · rw [if_pos hlt.le]
    letI : Fact d.Prime := ⟨hmid.1⟩
    obtain ⟨hd4,hdx⟩ := middle_prime_data hmid
    have hlog : 0 < log (2*(X:ℝ)) := log_pos (by exact_mod_cast (show 1 < 2*X by omega))
    have he :
        D (Theta.beta 18480 d) (blockProfile p X) X (3*X) x =
          (∑ m ∈ Ioc X (3*X), signedClasses p.M p.minus p.plus m * repairWeight X m *
            Theta.beta 18480 d m * delta x m) / log (2*(X:ℝ)) := by
      rw [D,sum_div]
      exact sum_congr rfl fun m _ => by unfold blockProfile; ring
    rw [he,abs_div,abs_of_pos hlog]
    have hbound := repair_block_delta hGRH p hd4 (small_modulus_for_block hmid hMX hlt) hX hx
    have hratio := log_ratio_for_block p.pos hmid.1.pos hX hp hdx hx hlt
    calc
      _ ≤ ((720*rieszConstant)*sqrt X*log (2*(p.M:ℝ)*d)/x)/log (2*(X:ℝ)) :=
        div_le_div_of_nonneg_right hbound hlog.le
      _ = ((720*rieszConstant)*sqrt X/x)*(log (2*(p.M:ℝ)*d)/log (2*(X:ℝ))) := by ring
      _ ≤ ((720*rieszConstant)*sqrt X/x)*(logRatioConstant*(rootFour x/rootFour X)) :=
        mul_le_mul_of_nonneg_left hratio (by have := riesz_constant_pos; positivity)
      _ = _ := by
        have hx₁ : 0 < rootFour x := sqrt_pos.mpr (sqrt_pos.mpr hx)
        have hX₁ : 0 < rootFour X := sqrt_pos.mpr (sqrt_pos.mpr hXX)
        have he₁ : rootFour x ^ 2 = sqrt x := sq_sqrt (sqrt_nonneg _)
        have he₂ : rootFour X ^ 2 = sqrt X := sq_sqrt (sqrt_nonneg _)
        have he₃ : rootFour x ^ 4 = x := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,he₁,sq_sqrt hx.le]
        have heX : sqrt X = rootFour X * rootFour X := by rw [← he₂,pow_two]
        have hex : x = rootFour x * rootFour x * sqrt x := by
          calc
            x = rootFour x ^ 4 := he₃.symm
            _ = _ := by rw [← he₁]; ring
        have heScale : sqrt X / x * (rootFour x / rootFour X) =
            rootFour X / (rootFour x * sqrt x) := by
          apply (eq_div_iff (mul_ne_zero hx₁.ne' (sqrt_pos.mpr hx).ne')).mpr
          rw [heX]
          calc
            _ = rootFour X * ((rootFour x * rootFour x * sqrt x)/x) := by
              field_simp
              <;> ring
            _ = _ := by rw [← hex,div_self hx.ne',mul_one]
        calc
          _ = blockConstant * (sqrt X / x * (rootFour x / rootFour X)) := by unfold blockConstant; ring
          _ = _ := by rw [heScale]; ring
  · unfold D
    rw [sum_eq_zero (fun m hm => by
      rw [delta_of_ge hx ((le_of_not_gt hlt).trans (Nat.cast_le.mpr (mem_Ioc.mp hm).1.le)),
        mul_zero]),abs_zero]
    have h : 0 ≤ (if (X:ℝ) ≤ 2*x then rootFour X else 0) := by
      split_ifs <;> [exact sqrt_nonneg _; exact le_rfl]
    exact div_nonneg (mul_nonneg block_constant_pos.le h) (by unfold rootFour; positivity)

def scale (k₀ k : ℕ) : ℕ := 16^(k₀+k)

theorem scale_pos (k₀ k : ℕ) : 0 < scale k₀ k := by unfold scale; positivity

theorem scale_succ (k₀ k : ℕ) : scale k₀ (k+1) = 16*scale k₀ k := by
  unfold scale
  rw [← Nat.add_assoc,pow_succ,Nat.mul_comm]

theorem scale_strict_mono (k₀ : ℕ) : StrictMono (scale k₀) :=
  strictMono_nat_of_lt_succ (fun k => by rw [scale_succ]; have := scale_pos k₀ k; omega)

theorem scale_root (k₀ k : ℕ) : rootFour (scale k₀ k) = (2:ℝ)^(k₀+k) := by
  rw [rootFour_eq _ (Nat.cast_nonneg _),scale,Nat.cast_pow,Nat.cast_ofNat,
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16),mul_comm,rpow_mul (by norm_num : (0:ℝ) ≤ 16),
    rpow_natCast]
  congr 1
  rw [← rootFour_eq _ (by norm_num),rootFour]
  norm_num

theorem scale_capacity_unbounded (hGRH : GRH) {B : ℕ → ℕ → ℝ} {j : ℕ}
    (p : RepairClasses B j) :
    ∃ N : ℕ, ∀ k₀ (hN : N ≤ scale k₀ 0) (T : ℝ),
      ∃ n : ℕ, T < ∑ k ∈ range n, capacity p (scale k₀ k) := by
  obtain ⟨N,hN⟩ := capacity_lower hGRH p
  refine ⟨N,fun k₀ hk₀ T => ?_⟩
  let C := 18*(p.M.totient:ℝ)*(log 2+log 16)
  have hφ : 0 < (p.M.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr p.pos)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h₁₆ := log_pos (show (1:ℝ) < 16 by norm_num)
  have hC : 0 < C := by unfold C; positivity
  have hlow (k : ℕ) : 1/(C * ((k+(k₀+1):ℕ):ℝ)) ≤ capacity p (scale k₀ k) := by
    have hX := scale_pos k₀ k
    have hlog : 0 < log (2*(scale k₀ k:ℝ)) :=
      log_pos (by exact_mod_cast (show 1 < 2*scale k₀ k by omega))
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (hN _ (hk₀.trans
      ((scale_strict_mono k₀).monotone (Nat.zero_le k))))
    have hh : log (2*(scale k₀ k:ℝ)) ≤ (log 2+log 16)*((k+(k₀+1):ℕ):ℝ) := by
      rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr hX.ne'),scale,Nat.cast_pow,Nat.cast_ofNat,log_pow]
      push_cast
      nlinarith only [h₂,h₁₆,mul_nonneg h₂.le (Nat.cast_nonneg k),
        mul_nonneg h₂.le (Nat.cast_nonneg k₀)]
    unfold C
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 18*(p.M.totient:ℝ) by positivity)
  by_contra! h
  have hs := summable_of_sum_range_le (fun k => (by positivity :
      0 ≤ 1/(C*((k+(k₀+1):ℕ):ℝ)))) (fun n =>
      (sum_le_sum (fun k (_ : k ∈ range n) => hlow k)).trans (h n))
  apply not_summable_one_div_natCast
  apply (summable_nat_add_iff (k₀+1)).mp
  refine (hs.mul_left C).congr fun k => ?_
  field_simp

end
end ThetaDyadic

namespace ThetaDyadic

open Finset Real
noncomputable section

def repairAmplitude (j : ℕ) : ℝ := (log 2/9)*(1/2:ℝ)^j

theorem repair_amplitude_pos (j : ℕ) : 0 < repairAmplitude j := by
  unfold repairAmplitude
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  positivity

def repairConstant : ℝ := 4*blockConstant*(log 2/9)

theorem repair_constant_pos : 0 < repairConstant :=
  mul_pos (mul_pos (by norm_num) block_constant_pos)
    (div_pos (log_pos (by norm_num)) (by norm_num))

theorem build_enhanced_repair (hGRH : GRH) {B : ℕ → ℕ → ℝ}
    (hB : ∀ j, (∀ m, B j m = 0) ∨ ∃ q d, Theta.Valid q d ∧ B j = Theta.beta q d ∧
      ∀ i < j, (∀ m, B i m = 0) ∨ ∃ q' d', Theta.Valid q' d' ∧ B i = Theta.beta q' d' ∧
        (d' < d ∨ d' = d ∧ q < q')) :
    ∀ j L : ℕ, ∀ u : ℕ → ℝ, ∃ R : ℕ, L < R ∧ ∃ z : ℕ → ℝ,
      (∀ m, |z m| ≤ 1) ∧ (∀ m, m ∉ Ioc L R → z m = 0) ∧
      (∀ i < j, ∀ m, z m * B i m = 0) ∧
      Theta.M (B j) z L R = -Theta.M (B j) u 0 L ∧
      ∀ d x, Middle d x →
        |D (Theta.beta 18480 d) z L R x| ≤ repairConstant * (1/2:ℝ)^j / sqrt x := by
  intro j L u
  rcases hB j with hz | ⟨q,d,hv,hj,hprev⟩
  · refine ⟨L+1,Nat.lt_succ_self _,fun _ => 0,fun _ => by norm_num,fun _ _ => rfl,
      fun _ _ _ => zero_mul _,?_,?_⟩
    · simp only [Theta.M,hz,mul_zero,zero_mul,sum_const_zero,neg_zero]
    · intro d x h
      have : 0 < x := by have := h.2.2.1; linarith
      simp only [D,zero_mul,sum_const_zero,abs_zero]
      exact div_nonneg (mul_nonneg repair_constant_pos.le (by positivity)) (sqrt_nonneg _)
  obtain ⟨p⟩ := two_repair_classes hv hj hprev
  let T := -Theta.M (B j) u 0 L
  obtain ⟨N,hN⟩ := scale_capacity_unbounded hGRH p
  let k₀ := N+L+4*p.M^8+1
  have hK : k₀ ≤ scale k₀ 0 := by
    have h : k₀ ≤ scale 0 k₀ := (scale_strict_mono 0).id_le k₀
    simpa only [scale,Nat.zero_add,Nat.add_zero] using h
  have hN₀ : N ≤ scale k₀ 0 := (show N ≤ k₀ by unfold k₀; omega).trans hK
  have hA := repair_amplitude_pos j
  obtain ⟨n,hn⟩ := hN k₀ hN₀ (|T|/repairAmplitude j)
  let C := ∑ k ∈ range n, capacity p (scale k₀ k)
  have hC : 0 < C := (div_nonneg (abs_nonneg _) hA.le).trans_lt hn
  let a := T/C
  have ha : |a| ≤ repairAmplitude j := by
    unfold a
    rw [abs_div,abs_of_pos hC]
    exact (div_le_iff₀ hC).mpr (by
      have h := (div_lt_iff₀ hA).mp hn
      linarith only [h])
  let X := scale k₀
  let R := 3*X n
  let z (m : ℕ) := a*∑ k ∈ range n, blockProfile p (X k) m
  have hX (k : ℕ) : 0 < X k := scale_pos k₀ k
  have hL (k : ℕ) : L < X k :=
    ((show L < k₀ by unfold k₀; omega).trans_le hK).trans_le
      ((scale_strict_mono k₀).monotone (Nat.zero_le k))
  have hsub (k : ℕ) (hk : k ∈ range n) : Ioc (X k) (3*X k) ⊆ Ioc L R := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨(hL k).trans hm₁,hm₂.trans (Nat.mul_le_mul_left _
      ((scale_strict_mono k₀).monotone (mem_range.mp hk).le))⟩
  have hsep (k l m : ℕ) (hk : k < l) (hm : m ∈ Ioc (X k) (3*X k))
      (hm' : m ∈ Ioc (X l) (3*X l)) : False := by
    have hle : X (k+1) ≤ X l := (scale_strict_mono k₀).monotone hk
    have hp := hX k
    have hh : X (k+1) = 16*X k := scale_succ k₀ k
    have hnext : 3*X k ≤ X l := by omega
    exact ((mem_Ioc.mp hm').1.not_ge ((mem_Ioc.mp hm).2.trans hnext))
  have hsum (b f : ℕ → ℝ) :
      (∑ m ∈ Ioc L R, z m * b m * f m) =
        a * ∑ k ∈ range n, ∑ m ∈ Ioc (X k) (3*X k), blockProfile p (X k) m * b m * f m := by
    simp only [z,mul_assoc,← mul_sum]
    simp_rw [sum_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [sum_subset (hsub k hk) (fun m _ hm => by
      rw [block_profile_support p (hX k) hm,zero_mul])]
  refine ⟨R,(hL n).trans_le (by unfold R; omega),z,?_,?_,?_,?_,?_⟩
  · intro m
    by_cases hm : ∃ k ∈ range n, m ∈ Ioc (X k) (3*X k)
    · obtain ⟨k,hk,hm⟩ := hm
      have he : (∑ l ∈ range n, blockProfile p (X l) m) = blockProfile p (X k) m := by
        refine sum_eq_single_of_mem k hk fun l _ hl => block_profile_support p (hX l) fun h => ?_
        rcases lt_or_gt_of_ne hl with hlt | hlt
        · exact hsep l k m hlt h hm
        · exact hsep k l m hlt hm h
      dsimp only [z]
      rw [he,abs_mul]
      have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
      calc
        _ ≤ repairAmplitude j * (9/log 2) :=
          mul_le_mul ha (block_profile_bound p (hX k) m) (abs_nonneg _) hA.le
        _ = (1/2:ℝ)^j := by unfold repairAmplitude; field_simp
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    · dsimp only [z]
      rw [sum_eq_zero (fun k hk => block_profile_support p (hX k)
        (fun h => hm ⟨k,hk,h⟩)),mul_zero,abs_zero]
      exact zero_le_one
  · intro m hm
    dsimp only [z]
    rw [sum_eq_zero (fun k hk => block_profile_support p (hX k)
      (fun h => hm (hsub k hk h))),mul_zero]
  · intro i hi m
    dsimp only [z]
    rw [mul_assoc,sum_mul,sum_eq_zero (fun k _ => block_profile_earlier p hi (X k) m),mul_zero]
  · unfold Theta.M
    change (∑ m ∈ Ioc L R, z m * B j m * (m:ℝ)⁻¹) = T
    rw [hsum]
    change T/C*C = T
    exact div_mul_cancel₀ T hC.ne'
  · intro d x hd
    have hx : 0 < x := by have := hd.2.2.1; linarith
    have hroot : 0 < rootFour x := sqrt_pos.mpr (sqrt_pos.mpr hx)
    have hs : 0 < sqrt x := sqrt_pos.mpr hx
    let t := rootFour (2*x)
    have hterm (k : ℕ) : (if (X k:ℝ) ≤ 2*x then rootFour (X k) else 0) =
        if rootFour (X k) ≤ t then rootFour (X k) else 0 := by
      have hiff : (X k:ℝ) ≤ 2*x ↔ rootFour (X k) ≤ t := by
        change (X k:ℝ) ≤ 2*x ↔ sqrt (sqrt (X k)) ≤ sqrt (sqrt (2*x))
        rw [sqrt_le_sqrt_iff (sqrt_nonneg _),sqrt_le_sqrt_iff (by positivity)]
      simp only [hiff]
    have hgeom : (∑ k ∈ range n, if (X k:ℝ) ≤ 2*x then rootFour (X k) else 0) ≤ 2*t := by
      simp_rw [hterm]
      apply truncated_doubling_sum _ (fun _ => sqrt_nonneg _) _ (sqrt_nonneg _)
      intro k
      change 2*rootFour (scale k₀ k) ≤ rootFour (scale k₀ (k+1))
      rw [scale_root,scale_root,← Nat.add_assoc,pow_succ,mul_comm]
    have hR (k : ℕ) : 4*p.M^8 ≤ X k :=
      ((show 4*p.M^8 ≤ k₀ by unfold k₀; omega).trans hK).trans
        ((scale_strict_mono k₀).monotone (Nat.zero_le k))
    unfold D
    rw [hsum,abs_mul]
    change |a| * |∑ k ∈ range n, D (Theta.beta 18480 d) (blockProfile p (X k)) (X k) (3*X k) x| ≤ _
    have hb := (abs_sum_le_sum_abs
      (fun k => D (Theta.beta 18480 d) (blockProfile p (X k)) (X k) (3*X k) x) (range n)).trans
      (sum_le_sum (fun k (_ : k ∈ range n) => normalized_block_delta hGRH p (hX k) (hR k) hd))
    rw [← sum_div,← mul_sum] at hb
    have hbb := hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hgeom.trans (by
        have ht := rootFour_le_two_mul hx.le
        change 2*t ≤ 4*rootFour x
        linarith only [ht])) block_constant_pos.le)
      (mul_nonneg hroot.le hs.le))
    calc
      _ ≤ repairAmplitude j * (blockConstant * (4*rootFour x) / (rootFour x * sqrt x)) :=
        mul_le_mul ha hbb (abs_nonneg _) hA.le
      _ = _ := by
        unfold repairAmplitude repairConstant
        field_simp
        <;> ring

end
end ThetaDyadic

namespace Conjectures.Legendre

open ThetaDyadic in
theorem RedAThetaDyadicAuxiliaryIncrement : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if Nat.mod m q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, Nat.mod (j ^ 2) d = Nat.mod m d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ N : ℕ, ∃ n ≥ max 3 N, ∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), w m = 0) ∧
      (∀ q d : ℕ, 0 < q → 18480 ∣ q → d.Prime → Nat.mod d q = q / 2 - 1 →
        ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
          |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta q d m * H x m| ≤ C / x ^ (3 / 4 : ℝ)) ∧
      let F := fun (d : ℕ) (x : ℝ) =>
        ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m
      ∃ K : ℝ, 0<K ∧ ∀ d : ℕ, d.Prime → Nat.mod d 18480=9239 →
        ∀ x : ℝ, 2≤x → Real.rpow x (1/8 : ℝ) < (d : ℝ) →
          (d : ℝ) < Real.rpow x (3/8 : ℝ)*Real.sqrt (Real.log (2*x)) →
          |F d (2*x) - F d x| ≤ K*(d : ℝ)^2 / x^(3/4 : ℝ)) := by
  classical
  change GRH → _
  intro hGRH
  obtain ⟨B,hb,hcov,horder⟩ := Theta.indexed
  obtain ⟨u,hu,hw,ht,hD⟩ := enhanced_realize repair_constant_pos.le
    (build_enhanced_repair hGRH horder) hb
  let w (m : ℕ) := 1+u m
  have hwsub (m : ℕ) : w m - 1 = u m := by unfold w; ring
  have hI (n : ℕ) : Icc 1 n = Ioc 0 n := by
    ext m
    simp only [mem_Icc,mem_Ioc]
    omega
  refine ⟨w,?_,?_,?_,?_⟩
  · intro m
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hu m)
    exact ⟨by unfold w; linarith only [h₁],by unfold w; linarith only [h₂]⟩
  · intro N
    obtain ⟨n,hn,hnw⟩ := hw N
    exact ⟨n,hn,fun m hm => by unfold w; rw [hnw m hm,add_neg_cancel]⟩
  · intro q d hq hdiv hd hdq
    obtain ⟨i,hi⟩ := hcov q d ⟨hq,hdiv,hd,hdq⟩
    obtain ⟨C,hC,hCi⟩ := ht i
    refine ⟨C,hC,fun x hx => ?_⟩
    change |∑ m ∈ Icc 1 ⌊x⌋₊, (w m - 1) * Theta.beta q d m * Theta.H x m| ≤ _
    simpa only [hi,Theta.T,← hI,← hwsub] using hCi x hx
  · let K := 2*repairConstant+2*windowConstant
    have hK : 0 < K := by
      unfold K
      have := repair_constant_pos
      have := window_constant_pos
      positivity
    refine ⟨K,hK,fun d hd hdm x hx hxd hdmax => ?_⟩
    have hx₀ : 0 < x := by linarith
    have hmid : Middle d x := ⟨hd,hdm,hx,hxd,hdmax⟩
    have hd' : x^(1/4:ℝ) ≤ (d:ℝ)^2 := by
      rw [show (1/4:ℝ) = (1/8:ℝ)*(2:ℕ) by norm_num,Real.rpow_mul_natCast hx₀.le]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) hxd.le _
    have hcomp : K/Real.sqrt x ≤ K*(d:ℝ)^2 / x^(3/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,div_le_div_iff₀ (by positivity) (by positivity)]
      have he : (x^(3/4:ℝ))*K = (x^(1/4:ℝ))*K*x^(1/2:ℝ) := by
        rw [mul_right_comm,← Real.rpow_add hx₀]
        norm_num
      rw [mul_comm K,he]
      have hm := mul_le_mul_of_nonneg_right hd' hK.le
      rw [mul_comm ((d:ℝ)^2) K] at hm
      exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx₀.le _)
    have h := (hD d x hmid).trans hcomp
    change |(∑ m ∈ Icc 1 ⌊2*x⌋₊, (w m - 1) * Theta.beta 18480 d m * Theta.H (2*x) m) -
      (∑ m ∈ Icc 1 ⌊x⌋₊, (w m - 1) * Theta.beta 18480 d m * Theta.H x m)| ≤ _
    simpa only [Theta.T,← hI,← hwsub] using h

end Conjectures.Legendre

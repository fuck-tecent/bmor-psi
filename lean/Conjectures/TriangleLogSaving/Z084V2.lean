import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   The remaining proof uses annular summation and the packing of the windows. -/
open Finset

noncomputable section
namespace ZetaLocalPack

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




lemma total_bound {Y T : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ} (hS : good Y S)
    (ht : 0 ≤ T) (hts : ∀ y ∈ S, y ≤ T) :
    ∑ y ∈ S, wt y ≤ 200 * T * Real.log Y := by
  by_cases hs : S.Nonempty
  · have hT : 10 ≤ T := by
      obtain ⟨y, hy⟩ := hs
      exact (hS y hy).1.trans (hts y hy)
    let N := ⌊T⌋₊ + 1
    have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range N := fun y hy =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hts y hy)))
    rw [← sum_fiberwise_of_maps_to hm]
    calc
      _ ≤ ∑ _i ∈ range N, 100 * Real.log Y := by
        apply sum_le_sum
        intro i _
        apply unit_bound hY (hS.subset (filter_subset _ _)) (i : ℝ)
        intro y hy
        obtain ⟨hy, hiy⟩ := mem_filter.mp hy
        rw [← hiy]
        exact ⟨Nat.floor_le (by linarith [(hS y hy).1]), (Nat.lt_floor_add_one y).le⟩
      _ = (N : ℝ) * (100 * Real.log Y) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 200 * T * Real.log Y := by
        have hn : (N : ℝ) ≤ 2 * T := by
          unfold N
          push_cast
          linarith [Nat.floor_le ht]
        linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ Real.log Y by linarith)]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact mul_nonneg (by positivity) (by linarith)

lemma pseries (N : ℕ) : ∑ i ∈ range N, (1 : ℝ) / (1 + (i : ℝ)^2) ≤ 4 := by
  let g := fun n : ℕ => 4 / ((n : ℝ) + 1)
  have h (i : ℕ) : 1 / (1 + (i : ℝ)^2) ≤ g i - g (i + 1) := by
    unfold g
    push_cast
    field_simp
    nlinarith [sq_nonneg ((i : ℝ) - 1 / 2)]
  refine (sum_le_sum fun i (_ : i ∈ range N) => h i).trans ?_
  rw [sum_range_sub' g]
  have hn : 0 ≤ g N := by unfold g; positivity
  have h0 : g 0 = 4 := by norm_num [g]
  linarith

lemma shell_bound {Y : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ} (hS : good Y S)
    (y : ℝ) (i : ℕ) :
    ∑ z ∈ S.filter (fun z => ⌊|y-z|⌋₊ = i), wt z ≤ 200 * Real.log Y := by
  let U := S.filter (fun z => ⌊|y-z|⌋₊ = i)
  have hU : good Y U := hS.subset (filter_subset _ _)
  have hr (z : ℝ) (hz : z ∈ U) :
      (i : ℝ) ≤ |y-z| ∧ |y-z| < (i : ℝ) + 1 := by
    rw [← (mem_filter.mp hz).2]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hleft : ∑ z ∈ U.filter (fun z => z ≤ y), wt z ≤ 100 * Real.log Y := by
    apply unit_bound hY (hU.subset (filter_subset _ _)) (y - i - 1)
    intro z hz
    obtain ⟨hz, hzy⟩ := mem_filter.mp hz
    have h := hr z hz
    rw [abs_of_nonneg (sub_nonneg.mpr hzy)] at h
    constructor <;> linarith
  have hright : ∑ z ∈ U.filter (fun z => ¬ z ≤ y), wt z ≤ 100 * Real.log Y := by
    apply unit_bound hY (hU.subset (filter_subset _ _)) (y + i)
    intro z hz
    obtain ⟨hz, hzy⟩ := mem_filter.mp hz
    have h := hr z hz
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hzy))] at h
    constructor <;> linarith
  change ∑ z ∈ U, wt z ≤ _
  rw [← sum_filter_add_sum_filter_not U (fun z => z ≤ y) wt]
  linarith

lemma row_bound {Y A : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ} (hS : good Y S)
    (hA : 0 < A) (κ : ℝ → ℂ) (hκ : ∀ d, ‖κ d‖ ≤ A / (1 + d^2)) (y : ℝ) :
    ∑ z ∈ S, wt z * ‖κ (y-z)‖ ≤ 800 * A * Real.log Y := by
  let N := S.sup (fun z => ⌊|y-z|⌋₊) + 1
  have hm : ∀ z ∈ S, ⌊|y-z|⌋₊ ∈ range N := fun z hz =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun z => ⌊|y-z|⌋₊) hz))
  have hY0 : 0 ≤ Real.log Y := by linarith
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ range N, (200 * Real.log Y * A) * (1 / (1 + (i : ℝ)^2)) := by
      apply sum_le_sum
      intro i _
      let U := S.filter (fun z => ⌊|y-z|⌋₊ = i)
      calc
        _ ≤ ∑ z ∈ U, wt z * (A / (1 + (i : ℝ)^2)) := by
          apply sum_le_sum
          intro z hz
          have hi : (i : ℝ) ≤ |y-z| := by
            rw [← (mem_filter.mp hz).2]
            exact Nat.floor_le (abs_nonneg _)
          have hs : (i : ℝ)^2 ≤ (y-z)^2 :=
            (pow_le_pow_left₀ (by positivity) hi 2).trans_eq (sq_abs _)
          exact mul_le_mul_of_nonneg_left ((hκ _).trans
            (div_le_div_of_nonneg_left hA.le (by positivity) (by linarith))) (wt_nonneg z)
        _ = (∑ z ∈ U, wt z) * (A / (1 + (i : ℝ)^2)) := by rw [sum_mul]
        _ ≤ (200 * Real.log Y) * (A / (1 + (i : ℝ)^2)) :=
          mul_le_mul_of_nonneg_right (shell_bound hY hS y i) (by positivity)
        _ = _ := by ring
    _ ≤ 800 * A * Real.log Y := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (pseries N) (show 0 ≤ 200 * Real.log Y * A by positivity)]



lemma overlap {M : ℕ} (t : Fin M → ℝ) {c : ℝ} (hc : 1 ≤ c)
    (ht : ∀ j, 10 ≤ t j) (hs : ∀ i j, i < j → t i + c * Real.sqrt (t i)/2 ≤ t j)
    (U : Finset (Fin M)) (y : ℝ)
    (hu : ∀ i ∈ U, t i ≤ y ∧ y ≤ t i + c * Real.sqrt (t i)) :
    U.card ≤ 2 := by
  by_cases h : U.Nonempty
  · let i := U.min' h
    have hi : i ∈ U := min'_mem U h
    have hival (j : Fin M) (hj : j ∈ U) :
        j.val = i.val ∨ j.val = i.val + 1 := by
      have hle : i ≤ j := min'_le U j hj
      by_contra hne
      have hgap : i.val + 1 < j.val := by omega
      let k : Fin M := ⟨i.val + 1, lt_trans hgap j.isLt⟩
      have h₁ := hs i k (show i.val < i.val + 1 from Nat.lt_succ_self _)
      have h₂ := hs k j hgap
      have hc0 : 0 < c := by linarith
      have hi0 : 0 < t i := by linarith [ht i]
      have hlt : t i < t k := by
        linarith [show 0 < c * Real.sqrt (t i) by positivity]
      have hlt' := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hi0.le hlt) hc0
      linarith [(hu i hi).2, (hu j hj).1]
    refine le_trans (card_le_card_of_injOn Fin.val
      (t := ({i.val, i.val + 1} : Finset ℕ)) ?_ ?_) card_le_two
    · intro j hj
      simpa only [mem_coe, mem_insert, mem_singleton] using hival j hj
    · exact Fin.val_injective.injOn
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    norm_num

lemma threshold {Y : ℝ} (hy : Real.exp 10 ≤ Y) : 32 ≤ Y / Real.log Y ^ 2 := by
  have hy0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hl : 10 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy
  have he : (3200 : ℝ) ≤ Real.exp 10 := by
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      _ ≤ (5 / 2 : ℝ) ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he1 _
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  let x := (Real.log Y - 10) / 2
  have hx : Real.log Y / 10 ≤ Real.exp x := by
    have h := Real.add_one_le_exp x
    unfold x at h
    linarith
  have hh : Real.exp 10 * Real.exp x^2 = Y := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show 10 + (x+x) = Real.log Y by unfold x; ring,
      Real.exp_log hy0]
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < Real.log Y) 2)]
  calc
    _ = 3200 * (Real.log Y / 10)^2 := by ring
    _ ≤ Real.exp 10 * Real.exp x^2 :=
      mul_le_mul he (pow_le_pow_left₀ (by linarith) hx 2) (sq_nonneg _) (Real.exp_pos _).le
    _ = Y := hh

lemma threshold_use {Y T c t y : ℝ} (hy : Real.exp 10 ≤ Y) (hc : c ≤ 4)
    (ht : 10 ≤ t) (hty : t ≤ y) (hyt : y ≤ T) (hd : Y / Real.log Y ^ 2 ≤ t + c * Real.sqrt t) :
    Y / Real.log Y ^ 2 ≤ 2 * T := by
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg t)
  by_cases h : 16 ≤ t
  · have hr : 4 ≤ Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
    nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hr)]
  · have hr : Real.sqrt t < 4 := by nlinarith
    linarith [threshold hy]



lemma packed_mass {M : ℕ} (U : Finset (Fin M)) (I : Fin M → Finset ℝ) (S : Finset ℝ)
    (hsub : ∀ j, I j ⊆ S) (hh : ∀ y, (U.filter (fun j => y ∈ I j)).card ≤ 2) :
    (∑ j ∈ U, ∑ y ∈ I j, wt y) ≤ 2 * ∑ y ∈ S, wt y := by
  classical
  have hi (j : Fin M) : S.filter (fun y => y ∈ I j) = I j := by
    ext y
    exact mem_filter.trans ⟨And.right, fun hy => ⟨hsub j hy, hy⟩⟩
  calc
    _ = ∑ j ∈ U, ∑ y ∈ S, if y ∈ I j then wt y else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, hi]
    _ = ∑ y ∈ S, ∑ j ∈ U, if y ∈ I j then wt y else 0 := sum_comm
    _ ≤ 2 * ∑ y ∈ S, wt y := by
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh y) (wt_nonneg _)

lemma total_pair {M : ℕ} {S : Finset ℝ} {Y T A : ℝ}
    (hY : 6 ≤ Real.log Y) (hS : good Y S) (hT : 0 ≤ T)
    (hST : ∀ y ∈ S, y ≤ T) (hA : 0 < A)
    (κ : ℝ → ℂ) (hκ : ∀ d, ‖κ d‖ ≤ A / (1 + d^2))
    (U : Finset (Fin M)) (I : Fin M → Finset ℝ)
    (hsub : ∀ j, I j ⊆ S) (hh : ∀ y, (U.filter (fun j => y ∈ I j)).card ≤ 2) :
    (∑ j ∈ U, ∑ y ∈ I j, ∑ z ∈ I j, wt y * wt z * ‖κ (y-z)‖) ≤
      320000 * A * T * Real.log Y ^ 2 := by
  have hlog : 0 ≤ Real.log Y := by linarith
  calc
    _ ≤ ∑ j ∈ U, ∑ y ∈ I j, wt y * (800 * A * Real.log Y) := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro y _
      simp_rw [mul_assoc (wt y)]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_bound hY (hS.subset (hsub j)) hA κ hκ y) (wt_nonneg _)
    _ = (∑ j ∈ U, ∑ y ∈ I j, wt y) * (800 * A * Real.log Y) := by
      simp_rw [sum_mul]
    _ ≤ (2 * (200 * T * Real.log Y)) * (800 * A * Real.log Y) :=
      mul_le_mul_of_nonneg_right ((packed_mass U I S hsub hh).trans
        (mul_le_mul_of_nonneg_left (total_bound hY hS hT hST) (by norm_num))) (by positivity)
    _ = _ := by ring

end ZetaLocalPack
end
open ZetaLocalPack

set_option maxHeartbeats 800000 in
theorem Conjectures.TriangleLogSaving.Z084V2 : RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
∀ (Y T₁ T₂ c : ℝ) (M : ℕ) (t : Fin M → ℝ) (κ : ℝ → ℂ),
 Real.exp 6 ≤ Y → 0 ≤ T₁ → T₁ < T₂ → T₂ ≤ Y → 1 ≤ c → c ≤ 4 →
 (∀ d : ℝ, ‖κ d‖ ≤ A/(1+d^2)) →
 let D := Y/Real.log Y^2
 let l : Fin M → ℝ := fun j => c*Real.sqrt (t j)
 (∀ j, 10 ≤ t j) → (∀ i j, i < j → t i + l i/2 ≤ t j) →
 ∀ Γ : Finset ℝ, full (Set.Ioc T₁ T₂) Γ →
 let I : Fin M → Finset ℝ := fun j => Γ.filter (fun y => t j ≤ y ∧ y ≤ t j+l j)
 (∑ j ∈ Finset.univ.filter (fun j => D ≤ t j+l j),
   ∑ y ∈ I j, ∑ z ∈ I j, ((mult y*mult z:ℕ):ℝ)*‖κ (y-z)‖)
 ≤ (if D ≤ 2*T₂ then C*T₂*Real.log Y^2 else 0) +
   (if Y < Real.exp 10 then C else 0) := by
  classical
  intro _ ρ mult full A hA
  let C := 320000 * A * (1 + 100 * Real.exp 10)
  have hc0 : 0 < C := by unfold C; positivity
  refine ⟨C, hc0, ?_⟩
  intro Y T₁ T₂ c M t κ hY h₁ h₁₂ h₂ hc hc4 hκ D l ht hs Γ hg I
  let S := Γ.filter (fun y => 10 ≤ y)
  let U := univ.filter (fun j => D ≤ t j + l j)
  have hT : 0 ≤ T₂ := le_trans h₁ h₁₂.le
  have hlog : 6 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hY
  have hlog0 : 0 ≤ Real.log Y := by linarith
  have hS : good Y S := by
    intro y hy
    obtain ⟨hγ, hy10⟩ := mem_filter.mp hy
    obtain ⟨hmem, hmult⟩ := (hg y).mp hγ
    exact ⟨hy10, hmem.2.trans h₂, zero_of_mult hmult⟩
  have hST : ∀ y ∈ S, y ≤ T₂ := by
    intro y hy
    exact ((hg y).mp (mem_filter.mp hy).1).1.2
  have hsub (j : Fin M) : I j ⊆ S := by
    intro y hy
    obtain ⟨hγ, hyj, _⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hγ, (ht j).trans hyj⟩
  have hh (y : ℝ) : (U.filter (fun j => y ∈ I j)).card ≤ 2 := by
    apply overlap t hc ht hs _ y
    intro j hj
    exact (mem_filter.mp (mem_filter.mp hj).2).2
  simp only [Nat.cast_mul]
  change (∑ j ∈ U, ∑ y ∈ I j, ∑ z ∈ I j, wt y * wt z * ‖κ (y-z)‖) ≤ _
  have hmain := total_pair hlog hS hT hST hA κ hκ U I hsub hh
  by_cases hd : D ≤ 2 * T₂
  · rw [ite_eq_left hd]
    have hC : 320000 * A ≤ C := by
      unfold C
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hT) (sq_nonneg (Real.log Y))
    exact (hmain.trans hx).trans (le_add_of_nonneg_right (by split <;> positivity))
  · rw [ite_eq_right hd, zero_add]
    by_cases hyl : Y < Real.exp 10
    · rw [ite_eq_left hyl]
      have hl : Real.log Y ≤ 10 := by
        simpa only [Real.log_exp] using Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hY) hyl.le
      have hsq : Real.log Y ^ 2 ≤ 100 := by nlinarith
      have hd' := mul_le_mul (h₂.trans hyl.le) hsq (sq_nonneg _) (Real.exp_pos 10).le
      refine hmain.trans ?_
      unfold C
      rw [mul_assoc (320000 * A) T₂]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    · rw [ite_eq_right hyl]
      have hempty (j : Fin M) (hj : j ∈ U) : I j = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        exact hd (threshold_use (le_of_not_gt hyl) hc4 (ht j) (mem_filter.mp hy).2.1
          (hST y (hsub j hy)) (mem_filter.mp hj).2)
      refine le_of_eq (sum_eq_zero ?_)
      intro j hj
      rw [hempty j hj, sum_empty]


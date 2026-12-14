import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailSelberg

/- Use the difference of two nonzero point masses in the Selberg estimate.
Positivity then controls the von Mangoldt mass in a single residue class.
Establish analogous initial sum and residue estimates for Vaughan's remainder
by counting small divisors. A common envelope costs only p^(1/1000). -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

lemma psi_le (Y : ℕ) : (∑ n ∈ Icc 1 Y, Λ n) ≤ 10 * Y := by
  have he := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg Y)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at he
  have hl : Real.log 4 + 4 ≤ 10 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le 1))
    (fun _ _ _ => vonMangoldt_nonneg)).trans (he.trans (mul_le_mul_of_nonneg_right hl (by positivity)))

lemma grid_real (Y : ℕ) (a b : ArithmeticFunction ℝ) :
    ∑ n ∈ Icc 1 Y, (a*b) n =
    ∑ d ∈ Icc 1 Y, a d * ∑ m ∈ Icc 1 (Y/d), b m := by
  simp only [ArithmeticFunction.mul_apply, mul_sum]
  exact divisors_grid Y fun d m => a d * b m

lemma log_grid (Y : ℕ) :
    (∑ d ∈ Icc 1 Y, Λ d * (↑(Y/d):ℝ)) ≤ Y * Real.log (Y:ℝ) := by
  have he := grid_real Y Λ (ζ : ArithmeticFunction ℝ)
  rw [vonMangoldt_mul_zeta] at he
  calc
    _ = ∑ n ∈ Icc 1 Y, ArithmeticFunction.log n := by
      rw [he]
      refine sum_congr rfl fun d _ => ?_
      have hs : ∑ m ∈ Icc 1 (Y/d), (ζ : ArithmeticFunction ℝ) m =
          ∑ _m ∈ Icc 1 (Y/d), (1:ℝ) := by
        refine sum_congr rfl fun m hm => ?_
        have hm' : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hm).1
        simp [hm']
      rw [hs]
      simp [Nat.card_Icc]
    _ ≤ ∑ _n ∈ Icc 1 Y, Real.log (Y:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_Icc.mp hn).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp hn).2)
    _ = _ := by simp [Nat.card_Icc]

lemma self_conv_nonneg (n : ℕ) : 0 ≤ (Λ*Λ) n := by
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

lemma d_lambda_lower (n : ℕ) : Λ n * Real.log n ≤ twiceΛ n := by
  rw [twiceΛ,add_apply,logD_apply]
  exact le_add_of_nonneg_right (self_conv_nonneg _)

lemma twice_nonneg (n : ℕ) : 0 ≤ twiceΛ n :=
  (mul_nonneg vonMangoldt_nonneg (log_pos_nat _)).trans (d_lambda_lower n)

lemma twice_total (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, twiceΛ n) ≤ 20 * Y * Real.log Y := by
  simp only [twiceΛ, add_apply, logD_apply, sum_add_distrib]
  rw [grid_real]
  have h₁ : ∑ n ∈ Icc 1 Y, Λ n * Real.log (n:ℝ) ≤ 10 * Y * Real.log Y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (psi_le Y) (log_pos_nat Y))
    rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast hn')) vonMangoldt_nonneg
  have h₂ : ∑ d ∈ Icc 1 Y, Λ d * ∑ m ∈ Icc 1 (Y/d), Λ m ≤ 10 * (Y * Real.log Y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (log_grid Y) (by norm_num : (0:ℝ) ≤ 10))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_left_comm 10]
    exact mul_le_mul_of_nonneg_left (psi_le _) vonMangoldt_nonneg
  linarith

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def row (Y : ℕ) (a : ZMod p) (w : ℕ → ℝ) :=
  ∑ n ∈ (Icc 1 Y).filter (fun n : ℕ => (n : ZMod p) = a), w n

noncomputable def point (a x : ZMod p) : ℂ := if x = a then 1 else 0

lemma point_center {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    Centered (fun x => point a x - point b x) 2 := by
  constructor
  · simp [point, ha.symm,hb.symm]
  · simp [point, sum_sub_distrib]
  · apply le_trans (sum_le_sum (fun x _ => norm_sub_le (point a x) (point b x)))
    rw [sum_add_distrib]
    have eq (a : ZMod p) : (∑ x, ‖point a x‖) = 1 := by
      simp [point,apply_ite norm]
    norm_num [eq]

lemma point_sum (a : ZMod p) (Y : ℕ) (f : ArithmeticFunction ℝ) :
    S Y f (fun n => point a n) = (row Y a f : ℂ) := by
  simp only [S,row,point,sum_filter,Complex.ofReal_sum,apply_ite Complex.ofReal,
    mul_ite,mul_one,mul_zero, Complex.ofReal_zero]

lemma row_compare {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {Y : ℕ} (hY : p^3 ≤ Y) :
    row Y a twiceΛ - row Y b twiceΛ ≤ 160 * Y / p * (L p)^3 := by
  have hh := selberg (point_center ha hb) hY
  have he : S Y twiceΛ (fun n => point a n - point b n) =
      ((row Y a twiceΛ - row Y b twiceΛ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, ← point_sum, ← point_sum]
    simp only [S,mul_sub,sum_sub_distrib]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hh
  apply (le_abs_self _).trans
  convert hh using 1
  norm_num

lemma row_twice {a : ZMod p} (ha : a ≠ 0) {Y : ℕ} (hY : p^3 ≤ Y) :
    row Y a twiceΛ ≤ (40 * Y / p) * Real.log Y + 160 * Y / p * L p ^ 3 := by
  have h1 : ∑ b ∈ (univ.erase (0:ZMod p)), (row Y a twiceΛ - 160*Y/p * L p^3)
        ≤ ∑ b ∈ univ.erase (0:ZMod p), row Y b twiceΛ := by
    refine sum_le_sum fun b hb => ?_
    linarith [row_compare ha (mem_erase.mp hb).1 hY]
  have h2 : (∑ b ∈ univ.erase (0:ZMod p), row Y b twiceΛ) ≤ 20 * Y * Real.log Y := by
    apply le_trans (sum_le_univ_sum_of_nonneg (fun b => show 0 ≤ row Y b twiceΛ from
      sum_nonneg fun _ _ => twice_nonneg _))
    simp only [row,sum_fiberwise]
    exact twice_total Y
  have hp := (Fact.out : p.Prime).two_le
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have h3 := h1.trans h2
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one] at h3
  rw [← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (p:ℝ)-1)
  apply h3.trans
  calc
    _ = ((p:ℝ)/2) * (40 * Y / p * Real.log Y) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (log_pos_nat Y))

end

section

variable {p : ℕ} [Fact p.Prime]

lemma large_log {Y : ℕ} (hY : p^3 ≤ Y) : 1 ≤ Real.log (Y:ℝ) := by
  have h : 2^3 ≤ Y := (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans hY
  have h' : 8 ≤ (Y:ℝ) := by exact_mod_cast (show 8 ≤ Y by omega)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma above_root {Y n : ℕ} (hY : p^3 ≤ Y) (hn : Y / p < n) :
    Λ n * Real.log Y ≤ 2 * twiceΛ n := by
  have hp := (Fact.out : p.Prime).pos
  have hnp := (Nat.div_lt_iff_lt_mul hp).mp hn
  have hs : p * p ≤ Y :=
    le_trans (Nat.le_mul_of_pos_right _ hp) (by simpa [pow_succ] using hY)
  have hpn : p < n := Nat.lt_of_mul_lt_mul_right (hs.trans_lt hnp)
  have hsq : Y ≤ n^2 := hnp.le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ hpn.le)
  have hy := (pow_pos hp 3).trans_le hY
  have hl := Real.log_le_log (by positivity : (0:ℝ) < Y)
    (show (Y:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hsq)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [mul_le_mul_of_nonneg_left hl (vonMangoldt_nonneg (n := n)), d_lambda_lower n]

lemma row_large {a : ZMod p} (ha : a ≠ 0) {Y : ℕ} (hY : p^3 ≤ Y) :
    row Y a Λ ≤ 410 * L p ^ 3 * (Y / (p:ℝ)) := by
  let s := (Icc 1 Y).filter (fun n : ℕ => (n:ZMod p) = a)
  let t := fun n : ℕ => n ≤ Y/p
  have hp := (Fact.out : p.Prime).pos
  have hL := large_log hY
  have hL' := one_le_pow₀ (L_ge_one p) (n := 3)
  have hs : ∑ n ∈ s with t n, Λ n ≤ 10 * (Y / (p:ℝ)) := by
    apply le_trans _ ((psi_le (Y/p)).trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h₁).1).1,h₂⟩
  have ht : (∑ n ∈ s with ¬t n, Λ n) * Real.log Y ≤ 2 * row Y a twiceΛ := by
    rw [sum_mul]
    calc
      _ ≤ ∑ n ∈ s with ¬t n, 2 * twiceΛ n :=
        sum_le_sum fun n hn => above_root hY (lt_of_not_ge (mem_filter.mp hn).2)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => twice_nonneg _) (by norm_num)
  change ∑ n ∈ s, Λ n ≤ _
  rw [← sum_filter_add_sum_filter_not s t]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log (Y:ℝ))
  rw [add_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right hs (log_pos_nat Y))
    (ht.trans (mul_le_mul_of_nonneg_left (row_twice ha hY) (by norm_num)))).trans
  have hl₀ := mul_le_mul_of_nonneg_right hL' (log_pos_nat Y)
  have hl₁ := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ L p ^ 3)
  have h₀ := mul_le_mul_of_nonneg_right hl₀ (show 0 ≤ Y / (p:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hl₁ (show 0 ≤ Y / (p:ℝ) by positivity)
  simp only [div_eq_mul_inv] at h₀ h₁ ⊢
  linarith

lemma row_one (Y : ℕ) (a : ZMod p) : row Y a (fun _ => 1) ≤ 1 + Y / (p:ℝ) := by
  have hh := residue_unweighted (g := fun x => if x = a then 1 else 0) (P:=1)
    (by intro x; split <;> norm_num) (by simp) Y
  simpa only [row, sum_filter,one_mul] using hh

lemma row_lambda (Y : ℕ) {a : ZMod p} (ha : a ≠ 0) :
    row Y a Λ ≤ 410 * L p^3 * (1 + Y / (p:ℝ)) := by
  have h1 := one_le_pow₀ (L_ge_one p) (n := 3)
  by_cases hY : p^3 ≤ Y
  · exact (row_large ha hY).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_one Y a) (by positivity : 0 ≤ 410 * L p^3))
  simp only [row,mul_sum,mul_one]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,hn'⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hl := Real.log_le_log (by positivity : (0:ℝ) < n) (show (n:ℝ) ≤ (p:ℝ)^3 by
    exact_mod_cast hn'.trans (not_le.mp hY).le)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hcmp : L p ≤ L p ^ 3 := le_self_pow₀ (L_ge_one p) (by norm_num)
  have hll : Real.log (p:ℝ) ≤ L p := le_add_of_nonneg_left zero_le_one
  linarith [vonMangoldt_le_log (n:=n)]

end

lemma cut_value (f : ArithmeticFunction ℝ) (u n : ℕ) :
    headPart u f n = if n ≤ u then f n else 0 := rfl

lemma rem_zero {u n : ℕ} (hn : n ≤ u) : remPart u n = 0 := by
  rw [remPart, sub_apply, sub_eq_zero, ← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply, coe_mul_zeta_apply]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨he,hne⟩ := Nat.mem_divisors.mp hd
  simp only [cut_value, ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) he).trans hn)]

lemma rem_bound (u n : ℕ) (hu : 1 ≤ u) :
    |remPart u n| ≤ ∑ d ∈ n.divisors, (if d ≤ u then (1:ℝ) else 0) := by
  by_cases hn : n ≤ u
  · rw [rem_zero hn,abs_zero]
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have h : n ≠ 1 := by omega
  rw [remPart, sub_apply, ArithmeticFunction.one_apply, ite_eq_right h, zero_sub, abs_neg, coe_mul_zeta_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => ?_
  rw [cut_value]
  split
  · rw [ArithmeticFunction.intCoe_apply]
    exact_mod_cast (abs_moebius_le_one (n:=d))
  · exact (abs_zero).le

lemma rem_card (u n : ℕ) (hu : 1 ≤ u) : |remPart u n| ≤ (n.divisors.card:ℝ) := by
  apply (rem_bound u n hu).trans
  apply (sum_le_card_nsmul _ _ 1 (by intro i _; split <;> norm_num)).trans
  simp

lemma rem_grid (u Y : ℕ) (hu : 1 ≤ u) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    (∑ n ∈ Icc 1 Y, |remPart u n| * w n) ≤
    ∑ d ∈ Icc 1 u, ∑ m ∈ Icc 1 (Y/d), w (d*m) := by
  let f := fun d m : ℕ => if d ≤ u then w (d*m) else 0
  calc
    _ ≤ ∑ n ∈ Icc 1 Y, ∑ z ∈ n.divisorsAntidiagonal, f z.1 z.2 := by
      refine sum_le_sum fun n hn => ?_
      apply (mul_le_mul_of_nonneg_right (rem_bound u n hu) (hw n)).trans
      rw [sum_mul]
      apply le_of_eq
      symm
      refine sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨he,h⟩ := Nat.mem_divisorsAntidiagonal.mp hz
        exact Nat.mem_divisors.mpr ⟨⟨z.2,he.symm⟩,h⟩
      · rintro ⟨d,m⟩ hz ⟨d',m'⟩ hz' (e : d = d')
        subst d'
        have hb : d*m = n := (Nat.mem_divisorsAntidiagonal.mp hz).1
        have hb' : d*m' = n := (Nat.mem_divisorsAntidiagonal.mp hz').1
        have hdp : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul
          (hb.symm ▸ (Nat.mem_divisorsAntidiagonal.mp hz).2 : d*m ≠ 0))
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hdp (hb.trans hb'.symm))
      · intro d hd
        obtain ⟨⟨m,h⟩,hne⟩ := Nat.mem_divisors.mp hd
        exact ⟨(d,m),Nat.mem_divisorsAntidiagonal.mpr ⟨h.symm,hne⟩,rfl⟩
      · intro z hz
        simp [f,(Nat.mem_divisorsAntidiagonal.mp hz).1,ite_mul]
    _ ≤ _ := by
      rw [divisors_grid Y f]
      simp only [f,← ite_sum_zero, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => sum_nonneg fun _ _ => hw _)
      intro d hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩

section

variable {p : ℕ} [Fact p.Prime] {u : ℕ}

omit [Fact p.Prime] in
lemma small_inv (hu : 1 ≤ u) (hup : u ≤ p) :
    (∑ d ∈ Icc 1 u, (1:ℝ) / d) ≤ 2 * L p := by
  apply (i_harmonic _).trans
  have h := Real.log_le_log (by positivity : (0:ℝ) < u) (show (u:ℝ) ≤ p by exact_mod_cast hup)
  unfold L
  linarith [log_pos_nat p]

omit [Fact p.Prime] in
lemma rem_total (hu : 1 ≤ u) (hup : u ≤ p) (Y : ℕ) :
    (∑ n ∈ Icc 1 Y, |remPart u n|) ≤ 2 * L p * Y := by
  have hh := rem_grid u Y hu (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one,sum_const,Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul] at hh
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (small_inv hu hup) (Nat.cast_nonneg Y))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact Nat.cast_div_le

lemma nat_unit {d : ℕ} (hd : 1 ≤ d) (hd' : d < p) : (d:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hd'.not_ge (Nat.le_of_dvd hd h)

lemma rem_row_long (hu : 1 ≤ u) (hup : u < p) (a : ZMod p) {Y : ℕ} (hY : p^2 ≤ Y) :
    row Y a (fun n => |remPart u n|) ≤ 4 * L p * (Y / (p:ℝ)) := by
  have hp := (Fact.out : p.Prime).pos
  have hh := rem_grid u Y hu (fun n => if (n:ZMod p) = a then 1 else 0)
    (by intro n; split <;> norm_num)
  simp only [mul_ite,mul_one,mul_zero,Nat.cast_mul] at hh
  rw [row,sum_filter]
  apply hh.trans
  calc
    _ ≤ ∑ d ∈ Icc 1 u, 2 * (1 / (d:ℝ)) * (Y / (p:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      have hd0 := nat_unit hd (hd'.trans_lt hup)
      have hr := row_one (Y/d) ((d:ZMod p)⁻¹*a)
      have heq (m : ZMod p) : m = (d:ZMod p)⁻¹ * a ↔ (d:ZMod p) * m = a := by
        constructor
        · rintro rfl
          exact mul_inv_cancel_left₀ hd0 a
        · intro h
          rw [← h,inv_mul_cancel_left₀ hd0]
      simp only [row,sum_filter,heq] at hr
      apply hr.trans
      have hYd : (d:ℝ) * p ≤ Y := by
        exact_mod_cast (Nat.mul_le_mul_right p (hd'.trans hup.le)).trans (by rwa [← sq])
      have hon : 1 ≤ (Y:ℝ) / d / p := by
        rw [le_div_iff₀ (by positivity : (0:ℝ)<p),le_div_iff₀ (by positivity : (0:ℝ)<d)]
        simpa [mul_comm] using hYd
      apply (add_le_add hon (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg p))).trans
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (small_inv hu hup.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
          (by ring)) (by positivity)

end

structure Regular (p : ℕ) [Fact p.Prime] (H : ℝ) (w : ℕ → ℝ) : Prop where
  total : ∀ Y : ℕ, (∑ n ∈ Icc 1 Y, |w n|) ≤ H * Y
  classes : ∀ (Y : ℕ) (a : ZMod p), a ≠ 0 → row Y a (fun n => |w n|) ≤ H * (1 + Y / (p:ℝ))

section
variable {p : ℕ} [Fact p.Prime] {H : ℝ}

lemma Regular.mono {w v : ℕ → ℝ} (h : Regular p H w) (hv : ∀ n, |v n| ≤ |w n|) :
    Regular p H v := by
  constructor
  · exact fun Y => le_trans (sum_le_sum fun n _ => hv n) (h.total Y)
  · exact fun Y a ha => le_trans (sum_le_sum fun n _ => hv n) (h.classes Y a ha)

structure Envelope (p : ℕ) (H : ℝ) : Prop where
  logs : 410 * L p ^ 3 ≤ H
  divs : ∀ n : ℕ, 1 ≤ n → n ≤ p^2 → (n.divisors.card:ℝ) ≤ H

namespace Envelope

omit [Fact p.Prime] in
lemma high (h : Envelope p H) : 410 * L p ≤ H :=
  le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (L_ge_one p) (by norm_num : (3:ℕ) ≠ 0))
      (by norm_num)) h.logs

omit [Fact p.Prime] in
lemma at_least (h : Envelope p H) : 410 ≤ H := by
  linarith [h.high,L_ge_one p]

lemma lamb (h : Envelope p H) : Regular p H Λ := by
  constructor
  · intro Y
    simp only [abs_of_nonneg (vonMangoldt_nonneg (n:=_))]
    exact (psi_le Y).trans (mul_le_mul_of_nonneg_right (by linarith [h.at_least]) (by positivity))
  · intro Y a ha
    simp only [abs_of_nonneg (vonMangoldt_nonneg (n:=_))]
    exact (row_lambda Y ha).trans (mul_le_mul_of_nonneg_right h.logs (by positivity))

lemma far (h : Envelope p H) (u : ℕ) : Regular p H (Λ - headPart u Λ : ArithmeticFunction ℝ) := by
  apply h.lamb.mono
  intro n
  simp only [sub_apply,cut_value]
  split <;> simp

lemma rem (h : Envelope p H) {u : ℕ} (hu : 1 ≤ u) (hup : u < p) :
    Regular p H (remPart u) := by
  have hl := L_pos p
  have hH : 0 < H := by linarith [h.at_least]
  constructor
  · intro Y
    exact (rem_total hu hup.le Y).trans
      (mul_le_mul_of_nonneg_right (by linarith [h.high]) (by positivity))
  · intro Y a _
    by_cases hy : p^2 ≤ Y
    · exact (rem_row_long hu hup a hy).trans (mul_le_mul (by linarith [h.high])
        (le_add_of_nonneg_left zero_le_one) (by positivity) hH.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (row_one Y a) hH.le)
    rw [row,row,mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,hn'⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [mul_one]
    exact (rem_card u n hu).trans (h.divs n hn (hn'.trans (lt_of_not_ge hy).le))

end Envelope

end

lemma envelope_exists : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (p : ℕ), p.Prime → Envelope p (K * (p:ℝ) ^ (1/1000 : ℝ)) := by
  obtain ⟨D,hD,hdiv⟩ := Conjectures.Goldbach.DivisorCountSubpower (1/2000) (by norm_num)
  refine ⟨410*3001^3+D, by linarith, fun p hp => ?_⟩
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hp0 : 0 < (p:ℝ) := by linarith
  constructor
  · have hL : L p ≤ 3001 * (p:ℝ) ^ (1/3000 : ℝ) := by
      unfold L
      linarith [Fkm2014Kl.log_le_inv_mul_rpow (ε:=1/3000) (by norm_num) hp1,
        Real.one_le_rpow hp1 (by norm_num : (0:ℝ) ≤ 1/3000)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L_pos p).le hL 3) (by norm_num : (0:ℝ)≤410)).trans
    rw [mul_pow,← Real.rpow_mul_natCast hp0.le, show (1:ℝ)/3000*(↑(3:ℕ):ℝ)=1/1000 by norm_num,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro n hn hn'
    apply (hdiv n hn).trans
    have h := Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hn') (by norm_num : (0:ℝ) ≤ 1/2000)
    rw [← Real.rpow_natCast_mul hp0.le, show (↑(2:ℕ):ℝ)*(1/2000)=1/1000 by norm_num] at h
    exact mul_le_mul (by linarith) h (by positivity) (by positivity)

end KmsFkm.Elementary

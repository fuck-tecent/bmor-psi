import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Windows

/- A finite Dirichlet polynomial for every coordinate, and an exact polynomial
   for the ordered product. Abel summation gives a uniform norm on a strip
   from twisted summatory estimates. No regularity of the endpoints is needed. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ShiftedPrimeWindow

variable {k q : ℕ}

def segment (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ S

def poly (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (s : ℂ) :=
  ∑ n ∈ S, χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s

def polyWeight (χ : DirichletCharacter ℂ q) (B : Fin k → Finset ℕ) (n : ℕ) :=
  χ (n : ZMod q) * (coeff B n : ℂ)

lemma analytic_poly (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (z : ℂ) : AnalyticAt ℂ (poly χ S) z := by
  unfold poly
  apply Finset.analyticAt_fun_sum
  intro n hn
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (hS n hn).ne'
  simp_rw [Complex.cpow_def_of_ne_zero hne]
  exact analyticAt_const.div (analyticAt_const.mul analyticAt_id).cexp (Complex.exp_ne_zero _)

lemma cpow_valT (m : Fin k → ℕ) (s : ℂ) :
    (valT m : ℂ) ^ s = ∏ i, (m i : ℂ) ^ s := by
  suffices h : ∀ A : Finset (Fin k), ((∏ i ∈ A, m i : ℕ) : ℂ) ^ s = ∏ i ∈ A, (m i : ℂ) ^ s from
    h univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi, prod_insert hi, Nat.cast_mul, ← ih]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma coeff_zero_of_no_fibre {B : Fin k → Finset ℕ} {u : ℕ}
    (h : ∀ m ∈ choices B, valT m ≠ u) : coeff B u = 0 := by
  have : fibre B u = ∅ := filter_eq_empty_iff.mpr h
  rw [coeff, this, sum_empty]

lemma product_LSeries (χ : DirichletCharacter ℂ q) (B : Fin k → Finset ℕ)
    (hB : Positive B) (s : ℂ) :
    ∏ i, poly χ (B i) s = LSeries (polyWeight χ B) s := by
  let S := (choices B).image valT
  have hS : ∀ m ∈ choices B, valT m ∈ S := fun m hm => mem_image_of_mem _ hm
  have htail : ∀ n ∉ S, LSeries.term (polyWeight χ B) s n = 0 := by
    intro n hn
    have h : coeff B n = 0 := coeff_zero_of_no_fibre fun m hm he => hn (he ▸ hS m hm)
    by_cases h0 : n = 0
    · simp [h0]
    rw [LSeries.term_of_ne_zero h0, polyWeight, h]
    simp
  rw [LSeries, tsum_eq_sum htail]
  unfold poly
  rw [prod_univ_sum]
  change (∑ m ∈ choices B, _) = _
  rw [← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    exact (valT_pos hB hm).ne'
  rw [LSeries.term_of_ne_zero hn0, polyWeight, coeff, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have he := (mem_filter.mp hm).2
  rw [← he, cpow_valT, prod_div_distrib, prod_mul_distrib]
  simp only [valT, Nat.cast_prod, map_prod, signT, Complex.ofReal_prod, Complex.ofReal_intCast]

def abelConst : ℝ := 1 + 2 * ∑' n : ℕ, (n : ℝ) ^ ((-1009 : ℝ) / 1000)

lemma abelConst_ge : 1 ≤ abelConst := by
  unfold abelConst
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity))

lemma neg_pow_diff {σ : ℝ} (hσ : σ ∈ Set.Icc ((76 : ℝ) / 100) 2)
    {x : ℝ} (hx : 1 ≤ x) :
    |(x + 1) ^ (-σ) - x ^ (-σ)| * x ^ ((751 : ℝ) / 1000) ≤
      2 * x ^ ((-1009 : ℝ) / 1000) := by
  have hx0 : 0 < x := by linarith
  have hσ0 : 0 ≤ σ := by linarith [hσ.1]
  have hr : x / (x + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hr0 : 0 < x / (x + 1) := by positivity
  have hdiff : 1 - (x / (x + 1)) ^ σ ≤ 2 / x := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hr0 hr hσ.2
    rw [Real.rpow_two] at h1
    refine le_trans (sub_le_sub_left h1 _) ?_
    field_simp
    nlinarith
  have he : (x + 1) ^ (-σ) = x ^ (-σ) * (x / (x + 1)) ^ σ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hx0.le, Real.div_rpow hx0.le (by positivity)]
    field_simp
  have hle : (x + 1) ^ (-σ) ≤ x ^ (-σ) := by
    rw [he]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr0.le hr hσ0)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, he]
  calc
    (x ^ (-σ) - x ^ (-σ) * (x / (x + 1)) ^ σ) * x ^ ((751 : ℝ) / 1000)
        = x ^ (-σ) * (1 - (x / (x + 1)) ^ σ) * x ^ ((751 : ℝ) / 1000) := by ring
    _ ≤ x ^ (-σ) * (2 / x) * x ^ ((751 : ℝ) / 1000) := by gcongr
    _ = 2 * x ^ (-σ + 751 / 1000 - 1) := by
      rw [Real.rpow_sub hx0, Real.rpow_one, Real.rpow_add hx0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith [hσ.1])) (by norm_num)

lemma abel_initial (a : ℕ → ℂ) {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : σ ∈ Set.Icc ((76 : ℝ) / 100) 2)
    (ha : ∀ N : ℕ, 1 ≤ N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ C * (N : ℝ) ^ ((751 : ℝ) / 1000))
    (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, ((n : ℝ) ^ (-σ)) • a n‖ ≤ abelConst * C := by
  let S (N : ℕ) := ∑ n ∈ Icc 1 N, a n
  let w (n : ℕ) := (n : ℝ) ^ (-σ)
  rcases eq_or_ne X 0 with rfl|hne
  · simp only [show Icc 1 (0 : ℕ) = ∅ by decide, sum_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans abelConst_ge) hC
  have hx : 1 ≤ X := Nat.pos_of_ne_zero hne
  have hparts : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Icc 1 m, w n • a n =
        w m • S m - ∑ t ∈ Icc 1 (m - 1), (w (t+1) - w t) • S t := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ j hj ih =>
      have hs : S (j+1) = S j + a (j+1) := sum_Icc_succ_top (by omega) _
      have he : Icc 1 j = insert j (Icc 1 (j - 1)) := by
        ext t
        simp only [mem_Icc, mem_insert]
        omega
      rw [sum_Icc_succ_top (by omega), ih, hs, Nat.add_sub_cancel]
      conv_rhs => arg 2; rw [he, sum_insert (by simp; omega)]
      rw [smul_add, sub_smul]
      abel
  change ‖∑ n ∈ Icc 1 X, w n • a n‖ ≤ _
  rw [hparts X hx]
  have htop : ‖w X • S X‖ ≤ C := by
    have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hx
    have hx0 : 0 < (X : ℝ) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ w X from Real.rpow_nonneg hx0.le _)]
    calc
      w X * ‖S X‖ ≤ (X : ℝ) ^ (-σ) * (C * (X : ℝ) ^ ((751 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_left (ha X hx) (by positivity)
      _ = C * (X : ℝ) ^ (-σ + 751 / 1000) := by rw [Real.rpow_add hx0]; ring
      _ ≤ C := mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hσ.1]))
  have hsum : ‖∑ t ∈ Icc 1 (X - 1), (w (t+1) - w t) • S t‖ ≤
      2 * C * ∑' t : ℕ, (t : ℝ) ^ ((-1009 : ℝ) / 1000) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ t ∈ Icc 1 (X - 1), 2 * C * (t : ℝ) ^ ((-1009 : ℝ) / 1000) := by
        refine sum_le_sum fun t ht => ?_
        have ht1 := (mem_Icc.mp ht).1
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (ha t ht1) (abs_nonneg _)).trans ?_
        have hh := mul_le_mul_of_nonneg_left (neg_pow_diff hσ (x := (t : ℝ))
          (by exact_mod_cast ht1)) hC
        simp only [w, Nat.cast_add, Nat.cast_one]
        linarith
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Summable.sum_le_tsum _ (fun _ _ => by positivity) (Real.summable_nat_rpow.mpr (by norm_num))
  refine (norm_sub_le _ _).trans ((add_le_add htop hsum).trans_eq ?_)
  unfold abelConst
  ring

lemma abel_segment (a : ℕ → ℂ) {C σ : ℝ} (hC : 0 ≤ C)
    (hσ : σ ∈ Set.Icc ((76 : ℝ) / 100) 2)
    (ha : ∀ N : ℕ, 1 ≤ N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ C * (N : ℝ) ^ ((751 : ℝ) / 1000))
    (S : Finset ℕ) (hseg : segment S) (hpos : ∀ n ∈ S, 0 < n) :
    ‖∑ n ∈ S, ((n : ℝ) ^ (-σ)) • a n‖ ≤ 2 * abelConst * C := by
  by_cases h : S.Nonempty
  · let x := S.min' h
    let y := S.max' h
    have hx : x ∈ S := min'_mem _ _
    have hy : y ∈ S := max'_mem _ _
    have hx1 := hpos x hx
    have hxy : x ≤ y := le_max' _ _ hx
    have hd : Disjoint (Icc 1 (x-1)) S := by
      refine disjoint_left.mpr fun n hn hns => ?_
      have hn' := (mem_Icc.mp hn).2
      have : x ≤ n := min'_le _ _ hns
      omega
    have hu : Icc 1 (x-1) ∪ S = Icc 1 y := by
      ext n
      rw [mem_union, mem_Icc, mem_Icc]
      constructor
      · rintro (h1|h2)
        · omega
        · exact ⟨hpos _ h2, le_max' _ _ h2⟩
      · intro h1
        by_cases hh : n < x
        · left; omega
        · right; exact hseg x hx y hy n (by omega) h1.2
    have hs := sum_union hd (f := fun n : ℕ => ((n : ℝ) ^ (-σ)) • a n)
    rw [hu] at hs
    rw [← sub_eq_of_eq_add' hs]
    exact (norm_sub_le _ _).trans ((add_le_add (abel_initial a hC hσ ha y)
      (abel_initial a hC hσ ha (x-1))).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans abelConst_ge)) hC

end ShiftedPrimeWindow

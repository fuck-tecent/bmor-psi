import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS1

open Finset BigOperators

namespace TZPS

/-!
1D Selberg upper-bound sieve weights on two distinct coordinates `i != j`,
exact Cartesian factorization `lambdaOfY yTilde`, support/coefficient bounds,
and `S3_upper_bound` via `S1_sum_approx` and `Q1_bounds`.
-/

lemma sqfHarmonic_ge_one {W Z : ℕ} (hZ : 1 ≤ Z) : (1 : ℝ) ≤ sqfHarmonic W Z := by
  unfold sqfHarmonic
  have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 Z).filter (fun d => Squarefree d ∧ Nat.Coprime d W) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hZ⟩, squarefree_one, Nat.coprime_one_left W⟩
  have hle := Finset.single_le_sum (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
    (fun _ _ => by positivity) h1_mem
  simpa using hle

/-- 1D Selberg sieve weight supported on `CoordSqf Z W`. -/
noncomputable def selberg1D (W Z a : ℕ) : ℝ :=
  if a ∈ CoordSqf Z W then
    ((ArithmeticFunction.moebius a : ℝ) * (a : ℝ) / sqfHarmonic W Z) *
      ∑ c ∈ (CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (c.totient : ℝ)
  else 0

lemma selberg1D_one {W Z : ℕ} (hZ : 1 ≤ Z) : selberg1D W Z 1 = 1 := by
  have h1_mem : (1 : ℕ) ∈ CoordSqf Z W :=
    mem_CoordSqf_iff.mpr ⟨le_rfl, hZ, squarefree_one, Nat.coprime_one_left W⟩
  unfold selberg1D
  simp only [h1_mem, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one]
  have hfilt : (CoordSqf Z W).filter (fun c => 1 ∣ c) =
      (Finset.Icc 1 Z).filter (fun d => Squarefree d ∧ Nat.Coprime d W) := by
    ext c; simp [CoordSqf]
  rw [hfilt]
  change (1 / sqfHarmonic W Z) * sqfHarmonic W Z = 1
  have hpos : (0 : ℝ) < sqfHarmonic W Z := lt_of_lt_of_le zero_lt_one (sqfHarmonic_ge_one hZ)
  field_simp [hpos.ne']

lemma selberg1D_eq_zero_of_not_mem {W Z a : ℕ} (ha : a ∉ CoordSqf Z W) : selberg1D W Z a = 0 := by
  unfold selberg1D; simp only [ha, ↓reduceIte]

lemma abs_selberg1D_le {W Z : ℕ} (hZ : 1 ≤ Z)
    {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (a : ℕ) :
    |selberg1D W Z a| ≤ (Real.log (Z : ℝ) + C0) ^ 2 := by
  have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (Z : ℝ) by exact_mod_cast hZ)
  unfold selberg1D
  split_ifs with ha
  · have ha' := mem_CoordSqf_iff.mp ha
    have hG1 : (1 : ℝ) ≤ sqfHarmonic W Z := sqfHarmonic_ge_one hZ
    have hG_pos : (0 : ℝ) < sqfHarmonic W Z := lt_of_lt_of_le zero_lt_one hG1
    have hmu1 : |(ArithmeticFunction.moebius a : ℝ)| = 1 := by
      have hsq := moebius_sq_of_squarefree ha'.2.2.1
      nlinarith only [sq_abs (ArithmeticFunction.moebius a : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius a : ℝ)]
    have hsum_nn : 0 ≤ ∑ c ∈ (CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (c.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_mul, abs_div, abs_mul, hmu1, one_mul, abs_of_nonneg (Nat.cast_nonneg a),
        abs_of_nonneg hG_pos.le, abs_of_nonneg hsum_nn]
    have hsum_le : (∑ c ∈ (CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (c.totient : ℝ)) ≤
        (1 / (a.totient : ℝ)) * sqfHarmonic 1 Z := by
      have hterm : ∀ c ∈ (CoordSqf Z W).filter (fun c => a ∣ c),
          (1 : ℝ) / (c.totient : ℝ) = (1 / (a.totient : ℝ)) * ((1 : ℝ) / ((c / a).totient : ℝ)) := by
        intro c hc
        have hc' := mem_CoordSqf_iff.mp (mem_filter.mp hc).1
        have hac := (mem_filter.mp hc).2
        have hcop := coprime_div_of_squarefree hc'.2.2.1 hac
        have htot : (c.totient : ℝ) = (a.totient : ℝ) * ((c / a).totient : ℝ) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hac]
          exact_mod_cast Nat.totient_mul hcop
        rw [htot]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun c : ℕ => c / a) (((CoordSqf Z W).filter (fun c => a ∣ c)) : Set ℕ) := by
        intro c1 hc1 c2 hc2 heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hc1)).2,
            ← Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hc2)).2, heq]
      have hsub : ((CoordSqf Z W).filter (fun c => a ∣ c)).image (fun c => c / a) ⊆
          (Finset.Icc 1 Z).filter (fun b => Squarefree b ∧ Nat.Coprime b 1) := by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        have hc' := mem_CoordSqf_iff.mp (mem_filter.mp hc).1
        have hac := (mem_filter.mp hc).2
        have hdvd : c / a ∣ c := ⟨a, by rw [mul_comm, Nat.mul_div_cancel' hac]⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hac) ha'.1,
          (Nat.div_le_self _ _).trans hc'.2.1⟩, squarefree_of_dvd hc'.2.2.1 hdvd, Nat.coprime_one_right _⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun b : ℕ => (1 : ℝ) / (b.totient : ℝ)) (fun _ _ _ => by positivity)
      rwa [Finset.sum_image hinj] at hle
    have hdiv_G : (a : ℝ) / sqfHarmonic W Z ≤ (a : ℝ) := by
      rw [div_le_iff₀ hG_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have h1 := mul_le_mul hdiv_G hsum_le hsum_nn (Nat.cast_nonneg a)
    have hre : (a : ℝ) * (1 / (a.totient : ℝ) * sqfHarmonic 1 Z) =
        ((a : ℝ) / (a.totient : ℝ)) * sqfHarmonic 1 Z := by ring
    rw [hre] at h1
    have hdt : (a : ℝ) / (a.totient : ℝ) ≤ Real.log (Z : ℝ) + C0 := by
      have hda := hdiv_tot a ha'.1 ha'.2.2.1
      have hlog_le : Real.log (a : ℝ) ≤ Real.log (Z : ℝ) :=
        Real.log_le_log (by exact_mod_cast ha'.1) (by exact_mod_cast ha'.2.1)
      linarith
    have hsq := hsqf1 Z hZ
    have h2 : ((a : ℝ) / (a.totient : ℝ)) * sqfHarmonic 1 Z ≤ (Real.log (Z : ℝ) + C0) ^ 2 := by
      rw [sq]
      exact mul_le_mul hdt hsq (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
    exact h1.trans h2
  · rw [abs_zero]; positivity

/-- Simultaneous update of two coordinates `i` and `j`. -/
def upd2 {K : ℕ} (i j : Fin K) (r : Fin K → ℕ) (a b : ℕ) : Fin K → ℕ :=
  Function.update (Function.update r i a) j b

private lemma upd2_apply_left {K : ℕ} {i j : Fin K} (hij : i ≠ j) (r : Fin K → ℕ) (a b : ℕ) :
    upd2 i j r a b i = a := by
  unfold upd2; rw [Function.update_of_ne hij, Function.update_self]

private lemma upd2_apply_right {K : ℕ} (i j : Fin K) (r : Fin K → ℕ) (a b : ℕ) :
    upd2 i j r a b j = b := by
  unfold upd2; rw [Function.update_self]

private lemma upd2_apply_other {K : ℕ} {i j ℓ : Fin K} (hli : ℓ ≠ i) (hlj : ℓ ≠ j)
    (r : Fin K → ℕ) (a b : ℕ) :
    upd2 i j r a b ℓ = r ℓ := by
  unfold upd2; rw [Function.update_of_ne hlj, Function.update_of_ne hli]

private lemma upd2_upd2 {K : ℕ} {i j : Fin K} (hij : i ≠ j) (r : Fin K → ℕ) (a b a' b' : ℕ) :
    upd2 i j (upd2 i j r a b) a' b' = upd2 i j r a' b' := by
  funext ℓ
  by_cases hlj : ℓ = j
  · subst hlj; simp [upd2_apply_right]
  · by_cases hli : ℓ = i
    · subst hli; simp [upd2_apply_left hij]
    · simp [upd2_apply_other hli hlj]

private lemma upd2_self {K : ℕ} {i j : Fin K} (hij : i ≠ j) (r : Fin K → ℕ) :
    upd2 i j (upd2 i j r 1 1) (r i) (r j) = r := by
  funext ℓ
  by_cases hlj : ℓ = j
  · subst hlj; simp [upd2_apply_right]
  · by_cases hli : ℓ = i
    · subst hli; simp [upd2_apply_left hij]
    · simp [upd2_apply_other hli hlj]

/-- Marginal sum of `y` over coordinates `i` and `j`. -/
noncomputable def yRest {K : ℕ} (R W : ℕ) (i j : Fin K) (y : (Fin K → ℕ) → ℝ) (r : Fin K → ℕ) : ℝ :=
  ∑ a ∈ CoordSqf R W, ∑ b ∈ CoordSqf R W, y (upd2 i j r a b) / ((a.totient : ℝ) * (b.totient : ℝ))

/-- Upper-sieve surrogate `yTilde` matching `selberg1D(d_i) * selberg1D(d_j) * lambda(d[i->1, j->1])`. -/
noncomputable def yTilde {K : ℕ} (R Z W : ℕ) (i j : Fin K) (y : (Fin K → ℕ) → ℝ) (r : Fin K → ℕ) : ℝ :=
  if r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z then
    yRest R W i j y (upd2 i j r 1 1) / (sqfHarmonic W Z) ^ 2
  else 0

lemma yTilde_supp {K R Z W : ℕ} (i j : Fin K) (y : (Fin K → ℕ) → ℝ)
    {r : Fin K → ℕ} (hr : r ∉ SqfTupleBox K R W) :
    yTilde R Z W i j y r = 0 := by
  unfold yTilde; simp [hr]

lemma yTilde_nonneg {K R Z W : ℕ} (i j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_nn : ∀ r, 0 ≤ y r) (r : Fin K → ℕ) :
    0 ≤ yTilde R Z W i j y r := by
  unfold yTilde
  split_ifs
  · refine div_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (by positivity)
  · exact le_rfl

lemma yTilde_dec {K R Z W : ℕ} {i j : Fin K} (hij : i ≠ j) (y : (Fin K → ℕ) → ℝ)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => r ℓ * c ℓ) ≤ y r)
    (r c : Fin K → ℕ) (hc : ∀ ℓ, 1 ≤ c ℓ) :
    yTilde R Z W i j y (fun ℓ => r ℓ * c ℓ) ≤ yTilde R Z W i j y r := by
  by_cases hrc : (fun ℓ => r ℓ * c ℓ) ∈ SqfTupleBox K R W ∧ r i * c i ≤ Z ∧ r j * c j ≤ Z
  · have hrc' := mem_SqfTupleBox_iff.mp hrc.1
    have hr_cond : r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z := by
      refine ⟨mem_SqfTupleBox_iff.mpr fun ℓ => ?_, (Nat.le_mul_of_pos_right (r i) (hc i)).trans hrc.2.1,
        (Nat.le_mul_of_pos_right (r j) (hc j)).trans hrc.2.2⟩
      have hpos_r : 1 ≤ r ℓ := by
        by_contra h0; have hr0 : r ℓ = 0 := by omega
        have := (hrc' ℓ).1; rw [hr0, zero_mul] at this; omega
      exact ⟨hpos_r, (Nat.le_mul_of_pos_right (r ℓ) (hc ℓ)).trans (hrc' ℓ).2.1,
        squarefree_of_dvd (hrc' ℓ).2.2.1 (dvd_mul_right (r ℓ) (c ℓ)),
        (hrc' ℓ).2.2.2.coprime_dvd_left (dvd_mul_right (r ℓ) (c ℓ))⟩
    unfold yTilde
    simp only [hrc, hr_cond]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    unfold yRest
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmul_eq : upd2 i j (upd2 i j (fun ℓ => r ℓ * c ℓ) 1 1) a b =
        fun ℓ => (upd2 i j (upd2 i j r 1 1) a b ℓ) * (upd2 i j c 1 1 ℓ) := by
      funext ℓ
      by_cases hlj : ℓ = j
      · subst hlj; simp [upd2_apply_right]
      · by_cases hli : ℓ = i
        · subst hli; simp [upd2_apply_left hij]
        · simp [upd2_apply_other hli hlj]
    rw [hmul_eq]
    refine hy_dec _ _ fun ℓ => ?_
    by_cases hlj : ℓ = j
    · subst hlj; simp [upd2_apply_right]
    · by_cases hli : ℓ = i
      · subst hli; simp [upd2_apply_left hij]
      · rw [upd2_apply_other hli hlj]; exact hc ℓ
  · have h0 : yTilde R Z W i j y (fun ℓ => r ℓ * c ℓ) = 0 := by unfold yTilde; simp [hrc]
    rw [h0]; exact yTilde_nonneg i j y hy_nn r

/-- Splitting a product over `Fin K` at two distinct coordinates `i != j`. -/
private lemma prod_split_two {K : ℕ} {i j : Fin K} (hij : i ≠ j) (f : Fin K → ℝ) :
    (∏ ℓ : Fin K, f ℓ) = f i * f j * ∏ ℓ ∈ (Finset.univ.erase i).erase j, f ℓ := by
  rw [← Finset.mul_prod_erase Finset.univ f (mem_univ i)]
  have hj_in : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) f hj_in]; ring

private lemma prod_upd2_eq {K : ℕ} {i j : Fin K} (hij : i ≠ j) (f : ℕ → ℝ) (r : Fin K → ℕ) (a b : ℕ) :
    (∏ ℓ : Fin K, f (upd2 i j r a b ℓ)) =
      f a * f b * ∏ ℓ ∈ (Finset.univ.erase i).erase j, f (r ℓ) := by
  rw [prod_split_two hij (fun ℓ => f (upd2 i j r a b ℓ)), upd2_apply_left hij, upd2_apply_right]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have hlj : ℓ ≠ j := (mem_erase.mp hℓ).1
  have hli : ℓ ≠ i := (mem_erase.mp (mem_erase.mp hℓ).2).1
  rw [upd2_apply_other hli hlj]

/-- Exact Cartesian factorization of `lambdaOfY K R W (yTilde R Z W i j y)`. -/
lemma lambdaOfY_yTilde_eq {K R Z W : ℕ} {i j : Fin K} (hij : i ≠ j)
    (hZ : 1 ≤ Z) (hZR : Z ≤ R) (y : (Fin K → ℕ) → ℝ) (d : Fin K → ℕ) :
    lambdaOfY K R W (yTilde R Z W i j y) d =
      selberg1D W Z (d i) * selberg1D W Z (d j) * lambdaOfY K R W y (upd2 i j d 1 1) := by
  have hR1 : 1 ≤ R := hZ.trans hZR
  have h1R : (1 : ℕ) ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, hR1, squarefree_one, Nat.coprime_one_left W⟩
  by_cases hd_box : d ∈ SqfTupleBox K R W
  · have hd' := mem_SqfTupleBox_iff.mp hd_box
    have hd11_box : upd2 i j d 1 1 ∈ SqfTupleBox K R W := by
      rw [mem_SqfTupleBox_iff]; intro ℓ
      by_cases hlj : ℓ = j
      · subst hlj; rw [upd2_apply_right]; exact mem_CoordSqf_iff.mp h1R
      · by_cases hli : ℓ = i
        · subst hli; rw [upd2_apply_left hij]; exact mem_CoordSqf_iff.mp h1R
        · rw [upd2_apply_other hli hlj]; exact hd' ℓ
    by_cases hdiZ : d i ≤ Z ∧ d j ≤ Z
    · have hdi_mem : d i ∈ CoordSqf Z W := mem_CoordSqf_iff.mpr ⟨(hd' i).1, hdiZ.1, (hd' i).2.2.1, (hd' i).2.2.2⟩
      have hdj_mem : d j ∈ CoordSqf Z W := mem_CoordSqf_iff.mpr ⟨(hd' j).1, hdiZ.2, (hd' j).2.2.1, (hd' j).2.2.2⟩
      set Base := (SqfTupleBox K R W).filter (fun r' => r' i = 1 ∧ r' j = 1 ∧ ∀ ℓ : Fin K, ℓ ≠ i → ℓ ≠ j → d ℓ ∣ r' ℓ)
      -- Bijection 1: `r` in LHS sum ↔ `(a, b, r')` with `a ∈ CoordSqf Z W (d i ∣ a)`, `b ∈ CoordSqf Z W (d j ∣ b)`, `r' ∈ Base`
      have hbij1 : ((SqfTupleBox K R W).filter (fun r => (∀ ℓ : Fin K, d ℓ ∣ r ℓ) ∧ r i ≤ Z ∧ r j ≤ Z)) =
          (((CoordSqf Z W).filter (fun a => d i ∣ a)) ×ˢ ((CoordSqf Z W).filter (fun b => d j ∣ b)) ×ˢ Base).image
            (fun x => upd2 i j x.2.2 x.1 x.2.1) := by
        ext r; simp only [mem_filter, mem_image, mem_product, Base]
        constructor
        · rintro ⟨hr_box, hdr, hriZ, hrjZ⟩
          have hr' := mem_SqfTupleBox_iff.mp hr_box
          refine ⟨(r i, r j, upd2 i j r 1 1), ⟨⟨mem_CoordSqf_iff.mpr ⟨(hr' i).1, hriZ, (hr' i).2.2.1, (hr' i).2.2.2⟩, hdr i⟩,
            ⟨mem_CoordSqf_iff.mpr ⟨(hr' j).1, hrjZ, (hr' j).2.2.1, (hr' j).2.2.2⟩, hdr j⟩, ?_⟩, upd2_self hij r⟩
          refine ⟨mem_SqfTupleBox_iff.mpr fun ℓ => ?_, upd2_apply_left hij r 1 1, upd2_apply_right i j r 1 1, fun ℓ hli hlj => ?_⟩
          · dsimp only
            by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact mem_CoordSqf_iff.mp h1R
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact mem_CoordSqf_iff.mp h1R
              · rw [upd2_apply_other hli hlj]; exact hr' ℓ
          · dsimp only; rw [upd2_apply_other hli hlj]; exact hdr ℓ
        · rintro ⟨⟨a, b, r'⟩, ⟨⟨ha, hda⟩, ⟨hb, hdb⟩, ⟨hr'_box, _, _, hdr'⟩⟩, rfl⟩
          have ha' := mem_CoordSqf_iff.mp ha
          have hb' := mem_CoordSqf_iff.mp hb
          have hr'' := mem_SqfTupleBox_iff.mp hr'_box
          refine ⟨mem_SqfTupleBox_iff.mpr fun ℓ => ?_, fun ℓ => ?_, ?_, ?_⟩
          · by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact ⟨hb'.1, hb'.2.1.trans hZR, hb'.2.2.1, hb'.2.2.2⟩
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact ⟨ha'.1, ha'.2.1.trans hZR, ha'.2.2.1, ha'.2.2.2⟩
              · rw [upd2_apply_other hli hlj]; exact hr'' ℓ
          · by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact hdb
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact hda
              · rw [upd2_apply_other hli hlj]; exact hdr' ℓ hli hlj
          · rw [upd2_apply_left hij]; exact ha'.2.1
          · rw [upd2_apply_right]; exact hb'.2.1
      have hinj1 : Set.InjOn (fun x : ℕ × ℕ × (Fin K → ℕ) => upd2 i j x.2.2 x.1 x.2.1)
          ((((CoordSqf Z W).filter (fun a => d i ∣ a)) ×ˢ ((CoordSqf Z W).filter (fun b => d j ∣ b)) ×ˢ Base : Finset _) : Set _) := by
        rintro ⟨a1, b1, r1⟩ h1 ⟨a2, b2, r2⟩ h2 heq
        have h1B := (mem_filter.mp (mem_product.mp (mem_product.mp (Finset.mem_coe.mp h1)).2).2).2
        have h2B := (mem_filter.mp (mem_product.mp (mem_product.mp (Finset.mem_coe.mp h2)).2).2).2
        dsimp only at heq h1B h2B
        have ha : a1 = a2 := by
          have := congrFun heq i; rwa [upd2_apply_left hij, upd2_apply_left hij] at this
        have hb : b1 = b2 := by
          have := congrFun heq j; rwa [upd2_apply_right, upd2_apply_right] at this
        have hr : r1 = r2 := by
          funext ℓ
          by_cases hlj : ℓ = j
          · subst hlj; rw [h1B.2.1, h2B.2.1]
          · by_cases hli : ℓ = i
            · subst hli; rw [h1B.1, h2B.1]
            · have := congrFun heq ℓ; rwa [upd2_apply_other hli hlj, upd2_apply_other hli hlj] at this
        simp [ha, hb, hr]
      -- Bijection 2: `r` in RHS sum for `lambdaOfY y (upd2 i j d 1 1)` ↔ `(a, b, r')` with `a, b ∈ CoordSqf R W`, `r' ∈ Base`
      have hbij2 : ((SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, upd2 i j d 1 1 ℓ ∣ r ℓ)) =
          ((CoordSqf R W) ×ˢ (CoordSqf R W) ×ˢ Base).image (fun x => upd2 i j x.2.2 x.1 x.2.1) := by
        ext r; simp only [mem_filter, mem_image, mem_product, Base]
        constructor
        · rintro ⟨hr_box, hdr⟩
          have hr' := mem_SqfTupleBox_iff.mp hr_box
          refine ⟨(r i, r j, upd2 i j r 1 1), ⟨(Fintype.mem_piFinset.mp hr_box) i,
            (Fintype.mem_piFinset.mp hr_box) j, ?_⟩, upd2_self hij r⟩
          refine ⟨mem_SqfTupleBox_iff.mpr fun ℓ => ?_, upd2_apply_left hij r 1 1, upd2_apply_right i j r 1 1, fun ℓ hli hlj => ?_⟩
          · dsimp only
            by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact mem_CoordSqf_iff.mp h1R
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact mem_CoordSqf_iff.mp h1R
              · rw [upd2_apply_other hli hlj]; exact hr' ℓ
          · dsimp only; have hℓ := hdr ℓ; rw [upd2_apply_other hli hlj] at hℓ; rw [upd2_apply_other hli hlj]; exact hℓ
        · rintro ⟨⟨a, b, r'⟩, ⟨ha, hb, ⟨hr'_box, _, _, hdr'⟩⟩, rfl⟩
          have ha' := mem_CoordSqf_iff.mp ha
          have hb' := mem_CoordSqf_iff.mp hb
          have hr'' := mem_SqfTupleBox_iff.mp hr'_box
          refine ⟨mem_SqfTupleBox_iff.mpr fun ℓ => ?_, fun ℓ => ?_⟩
          · by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact hb'
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact ha'
              · rw [upd2_apply_other hli hlj]; exact hr'' ℓ
          · by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right]; exact one_dvd _
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij]; exact one_dvd _
              · rw [upd2_apply_other hli hlj, upd2_apply_other hli hlj]; exact hdr' ℓ hli hlj
      have hinj2 : Set.InjOn (fun x : ℕ × ℕ × (Fin K → ℕ) => upd2 i j x.2.2 x.1 x.2.1)
          ((((CoordSqf R W) ×ˢ (CoordSqf R W) ×ˢ Base) : Finset _) : Set _) := by
        rintro ⟨a1, b1, r1⟩ h1 ⟨a2, b2, r2⟩ h2 heq
        have h1B := (mem_filter.mp (mem_product.mp (mem_product.mp (Finset.mem_coe.mp h1)).2).2).2
        have h2B := (mem_filter.mp (mem_product.mp (mem_product.mp (Finset.mem_coe.mp h2)).2).2).2
        dsimp only at heq h1B h2B
        have ha : a1 = a2 := by
          have := congrFun heq i; rwa [upd2_apply_left hij, upd2_apply_left hij] at this
        have hb : b1 = b2 := by
          have := congrFun heq j; rwa [upd2_apply_right, upd2_apply_right] at this
        have hr : r1 = r2 := by
          funext ℓ
          by_cases hlj : ℓ = j
          · subst hlj; rw [h1B.2.1, h2B.2.1]
          · by_cases hli : ℓ = i
            · subst hli; rw [h1B.1, h2B.1]
            · have := congrFun heq ℓ; rwa [upd2_apply_other hli hlj, upd2_apply_other hli hlj] at this
        simp [ha, hb, hr]
      -- Evaluate LHS inner sum
      have hLHS_sum : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
            yTilde R Z W i j y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) =
          ((1 / (sqfHarmonic W Z) ^ 2) *
            (∑ a ∈ (CoordSqf Z W).filter (fun a => d i ∣ a), (1 : ℝ) / (a.totient : ℝ)) *
            (∑ b ∈ (CoordSqf Z W).filter (fun b => d j ∣ b), (1 : ℝ) / (b.totient : ℝ))) *
            (∑ r' ∈ Base, yRest R W i j y r' / (∏ ℓ ∈ (Finset.univ.erase i).erase j, ((r' ℓ).totient : ℝ))) := by
        have hsub_eq : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
              yTilde R Z W i j y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) =
            ∑ r ∈ (SqfTupleBox K R W).filter (fun r => (∀ ℓ : Fin K, d ℓ ∣ r ℓ) ∧ r i ≤ Z ∧ r j ≤ Z),
              yRest R W i j y (upd2 i j r 1 1) / (sqfHarmonic W Z) ^ 2 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) := by
          have hsub : (SqfTupleBox K R W).filter (fun r => (∀ ℓ : Fin K, d ℓ ∣ r ℓ) ∧ r i ≤ Z ∧ r j ≤ Z) ⊆
              (SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ) := fun r hr =>
            mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1⟩
          refine (Finset.sum_subset hsub fun r hr hnr => ?_).symm.trans ?_
          · have hnot : ¬ (r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z) := fun ⟨h1, h2, h3⟩ =>
              hnr (mem_filter.mpr ⟨h1, (mem_filter.mp hr).2, h2, h3⟩)
            unfold yTilde; simp [hnot]
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hcond : r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z :=
              ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.2⟩
            unfold yTilde; simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
        rw [hsub_eq, hbij1, Finset.sum_image hinj1]
        simp_rw [Finset.sum_product]
        have hpt : ∀ a ∈ (CoordSqf Z W).filter (fun a => d i ∣ a),
            ∀ b ∈ (CoordSqf Z W).filter (fun b => d j ∣ b),
            ∀ r' ∈ Base,
              yRest R W i j y (upd2 i j (upd2 i j r' a b) 1 1) / (sqfHarmonic W Z) ^ 2 /
                (∏ ℓ : Fin K, ((upd2 i j r' a b ℓ).totient : ℝ)) =
              ((1 / (sqfHarmonic W Z) ^ 2) * ((1 : ℝ) / (a.totient : ℝ)) * ((1 : ℝ) / (b.totient : ℝ))) *
                (yRest R W i j y r' / (∏ ℓ ∈ (Finset.univ.erase i).erase j, ((r' ℓ).totient : ℝ))) := by
          intro a _ b _ r' hr'
          have hr'B := (mem_filter.mp hr').2
          have hu : upd2 i j (upd2 i j r' a b) 1 1 = r' := by
            rw [upd2_upd2 hij]
            funext ℓ
            by_cases hlj : ℓ = j
            · subst hlj; rw [upd2_apply_right, hr'B.2.1]
            · by_cases hli : ℓ = i
              · subst hli; rw [upd2_apply_left hij, hr'B.1]
              · rw [upd2_apply_other hli hlj]
          rw [hu, prod_upd2_eq hij (fun x => (x.totient : ℝ)) r' a b]; ring
        have hrew := Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
          Finset.sum_congr rfl fun r' hr' => hpt a ha b hb r' hr'
        rw [hrew]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have h1 : ∀ a ∈ (CoordSqf Z W).filter (fun a => d i ∣ a),
            (∑ b ∈ (CoordSqf Z W).filter (fun b => d j ∣ b),
              1 / sqfHarmonic W Z ^ 2 * (1 / (a.totient : ℝ)) * (1 / (b.totient : ℝ))) =
            (1 / sqfHarmonic W Z ^ 2 * (1 / (a.totient : ℝ))) *
              ∑ b ∈ (CoordSqf Z W).filter (fun b => d j ∣ b), (1 : ℝ) / (b.totient : ℝ) := fun a _ => by
          rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
      -- Evaluate RHS inner sum for `lambdaOfY y (upd2 i j d 1 1)`
      have hRHS_sum : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, upd2 i j d 1 1 ℓ ∣ r ℓ),
            y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) =
          ∑ r' ∈ Base, yRest R W i j y r' / (∏ ℓ ∈ (Finset.univ.erase i).erase j, ((r' ℓ).totient : ℝ)) := by
        rw [hbij2, Finset.sum_image hinj2]
        simp_rw [Finset.sum_product]
        have hswap1 : (∑ a ∈ CoordSqf R W, ∑ b ∈ CoordSqf R W, ∑ r' ∈ Base,
              y (upd2 i j r' a b) / (∏ ℓ : Fin K, ((upd2 i j r' a b ℓ).totient : ℝ))) =
            ∑ r' ∈ Base, ∑ a ∈ CoordSqf R W, ∑ b ∈ CoordSqf R W,
              y (upd2 i j r' a b) / (∏ ℓ : Fin K, ((upd2 i j r' a b ℓ).totient : ℝ)) := by
          calc
            _ = ∑ a ∈ CoordSqf R W, ∑ r' ∈ Base, ∑ b ∈ CoordSqf R W, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun r' _ => ?_
        unfold yRest
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [prod_upd2_eq hij (fun x => (x.totient : ℝ)) r' a b]; ring
      -- Put prefactors and sums together!
      unfold lambdaOfY selberg1D
      simp only [hd_box, hd11_box, hdi_mem, hdj_mem, ↓reduceIte]
      rw [hLHS_sum, hRHS_sum]
      have hpref_d := prod_split_two hij (fun ℓ => (ArithmeticFunction.moebius (d ℓ) : ℝ) * (d ℓ : ℝ))
      have hpref_11 := prod_upd2_eq hij (fun x => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ)) d 1 1
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one, one_mul] at hpref_11
      rw [hpref_d, hpref_11]; ring
    · -- Either `Z < d i` or `Z < d j`, so both LHS and RHS are `0`
      have hLHS0 : lambdaOfY K R W (yTilde R Z W i j y) d = 0 := by
        unfold lambdaOfY
        simp only [hd_box, ↓reduceIte]
        have hzero : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ ℓ : Fin K, d ℓ ∣ r ℓ),
              yTilde R Z W i j y r / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp hr).1
          have hdr := (mem_filter.mp hr).2
          have hnot : ¬ (r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z) := by
            rintro ⟨_, hriZ, hrjZ⟩
            exact hdiZ ⟨(Nat.le_of_dvd (hr' i).1 (hdr i)).trans hriZ, (Nat.le_of_dvd (hr' j).1 (hdr j)).trans hrjZ⟩
          unfold yTilde; simp [hnot]
        rw [hzero, mul_zero]
      rw [hLHS0]
      by_cases hdi : d i ≤ Z
      · have hdj : ¬ d j ≤ Z := fun h => hdiZ ⟨hdi, h⟩
        have hnotj : d j ∉ CoordSqf Z W := fun hm => hdj (mem_CoordSqf_iff.mp hm).2.1
        rw [selberg1D_eq_zero_of_not_mem hnotj]; ring
      · have hnoti : d i ∉ CoordSqf Z W := fun hm => hdi (mem_CoordSqf_iff.mp hm).2.1
        rw [selberg1D_eq_zero_of_not_mem hnoti]; ring
  · -- `d ∉ SqfTupleBox K R W`
    have hLHS0 : lambdaOfY K R W (yTilde R Z W i j y) d = 0 := by unfold lambdaOfY; simp [hd_box]
    rw [hLHS0]
    by_cases hdi : d i ∈ CoordSqf Z W
    · by_cases hdj : d j ∈ CoordSqf Z W
      · have hnot11 : upd2 i j d 1 1 ∉ SqfTupleBox K R W := by
          intro h11
          apply hd_box
          rw [mem_SqfTupleBox_iff]; intro ℓ
          by_cases hlj : ℓ = j
          · subst hlj; have h := mem_CoordSqf_iff.mp hdj; exact ⟨h.1, h.2.1.trans hZR, h.2.2.1, h.2.2.2⟩
          · by_cases hli : ℓ = i
            · subst hli; have h := mem_CoordSqf_iff.mp hdi; exact ⟨h.1, h.2.1.trans hZR, h.2.2.1, h.2.2.2⟩
            · have h := mem_SqfTupleBox_iff.mp h11 ℓ; rwa [upd2_apply_other hli hlj] at h
        have hlam0 : lambdaOfY K R W y (upd2 i j d 1 1) = 0 := by unfold lambdaOfY; simp [hnot11]
        rw [hlam0, mul_zero]
      · rw [selberg1D_eq_zero_of_not_mem hdj]; ring
    · rw [selberg1D_eq_zero_of_not_mem hdi]; ring

/-- Diagonal upper bound `D_sqf K R W (yTilde R Z W i j y)`. -/
lemma D_sqf_yTilde_le {K R Z W : ℕ} {i j : Fin K} (hij : i ≠ j)
    (hZ : 1 ≤ Z) (hZR : Z ≤ R) (hR2 : 2 ≤ R)
    (A : Fin K → ℝ) (hA : ∀ ℓ, 0 ≤ A ℓ)
    (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (hy_le : ∀ r, y r ≤ ∏ ℓ : Fin K, wt1 W (A ℓ) R (r ℓ)) :
    D_sqf K R W (yTilde R Z W i j y) ≤
      (1 / (sqfHarmonic W Z) ^ 2) * (J1 W (A i) R) ^ 2 * (J1 W (A j) R) ^ 2 *
        ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R := by
  have hR1 : 1 ≤ R := hZ.trans hZR
  have h1R : (1 : ℕ) ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, hR1, squarefree_one, Nat.coprime_one_left W⟩
  have hG_pos : (0 : ℝ) < sqfHarmonic W Z := lt_of_lt_of_le zero_lt_one (sqfHarmonic_ge_one hZ)
  -- Drop `Squarefree (∏ r)` constraint inside `D_sqf`
  have hdrop : D_sqf K R W (yTilde R Z W i j y) ≤
      ∑ r ∈ (SqfTupleBox K R W).filter (fun r => r i ≤ Z ∧ r j ≤ Z),
        (yRest R W i j y (upd2 i j r 1 1) / (sqfHarmonic W Z) ^ 2) ^ 2 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) := by
    unfold D_sqf
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun r : Fin K → ℕ => Squarefree (∏ ℓ : Fin K, r ℓ)) (SqfTupleBox K R W))
      (f := fun r : Fin K → ℕ => (yTilde R Z W i j y r) ^ 2 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)))
      (fun _ _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
    refine h1.trans_eq ?_
    refine (Finset.sum_subset (Finset.filter_subset (fun r : Fin K → ℕ => r i ≤ Z ∧ r j ≤ Z) (SqfTupleBox K R W)) fun r hr hnr => ?_).symm.trans ?_
    · have hnot : ¬ (r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z) := fun ⟨h1, h2, h3⟩ =>
        hnr (mem_filter.mpr ⟨h1, h2, h3⟩)
      unfold yTilde; simp [hnot]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hcond : r ∈ SqfTupleBox K R W ∧ r i ≤ Z ∧ r j ≤ Z :=
        ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
      unfold yTilde; simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
  -- Pointwise bound on `yRest`
  have hJ_coord : ∀ ℓ : Fin K, (∑ a ∈ CoordSqf R W, wt1 W (A ℓ) R a / (a.totient : ℝ)) ≤ J1 W (A ℓ) R := fun ℓ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
      div_nonneg (wt1_nonneg (hA ℓ) hR2) (Nat.cast_nonneg _)
  have hI_coord : ∀ ℓ : Fin K, (∑ a ∈ CoordSqf R W, (wt1 W (A ℓ) R a) ^ 2 / (a.totient : ℝ)) ≤ I1 W (A ℓ) R := fun ℓ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hyRest_le : ∀ r' : Fin K → ℕ,
      yRest R W i j y r' ≤
        J1 W (A i) R * J1 W (A j) R * ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r' ℓ) := by
    intro r'
    unfold yRest
    have hpt : ∀ a ∈ CoordSqf R W, ∀ b ∈ CoordSqf R W,
        y (upd2 i j r' a b) / ((a.totient : ℝ) * (b.totient : ℝ)) ≤
          (wt1 W (A i) R a / (a.totient : ℝ)) * (wt1 W (A j) R b / (b.totient : ℝ)) *
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r' ℓ) := by
      intro a _ b _
      have h1 := hy_le (upd2 i j r' a b)
      have hsplit : (∏ ℓ : Fin K, wt1 W (A ℓ) R (upd2 i j r' a b ℓ)) =
          wt1 W (A i) R a * wt1 W (A j) R b * ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r' ℓ) := by
        rw [prod_split_two hij (fun ℓ => wt1 W (A ℓ) R (upd2 i j r' a b ℓ)), upd2_apply_left hij, upd2_apply_right]
        congr 1
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        rw [upd2_apply_other (mem_erase.mp (mem_erase.mp hℓ).2).1 (mem_erase.mp hℓ).1]
      rw [hsplit] at h1
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (a.totient : ℝ) * (b.totient : ℝ))
      exact h2.trans_eq (by ring)
    have hsum1 := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb
    have hfact : (∑ a ∈ CoordSqf R W, ∑ b ∈ CoordSqf R W,
          (wt1 W (A i) R a / (a.totient : ℝ)) * (wt1 W (A j) R b / (b.totient : ℝ)) *
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r' ℓ)) =
        (∑ a ∈ CoordSqf R W, wt1 W (A i) R a / (a.totient : ℝ)) *
          (∑ b ∈ CoordSqf R W, wt1 W (A j) R b / (b.totient : ℝ)) *
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r' ℓ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    rw [hfact] at hsum1
    refine hsum1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun ℓ _ => wt1_nonneg (hA ℓ) hR2)
    exact mul_le_mul (hJ_coord i) (hJ_coord j)
      (Finset.sum_nonneg fun _ _ => div_nonneg (wt1_nonneg (hA j) hR2) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => div_nonneg (wt1_nonneg (hA i) hR2) (Nat.cast_nonneg _))
  -- Factor the sum over `(SqfTupleBox K R W).filter (fun r => r i ≤ Z ∧ r j ≤ Z)`
  set BoxZ := Fintype.piFinset (fun ℓ : Fin K => if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W)
  have hfeq : (SqfTupleBox K R W).filter (fun r => r i ≤ Z ∧ r j ≤ Z) = BoxZ := by
    ext r; simp only [mem_filter, BoxZ, Fintype.mem_piFinset, mem_SqfTupleBox_iff]
    constructor
    · rintro ⟨hr, hriZ, hrjZ⟩ ℓ
      by_cases h : ℓ = i ∨ ℓ = j
      · simp only [h, ↓reduceIte, mem_CoordSqf_iff]
        rcases h with rfl | rfl
        · exact ⟨(hr ℓ).1, hriZ, (hr ℓ).2.2.1, (hr ℓ).2.2.2⟩
        · exact ⟨(hr ℓ).1, hrjZ, (hr ℓ).2.2.1, (hr ℓ).2.2.2⟩
      · simp only [h, ↓reduceIte, mem_CoordSqf_iff]; exact hr ℓ
    · intro h
      refine ⟨fun ℓ => ?_, ?_, ?_⟩
      · have hℓ := h ℓ
        by_cases hc : ℓ = i ∨ ℓ = j
        · simp only [hc, ↓reduceIte, mem_CoordSqf_iff] at hℓ
          exact ⟨hℓ.1, hℓ.2.1.trans hZR, hℓ.2.2.1, hℓ.2.2.2⟩
        · simp only [hc, ↓reduceIte, mem_CoordSqf_iff] at hℓ; exact hℓ
      · have hi := h i; simp only [true_or, ↓reduceIte, mem_CoordSqf_iff] at hi; exact hi.2.1
      · have hj := h j; simp only [or_true, ↓reduceIte, mem_CoordSqf_iff] at hj; exact hj.2.1
  refine hdrop.trans ?_
  rw [hfeq]
  have hpt_box : ∀ r ∈ BoxZ,
      (yRest R W i j y (upd2 i j r 1 1) / (sqfHarmonic W Z) ^ 2) ^ 2 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) ≤
        ((1 / (sqfHarmonic W Z) ^ 4) * (J1 W (A i) R) ^ 2 * (J1 W (A j) R) ^ 2) *
          ∏ ℓ : Fin K, if ℓ = i ∨ ℓ = j then (1 : ℝ) / ((r ℓ).totient : ℝ)
            else (wt1 W (A ℓ) R (r ℓ)) ^ 2 / ((r ℓ).totient : ℝ) := by
    intro r _
    have hyR_nn : 0 ≤ yRest R W i j y (upd2 i j r 1 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (by positivity)
    have hsq_le := pow_le_pow_left₀ hyR_nn (hyRest_le (upd2 i j r 1 1)) 2
    have hupd_prod : (∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (upd2 i j r 1 1 ℓ)) =
        ∏ ℓ ∈ (Finset.univ.erase i).erase j, wt1 W (A ℓ) R (r ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      rw [upd2_apply_other (mem_erase.mp (mem_erase.mp hℓ).2).1 (mem_erase.mp hℓ).1]
    rw [hupd_prod] at hsq_le
    have hdiv := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hsq_le (pow_nonneg hG_pos.le 4))
      (Finset.prod_nonneg (s := Finset.univ) (f := fun ℓ : Fin K => ((r ℓ).totient : ℝ)) fun _ _ => Nat.cast_nonneg _)
    have hrew_lhs : (yRest R W i j y (upd2 i j r 1 1) / (sqfHarmonic W Z) ^ 2) ^ 2 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) =
        (yRest R W i j y (upd2 i j r 1 1)) ^ 2 / (sqfHarmonic W Z) ^ 4 / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) := by ring
    rw [hrew_lhs]
    refine hdiv.trans_eq ?_
    have hprod_rhs : (∏ ℓ : Fin K, if ℓ = i ∨ ℓ = j then (1 : ℝ) / ((r ℓ).totient : ℝ)
          else (wt1 W (A ℓ) R (r ℓ)) ^ 2 / ((r ℓ).totient : ℝ)) =
        (∏ ℓ ∈ (Finset.univ.erase i).erase j, (wt1 W (A ℓ) R (r ℓ)) ^ 2) / (∏ ℓ : Fin K, ((r ℓ).totient : ℝ)) := by
      rw [prod_split_two hij (fun ℓ => if ℓ = i ∨ ℓ = j then (1 : ℝ) / ((r ℓ).totient : ℝ)
            else (wt1 W (A ℓ) R (r ℓ)) ^ 2 / ((r ℓ).totient : ℝ)),
          prod_split_two hij (fun ℓ => ((r ℓ).totient : ℝ))]
      simp only [true_or, or_true, ↓reduceIte]
      have hrest : (∏ ℓ ∈ (Finset.univ.erase i).erase j, if ℓ = i ∨ ℓ = j then (1 : ℝ) / ((r ℓ).totient : ℝ)
            else (wt1 W (A ℓ) R (r ℓ)) ^ 2 / ((r ℓ).totient : ℝ)) =
          (∏ ℓ ∈ (Finset.univ.erase i).erase j, (wt1 W (A ℓ) R (r ℓ)) ^ 2) /
            (∏ ℓ ∈ (Finset.univ.erase i).erase j, ((r ℓ).totient : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        have hlj : ℓ ≠ j := (mem_erase.mp hℓ).1
        have hli : ℓ ≠ i := (mem_erase.mp (mem_erase.mp hℓ).2).1
        simp [hli, hlj]
      rw [hrest]; ring
    rw [hprod_rhs, Finset.prod_pow]; ring
  refine (Finset.sum_le_sum hpt_box).trans ?_
  rw [← Finset.mul_sum]
  have hpi : (∑ r ∈ BoxZ, ∏ ℓ : Fin K, if ℓ = i ∨ ℓ = j then (1 : ℝ) / ((r ℓ).totient : ℝ)
        else (wt1 W (A ℓ) R (r ℓ)) ^ 2 / ((r ℓ).totient : ℝ)) =
      ∏ ℓ : Fin K, ∑ x ∈ (if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W),
        if ℓ = i ∨ ℓ = j then (1 : ℝ) / (x.totient : ℝ) else (wt1 W (A ℓ) R x) ^ 2 / (x.totient : ℝ) := by
    dsimp only [BoxZ]
    rw [Finset.prod_univ_sum (t := fun ℓ : Fin K => if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W)
      (f := fun (ℓ : Fin K) (x : ℕ) => if ℓ = i ∨ ℓ = j then (1 : ℝ) / (x.totient : ℝ)
        else (wt1 W (A ℓ) R x) ^ 2 / (x.totient : ℝ))]
  rw [hpi, prod_split_two hij]
  simp only [true_or, or_true, ↓reduceIte]
  have hGZ : (∑ x ∈ CoordSqf Z W, (1 : ℝ) / (x.totient : ℝ)) = sqfHarmonic W Z := rfl
  rw [hGZ]
  have hprod_rest : (∏ ℓ ∈ (Finset.univ.erase i).erase j,
        ∑ x ∈ (if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W),
          if ℓ = i ∨ ℓ = j then (1 : ℝ) / (x.totient : ℝ) else (wt1 W (A ℓ) R x) ^ 2 / (x.totient : ℝ)) ≤
      ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R := by
    refine prod_le_prod_nonneg (fun ℓ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun ℓ hℓ => ?_
    have hlj : ℓ ≠ j := (mem_erase.mp hℓ).1
    have hli : ℓ ≠ i := (mem_erase.mp (mem_erase.mp hℓ).2).1
    simp only [hli, hlj, or_self, ↓reduceIte]
    exact hI_coord ℓ
  have hmul_le := mul_le_mul_of_nonneg_left hprod_rest (by positivity : 0 ≤ (1 / (sqfHarmonic W Z) ^ 4 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2) * (sqfHarmonic W Z * sqfHarmonic W Z))
  have hre1 : 1 / sqfHarmonic W Z ^ 4 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2 *
        (sqfHarmonic W Z * sqfHarmonic W Z * ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R) =
      1 / sqfHarmonic W Z ^ 2 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2 *
        ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R := by
    field_simp [hG_pos.ne']
  have hre2 : (1 / sqfHarmonic W Z ^ 4 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2) *
        (sqfHarmonic W Z * sqfHarmonic W Z * ∏ ℓ ∈ (Finset.univ.erase i).erase j,
          ∑ x ∈ (if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W),
            if ℓ = i ∨ ℓ = j then (1 : ℝ) / (x.totient : ℝ) else (wt1 W (A ℓ) R x) ^ 2 / (x.totient : ℝ)) =
      (1 / sqfHarmonic W Z ^ 4 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2) *
        (sqfHarmonic W Z * sqfHarmonic W Z) * ∏ ℓ ∈ (Finset.univ.erase i).erase j,
          ∑ x ∈ (if ℓ = i ∨ ℓ = j then CoordSqf Z W else CoordSqf R W),
            if ℓ = i ∨ ℓ = j then (1 : ℝ) / (x.totient : ℝ) else (wt1 W (A ℓ) R x) ^ 2 / (x.totient : ℝ) := by ring
  linarith only [hmul_le, hre1, hre2]

/-- Complete `S3^(i, j)` upper bound for distinct coordinates `i != j`. -/
lemma S3_upper_bound {K R Z D X v0 : ℕ} {h : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ ℓ : Fin K, h ℓ ≤ D)
    (hZ : 1 ≤ Z) (hZR : Z ≤ R) (hR2 : 2 ≤ R) (hRX : R < X)
    (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    {i j : Fin K} (hij : i ≠ j)
    (A : Fin K → ℝ) (hA : ∀ ℓ, 0 ≤ A ℓ)
    {C0 : ℝ} (hC0 : 1 ≤ C0)
    (hsqf1 : ∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0)
    (hdiv_tot : ∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => r ℓ * c ℓ) ≤ y r)
    (hy_le : ∀ r, y r ≤ ∏ ℓ : Fin K, wt1 (primorial D) (A ℓ) R (r ℓ)) :
    (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % primorial D = v0 % primorial D)).filter
        (fun n => (n + h i).Prime ∧ (n + h j).Prime),
      (∑ d ∈ SqfTupleBox K R (primorial D),
        if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lambdaOfY K R (primorial D) y d else 0) ^ 2) ≤
    (101 / 100 : ℝ) * ((X : ℝ) / (primorial D : ℝ)) *
      ((1 / (sqfHarmonic (primorial D) Z) ^ 2) * (J1 (primorial D) (A i) R) ^ 2 * (J1 (primorial D) (A j) R) ^ 2 *
        ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 (primorial D) (A ℓ) R) +
    3 * (((Z : ℝ) ^ 2 * ((TupleBox K R (primorial D)).card : ℝ)) ^ 2) *
      (Real.log (R : ℝ) + C0) ^ (4 * K + 8) := by
  set W := primorial D
  set lam := lambdaOfY K R W y
  set yt := yTilde R Z W i j y
  set lamt := lambdaOfY K R W yt
  have hR1 : 1 ≤ R := hZ.trans hZR
  have hX1 : 1 ≤ X := by omega
  -- Step 1: On every prime-pair `n`, the inner sieve sum for `lam` equals the inner sieve sum for `lamt`!
  have hpair_eq : ∀ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter
        (fun n => (n + h i).Prime ∧ (n + h j).Prime),
      (∑ d ∈ SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0) ^ 2 =
      (∑ d ∈ SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lamt d else 0) ^ 2 := by
    intro n hn
    have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    have hpi : (n + h i).Prime := (mem_filter.mp hn).2.1
    have hpj : (n + h j).Prime := (mem_filter.mp hn).2.2
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hdiv : ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ
    · have hd' := mem_SqfTupleBox_iff.mp hd
      have hdi1 : d i = 1 := by
        rcases (Nat.dvd_prime hpi).mp (hdiv i) with h1 | h2
        · exact h1
        · have := (hd' i).2.1; omega
      have hdj1 : d j = 1 := by
        rcases (Nat.dvd_prime hpj).mp (hdiv j) with h1 | h2
        · exact h1
        · have := (hd' j).2.1; omega
      have hupd_eq : upd2 i j d 1 1 = d := by
        funext ℓ
        by_cases hlj : ℓ = j
        · subst hlj; rw [upd2_apply_right, hdj1]
        · by_cases hli : ℓ = i
          · subst hli; rw [upd2_apply_left hij, hdi1]
          · rw [upd2_apply_other hli hlj]
      have hlamt_eq : lamt d = lam d := by
        dsimp only [lamt, yt, lam]
        rw [lambdaOfY_yTilde_eq hij hZ hZR y d, hdi1, hdj1, selberg1D_one hZ, hupd_eq]; ring
      simp [hdiv, hlamt_eq]
    · simp [hdiv]
  rw [Finset.sum_congr rfl hpair_eq]
  -- Step 2: Drop the prime-pair filter since squares are nonneg
  have hdrop_prime : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter
          (fun n => (n + h i).Prime ∧ (n + h j).Prime),
        (∑ d ∈ SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lamt d else 0) ^ 2) ≤
      ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        (∑ d ∈ SqfTupleBox K R W, if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lamt d else 0) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  -- Step 3: Support `Supp3` of `lamt`, its cardinality bound, and its coefficient bound
  set Supp3 := (SqfTupleBox K R W).filter (fun d => d i ≤ Z ∧ d j ≤ Z ∧ upd2 i j d 1 1 ∈ TupleBox K R W)
  have hSupp3_sub : Supp3 ⊆ SqfTupleBox K R W := Finset.filter_subset _ _
  have hSupp3_zero : ∀ d ∈ SqfTupleBox K R W, d ∉ Supp3 → lamt d = 0 := by
    intro d hd hnd
    dsimp only [lamt, yt]
    rw [lambdaOfY_yTilde_eq hij hZ hZR y d]
    by_cases hdi : d i ≤ Z
    · by_cases hdj : d j ≤ Z
      · have hnot_tb : upd2 i j d 1 1 ∉ TupleBox K R W := fun htb => hnd (mem_filter.mpr ⟨hd, hdi, hdj, htb⟩)
        rw [lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnot_tb, mul_zero]
      · have hnotj : d j ∉ CoordSqf Z W := fun hm => hdj (mem_CoordSqf_iff.mp hm).2.1
        rw [selberg1D_eq_zero_of_not_mem hnotj]; ring
    · have hnoti : d i ∉ CoordSqf Z W := fun hm => hdi (mem_CoordSqf_iff.mp hm).2.1
      rw [selberg1D_eq_zero_of_not_mem hnoti]; ring
  have hSupp3_card : (Supp3.card : ℝ) ≤ (Z : ℝ) ^ 2 * ((TupleBox K R W).card : ℝ) := by
    let enc : (Fin K → ℕ) → ℕ × ℕ × (Fin K → ℕ) := fun d => (d i, d j, upd2 i j d 1 1)
    have hmaps : Supp3.image enc ⊆ (Finset.Icc 1 Z) ×ˢ (Finset.Icc 1 Z) ×ˢ (TupleBox K R W) := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨hd_sq, hdi, hdj, htb⟩ := mem_filter.mp hd
      have hd' := mem_SqfTupleBox_iff.mp hd_sq
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hd' i).1, hdi⟩, mem_product.mpr ⟨mem_Icc.mpr ⟨(hd' j).1, hdj⟩, htb⟩⟩
    have hinj_enc : Set.InjOn enc (Supp3 : Set (Fin K → ℕ)) := by
      intro d1 _ d2 _ heq
      have h1 : d1 i = d2 i := congrArg Prod.fst heq
      have h2 : d1 j = d2 j := congrArg (fun x => x.2.1) heq
      have h3 : upd2 i j d1 1 1 = upd2 i j d2 1 1 := congrArg (fun x => x.2.2) heq
      funext ℓ
      by_cases hlj : ℓ = j
      · subst hlj; exact h2
      · by_cases hli : ℓ = i
        · subst hli; exact h1
        · have := congrFun h3 ℓ; rwa [upd2_apply_other hli hlj, upd2_apply_other hli hlj] at this
    have hcard_nat : Supp3.card ≤ Z * (Z * (TupleBox K R W).card) := by
      calc
        Supp3.card = (Supp3.image enc).card := (Finset.card_image_of_injOn hinj_enc).symm
        _ ≤ ((Finset.Icc 1 Z) ×ˢ (Finset.Icc 1 Z) ×ˢ (TupleBox K R W)).card := Finset.card_le_card hmaps
        _ = Z * (Z * (TupleBox K R W).card) := by simp [Finset.card_product, Nat.card_Icc]
    have hcast : (Supp3.card : ℝ) ≤ ((Z * (Z * (TupleBox K R W).card) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    push_cast at hcast
    linarith only [hcast, show (Z : ℝ) * ((Z : ℝ) * ((TupleBox K R W).card : ℝ)) = (Z : ℝ) ^ 2 * ((TupleBox K R W).card : ℝ) by ring]
  set B3 : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K + 4)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR1)
  have hB3_nn : 0 ≤ B3 := by dsimp only [B3]; positivity
  have hy_abs_le1 : ∀ r, |y r| ≤ 1 := fun r => by
    rw [abs_of_nonneg (hy_nn r)]
    exact (hy_le r).trans (prod_le_one_nonneg (fun ℓ _ => wt1_nonneg (hA ℓ) hR2) fun ℓ _ => wt1_le_one (hA ℓ) hR2)
  have hB3 : ∀ d ∈ Supp3, |lamt d| ≤ B3 := by
    intro d _
    dsimp only [lamt, yt, B3]
    rw [lambdaOfY_yTilde_eq hij hZ hZR y d, abs_mul, abs_mul]
    have hlog_ZR : Real.log (Z : ℝ) + C0 ≤ Real.log (R : ℝ) + C0 := by
      have := Real.log_le_log (show (0 : ℝ) < (Z : ℝ) by exact_mod_cast hZ) (show (Z : ℝ) ≤ (R : ℝ) by exact_mod_cast hZR)
      linarith
    have h1 : |selberg1D W Z (d i)| ≤ (Real.log (R : ℝ) + C0) ^ 2 :=
      (abs_selberg1D_le hZ hC0 hsqf1 hdiv_tot (d i)).trans
        (pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ (Z : ℝ) by exact_mod_cast hZ); linarith) hlog_ZR 2)
    have h2 : |selberg1D W Z (d j)| ≤ (Real.log (R : ℝ) + C0) ^ 2 :=
      (abs_selberg1D_le hZ hC0 hsqf1 hdiv_tot (d j)).trans
        (pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ (Z : ℝ) by exact_mod_cast hZ); linarith) hlog_ZR 2)
    have h3 : |lambdaOfY K R W y (upd2 i j d 1 1)| ≤ (Real.log (R : ℝ) + C0) ^ (2 * K) :=
      abs_lambdaOfY_le hR1 y hC0 hsqf1 hdiv_tot hy_abs_le1 (upd2 i j d 1 1)
    have h12 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
    refine h123.trans_eq ?_
    rw [← pow_add, ← pow_add]; ring_nf
  -- Step 4: Apply `S1_sum_approx`, `Q1_bounds`, and `D_sqf_yTilde_le`
  have hS1 := S1_sum_approx (v0 := v0) hinj hbd hX1 lamt Supp3 hSupp3_sub hSupp3_zero hB3_nn hB3
  have hQ1 := (Q1_bounds hR1 hD yt (fun r hr => yTilde_supp i j y hr) (yTilde_nonneg i j y hy_nn)
    (yTilde_dec hij y hy_nn hy_dec)).2
  have hDsqf := D_sqf_yTilde_le hij hZ hZR hR2 A hA y hy_nn hy_le
  rw [abs_le] at hS1
  have hmain : ((X : ℝ) / (W : ℝ)) * Q1 K R W lamt ≤
      (101 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
        ((1 / (sqfHarmonic W Z) ^ 2) * (J1 W (A i) R) ^ 2 * (J1 W (A j) R) ^ 2 *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R) := by
    have h1 := mul_le_mul_of_nonneg_left (hQ1.trans (mul_le_mul_of_nonneg_left hDsqf (by norm_num)))
      (by positivity : 0 ≤ (X : ℝ) / (W : ℝ))
    have hre : (X : ℝ) / (W : ℝ) * ((101 / 100 : ℝ) *
        (1 / sqfHarmonic W Z ^ 2 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2 *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R)) =
        (101 / 100 : ℝ) * ((X : ℝ) / (W : ℝ)) *
        (1 / sqfHarmonic W Z ^ 2 * J1 W (A i) R ^ 2 * J1 W (A j) R ^ 2 *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, I1 W (A ℓ) R) := by ring
    linarith only [h1, hre]
  have herr : 3 * (Supp3.card : ℝ) ^ 2 * B3 ^ 2 ≤
      3 * (((Z : ℝ) ^ 2 * ((TupleBox K R W).card : ℝ)) ^ 2) * (Real.log (R : ℝ) + C0) ^ (4 * K + 8) := by
    have hsq_card := pow_le_pow_left₀ (Nat.cast_nonneg _) hSupp3_card 2
    have hB3_sq : B3 ^ 2 = (Real.log (R : ℝ) + C0) ^ (4 * K + 8) := by
      dsimp only [B3]; rw [← pow_mul]; congr 1; ring
    rw [hB3_sq]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_card (by norm_num : (0 : ℝ) ≤ 3))
      (pow_nonneg (show 0 ≤ Real.log (R : ℝ) + C0 by linarith) (4 * K + 8))
    linarith only [hmul]
  linarith only [hdrop_prime, hS1.2, hmain, herr]

end TZPS

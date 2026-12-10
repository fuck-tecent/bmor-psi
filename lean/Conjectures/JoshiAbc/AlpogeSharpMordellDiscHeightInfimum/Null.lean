import Mathlib

open MvPolynomial

namespace DNU

/-- 阿基米德：自然数 ≥ 1 的绝对值 ≥ 1。 -/
theorem one_le_abv_natCast_of_not_na {E : Type} [Field E] [CharZero E] (v : AbsoluteValue E ℝ)
    (hv : ¬ IsNonarchimedean v) (k : ℕ) (hk : 1 ≤ k) : 1 ≤ v (k : E) := by
  have hnb : ¬ ∀ n : ℕ, v (n : E) ≤ 1 := by
    intro h
    apply hv
    let _ : NormedField E := v.toNormedField
    have hU : IsUltrametricDist E :=
      IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one (fun n => h n)
    exact IsUltrametricDist.isNonarchimedean_norm
  let f : AbsoluteValue ℚ ℝ :=
    { toFun := fun q => v (algebraMap ℚ E q)
      map_mul' := fun x y => by simp
      nonneg' := fun x => v.nonneg _
      eq_zero' := fun x => by simp, add_le' := fun x y => by simpa using v.add_le _ _ }
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · have hf : ¬ ∀ n : ℕ, f n ≤ 1 := by
      intro h; apply hnb; intro n; simpa [f] using h n
    have := Rat.AbsoluteValue.one_lt_of_not_bounded hf h1
    simp only [f] at this
    exact le_of_lt (by simpa using this)
  · have : k = 1 := by omega
    subst this; simp

theorem na_sum_le {E : Type} [Field E] (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v)
    {α : Type*} (s : Finset α) (f : α → E) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- 首一整系数多项式的根：任意绝对值下的 Cauchy 界与非阿基米德下 ≤ 1。 -/
theorem abv_rt_le {E : Type} [Field E] (v : AbsoluteValue E ℝ) (p : Polynomial ℤ)
    (hp : p.Monic) (x : E) (hx : Polynomial.aeval x p = 0) :
    v x ≤ max 1 (∑ k ∈ Finset.range p.natDegree, (|p.coeff k| : ℝ)) ∧
      (IsNonarchimedean v → v x ≤ 1) := by
  set m := p.natDegree
  have hsum : x ^ m = - ∑ k ∈ Finset.range m, (p.coeff k : E) * x ^ k := by
    have h := hx
    rw [hp.as_sum] at h
    simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, eq_intCast] at h
    simp only [map_intCast] at h
    linear_combination h
  by_cases hx1 : v x ≤ 1
  · exact ⟨le_trans hx1 (le_max_left _ _), fun _ => hx1⟩
  push Not at hx1
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hsum; simp at hsum
    · exact h0
  have hvx : 0 < v x := by linarith
  have hpow : ∀ k ∈ Finset.range m, v x ^ k ≤ v x ^ (m - 1) := by
    intro k hk
    exact pow_le_pow_right₀ hx1.le (by simp at hk; omega)
  have hvm : v x ^ m = v x ^ (m - 1) * v x := by
    rw [← pow_succ]; congr 1; omega
  constructor
  · apply le_max_of_le_right
    have h1 : v x ^ m ≤ (∑ k ∈ Finset.range m, (|p.coeff k| : ℝ)) * v x ^ (m - 1) := by
      rw [← v.map_pow, hsum, v.map_neg, Finset.sum_mul]
      refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [v.map_mul, v.map_pow]
      have hc : v (p.coeff k : E) ≤ |(p.coeff k : ℝ)| := by
        rw [← v.apply_natAbs_eq]
        have := v.apply_nat_le_self (p.coeff k).natAbs
        simpa [Nat.cast_natAbs] using this
      exact mul_le_mul hc (hpow k hk) (pow_nonneg (v.nonneg _) _) (abs_nonneg _)
    rw [hvm] at h1
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hvx (m - 1))
  · intro hna
    exfalso
    have h1 : v x ^ m ≤ v x ^ (m - 1) := by
      rw [← v.map_pow, hsum, v.map_neg]
      refine na_sum_le v hna _ _ (pow_nonneg (v.nonneg _) _) fun k hk => ?_
      rw [v.map_mul, v.map_pow]
      have hc : v (p.coeff k : E) ≤ 1 := hna.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
      calc v (p.coeff k : E) * v x ^ k ≤ 1 * v x ^ (m - 1) :=
            mul_le_mul hc (hpow k hk) (pow_nonneg (v.nonneg _) _) zero_le_one
        _ = v x ^ (m - 1) := one_mul _
    rw [hvm] at h1
    have : v x ^ (m - 1) * v x ≤ v x ^ (m - 1) * 1 := by simpa using h1
    have := le_of_mul_le_mul_left this (pow_pos hvx _)
    linarith

theorem mono_le {σ E : Type} [Field E] (v : AbsoluteValue E ℝ) (w : σ → ℕ) (z : σ → E) {M : ℝ}
    (hM : ∀ j, v (z j) ≤ M ^ w j) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, z i ^ d i) ≤ M ^ (Finsupp.weight w d) := by
  rw [v.map_prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i hi
  rw [v.map_pow, smul_eq_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (v.nonneg _) (hM i) _

theorem eval_le_arch {σ F E : Type} [Field F] [Field E] (f : F →+* E) (v : AbsoluteValue E ℝ)
    (w : σ → ℕ) (z : σ → E) {M : ℝ} (_hM0 : 0 ≤ M) (hM : ∀ j, v (z j) ≤ M ^ w j)
    (g : MvPolynomial σ F) {W : ℕ} (hg : IsWeightedHomogeneous w g W) :
    v (eval₂ f z g) ≤ (∑ d ∈ g.support, v (f (g.coeff d))) * M ^ W := by
  rw [eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [v.map_mul]
  have hW : Finsupp.weight w d = W := hg (mem_support_iff.1 hd)
  exact mul_le_mul_of_nonneg_left (hW ▸ mono_le v w z hM d) (v.nonneg _)

theorem eval_le_na {σ F E : Type} [Field F] [Field E] (f : F →+* E) (v : AbsoluteValue E ℝ)
    (hna : IsNonarchimedean v)
    (w : σ → ℕ) (z : σ → E) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j, v (z j) ≤ M ^ w j)
    (g : MvPolynomial σ F) {W : ℕ} (hg : IsWeightedHomogeneous w g W) (t : E)
    (ht : ∀ d ∈ g.support, v (t * f (g.coeff d)) ≤ 1) :
    v (t * eval₂ f z g) ≤ M ^ W := by
  rw [eval₂_eq, Finset.mul_sum]
  refine na_sum_le v hna _ _ (pow_nonneg hM0 _) fun d hd => ?_
  rw [← mul_assoc, v.map_mul]
  have hW : Finsupp.weight w d = W := hg (mem_support_iff.1 hd)
  calc v (t * f (g.coeff d)) * v (∏ i ∈ d.support, z i ^ d i) ≤ 1 * M ^ W :=
        mul_le_mul (ht d hd) (hW ▸ mono_le v w z hM d) (v.nonneg _) zero_le_one
    _ = M ^ W := one_mul _

theorem pow_split {M P : ℝ} (hP : 0 ≤ P) (hPM : P ≤ M) {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) :
    M ^ (e - d) * P ^ d ≤ M ^ (e - 1) * P := by
  have hM : 0 ≤ M := hP.trans hPM
  have h1 : P ^ d = P ^ (d - 1) * P := by rw [← pow_succ]; congr 1; omega
  have h2 : M ^ (e - 1) = M ^ (e - d) * M ^ (d - 1) := by rw [← pow_add]; congr 1; omega
  rw [h1, h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP hPM _) (pow_nonneg hM _)) hP

theorem exists_int_mul_integral (F : Type) [Field F] [NumberField F] (c : F) :
    ∃ y : ℤ, y ≠ 0 ∧ IsIntegral ℤ (y • c) := by
  have h : IsAlgebraic ℤ c := IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ c)
  obtain ⟨y, hy, hi⟩ := h.exists_integral_multiple
  exact ⟨y, hy, hi⟩


theorem pow_mem_span_of_zeroLocus {F : Type*} [Field F] {σ ι : Type*} [Finite σ]
    (Φ : ι → MvPolynomial σ F)
    (h : ∀ x : σ → AlgebraicClosure F, (∀ i, aeval x (Φ i) = 0) → x = 0) (j : σ) :
    ∃ N : ℕ, X j ^ N ∈ Ideal.span (Set.range Φ) := by
  have hmem : (X j : MvPolynomial σ F) ∈
      vanishingIdeal F (zeroLocus (AlgebraicClosure F) (Ideal.span (Set.range Φ))) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := h x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
    subst hx0
    simp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  exact hmem

theorem exists_homog_combo {F : Type*} [Field F] {σ ι : Type*} [Fintype ι]
    (a : σ → ℕ) (w : ι → ℕ) (Φ : ι → MvPolynomial σ F)
    (hΦ : ∀ i, IsWeightedHomogeneous a (Φ i) (w i)) {p : MvPolynomial σ F} {n : ℕ}
    (hp : IsWeightedHomogeneous a p n) (hmem : p ∈ Ideal.span (Set.range Φ)) :
    ∃ g : ι → MvPolynomial σ F, p = ∑ i, g i * Φ i ∧
      ∀ i, IsWeightedHomogeneous a (g i) (n - w i) ∧ (n < w i → g i = 0) := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  refine ⟨fun i => if w i ≤ n then weightedHomogeneousComponent a (n - w i) (c i) else 0,
    ?_, fun i => ⟨?_, fun hi => by simp [not_le.2 hi]⟩⟩
  · have h1 : p = weightedHomogeneousComponent a n p :=
      (IsWeightedHomogeneous.weightedHomogeneousComponent_same hp).symm
    rw [h1, ← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i ≤ n
    · simp only [hi, ite_true]
      exact weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (hΦ i) hi
    · simp only [hi, ite_false, zero_mul]
      rw [← sum_weightedHomogeneousComponent a (c i)]
      rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (c i)), Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
        ((weightedHomogeneousComponent_isWeightedHomogeneous k (c i)).mul (hΦ i)) (by omega)
  · dsimp only
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _

theorem arch_coeff_bound (F : Type) [Field F] [NumberField F] (c : F) :
    ∃ B : ℝ, ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : AbsoluteValue E ℝ),
      ¬ IsNonarchimedean v → v (algebraMap F E c) ≤ B := by
  obtain ⟨y, hy, hi⟩ := exists_int_mul_integral F c
  obtain ⟨p, hpm, hp⟩ := hi
  refine ⟨max 1 (∑ k ∈ Finset.range p.natDegree, (|p.coeff k| : ℝ)), ?_⟩
  intro E _ _ _ v hv
  have hx : Polynomial.aeval (algebraMap F E (y • c)) p = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hp, map_zero]
  have h1 := (abv_rt_le v p hpm _ hx).1
  have hxy : algebraMap F E (y • c) = (y : E) * algebraMap F E c := by
    rw [zsmul_eq_mul, map_mul, map_intCast]
  rw [hxy, v.map_mul] at h1
  have hy1 : 1 ≤ v (y : E) := by
    rw [← v.apply_natAbs_eq]
    exact one_le_abv_natCast_of_not_na v hv _ (Int.natAbs_pos.2 hy)
  calc v (algebraMap F E c) = 1 * v (algebraMap F E c) := (one_mul _).symm
    _ ≤ v (y : E) * v (algebraMap F E c) := mul_le_mul_of_nonneg_right hy1 (v.nonneg _)
    _ ≤ _ := h1

theorem na_integral_le_one (F : Type) [Field F] (E : Type) [Field E] [Algebra F E]
    (v : AbsoluteValue E ℝ) (hv : IsNonarchimedean v) (c : F) (hc : IsIntegral ℤ c) :
    v (algebraMap F E c) ≤ 1 := by
  obtain ⟨p, hpm, hp⟩ := hc
  have hx : Polynomial.aeval (algebraMap F E c) p = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hp, map_zero]
  exact (abv_rt_le v p hpm _ hx).2 hv

end DNU

namespace DLNull

noncomputable section

open MvPolynomial

theorem weighted_null_bound (F : Type) [Field F] [NumberField F] {n r : ℕ}
    (w : Fin n → ℕ) (hw : ∀ l, 0 < w l) (Φ : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) (hΦ : ∀ i, IsWeightedHomogeneous w (Φ i) (d i))
    (hzero : ∀ z : Fin n → AlgebraicClosure F,
      (∀ i, eval z ((Φ i).map (algebraMap F (AlgebraicClosure F))) = 0) → z = 0) :
    ∃ (a : NumberField.RingOfIntegers F) (D : ℕ) (C : ℝ), a ≠ 0 ∧ 0 < D ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : AbsoluteValue E ℝ) (z : Fin n → E),
        let Ψ : Fin r → E := fun i => eval z ((Φ i).map (algebraMap F E))
        (IsNonarchimedean v →
          v (algebraMap F E a) * (⨆ l, (v (z l)) ^ ((w l : ℝ)⁻¹)) ^ D ≤
            (⨆ i, (v (Ψ i)) ^ ((d i : ℝ)⁻¹)) ^ D) ∧
        (¬ IsNonarchimedean v →
          (⨆ l, (v (z l)) ^ ((w l : ℝ)⁻¹)) ≤ C * ⨆ i, (v (Ψ i)) ^ ((d i : ℝ)⁻¹)) := by
  classical
  have hz' : ∀ z : Fin n → AlgebraicClosure F, (∀ i, aeval z (Φ i) = 0) → z = 0 := by
    intro z hz
    apply hzero z
    intro i
    simpa [eval_map, aeval_def] using hz i
  have hN := DNU.pow_mem_span_of_zeroLocus Φ hz'
  choose N hN using hN
  have hN1 : ∀ l, (X l : MvPolynomial (Fin n) F) ^ (N l + 1) ∈ Ideal.span (Set.range Φ) := by
    intro l
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (hN l)
  have hXh : ∀ l, IsWeightedHomogeneous w ((X l : MvPolynomial (Fin n) F) ^ (N l + 1))
      ((N l + 1) * w l) := by
    intro l
    have := (isWeightedHomogeneous_X F w l).pow (N l + 1)
    simpa [smul_eq_mul] using this
  have hg := fun l => DNU.exists_homog_combo w d Φ hΦ (hXh l) (hN1 l)
  choose g hgsum hgh using hg
  let S : Finset F := Finset.univ.biUnion fun l => Finset.univ.biUnion fun i =>
    (g l i).support.image fun dd => (g l i).coeff dd
  have hcS : ∀ l i dd, dd ∈ (g l i).support → (g l i).coeff dd ∈ S := by
    intro l i dd hd
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨l, i, dd, hd, rfl⟩
  choose y hy0 hyi using DNU.exists_int_mul_integral F
  let A : ℤ := ∏ c ∈ S, y c
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => hy0 c
  have hAint : ∀ c ∈ S, IsIntegral ℤ (A • c) := by
    intro c hc
    have : A = (∏ c' ∈ S.erase c, y c') * y c := (Finset.prod_erase_mul _ _ hc).symm
    rw [this, mul_smul]
    exact (hyi c).zsmul _
  choose B hB using DNU.arch_coeff_bound F
  let Kl : Fin n → Fin r → ℝ := fun l i => ∑ dd ∈ (g l i).support, |B ((g l i).coeff dd)|
  have hKl0 : ∀ l i, 0 ≤ Kl l i := fun l i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let K : ℝ := ∑ l, ∑ i, Kl l i
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => hKl0 l i
  refine ⟨(A : NumberField.RingOfIntegers F), 1, 1 + K, ?_, one_pos, ?_⟩
  · intro h
    apply hA0
    have := congrArg (algebraMap (NumberField.RingOfIntegers F) F) h
    simpa using this
  intro E _ _ _ v z
  dsimp only
  simp only [eval_map, pow_one]
  set f := algebraMap F E with hf
  set M := ⨆ l, v (z l) ^ ((w l : ℝ)⁻¹) with hMdef
  set P := ⨆ i, v (eval₂ f z (Φ i)) ^ ((d i : ℝ)⁻¹) with hPdef
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun l => Real.rpow_nonneg (v.nonneg _) _
  have hP0 : 0 ≤ P := Real.iSup_nonneg fun i => Real.rpow_nonneg (v.nonneg _) _
  have hzM : ∀ j, v (z j) ≤ M ^ w j := by
    intro j
    have h1 : v (z j) ^ ((w j : ℝ)⁻¹) ≤ M :=
      Finite.le_ciSup (fun l => v (z l) ^ ((w l : ℝ)⁻¹)) j
    calc v (z j) = (v (z j) ^ ((w j : ℝ)⁻¹)) ^ (w j) :=
          (Real.rpow_inv_natCast_pow (v.nonneg _) (hw j).ne').symm
      _ ≤ M ^ w j := pow_le_pow_left₀ (Real.rpow_nonneg (v.nonneg _) _) h1 _
  have hΨP : ∀ i, v (eval₂ f z (Φ i)) ≤ P ^ d i := by
    intro i
    have h1 : v (eval₂ f z (Φ i)) ^ ((d i : ℝ)⁻¹) ≤ P :=
      Finite.le_ciSup (fun i => v (eval₂ f z (Φ i)) ^ ((d i : ℝ)⁻¹)) i
    calc v (eval₂ f z (Φ i)) = (v (eval₂ f z (Φ i)) ^ ((d i : ℝ)⁻¹)) ^ (d i) :=
          (Real.rpow_inv_natCast_pow (v.nonneg _) (hd i).ne').symm
      _ ≤ P ^ d i := pow_le_pow_left₀ (Real.rpow_nonneg (v.nonneg _) _) h1 _
  -- 取达到最大值的下标
  have hmax : 0 < M → ∃ l, v (z l) ^ (N l + 1) = M ^ ((N l + 1) * w l) ∧
      z l ^ (N l + 1) = ∑ i, eval₂ f z (g l i) * eval₂ f z (Φ i) := by
    intro hMpos
    have hne : Nonempty (Fin n) := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have : M = 0 := by rw [hMdef]; exact Real.iSup_of_isEmpty _
      linarith
    obtain ⟨l, hl⟩ := exists_eq_ciSup_of_finite (f := fun l => v (z l) ^ ((w l : ℝ)⁻¹))
    refine ⟨l, ?_, ?_⟩
    · have h1 : v (z l) = M ^ w l := by
        rw [hMdef, ← hl]
        exact (Real.rpow_inv_natCast_pow (v.nonneg _) (hw l).ne').symm
      rw [h1, ← pow_mul, mul_comm]
    · have := congrArg (eval₂Hom f z) (hgsum l)
      simpa [map_sum, map_mul, map_pow] using this
  -- 每一项的界
  have hterm : ∀ l i, P ≤ M → (N l + 1) * w l < d i ∨
      (d i ≤ (N l + 1) * w l ∧ IsWeightedHomogeneous w (g l i) ((N l + 1) * w l - d i)) := by
    intro l i _
    rcases Nat.lt_or_ge ((N l + 1) * w l) (d i) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (hgh l i).1⟩
  have he1 : ∀ l, 1 ≤ (N l + 1) * w l := fun l => Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (hw l).ne')
  constructor
  · intro hna
    have hvA : v (f (((A : NumberField.RingOfIntegers F)) : F)) ≤ 1 := by
      simp only [map_intCast, hf]
      exact hna.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
    rcases le_or_gt M P with hMP | hMP
    · calc v (f ((A : NumberField.RingOfIntegers F) : F)) * M ≤ 1 * M :=
            mul_le_mul_of_nonneg_right hvA hM0
        _ = M := one_mul _
        _ ≤ P := hMP
    have hMpos : 0 < M := lt_of_le_of_lt hP0 hMP
    obtain ⟨l, hl1, hl2⟩ := hmax hMpos
    set t := f ((A : NumberField.RingOfIntegers F) : F) with ht
    set e := (N l + 1) * w l with he
    have hbound : ∀ i, v (t * eval₂ f z (g l i) * eval₂ f z (Φ i)) ≤ M ^ (e - 1) * P := by
      intro i
      have hR : 0 ≤ M ^ (e - 1) * P := mul_nonneg (pow_nonneg hM0 _) hP0
      rcases hterm l i hMP.le with h | ⟨h, hh⟩
      · rw [(hgh l i).2 h]; simpa using hR
      · have hc : ∀ dd ∈ (g l i).support, v (t * f ((g l i).coeff dd)) ≤ 1 := by
          intro dd hdd
          have := DNU.na_integral_le_one F E v hna _ (hAint _ (hcS l i dd hdd))
          rw [ht, ← map_mul]
          simpa [zsmul_eq_mul] using this
        have h1 := DNU.eval_le_na f v hna w z hM0 hzM (g l i) hh t hc
        rw [v.map_mul]
        calc v (t * eval₂ f z (g l i)) * v (eval₂ f z (Φ i)) ≤ M ^ (e - d i) * P ^ d i :=
              mul_le_mul h1 (hΨP i) (v.nonneg _) (pow_nonneg hM0 _)
          _ ≤ M ^ (e - 1) * P := DNU.pow_split hP0 hMP.le (hd i) h
    have hsum : v t * M ^ e ≤ M ^ (e - 1) * P := by
      rw [← hl1, ← v.map_pow, ← v.map_mul, hl2, Finset.mul_sum]
      refine DNU.na_sum_le v hna _ _ (mul_nonneg (pow_nonneg hM0 _) hP0) fun i _ => ?_
      rw [← mul_assoc]
      exact hbound i
    have hMe : M ^ e = M ^ (e - 1) * M := by
      rw [← pow_succ]; congr 1; have := he1 l; omega
    rw [hMe, mul_left_comm] at hsum
    exact le_of_mul_le_mul_left hsum (pow_pos hMpos _)
  · intro hna
    rcases le_or_gt M P with hMP | hMP
    · nlinarith
    have hMpos : 0 < M := lt_of_le_of_lt hP0 hMP
    obtain ⟨l, hl1, hl2⟩ := hmax hMpos
    set e := (N l + 1) * w l with he
    have hbound : ∀ i, v (eval₂ f z (g l i) * eval₂ f z (Φ i)) ≤ Kl l i * (M ^ (e - 1) * P) := by
      intro i
      have hR : 0 ≤ Kl l i * (M ^ (e - 1) * P) :=
        mul_nonneg (hKl0 l i) (mul_nonneg (pow_nonneg hM0 _) hP0)
      rcases hterm l i hMP.le with h | ⟨h, hh⟩
      · rw [(hgh l i).2 h]; simpa using hR
      · have h1 := DNU.eval_le_arch f v w z hM0 hzM (g l i) hh
        have hc : (∑ dd ∈ (g l i).support, v (f ((g l i).coeff dd))) ≤ Kl l i :=
          Finset.sum_le_sum fun dd _ => (hB _ E v hna).trans (le_abs_self _)
        rw [v.map_mul]
        calc v (eval₂ f z (g l i)) * v (eval₂ f z (Φ i))
            ≤ (Kl l i * M ^ (e - d i)) * P ^ d i :=
              mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hM0 _)))
                (hΨP i) (v.nonneg _) (mul_nonneg (hKl0 l i) (pow_nonneg hM0 _))
          _ = Kl l i * (M ^ (e - d i) * P ^ d i) := by ring
          _ ≤ Kl l i * (M ^ (e - 1) * P) :=
              mul_le_mul_of_nonneg_left (DNU.pow_split hP0 hMP.le (hd i) h) (hKl0 l i)
    have hKl : ∑ i, Kl l i ≤ K :=
      Finset.single_le_sum (f := fun l => ∑ i, Kl l i)
        (fun l _ => Finset.sum_nonneg fun i _ => hKl0 l i) (Finset.mem_univ l)
    have hsum : M ^ e ≤ K * (M ^ (e - 1) * P) := by
      rw [← hl1, ← v.map_pow, hl2]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hbound i).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hKl (mul_nonneg (pow_nonneg hM0 _) hP0)
    have hMe : M ^ e = M ^ (e - 1) * M := by
      rw [← pow_succ]; congr 1; have := he1 l; omega
    rw [hMe, mul_left_comm] at hsum
    have := le_of_mul_le_mul_left hsum (pow_pos hMpos _)
    nlinarith

end

end DLNull

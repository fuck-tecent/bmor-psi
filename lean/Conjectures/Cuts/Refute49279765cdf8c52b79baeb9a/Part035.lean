import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part005
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part032

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

def dyadicFactorBlock (U X j : ℕ) : Finset ℕ :=
  (Finset.Ioc U X).filter (fun n => Nat.log 2 n = j)

theorem mem_dyadicFactorBlock {U X j n : ℕ} :
    n ∈ dyadicFactorBlock U X j ↔ U < n ∧ n ≤ X ∧ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
  rw [dyadicFactorBlock, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnU, hnX⟩, rfl⟩
    exact ⟨hnU, hnX, Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt hnU).ne',
      Nat.lt_pow_succ_log_self (by decide) n⟩
  · rintro ⟨hnU, hnX, hlo, hhi⟩
    refine ⟨⟨hnU, hnX⟩, le_antisymm ?_ ?_⟩
    · apply Nat.lt_succ_iff.mp
      exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hhi
    · exact (Nat.le_log_iff_pow_le (by decide) (Nat.zero_lt_of_lt hnU).ne').mpr hlo

theorem card_dyadicFactorBlock_le (U X j : ℕ) :
    (dyadicFactorBlock U X j).card ≤ 2 ^ j := by
  have hsub : dyadicFactorBlock U X j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) :=
    fun _ hn => Finset.mem_Ico.mpr (mem_dyadicFactorBlock.mp hn).2.2
  simpa only [Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_left] using
    Finset.card_le_card hsub

theorem dyadicFactorBlock_eq_Icc (U X j : ℕ) :
    dyadicFactorBlock U X j =
      Finset.Icc (max (U + 1) (2 ^ j)) (min X (2 ^ (j + 1) - 1)) := by
  have hupper : 0 < (2 : ℕ) ^ (j + 1) := by positivity
  ext n
  simp only [mem_dyadicFactorBlock, Finset.mem_Icc, max_le_iff, le_min_iff]
  omega

theorem sum_eq_dyadicFactorBlocks {R : Type*} [AddCommMonoid R] (U X : ℕ) (f : ℕ → R) :
    ∑ n ∈ Finset.Ioc U X, f n =
      ∑ j ∈ Finset.range (Nat.log 2 X + 1), ∑ n ∈ dyadicFactorBlock U X j, f n := by
  symm
  apply Finset.sum_fiberwise_of_maps_to
  intro n hn
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ioc.mp hn).2))

def vaughanTypeIIKernel (A : Finset ℕ) (F : ℕ → ℂ) (d m : ℕ) : ℂ :=
  if d * m ∈ A then F (d * m) else 0

noncomputable def vaughanTypeIIBlock (X U V i j : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ dyadicFactorBlock U X i, ∑ m ∈ dyadicFactorBlock V X j,
    (ArithmeticFunction.moebius d : ℂ) * (vaughanTypeIIRight V m : ℂ) * vaughanTypeIIKernel A F d m

theorem dyadic_product_le_of_vaughanTypeIIBlock_ne_zero {X U V i j : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.Ioc 0 X) {F : ℕ → ℂ}
    (h : vaughanTypeIIBlock X U V i j A F ≠ 0) :
    2 ^ i * 2 ^ j ≤ X := by
  by_contra! hX
  apply h
  unfold vaughanTypeIIBlock
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro m hm
  have hprod : X < d * m :=
    hX.trans_le (Nat.mul_le_mul (mem_dyadicFactorBlock.mp hd).2.2.1
      (mem_dyadicFactorBlock.mp hm).2.2.1)
  have hnot : d * m ∉ A := fun hmA => (not_le_of_gt hprod) (Finset.mem_Ioc.mp (hA hmA)).2
  simp [vaughanTypeIIKernel, hnot]

theorem norm_vaughanTypeIIBlock_le_card_mul {X U V i j : ℕ} (hX : 0 < X)
    (A : Finset ℕ) (F : ℕ → ℂ) (hF : ∀ n ∈ A, ‖F n‖ ≤ 1) :
    ‖vaughanTypeIIBlock X U V i j A F‖ ≤ (dyadicFactorBlock U X i).card *
      ((dyadicFactorBlock V X j).card : ℝ) * Real.log (X : ℝ) := by
  let s := dyadicFactorBlock U X i
  let t := dyadicFactorBlock V X j
  let L := Real.log (X : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hX)
  have hpoint (d m : ℕ) (hm : m ∈ t) :
      ‖(ArithmeticFunction.moebius d : ℂ) * (vaughanTypeIIRight V m : ℂ) *
        vaughanTypeIIKernel A F d m‖ ≤ L := by
    have hμ : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hV := vaughanTypeIIRight_bounds V m
    have hm' := mem_dyadicFactorBlock.mp hm
    have hΛ : ‖(vaughanTypeIIRight V m : ℂ)‖ ≤ L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hV.1]
      exact hV.2.trans (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hm'.1)
        (by exact_mod_cast hm'.2.1))
    have hK : ‖vaughanTypeIIKernel A F d m‖ ≤ 1 := by
      unfold vaughanTypeIIKernel
      split
      · exact hF _ ‹d * m ∈ A›
      · simp
    simp only [norm_mul]
    calc
      _ ≤ (1 * L) * 1 := mul_le_mul (mul_le_mul hμ hΛ (norm_nonneg _) zero_le_one) hK
        (norm_nonneg _) (mul_nonneg zero_le_one hL)
      _ = _ := by simp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ s, ∑ _m ∈ t, L :=
      Finset.sum_le_sum fun d _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => hpoint d m hm)
    _ = (s.card : ℝ) * t.card * L := by simp [nsmul_eq_mul, mul_assoc]

theorem norm_vaughanTypeIIBlock_le {X U V i j : ℕ} (hX : 0 < X)
    (A : Finset ℕ) (F : ℕ → ℂ) (hF : ∀ n ∈ A, ‖F n‖ ≤ 1) :
    ‖vaughanTypeIIBlock X U V i j A F‖ ≤ (2 : ℝ) ^ i * 2 ^ j * Real.log (X : ℝ) := by
  have hs : ((dyadicFactorBlock U X i).card : ℝ) ≤ 2 ^ i := by
    exact_mod_cast card_dyadicFactorBlock_le U X i
  have ht : ((dyadicFactorBlock V X j).card : ℝ) ≤ 2 ^ j := by
    exact_mod_cast card_dyadicFactorBlock_le V X j
  exact (norm_vaughanTypeIIBlock_le_card_mul hX A F hF).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hs ht (Nat.cast_nonneg _) (by positivity))
      (Real.log_nonneg (by exact_mod_cast hX)))

theorem vaughanTypeIICorrelation_eq_dyadicBlocks (X U V : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) :
    vaughanTypeIICorrelation X U V A F =
      ∑ i ∈ Finset.range (Nat.log 2 X + 1), ∑ j ∈ Finset.range (Nat.log 2 X + 1),
        vaughanTypeIIBlock X U V i j A F := by
  rw [vaughanTypeIICorrelation, sum_eq_dyadicFactorBlocks]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [sum_eq_dyadicFactorBlocks V X]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : d * m ∈ A <;> simp [vaughanTypeIIKernel, h]

theorem exists_large_vaughanTypeIIBlock {X U V : ℕ} {A : Finset ℕ} {F : ℕ → ℂ}
    {B : ℝ} (hB : ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * B < ‖vaughanTypeIICorrelation X U V A F‖) :
    ∃ i ≤ Nat.log 2 X, ∃ j ≤ Nat.log 2 X, B < ‖vaughanTypeIIBlock X U V i j A F‖ := by
  contrapose! hB
  rw [vaughanTypeIICorrelation_eq_dyadicBlocks]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (Nat.log 2 X + 1), ∑ _j ∈ Finset.range (Nat.log 2 X + 1), B := by
      apply Finset.sum_le_sum
      intro i hi
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      exact hB i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

theorem vaughanTypeIIBlock_pow_four_le (X U V i j : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) :
    let s := dyadicFactorBlock U X i
    let t := dyadicFactorBlock V X j
    let K := vaughanTypeIIKernel A F
    ‖vaughanTypeIIBlock X U V i j A F‖ ^ 4 ≤
      (s.card : ℝ) ^ 2 * ((t.card : ℝ) * Real.log (X : ℝ) ^ 2) ^ 2 *
        ∑ m ∈ t, ∑ m' ∈ t, ‖∑ d ∈ s, K d m * conj (K d m')‖ ^ 2 := by
  intro s t K
  let a (d : ℕ) := (ArithmeticFunction.moebius d : ℂ)
  let b (m : ℕ) := (vaughanTypeIIRight V m : ℂ)
  have ha : (∑ d ∈ s, ‖a d‖ ^ 2) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ s, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        have h : ‖a d‖ ≤ 1 := by
          dsimp only [a]
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)
      _ = _ := by simp
  have hb : (∑ m ∈ t, ‖b m‖ ^ 2) ≤ (t.card : ℝ) * Real.log (X : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ t, Real.log (X : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro m hm
        have ⟨hmV, hmX, _⟩ := mem_dyadicFactorBlock.mp hm
        have hb := vaughanTypeIIRight_bounds V m
        have hm₀ : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hmV
        have hx : (m : ℝ) ≤ X := by exact_mod_cast hmX
        have h : ‖b m‖ ≤ Real.log (X : ℝ) := by
          dsimp only [b]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2.trans (Real.log_le_log hm₀ hx)
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by simp [nsmul_eq_mul]
  refine (norm_bilinear_sum_pow_four_le s t a b K).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha 2)
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb 2) (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dense_vaughanTypeIIBlock_columns {X U V i j : ℕ} (hX : 1 < X)
    (A : Finset ℕ) (F : ℕ → ℂ) (hF : ∀ n ∈ A, ‖F n‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    let s := dyadicFactorBlock U X i
    let t := dyadicFactorBlock V X j
    let K := vaughanTypeIIKernel A F
    s.Nonempty → t.Nonempty →
    (s.card : ℝ) ^ 2 * ((t.card : ℝ) * Real.log (X : ℝ) ^ 2) ^ 2 *
      (δ * (s.card : ℝ) ^ 2 * (t.card : ℝ) ^ 2) ≤ ‖vaughanTypeIIBlock X U V i j A F‖ ^ 4 →
    (δ / 2) * (t.card : ℝ) ^ 2 ≤
      (((t ×ˢ t).filter (fun p : ℕ × ℕ => (δ / 2) * (s.card : ℝ) ≤
        ‖∑ d ∈ s, K d p.1 * conj (K d p.2)‖)).card : ℝ) := by
  intro s t K hs ht hlarge
  apply dense_large_column_correlations s t hs K hδ
  · intro d _ m _
    dsimp only [K, vaughanTypeIIKernel]
    split
    · exact hF _ ‹d * m ∈ A›
    · simp
  · have hs' : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have ht' : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
    have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
    have hpref : 0 < (s.card : ℝ) ^ 2 * ((t.card : ℝ) * Real.log (X : ℝ) ^ 2) ^ 2 :=
      mul_pos (pow_pos hs' _) (pow_pos (mul_pos ht' (pow_pos hl _)) _)
    exact (mul_le_mul_iff_right₀ hpref).mp (hlarge.trans (vaughanTypeIIBlock_pow_four_le X U V i j A F))

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators ComplexConjugate

private theorem exists_Icc_of_mem_between (S : Finset ℕ)
    (hS : ∀ ⦃x y z : ℕ⦄, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S) :
    ∃ lo hi : ℕ, S = Finset.Icc lo hi := by
  by_cases h : S.Nonempty
  · refine ⟨S.min' h, S.max' h, Finset.ext fun x => ?_⟩
    rw [Finset.mem_Icc]
    exact ⟨fun hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩,
      fun hx => hS (Finset.min'_mem S h) (Finset.max'_mem S h) hx.1 hx.2⟩
  · exact ⟨1, 0, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩

theorem residueClass_Icc_reindex (a b q r : ℕ) (hr : r < q) :
    ∃ lo hi : ℕ, ((Finset.Icc a b).filter fun m => m % q = r) =
      (Finset.Icc lo hi).image (fun x => q * x + r) := by
  let S := (Finset.Icc 0 (b / q)).filter fun x => a ≤ q * x + r ∧ q * x + r ≤ b
  have hmono : Monotone (fun x : ℕ => q * x + r) := fun _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left q h) r
  obtain ⟨lo, hi, hS⟩ := exists_Icc_of_mem_between S (by
    intro x y z hx hy hxz hzy
    obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy', hy''⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hzy.trans (Finset.mem_Icc.mp hy').2⟩,
        hx'.1.trans (hmono hxz), (hmono hzy).trans hy''.2⟩)
  refine ⟨lo, hi, ?_⟩
  rw [← hS]
  ext m
  constructor
  · intro hm
    obtain ⟨hmem, hmod⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    have he : q * (m / q) + r = m := by
      simpa only [hmod] using Nat.div_add_mod m q
    apply Finset.mem_image.mpr
    refine ⟨m / q, Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hhi⟩
    · simpa only [he] using And.intro hlo hhi
  · intro hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2, ?_⟩
    rw [Nat.add_comm (q * x) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem typeII_progression_filter_eq_Icc (a b L U d e q r : ℕ) :
    ∃ lo hi : ℕ,
      ((Finset.Icc a b).filter fun x =>
        (L ≤ d * (q * x + r) ∧ d * (q * x + r) ≤ U) ∧
        (L ≤ e * (q * x + r) ∧ e * (q * x + r) ≤ U)) = Finset.Icc lo hi := by
  apply exists_Icc_of_mem_between
  intro x y z hx hy hxz hzy
  obtain ⟨hx, hxd, hxe⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hyd, hye⟩ := Finset.mem_filter.mp hy
  have hmono (c : ℕ) : Monotone (fun t : ℕ => c * (q * t + r)) := fun _ _ h =>
    Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.mul_le_mul_left q h) r)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1.trans hxz, hzy.trans (Finset.mem_Icc.mp hy).2⟩,
      ⟨hxd.1.trans (hmono d hxz), (hmono d hzy).trans hyd.2⟩,
      ⟨hxe.1.trans (hmono e hxz), (hmono e hzy).trans hye.2⟩⟩

private theorem typeII_column_correlation_residue_with_support
    (f : ℕ → ℂ) (a b L U d e q r : ℕ)
    (hr : r < q) :
    ∃ lo hi : ℕ,
      (∀ x ∈ Finset.Icc lo hi, q * x + r ∈ (Finset.Icc a b).filter (fun m => m % q = r)) ∧
      ((∑ m ∈ (Finset.Icc a b).filter (fun m => m % q = r),
        typeIIKernel L U f m d * conj (typeIIKernel L U f m e)) =
      ∑ x ∈ Finset.Icc lo hi, f (d * (q * x + r)) * conj (f (e * (q * x + r)))) := by
  obtain ⟨a', b', hres⟩ := residueClass_Icc_reindex a b q r hr
  have hpos : 0 < q := (Nat.zero_le r).trans_lt hr
  have hinj : Function.Injective (fun x : ℕ => q * x + r) := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left hpos (Nat.add_right_cancel he)
  obtain ⟨lo, hi, hfilter⟩ := typeII_progression_filter_eq_Icc a' b' L U d e q r
  refine ⟨lo, hi, ?_, ?_⟩
  · intro x hx
    rw [hres]
    exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp (hfilter.symm ▸ hx)).1, rfl⟩
  · rw [hres, Finset.sum_image hinj.injOn, ← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hd : L ≤ d * (q * x + r) ∧ d * (q * x + r) ≤ U <;>
      by_cases he : L ≤ e * (q * x + r) ∧ e * (q * x + r) ≤ U <;>
      simp [typeIIKernel, Nat.mul_comm (q * x + r) d, Nat.mul_comm (q * x + r) e, hd, he]

theorem typeII_column_correlation_residue (f : ℕ → ℂ) (a b L U d e q r : ℕ)
    (hr : r < q) :
    ∃ lo hi : ℕ,
      (∑ m ∈ (Finset.Icc a b).filter (fun m => m % q = r),
        typeIIKernel L U f m d * conj (typeIIKernel L U f m e)) =
      ∑ x ∈ Finset.Icc lo hi, f (d * (q * x + r)) * conj (f (e * (q * x + r))) := by
  obtain ⟨lo, hi, _, hsum⟩ := typeII_column_correlation_residue_with_support f a b L U d e q r hr
  exact ⟨lo, hi, hsum⟩

theorem exists_large_residue_subsum (s : Finset ℕ) (f : ℕ → ℂ) {q : ℕ} (hq : 0 < q) :
    ∃ r < q, ‖∑ m ∈ s, f m‖ ≤ (q : ℝ) * ‖∑ m ∈ s.filter (fun m => m % q = r), f m‖ := by
  let v (r : ℕ) := ∑ m ∈ s.filter (fun m => m % q = r), f m
  have hmaps (m : ℕ) (_ : m ∈ s) : m % q ∈ Finset.range q :=
    Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hsum : (∑ r ∈ Finset.range q, v r) = ∑ m ∈ s, f m :=
    Finset.sum_fiberwise_of_maps_to hmaps f
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range q) (fun r => ‖v r‖)
    (Finset.nonempty_range_iff.mpr hq.ne')
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  rw [← hsum]
  calc
    _ ≤ ∑ a ∈ Finset.range q, ‖v a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.range q, ‖v r‖ := Finset.sum_le_sum hmax
    _ = (q : ℝ) * ‖v r‖ := by simp [nsmul_eq_mul]

theorem exists_common_large_residue_subsums {ι : Type*}
    (T : Finset ι) (s : Finset ℕ) (F : ι → ℕ → ℂ) {q : ℕ} (hq : 0 < q) (H : ℝ)
    (hlarge : ∀ i ∈ T, H ≤ ‖∑ m ∈ s, F i m‖) :
    ∃ r < q, ∃ U ⊆ T, (T.card : ℝ) / q ≤ U.card ∧
      ∀ i ∈ U, H ≤ (q : ℝ) * ‖∑ m ∈ s.filter (fun m => m % q = r), F i m‖ := by
  classical
  choose r hr hbound using fun i : ι => exists_large_residue_subsum s (F i) hq
  have hmaps (i : ι) (_ : i ∈ T) : r i ∈ Finset.range q := Finset.mem_range.mpr (hr i)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hsize : (Finset.range q).card • ((T.card : ℝ) / (q : ℝ)) ≤ (T.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hqR.ne']
  obtain ⟨j, hj, hJ⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hmaps (Finset.nonempty_range_iff.mpr hq.ne') hsize
  refine ⟨j, Finset.mem_range.mp hj, T.filter (fun i => r i = j), Finset.filter_subset _ _, hJ,
    fun i hi => ?_⟩
  obtain ⟨hiT, heq⟩ := Finset.mem_filter.mp hi
  exact (hlarge i hiT).trans (heq ▸ hbound i)

theorem exists_common_large_vaughan_dilation_subsums_with_support (T : Finset (ℕ × ℕ))
    (a b L X q z : ℕ) (hq : 0 < q) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H : ℝ} (hH : 0 < H) :
    let A := (Finset.Icc L X).filter (fun n => n % q = z)
    let K := vaughanTypeIIKernel A f
    (∀ p ∈ T, H ≤ ‖∑ m ∈ Finset.Icc a b, K m p.1 * conj (K m p.2)‖) →
    ∃ r < q, ∃ J ⊆ T, (T.card : ℝ) / q ≤ J.card ∧
      ∀ p ∈ J, (p.1 * r) % q = z ∧ (p.2 * r) % q = z ∧
        ∃ lo hi : ℕ, lo ≤ hi ∧
          (∀ x ∈ Finset.Icc lo hi, q * x + r ∈ Finset.Icc a b) ∧
          H / (q : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) ∧
          H / (q : ℝ) ≤ ‖∑ x ∈ Finset.Icc lo hi,
            f (p.1 * (q * x + r)) * conj (f (p.2 * (q * x + r)))‖ ∧
          (H / (q : ℝ)) / ((Finset.Icc a b).card : ℝ) ≤
            ‖∑ x ∈ Finset.Icc lo hi, f (p.1 * (q * x + r)) * conj (f (p.2 * (q * x + r)))‖ /
              ((Finset.Icc lo hi).card : ℝ) := by
  intro A K hlarge
  obtain ⟨r, hr, J, hJ, hcard, hsubsum⟩ :=
    exists_common_large_residue_subsums T (Finset.Icc a b)
      (fun p m => K m p.1 * conj (K m p.2)) hq H hlarge
  refine ⟨r, hr, J, hJ, hcard, ?_⟩
  intro p hp
  let R := (Finset.Icc a b).filter (fun m => m % q = r)
  have hR := hsubsum p hp
  have hmod (d m : ℕ) (hm : m ∈ R) : (m * d) % q = (d * r) % q := by
    rw [Nat.mul_comm m d, Nat.mul_mod d m, (Finset.mem_filter.mp hm).2, Nat.mul_mod d r,
      Nat.mod_eq_of_lt hr]
  have hzero (d m : ℕ) (hm : m ∈ R) (hz : (d * r) % q ≠ z) : K m d = 0 := by
    have hnot : m * d ∉ A := by
      intro hn
      exact hz ((hmod d m hm).symm.trans (Finset.mem_filter.mp hn).2)
    simp [K, vaughanTypeIIKernel, hnot]
  have hd : (p.1 * r) % q = z := by
    by_contra h
    have he : (∑ m ∈ R, K m p.1 * conj (K m p.2)) = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [hzero p.1 m hm h, zero_mul]
    change H ≤ (q : ℝ) * ‖∑ m ∈ R, K m p.1 * conj (K m p.2)‖ at hR
    rw [he, norm_zero, mul_zero] at hR
    exact (not_le_of_gt hH) hR
  have he : (p.2 * r) % q = z := by
    by_contra h
    have he : (∑ m ∈ R, K m p.1 * conj (K m p.2)) = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [hzero p.2 m hm h, map_zero, mul_zero]
    change H ≤ (q : ℝ) * ‖∑ m ∈ R, K m p.1 * conj (K m p.2)‖ at hR
    rw [he, norm_zero, mul_zero] at hR
    exact (not_le_of_gt hH) hR
  have hunmask (d m : ℕ) (hm : m ∈ R) (hd : (d * r) % q = z) :
      K m d = typeIIKernel L X f m d := by
    simp only [K, vaughanTypeIIKernel, A, Finset.mem_filter, Finset.mem_Icc,
      hmod d m hm, hd, and_true, typeIIKernel]
  have hsame : (∑ m ∈ R, K m p.1 * conj (K m p.2)) =
      ∑ m ∈ R, typeIIKernel L X f m p.1 * conj (typeIIKernel L X f m p.2) :=
    Finset.sum_congr rfl fun m hm => by rw [hunmask _ _ hm hd, hunmask _ _ hm he]
  obtain ⟨lo, hi, hsupp, hinterval⟩ :=
    typeII_column_correlation_residue_with_support f a b L X p.1 p.2 q r hr
  change H ≤ (q : ℝ) * ‖∑ m ∈ R, K m p.1 * conj (K m p.2)‖ at hR
  rw [hsame, hinterval, mul_comm (q : ℝ)] at hR
  have hlower := (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr hR
  have hlen := hlower.trans (calc
    _ ≤ ∑ x ∈ Finset.Icc lo hi, ‖f (p.1 * (q * x + r)) * conj (f (p.2 * (q * x + r)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _x ∈ Finset.Icc lo hi, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
    _ = ((Finset.Icc lo hi).card : ℝ) := by simp)
  have hlenpos : 0 < ((Finset.Icc lo hi).card : ℝ) :=
    (div_pos hH (Nat.cast_pos.mpr hq)).trans_le hlen
  have hlohi := Finset.nonempty_Icc.mp (Finset.card_pos.mp (Nat.cast_pos.mp hlenpos))
  have hmem x (hx : x ∈ Finset.Icc lo hi) : q * x + r ∈ Finset.Icc a b :=
    (Finset.mem_filter.mp (hsupp x hx)).1
  have hcard' : ((Finset.Icc lo hi).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun x : ℕ => q * x + r) hmem
      (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel he))
  refine ⟨hd, he, lo, hi, hlohi, hmem, hlen, hlower, ?_⟩
  exact (div_le_div_of_nonneg_left (div_nonneg hH.le (Nat.cast_nonneg q)) hlenpos hcard').trans
    (div_le_div_of_nonneg_right hlower hlenpos.le)

theorem exists_common_large_vaughan_dilation_subsums (T : Finset (ℕ × ℕ))
    (a b L X q z : ℕ) (hq : 0 < q) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H : ℝ} (hH : 0 < H) :
    let A := (Finset.Icc L X).filter (fun n => n % q = z)
    let K := vaughanTypeIIKernel A f
    (∀ p ∈ T, H ≤ ‖∑ m ∈ Finset.Icc a b, K m p.1 * conj (K m p.2)‖) →
    ∃ r < q, ∃ J ⊆ T, (T.card : ℝ) / q ≤ J.card ∧
      ∀ p ∈ J, (p.1 * r) % q = z ∧ (p.2 * r) % q = z ∧
        ∃ lo hi : ℕ, H / (q : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) ∧
          H / (q : ℝ) ≤ ‖∑ x ∈ Finset.Icc lo hi,
            f (p.1 * (q * x + r)) * conj (f (p.2 * (q * x + r)))‖ := by
  intro A K hlarge
  obtain ⟨r, hr, J, hJ, hcard, hsamples⟩ :=
    exists_common_large_vaughan_dilation_subsums_with_support T a b L X q z hq f hf hH hlarge
  refine ⟨r, hr, J, hJ, hcard, fun p hp => ?_⟩
  obtain ⟨hd, he, lo, hi, _, _, hlen, hsum, _⟩ := hsamples p hp
  exact ⟨hd, he, lo, hi, hlen, hsum⟩

end PrimeUniformity

end

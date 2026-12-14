import Mathlib

namespace ClosedBadArcOverlapAux

open MeasureTheory Set

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp only [rho, Int.fract_add_intCast]

private lemma rho_le_abs_sub_int (x : ℝ) (m : ℤ) : rho x ≤ |x - (m : ℝ)| := by
  rcases le_or_gt m ⌊x⌋ with hle | hgt
  · have hm : (m : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
    have h1 : Int.fract x ≤ x - (m : ℝ) := by
      have := Int.fract_add_floor x
      linarith
    exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
  · have hm : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have h1 : 1 - Int.fract x ≤ (m : ℝ) - x := by
      have := Int.fract_add_floor x
      linarith
    have h2 : (m : ℝ) - x ≤ |x - (m : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (min_le_right _ _).trans (h1.trans h2)

private lemma rho_le_iff_exists_int (x δ : ℝ) :
    rho x ≤ δ ↔ ∃ m : ℤ, |x - (m : ℝ)| ≤ δ := by
  constructor
  · intro hle
    rcases min_le_iff.mp hle with h1 | h2
    · refine ⟨⌊x⌋, ?_⟩
      have hfl := Int.fract_add_floor x
      have hf0 := Int.fract_nonneg x
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨⌊x⌋ + 1, ?_⟩
      have hfl := Int.fract_add_floor x
      have hf1 := Int.fract_lt_one x
      push_cast
      rw [abs_le]
      constructor <;> linarith
  · rintro ⟨m, hm⟩
    exact (rho_le_abs_sub_int x m).trans hm

private lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hfloor : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp Int.floor_mono.measurable
  have hfun : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := funext fun _ => rfl
  rw [hfun]
  exact measurable_id.sub hfloor

private lemma measurable_rho : Measurable rho :=
  measurable_int_fract.min (measurable_const.sub measurable_int_fract)

private lemma volume_Ioo_eq_Ico (E : Set ℝ) (a b : ℝ) :
    volume (E ∩ Ioo a b) = volume (E ∩ Ico a b) := by
  have h1 : E ∩ Ioo a b ⊆ E ∩ Ico a b := fun x hx => ⟨hx.1, ⟨hx.2.1.le, hx.2.2⟩⟩
  have hdiff : (E ∩ Ico a b) \ (E ∩ Ioo a b) ⊆ {a} := by
    intro x ⟨⟨hxE, hlo, hhi⟩, hnot⟩
    show x = a
    by_contra hne
    exact hnot ⟨hxE, lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩
  have hnull : volume ((E ∩ Ico a b) \ (E ∩ Ioo a b)) = 0 :=
    measure_mono_null hdiff Real.volume_singleton
  have hle2 : volume (E ∩ Ico a b) ≤ volume (E ∩ Ioo a b) := by
    calc volume (E ∩ Ico a b)
        ≤ volume ((E ∩ Ioo a b) ∪ ((E ∩ Ico a b) \ (E ∩ Ioo a b))) :=
          measure_mono (fun x hx => by
            by_cases h : x ∈ E ∩ Ioo a b
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ volume (E ∩ Ioo a b) + volume ((E ∩ Ico a b) \ (E ∩ Ioo a b)) :=
          measure_union_le _ _
      _ = volume (E ∩ Ioo a b) := by rw [hnull, add_zero]
  exact le_antisymm (measure_mono h1) hle2

private lemma volume_inter_Ico_shift (E : Set ℝ) (hE : MeasurableSet E)
    (T c : ℝ) (hper : ∀ x, x + T ∈ E ↔ x ∈ E) (hc1 : -T ≤ c) (hc2 : c ≤ 0) :
    volume (E ∩ Ico c (c + T)) = volume (E ∩ Ico 0 T) := by
  have hsplit1 : E ∩ Ico c (c + T) = (E ∩ Ico c 0) ∪ (E ∩ Ico 0 (c + T)) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩
      by_cases hx0 : x < 0
      · exact Or.inl ⟨hxE, hlo, hx0⟩
      · exact Or.inr ⟨hxE, not_lt.mp hx0, hhi⟩
    · rintro (⟨hxE, hlo, hhi⟩ | ⟨hxE, hlo, hhi⟩)
      · exact ⟨hxE, hlo, by linarith⟩
      · exact ⟨hxE, by linarith, hhi⟩
  have hsplit2 : E ∩ Ico 0 T = (E ∩ Ico 0 (c + T)) ∪ (E ∩ Ico (c + T) T) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩
      by_cases hxc : x < c + T
      · exact Or.inl ⟨hxE, hlo, hxc⟩
      · exact Or.inr ⟨hxE, not_lt.mp hxc, hhi⟩
    · rintro (⟨hxE, hlo, hhi⟩ | ⟨hxE, hlo, hhi⟩)
      · exact ⟨hxE, hlo, by linarith⟩
      · exact ⟨hxE, by linarith, hhi⟩
  have hdisj1 : Disjoint (E ∩ Ico c 0) (E ∩ Ico 0 (c + T)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2.2, h2.2.1]
  have hdisj2 : Disjoint (E ∩ Ico 0 (c + T)) (E ∩ Ico (c + T) T) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2.2, h2.2.1]
  have hshift : E ∩ Ico c 0 = (fun x : ℝ => x + T) ⁻¹' (E ∩ Ico (c + T) T) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ico, hper x]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩; exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hlo, hhi⟩; exact ⟨hxE, by linarith, by linarith⟩
  have hvol_shift : volume (E ∩ Ico c 0) = volume (E ∩ Ico (c + T) T) := by
    rw [hshift, measure_preimage_add_right]
  rw [hsplit1, hsplit2, measure_union hdisj1 (hE.inter measurableSet_Ico),
    measure_union hdisj2 (hE.inter measurableSet_Ico), hvol_shift, add_comm]

private lemma volume_dilation_periodic (E : Set ℝ) (hE : MeasurableSet E)
    (hper : ∀ x, x + 1 ∈ E ↔ x ∈ E) (g : ℕ) (hg : 0 < g) :
    volume ((fun t : ℝ => (g : ℝ) * t) ⁻¹' E ∩ Ioo (0 : ℝ) 1) = volume (E ∩ Ioo (0 : ℝ) 1) := by
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hpre : (fun t : ℝ => (g : ℝ) * t) ⁻¹' E ∩ Ioo (0 : ℝ) 1 =
      (fun t : ℝ => (g : ℝ) * t) ⁻¹' (E ∩ Ioo (0 : ℝ) (g : ℝ)) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨hEt, h0, h1⟩; exact ⟨hEt, by nlinarith, by nlinarith⟩
    · rintro ⟨hEt, h0, h1⟩; exact ⟨hEt, by nlinarith, by nlinarith⟩
  rw [hpre, Real.volume_preimage_mul_left hgR.ne', abs_of_pos (inv_pos.mpr hgR),
    volume_Ioo_eq_Ico E 0 (g : ℝ), volume_Ioo_eq_Ico E 0 1]
  have hper_nat : ∀ (k : ℕ) (x : ℝ), x + (k : ℝ) ∈ E ↔ x ∈ E := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [h1, hper, ih]
  have hdecomp : E ∩ Ico (0 : ℝ) (g : ℝ) =
      ⋃ k ∈ Finset.range g, E ∩ Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x
    simp only [mem_inter_iff, mem_Ico, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨hxE, h0, hlt⟩
      refine ⟨⌊x⌋₊, ?_, hxE, Nat.floor_le h0, Nat.lt_floor_add_one x⟩
      have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le h0
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) < (g : ℝ) := lt_of_le_of_lt h1 hlt
      exact_mod_cast h2
    · rintro ⟨k, hk, hxE, hlo, hhi⟩
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : ((k : ℝ) + 1) ≤ (g : ℝ) := by exact_mod_cast hk
      exact ⟨hxE, by linarith, by linarith⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range g : Set ℕ)
      (fun k => E ∩ Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2.2, h2.2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2.2, h1.2.1]
  have hpiece : ∀ k : ℕ, volume (E ∩ Ico (k : ℝ) ((k : ℝ) + 1)) = volume (E ∩ Ico (0 : ℝ) 1) := by
    intro k
    have heq : E ∩ Ico (0 : ℝ) 1 =
        (fun x : ℝ => x + (k : ℝ)) ⁻¹' (E ∩ Ico (k : ℝ) ((k : ℝ) + 1)) := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_Ico, hper_nat k x]
      constructor
      · rintro ⟨hxE, h0, h1⟩; exact ⟨hxE, by linarith, by linarith⟩
      · rintro ⟨hxE, h0, h1⟩; exact ⟨hxE, by linarith, by linarith⟩
    rw [heq, measure_preimage_add_right]
  rw [hdecomp, measure_biUnion_finset hdisj (fun k _ => hE.inter measurableSet_Ico)]
  have hsum : ∑ k ∈ Finset.range g, volume (E ∩ Ico (k : ℝ) ((k : ℝ) + 1)) =
      (g : ENNReal) * volume (E ∩ Ico (0 : ℝ) 1) := by
    simp_rw [hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hgR.le), inv_mul_cancel₀ hgR.ne',
    ENNReal.ofReal_one, one_mul]

private lemma interval_inter_length_formula {x y R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    max 0 (min (x + R) (y + r) - max (x - R) (y - r)) =
      max 0 (R + r - |x - y|) - max 0 (R - r - |x - y|) := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    rw [min_def, max_def, max_def, max_def, max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [min_def, max_def, max_def, max_def, max_def]
    split_ifs <;> linarith

private lemma coprime_diff_existsUnique {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (d : ℤ) :
    ∃! p : Fin a × ℤ, (b : ℤ) * (p.1 : ℤ) - (a : ℤ) * p.2 = d := by
  have haZ : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h1 := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at h1
    push_cast at h1
    linarith
  set u : ℤ := d * Nat.gcdB a b
  set r : ℤ := u % (a : ℤ)
  set q : ℤ := u / (a : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg u haZ.ne'
  have hrlt : r < (a : ℤ) := Int.emod_lt_of_pos u haZ
  have hr_nat_lt : r.toNat < a := by omega
  have hr_cast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hdiv : (a : ℤ) * q + r = u := by
    have h := Int.emod_add_mul_ediv u (a : ℤ)
    dsimp only [q, r]
    linarith
  refine ⟨(⟨r.toNat, hr_nat_lt⟩, -d * Nat.gcdA a b - (b : ℤ) * q), ?_, ?_⟩
  · change (b : ℤ) * ((r.toNat : ℕ) : ℤ) - (a : ℤ) * (-d * Nat.gcdA a b - (b : ℤ) * q) = d
    rw [hr_cast]
    have h1 : (b : ℤ) * r + (a : ℤ) * (b : ℤ) * q = (b : ℤ) * u := by
      have : r + (a : ℤ) * q = u := by linarith [hdiv]
      calc (b : ℤ) * r + (a : ℤ) * (b : ℤ) * q = (b : ℤ) * (r + (a : ℤ) * q) := by ring
        _ = (b : ℤ) * u := by rw [this]
    have h2 : (a : ℤ) * (d * Nat.gcdA a b) + (b : ℤ) * u = d := by
      calc (a : ℤ) * (d * Nat.gcdA a b) + (b : ℤ) * (d * Nat.gcdB a b)
          = d * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
        _ = d * 1 := by rw [hbez]
        _ = d := mul_one d
    linarith
  · rintro ⟨⟨i₁, hi₁⟩, j₁⟩ h1
    have h2 : (b : ℤ) * ((r.toNat : ℕ) : ℤ) - (a : ℤ) * (-d * Nat.gcdA a b - (b : ℤ) * q) = d := by
      rw [hr_cast]
      have h3 : (b : ℤ) * r + (a : ℤ) * (b : ℤ) * q = (b : ℤ) * u := by
        have : r + (a : ℤ) * q = u := by linarith [hdiv]
        calc (b : ℤ) * r + (a : ℤ) * (b : ℤ) * q = (b : ℤ) * (r + (a : ℤ) * q) := by ring
          _ = (b : ℤ) * u := by rw [this]
      have h4 : (a : ℤ) * (d * Nat.gcdA a b) + (b : ℤ) * u = d := by
        calc (a : ℤ) * (d * Nat.gcdA a b) + (b : ℤ) * (d * Nat.gcdB a b)
            = d * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
          _ = d * 1 := by rw [hbez]
          _ = d := mul_one d
      linarith
    have hsub : (b : ℤ) * ((i₁ : ℤ) - (r.toNat : ℤ)) =
        (a : ℤ) * (j₁ - (-d * Nat.gcdA a b - (b : ℤ) * q)) := by
      change (b : ℤ) * (i₁ : ℤ) - (a : ℤ) * j₁ = d at h1
      linarith
    have hdvd_mul : (a : ℤ) ∣ (b : ℤ) * ((i₁ : ℤ) - (r.toNat : ℤ)) :=
      ⟨j₁ - (-d * Nat.gcdA a b - (b : ℤ) * q), hsub⟩
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
      ⟨Nat.gcdA a b, Nat.gcdB a b, by linarith [hbez]⟩
    have hdvd : (a : ℤ) ∣ ((i₁ : ℤ) - (r.toNat : ℤ)) :=
      hcopZ.dvd_of_dvd_mul_left hdvd_mul
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      have hi1_lt : (i₁ : ℤ) < (a : ℤ) := by exact_mod_cast hi₁
      have hr_lt : (r.toNat : ℤ) < (a : ℤ) := by exact_mod_cast hr_nat_lt
      nlinarith
    have hi_eq : i₁ = r.toNat := by
      rw [hk0, mul_zero] at hk
      omega
    have hj_eq : j₁ = -d * Nat.gcdA a b - (b : ℤ) * q := by
      rw [hi_eq] at hsub
      have : (a : ℤ) * (j₁ - (-d * Nat.gcdA a b - (b : ℤ) * q)) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left haZ.ne'
      linarith
    ext
    · exact hi_eq
    · exact hj_eq

private def fMod (n : ℕ) : ℤ := (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)

private lemma fMod_eq_mul (n : ℕ) :
    fMod n = ((n % 20 : ℕ) : ℤ) * (20 - ((n % 20 : ℕ) : ℤ)) := by
  dsimp only [fMod]
  have hlt : n % 20 < 20 := Nat.mod_lt n (by norm_num)
  by_cases h0 : n % 20 = 0
  · simp [h0]
  · have hpos : 0 < 20 - n % 20 := by omega
    have hlt2 : 20 - n % 20 < 20 := by omega
    rw [Nat.mod_eq_of_lt hlt2, Nat.cast_sub hlt.le]
    push_cast
    rfl

private lemma fMod_nonneg (n : ℕ) : 0 ≤ fMod n := by
  rw [fMod_eq_mul]
  have hlt : n % 20 < 20 := Nat.mod_lt n (by norm_num)
  have h1 : (0 : ℤ) ≤ (n % 20 : ℕ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ 20 - ((n % 20 : ℕ) : ℤ) := by omega
  exact mul_nonneg h1 h2

private lemma fMod_le_100 (n : ℕ) : fMod n ≤ 100 := by
  rw [fMod_eq_mul]
  have hsq : (0 : ℤ) ≤ (10 - ((n % 20 : ℕ) : ℤ)) ^ 2 := sq_nonneg _
  nlinarith

private lemma sum_triangular_profile (N M : ℕ) (hNM : N / 20 ≤ M) :
    ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), max (0 : ℝ) ((N : ℝ) / 20 - |(d : ℝ)|) =
      (((N : ℝ) ^ 2 + (fMod N : ℝ)) / 400) := by
  set q : ℕ := N / 20
  set r : ℕ := N % 20
  have hqr : 20 * q + r = N := Nat.div_add_mod N 20
  have hr_lt : r < 20 := Nat.mod_lt N (by norm_num)
  have hsub : Finset.Icc (-(q : ℤ)) (q : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd ⊢
    omega
  have hzero_out : ∀ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      d ∉ Finset.Icc (-(q : ℤ)) (q : ℤ) →
      max (0 : ℝ) ((N : ℝ) / 20 - |(d : ℝ)|) = 0 := by
    intro d _ hd_not
    rw [Finset.mem_Icc] at hd_not
    have hge : (q : ℤ) + 1 ≤ |d| := by
      rcases le_or_gt 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0]; omega
      · rw [abs_of_neg hd0]; omega
    have hgeR : (q : ℝ) + 1 ≤ |(d : ℝ)| := by
      have h1 : ((q : ℤ) + 1 : ℝ) ≤ (|d| : ℝ) := by exact_mod_cast hge
      push_cast at h1
      exact h1
    have hN_lt : (N : ℝ) / 20 < (q : ℝ) + 1 := by
      have hNR : (N : ℝ) = 20 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
      have hrR : (r : ℝ) < 20 := by exact_mod_cast hr_lt
      linarith
    exact max_eq_left (by linarith)
  rw [← Finset.sum_subset hsub hzero_out]
  have hinside : ∀ d ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      max (0 : ℝ) ((N : ℝ) / 20 - |(d : ℝ)|) = (N : ℝ) / 20 - |(d : ℝ)| := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hle : |(d : ℝ)| ≤ (q : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩
    have hN_ge : (q : ℝ) ≤ (N : ℝ) / 20 := by
      have hNR : (N : ℝ) = 20 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    exact max_eq_right (by linarith)
  rw [Finset.sum_congr rfl hinside, Finset.sum_sub_distrib]
  have hcard : (Finset.Icc (-(q : ℤ)) (q : ℤ)).card = 2 * q + 1 := by
    rw [Int.card_Icc]
    omega
  have hsum_abs : ∑ d ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), |(d : ℝ)| = (q : ℝ) * ((q : ℝ) + 1) := by
    clear hsub hzero_out hinside hcard hNM hqr hr_lt
    induction q with
    | zero => simp
    | succ k ih =>
      have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ)
            (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hnot2 : (-((k + 1 : ℕ) : ℤ)) ∉ insert ((k + 1 : ℕ) : ℤ)
          (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      ring
  rw [Finset.sum_const, hcard, nsmul_eq_mul, hsum_abs]
  have hNR : (N : ℝ) = 20 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr.symm
  have hfR : (fMod N : ℝ) = (r : ℝ) * (20 - (r : ℝ)) := by
    have h1 := fMod_eq_mul N
    rw [h1]
    dsimp only [r]
    push_cast
    rfl
  rw [hNR, hfR]
  push_cast
  ring

private lemma coprime_overlap_formula {a b : ℕ} (ha : 0 < a) (hab_lt : a < b)
    (hab : Nat.Coprime a b) :
    volume.real ({t ∈ Ioo (0 : ℝ) 1 | rho ((a : ℝ) * t) ≤ 1 / 20} ∩
                 {t ∈ Ioo (0 : ℝ) 1 | rho ((b : ℝ) * t) ≤ 1 / 20}) =
      ((4 : ℝ) * (a : ℝ) * (b : ℝ) + (fMod (a + b) : ℝ) - (fMod (b - a) : ℝ)) /
        (400 * (a : ℝ) * (b : ℝ)) := by
  have hb : 0 < b := lt_trans ha hab_lt
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have habR : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  let E : Set ℝ := {s : ℝ | (∃ i : ℤ, |s - (b : ℝ) * (i : ℝ)| ≤ (b : ℝ) / 20) ∧
                            (∃ j : ℤ, |s - (a : ℝ) * (j : ℝ)| ≤ (a : ℝ) / 20)}
  have hE_eq_rho : E = {s : ℝ | rho (s / (b : ℝ)) ≤ 1 / 20 ∧ rho (s / (a : ℝ)) ≤ 1 / 20} := by
    ext s
    simp only [E, mem_ofPred_eq, rho_le_iff_exists_int]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
      · have h1 : s / (b : ℝ) - (i : ℝ) = (s - (b : ℝ) * (i : ℝ)) / (b : ℝ) := by
          field_simp [hbR.ne']
        rw [h1, abs_div, abs_of_pos hbR, div_le_iff₀ hbR]
        linarith
      · have h1 : s / (a : ℝ) - (j : ℝ) = (s - (a : ℝ) * (j : ℝ)) / (a : ℝ) := by
          field_simp [haR.ne']
        rw [h1, abs_div, abs_of_pos haR, div_le_iff₀ haR]
        linarith
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
      · have h1 : s - (b : ℝ) * (i : ℝ) = (b : ℝ) * (s / (b : ℝ) - (i : ℝ)) := by
          field_simp [hbR.ne']
        rw [h1, abs_mul, abs_of_pos hbR]
        linarith [mul_le_mul_of_nonneg_left hi hbR.le]
      · have h1 : s - (a : ℝ) * (j : ℝ) = (a : ℝ) * (s / (a : ℝ) - (j : ℝ)) := by
          field_simp [haR.ne']
        rw [h1, abs_mul, abs_of_pos haR]
        linarith [mul_le_mul_of_nonneg_left hj haR.le]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq_rho]
    have h1 : MeasurableSet {s : ℝ | rho (s / (b : ℝ)) ≤ 1 / 20} :=
      measurableSet_Iic.preimage (measurable_rho.comp (measurable_id.div_const (b : ℝ)))
    have h2 : MeasurableSet {s : ℝ | rho (s / (a : ℝ)) ≤ 1 / 20} :=
      measurableSet_Iic.preimage (measurable_rho.comp (measurable_id.div_const (a : ℝ)))
    exact h1.inter h2
  have hE_per : ∀ s, s + (a : ℝ) * (b : ℝ) ∈ E ↔ s ∈ E := by
    intro s
    rw [hE_eq_rho]
    simp only [mem_ofPred_eq]
    have h1 : (s + (a : ℝ) * (b : ℝ)) / (b : ℝ) = s / (b : ℝ) + ((a : ℤ) : ℝ) := by
      push_cast; field_simp [hbR.ne']
    have h2 : (s + (a : ℝ) * (b : ℝ)) / (a : ℝ) = s / (a : ℝ) + ((b : ℤ) : ℝ) := by
      push_cast; field_simp [haR.ne']
    rw [h1, h2, rho_add_int, rho_add_int]
  -- Rescale from t ∈ (0, 1) to s = a * b * t ∈ (0, a * b)
  have hpre_ab :
      {t ∈ Ioo (0 : ℝ) 1 | rho ((a : ℝ) * t) ≤ 1 / 20} ∩
      {t ∈ Ioo (0 : ℝ) 1 | rho ((b : ℝ) * t) ≤ 1 / 20} =
      (fun t : ℝ => ((a : ℝ) * (b : ℝ)) * t) ⁻¹' (E ∩ Ioo (0 : ℝ) ((a : ℝ) * (b : ℝ))) := by
    ext t
    rw [hE_eq_rho]
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo]
    have h1 : (a : ℝ) * (b : ℝ) * t / (b : ℝ) = (a : ℝ) * t := by field_simp [hbR.ne']
    have h2 : (a : ℝ) * (b : ℝ) * t / (a : ℝ) = (b : ℝ) * t := by field_simp [haR.ne']
    rw [h1, h2]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ha_le⟩, ⟨_, hb_le⟩⟩
      exact ⟨⟨ha_le, hb_le⟩, mul_pos habR h0, by nlinarith⟩
    · rintro ⟨⟨ha_le, hb_le⟩, h0, h1⟩
      have ht0 : 0 < t := by nlinarith
      have ht1 : t < 1 := by nlinarith
      exact ⟨⟨⟨ht0, ht1⟩, ha_le⟩, ⟨⟨ht0, ht1⟩, hb_le⟩⟩
  have hvol_ab :
      volume ({t ∈ Ioo (0 : ℝ) 1 | rho ((a : ℝ) * t) ≤ 1 / 20} ∩
              {t ∈ Ioo (0 : ℝ) 1 | rho ((b : ℝ) * t) ≤ 1 / 20}) =
      ENNReal.ofReal ((a : ℝ) * (b : ℝ))⁻¹ *
        volume (E ∩ Ico (-((b : ℝ) / 20)) (-((b : ℝ) / 20) + (a : ℝ) * (b : ℝ))) := by
    rw [hpre_ab, Real.volume_preimage_mul_left habR.ne', abs_of_pos (inv_pos.mpr habR),
      volume_Ioo_eq_Ico E 0 ((a : ℝ) * (b : ℝ))]
    congr 1
    have hc1 : -((a : ℝ) * (b : ℝ)) ≤ -((b : ℝ) / 20) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hc2 : -((b : ℝ) / 20) ≤ 0 := by linarith
    exact (volume_inter_Ico_shift E hE_meas ((a : ℝ) * (b : ℝ)) (-((b : ℝ) / 20))
      hE_per hc1 hc2).symm
  -- Bijection indexed by d ∈ Icc (-M, M) with M = a + b
  set M : ℕ := a + b
  let pOf : ℤ → Fin a × ℤ := fun d => (coprime_diff_existsUnique ha hab d).choose
  have hpOf_eq : ∀ d : ℤ, (b : ℤ) * ((pOf d).1 : ℤ) - (a : ℤ) * (pOf d).2 = d := fun d =>
    (coprime_diff_existsUnique ha hab d).choose_spec.1
  have hpOf_uniq : ∀ (d : ℤ) (p : Fin a × ℤ),
      (b : ℤ) * (p.1 : ℤ) - (a : ℤ) * p.2 = d → p = pOf d := fun d p hp =>
    (coprime_diff_existsUnique ha hab d).choose_spec.2 p hp
  let Jset : ℤ → Set ℝ := fun d =>
    Icc ((b : ℝ) * ((pOf d).1 : ℝ) - (b : ℝ) / 20) ((b : ℝ) * ((pOf d).1 : ℝ) + (b : ℝ) / 20) ∩
    Icc ((a : ℝ) * ((pOf d).2 : ℝ) - (a : ℝ) / 20) ((a : ℝ) * ((pOf d).2 : ℝ) + (a : ℝ) / 20)
  have hJ_meas : ∀ d : ℤ, MeasurableSet (Jset d) := fun _ =>
    measurableSet_Icc.inter measurableSet_Icc
  have hJ_disj : Set.PairwiseDisjoint (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ) Jset := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro s hs1 hs2
    apply hne
    have hi_eq : (pOf d₁).1 = (pOf d₂).1 := by
      have h1 : |(b : ℝ) * ((pOf d₁).1 : ℝ) - s| ≤ (b : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs1.1.1, hs1.1.2]
      have h2 : |s - (b : ℝ) * ((pOf d₂).1 : ℝ)| ≤ (b : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs2.1.1, hs2.1.2]
      have hdiff : |(b : ℝ) * (((pOf d₁).1 : ℝ) - ((pOf d₂).1 : ℝ))| ≤ (b : ℝ) / 10 := by
        have htri := abs_sub_le ((b : ℝ) * ((pOf d₁).1 : ℝ)) s ((b : ℝ) * ((pOf d₂).1 : ℝ))
        have hsub : (b : ℝ) * ((pOf d₁).1 : ℝ) - (b : ℝ) * ((pOf d₂).1 : ℝ) =
            (b : ℝ) * (((pOf d₁).1 : ℝ) - ((pOf d₂).1 : ℝ)) := by ring
        rw [← hsub]
        linarith
      rw [abs_mul, abs_of_pos hbR] at hdiff
      have hlt1 : |(((pOf d₁).1 : ℕ) : ℝ) - (((pOf d₂).1 : ℕ) : ℝ)| < 1 := by nlinarith
      rw [abs_lt] at hlt1
      have h1Z : (((pOf d₁).1 : ℕ) : ℤ) - (((pOf d₂).1 : ℕ) : ℤ) < 1 := by
        have : ((((pOf d₁).1 : ℕ) : ℤ) - (((pOf d₂).1 : ℕ) : ℤ) : ℝ) < 1 := by
          push_cast; exact hlt1.2
        exact_mod_cast this
      have h2Z : (-1 : ℤ) < (((pOf d₁).1 : ℕ) : ℤ) - (((pOf d₂).1 : ℕ) : ℤ) := by
        have : ((-1 : ℤ) : ℝ) < ((((pOf d₁).1 : ℕ) : ℤ) - (((pOf d₂).1 : ℕ) : ℤ) : ℝ) := by
          push_cast; exact hlt1.1
        exact_mod_cast this
      have hval : ((pOf d₁).1 : ℕ) = ((pOf d₂).1 : ℕ) := by omega
      exact Fin.ext hval
    have hj_eq : (pOf d₁).2 = (pOf d₂).2 := by
      have h1 : |(a : ℝ) * ((pOf d₁).2 : ℝ) - s| ≤ (a : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs1.2.1, hs1.2.2]
      have h2 : |s - (a : ℝ) * ((pOf d₂).2 : ℝ)| ≤ (a : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs2.2.1, hs2.2.2]
      have hdiff : |(a : ℝ) * (((pOf d₁).2 : ℝ) - ((pOf d₂).2 : ℝ))| ≤ (a : ℝ) / 10 := by
        have htri := abs_sub_le ((a : ℝ) * ((pOf d₁).2 : ℝ)) s ((a : ℝ) * ((pOf d₂).2 : ℝ))
        have hsub : (a : ℝ) * ((pOf d₁).2 : ℝ) - (a : ℝ) * ((pOf d₂).2 : ℝ) =
            (a : ℝ) * (((pOf d₁).2 : ℝ) - ((pOf d₂).2 : ℝ)) := by ring
        rw [← hsub]
        linarith
      rw [abs_mul, abs_of_pos haR] at hdiff
      have hlt1 : |((pOf d₁).2 : ℝ) - ((pOf d₂).2 : ℝ)| < 1 := by nlinarith
      rw [abs_lt] at hlt1
      have h1Z : (pOf d₁).2 - (pOf d₂).2 < 1 := by
        have : (((pOf d₁).2 - (pOf d₂).2 : ℤ) : ℝ) < 1 := by push_cast; exact hlt1.2
        exact_mod_cast this
      have h2Z : (-1 : ℤ) < (pOf d₁).2 - (pOf d₂).2 := by
        have : ((-1 : ℤ) : ℝ) < (((pOf d₁).2 - (pOf d₂).2 : ℤ) : ℝ) := by push_cast; exact hlt1.1
        exact_mod_cast this
      omega
    rw [← hpOf_eq d₁, ← hpOf_eq d₂, hi_eq, hj_eq]
  have hE_decomp :
      E ∩ Ico (-((b : ℝ) / 20)) (-((b : ℝ) / 20) + (a : ℝ) * (b : ℝ)) =
      ⋃ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Jset d := by
    ext s
    simp only [mem_inter_iff, mem_Ico, mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hs_lo, hs_hi⟩
      rw [abs_le] at hi hj
      have hi_nn : 0 ≤ i := by
        have : -(b : ℝ) / 10 ≤ (b : ℝ) * (i : ℝ) := by linarith
        have hiR : -(1 : ℝ) < (i : ℝ) := by nlinarith
        have hiZ : (-1 : ℤ) < i := by exact_mod_cast hiR
        omega
      have hi_lt : i < (a : ℤ) := by
        have : (b : ℝ) * (i : ℝ) < (a : ℝ) * (b : ℝ) := by linarith
        have hiR : (i : ℝ) < (a : ℝ) := by nlinarith
        exact_mod_cast hiR
      have hi_nat_lt : i.toNat < a := by omega
      have hi_cast : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi_nn
      set d : ℤ := (b : ℤ) * i - (a : ℤ) * j
      have hd_abs : |(d : ℝ)| ≤ ((a : ℝ) + (b : ℝ)) / 20 := by
        have hdR : (d : ℝ) = (b : ℝ) * (i : ℝ) - (a : ℝ) * (j : ℝ) := by
          dsimp only [d]; push_cast; ring
        rw [hdR, abs_le]
        constructor <;> linarith
      have hd_bound : -(M : ℤ) ≤ d ∧ d ≤ (M : ℤ) := by
        have hMR : ((a : ℝ) + (b : ℝ)) / 20 ≤ (M : ℝ) := by
          dsimp only [M]; push_cast; linarith
        have habs_le : |(d : ℝ)| ≤ (M : ℝ) := hd_abs.trans hMR
        rw [abs_le] at habs_le
        exact ⟨by exact_mod_cast habs_le.1, by exact_mod_cast habs_le.2⟩
      have hp_eq : (⟨i.toNat, hi_nat_lt⟩, j) = pOf d :=
        hpOf_uniq d (⟨i.toNat, hi_nat_lt⟩, j) (by change (b : ℤ) * (i.toNat : ℤ) - (a : ℤ) * j = d; rw [hi_cast])
      refine ⟨d, hd_bound, ?_⟩
      simp only [Jset, ← hp_eq, mem_inter_iff, mem_Icc]
      have hi_castR : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_cast
      rw [hi_castR]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨d, _, hs1, hs2⟩
      have h1 : |s - (b : ℝ) * (((pOf d).1 : ℕ) : ℝ)| ≤ (b : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs1.1, hs1.2]
      have h2 : |s - (a : ℝ) * ((pOf d).2 : ℝ)| ≤ (a : ℝ) / 20 := by
        rw [abs_le]; constructor <;> linarith [hs2.1, hs2.2]
      have hi_nn : (0 : ℝ) ≤ (((pOf d).1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hi_le : (((pOf d).1 : ℕ) : ℝ) ≤ (a : ℝ) - 1 := by
        have hlt : ((pOf d).1 : ℕ) + 1 ≤ a := (pOf d).1.isLt
        have : (((pOf d).1 : ℕ) : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
        linarith
      refine ⟨⟨⟨((pOf d).1 : ℕ), ?_⟩, ⟨(pOf d).2, h2⟩⟩, ?_, ?_⟩
      · exact_mod_cast h1
      · nlinarith [hs1.1]
      · nlinarith [hs1.2]
  -- Evaluate volume of each Jset d
  have hJ_vol : ∀ d : ℤ,
      volume (Jset d) = ENNReal.ofReal
        (max 0 (((a + b : ℕ) : ℝ) / 20 - |(d : ℝ)|) -
         max 0 (((b - a : ℕ) : ℝ) / 20 - |(d : ℝ)|)) := by
    intro d
    dsimp only [Jset]
    have hof_max : ∀ t : ℝ, ENNReal.ofReal t = ENNReal.ofReal (max 0 t) := fun t => by
      rcases le_total 0 t with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    rw [Set.Icc_inter_Icc, Real.volume_Icc, hof_max]
    congr 1
    have hdiff : (b : ℝ) * ((pOf d).1 : ℝ) - (a : ℝ) * ((pOf d).2 : ℝ) = (d : ℝ) := by
      have h1 := hpOf_eq d
      have h2 : ((b : ℤ) * ((pOf d).1 : ℤ) - (a : ℤ) * (pOf d).2 : ℝ) = (d : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      exact h2
    have hfor := interval_inter_length_formula
      (x := (b : ℝ) * ((pOf d).1 : ℝ)) (y := (a : ℝ) * ((pOf d).2 : ℝ))
      (R := (b : ℝ) / 20) (r := (a : ℝ) / 20)
      (by linarith) (by linarith [show (a : ℝ) ≤ (b : ℝ) from by exact_mod_cast hab_lt.le])
    rw [hfor, hdiff]
    have hsum_cast : ((a + b : ℕ) : ℝ) / 20 = (b : ℝ) / 20 + (a : ℝ) / 20 := by
      push_cast; ring
    have hsub_cast : ((b - a : ℕ) : ℝ) / 20 = (b : ℝ) / 20 - (a : ℝ) / 20 := by
      rw [Nat.cast_sub hab_lt.le]; ring
    rw [hsum_cast, hsub_cast]
  have hJ_nonneg : ∀ d : ℤ,
      0 ≤ max (0 : ℝ) (((a + b : ℕ) : ℝ) / 20 - |(d : ℝ)|) -
          max (0 : ℝ) (((b - a : ℕ) : ℝ) / 20 - |(d : ℝ)|) := by
    intro d
    have hle : ((b - a : ℕ) : ℝ) / 20 ≤ ((a + b : ℕ) : ℝ) / 20 := by
      have : b - a ≤ a + b := by omega
      have hR : ((b - a : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := max_le_max_left (0 : ℝ) (sub_le_sub_right hle |(d : ℝ)|)
    linarith
  have hE_vol :
      volume (E ∩ Ico (-((b : ℝ) / 20)) (-((b : ℝ) / 20) + (a : ℝ) * (b : ℝ))) =
      ENNReal.ofReal
        (((4 : ℝ) * (a : ℝ) * (b : ℝ) + (fMod (a + b) : ℝ) - (fMod (b - a) : ℝ)) / 400) := by
    rw [hE_decomp, measure_biUnion_finset hJ_disj (fun d _ => hJ_meas d)]
    simp_rw [hJ_vol]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hJ_nonneg d), Finset.sum_sub_distrib]
    congr 1
    rw [sum_triangular_profile (a + b) M (by dsimp only [M]; omega),
      sum_triangular_profile (b - a) M (by dsimp only [M]; omega)]
    rw [Nat.cast_add, Nat.cast_sub hab_lt.le]
    ring
  -- Convert back to volume.real
  have hnum_nn :
      0 ≤ ((4 : ℝ) * (a : ℝ) * (b : ℝ) + (fMod (a + b) : ℝ) - (fMod (b - a) : ℝ)) / 400 := by
    have h1 : (0 : ℝ) ≤ (fMod (a + b) : ℝ) := by exact_mod_cast fMod_nonneg (a + b)
    have h2 : (fMod (b - a) : ℝ) ≤ 100 := by exact_mod_cast fMod_le_100 (b - a)
    -- Wait: what if 4ab < 100? Actually it's the sum of nonnegative terms, so prove nonnegativity from the sum!
    have hsum_eq :
        ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (max (0 : ℝ) (((a + b : ℕ) : ℝ) / 20 - |(d : ℝ)|) -
           max (0 : ℝ) (((b - a : ℕ) : ℝ) / 20 - |(d : ℝ)|)) =
        ((4 : ℝ) * (a : ℝ) * (b : ℝ) + (fMod (a + b) : ℝ) - (fMod (b - a) : ℝ)) / 400 := by
      rw [Finset.sum_sub_distrib,
        sum_triangular_profile (a + b) M (by dsimp only [M]; omega),
        sum_triangular_profile (b - a) M (by dsimp only [M]; omega),
        Nat.cast_add, Nat.cast_sub hab_lt.le]
      ring
    rw [← hsum_eq]
    exact Finset.sum_nonneg fun d _ => hJ_nonneg d
  rw [MeasureTheory.measureReal_def, hvol_ab, hE_vol,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr habR.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr habR.le) hnum_nn)]
  dsimp only [M]
  field_simp [haR.ne', hbR.ne']

end ClosedBadArcOverlapAux

theorem Conjectures.LonelyRunner.ClosedBadArcPairOverlapFormula : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
    let J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
    ∀ x y : ℕ, 0 < x → x < y →
      let a := x / Nat.gcd x y
      let b := y / Nat.gcd x y
      vol (bad x ∩ bad y) = (J x y : ℝ) ∧
      (1 : ℝ)/100 - 1/(4 * (a : ℝ)*b) ≤ vol (bad x ∩ bad y)) := by
  classical
  intro bad vol f J x y hx0 hxy a b
  set g : ℕ := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx0
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hga : g * a = x := Nat.mul_div_cancel' hgx
  have hgb : g * b = y := Nat.mul_div_cancel' hgy
  have ha0 : 0 < a := by
    by_contra h
    have ha_eq : a = 0 := Nat.eq_zero_of_not_pos h
    rw [ha_eq, mul_zero] at hga
    omega
  have hab_lt : a < b := by nlinarith
  have hcop : Nat.Coprime a b := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg
    exact h1
  -- Reduce bad x ∩ bad y to bad a ∩ bad b by dilation by g
  let E_ab : Set ℝ := {u : ℝ |
    ClosedBadArcOverlapAux.rho ((a : ℝ) * u) ≤ 1 / 20 ∧
    ClosedBadArcOverlapAux.rho ((b : ℝ) * u) ≤ 1 / 20}
  have hE_meas : MeasurableSet E_ab := by
    have h1 : MeasurableSet {u : ℝ | ClosedBadArcOverlapAux.rho ((a : ℝ) * u) ≤ 1 / 20} :=
      measurableSet_Iic.preimage
        (ClosedBadArcOverlapAux.measurable_rho.comp (measurable_const.mul measurable_id))
    have h2 : MeasurableSet {u : ℝ | ClosedBadArcOverlapAux.rho ((b : ℝ) * u) ≤ 1 / 20} :=
      measurableSet_Iic.preimage
        (ClosedBadArcOverlapAux.measurable_rho.comp (measurable_const.mul measurable_id))
    exact h1.inter h2
  have hE_per : ∀ u : ℝ, u + 1 ∈ E_ab ↔ u ∈ E_ab := by
    intro u
    simp only [E_ab, Set.mem_ofPred_eq]
    have h1 : (a : ℝ) * (u + 1) = (a : ℝ) * u + ((a : ℤ) : ℝ) := by push_cast; ring
    have h2 : (b : ℝ) * (u + 1) = (b : ℝ) * u + ((b : ℤ) : ℝ) := by push_cast; ring
    rw [h1, h2, ClosedBadArcOverlapAux.rho_add_int, ClosedBadArcOverlapAux.rho_add_int]
  have hbad_xy_eq : bad x ∩ bad y = (fun t : ℝ => (g : ℝ) * t) ⁻¹' E_ab ∩ Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [bad, E_ab, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      ClosedBadArcOverlapAux.rho]
    have hxR : (x : ℝ) * t = (a : ℝ) * ((g : ℝ) * t) := by
      have : (x : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hga.symm
      rw [this]; ring
    have hyR : (y : ℝ) * t = (b : ℝ) * ((g : ℝ) * t) := by
      have : (y : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hgb.symm
      rw [this]; ring
    rw [hxR, hyR]
    tauto
  have hbad_ab_eq :
      E_ab ∩ Set.Ioo (0 : ℝ) 1 =
      {t ∈ Set.Ioo (0 : ℝ) 1 | ClosedBadArcOverlapAux.rho ((a : ℝ) * t) ≤ 1 / 20} ∩
      {t ∈ Set.Ioo (0 : ℝ) 1 | ClosedBadArcOverlapAux.rho ((b : ℝ) * t) ≤ 1 / 20} := by
    ext t
    simp only [E_ab, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hvol_eq : vol (bad x ∩ bad y) =
      ((4 : ℝ) * (a : ℝ) * (b : ℝ) +
        (ClosedBadArcOverlapAux.fMod (a + b) : ℝ) -
        (ClosedBadArcOverlapAux.fMod (b - a) : ℝ)) /
      (400 * (a : ℝ) * (b : ℝ)) := by
    dsimp only [vol]
    rw [MeasureTheory.measureReal_def, hbad_xy_eq,
      ClosedBadArcOverlapAux.volume_dilation_periodic E_ab hE_meas hE_per g hg,
      hbad_ab_eq, ← MeasureTheory.measureReal_def]
    exact ClosedBadArcOverlapAux.coprime_overlap_formula ha0 hab_lt hcop
  have hJ_cast : (J x y : ℝ) =
      ((4 : ℝ) * (a : ℝ) * (b : ℝ) +
        (ClosedBadArcOverlapAux.fMod (a + b) : ℝ) -
        (ClosedBadArcOverlapAux.fMod (b - a) : ℝ)) /
      (400 * (a : ℝ) * (b : ℝ)) := by
    have hmin : min x y = x := min_eq_left hxy.le
    have hmax : max x y = y := max_eq_right hxy.le
    have hf_eq : ∀ n, (f n : ℝ) = (ClosedBadArcOverlapAux.fMod n : ℝ) := fun _ => rfl
    dsimp only [J]
    rw [hmin, hmax]
    push_cast
    rfl
  constructor
  · rw [hvol_eq, hJ_cast]
  · rw [hvol_eq]
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_trans ha0 hab_lt)
    have hden : (0 : ℝ) < 400 * (a : ℝ) * (b : ℝ) := by positivity
    have hf1 : (0 : ℝ) ≤ (ClosedBadArcOverlapAux.fMod (a + b) : ℝ) := by
      exact_mod_cast ClosedBadArcOverlapAux.fMod_nonneg (a + b)
    have hf2 : (ClosedBadArcOverlapAux.fMod (b - a) : ℝ) ≤ 100 := by
      exact_mod_cast ClosedBadArcOverlapAux.fMod_le_100 (b - a)
    have hnum : (4 : ℝ) * (a : ℝ) * (b : ℝ) - 100 ≤
        (4 : ℝ) * (a : ℝ) * (b : ℝ) +
          (ClosedBadArcOverlapAux.fMod (a + b) : ℝ) -
          (ClosedBadArcOverlapAux.fMod (b - a) : ℝ) := by linarith
    have hdiv : ((4 : ℝ) * (a : ℝ) * (b : ℝ) - 100) / (400 * (a : ℝ) * (b : ℝ)) ≤
        ((4 : ℝ) * (a : ℝ) * (b : ℝ) +
          (ClosedBadArcOverlapAux.fMod (a + b) : ℝ) -
          (ClosedBadArcOverlapAux.fMod (b - a) : ℝ)) / (400 * (a : ℝ) * (b : ℝ)) :=
      div_le_div_of_nonneg_right hnum hden.le
    have hlhs : (1 : ℝ) / 100 - 1 / (4 * (a : ℝ) * (b : ℝ)) =
        ((4 : ℝ) * (a : ℝ) * (b : ℝ) - 100) / (400 * (a : ℝ) * (b : ℝ)) := by
      field_simp [haR.ne', hbR.ne']
      ring
    linarith

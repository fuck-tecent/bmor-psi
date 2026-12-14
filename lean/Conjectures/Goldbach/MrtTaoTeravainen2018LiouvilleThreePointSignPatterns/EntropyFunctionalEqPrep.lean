import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqAux

/-!
# Double-Log Weight, Progression Bijection, and Prime-Power Tail Lemmas

Pure-Mathlib helper lemmas (importing EntropyFunctionalEqAux, no Main) supporting the
1-step vs 2-step parity-flip proof of `logAvg3_small_of_comparison`:
- Double-log weights `uWeight a = 1 / (a * log a)`, `UWeight`, `harmIco`, and dyadic bounds,
- Exact coprime progression bijection `(h, b) ↦ W * h + b` and cumul-sum transfer,
- Non-prime prime-power tails, coprime dyadic weight sums, and reindexing `a = p * a'`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section

/-! ### Section 1: Double-log weights `uWeight`, `UWeight`, and `harmIco` -/

/-- Double-log weight `1 / (a * log a)`. -/
def uWeight (a : ℕ) : ℝ :=
  1 / ((a : ℝ) * Real.log (a : ℝ))

/-- Sum of `uWeight` over `(M₁, M₂]`. -/
def UWeight (M₁ M₂ : ℕ) : ℝ :=
  ∑ a ∈ Finset.Ioc M₁ M₂, uWeight a

/-- Harmonic sum `∑_{m ∈ [m₁, m₂)} 1 / m`. -/
def harmIco (m₁ m₂ : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)

lemma uWeight_nonneg {a : ℕ} (ha : 2 ≤ a) : 0 ≤ uWeight a := by
  unfold uWeight
  have hlog : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
  positivity

lemma uWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : uWeight b ≤ uWeight a := by
  unfold uWeight
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hle_ab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos hle_ab
  refine one_div_le_one_div_of_le (mul_pos ha_pos hlog_pos) ?_
  exact mul_le_mul hle_ab hlog_le hlog_pos.le (by linarith)

lemma sum_Ioc_dyadic_split {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ m₂), f a =
      ∑ m ∈ Finset.Ico m₁ m₂, ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), f a := by
  have hgen : ∀ k : ℕ,
      ∑ a ∈ Finset.Ioc (2 ^ m₁) (2 ^ (m₁ + k)), f a =
        ∑ m ∈ Finset.Ico m₁ (m₁ + k), ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), f a := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hpow1 : 2 ^ m₁ ≤ 2 ^ (m₁ + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow2 : 2 ^ (m₁ + j) ≤ 2 ^ (m₁ + (j + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hu : Finset.Ioc (2 ^ m₁) (2 ^ (m₁ + (j + 1))) =
          Finset.Ioc (2 ^ m₁) (2 ^ (m₁ + j)) ∪ Finset.Ioc (2 ^ (m₁ + j)) (2 ^ (m₁ + (j + 1))) := by
        ext a; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc (2 ^ m₁) (2 ^ (m₁ + j)))
          (Finset.Ioc (2 ^ (m₁ + j)) (2 ^ (m₁ + (j + 1)))) := by
        rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
      have hIco : Finset.Ico m₁ (m₁ + (j + 1)) = insert (m₁ + j) (Finset.Ico m₁ (m₁ + j)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hu, Finset.sum_union hd, ih, hIco,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), add_comm]
      have hadd : m₁ + j + 1 = m₁ + (j + 1) := by omega
      rw [hadd]
  simpa [Nat.add_sub_cancel' hm] using hgen (m₂ - m₁)

lemma uWeight_le_dyadic {m a : ℕ} (hm : 2 ≤ m) (ha : a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1))) :
    uWeight a ≤ 2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hgt : 2 ^ m < a := (Finset.mem_Ioc.mp ha).1
  have ha_ge : ((2 ^ m : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt.le
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (m : ℝ) / 2 ≤ Real.log (a : ℝ) := by
    have h1 := Real.log_le_log h2m_pos ha_ge
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith
  unfold uWeight
  have hden : ((m : ℝ) / 2) * ((2 ^ m : ℕ) : ℝ) ≤ (a : ℝ) * Real.log (a : ℝ) := by
    nlinarith [ha_ge, hlog_ge, h2m_pos, hm_pos]
  have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m : ℝ) / 2) * ((2 ^ m : ℕ) : ℝ)) hden
  have h2 : 1 / (((m : ℝ) / 2) * ((2 ^ m : ℕ) : ℝ)) = 2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)) := by
    field_simp [hm_pos.ne', h2m_pos.ne']
  linarith

lemma sum_uWeight_dyadic_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (4 * (m : ℝ)) ≤ ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), uWeight a ∧
    ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), uWeight a ≤ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hcard : ((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).card : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    rw [Nat.card_Ioc]
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [h2]; exact Nat.add_sub_cancel_left (2 ^ m) (2 ^ m)
    exact_mod_cast this
  constructor
  · calc
      1 / (4 * (m : ℝ))
        = ∑ _a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), (1 / (4 * (m : ℝ) * ((2 ^ m : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hm_pos.ne', h2m_pos.ne']
      _ ≤ ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), uWeight a := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_Ioc.mp ha with ⟨hlo, hhi⟩
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
          have ha_le : (a : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
            have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            have : a ≤ 2 * 2 ^ m := h2 ▸ hhi
            exact_mod_cast this
          have hlog_pos : 0 < Real.log (a : ℝ) := by
            refine Real.log_pos ?_
            have : 2 ≤ a := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm; omega
            exact_mod_cast (by omega : 1 < a)
          have hlog_le : Real.log (a : ℝ) ≤ 2 * (m : ℝ) := by
            have h1 := Real.log_le_log ha_pos (by exact_mod_cast hhi : (a : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ))
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
            have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            push_cast at h1; nlinarith
          unfold uWeight
          refine one_div_le_one_div_of_le (mul_pos ha_pos hlog_pos) ?_
          nlinarith [ha_le, hlog_le, ha_pos, hlog_pos]
  · calc
      ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), uWeight a
        ≤ ∑ _a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), (2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun a ha => uWeight_le_dyadic hm ha
      _ = 2 / (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hm_pos.ne', h2m_pos.ne']

lemma UWeight_bounds {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) :
    (1 / 4 : ℝ) * harmIco m₁ m₂ ≤ UWeight (2 ^ m₁) (2 ^ m₂) ∧
    UWeight (2 ^ m₁) (2 ^ m₂) ≤ 2 * harmIco m₁ m₂ := by
  unfold UWeight harmIco
  rw [sum_Ioc_dyadic_split hm]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hmI => ?_
    have hm2 : 2 ≤ m := le_trans hm₁ (Finset.mem_Ico.mp hmI).1
    have h1 := (sum_uWeight_dyadic_bounds hm2).1
    have h2 : (1 / 4 : ℝ) * (1 / (m : ℝ)) = 1 / (4 * (m : ℝ)) := by ring
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hmI => ?_
    have hm2 : 2 ≤ m := le_trans hm₁ (Finset.mem_Ico.mp hmI).1
    have h1 := (sum_uWeight_dyadic_bounds hm2).2
    have h2 : 2 * (1 / (m : ℝ)) = 2 / (m : ℝ) := by ring
    linarith

lemma exists_harmIco_ge (m₁ : ℕ) (hm₁ : 2 ≤ m₁) (B : ℝ) :
    ∃ m₂ : ℕ, m₁ < m₂ ∧ B ≤ harmIco m₁ m₂ := by
  let m₂ : ℕ := max (m₁ + 1) (Nat.ceil ((m₁ : ℝ) * Real.exp B) + 1)
  refine ⟨m₂, lt_of_lt_of_le (Nat.lt_succ_self m₁) (le_max_left _ _), ?_⟩
  have hm12 : m₁ ≤ m₂ := le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self m₁) (le_max_left _ _))
  have heq : harmIco m₁ m₂ = logHIoc (m₁ - 1) (m₂ - 1) := by
    unfold harmIco logHIoc
    refine Finset.sum_congr ?_ (fun m _ => by rw [one_div])
    ext m; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [heq]
  have hge := logHIoc_ge_log_div (A := m₁ - 1) (N := m₂ - 1) (by omega)
  have hs1 : m₁ - 1 + 1 = m₁ := by omega
  have hs2 : m₂ - 1 + 1 = m₂ := by omega
  rw [hs1, hs2] at hge
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_ge : (m₁ : ℝ) * Real.exp B ≤ (m₂ : ℝ) := by
    have h1 : Nat.ceil ((m₁ : ℝ) * Real.exp B) ≤ m₂ :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlog : Real.log ((m₁ : ℝ) * Real.exp B) ≤ Real.log (m₂ : ℝ) :=
    Real.log_le_log (by positivity) hm2_ge
  rw [Real.log_mul hm1_pos.ne' (Real.exp_pos B).ne', Real.log_exp] at hlog
  linarith

/-! ### Section 2: Progression bijection and cumul-sum transfer from `Comparison3Prop` -/

lemma coprime_progression_bijection {w H : ℕ} (hw : 2 ≤ w) (g : ℕ → ℝ) :
    let W := primorialW w
    ∑ b ∈ (Finset.range W).filter (fun b => Nat.Coprime b W),
      ∑ h ∈ Finset.Icc 1 H, g (W * h + b) =
    ∑ a ∈ (Finset.Ioc W (W * (H + 1))).filter (fun a => Nat.Coprime a W), g a := by
  intro W
  have hW2 : 2 ≤ W := primorialW_ge_two hw
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun bh : ℕ × ℕ => W * bh.2 + bh.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro bh hbh
    rcases Finset.mem_product.mp hbh with ⟨hb, hh⟩
    rcases Finset.mem_filter.mp hb with ⟨hbW, hbcop⟩
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hb_lt : bh.1 < W := Finset.mem_range.mp hbW
    have hb_pos : 1 ≤ bh.1 := by
      by_contra h0; have : bh.1 = 0 := by omega
      rw [this, Nat.coprime_zero_left] at hbcop; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_comm]
    exact hbcop
  · intro bh₁ hbh₁ bh₂ hbh₂ heq
    dsimp only at heq
    have hb1 : bh₁.1 < W := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbh₁).1).1
    have hb2 : bh₂.1 < W := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbh₂).1).1
    have hdiv : bh₁.2 = bh₂.2 := by
      have h1 : (W * bh₁.2 + bh₁.1) / W = bh₁.2 := by
        rw [Nat.mul_add_div (by omega : 0 < W), Nat.div_eq_of_lt hb1, add_zero]
      have h2 : (W * bh₂.2 + bh₂.1) / W = bh₂.2 := by
        rw [Nat.mul_add_div (by omega : 0 < W), Nat.div_eq_of_lt hb2, add_zero]
      rw [← h1, heq, h2]
    rw [hdiv] at heq
    exact Prod.ext (by omega) hdiv
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨hI, hacop⟩
    rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
    have hndvd : ¬ W ∣ a := by
      intro hdvd
      have hg : Nat.gcd a W = W := Nat.gcd_eq_right hdvd
      unfold Nat.Coprime at hacop; omega
    have hlt : a < W * (H + 1) := by
      rcases eq_or_lt_of_le hhi with rfl | hlt'
      · exact absurd (dvd_mul_right W (H + 1)) hndvd
      · exact hlt'
    let b : ℕ := a % W
    let h : ℕ := a / W
    have hb_lt : b < W := Nat.mod_lt a (by omega)
    have hbcop : Nat.Coprime b W := by
      unfold Nat.Coprime at hacop ⊢
      dsimp [b]; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hacop
    have h1 : 1 ≤ h := by
      dsimp [h]; exact (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by omega)
    have h2 : h ≤ H := by
      dsimp [h]
      by_contra hgt; push Not at hgt
      have hle : W * (H + 1) ≤ a := (Nat.mul_le_mul_left W hgt).trans (Nat.mul_div_le a W)
      omega
    refine ⟨(b, h), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hb_lt, hbcop⟩, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, ?_⟩
    dsimp [b, h]; exact Nat.div_add_mod a W

/-- Elementary count of `a ∈ [1, k]` with `¬ Coprime a (primorialW w)` and `vonMangoldt a ≠ 0`. -/
private lemma sum_vonMangoldt_noncoprime_le {w k : ℕ} (hk : 2 ≤ k) :
    ∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a (primorialW w)),
      ArithmeticFunction.vonMangoldt a ≤
      (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) := by
  let S := (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a (primorialW w) ∧ IsPrimePow a)
  have hsub :
      ∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a (primorialW w)),
          ArithmeticFunction.vonMangoldt a =
        ∑ a ∈ S, ArithmeticFunction.vonMangoldt a := by
    symm
    refine Finset.sum_subset (fun a ha => by
        simp only [S, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩)
      (fun a ha hnot => by
        simp only [Finset.mem_filter] at ha
        simp only [S, Finset.mem_filter, not_and] at hnot
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp => hnot ha.1 ha.2 hpp))
  rw [hsub]
  have hcard : S.card ≤ w * (Nat.log 2 k + 1) := by
    let T := (Finset.Icc 1 w) ×ˢ (Finset.range (Nat.log 2 k + 1))
    have hinj : S ⊆ T.image (fun pr : ℕ × ℕ => pr.1 ^ pr.2) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hI, hncop, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨_, hak⟩
      obtain ⟨p, r, hp_irr, hr, rfl⟩ := (isPrimePow_nat_iff a).mp hpp
      have hp : p.Prime := Nat.prime_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
      have hpw : p ≤ w := by
        by_contra hgt; push Not at hgt
        have hcop_p : Nat.Coprime p (primorialW w) := coprime_primorialW_of_gt hp hgt
        exact hncop (hcop_p.pow_left r)
      have hr_le : r ≤ Nat.log 2 k := by
        have h2r : 2 ^ r ≤ k := (Nat.pow_le_pow_left hp.two_le r).trans hak
        exact Nat.le_log_of_pow_le (by norm_num) h2r
      exact Finset.mem_image.mpr ⟨(p, r), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpw⟩, Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc
      S.card ≤ (T.image (fun pr : ℕ × ℕ => pr.1 ^ pr.2)).card := Finset.card_le_card hinj
      _ ≤ T.card := Finset.card_image_le
      _ = w * (Nat.log 2 k + 1) := by simp [T, Finset.card_product]
  have hterm : ∀ a ∈ S, ArithmeticFunction.vonMangoldt a ≤ Real.log (k : ℝ) := by
    intro a ha
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨ha1, hak⟩
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hak))
  calc
    ∑ a ∈ S, ArithmeticFunction.vonMangoldt a
      ≤ ∑ _a ∈ S, Real.log (k : ℝ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((w * (Nat.log 2 k + 1) : ℕ) : ℝ) * Real.log (k : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
    _ = (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) := by push_cast; ring

/-- Converts the `W`-tricked progression comparison at `H = k / W` into a cumul-sum bound on `[1, k]`. -/
lemma cumul_sum_comparison_of_wtricked {w k : ℕ} (hw : 2 ≤ w)
    (hkW : primorialW w ≤ k) {η : ℝ} (hη : 0 ≤ η) (f : ℕ → ℝ) (hf : ∀ a, |f a| ≤ 2)
    (hcomp : ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
      |(1 / ((k / primorialW w : ℕ) : ℝ)) * ∑ h ∈ Finset.Icc 1 (k / primorialW w),
        (((Nat.totient (primorialW w) : ℝ) / (primorialW w : ℝ)) *
          ArithmeticFunction.vonMangoldt (primorialW w * h + b) - 1) *
          f (primorialW w * h + b)| ≤ η) :
    let W := primorialW w
    |∑ a ∈ Finset.Icc 1 k,
      (ArithmeticFunction.vonMangoldt a -
        (if Nat.Coprime a W then (W : ℝ) / (Nat.totient W : ℝ) else 0)) * f a| ≤
      η * (k : ℝ) + 4 * (W : ℝ) * Real.log ((2 * k : ℕ) : ℝ) +
        2 * (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) +
        4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) := by
  intro W
  set H : ℕ := k / W
  have hW2 : 2 ≤ W := primorialW_ge_two hw
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hH1 : 1 ≤ H := (Nat.le_div_iff_mul_le (by omega : 0 < W)).mpr (by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hWH_le : W * H ≤ k := Nat.mul_div_le k W
  have hk_lt : k < W * (H + 1) := by
    have h1 := Nat.lt_div_mul_add (a := k) (by omega : 0 < W)
    have h2 : (k / W) * W = W * H := by dsimp [H]; ring
    nlinarith
  have hWH1_le : W * (H + 1) ≤ 2 * k := by nlinarith
  have hk2 : 2 ≤ k := by omega
  let R := (Finset.range W).filter (fun b => Nat.Coprime b W)
  have hR_card : R.card = Nat.totient W := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext b; dsimp [R]; simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
  have hcore :
      |∑ a ∈ (Finset.Ioc W (W * (H + 1))).filter (fun a => Nat.Coprime a W),
          (ArithmeticFunction.vonMangoldt a - (W : ℝ) / (Nat.totient W : ℝ)) * f a| ≤
        η * (k : ℝ) := by
    rw [← coprime_progression_bijection hw]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ b ∈ R, |∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.vonMangoldt (W * h + b) - (W : ℝ) / (Nat.totient W : ℝ)) *
            f (W * h + b)|
        ≤ ∑ _b ∈ R, (((W : ℝ) / (Nat.totient W : ℝ)) * (H : ℝ) * η) := by
          refine Finset.sum_le_sum fun b hb => ?_
          rcases Finset.mem_filter.mp hb with ⟨hbW, hbcop⟩
          have hcb := hcomp b (Finset.mem_range.mp hbW) hbcop
          have hrew :
              ∑ h ∈ Finset.Icc 1 H,
                (ArithmeticFunction.vonMangoldt (W * h + b) - (W : ℝ) / (Nat.totient W : ℝ)) *
                  f (W * h + b) =
              ((W : ℝ) / (Nat.totient W : ℝ)) * (H : ℝ) *
                ((1 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H,
                  (((Nat.totient W : ℝ) / (W : ℝ)) *
                    ArithmeticFunction.vonMangoldt (W * h + b) - 1) *
                    f (W * h + b)) := by
            rw [mul_assoc, ← mul_assoc (H : ℝ), mul_one_div_cancel hH_pos.ne', one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            field_simp [hW_pos.ne', hφ_pos.ne']
          rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < ((W : ℝ) / (Nat.totient W : ℝ)) * (H : ℝ))]
          exact mul_le_mul_of_nonneg_left hcb (by positivity)
      _ = (W : ℝ) * (H : ℝ) * η := by
          rw [Finset.sum_const, hR_card, nsmul_eq_mul]; field_simp [hφ_pos.ne']
      _ ≤ η * (k : ℝ) := by
          have hWHR : (W : ℝ) * (H : ℝ) ≤ (k : ℝ) := by exact_mod_cast hWH_le
          nlinarith [hη]
  -- Decompose `Icc 1 k` vs `(Ioc W (W*(H+1))).filter (Coprime · W)`
  let D : ℕ → ℝ := fun a =>
    (ArithmeticFunction.vonMangoldt a - (W : ℝ) / (Nat.totient W : ℝ)) * f a
  have hsplit_cop :
      ∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a W), D a -
        ∑ a ∈ (Finset.Ioc W (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a =
      (∑ a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W), D a) -
      (∑ a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a) := by
    have hu1 : Finset.Icc 1 k = Finset.Icc 1 W ∪ Finset.Ioc W k := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 W) (Finset.Ioc W k) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hu2 : Finset.Ioc W (W * (H + 1)) = Finset.Ioc W k ∪ Finset.Ioc k (W * (H + 1)) := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hd2 : Disjoint (Finset.Ioc W k) (Finset.Ioc k (W * (H + 1))) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hu1, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd1),
      hu2, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd2)]
    ring
  have hfull_split :
      ∑ a ∈ Finset.Icc 1 k,
          (ArithmeticFunction.vonMangoldt a -
            (if Nat.Coprime a W then (W : ℝ) / (Nat.totient W : ℝ) else 0)) * f a =
        (∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a W), D a) +
        (∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
          ArithmeticFunction.vonMangoldt a * f a) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun a => Nat.Coprime a W))
        ((Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Finset.Icc 1 k =
        (Finset.Icc 1 k).filter (fun a => Nat.Coprime a W) ∪
        (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun a ha => by
        dsimp [D]; rw [ite_eq_left (Finset.mem_filter.mp ha).2]
    · refine Finset.sum_congr rfl fun a ha => by
        rw [ite_eq_right (Finset.mem_filter.mp ha).2, sub_zero]
  have hD_bound : ∀ a : ℕ, 1 ≤ a → a ≤ 2 * k →
      |D a| ≤ 2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ)) := by
    intro a ha1 ha2k
    dsimp [D]
    rw [abs_mul]
    have hlam_le : ArithmeticFunction.vonMangoldt a ≤ Real.log ((2 * k : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha2k))
    have hlam_nn : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
    have h1 : |ArithmeticFunction.vonMangoldt a - (W : ℝ) / (Nat.totient W : ℝ)| ≤
        Real.log ((2 * k : ℕ) : ℝ) + (W : ℝ) / (Nat.totient W : ℝ) := by
      have := abs_sub (ArithmeticFunction.vonMangoldt a) ((W : ℝ) / (Nat.totient W : ℝ))
      rw [abs_of_nonneg hlam_nn, abs_of_pos (by positivity : 0 < (W : ℝ) / (Nat.totient W : ℝ))] at this
      linarith
    have hlog_nn : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k))
    nlinarith [hf a, abs_nonneg (f a),
      abs_nonneg (ArithmeticFunction.vonMangoldt a - (W : ℝ) / (Nat.totient W : ℝ))]
  have hbd1 : |∑ a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W), D a| ≤
      (W : ℝ) * (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) := by
    calc
      |∑ a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W), D a|
        ≤ ∑ a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W), |D a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W),
            (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) :=
          Finset.sum_le_sum fun a ha => by
            rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨h1, h2⟩
            exact hD_bound a h1 (by omega)
      _ ≤ (W : ℝ) * (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.Icc 1 W).filter (fun a => Nat.Coprime a W)).card ≤ W := by
            have := Finset.card_filter_le (Finset.Icc 1 W) (fun a => Nat.Coprime a W)
            rw [Nat.card_Icc] at this; omega
          have hlog_nn : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hbd2 : |∑ a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a| ≤
      (W : ℝ) * (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) := by
    calc
      |∑ a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a|
        ≤ ∑ a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W), |D a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W),
            (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) :=
          Finset.sum_le_sum fun a ha => by
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1 with ⟨h1, h2⟩
            exact hD_bound a (by omega) (h2.trans hWH1_le)
      _ ≤ (W : ℝ) * (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W)).card ≤ W := by
            have := Finset.card_filter_le (Finset.Ioc k (W * (H + 1))) (fun a => Nat.Coprime a W)
            rw [Nat.card_Ioc] at this
            have hmul : W * (H + 1) = W * H + W := by ring
            omega
          have hlog_nn : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hncop :
      |∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
          ArithmeticFunction.vonMangoldt a * f a| ≤
        2 * (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) := by
    calc
      |∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
          ArithmeticFunction.vonMangoldt a * f a|
        ≤ ∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
            |ArithmeticFunction.vonMangoldt a * f a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
            2 * ArithmeticFunction.vonMangoldt a := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have h := mul_le_mul_of_nonneg_left (hf a) (ArithmeticFunction.vonMangoldt_nonneg (n := a))
          linarith
      _ = 2 * ∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W),
            ArithmeticFunction.vonMangoldt a := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_noncoprime_le hk2) (by norm_num)
      _ = 2 * (w : ℝ) * ((Nat.log 2 k : ℝ) + 1) * Real.log (k : ℝ) := by ring
  rw [hfull_split]
  have ht1 := abs_add_le
    (∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a W), D a)
    (∑ a ∈ (Finset.Icc 1 k).filter (fun a => ¬ Nat.Coprime a W), ArithmeticFunction.vonMangoldt a * f a)
  have ht2 := abs_sub_abs_le_abs_sub
    (∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a W), D a)
    (∑ a ∈ (Finset.Ioc W (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a)
  rw [hsplit_cop] at ht2
  have ht3 := abs_sub
    (∑ a ∈ (Finset.Icc 1 W).filter (fun a => Nat.Coprime a W), D a)
    (∑ a ∈ (Finset.Ioc k (W * (H + 1))).filter (fun a => Nat.Coprime a W), D a)
  have hring :
      2 * ((W : ℝ) * (2 * Real.log ((2 * k : ℕ) : ℝ) + 2 * ((W : ℝ) / (Nat.totient W : ℝ)))) =
        4 * (W : ℝ) * Real.log ((2 * k : ℕ) : ℝ) + 4 * ((W : ℝ) ^ 2 / (Nat.totient W : ℝ)) := by ring
  linarith

end

end MrtTt2018

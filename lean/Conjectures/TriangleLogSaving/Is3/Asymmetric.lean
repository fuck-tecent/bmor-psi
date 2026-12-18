import Conjectures.TriangleLogSaving.Is3.Symmetric

namespace Conjectures.TriangleLogSaving.Is3Aux

-- ============================================================================
-- Section 3C: Case 2 (Asymmetric Heavy Blocks) and Final Assembly
-- ============================================================================

lemma pow_1024_mul_le {k : ℕ} (hk : 20 ≤ k) : 1024 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    calc 1024 * (n + 1) ≤ 2 * (1024 * n) := by omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

lemma nonprime_primePow_card_le {k : ℕ} (hk : 20 ≤ k) :
    ((Finset.Icc 1 (2 ^ (20 * k + 1))).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card ≤
      2 ^ (12 * k) := by
  let N : ℕ := 2 ^ (20 * k + 1)
  let P_max : ℕ := 2 ^ (11 * k)
  let Grid := Finset.Icc 2 P_max ×ˢ Finset.Icc 2 (20 * k + 1)
  have hsub : (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n) ⊆
      Grid.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro n hn
    obtain ⟨hn_icc, hpp, hnpr⟩ := Finset.mem_filter.mp hn
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_icc).2
    obtain ⟨p, e, hp, he_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have he2 : 2 ≤ e := by
      rcases eq_or_lt_of_le (by omega : 1 ≤ e) with rfl | hgt
      · rw [pow_one] at hnpr; exact False.elim (hnpr hp)
      · exact hgt
    have hp_le : p ≤ P_max := by
      by_contra hgt
      have hp_ge : P_max + 1 ≤ p := by omega
      have hsq1 : (P_max + 1) * (P_max + 1) ≤ p * p := Nat.mul_le_mul hp_ge hp_ge
      have hsq2 : p * p ≤ p ^ e := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
      have hP2_ge_N : N ≤ P_max * P_max := by
        dsimp only [N, P_max]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have he_le : e ≤ 20 * k + 1 := by
      by_contra hgt
      have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h2 : 2 ^ (20 * k + 1) < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) (by omega)
      dsimp only [N] at hn_le
      omega
    exact Finset.mem_image.mpr ⟨(p, e),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hpow_k := pow_1024_mul_le hk
  calc ((Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card
    _ ≤ (Grid.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
    _ ≤ Grid.card := Finset.card_image_le
    _ = (Finset.Icc 2 P_max).card * (Finset.Icc 2 (20 * k + 1)).card := Finset.card_product _ _
    _ ≤ P_max * (20 * k + 1) := by
        rw [Nat.card_Icc, Nat.card_Icc]
        exact Nat.mul_le_mul
          (Nat.sub_le_of_le_add (Nat.add_le_add_left (by norm_num : 1 ≤ 2) P_max)) (by omega)
    _ ≤ P_max * (1024 * k) := Nat.mul_le_mul_left P_max (by omega)
    _ ≤ 2 ^ (11 * k) * 2 ^ k := Nat.mul_le_mul_left _ hpow_k
    _ = 2 ^ (12 * k) := by rw [← pow_add]; congr 1; omega

lemma E0Fn_diff_in_light_block_lb {k r' a b : ℕ} (hk : 20 ≤ k)
    (hr' : r' < 2 * 2 ^ (16 * k))
    (hlight : ((blockFn (2 ^ (4 * k)) r').filter Nat.Prime).card < 2 * 2 ^ (3 * k))
    (ha : a ∈ blockFn (2 ^ (4 * k)) r') (hb : b ∈ blockFn (2 ^ (4 * k)) r')
    (hab_gap : a + 2 ^ (4 * k) / 4 ≤ b) :
    let L1 : ℕ := 2 ^ (4 * k)
    let pp : ℕ := ((blockFn L1 r').filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card
    ((L1 : ℝ) / 8) - 21 * (k : ℝ) * (pp : ℝ) ≤ E0Fn a - E0Fn b := by
  intro L1 pp
  let B : ℕ := 2 ^ (3 * k)
  let N : ℕ := 2 ^ (20 * k + 1)
  have hab : a ≤ b := le_trans (Nat.le_add_right a _) hab_gap
  have hE0_diff : E0Fn a - E0Fn b =
      ((b - a : ℕ) : ℝ) - ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
    rw [← sum_LFn_P0_sub_one_eq_E0Fn a, ← sum_LFn_P0_sub_one_eq_E0Fn b]
    have hsplit : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      omega
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsub_sum : ∑ n ∈ Finset.Ioc a b, (LFn P0 n - 1) =
        (∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n) - ((b - a : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_one]
      congr 1; exact Finset.sum_congr rfl fun n _ => LFn_P0_eq_vonMangoldt n
    rw [hsub_sum]; ring
  have hIoc_sub : Finset.Ioc a b ⊆ blockFn L1 r' := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb2 := (Finset.mem_Icc.mp hb).2
    dsimp only [L1] at ha1 hb2 ⊢
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hN_eq : N = 2 * 2 ^ (16 * k) * L1 := by
    dsimp only [N, L1]
    calc 2 ^ (20 * k + 1) = 2 ^ 1 * 2 ^ (16 * k) * 2 ^ (4 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 2 * 2 ^ (16 * k) * 2 ^ (4 * k) := by norm_num
  have hlogN_le : Real.log (N : ℝ) ≤ 21 * (k : ℝ) := by
    dsimp only [N]; push_cast; rw [Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    push_cast; nlinarith
  have hvm_sum_ub : ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n ≤
      ((2 * B + pp : ℕ) : ℝ) * (21 * (k : ℝ)) := by
    have hfilt_eq : ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ (Finset.Ioc a b).filter IsPrimePow, ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hpp : IsPrimePow n
      · simp only [hpp, ↓reduceIte]
      · simp only [hpp, ↓reduceIte, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    have hfilt_sub : (Finset.Ioc a b).filter IsPrimePow ⊆
        (blockFn L1 r').filter Nat.Prime ∪
        (blockFn L1 r').filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n) := by
      intro n hn
      obtain ⟨hn_ioc, hpp⟩ := Finset.mem_filter.mp hn
      have hn_blk := hIoc_sub hn_ioc
      by_cases hpr : Nat.Prime n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn_blk, hpr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn_blk, hpp, hpr⟩)
    have hcard_le : ((Finset.Ioc a b).filter IsPrimePow).card ≤ 2 * B + pp := by
      calc ((Finset.Ioc a b).filter IsPrimePow).card
        _ ≤ ((blockFn L1 r').filter Nat.Prime ∪
              (blockFn L1 r').filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card :=
            Finset.card_le_card hfilt_sub
        _ ≤ ((blockFn L1 r').filter Nat.Prime).card + pp := Finset.card_union_le _ _
        _ ≤ 2 * B + pp := by dsimp only [L1, B] at hlight ⊢; omega
    have hterm_ub : ∀ n ∈ (Finset.Ioc a b).filter IsPrimePow,
        ArithmeticFunction.vonMangoldt n ≤ 21 * (k : ℝ) := by
      intro n hn
      have hn_blk := hIoc_sub (Finset.mem_filter.mp hn).1
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn_blk
      have hn_le_N : n ≤ N := by
        have hle : (r' + 1) * L1 ≤ 2 * 2 ^ (16 * k) * L1 := Nat.mul_le_mul_right L1 hr'
        rw [hN_eq]; omega
      calc ArithmeticFunction.vonMangoldt n
        _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
              (by exact_mod_cast hn_le_N)
        _ ≤ 21 * (k : ℝ) := hlogN_le
    rw [hfilt_eq]
    calc ∑ n ∈ (Finset.Ioc a b).filter IsPrimePow, ArithmeticFunction.vonMangoldt n
      _ ≤ ∑ _n ∈ (Finset.Ioc a b).filter IsPrimePow, (21 * (k : ℝ)) :=
          Finset.sum_le_sum hterm_ub
      _ = (((Finset.Ioc a b).filter IsPrimePow).card : ℝ) * (21 * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * B + pp : ℕ) : ℝ) * (21 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hgap_r : (L1 : ℝ) / 4 ≤ ((b - a : ℕ) : ℝ) := by
    have h4L : 4 * (L1 / 4) = L1 := by
      dsimp only [L1]
      conv_lhs => rw [show 4 * k = (4 * k - 2) + 2 by omega, pow_add,
        show 2 ^ 2 = 4 by norm_num, Nat.mul_div_cancel _ (by norm_num)]
      conv_rhs => rw [show 4 * k = 2 + (4 * k - 2) by omega, pow_add,
        show 2 ^ 2 = 4 by norm_num]
    have hba : L1 / 4 ≤ b - a := by dsimp only [L1]; omega
    have hba_r : ((L1 / 4 : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hba
    have h4L_r : 4 * ((L1 / 4 : ℕ) : ℝ) = (L1 : ℝ) := by exact_mod_cast h4L
    linarith
  have h2B_small : (2 * (B : ℝ)) * (21 * (k : ℝ)) ≤ (L1 : ℝ) / 8 := by
    have hnat : 8 * (2 * B * (21 * k)) ≤ L1 := by
      have hpow := pow_1024_mul_le hk
      dsimp only [B, L1]
      calc 8 * (2 * 2 ^ (3 * k) * (21 * k))
        _ = 2 ^ (3 * k) * (336 * k) := by ring
        _ ≤ 2 ^ (3 * k) * (1024 * k) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (3 * k) * 2 ^ k := Nat.mul_le_mul_left _ hpow
        _ = 2 ^ (4 * k) := by rw [← pow_add]; congr 1; omega
    have hr : (8 : ℝ) * (2 * (B : ℝ) * (21 * (k : ℝ))) ≤ (L1 : ℝ) := by
      have hcast : (((8 * (2 * B * (21 * k))) : ℕ) : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    linarith
  rw [hE0_diff]
  push_cast at hvm_sum_ub
  linarith

lemma QQuad_same_side_bounds {K0 L1 N B : ℕ}
    (hN : N = 2 * K0 * L1)
    (S_r : Finset ℕ)
    (hside : (∀ r ∈ S_r, r < K0) ∨ (∀ r ∈ S_r, K0 ≤ r ∧ r < 2 * K0))
    (w : ℕ → ℝ)
    (hw_supp : ∀ n : ℕ, w n ≠ 0 → n ∈ S_r.biUnion (blockFn L1))
    (hw_sum : |∑ a ∈ S_r.biUnion (blockFn L1), w a| ≤ 2 * (B : ℝ)) :
    0 ≤ QQuad w N ∧ QQuad w N ≤ 4 * (B : ℝ) ^ 2 := by
  let U := S_r.biUnion (blockFn L1)
  have hU_sub : U ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxr
    have hr_lt : r < 2 * K0 := by
      rcases hside with hlo | hhi
      · have := hlo r hr; omega
      · exact (hhi r hr).2
    have hle : (r + 1) * L1 ≤ 2 * K0 * L1 := Nat.mul_le_mul_right L1 hr_lt
    rw [hN]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hQ_U : QQuad w N = ∑ a ∈ U, ∑ b ∈ U, if a + b ≤ N then w a * w b else 0 := by
    have h1 : QQuad w N =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then w a * w b else 0 := by
      unfold QQuad
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h1]; symm
    refine (Finset.sum_subset hU_sub fun a _ haU => ?_).trans ?_
    · have hwa : w a = 0 := by by_contra h; exact haU (hw_supp a h)
      simp [hwa]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_subset hU_sub fun b _ hbU => ?_
      have hwb : w b = 0 := by by_contra h; exact hbU (hw_supp b h)
      simp [hwb]
  rcases hside with hlo | hhi
  · have hall : ∀ a ∈ U, ∀ b ∈ U, a + b ≤ N := by
      intro a ha b hb
      obtain ⟨ra, hra, hxa⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨rb, hrb, hxb⟩ := Finset.mem_biUnion.mp hb
      have ha2 := (Finset.mem_Icc.mp hxa).2
      have hb2 := (Finset.mem_Icc.mp hxb).2
      have hra_le : (ra + 1) * L1 ≤ K0 * L1 := Nat.mul_le_mul_right L1 (hlo ra hra)
      have hrb_le : (rb + 1) * L1 ≤ K0 * L1 := Nat.mul_le_mul_right L1 (hlo rb hrb)
      have h2K : K0 * L1 + K0 * L1 = 2 * K0 * L1 := by ring
      rw [hN]; omega
    have hQ_sq : QQuad w N = (∑ a ∈ U, w a) ^ 2 := by
      rw [hQ_U]
      calc (∑ a ∈ U, ∑ b ∈ U, if a + b ≤ N then w a * w b else 0)
        _ = ∑ a ∈ U, ∑ b ∈ U, w a * w b :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
              simp only [hall a ha b hb, ↓reduceIte]
        _ = (∑ a ∈ U, w a) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hQ_sq]
    refine ⟨sq_nonneg _, ?_⟩
    calc (∑ a ∈ U, w a) ^ 2
      _ = |∑ a ∈ U, w a| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (B : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_sum 2
      _ = 4 * (B : ℝ) ^ 2 := by ring
  · have hnone : ∀ a ∈ U, ∀ b ∈ U, ¬ (a + b ≤ N) := by
      intro a ha b hb
      obtain ⟨ra, hra, hxa⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨rb, hrb, hxb⟩ := Finset.mem_biUnion.mp hb
      have ha1 := (Finset.mem_Icc.mp hxa).1
      have hb1 := (Finset.mem_Icc.mp hxb).1
      have hra_ge : K0 * L1 ≤ ra * L1 := Nat.mul_le_mul_right L1 (hhi ra hra).1
      have hrb_ge : K0 * L1 ≤ rb * L1 := Nat.mul_le_mul_right L1 (hhi rb hrb).1
      have h2K : K0 * L1 + K0 * L1 = 2 * K0 * L1 := by ring
      rw [hN]; omega
    have hQ_zero : QQuad w N = 0 := by
      rw [hQ_U]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      simp only [hnone a ha b hb, ↓reduceIte]
    rw [hQ_zero]
    exact ⟨le_rfl, by positivity⟩

def halfBlock (L1 r : ℕ) (isLeft : Bool) : Finset ℕ :=
  if isLeft then Finset.Icc (r * L1 + 2) (r * L1 + L1 / 2)
  else Finset.Icc (r * L1 + L1 / 2 + 1) ((r + 1) * L1 - 2)

lemma case2_block_pair_construct {k r : ℕ} (hk : 20 ≤ k) (isLeft : Bool)
    (hr_pos : 1 ≤ r)
    (hcard : 2 ^ (3 * k) ≤ ((halfBlock (2 ^ (4 * k)) r isLeft).filter Nat.Prime).card) :
    let L1 : ℕ := 2 ^ (4 * k)
    let B : ℕ := 2 ^ (3 * k)
    ∃ (p_fn c_fn : Fin B → ℕ),
      let Add_r := Finset.univ.image c_fn
      let Rem_r := Finset.univ.image p_fn
      Function.Injective p_fn ∧ Function.Injective c_fn ∧
      Add_r ⊆ blockFn L1 r ∧ Rem_r ⊆ blockFn L1 r ∧
      Add_r.card = B ∧ Rem_r.card = B ∧
      Disjoint Add_r Rem_r ∧
      (∀ c ∈ Add_r, ¬ Nat.Prime c) ∧ (∀ p ∈ Rem_r, Nat.Prime p) ∧
      (∀ j : Fin B, if isLeft then p_fn j + L1 / 4 ≤ c_fn j else c_fn j + L1 / 4 ≤ p_fn j) := by
  intro L1 B
  let P_set := (halfBlock L1 r isLeft).filter Nat.Prime
  let emb := P_set.orderEmbOfFin rfl
  let p_fn : Fin B → ℕ := fun j => emb ⟨j.val, by
    have hj := j.isLt; dsimp only [P_set, L1, B] at hj ⊢; omega⟩
  let c_fn : Fin B → ℕ := fun j =>
    if isLeft then (r + 1) * L1 - 2 - 2 * j.val else r * L1 + 2 + 2 * j.val
  have h8B_le_L1 : 8 * B ≤ L1 := by
    dsimp only [B, L1]
    calc 8 * 2 ^ (3 * k) = 2 ^ 3 * 2 ^ (3 * k) := by norm_num
      _ = 2 ^ (3 + 3 * k) := (pow_add 2 3 (3 * k)).symm
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
  have hL1_div4 : 4 * (L1 / 4) = L1 := by
    dsimp only [L1]
    conv_lhs => rw [show 4 * k = (4 * k - 2) + 2 by omega, pow_add,
      show 2 ^ 2 = 4 by norm_num, Nat.mul_div_cancel _ (by norm_num)]
    conv_rhs => rw [show 4 * k = 2 + (4 * k - 2) by omega, pow_add,
      show 2 ^ 2 = 4 by norm_num]
  have hL1_div2 : L1 / 2 = 2 * (L1 / 4) := by omega
  have hL1_even : ∃ Mh : ℕ, L1 = 2 * Mh :=
    ⟨2 ^ (4 * k - 1), by
      dsimp only [L1]
      conv_lhs => rw [show 4 * k = 1 + (4 * k - 1) by omega, pow_add, pow_one]⟩
  have hp_inj : Function.Injective p_fn := by
    intro j1 j2 heq
    have hinj := emb.injective heq
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  have hc_inj : Function.Injective c_fn := by
    intro j1 j2 heq
    have hj1 := j1.isLt
    have hj2 := j2.isLt
    have hmul : (r + 1) * L1 = r * L1 + L1 := by ring
    cases isLeft <;> dsimp only [c_fn] at heq <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  have hp_mem : ∀ j : Fin B, p_fn j ∈ halfBlock L1 r isLeft ∧ Nat.Prime (p_fn j) :=
    fun j => Finset.mem_filter.mp (P_set.orderEmbOfFin_mem rfl _)
  have hgap : ∀ j : Fin B,
      if isLeft then p_fn j + L1 / 4 ≤ c_fn j else c_fn j + L1 / 4 ≤ p_fn j := by
    intro j
    have hj := j.isLt
    have hpm := (hp_mem j).1
    have hmul : (r + 1) * L1 = r * L1 + L1 := by ring
    cases isLeft
    · dsimp only [halfBlock, c_fn] at hpm ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hpm ⊢
      have hp1 := (Finset.mem_Icc.mp hpm).1
      omega
    · dsimp only [halfBlock, c_fn] at hpm ⊢
      simp only [↓reduceIte] at hpm ⊢
      have hp2 := (Finset.mem_Icc.mp hpm).2
      omega
  have hc_sub : Finset.univ.image c_fn ⊆ blockFn L1 r := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    have hj := j.isLt
    have hmul : (r + 1) * L1 = r * L1 + L1 := by ring
    cases isLeft <;> dsimp only [c_fn] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp_sub : Finset.univ.image p_fn ⊆ blockFn L1 r := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    have hpm := (hp_mem j).1
    have hmul : (r + 1) * L1 = r * L1 + L1 := by ring
    cases isLeft <;> dsimp only [halfBlock] at hpm <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpm <;>
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hpm <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc_np : ∀ c ∈ Finset.univ.image c_fn, ¬ Nat.Prime c := by
    intro c hc hpr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    have hj := j.isLt
    obtain ⟨Mh, hMh⟩ := hL1_even
    have hgt2 : 2 < c_fn j := by
      have hc_mem := hc_sub (Finset.mem_image_of_mem c_fn (Finset.mem_univ j))
      have hc1 := (Finset.mem_Icc.mp hc_mem).1
      have : 8 ≤ r * L1 := Nat.le_trans (by omega : 8 ≤ L1) (Nat.le_mul_of_pos_left L1 hr_pos)
      omega
    have heven : 2 ∣ c_fn j := by
      cases isLeft <;> dsimp only [c_fn] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨r * Mh + 1 + j.val, by rw [hMh]; ring⟩
      · have h1 : 2 ∣ (r + 1) * L1 := ⟨(r + 1) * Mh, by rw [hMh]; ring⟩
        have h2 : 2 ∣ 2 + 2 * j.val := ⟨1 + j.val, by ring⟩
        rw [Nat.sub_sub]
        exact Nat.dvd_sub h1 h2
    have heq2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp heven
    omega
  have hp_pr : ∀ p ∈ Finset.univ.image p_fn, Nat.Prime p := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hp_mem j).2
  refine ⟨p_fn, c_fn, hp_inj, hc_inj, hc_sub, hp_sub, ?_, ?_, ?_, hc_np, hp_pr, hgap⟩
  · rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  · exact Finset.disjoint_left.mpr fun x hxA hxR => hc_np x hxA (hp_pr x hxR)

lemma case2_pair_term_bound {k r p c : ℕ} (hk : 20 ≤ k) (isLeft : Bool)
    (hr_lo : 2 ^ (16 * k) / 2 ≤ r) (hr_hi : r < 3 * (2 ^ (16 * k) / 2))
    (hlight_refl : 2 * 2 ^ (16 * k) - 1 - r ∉ heavyBlocks k)
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) →
      |E0Fn m| ≤ (1 / 100000 : ℝ) * ((2 ^ (20 * k + 1) : ℕ) : ℝ))
    (hp : p ∈ blockFn (2 ^ (4 * k)) r) (hc : c ∈ blockFn (2 ^ (4 * k)) r)
    (hgap : if isLeft then p + 2 ^ (4 * k) / 4 ≤ c else c + 2 ^ (4 * k) / 4 ≤ p) :
    let K0 : ℕ := 2 ^ (16 * k)
    let L1 : ℕ := 2 ^ (4 * k)
    let N : ℕ := 2 ^ (20 * k + 1)
    let r' : ℕ := 2 * K0 - 1 - r
    let pp : ℕ := ((blockFn L1 r').filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card
    |Real.log (c : ℝ) - Real.log (p : ℝ)| ≤ 2 / (K0 : ℝ) ∧
    (if isLeft then
      ((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ) - 441 * (k : ℝ) ^ 2 * (pp : ℝ) ≤
        Real.log (c : ℝ) * E0Fn (N - c) - Real.log (p : ℝ) * E0Fn (N - p)
     else
      Real.log (c : ℝ) * E0Fn (N - c) - Real.log (p : ℝ) * E0Fn (N - p) ≤
        -(((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ)) + 441 * (k : ℝ) ^ 2 * (pp : ℝ)) := by
  intro K0 L1 N r' pp
  let B : ℕ := 2 ^ (3 * k)
  let Y0 : ℕ := 2 ^ (20 * k - 1)
  have hK_div : K0 / 2 = 2 ^ (16 * k - 1) := by
    dsimp only [K0]
    conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
      Nat.mul_div_cancel _ (by norm_num)]
  have hK_even : 2 * (K0 / 2) = K0 := by
    rw [hK_div]; dsimp only [K0]
    calc 2 * 2 ^ (16 * k - 1) = 2 ^ 1 * 2 ^ (16 * k - 1) := by norm_num
      _ = 2 ^ (16 * k) := by rw [← pow_add]; congr 1; omega
  have hK_pos : 1 ≤ K0 / 2 := by rw [hK_div]; exact Nat.one_le_pow _ _ (by norm_num)
  have hN_eq : N = 2 * K0 * L1 := by
    dsimp only [N, K0, L1]
    calc 2 ^ (20 * k + 1) = 2 ^ 1 * 2 ^ (16 * k) * 2 ^ (4 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 2 * 2 ^ (16 * k) * 2 ^ (4 * k) := by norm_num
  have hY0_eq : Y0 = (K0 / 2) * L1 := by
    dsimp only [Y0, L1]; rw [hK_div, ← pow_add]; congr 1; omega
  have hr'_ico : r' ∈ Finset.Ico (K0 / 2) (3 * (K0 / 2)) := by
    dsimp only [r', K0] at hr_lo hr_hi ⊢
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hlight : ((blockFn (2 ^ (4 * k)) r').filter Nat.Prime).card < 2 * 2 ^ (3 * k) := by
    by_contra hge
    have hge' : 2 * 2 ^ (3 * k) ≤ ((blockFn (2 ^ (4 * k)) r').filter Nat.Prime).card :=
      Nat.le_of_not_lt hge
    exact hlight_refl (Finset.mem_filter.mpr ⟨hr'_ico, hge'⟩)
  have hrefl_mem : ∀ x ∈ blockFn (2 ^ (4 * k)) r, N - x ∈ blockFn (2 ^ (4 * k)) r' := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    have hsum1 : (r' + 1) * L1 + r * L1 = 2 * K0 * L1 := by
      rw [← Nat.add_mul]; congr 1; dsimp only [r', K0] at hr_hi ⊢; omega
    have hsum2 : r' * L1 + (r + 1) * L1 = 2 * K0 * L1 := by
      rw [← Nat.add_mul]; congr 1; dsimp only [r', K0] at hr_hi ⊢; omega
    have hL1_ge4 : 4 ≤ L1 := by
      dsimp only [L1]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp only [L1] at hsum1 hsum2 hN_eq hL1_ge4 ⊢
    rw [hN_eq]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- Log difference bound: |log c - log p| ≤ 2 / K0
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
  have hmul_Y0 : Y0 ≤ r * L1 := by
    rw [hY0_eq]; exact Nat.mul_le_mul_right L1 hr_lo
  have hp_ge_Y0 : Y0 ≤ p := by dsimp only [L1] at hmul_Y0; omega
  have hc_ge_Y0 : Y0 ≤ c := by dsimp only [L1] at hmul_Y0; omega
  have hcp_le_L1 : |(c : ℝ) - (p : ℝ)| ≤ (L1 : ℝ) := by
    have hmul : (r + 1) * 2 ^ (4 * k) = r * 2 ^ (4 * k) + 2 ^ (4 * k) := by ring
    have h1 : (c : ℝ) - (p : ℝ) ≤ (L1 : ℝ) := by
      have : c ≤ p + L1 := by dsimp only [L1]; omega
      have hr : (c : ℝ) ≤ ((p + L1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    have h2 : (p : ℝ) - (c : ℝ) ≤ (L1 : ℝ) := by
      have : p ≤ c + L1 := by dsimp only [L1]; omega
      have hr : (p : ℝ) ≤ ((c + L1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hlog_diff : |Real.log (c : ℝ) - Real.log (p : ℝ)| ≤ 2 / (K0 : ℝ) := by
    have hY0_pos : (0 : ℝ) < (Y0 : ℝ) := by positivity
    have hK0_ne : (K0 : ℝ) ≠ 0 := by
      have : 0 < K0 := by omega
      exact_mod_cast this.ne'
    have hL1_ne : (L1 : ℝ) ≠ 0 := by positivity
    have h2Y0 : 2 * (Y0 : ℝ) = (K0 : ℝ) * (L1 : ℝ) := by
      have hnat : 2 * Y0 = K0 * L1 := by
        rw [hY0_eq]; calc 2 * ((K0 / 2) * L1) = (2 * (K0 / 2)) * L1 := (Nat.mul_assoc _ _ _).symm
          _ = K0 * L1 := by rw [hK_even]
      exact_mod_cast hnat
    calc |Real.log (c : ℝ) - Real.log (p : ℝ)|
      _ ≤ |(c : ℝ) - (p : ℝ)| / (Y0 : ℝ) :=
          @abs_log_sub_log_le (Y0 : ℝ) (c : ℝ) (p : ℝ) hY0_pos
            (by exact_mod_cast hc_ge_Y0) (by exact_mod_cast hp_ge_Y0)
      _ ≤ (L1 : ℝ) / (Y0 : ℝ) := div_le_div_of_nonneg_right hcp_le_L1 hY0_pos.le
      _ = (L1 : ℝ) / ((K0 : ℝ) * (L1 : ℝ) / 2) := by rw [show (Y0 : ℝ) = (K0 : ℝ) * (L1 : ℝ) / 2 by linarith]
      _ = 2 / (K0 : ℝ) := by field_simp [hK0_ne, hL1_ne]
  -- Drift bound for any m ≤ N: |(log c - log p) * E0Fn m| ≤ (4 / 100000) * L1
  have hdrift : ∀ m : ℕ, m ≤ N →
      |(Real.log (c : ℝ) - Real.log (p : ℝ)) * E0Fn m| ≤ (4 / 100000 : ℝ) * (L1 : ℝ) := by
    intro m hm
    have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by
      have : 0 < K0 := by omega
      exact_mod_cast this
    have hN_r : (N : ℝ) = 2 * (K0 : ℝ) * (L1 : ℝ) := by exact_mod_cast hN_eq
    rw [abs_mul]
    calc |Real.log (c : ℝ) - Real.log (p : ℝ)| * |E0Fn m|
      _ ≤ (2 / (K0 : ℝ)) * ((1 / 100000 : ℝ) * (N : ℝ)) :=
          mul_le_mul hlog_diff (hE0 m hm) (abs_nonneg _) (by positivity)
      _ = (4 / 100000 : ℝ) * (L1 : ℝ) := by rw [hN_r]; field_simp [hK0_pos.ne']; ring
  -- Log bounds: 9 * k ≤ log x ≤ 21 * k for x ∈ {p, c}
  have hlog_Y0_ge : 9 * (k : ℝ) ≤ Real.log (Y0 : ℝ) := by
    dsimp only [Y0]; push_cast; rw [Real.log_pow]
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h18 : 18 * (k : ℝ) ≤ ((20 * k - 1 : ℕ) : ℝ) := by
      have : 18 * k ≤ 20 * k - 1 := by omega
      exact_mod_cast this
    nlinarith
  have hlog_N_le : Real.log (N : ℝ) ≤ 21 * (k : ℝ) := by
    dsimp only [N]; push_cast; rw [Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    push_cast; nlinarith
  have hp_le_N : p ≤ N := by
    have h1 : (r + 1) * L1 ≤ 2 * K0 * L1 := Nat.mul_le_mul_right L1 (by dsimp only [K0] at hr_hi ⊢; omega)
    dsimp only [L1] at h1 hN_eq; omega
  have hc_le_N : c ≤ N := by
    have h1 : (r + 1) * L1 ≤ 2 * K0 * L1 := Nat.mul_le_mul_right L1 (by dsimp only [K0] at hr_hi ⊢; omega)
    dsimp only [L1] at h1 hN_eq; omega
  have hlog_p_bounds : 9 * (k : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 21 * (k : ℝ) :=
    ⟨hlog_Y0_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hp_ge_Y0)),
     (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp_le_N)).trans hlog_N_le⟩
  have hlog_c_bounds : 9 * (k : ℝ) ≤ Real.log (c : ℝ) ∧ Real.log (c : ℝ) ≤ 21 * (k : ℝ) :=
    ⟨hlog_Y0_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hc_ge_Y0)),
     (Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hc_le_N)).trans hlog_N_le⟩
  refine ⟨hlog_diff, ?_⟩
  have hr'_lt : r' < 2 * 2 ^ (16 * k) := by
    have := (Finset.mem_Ico.mp hr'_ico).2; dsimp only [K0] at this; omega
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgap ⊢
    have hNgap : (N - p) + 2 ^ (4 * k) / 4 ≤ N - c := by omega
    have hE0_lb := E0Fn_diff_in_light_block_lb hk hr'_lt hlight
      (hrefl_mem p hp) (hrefl_mem c hc) hNgap
    have hsplit : Real.log (c : ℝ) * E0Fn (N - c) - Real.log (p : ℝ) * E0Fn (N - p) =
        -Real.log (c : ℝ) * (E0Fn (N - p) - E0Fn (N - c)) +
          (Real.log (c : ℝ) - Real.log (p : ℝ)) * E0Fn (N - p) := by ring
    have hdr := (abs_le.mp (hdrift (N - p) (Nat.sub_le N p))).2
    obtain ⟨hlc1, hlc2⟩ := hlog_c_bounds
    have hE0_lb' : ((L1 : ℝ) / 8) - 21 * (k : ℝ) * (pp : ℝ) ≤ E0Fn (N - p) - E0Fn (N - c) := hE0_lb
    have h1 : Real.log (c : ℝ) * ((L1 : ℝ) / 8) - Real.log (c : ℝ) * (21 * (k : ℝ) * (pp : ℝ)) ≤
        Real.log (c : ℝ) * (E0Fn (N - p) - E0Fn (N - c)) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left hE0_lb' (by linarith : (0 : ℝ) ≤ Real.log (c : ℝ))
    have h2 : (9 * (k : ℝ)) * ((L1 : ℝ) / 8) ≤ Real.log (c : ℝ) * ((L1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hlc1 (by positivity)
    have h3 : Real.log (c : ℝ) * (21 * (k : ℝ) * (pp : ℝ)) ≤ 441 * (k : ℝ) ^ 2 * (pp : ℝ) := by
      calc Real.log (c : ℝ) * (21 * (k : ℝ) * (pp : ℝ))
        _ ≤ (21 * (k : ℝ)) * (21 * (k : ℝ) * (pp : ℝ)) :=
            mul_le_mul_of_nonneg_right hlc2 (by positivity)
        _ = 441 * (k : ℝ) ^ 2 * (pp : ℝ) := by ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkl : (L1 : ℝ) ≤ (k : ℝ) * (L1 : ℝ) :=
      le_mul_of_one_le_left (by positivity) hk1
    rw [hsplit]; linarith
  · simp only [↓reduceIte] at hgap ⊢
    have hNgap : (N - c) + 2 ^ (4 * k) / 4 ≤ N - p := by omega
    have hE0_lb := E0Fn_diff_in_light_block_lb hk hr'_lt hlight
      (hrefl_mem c hc) (hrefl_mem p hp) hNgap
    have hsplit : Real.log (c : ℝ) * E0Fn (N - c) - Real.log (p : ℝ) * E0Fn (N - p) =
        Real.log (p : ℝ) * (E0Fn (N - c) - E0Fn (N - p)) +
          (Real.log (c : ℝ) - Real.log (p : ℝ)) * E0Fn (N - c) := by ring
    have hdr := (abs_le.mp (hdrift (N - c) (Nat.sub_le N c))).1
    obtain ⟨hlp1, hlp2⟩ := hlog_p_bounds
    have hE0_lb' : ((L1 : ℝ) / 8) - 21 * (k : ℝ) * (pp : ℝ) ≤ E0Fn (N - c) - E0Fn (N - p) := hE0_lb
    have h1 : Real.log (p : ℝ) * ((L1 : ℝ) / 8) - Real.log (p : ℝ) * (21 * (k : ℝ) * (pp : ℝ)) ≤
        Real.log (p : ℝ) * (E0Fn (N - c) - E0Fn (N - p)) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left hE0_lb' (by linarith : (0 : ℝ) ≤ Real.log (p : ℝ))
    have h2 : (9 * (k : ℝ)) * ((L1 : ℝ) / 8) ≤ Real.log (p : ℝ) * ((L1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hlp1 (by positivity)
    have h3 : Real.log (p : ℝ) * (21 * (k : ℝ) * (pp : ℝ)) ≤ 441 * (k : ℝ) ^ 2 * (pp : ℝ) := by
      calc Real.log (p : ℝ) * (21 * (k : ℝ) * (pp : ℝ))
        _ ≤ (21 * (k : ℝ)) * (21 * (k : ℝ) * (pp : ℝ)) :=
            mul_le_mul_of_nonneg_right hlp2 (by positivity)
        _ = 441 * (k : ℝ) ^ 2 * (pp : ℝ) := by ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkl : (L1 : ℝ) ≤ (k : ℝ) * (L1 : ℝ) :=
      le_mul_of_one_le_left (by positivity) hk1
    rw [hsplit]; linarith

lemma case2_final_arith {k M_cnt PP_sum : ℕ} (hk : 20 ≤ k) (isLeft : Bool)
    (hM_card : 2 ^ (16 * k) ≤ M_cnt * (336 * k))
    (hPP : PP_sum ≤ 2 ^ (12 * k))
    {LL Q SP SP0 : ℝ}
    (hSP : SP - SP0 = 2 * LL + Q)
    (hQ : 0 ≤ Q ∧ Q ≤ 4 * ((2 ^ (3 * k) : ℕ) : ℝ) ^ 2)
    (hLL : if isLeft then
      (M_cnt : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ)) -
        ((2 ^ (3 * k) : ℕ) : ℝ) * (441 * (k : ℝ) ^ 2 * (PP_sum : ℝ)) ≤ LL
     else
      LL ≤ -((M_cnt : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ))) +
        ((2 ^ (3 * k) : ℕ) : ℝ) * (441 * (k : ℝ) ^ 2 * (PP_sum : ℝ))) :
    if isLeft then (2 : ℝ) ^ (22 * k) ≤ SP - SP0 else (2 : ℝ) ^ (22 * k) ≤ SP0 - SP := by
  let K0 : ℕ := 2 ^ (16 * k)
  let L1 : ℕ := 2 ^ (4 * k)
  let B : ℕ := 2 ^ (3 * k)
  have hpow := pow_1024_mul_le hk
  have hKBL_eq : (K0 : ℝ) * (B : ℝ) * (L1 : ℝ) = (2 : ℝ) ^ (23 * k) := by
    dsimp only [K0, B, L1]; push_cast
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h23_ge : 1344 * (2 : ℝ) ^ (22 * k) ≤ (2 : ℝ) ^ (23 * k) := by
    have h2k : (1344 : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat : 1344 ≤ 2 ^ k := by omega
      exact_mod_cast hnat
    calc 1344 * (2 : ℝ) ^ (22 * k)
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (22 * k) := mul_le_mul_of_nonneg_right h2k (by positivity)
      _ = (2 : ℝ) ^ (23 * k) := by rw [← pow_add]; congr 1; omega
  have hmain_lb : 2 * (2 : ℝ) ^ (22 * k) ≤
      (M_cnt : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ)) := by
    have hM_r : (K0 : ℝ) ≤ (M_cnt : ℝ) * (336 * (k : ℝ)) := by exact_mod_cast hM_card
    have h1 : (K0 : ℝ) * (B : ℝ) * (L1 : ℝ) ≤
        672 * ((M_cnt : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ))) := by
      calc (K0 : ℝ) * (B : ℝ) * (L1 : ℝ)
        _ ≤ ((M_cnt : ℝ) * (336 * (k : ℝ))) * (B : ℝ) * (L1 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_r (by positivity)) (by positivity)
        _ = 672 * ((M_cnt : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ))) := by ring
    rw [hKBL_eq] at h1
    linarith
  have hpp_ub : (B : ℝ) * (441 * (k : ℝ) ^ 2 * (PP_sum : ℝ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (22 * k) := by
    have hnat : 2 * (B * (441 * k ^ 2 * PP_sum)) ≤ 2 ^ (22 * k) := by
      dsimp only [B]
      calc 2 * (2 ^ (3 * k) * (441 * k ^ 2 * PP_sum))
        _ ≤ 2 * (2 ^ (3 * k) * (441 * k ^ 2 * 2 ^ (12 * k))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPP))
        _ = 882 * k ^ 2 * (2 ^ (3 * k) * 2 ^ (12 * k)) := by ring
        _ = 882 * k ^ 2 * 2 ^ (15 * k) := by rw [← pow_add]; congr 2; omega
        _ ≤ ((1024 * k) * (1024 * k)) * 2 ^ (15 * k) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ (2 ^ k * 2 ^ k) * 2 ^ (15 * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow hpow)
        _ = 2 ^ (17 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (22 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : (2 : ℝ) * ((B : ℝ) * (441 * (k : ℝ) ^ 2 * (PP_sum : ℝ))) ≤ (2 : ℝ) ^ (22 * k) := by
      have hc : (((2 * (B * (441 * k ^ 2 * PP_sum))) : ℕ) : ℝ) ≤ ((2 ^ (22 * k) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hc; linarith
    linarith
  have hQ_ub : 4 * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ (22 * k) := by
    dsimp only [B]; push_cast
    calc (4 : ℝ) * ((2 : ℝ) ^ (3 * k)) ^ 2
      _ = (2 : ℝ) ^ (2 + 6 * k) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (22 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hLL ⊢
  · dsimp only [B, L1] at hmain_lb hpp_ub hQ_ub; linarith [hSP, hQ.1, hQ.2]
  · dsimp only [B, L1] at hmain_lb hpp_ub hQ_ub; linarith [hSP, hQ.1, hQ.2]

lemma case2_subcase {k : ℕ} (hk : 20 ≤ k) (isLeft : Bool)
    (S_half : Finset ℕ)
    (hS_sub : S_half ⊆ Finset.Ico (2 ^ (16 * k) / 2) (3 * (2 ^ (16 * k) / 2)))
    (hS_card : 2 ^ (16 * k) ≤ S_half.card * (336 * k))
    (hside : (∀ r ∈ S_half, r < 2 ^ (16 * k)) ∨ (∀ r ∈ S_half, 2 ^ (16 * k) ≤ r))
    (hS_light : ∀ r ∈ S_half, 2 * 2 ^ (16 * k) - 1 - r ∉ heavyBlocks k)
    (hS_half_heavy : ∀ r ∈ S_half,
      2 ^ (3 * k) ≤ ((halfBlock (2 ^ (4 * k)) r isLeft).filter Nat.Prime).card)
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) →
      |E0Fn m| ≤ (1 / 100000 : ℝ) * ((2 ^ (20 * k + 1) : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ (20 * k + 1)
    ∃ P Q : ℕ → Bool,
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), Q n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn Q x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      (2 : ℝ) ^ (22 * k) ≤ SFn (LFn P) N - SFn (LFn Q) N := by
  intro N
  let K0 : ℕ := 2 ^ (16 * k)
  let L1 : ℕ := 2 ^ (4 * k)
  let B : ℕ := 2 ^ (3 * k)
  let Y0 : ℕ := 2 ^ (20 * k - 1)
  have hK_div : K0 / 2 = 2 ^ (16 * k - 1) := by
    dsimp only [K0]
    conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
      Nat.mul_div_cancel _ (by norm_num)]
  have hK_even : 2 * (K0 / 2) = K0 := by
    rw [hK_div]; dsimp only [K0]
    calc 2 * 2 ^ (16 * k - 1) = 2 ^ 1 * 2 ^ (16 * k - 1) := by norm_num
      _ = 2 ^ (16 * k) := by rw [← pow_add]; congr 1; omega
  have hK_pos : 1 ≤ K0 / 2 := by rw [hK_div]; exact Nat.one_le_pow _ _ (by norm_num)
  have hL1_ge4 : 4 ≤ L1 := by
    dsimp only [L1]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN_eq : N = 2 * K0 * L1 := by
    dsimp only [N, K0, L1]
    calc 2 ^ (20 * k + 1) = 2 ^ 1 * 2 ^ (16 * k) * 2 ^ (4 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 2 * 2 ^ (16 * k) * 2 ^ (4 * k) := by norm_num
  have hY0_eq : Y0 = (K0 / 2) * L1 := by
    dsimp only [Y0, L1]; rw [hK_div, ← pow_add]; congr 1; omega
  have hS_le_K0 : S_half.card ≤ K0 := by
    calc S_half.card ≤ (Finset.Ico (K0 / 2) (3 * (K0 / 2))).card := Finset.card_le_card hS_sub
      _ = 3 * (K0 / 2) - K0 / 2 := Nat.card_Ico _ _
      _ = K0 := by omega
  -- Choose p_fn r and c_fn r for each r ∈ S_half using Classical.choose!
  have hex_pair : ∀ r : ℕ, ∃ (p_fn c_fn : Fin B → ℕ),
      r ∈ S_half →
      Function.Injective p_fn ∧ Function.Injective c_fn ∧
      Finset.univ.image c_fn ⊆ blockFn L1 r ∧ Finset.univ.image p_fn ⊆ blockFn L1 r ∧
      (Finset.univ.image c_fn).card = B ∧ (Finset.univ.image p_fn).card = B ∧
      Disjoint (Finset.univ.image c_fn) (Finset.univ.image p_fn) ∧
      (∀ c ∈ Finset.univ.image c_fn, ¬ Nat.Prime c) ∧
      (∀ p ∈ Finset.univ.image p_fn, Nat.Prime p) ∧
      (∀ j : Fin B, if isLeft then p_fn j + L1 / 4 ≤ c_fn j else c_fn j + L1 / 4 ≤ p_fn j) := by
    intro r
    by_cases hr : r ∈ S_half
    · have hr_lo := (Finset.mem_Ico.mp (hS_sub hr)).1
      have hr1 : 1 ≤ r := by dsimp only [K0] at hK_pos; omega
      obtain ⟨pf, cf, hprops⟩ := case2_block_pair_construct hk isLeft hr1 (hS_half_heavy r hr)
      exact ⟨pf, cf, fun _ => hprops⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => False.elim (hr h)⟩
  let p_fn : ℕ → Fin B → ℕ := fun r => (hex_pair r).choose
  let c_fn : ℕ → Fin B → ℕ := fun r => (hex_pair r).choose_spec.choose
  have hpair : ∀ r ∈ S_half,
      Function.Injective (p_fn r) ∧ Function.Injective (c_fn r) ∧
      Finset.univ.image (c_fn r) ⊆ blockFn L1 r ∧ Finset.univ.image (p_fn r) ⊆ blockFn L1 r ∧
      (Finset.univ.image (c_fn r)).card = B ∧ (Finset.univ.image (p_fn r)).card = B ∧
      Disjoint (Finset.univ.image (c_fn r)) (Finset.univ.image (p_fn r)) ∧
      (∀ c ∈ Finset.univ.image (c_fn r), ¬ Nat.Prime c) ∧
      (∀ p ∈ Finset.univ.image (p_fn r), Nat.Prime p) ∧
      (∀ j : Fin B, if isLeft then p_fn r j + L1 / 4 ≤ c_fn r j
                    else c_fn r j + L1 / 4 ≤ p_fn r j) :=
    fun r hr => (hex_pair r).choose_spec.choose_spec hr
  let Add_r : ℕ → Finset ℕ := fun r => Finset.univ.image (c_fn r)
  let Rem_r : ℕ → Finset ℕ := fun r => Finset.univ.image (p_fn r)
  let Add := S_half.biUnion Add_r
  let Rem := S_half.biUnion Rem_r
  let P := mkPerturb Add Rem
  have hblk_disj : ∀ r1 ∈ S_half, ∀ r2 ∈ S_half, r1 ≠ r2 →
      Disjoint (blockFn L1 r1) (blockFn L1 r2) := by
    intro r1 _ r2 _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact blockFn_disjoint_of_lt hL1_ge4 h
    · exact (blockFn_disjoint_of_lt hL1_ge4 h).symm
  have hY_lo : ∀ r ∈ S_half, Y0 < r * L1 + 2 := by
    intro r hr
    have hr_lo := (Finset.mem_Ico.mp (hS_sub hr)).1
    rw [hY0_eq]
    have hmul : (K0 / 2) * L1 ≤ r * L1 := Nat.mul_le_mul_right L1 hr_lo
    omega
  have hgood_P : (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) := by
    refine good_of_balanced_intervals hk S_half (fun r => r * L1 + 2) (fun r => (r + 1) * L1 - 2)
      Add_r Rem_r hY_lo
      (fun r hr => (hpair r hr).2.2.1)
      (fun r hr => (hpair r hr).2.2.2.1)
      (fun r hr => (hpair r hr).2.2.2.2.1)
      (fun r hr => (hpair r hr).2.2.2.2.2.1)
      (fun r hr => (hpair r hr).2.2.2.2.2.2.1)
      ?_
      (fun r hr => (hpair r hr).2.2.2.2.2.2.2.1)
      (fun r hr => (hpair r hr).2.2.2.2.2.2.2.2.1)
    intro r1 _ r2 _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact mul_add_sub_two_lt_mul_add_two hL1_ge4 h
    · right; exact mul_add_sub_two_lt_mul_add_two hL1_ge4 h
  have hgood_P0 : (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P0 n = true ↔ Nat.Prime n) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P0 x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) :=
    good_AFn_of_perturbation hk (fun _ _ => rfl) (fun u => by simp [deltaFn])
  have hAdd_np : ∀ c ∈ Add, ¬ Nat.Prime c := by
    intro c hc; obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hc
    exact (hpair r hr).2.2.2.2.2.2.2.1 c hcr
  have hRem_p : ∀ p ∈ Rem, Nat.Prime p := by
    intro p hp; obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
    exact (hpair r hr).2.2.2.2.2.2.2.2.1 p hpr
  have hdisj_AR : Disjoint Add Rem :=
    Finset.disjoint_left.mpr fun x hxA hxR => hAdd_np x hxA (hRem_p x hxR)
  let U := S_half.biUnion (blockFn L1)
  have hAdd_U : Add ⊆ U := by
    intro x hx; obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨r, hr, (hpair r hr).2.2.1 hxr⟩
  have hRem_U : Rem ⊆ U := by
    intro x hx; obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨r, hr, (hpair r hr).2.2.2.1 hxr⟩
  have hU_N : U ⊆ Finset.Icc 1 N := by
    intro x hx; obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxr
    have hr_hi := (Finset.mem_Ico.mp (hS_sub hr)).2
    have hle : (r + 1) * L1 ≤ 2 * K0 * L1 :=
      Nat.mul_le_mul_right L1 (by dsimp only [K0] at hr_hi ⊢; omega)
    rw [hN_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- General biUnion + image sum formula for any g : ℕ → ℝ!
  have hsum_P : ∀ g : ℕ → ℝ, ∀ S : Finset ℕ, Add ⊆ S → Rem ⊆ S →
      ∑ a ∈ S, wFn P a * g a =
        ∑ r ∈ S_half, ∑ j : Fin B,
          (Real.log ((c_fn r j : ℕ) : ℝ) * g (c_fn r j) -
           Real.log ((p_fn r j : ℕ) : ℝ) * g (p_fn r j)) := by
    intro g S hAS hRS
    rw [wFn_mkPerturb_mul_sum hdisj_AR hAS hRS hAdd_np hRem_p g]
    have hsA : ∑ c ∈ Add, Real.log (c : ℝ) * g c =
        ∑ r ∈ S_half, ∑ j : Fin B, Real.log ((c_fn r j : ℕ) : ℝ) * g (c_fn r j) := by
      dsimp only [Add]
      rw [Finset.sum_biUnion (fun r1 hr1 r2 hr2 hne =>
        Disjoint.mono (hpair r1 hr1).2.2.1 (hpair r2 hr2).2.2.1 (hblk_disj r1 hr1 r2 hr2 hne))]
      refine Finset.sum_congr rfl fun r hr => ?_
      exact Finset.sum_image (fun j1 _ j2 _ heq => (hpair r hr).2.1 heq)
    have hsR : ∑ p ∈ Rem, Real.log (p : ℝ) * g p =
        ∑ r ∈ S_half, ∑ j : Fin B, Real.log ((p_fn r j : ℕ) : ℝ) * g (p_fn r j) := by
      dsimp only [Rem]
      rw [Finset.sum_biUnion (fun r1 hr1 r2 hr2 hne =>
        Disjoint.mono (hpair r1 hr1).2.2.2.1 (hpair r2 hr2).2.2.2.1 (hblk_disj r1 hr1 r2 hr2 hne))]
      refine Finset.sum_congr rfl fun r hr => ?_
      exact Finset.sum_image (fun j1 _ j2 _ heq => (hpair r hr).1 heq)
    rw [hsA, hsR, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => (Finset.sum_sub_distrib _ _).symm
  -- Bound QQuad (wFn P) N via QQuad_same_side_bounds!
  have hQ_bounds : 0 ≤ QQuad (wFn P) N ∧ QQuad (wFn P) N ≤ 4 * (B : ℝ) ^ 2 := by
    refine QQuad_same_side_bounds hN_eq S_half ?_ (wFn P) ?_ ?_
    · rcases hside with hlo | hhi
      · exact Or.inl hlo
      · refine Or.inr fun r hr => ⟨hhi r hr, ?_⟩
        have hr_hi := (Finset.mem_Ico.mp (hS_sub hr)).2
        dsimp only [K0] at hr_hi ⊢; omega
    · intro n hwn
      by_contra hnU
      have hnA : n ∉ Add := fun h => hnU (hAdd_U h)
      have hnR : n ∉ Rem := fun h => hnU (hRem_U h)
      apply hwn; unfold wFn P
      rw [deltaFn_mkPerturb hdisj_AR hAdd_np hRem_p]
      simp only [hnA, hnR, ↓reduceIte]; ring
    · have hw1 : ∑ a ∈ U, wFn P a =
          ∑ r ∈ S_half, ∑ j : Fin B,
            (Real.log ((c_fn r j : ℕ) : ℝ) - Real.log ((p_fn r j : ℕ) : ℝ)) := by
        simpa using hsum_P (fun _ => 1) U hAdd_U hRem_U
      rw [hw1]
      have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by
        have : 0 < K0 := by omega
        exact_mod_cast this
      calc |∑ r ∈ S_half, ∑ j : Fin B,
              (Real.log ((c_fn r j : ℕ) : ℝ) - Real.log ((p_fn r j : ℕ) : ℝ))|
        _ ≤ ∑ r ∈ S_half, |∑ j : Fin B,
              (Real.log ((c_fn r j : ℕ) : ℝ) - Real.log ((p_fn r j : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ S_half, ∑ j : Fin B,
              |Real.log ((c_fn r j : ℕ) : ℝ) - Real.log ((p_fn r j : ℕ) : ℝ)| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ S_half, ∑ _j : Fin B, (2 / (K0 : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun j _ => ?_
            obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp (hS_sub hr)
            have hp_m := (hpair r hr).2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hc_m := (hpair r hr).2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            exact (case2_pair_term_bound hk isLeft hr_lo hr_hi (hS_light r hr) hE0
              hp_m hc_m ((hpair r hr).2.2.2.2.2.2.2.2.2 j)).1
        _ = (S_half.card : ℝ) * (B : ℝ) * (2 / (K0 : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (K0 : ℝ) * (B : ℝ) * (2 / (K0 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le_K0) (by positivity))
              (by positivity)
        _ = 2 * (B : ℝ) := by field_simp [hK0_pos.ne']
  -- Bound sum of prime powers over reflected blocks!
  let pp_fn : ℕ → ℕ := fun r =>
    ((blockFn L1 (2 * K0 - 1 - r)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)).card
  have hPP_le : (∑ r ∈ S_half, pp_fn r) ≤ 2 ^ (12 * k) := by
    have hdisj_pp : ∀ r1 ∈ S_half, ∀ r2 ∈ S_half, r1 ≠ r2 →
        Disjoint ((blockFn L1 (2 * K0 - 1 - r1)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n))
                 ((blockFn L1 (2 * K0 - 1 - r2)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)) := by
      intro r1 hr1 r2 hr2 hne
      have hr1_hi := (Finset.mem_Ico.mp (hS_sub hr1)).2
      have hr2_hi := (Finset.mem_Ico.mp (hS_sub hr2)).2
      have hne' : 2 * K0 - 1 - r1 ≠ 2 * K0 - 1 - r2 := by dsimp only [K0] at hr1_hi hr2_hi ⊢; omega
      rcases lt_or_gt_of_ne hne' with h | h
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (blockFn_disjoint_of_lt hL1_ge4 h)
      · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (blockFn_disjoint_of_lt hL1_ge4 h).symm
    rw [← Finset.card_biUnion hdisj_pp]
    have hsub_all : S_half.biUnion (fun r =>
        (blockFn L1 (2 * K0 - 1 - r)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)) ⊆
        (Finset.Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n) := by
      intro n hn
      obtain ⟨r, hr, hnr⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨hn_blk, hpp_n⟩ := Finset.mem_filter.mp hnr
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn_blk
      obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp (hS_sub hr)
      have hr'_lt : 2 * K0 - 1 - r < 2 * K0 := by dsimp only [K0] at hr_lo hr_hi ⊢; omega
      have hle : (2 * K0 - 1 - r + 1) * L1 ≤ 2 * K0 * L1 := Nat.mul_le_mul_right L1 hr'_lt
      rw [hN_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpp_n⟩
    exact (Finset.card_le_card hsub_all).trans (nonprime_primePow_card_le hk)
  -- Bound LLin (wFn P) N!
  have hLLin_eq : LLin (wFn P) N =
      ∑ r ∈ S_half, ∑ j : Fin B,
        (Real.log ((c_fn r j : ℕ) : ℝ) * E0Fn (N - c_fn r j) -
         Real.log ((p_fn r j : ℕ) : ℝ) * E0Fn (N - p_fn r j)) :=
    hsum_P (fun n => E0Fn (N - n)) (Finset.Icc 1 N) (hAdd_U.trans hU_N) (hRem_U.trans hU_N)
  have hLLin_bound : if isLeft then
      (S_half.card : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ)) -
        (B : ℝ) * (441 * (k : ℝ) ^ 2 * ((∑ r ∈ S_half, pp_fn r : ℕ) : ℝ)) ≤ LLin (wFn P) N
    else
      LLin (wFn P) N ≤
        -((S_half.card : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ))) +
          (B : ℝ) * (441 * (k : ℝ) ^ 2 * ((∑ r ∈ S_half, pp_fn r : ℕ) : ℝ)) := by
    rw [hLLin_eq]
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · calc ∑ r ∈ S_half, ∑ j : Fin B,
              (Real.log ((c_fn r j : ℕ) : ℝ) * E0Fn (N - c_fn r j) -
               Real.log ((p_fn r j : ℕ) : ℝ) * E0Fn (N - p_fn r j))
        _ ≤ ∑ r ∈ S_half, ∑ _j : Fin B,
              (-(((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ)) + 441 * (k : ℝ) ^ 2 * (pp_fn r : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun j _ => ?_
            obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp (hS_sub hr)
            have hp_m := (hpair r hr).2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hc_m := (hpair r hr).2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hb := (case2_pair_term_bound hk false hr_lo hr_hi (hS_light r hr) hE0
              hp_m hc_m ((hpair r hr).2.2.2.2.2.2.2.2.2 j)).2
            simp only [Bool.false_eq_true, ↓reduceIte] at hb
            exact hb
        _ = -((S_half.card : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ))) +
              (B : ℝ) * (441 * (k : ℝ) ^ 2 * ((∑ r ∈ S_half, pp_fn r : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            push_cast; ring
    · calc (S_half.card : ℝ) * (B : ℝ) * (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ)) -
              (B : ℝ) * (441 * (k : ℝ) ^ 2 * ((∑ r ∈ S_half, pp_fn r : ℕ) : ℝ))
        _ = ∑ r ∈ S_half, ∑ _j : Fin B,
              (((1 / 2 : ℝ) * (k : ℝ)) * (L1 : ℝ) - 441 * (k : ℝ) ^ 2 * (pp_fn r : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
            push_cast; ring
        _ ≤ ∑ r ∈ S_half, ∑ j : Fin B,
              (Real.log ((c_fn r j : ℕ) : ℝ) * E0Fn (N - c_fn r j) -
               Real.log ((p_fn r j : ℕ) : ℝ) * E0Fn (N - p_fn r j)) := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun j _ => ?_
            obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp (hS_sub hr)
            have hp_m := (hpair r hr).2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hc_m := (hpair r hr).2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            have hb := (case2_pair_term_bound hk true hr_lo hr_hi (hS_light r hr) hE0
              hp_m hc_m ((hpair r hr).2.2.2.2.2.2.2.2.2 j)).2
            simp only [↓reduceIte] at hb
            exact hb
  -- Expand SFn (LFn P) N - SFn (LFn P0) N and conclude via case2_final_arith!
  have hP_agree : ∀ m : ℕ, m ≤ Y0 → P m = P0 m := by
    intro m hm
    have hmU : m ∉ U := by
      intro hmem; obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.mp hmem
      have h1 := (Finset.mem_Icc.mp hmr).1
      have h2 := hY_lo r hr; omega
    have hmA : m ∉ Add := fun h => hmU (hAdd_U h)
    have hmR : m ∉ Rem := fun h => hmU (hRem_U h)
    dsimp only [P, mkPerturb]; simp only [hmA, hmR, ↓reduceIte]
  have hY0_ge2 : 2 ≤ Y0 := by
    dsimp only [Y0]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (20 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN_le_Y0sq : N ≤ Y0 * Y0 := by
    dsimp only [N, Y0]; rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSP := SFn_sub_P0_eq hY0_ge2 (fun m hm => hP_agree m (Finset.mem_Icc.mp hm).2) hN_le_Y0sq
  have hfin := case2_final_arith hk isLeft hS_card hPP_le hSP hQ_bounds hLLin_bound
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfin
    exact ⟨P0, P, hgood_P0, hgood_P, hfin⟩
  · simp only [↓reduceIte] at hfin
    exact ⟨P, P0, hgood_P, hgood_P0, hfin⟩

theorem case2_asymmetric {k : ℕ} (hk : 20 ≤ k)
    (S_asym : Finset ℕ)
    (hS_sub : S_asym ⊆ Finset.Ico (2 ^ (16 * k) / 2) (3 * (2 ^ (16 * k) / 2)))
    (hS_card : 2 ^ (16 * k) ≤ S_asym.card * (168 * k))
    (hside : (∀ r ∈ S_asym, r < 2 ^ (16 * k)) ∨ (∀ r ∈ S_asym, 2 ^ (16 * k) ≤ r))
    (hS_heavy : ∀ r ∈ S_asym, r ∈ heavyBlocks k)
    (hS_light : ∀ r ∈ S_asym, 2 * 2 ^ (16 * k) - 1 - r ∉ heavyBlocks k)
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) →
      |E0Fn m| ≤ (1 / 100000 : ℝ) * ((2 ^ (20 * k + 1) : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ (20 * k + 1)
    ∃ P Q : ℕ → Bool,
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), Q n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn Q x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      (2 : ℝ) ^ (22 * k) ≤ SFn (LFn P) N - SFn (LFn Q) N := by
  let L1 : ℕ := 2 ^ (4 * k)
  let B : ℕ := 2 ^ (3 * k)
  let S_L := S_asym.filter (fun r => B ≤ ((halfBlock L1 r true).filter Nat.Prime).card)
  let S_R := S_asym.filter (fun r => B ≤ ((halfBlock L1 r false).filter Nat.Prime).card)
  have hcover : S_asym ⊆ S_L ∪ S_R := by
    intro r hr
    have h2B : 2 * B ≤ ((blockFn L1 r).filter Nat.Prime).card :=
      (Finset.mem_filter.mp (hS_heavy r hr)).2
    have hL1_ge4 : 4 ≤ L1 := by
      dsimp only [L1]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hL1_div2 : 2 * (L1 / 2) = L1 := by
      dsimp only [L1]
      conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega, pow_add, pow_one,
        Nat.mul_div_cancel _ (by norm_num)]
      conv_rhs => rw [show 4 * k = 1 + (4 * k - 1) by omega, pow_add, pow_one]
    have hmul : (r + 1) * L1 = r * L1 + L1 := by ring
    have hblk_sub : (blockFn L1 r).filter Nat.Prime ⊆
        (halfBlock L1 r true).filter Nat.Prime ∪ (halfBlock L1 r false).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp_b, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp_b
      by_cases hmid : p ≤ r * L1 + L1 / 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hmid⟩, hpr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp2⟩, hpr⟩)
    have hsum_card : ((blockFn L1 r).filter Nat.Prime).card ≤
        ((halfBlock L1 r true).filter Nat.Prime).card +
        ((halfBlock L1 r false).filter Nat.Prime).card :=
      (Finset.card_le_card hblk_sub).trans (Finset.card_union_le _ _)
    by_cases hL : B ≤ ((halfBlock L1 r true).filter Nat.Prime).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hL⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, by omega⟩)
  have hcard_sum : S_asym.card ≤ S_L.card + S_R.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  by_cases hL_big : 2 ^ (16 * k) ≤ S_L.card * (336 * k)
  · have hsub_L : S_L ⊆ S_asym := Finset.filter_subset _ _
    exact case2_subcase hk true S_L (hsub_L.trans hS_sub) hL_big
      (hside.imp (fun h r hr => h r (hsub_L hr)) (fun h r hr => h r (hsub_L hr)))
      (fun r hr => hS_light r (hsub_L hr))
      (fun r hr => (Finset.mem_filter.mp hr).2) hE0
  · have hR_big : 2 ^ (16 * k) ≤ S_R.card * (336 * k) := by
      have h1 : S_asym.card * (168 * k) ≤ (S_L.card + S_R.card) * (168 * k) :=
        Nat.mul_le_mul_right _ hcard_sum
      have h2 : (S_L.card + S_R.card) * (168 * k) = S_L.card * (168 * k) + S_R.card * (168 * k) :=
        Nat.add_mul _ _ _
      have h3 : 2 * (S_L.card * (168 * k)) = S_L.card * (336 * k) := by ring
      have h4 : 2 * (S_R.card * (168 * k)) = S_R.card * (336 * k) := by ring
      omega
    have hsub_R : S_R ⊆ S_asym := Finset.filter_subset _ _
    exact case2_subcase hk false S_R (hsub_R.trans hS_sub) hR_big
      (hside.imp (fun h r hr => h r (hsub_R hr)) (fun h r hr => h r (hsub_R hr)))
      (fun r hr => hS_light r (hsub_R hr))
      (fun r hr => (Finset.mem_filter.mp hr).2) hE0

theorem exists_good_pair_at_scale {k : ℕ} (hk : 20 ≤ k)
    (hsupply : 2 ^ (16 * k) ≤ (heavyBlocks k).card * (42 * k))
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) →
      |E0Fn m| ≤ (1 / 100000 : ℝ) * ((2 ^ (20 * k + 1) : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ (20 * k + 1)
    ∃ P Q : ℕ → Bool,
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), Q n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn Q x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      (2 : ℝ) ^ (22 * k) ≤ SFn (LFn P) N - SFn (LFn Q) N := by
  let K0 : ℕ := 2 ^ (16 * k)
  let HB := heavyBlocks k
  let S_sym := HB.filter (fun r => r < K0 ∧ 2 * K0 - 1 - r ∈ HB)
  let S_hi_sym := HB.filter (fun r => K0 ≤ r ∧ 2 * K0 - 1 - r ∈ HB)
  let S_lo_asym := HB.filter (fun r => r < K0 ∧ 2 * K0 - 1 - r ∉ HB)
  let S_hi_asym := HB.filter (fun r => K0 ≤ r ∧ 2 * K0 - 1 - r ∉ HB)
  have hHB_sub : HB ⊆ Finset.Ico (K0 / 2) (3 * (K0 / 2)) := Finset.filter_subset _ _
  have hcover : HB ⊆ S_sym ∪ S_hi_sym ∪ S_lo_asym ∪ S_hi_asym := by
    intro r hr
    by_cases hlt : r < K0 <;> by_cases hrefl : 2 * K0 - 1 - r ∈ HB
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hlt, hrefl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hr, hlt, hrefl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_lt hlt, hrefl⟩)))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_lt hlt, hrefl⟩)
  have hhi_le_sym : S_hi_sym.card ≤ S_sym.card := by
    refine Finset.card_le_card_of_injOn (fun r => 2 * K0 - 1 - r) ?_ ?_
    · intro r hr
      dsimp only
      obtain ⟨hr_hb, hr_ge, hrefl_hb⟩ := Finset.mem_filter.mp hr
      have hr_lt : r < 2 * K0 := by
        have := (Finset.mem_Ico.mp (hHB_sub hr_hb)).2
        dsimp only [K0] at this ⊢; omega
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hrefl_hb, ?_, ?_⟩)
      · dsimp only [K0] at hr_ge hr_lt ⊢; omega
      · have heq : 2 * K0 - 1 - (2 * K0 - 1 - r) = r := by
          dsimp only [K0] at hr_ge hr_lt ⊢; omega
        rwa [heq]
    · intro r1 hr1 r2 hr2 heq
      dsimp only at heq
      have h1 : r1 < 2 * K0 := by
        have := (Finset.mem_Ico.mp (hHB_sub (Finset.mem_filter.mp hr1).1)).2
        dsimp only [K0] at this ⊢; omega
      have h2 : r2 < 2 * K0 := by
        have := (Finset.mem_Ico.mp (hHB_sub (Finset.mem_filter.mp hr2).1)).2
        dsimp only [K0] at this ⊢; omega
      dsimp only [K0] at h1 h2 heq
      omega
  have hcard_tot : HB.card ≤ 2 * S_sym.card + S_lo_asym.card + S_hi_asym.card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (S_sym ∪ S_hi_sym) S_lo_asym
    have h3 := Finset.card_union_le S_sym S_hi_sym
    omega
  by_cases h1 : K0 ≤ S_sym.card * (168 * k)
  · have hsym_sub : S_sym ⊆ Finset.Ico (K0 / 2) K0 := by
      intro r hr
      obtain ⟨hr_hb, hr_lt, _⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hHB_sub hr_hb)).1, hr_lt⟩
    have hE0_weak : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) → |E0Fn m| ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ) := by
      intro m hm
      exact (hE0 m hm).trans (by
        have : (0 : ℝ) ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ) := by positivity
        linarith)
    exact case1_symmetric hk S_sym hsym_sub h1
      (fun r hr => (Finset.mem_filter.mp hr).1)
      (fun r hr => (Finset.mem_filter.mp hr).2.2) hE0_weak
  · by_cases h2 : K0 ≤ S_lo_asym.card * (168 * k)
    · exact case2_asymmetric hk S_lo_asym
        ((Finset.filter_subset _ _).trans hHB_sub) h2
        (Or.inl fun r hr => (Finset.mem_filter.mp hr).2.1)
        (fun r hr => (Finset.mem_filter.mp hr).1)
        (fun r hr => (Finset.mem_filter.mp hr).2.2) hE0
    · have h3 : K0 ≤ S_hi_asym.card * (168 * k) := by
        have hm1 : HB.card * (42 * k) ≤ (2 * S_sym.card + S_lo_asym.card + S_hi_asym.card) * (42 * k) :=
          Nat.mul_le_mul_right _ hcard_tot
        have hm2 : 4 * ((2 * S_sym.card + S_lo_asym.card + S_hi_asym.card) * (42 * k)) =
            2 * (S_sym.card * (168 * k)) + S_lo_asym.card * (168 * k) + S_hi_asym.card * (168 * k) := by ring
        dsimp only [K0, HB] at hsupply h1 h2 hm1 hm2 ⊢
        omega
      exact case2_asymmetric hk S_hi_asym
        ((Finset.filter_subset _ _).trans hHB_sub) h3
        (Or.inr fun r hr => (Finset.mem_filter.mp hr).2.1)
        (fun r hr => (Finset.mem_filter.mp hr).1)
        (fun r hr => (Finset.mem_filter.mp hr).2.2) hE0

end Conjectures.TriangleLogSaving.Is3Aux
